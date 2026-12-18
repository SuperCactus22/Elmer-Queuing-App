#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
elmer_automation.py  -  targeted parameter sweeps of a single Elmer case.sif
============================================================================

WHAT THIS TOOL DOES  (and deliberately does NOT do)
---------------------------------------------------
* You load ONE case.sif. Its text is kept in memory, untouched.
* Every queued run is rebuilt from that pristine text: ONLY the numeric value of
  the tokens you tick is substituted. The keyword name, the '$', the '=' , all
  spacing, any '!' comment, MATC expressions, boundary conditions, materials and
  the line endings of every other line are copied through character for
  character.  The file is never replaced by a template, never duplicated,
  never reformatted.
* After patching, a hard structure check compares the patched text against the
  pristine text line by line; if anything other than a number moved, the queue
  is aborted before anything is written to disk.
* elmersolver is executed on that same file, in place, with the working
  directory set to the folder that holds case.sif + mesh, so that
  `Mesh DB "." "."` resolves.
* After each run ONLY the result files (*.vtu / *.pvd) are moved into the
  output tree; the next queued run then patches the very same case.sif and
  runs again.
* Scan speed is entered in mm/s in the GUI and written to the SIF in m/s.

PyInstaller:
    pyinstaller --onefile --noconsole --name elmer_automation elmer_automation.py

Save this file as plain UTF-8 (no BOM) with 4-space indentation.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
import traceback

import tkinter as tk
from tkinter import filedialog, messagebox, ttk


# ----------------------------------------------------------------------
# Paths / settings
# ----------------------------------------------------------------------
def _app_dir():
    if getattr(sys, "frozen", False):
        return os.path.dirname(os.path.abspath(sys.executable))
    return os.path.dirname(os.path.abspath(__file__))


APP_DIR = _app_dir()
SETTINGS_FILE = os.path.join(APP_DIR, "elmer_automation_settings.json")

# Only these result file extensions are harvested out of the solver folder.
RESULT_EXTS = (".vtu", ".pvd")

DARK_MODE_THEME = {
    "frame_bg":       "#1e1e1e",
    "card_bg":        "#252526",
    "label_bg":       "#2d2d30",
    "label_fg":       "#d4d4d4",
    "entry_bg":       "#3c3c3c",
    "entry_fg":       "#ffffff",
    "text_bg":        "#1b1b1b",
    "text_fg":        "#d4d4d4",
    "status_bar_bg":  "#007acc",
    "status_bar_fg":  "#ffffff",
    "accent":         "#0e639c",
    "accent_active":  "#1177bb",
    "accent_fg":      "#ffffff",
}


# ----------------------------------------------------------------------
# SIF numeric syntax.
#
# RULE: this section only ever uses NAMED groups.  Positional group numbers
# (match.group(1) ...) are never used anywhere in this program, so the
# replacement can not silently pick up the wrong sub-string if a fragment
# is ever added or removed.
# ----------------------------------------------------------------------

# A plain number as it occurs in a SIF keyword line:
#   12   12.5   .5   -3   +1.2e-07
NUM_PATTERN = r"[-+]?(?:[0-9]+\.[0-9]*|\.[0-9]+|[0-9]+)(?:[eE][-+]?[0-9]+)?"

# Elmer type keywords.  In a SIF the type keyword sits AFTER the '='
# ('Density = Real 6450.0'); a few files also put it in front of the
# keyword, so both positions are accepted.
TYPE_WORD = r"(?:Real[ \t]+|Integer[ \t]+|Logical[ \t]+|String[ \t]+)"
TYPE_WORD_OPT = r"(?:" + TYPE_WORD + r")?"

# What may stand in front of the keyword name: indentation, one or more
# '$' (kept exactly as typed) and an optional type keyword.
LEAD = r"[ \t]*(?:\$+[ \t]*)*[ \t]*" + TYPE_WORD_OPT


def _definition_regex(name_pattern):
    """
    Build the regex for SIF keyword lines that DEFINE a value.

    Three named groups:
        head -> indentation + '$' + type word + NAME + '=' + spacing
        val  -> the number                        <-- the ONLY part replaced
        tail -> the remainder of the line (spacing, '!' comment, CR)
    """
    return re.compile(
        r"^(?P<head>" + LEAD + name_pattern + r"[ \t]*=[ \t]*" + TYPE_WORD_OPT + r")"
        r"(?P<val>" + NUM_PATTERN + r")"
        r"(?P<tail>[^\r\n]*)",
        re.MULTILINE)


# Generic scanner: any single-word keyword defined as a plain number.
TOKEN_DEF_RE = _definition_regex(r"(?P<name>[A-Za-z_][A-Za-z_0-9]*)")


def build_token_regex(name):
    """Regex matching every numeric definition line of `name`."""
    return _definition_regex(re.escape(name))


def fmt_value(x):
    """Round-trip safe float formatting for writing into the SIF."""
    try:
        v = float(x)
    except (TypeError, ValueError):
        return "0.0"
    if v != v:                       # NaN
        return "0.0"
    if v == float("inf") or v == float("-inf"):
        return "0.0"
    return repr(v)


# Known / commonly swept tokens: (name, description, scale GUI<->file, checked)
# scale:  GUI value == file value * scale     (vscan: GUI mm/s, file m/s)
KNOWN_TOKENS = [
    ("eSS",    "Emissivity - SS substrate",                 1.0,    True),
    ("eNiTi",  "Emissivity - NiTi",                         1.0,    True),
    ("eFill",  "Emissivity - filler",                        1.0,    True),
    ("absorp", "Laser absorption",                             1.0,    True),
    ("Plaser", "Laser power (W)",                                 1.0,    True),
    ("vscan",  "Scan / travel speed  [GUI mm/s -> SIF m/s]", 1000.0, True),
    ("hgap12", "Contact conductance hgap12",       1.0,    True),
    ("hgap6",  "Contact conductance hgap6",        1.0,    True),
    ("hhit",   "HTC - hot face",                     1.0,    False),
    ("hlow",   "HTC - cold face",                    1.0,    False),
]


def scan_tokens(content):
    """Return {token_name: raw_value_string} for definition lines found."""
    found = {}
    for m in TOKEN_DEF_RE.finditer(content):
        name = m.group("name")
        if name not in found:
            found[name] = m.group("val")
    return found


# ----------------------------------------------------------------------
# Small scrollable frame used for the token list
# ----------------------------------------------------------------------
class ScrollableFrame(tk.Frame):
    def __init__(self, master, bg):
        tk.Frame.__init__(self, master, bg=bg)
        self.canvas = tk.Canvas(self, bg=bg, highlightthickness=0, bd=0)
        self.vbar = ttk.Scrollbar(self, orient=tk.VERTICAL,
                                  command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=self.vbar.set)
        self.vbar.pack(side=tk.RIGHT, fill=tk.Y)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        self.inner = tk.Frame(self.canvas, bg=bg)
        self._win = self.canvas.create_window(0, 0, window=self.inner,
                                              anchor="nw")
        self.inner.bind("<Configure>", self._sync_scrollregion)
        self.canvas.bind("<Configure>", self._sync_width)
        for w in (self.canvas, self.inner):
            w.bind("<MouseWheel>", self._wheel)
            w.bind("<Button-4>", self._wheel_linux)
            w.bind("<Button-5>", self._wheel_linux)

    def _sync_scrollregion(self, _event=None):
        self.canvas.configure(scrollregion=self.canvas.bbox("all"))

    def _sync_width(self, event):
        self.canvas.itemconfigure(self._win, width=event.width)

    def _wheel(self, event):
        if not event.delta:
            return
        step = int(-event.delta / 120.0)
        if step == 0:
            step = -1 if event.delta > 0 else 1
        self.canvas.yview_scroll(step, "units")

    def _wheel_linux(self, event):
        num = getattr(event, "num", 4)
        self.canvas.yview_scroll(-1 if num == 4 else 1, "units")


# ----------------------------------------------------------------------
# Main application
# ----------------------------------------------------------------------
class ElmerAutomationApp(object):

    def __init__(self):
        self.root = tk.Tk()
        self.root.title("Elmer case.sif Parameter Sweep")
        self.root.geometry("1240x920")
        self.root.minsize(1000, 700)
        self.root.configure(bg=DARK_MODE_THEME["frame_bg"])
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

        # ---- state ----
        self.case_sif_path = None      # the ONE file edited in place
        self.base_content = ""          # pristine text of that file
        self.queue = []                 # list of {token: value in file units}
        self.tokens = []                # token row descriptors
        self.running = False
        self.cancel_flag = False
        self.output_dir = None
        self.current_proc = None
        self._log_buffer = []
        self._log_job = None
        self._re_cache = {}
        self._saved_params = {}
        self._restore_var = tk.BooleanVar(value=False)

        self._solver_entry = None
        self._args_entry = None
        self._cwd_entry = None
        self._output_var = None
        self._filler_entry = None
        self._sample_entry = None
        self._queue_listbox = None
        self._queue_status = None
        self._status_bar = None
        self.preview = None
        self.output_text = None
        self._token_body = None
        self._token_info = None

        self._setup_ui()
        self._apply_theme()
        self._load_settings()
        self.update_status("Ready")

    # ==================================================================
    # UI
    # ==================================================================
    def _setup_ui(self):
        frame_bg = DARK_MODE_THEME["frame_bg"]
        card_bg = DARK_MODE_THEME["card_bg"]
        label_bg = DARK_MODE_THEME["label_bg"]
        label_fg = DARK_MODE_THEME["label_fg"]

        top = tk.Frame(self.root, bg=frame_bg)
        top.pack(fill=tk.X, padx=8, pady=6)

        # ---- row 1 : case file + solver ----
        row1 = tk.Frame(top, bg=frame_bg)
        row1.pack(fill=tk.X, pady=2)
        ttk.Button(row1, text="Load case.sif",
                   command=self.load_case_file).pack(side=tk.LEFT, padx=5)
        ttk.Button(row1, text="Reload from disk",
                   command=self.reload_case_file).pack(side=tk.LEFT, padx=5)
        ttk.Button(row1, text="Save backup copy...",
                   command=self.save_backup_copy).pack(side=tk.LEFT, padx=5)

        tk.Label(row1, text="Solver:", bg=frame_bg, fg=label_fg).pack(
            side=tk.LEFT, padx=(20, 2))
        self._solver_entry = ttk.Entry(row1, width=30)
        self._solver_entry.insert(0, "elmersolver")
        self._solver_entry.pack(side=tk.LEFT, padx=5)

        tk.Label(row1, text="Extra solver args:", bg=frame_bg,
                 fg=label_fg).pack(side=tk.LEFT, padx=(12, 2))
        self._args_entry = ttk.Entry(row1, width=24)
        self._args_entry.pack(side=tk.LEFT, padx=5)

        # ---- row 2 : output dir + cwd ----
        row2 = tk.Frame(top, bg=frame_bg)
        row2.pack(fill=tk.X, pady=2)
        ttk.Button(row2, text="Output dir...",
                   command=self.select_output_dir).pack(side=tk.LEFT, padx=5)
        self._output_var = tk.StringVar(value="")
        tk.Label(row2, textvariable=self._output_var, width=42, anchor=tk.W,
                 bg=DARK_MODE_THEME["label_bg"], fg=label_fg).pack(
            side=tk.LEFT, padx=5)

        tk.Label(row2, text="Solver cwd:", bg=frame_bg,
                 fg=label_fg).pack(side=tk.LEFT, padx=(20, 2))
        self._cwd_entry = ttk.Entry(row2, width=48)
        self._cwd_entry.pack(side=tk.LEFT, padx=5)
        ttk.Button(row2, text="...",
                   command=self.browse_solver_cwd).pack(side=tk.LEFT, padx=2)
        tk.Label(row2, text="(folder holding case.sif + mesh)", bg=frame_bg,
                 fg=label_fg).pack(side=tk.LEFT, padx=4)

        # ---- row 3 : tags ----
        row3 = tk.Frame(top, bg=frame_bg)
        row3.pack(fill=tk.X, pady=2)
        tk.Label(row3, text="Filler:", bg=frame_bg, fg=label_fg).pack(
            side=tk.LEFT)
        self._filler_entry = ttk.Entry(row3, width=18)
        self._filler_entry.pack(side=tk.LEFT, padx=5)
        tk.Label(row3, text="Sample:", bg=frame_bg,
                 fg=label_fg).pack(side=tk.LEFT, padx=(10, 0))
        self._sample_entry = ttk.Entry(row3, width=14)
        self._sample_entry.pack(side=tk.LEFT, padx=5)
        tk.Checkbutton(row3, text="Restore original case.sif when queue finishes",
                       variable=self._restore_var, bg=frame_bg, fg=label_fg,
                       activebackground=frame_bg, activeforeground=label_fg,
                       selectcolor=DARK_MODE_THEME["entry_bg"],
                       highlightthickness=0).pack(side=tk.LEFT, padx=16)

        # ---- row 4 : queue control ----
        row4 = tk.Frame(top, bg=frame_bg)
        row4.pack(fill=tk.X, pady=2)
        ttk.Button(row4, text="Add Run to Queue",
                   command=self.add_to_queue).pack(side=tk.LEFT, padx=5)
        ttk.Button(row4, text="Delete Selected",
                   command=self.delete_selected).pack(side=tk.LEFT, padx=5)
        ttk.Button(row4, text="Clear Queue",
                   command=self.clear_queue).pack(side=tk.LEFT, padx=5)
        ttk.Button(row4, text="Run Queue",
                   command=self.run_queue).pack(side=tk.LEFT, padx=(18, 5))
        ttk.Button(row4, text="Cancel",
                   command=self.cancel_running).pack(side=tk.LEFT, padx=5)

        self._queue_status = tk.Label(top, text="Queue: 0 run(s)", bg=frame_bg,
                                       fg=label_fg)
        self._queue_status.pack(anchor=tk.W, pady=(4, 0))

        # ---- body ----
        body = tk.Frame(self.root, bg=frame_bg)
        body.pack(fill=tk.BOTH, expand=True, padx=8, pady=4)

        # ---- left : parameters ----
        left = tk.Frame(body, bg=card_bg, width=380)
        left.pack(side=tk.LEFT, fill=tk.Y, padx=(0, 8))
        left.pack_propagate(False)

        tk.Label(left, text="Parameters to overwrite in case.sif", bg=label_bg,
                 fg=label_fg, font=("Segoe UI", 11, "bold")).pack(
            fill=tk.X, pady=(6, 4), padx=6)

        hdr = tk.Frame(left, bg=card_bg)
        hdr.pack(fill=tk.X, padx=6)
        tk.Label(hdr, text="sweep", bg=card_bg, fg=label_fg, width=6,
                 anchor=tk.W).grid(row=0, column=0, sticky=tk.W)
        tk.Label(hdr, text="value", bg=card_bg, fg=label_fg, width=14,
                 anchor=tk.E).grid(row=0, column=1, sticky=tk.E)
        tk.Label(hdr, text="token", bg=card_bg, fg=label_fg,
                 anchor=tk.W).grid(row=0, column=2, sticky=tk.W, padx=(8, 0))

        self._token_body = ScrollableFrame(left, card_bg)
        self._token_body.pack(fill=tk.BOTH, expand=True, padx=6, pady=4)

        btns = tk.Frame(left, bg=card_bg)
        btns.pack(fill=tk.X, padx=6, pady=(0, 4))
        ttk.Button(btns, text="Tick all",
                   command=self._set_all_checks_true).pack(side=tk.LEFT, padx=2)
        ttk.Button(btns, text="Untick all",
                   command=self._set_all_checks_false).pack(side=tk.LEFT, padx=2)
        ttk.Button(btns, text="Add token...",
                   command=self.add_custom_token).pack(side=tk.LEFT, padx=2)

        self._token_info = tk.Label(left, text="No case.sif loaded.", bg=card_bg,
                                    fg=label_fg, justify=tk.LEFT, wraplength=350)
        self._token_info.pack(anchor=tk.W, padx=8, pady=(0, 8))

        # ---- right : preview / queue / output ----
        right = tk.Frame(body, bg=card_bg)
        right.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        prev_hdr = tk.Frame(right, bg=card_bg)
        prev_hdr.pack(fill=tk.X, padx=6)
        tk.Label(prev_hdr, text="case.sif content (read-only preview)",
                 bg=label_bg, fg=label_fg,
                 font=("Segoe UI", 11, "bold")).pack(side=tk.LEFT, fill=tk.X,
                                                    expand=True, pady=(6, 4))
        ttk.Button(prev_hdr, text="Preview patch",
                   command=self.preview_patch).pack(side=tk.LEFT, padx=2)
        ttk.Button(prev_hdr, text="Show file as loaded",
                   command=self.show_loaded).pack(side=tk.LEFT, padx=2)

        self.preview = tk.Text(right, wrap=tk.NONE, height=12,
                               bg=DARK_MODE_THEME["text_bg"],
                               fg=DARK_MODE_THEME["text_fg"], state=tk.DISABLED)
        self.preview.pack(fill=tk.BOTH, expand=False, padx=6, pady=4)

        tk.Label(right, text="Queue", bg=label_bg, fg=label_fg,
                 font=("Segoe UI", 11, "bold")).pack(fill=tk.X, padx=6)
        self._queue_listbox = tk.Listbox(right, height=6,
                                          bg=DARK_MODE_THEME["entry_bg"],
                                          fg=DARK_MODE_THEME["entry_fg"],
                                          selectbackground=DARK_MODE_THEME["accent"],
                                          selectforeground=DARK_MODE_THEME["accent_fg"])
        self._queue_listbox.pack(fill=tk.X, padx=6, pady=4)

        out_header = tk.Frame(right, bg=card_bg)
        out_header.pack(fill=tk.X, padx=6)
        tk.Label(out_header, text="Solver output", bg=label_bg, fg=label_fg,
                 font=("Segoe UI", 11, "bold")).pack(side=tk.LEFT, fill=tk.X,
                                                    expand=True, pady=(4, 4))
        ttk.Button(out_header, text="Clear output",
                   command=self._clear_output).pack(side=tk.RIGHT, pady=(4, 4))

        out_frame = tk.Frame(right, bg=card_bg)
        out_frame.pack(fill=tk.BOTH, expand=True, padx=6, pady=(0, 6))
        self.output_text = tk.Text(out_frame, wrap=tk.NONE, height=14,
                                   bg=DARK_MODE_THEME["text_bg"],
                                   fg=DARK_MODE_THEME["text_fg"], state=tk.DISABLED)
        ybar = ttk.Scrollbar(out_frame, orient=tk.VERTICAL,
                             command=self.output_text.yview)
        self.output_text.configure(yscrollcommand=ybar.set)
        self.output_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        ybar.pack(side=tk.RIGHT, fill=tk.Y)

        self._status_bar = tk.Label(self.root, text="Status: Ready", anchor=tk.W,
                                     bg=DARK_MODE_THEME["status_bar_bg"],
                                     fg=DARK_MODE_THEME["status_bar_fg"])
        self._status_bar.pack(side=tk.BOTTOM, fill=tk.X)

    def _apply_theme(self):
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure(".", background=DARK_MODE_THEME["frame_bg"],
                        foreground=DARK_MODE_THEME["label_fg"])
        style.configure("TButton", background=DARK_MODE_THEME["accent"],
                        foreground=DARK_MODE_THEME["accent_fg"], borderwidth=1)
        style.map("TButton",
                  background=[("active", DARK_MODE_THEME["accent_active"])])
        style.configure("TEntry", fieldbackground=DARK_MODE_THEME["entry_bg"],
                        foreground=DARK_MODE_THEME["entry_fg"])

    # ---- generic helpers -------------------------------------------------
    def update_status(self, text):
        self._status_bar.config(text="Status: " + text)

    def _set_text(self, widget, text):
        widget.configure(state=tk.NORMAL)
        widget.delete("1.0", tk.END)
        widget.insert("1.0", text)
        widget.configure(state=tk.DISABLED)

    def set_preview(self, text):
        self._set_text(self.preview, text)

    def show_loaded(self):
        self.set_preview(self.base_content)

    def _log(self, text):
        self._log_buffer.append(text)
        if self._log_job is None:
            self._log_job = self.root.after(100, self._flush_log)

    def _flush_log(self):
        self._log_job = None
        if not self._log_buffer:
            return
        chunk = "\n".join(self._log_buffer)
        self._log_buffer[:] = []
        self.output_text.configure(state=tk.NORMAL)
        self.output_text.insert(tk.END, chunk + "\n")
        self.output_text.see(tk.END)
        self.output_text.configure(state=tk.DISABLED)

    def _clear_output(self):
        self._set_text(self.output_text, "")

    # ==================================================================
    # File handling
    # ==================================================================
    @staticmethod
    def _read_text_file(path):
        # newline="" preserves the original line endings exactly.
        # surrogateescape lets arbitrary bytes round-trip unchanged.
        handle = open(path, "r", encoding="utf-8", errors="surrogateescape",
                      newline="")
        try:
            return handle.read()
        finally:
            handle.close()

    @staticmethod
    def _write_text_file(path, content):
        handle = open(path, "w", encoding="utf-8", errors="surrogateescape",
                      newline="")
        try:
            handle.write(content)
        finally:
            handle.close()

    def load_case_file(self):
        initial = os.path.dirname(self.case_sif_path) if self.case_sif_path else None
        path = filedialog.askopenfilename(title="Load case.sif", initialdir=initial,
                                          filetypes=[("Elmer case", "*.sif"),
                                                   ("All files", "*.*")])
        if not path:
            self.update_status("Load cancelled")
            return
        try:
            content = self._read_text_file(path)
        except OSError as exc:
            messagebox.showerror("Load Error", str(exc))
            return

        self.case_sif_path = path
        self.base_content = content
        self.set_preview(content)

        self._cwd_entry.delete(0, tk.END)
        self._cwd_entry.insert(0, os.path.dirname(os.path.abspath(path)))

        filler = self.detect_filler_type(content) or "filler"
        self._filler_entry.delete(0, tk.END)
        self._filler_entry.insert(0, filler)
        self._sample_entry.delete(0, tk.END)
        self._sample_entry.insert(0, str(self.detect_sample_number(content, path)))

        self.build_token_rows(content)
        self.update_status("Loaded " + os.path.basename(path))
        self._save_settings()

    def reload_case_file(self):
        if not self.case_sif_path:
            messagebox.showinfo("No case.sif", "Load a case.sif first.")
            return
        if not os.path.isfile(self.case_sif_path):
            messagebox.showerror("Missing file", self.case_sif_path)
            return
        try:
            content = self._read_text_file(self.case_sif_path)
        except OSError as exc:
            messagebox.showerror("Reload Error", str(exc))
            return
        self.base_content = content
        self.set_preview(content)
        self.build_token_rows(content)
        self.update_status("Reloaded " + os.path.basename(self.case_sif_path))

    def save_backup_copy(self):
        """Explicit user action only - never used by the sweep itself."""
        if not self.base_content:
            messagebox.showinfo("Nothing to save", "Load a case.sif first.")
            return
        path = filedialog.asksaveasfilename(
            title="Save backup copy of case.sif",
            defaultextension=".sif", initialfile="case_backup.sif",
            filetypes=[("Elmer case", "*.sif"), ("All files", "*.*")])
        if not path:
            self.update_status("Backup cancelled")
            return
        try:
            self._write_text_file(path, self.base_content)
        except OSError as exc:
            messagebox.showerror("Save Error", str(exc))
            return
        self.update_status("Backup written: " + path)

    def browse_solver_cwd(self):
        path = filedialog.askdirectory(
            title="Select the folder holding case.sif and the mesh")
        if path:
            self._cwd_entry.delete(0, tk.END)
            self._cwd_entry.insert(0, path)
            self._save_settings()
            self.update_status("Solver cwd = " + path)

    def select_output_dir(self):
        path = filedialog.askdirectory(title="Select Output Directory")
        if path:
            self.output_dir = path
            self._output_var.set(path)
            self._save_settings()
            self.update_status("Output dir = " + path)

    # ==================================================================
    # Token discovery / parameter grid
    # ==================================================================
    def _token_regex(self, name):
        rx = self._re_cache.get(name)
        if rx is None:
            rx = build_token_regex(name)
            self._re_cache[name] = rx
        return rx

    def build_token_rows(self, content):
        found = scan_tokens(content)
        for child in self._token_body.inner.winfo_children():
            child.destroy()
        self.tokens = []

        ordered = []
        seen = set()
        for name, label, scale, _chk in KNOWN_TOKENS:
            if name in found:
                ordered.append((name, label, scale, True))
                seen.add(name)
        for name in sorted(found.keys()):
            if name not in seen:
                ordered.append((name, "(auto-detected)", 1.0, False))

        for name, label, scale, checked in ordered:
            raw = found[name]
            try:
                disp = fmt_value(float(raw) * scale)
            except ValueError:
                disp = raw

            row = tk.Frame(self._token_body.inner,
                           bg=DARK_MODE_THEME["card_bg"])
            row.pack(fill=tk.X, pady=1)

            chk = tk.BooleanVar(value=bool(checked))
            tk.Checkbutton(row, variable=chk,
                           bg=DARK_MODE_THEME["card_bg"],
                           fg=DARK_MODE_THEME["label_fg"],
                           activebackground=DARK_MODE_THEME["card_bg"],
                           activeforeground=DARK_MODE_THEME["label_fg"],
                           selectcolor=DARK_MODE_THEME["entry_bg"],
                           highlightthickness=0).grid(row=0, column=0, sticky=tk.W)

            var = tk.StringVar(value=disp)
            ttk.Entry(row, textvariable=var, width=16).grid(
                row=0, column=1, sticky=tk.E, padx=(4, 0))

            tk.Label(row, text="%s  -  %s" % (name, label),
                     bg=DARK_MODE_THEME["card_bg"],
                     fg=DARK_MODE_THEME["label_fg"], anchor=tk.W).grid(
                row=0, column=2, sticky=tk.W, padx=(8, 0))

            self.tokens.append({"name": name, "label": label, "scale": scale,
                               "check": chk, "value": var})

        missing = []
        for name, _label, _scale, _chk in KNOWN_TOKENS:
            if name not in found:
                missing.append(name)

        info = "Found %d parameter definition line(s) in the loaded file." % len(self.tokens)
        if missing:
            info = info + "\nNot present in this file (ignored): " + ", ".join(missing)
        self._token_info.config(text=info)
        self._token_body.inner.after_idle(self._token_body._sync_scrollregion)

    def _set_all_checks_true(self):
        for tok in self.tokens:
            tok["check"].set(True)

    def _set_all_checks_false(self):
        for tok in self.tokens:
            tok["check"].set(False)

    def add_custom_token(self):
        dlg = tk.Toplevel(self.root)
        dlg.title("Add token")
        dlg.configure(bg=DARK_MODE_THEME["frame_bg"])
        dlg.geometry("360x160")
        dlg.transient(self.root)

        tk.Label(dlg, text="Token name:", bg=DARK_MODE_THEME["frame_bg"],
                 fg=DARK_MODE_THEME["label_fg"]).grid(row=0, column=0, padx=8,
                                                     pady=8, sticky=tk.W)
        name_var = tk.StringVar()
        ttk.Entry(dlg, textvariable=name_var, width=22).grid(row=0, column=1,
                                                             padx=8, pady=8)

        tk.Label(dlg, text="Value written to the SIF:",
                 bg=DARK_MODE_THEME["frame_bg"],
                 fg=DARK_MODE_THEME["label_fg"]).grid(row=1, column=0, padx=8,
                                                     sticky=tk.W)
        val_var = tk.StringVar(value="0.0")
        ttk.Entry(dlg, textvariable=val_var, width=22).grid(row=1, column=1,
                                                            padx=8, pady=8)

        holder = {}

        def _ok(_event=None):
            name = name_var.get().strip()
            if not name:
                return
            for tok in self.tokens:
                if tok["name"] == name:
                    messagebox.showwarning("Duplicate",
                                          "Token already in the list.")
                    return
            try:
                val = float(val_var.get())
            except ValueError:
                messagebox.showerror("Bad value", "Value must be a number.")
                return
            holder["name"] = name
            holder["value"] = val
            dlg.destroy()

        ttk.Button(dlg, text="Add", command=_ok).grid(row=2, column=1,
                                                      sticky=tk.E, padx=8, pady=8)
        dlg.bind("<Return>", _ok)
        self.root.wait_window(dlg)

        name = holder.get("name")
        if name:
            self._append_token_row(name, holder.get("value", 0.0))

    def _append_token_row(self, name, file_value):
        row = tk.Frame(self._token_body.inner, bg=DARK_MODE_THEME["card_bg"])
        row.pack(fill=tk.X, pady=1)
        chk = tk.BooleanVar(value=True)
        tk.Checkbutton(row, variable=chk, bg=DARK_MODE_THEME["card_bg"],
                       fg=DARK_MODE_THEME["label_fg"],
                       activebackground=DARK_MODE_THEME["card_bg"],
                       activeforeground=DARK_MODE_THEME["label_fg"],
                       selectcolor=DARK_MODE_THEME["entry_bg"],
                       highlightthickness=0).grid(row=0, column=0, sticky=tk.W)
        var = tk.StringVar(value=fmt_value(file_value))
        ttk.Entry(row, textvariable=var, width=16).grid(row=0, column=1,
                                                        sticky=tk.E, padx=(4, 0))
        tk.Label(row, text="%s  -  (manual)" % name, bg=DARK_MODE_THEME["card_bg"],
                 fg=DARK_MODE_THEME["label_fg"], anchor=tk.W).grid(
            row=0, column=2, sticky=tk.W, padx=(8, 0))
        self.tokens.append({"name": name, "label": "(manual)", "scale": 1.0,
                            "check": chk, "value": var})
        self._log("Manual token added: %s (ignored if not found in the SIF)" % name)

    # ==================================================================
    # Parameter collection / validation
    # ==================================================================
    def collect_checked(self):
        vals = {}
        for tok in self.tokens:
            if not tok["check"].get():
                continue
            raw = tok["value"].get().strip()
            try:
                v = float(raw)
            except ValueError:
                raise ValueError("'%s' is not a number: %r" % (tok["name"], raw))
            scale = tok["scale"]
            if scale:
                v = v / scale          # GUI units -> file units
            vals[tok["name"]] = v

        if not vals:
            raise ValueError("No parameters are ticked - tick at least one.")
        self._validate(vals)
        return vals

    @staticmethod
    def _validate(vals):
        for key in ("eSS", "eNiTi", "eFill", "absorp"):
            if key in vals and not (0.0 <= vals[key] <= 1.0):
                raise ValueError("%s must be between 0 and 1 (got %g)"
                                 % (key, vals[key]))
        if "Plaser" in vals and vals["Plaser"] < 0:
            raise ValueError("Laser power must be non-negative")
        if "vscan" in vals and vals["vscan"] <= 0:
            raise ValueError("Scan speed must be positive")
        for key in ("hgap12", "hgap6", "hhit", "hlow"):
            if key in vals and vals[key] < 0:
                raise ValueError("%s must be non-negative" % key)

    def detect_filler_type(self, content):
        m = re.search(r"eFill|filler", content, re.IGNORECASE)
        if m:
            return m.group(0)
        return ""

    @staticmethod
    def detect_sample_number(content, path):
        m = re.search(r"(\d+)", os.path.basename(path))
        if m:
            return m.group(1)
        return "sample1"

    # ==================================================================
    # Queue
    # ==================================================================
    def add_to_queue(self):
        if not self.base_content:
            messagebox.showinfo("No case.sif", "Load a case.sif first.")
            return
        try:
            vals = self.collect_checked()
        except ValueError as exc:
            messagebox.showerror("Invalid parameter", str(exc))
            return
        self.queue.append(vals)
        self.update_queue_display()
        self.update_status("Queued run %d" % len(self.queue))

    def delete_selected(self):
        sel = list(self._queue_listbox.curselection())
        if not sel:
            return
        for i in reversed(sel):
            if 0 <= i < len(self.queue):
                del self.queue[i]
        self.update_queue_display()
        self.update_status("Queue: %d run(s)" % len(self.queue))

    def clear_queue(self):
        self.queue = []
        self.update_queue_display()
        self.update_status("Queue cleared")

    def cancel_running(self):
        if self.running:
            self.cancel_flag = True
            self.update_status("Cancelling (terminating current solver run)...")

    def update_queue_display(self):
        self._queue_listbox.delete(0, tk.END)
        for i, vals in enumerate(self.queue):
            items = []
            for key in sorted(vals.keys()):
                items.append("%s=%s" % (key, fmt_value(vals[key])))
            summary = ", ".join(items)
            if len(summary) > 110:
                summary = summary[:107] + "..."
            self._queue_listbox.insert(tk.END, "Run %d: %s" % (i + 1, summary))
        self._queue_status.config(text="Queue: %d run(s)" % len(self.queue))

    def preview_patch(self):
        """Show in the preview pane exactly what the next run would write."""
        if not self.base_content:
            messagebox.showinfo("No case.sif", "Load a case.sif first.")
            return
        try:
            vals = self.collect_checked()
        except ValueError as exc:
            messagebox.showerror("Invalid parameter", str(exc))
            return
        content = self.base_content
        report = []
        for name in sorted(vals.keys()):
            content, n = self._apply_token(content, name, vals[name])
            report.append("%s -> %s  (%d line(s))"
                          % (name, fmt_value(vals[name]), n))
        self.set_preview(content)

        problems = self._check_only_numbers_changed(self.base_content, content)
        if problems:
            self._log("!! STRUCTURE CHECK FAILED - preview not trusted:")
            for p in problems[:20]:
                self._log("   " + p)
        else:
            self._log("Structure check OK - only the ticked numbers differ.")

        self._log("Preview patch (nothing written to disk):\n  " +
                  "\n  ".join(report))
        self.update_status("Preview only - case.sif on disk unchanged")

    def run_queue(self):
        if self.running:
            messagebox.showwarning("Already Running", "A queue is already running.")
            return
        if not self.queue:
            messagebox.showinfo("Empty Queue", "Add at least one run to the queue.")
            return
        if not self.output_dir:
            messagebox.showwarning("No Output Dir", "Select an output directory first.")
            return
        if not self.case_sif_path:
            messagebox.showwarning(
                "No case.sif",
                "Load the case.sif you want to sweep first -\n"
                "the queue edits that file in place.")
            return
        if not os.path.isfile(self.case_sif_path):
            messagebox.showerror("Missing case.sif", self.case_sif_path)
            return
        if not self.tokens:
            messagebox.showinfo("Nothing to sweep",
                                "No parameters were detected in the file.")
            return

        cwd = self._cwd_entry.get().strip().strip('"')
        if not cwd:
            messagebox.showwarning(
                "No solver cwd",
                "Set the folder that contains case.sif and the mesh.")
            return
        if not os.path.isdir(cwd):
            messagebox.showerror("Bad cwd", "Solver cwd does not exist:\n" + cwd)
            return

        expected = os.path.join(cwd, os.path.basename(self.case_sif_path))
        if not os.path.isfile(expected):
            if not messagebox.askyesno(
                    "cwd check",
                    "No file named '%s' was found in:\n%s\n\nContinue anyway?"
                    % (os.path.basename(self.case_sif_path), cwd)):
                return

        if self._looks_like_missing_mesh(cwd):
            if not messagebox.askyesno(
                    "Mesh check",
                    "No obvious mesh file found in:\n%s\n\nContinue anyway?" % cwd):
                return

        try:
            cmd = self._build_solver_command()
        except FileNotFoundError as exc:
            messagebox.showerror("Solver not found", str(exc))
            return

        # ---- everything the worker needs is captured here, on the main thread
        plan = {
            "cwd": cwd,
            "sif": os.path.abspath(self.case_sif_path),
            "out": self.output_dir,
            "filler": self._filler_entry.get().strip() or "filler",
            "sample": self._sample_entry.get().strip() or "sample1",
            "restore": bool(self._restore_var.get()),
            "cmd": cmd,
            "base": self.base_content,
            "queue": [dict(v) for v in self.queue],
        }

        self.running = True
        self.cancel_flag = False
        thread = threading.Thread(target=self._run_queue_worker, args=(plan,))
        thread.daemon = True
        thread.start()

    @staticmethod
    def _looks_like_missing_mesh(cwd):
        try:
            names = [n.lower() for n in os.listdir(cwd)]
        except OSError:
            return True
        for n in names:
            if n.startswith("mesh") or n.endswith(".msh") or n.endswith(".grid"):
                return False
        return True

    # ==================================================================
    # Worker
    # ==================================================================
    def _run_queue_worker(self, plan):
        queue = plan["queue"]
        total = len(queue)
        success = 0
        cwd = plan["cwd"]
        sif_path = plan["sif"]
        base = plan["base"]
        cmd_template = plan["cmd"]

        for i in range(total):
            if self.cancel_flag:
                break
            run_no = i + 1
            vals = queue[i]

            self.root.after(0, self._set_queue_status,
                            "Running simulation %d/%d..." % (run_no, total))
            self.root.after(0, self._log, "=== Run %d/%d ===" % (run_no, total))
            self.root.after(0, self.update_status,
                            "Run %d/%d: starting" % (run_no, total))
            try:
                # ---- 1) patch ONLY the ticked numbers, in memory ----
                content = base
                changes = []
                missing = []
                for name in sorted(vals.keys()):
                    content, n = self._apply_token(content, name, vals[name])
                    if n == 0:
                        missing.append(name)
                    else:
                        changes.append("%s=%s" % (name, fmt_value(vals[name])))
                if missing:
                    self.root.after(
                        0, self._log,
                        "  !! token(s) not found in the SIF, left unchanged: " +
                        ", ".join(missing))
                self.root.after(0, self._log,
                                "  patched: " + (", ".join(changes) if changes else "(nothing)"))
                self.root.after(0, self.set_preview, content)

                # ---- 1b) hard guarantee: nothing but numbers may differ ----
                problems = self._check_only_numbers_changed(base, content)
                if problems:
                    self.root.after(
                        0, self._log,
                        "  !! STRUCTURE CHECK FAILED - queue aborted, "
                        "case.sif on disk NOT touched")
                    for p in problems[:20]:
                        self.root.after(0, self._log, "     " + p)
                    break

                # ---- 2) write that one file, in place ----
                self._write_text_file(sif_path, content)

                # ---- 3) run elmersolver on it, streaming output live ----
                rc = self._spawn_and_stream(cmd_template + [os.path.basename(sif_path)], cwd)

                if self.cancel_flag:
                    self.root.after(0, self.update_status, "Cancelled by user")
                    break

                # ---- 4) harvest ONLY .vtu / .pvd ----
                run_dir = os.path.join(plan["out"], plan["filler"],
                                       plan["sample"], "run_%03d" % run_no)
                if rc == 0:
                    moved = self._harvest_outputs(cwd, run_dir)
                    success += 1
                    self.root.after(0, self.update_status,
                                    "Run %d/%d OK (%d result file(s) -> %s)"
                                    % (run_no, total, moved, run_dir))
                else:
                    self.root.after(0, self._run_failed, run_no)
            except Exception as exc:                      # noqa: BLE001
                self.root.after(0, self._log,
                                "Run %d error: %s" % (run_no, exc))
                self.root.after(0, self._log, traceback.format_exc())
                self.root.after(0, self.update_status,
                                "Run %d error (see output pane)" % run_no)
            time.sleep(0.5)

        # ---- optional: put the pristine file back ----
        if plan["restore"] and base:
            try:
                self._write_text_file(sif_path, base)
                self.root.after(0, self._log, "Original case.sif values restored.")
            except OSError as exc:
                self.root.after(0, self._log,
                                "Could not restore case.sif: %s" % exc)

        self.running = False
        self.root.after(0, self.update_status,
                        "Completed %d/%d simulations under %s"
                        % (success, total, plan["out"]))
        self.root.after(0, lambda: messagebox.showinfo(
            "Queue Complete",
            "Processed %d/%d simulations%s" % (
                success, total,
                " (cancelled early)" if self.cancel_flag else "")))
        self.root.after(0, self.clear_queue)

    # ---- the one and only place where the SIF text is modified -------------
    def _apply_token(self, content, name, value):
        """
        Replace ONLY the number on the definition line(s) of `name`.

        The leading '$', the keyword name, the '=', every space and tab, any
        trailing '!' comment, the MATC expressions and the line endings of
        every line are copied through character for character.  Returns
        (new_text, n_matching_lines).
        """
        rx = self._token_regex(name)
        text = fmt_value(value)

        def _repl(match):
            # If the value already is what the file has, do not touch the
            # line at all - not even its formatting.
            old = match.group("val")
            try:
                if float(old) == float(value):
                    return match.group(0)
            except (TypeError, ValueError):
                pass
            return match.group("head") + text + match.group("tail")

        return rx.subn(_repl, content)

    @staticmethod
    def _check_only_numbers_changed(base, patched):
        """
        Safety net.  Compares the pristine text with the patched text line by
        line and strips every digit / sign / exponent marker away; whatever
        is left (the 'skeleton' of the file) must be identical.  Returns a
        list of complaints - empty list means the patch was clean.
        """
        problems = []
        skeleton_re = re.compile(r"[0-9eE+\-\.]")
        a = base.split("\n")
        b = patched.split("\n")
        if len(a) != len(b):
            problems.append("line count changed (%d -> %d)" % (len(a), len(b)))
            return problems
        for i, (la, lb) in enumerate(zip(a, b), start=1):
            if la == lb:
                continue
            if skeleton_re.sub("", la) != skeleton_re.sub("", lb):
                problems.append("line %d changed in more than its number:\n"
                               "       old: %r\n       new: %r" % (i, la, lb))
        return problems

    def _spawn_and_stream(self, cmd, cwd):
        flags = 0
        if os.name == "nt":
            flags |= getattr(subprocess, "CREATE_NO_WINDOW", 0)
        proc = subprocess.Popen(
            cmd, cwd=cwd,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            stdin=subprocess.DEVNULL,
            text=True, encoding="utf-8", errors="replace", bufsize=1,
            creationflags=flags)
        self.current_proc = proc
        terminated = False
        if proc.stdout is not None:
            for line in proc.stdout:
                self.root.after(0, self._log, line.rstrip("\n"))
                if self.cancel_flag and not terminated:
                    terminated = True
                    try:
                        proc.terminate()
                    except OSError:
                        pass
        rc = proc.wait()
        self.current_proc = None
        return rc

    def _run_failed(self, n):
        self.update_status("Run %d FAILED - see solver output pane" % n)

    def _set_queue_status(self, text):
        self._queue_status.config(text="Queue: " + text)

    def _build_solver_command(self):
        """Resolve the solver executable; raise FileNotFoundError if unusable."""
        raw = self._solver_entry.get().strip().strip('"')
        base = []
        if raw:
            if os.path.isfile(raw):
                base = [raw]
            else:
                found = shutil.which(raw)
                if found:
                    base = [found]
                elif os.path.dirname(raw):
                    raise FileNotFoundError("No such solver file: " + raw)
                else:
                    raise FileNotFoundError(
                        "'%s' not found on PATH. Enter the full path, e.g. "
                        "C:\\Elmer\\bin\\elmersolver.exe" % raw)
        else:
            found = shutil.which("elmersolver")
            if not found:
                raise FileNotFoundError("'elmersolver' not found on PATH.")
            base = [found]

        extra = self._args_entry.get().strip()
        if extra:
            base.extend(extra.split())
        return base

    def _harvest_outputs(self, cwd, run_dir):
        """Move ONLY .vtu/.pvd result files out of the solver's cwd."""
        moved = 0
        try:
            os.makedirs(run_dir)
        except OSError:
            try:
                os.makedirs(run_dir)
            except OSError:
                return 0
        try:
            entries = sorted(os.listdir(cwd))
        except OSError:
            return 0
        for name in entries:
            src = os.path.join(cwd, name)
            if not os.path.isfile(src):
                continue
            ext = os.path.splitext(name)[1].lower()
            if ext not in RESULT_EXTS:
                continue
            dst = os.path.join(run_dir, name)
            try:
                if os.path.exists(dst):
                    os.remove(dst)
                shutil.move(src, dst)
                moved += 1
            except (OSError, shutil.Error):
                pass
        return moved

    # ==================================================================
    # Settings / shutdown
    # ==================================================================
    def _save_settings(self):
        try:
            params = {}
            for tok in self.tokens:
                params[tok["name"]] = tok["value"].get()
            data = {
                "output_dir": self.output_dir,
                "case_sif": self.case_sif_path,
                "solver_cwd": self._cwd_entry.get(),
                "solver": self._solver_entry.get(),
                "solver_args": self._args_entry.get(),
                "filler": self._filler_entry.get(),
                "sample": self._sample_entry.get(),
                "restore_after": bool(self._restore_var.get()),
                "params": params,
            }
            handle = open(SETTINGS_FILE, "w", encoding="utf-8")
            try:
                json.dump(data, handle, indent=4)
            finally:
                handle.close()
        except (OSError, ValueError, TypeError):
            pass

    def _load_settings(self):
        try:
            handle = open(SETTINGS_FILE, "r", encoding="utf-8")
            try:
                data = json.load(handle)
            finally:
                handle.close()
        except (OSError, ValueError):
            return
        if not isinstance(data, dict):
            return

        self.output_dir = data.get("output_dir") or None
        if self.output_dir:
            self._output_var.set(self.output_dir)
        self.case_sif_path = data.get("case_sif") or None

        pairs = (("solver", self._solver_entry),
                 ("solver_args", self._args_entry),
                 ("solver_cwd", self._cwd_entry),
                 ("filler", self._filler_entry),
                 ("sample", self._sample_entry))
        for key, widget in pairs:
            val = data.get(key)
            if val is not None:
                widget.delete(0, tk.END)
                widget.insert(0, str(val))

        self._restore_var.set(bool(data.get("restore_after", False)))
        saved = data.get("params")
        if isinstance(saved, dict):
            self._saved_params = saved

        if self.case_sif_path and os.path.isfile(self.case_sif_path):
            try:
                content = self._read_text_file(self.case_sif_path)
                self.base_content = content
                self.set_preview(content)
                self.build_token_rows(content)
                self._restore_saved_params()
                self.update_status("Loaded " + os.path.basename(self.case_sif_path))
            except OSError:
                pass

    def _restore_saved_params(self):
        saved = self._saved_params
        if not saved:
            return
        for tok in self.tokens:
            val = saved.get(tok["name"])
            if val is None:
                continue
            try:
                fval = float(val)
                tok["value"].set(fmt_value(fval * tok["scale"]))
            except (TypeError, ValueError):
                tok["value"].set(str(val))

    def _on_close(self):
        if self.running:
            if not messagebox.askyesno(
                    "Queue running", "A sweep is still running. Abort and exit?"):
                return
            self.cancel_flag = True
        proc = self.current_proc
        if proc is not None and proc.poll() is None:
            try:
                proc.terminate()
            except OSError:
                pass
        self._save_settings()
        self.root.after(200, self.root.destroy)


# ----------------------------------------------------------------------
# Entry point
# ----------------------------------------------------------------------
def _main():
    try:
        app = ElmerAutomationApp()
    except tk.TclError:
        raise
    app.root.mainloop()


if __name__ == "__main__":
    _main()
