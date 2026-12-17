/*
 * The window layer of Lean 2048: starts Lean and Tcl/Tk and passes messages between them.
 *
 * There is no game logic here. The window script (window.tcl) reports a key, a click or a tick of
 * its timer with the command `report`; this file hands the text to the Lean function
 * `lean2048_report` (SRC/LEAN/CODE/Main.lean) and runs the drawing commands it answers with.
 *
 * Built the same way on macOS, Linux and Windows. Files next to the program:
 *   macOS    Lean 2048.app/Contents/Resources/   Linux  share/lean-2048/   Windows  lib\
 * each with tcl9.0, tk9.0, tcl9, fonts and window.tcl.
 */
#include <lean/lean.h>
#include <tcl.h>
#include <tk.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#include <windows.h>
#define RESOURCES "/lib"
#elif defined(__APPLE__)
#include <CoreFoundation/CoreFoundation.h>
#include <CoreText/CoreText.h>
#define RESOURCES "/../Resources"
#else
#include <fontconfig/fontconfig.h>
#define RESOURCES "/../share/lean-2048"
#endif

#define VERSION "0.1.1"

/* From Lean: the compiled CODE/Main.lean and its three entry points. */
void lean_initialize_runtime_module(void);
lean_object *initialize_lean2048_CODE_Main(uint8_t builtin);
lean_object *lean2048_start(void);
lean_object *lean2048_report(lean_object *text);
lean_object *lean2048_headless(void);

/* What --help prints. */
static const char *const USAGE =
  "Lean 2048 " VERSION ": the number puzzle 2048, with rules that are proved in Lean 4.\n"
  "\n"
  "Usage: lean-2048 [--help | -h | --version]   (Lean2048 in the Mac app, Lean2048.exe on Windows)\n"
  "\n"
  "Without an option the game opens in a window. Arrow keys, W A S D or H J K L move the tiles,\n"
  "R starts a new game at once, F1 shows the version (on the Mac: the app menu). The game is saved\n"
  "after every move.\n"
  "\n"
  "  --help      show this text\n"
  "  --version   show the version\n"
  "  --headless  play a script from standard input, without a window (for SRC/TEST)\n";

/* Write a text for the command line. A Windows program with a window has no console of its own: it writes to the
 * console it was started from, or shows the text in a message box if there is none. */
static void say(FILE *stream, const char *text) {
#if defined(_WIN32)
  HANDLE handle = GetStdHandle(stream == stderr ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);
  if (handle == NULL || handle == INVALID_HANDLE_VALUE || GetFileType(handle) == FILE_TYPE_UNKNOWN) {
    if (AttachConsole(ATTACH_PARENT_PROCESS) && freopen("CONOUT$", "w", stream)) {
      fputs("\n", stream);
    } else {
      MessageBoxA(NULL, text, "Lean 2048", MB_OK | (stream == stderr ? MB_ICONERROR : MB_ICONINFORMATION));
      return;
    }
  }
#endif
  fputs(text, stream);
  fflush(stream);
}

static int fail(const char *what) {
  fprintf(stderr, "Lean 2048: %s\n", what);
#if defined(_WIN32)
  MessageBoxA(NULL, what, "Lean 2048", MB_OK | MB_ICONERROR);
#endif
  return 1;
}

/* Run the commands in Lean's answer. */
static int run_answer(Tcl_Interp *tcl, lean_object *answer) {
  if (!lean_io_result_is_ok(answer)) {
    lean_io_result_show_error(answer);
    lean_dec(answer);
    Tcl_SetObjResult(tcl, Tcl_NewStringObj("the game reported an error", -1));
    return TCL_ERROR;
  }
  lean_object *text = lean_io_result_get_value(answer);
  int code = Tcl_EvalEx(tcl, lean_string_cstr(text), (Tcl_Size)lean_string_size(text) - 1,
                        TCL_EVAL_GLOBAL);
  lean_dec(answer);
  return code;
}

/* `report <text>`: what happened in the window. */
static int report_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data;
  if (count != 2) {
    Tcl_WrongNumArgs(tcl, 1, words, "text");
    return TCL_ERROR;
  }
  return run_answer(tcl, lean2048_report(lean_mk_string(Tcl_GetString(words[1]))));
}

/* `begin`: the window is ready. */
static int begin_command(void *data, Tcl_Interp *tcl, int count, Tcl_Obj *const words[]) {
  (void)data; (void)count; (void)words;
  return run_answer(tcl, lean2048_start());
}

/* Make the font files usable in this program only. */
static void load_font(const char *path) {
#if defined(_WIN32)
  wchar_t wide[2048];
  if (MultiByteToWideChar(CP_UTF8, 0, path, -1, wide, 2048) > 0)
    AddFontResourceExW(wide, FR_PRIVATE, NULL);
#elif defined(__APPLE__)
  CFURLRef url = CFURLCreateFromFileSystemRepresentation(NULL, (const UInt8 *)path,
                                                         (CFIndex)strlen(path), false);
  if (url) {
    CTFontManagerRegisterFontsForURL(url, kCTFontManagerScopeProcess, NULL);
    CFRelease(url);
  }
#else
  FcConfigAppFontAddFile(NULL, (const FcChar8 *)path);
#endif
}

/* Our own files, not those of another Tcl/Tk on this computer. */
static void set_environment(const char *name, const char *value) {
#if defined(_WIN32)
  _putenv_s(name, value);
#else
  setenv(name, value, 1);
#endif
}

static int run_window(const char *program) {
  Tcl_FindExecutable(program);
  const char *found = Tcl_GetNameOfExecutable();
  if (!found) return fail("cannot find the program's own folder");

  char folder[4096], path[4400];
  if (strlen(found) >= sizeof folder) return fail("the path of the program is too long");
  strcpy(folder, found);
#if !defined(_WIN32)
  /* Through a symbolic link (/usr/bin/lean-2048) to the real place. */
  char *real = realpath(found, NULL);
  if (real && strlen(real) < sizeof folder) strcpy(folder, real);
  free(real);
#endif
  char *end = folder;
  for (char *p = folder; *p; p++) if (*p == '/' || *p == '\\') end = p;
  *end = 0;

  snprintf(path, sizeof path, "%s" RESOURCES "/fonts/ClearSans-Bold.ttf", folder);
  load_font(path);
  snprintf(path, sizeof path, "%s" RESOURCES "/fonts/ClearSans-Regular.ttf", folder);
  load_font(path);
  snprintf(path, sizeof path, "%s" RESOURCES "/tcl9.0", folder);
  set_environment("TCL_LIBRARY", path);
  snprintf(path, sizeof path, "%s" RESOURCES "/tk9.0", folder);
  set_environment("TK_LIBRARY", path);
  snprintf(path, sizeof path, "%s" RESOURCES "/window.tcl", folder);

  Tcl_Interp *tcl = Tcl_CreateInterp();
  /* Without a startup script Tk on macOS would open an interactive console. */
  Tcl_SetStartupScript(Tcl_NewStringObj(path, -1), "utf-8");
  Tcl_SetVar2(tcl, "tcl_interactive", NULL, "0", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(tcl, "argv0", NULL, "Lean 2048", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(tcl, "argc", NULL, "0", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(tcl, "argv", NULL, "", TCL_GLOBAL_ONLY);
  Tcl_SetVar2(tcl, "version", NULL, VERSION, TCL_GLOBAL_ONLY);
  if (Tcl_Init(tcl) != TCL_OK || Tk_Init(tcl) != TCL_OK) return fail(Tcl_GetStringResult(tcl));
  Tcl_CreateObjCommand(tcl, "begin", begin_command, NULL, NULL);
  Tcl_CreateObjCommand(tcl, "report", report_command, NULL, NULL);
  if (Tcl_EvalFile(tcl, path) != TCL_OK) return fail(Tcl_GetStringResult(tcl));
  Tk_MainLoop();
  return 0;
}

int main(int argc, char **argv) {
#if defined(_WIN32)
  SetProcessDpiAwarenessContext(DPI_AWARENESS_CONTEXT_SYSTEM_AWARE);
#endif
  /* At most one option. An older macOS adds -psn_... when the Finder starts an app. */
  const char *option = NULL;
  int options = 0;
  for (int i = 1; i < argc; i++) {
#if defined(__APPLE__)
    if (strncmp(argv[i], "-psn_", 5) == 0) continue;
#endif
    if (options++ == 0) option = argv[i];
  }
  int headless = options == 1 && strcmp(option, "--headless") == 0;
  if (options == 1 && (strcmp(option, "--help") == 0 || strcmp(option, "-h") == 0
#if defined(_WIN32)
                       || strcmp(option, "/?") == 0
#endif
                       )) {
    say(stdout, USAGE);
    return 0;
  }
  if (options == 1 && strcmp(option, "--version") == 0) {
    say(stdout, "Lean 2048 " VERSION "\n");
    return 0;
  }
  if (options > 0 && !headless) {
    char text[2048];
    if (options == 1)
      snprintf(text, sizeof text, "Lean 2048: unknown option \"%s\"\n\n%s", option, USAGE);
    else
      snprintf(text, sizeof text, "Lean 2048: give at most one option\n\n%s", USAGE);
    say(stderr, text);
    return 2;
  }
  lean_initialize_runtime_module();
  lean_object *ready = initialize_lean2048_CODE_Main(1);
  if (!lean_io_result_is_ok(ready)) {
    lean_io_result_show_error(ready);
    return 1;
  }
  lean_dec_ref(ready);
  lean_io_mark_end_initialization();
  lean_init_task_manager();
  if (headless) {
    lean_object *done = lean2048_headless();
    int ok = lean_io_result_is_ok(done);
    if (!ok) lean_io_result_show_error(done);
    lean_dec(done);
    return ok ? 0 : 1;
  }
  return run_window(argv[0]);
}
