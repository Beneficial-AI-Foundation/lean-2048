"""Play in the real window on macOS or Windows and keep pictures of the screen.

    python3 SRC/GUI/test/window.py PROGRAM PICTURES

PROGRAM is the program itself (on a Mac the file in Contents/MacOS). Needs a screen, and on a Mac the permission to send
keys and to record the screen, which the machines of GitHub Actions give.
"""
import pathlib
import subprocess
import sys
import tempfile
import time

program, pictures = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2])
pictures.mkdir(parents=True, exist_ok=True)
MAC = sys.platform == "darwin"
NEW_GAME = (47562, 14000)  # hundredths of the usual window: inside the button "New Game", see `newGameButton` in CODE/Draw.lean


def need(ok, what):
    if not ok:
        raise SystemExit(f"window.py: {what}")


def until(what, test, seconds=20):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        need(process.poll() is None, f"{what}: the program ended with {process.poll()}")
        if value := test():
            return value
        time.sleep(0.1)
    raise SystemExit(f"window.py: timeout: {what}")


if MAC:
    def script(text):
        done = subprocess.run(["osascript", "-e", text], capture_output=True, text=True, timeout=60)
        if done.returncode:
            print("osascript:", text, "->", done.stderr.strip(), flush=True)
            return None
        return done.stdout.strip()

    def tell(text):
        return script(f'tell application "System Events" to tell (first process whose unix id is {process.pid}) to {text}')

    def place():
        answer = tell("get {position, size} of window 1")
        return [int(n) for n in answer.split(",")] if answer else None

    TITLE = 28  # The title bar, in points.

    def content():
        x, y, w, h = place()
        return x, y + TITLE, w, h - TITLE

    KEYS = {"left": 123, "right": 124, "down": 125, "up": 126, "f1": 122}

    def key(name):
        script(f'tell application "System Events" to key code {KEYS[name]}')

    def click(x, y):
        subprocess.run(["osascript", "-l", "JavaScript", "-e", f"""
            ObjC.import("CoreGraphics");
            for (const kind of [5, 1, 2]) {{  // move, press, release
                $.CGEventPost(0, $.CGEventCreateMouseEvent(null, kind, $.CGPointMake({x}, {y}), 0));
                delay(0.1);
            }}"""], check=True, timeout=60)

    def front():
        tell("set frontmost to true")

    def shot(name):
        subprocess.run(["screencapture", "-x", str(pictures / (name + ".png"))], check=True)

    def close():
        script('tell application "System Events" to keystroke "q" using command down')
else:
    import ctypes
    import ctypes.wintypes as w
    user = ctypes.WinDLL("user32")
    user.FindWindowW.restype = w.HWND
    user.FindWindowW.argtypes = [w.LPCWSTR, w.LPCWSTR]
    for name in ("GetClientRect", "ClientToScreen", "SetForegroundWindow", "PostMessageW", "GetDpiForWindow"):
        getattr(user, name).argtypes = [w.HWND] + {"GetClientRect": [ctypes.c_void_p], "ClientToScreen": [ctypes.c_void_p],
                                                   "PostMessageW": [w.UINT, w.WPARAM, w.LPARAM]}.get(name, [])
    user.SetProcessDpiAwarenessContext.argtypes = [ctypes.c_void_p]
    user.SetProcessDpiAwarenessContext(ctypes.c_void_p(-4))

    def window():
        return user.FindWindowW("LeanGtkWindow", "Lean 2048")

    def place():
        return content() if window() else None

    def content():
        size, corner = w.RECT(), w.POINT()
        user.GetClientRect(window(), ctypes.byref(size))
        user.ClientToScreen(window(), ctypes.byref(corner))
        return corner.x, corner.y, size.right, size.bottom

    KEYS = {"left": 0x25, "up": 0x26, "right": 0x27, "down": 0x28, "f1": 0x70}

    def key(name):
        extended = 0 if name == "f1" else 1
        code = user.MapVirtualKeyW(KEYS[name], 0)
        user.keybd_event(KEYS[name], code, extended, 0)
        user.keybd_event(KEYS[name], code, extended | 2, 0)

    def click(x, y):
        user.SetCursorPos(x, y)
        time.sleep(0.1)
        user.mouse_event(2, 0, 0, 0, 0)
        user.mouse_event(4, 0, 0, 0, 0)

    def front():
        user.SetForegroundWindow(window())

    def shot(name):
        path = str((pictures / (name + ".png")).resolve())
        subprocess.run(["powershell", "-NoProfile", "-Command",
                        "Add-Type -AssemblyName System.Windows.Forms, System.Drawing;"
                        "$b = [Windows.Forms.Screen]::PrimaryScreen.Bounds;"
                        "$p = New-Object Drawing.Bitmap $b.Width, $b.Height;"
                        "[Drawing.Graphics]::FromImage($p).CopyFromScreen($b.Location, [Drawing.Point]::Empty, $b.Size);"
                        f"$p.Save('{path}')"], check=True)

    def close():
        user.PostMessageW(window(), 0x10, 0, 0)

data = pathlib.Path(tempfile.mkdtemp())
saved = data / "game.txt"
import os  # noqa: E402
process = subprocess.Popen([str(program)], env=dict(os.environ, LEAN2048_DATA=str(data)))
try:
    until("a window", place)
    until("a saved game", saved.exists)
    time.sleep(2)
    front()
    x, y, width, height = content()
    print(f"content {width}x{height} at {x},{y}", flush=True)
    need(abs(width * 816 - height * 580) <= 2 * 816, f"wrong shape: {width}x{height}")
    shot("1-start")
    game = saved.read_text()
    for name in ("left", "up", "right", "down") * 6:
        key(name)
        time.sleep(0.3)
    need(saved.read_text() != game, "the keys did not change the saved game")
    shot("2-played")
    game = saved.read_text()
    click(x + NEW_GAME[0] * width // 58000, y + NEW_GAME[1] * height // 81600)
    until("a new game after the click", lambda: saved.read_text() != game)
    time.sleep(1)
    shot("3-new-game")
    key("f1")
    time.sleep(1)
    shot("4-about")
    key("f1")
    if MAC:
        game = saved.read_text()
        for name in ("left", "right") * 3:  # One of them always moves something in a new game.
            key(name)
            time.sleep(0.3)
        played = saved.read_text()
        need(played != game, "the keys did not change the game after About")
        def middle(what):
            x, y, w, h = [int(n) for n in tell(f"get {{position, size}} of {what}").split(",")]
            return x + w // 2, y + h // 2

        click(*middle('menu bar item "Game" of menu bar 1'))
        time.sleep(1)
        shot("5-menu")
        click(*middle('menu item "New Game" of menu 1 of menu bar item "Game" of menu bar 1'))
        until("a new game from the menu", lambda: saved.read_text() != played)
        print("resizable:", tell('get value of attribute "AXFullScreenButton" of window 1 is not missing value'),
              flush=True)
    close()
    need(process.wait(timeout=20) == 0, f"exit status {process.returncode}")
    print("window.py: start, keys, click, About, closing: OK")
finally:
    try:
        shot("9-last")
    finally:
        if process.poll() is None:
            process.kill()
