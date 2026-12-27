#!/bin/bash
# Build the Mac app with its window on lean-gtk: bash SRC/LEAN/macos.sh [FOLDER], by default SRC/LEAN/.lake/build/macos.
# Needs an Apple silicon Mac with the Xcode Command Line Tools and Lean. The app is signed ad hoc and is for trying out:
# the released app is still made by SRC/PACKAGE/build_macos.sh, with Tcl/Tk.
set -euo pipefail
[ "$(uname -s)" = Darwin ] || { echo "macos.sh: needs a Mac" >&2; exit 1; }
cd "$(dirname "$0")"
out=${1:-.lake/build/macos}
export MACOSX_DEPLOYMENT_TARGET=14.0
lake build Window LeanGtk
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
# lean-gtk's AppKit code has the program's main and calls ours, so its own script links the program.
gtk=$(lake env printenv LEAN_PATH | tr ':' '\n' | grep '/lean-gtk/' | head -1); gtk=${gtk%%/.lake/build/*}
[ -f "$gtk/scripts/macos-lean.sh" ] || gtk=$PWD/.lake/packages/lean-gtk
lake env lean -c "$work/root.c" apps/Lean2048Mac.lean
"$gtk/scripts/macos-lean.sh" "$work/root.c" "$work/lean-2048" \
    "$(lake query Window:static)" "$(lake query CODE:static)" "$(lake query LeanGtk:static)"
app="$out/Lean 2048.app"
rm -rf "$app"; mkdir -p "$app/Contents/MacOS" "$app/Contents/Resources/fonts"
cp "$work/lean-2048" "$app/Contents/MacOS/"
cp ../../assets/fonts/ClearSans-*.ttf "$app/Contents/Resources/fonts/"
cp ../../assets/icon/lean-2048.icns "$app/Contents/Resources/"
version=$(sed -n 's/^version = "\(.*\)"/\1/p' lakefile.toml)
cat > "$app/Contents/Info.plist" <<END
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
  <key>CFBundleName</key><string>Lean 2048</string>
  <key>CFBundleIdentifier</key><string>org.veriapps.lean-2048.preview</string>
  <key>CFBundleExecutable</key><string>lean-2048</string>
  <key>CFBundleIconFile</key><string>lean-2048</string>
  <key>CFBundlePackageType</key><string>APPL</string>
  <key>CFBundleShortVersionString</key><string>$version</string>
  <key>CFBundleVersion</key><string>$version</string>
  <key>LSMinimumSystemVersion</key><string>14.0</string>
  <key>NSHighResolutionCapable</key><true/>
</dict></plist>
END
codesign --force --sign - "$app"
echo "$app"
