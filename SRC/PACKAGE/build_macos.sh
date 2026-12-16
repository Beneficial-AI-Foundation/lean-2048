#!/bin/bash
# Build Lean2048-macos-arm64.zip (holds "Lean 2048.app") from pinned sources, without network access.
#
#   bash SRC/PACKAGE/build_macos.sh <sources> <out>
#
# <sources>  the archives named in veriapps-build.toml, as <sources>/<name>/<file> or <sources>/<file>
# Needs the Xcode Command Line Tools and Lean ($LEAN_TOOLCHAIN, default: where elan puts it).
# The app is signed ad hoc, which is no identity: whoever releases it signs it.
set -euo pipefail
[ $# = 2 ] || { echo "usage: bash SRC/PACKAGE/build_macos.sh <sources> <out>" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd -P); deps=$(cd "$1" && pwd -P); mkdir -p "$2"; out=$(cd "$2" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
lean=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-$(git -C "$root" log -1 --format=%ct)}
export TZ=UTC LC_ALL=C LANG=C PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1 PATH=/usr/bin:/bin:/usr/sbin:/sbin
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC CXX TCL_LIBRARY TK_LIBRARY
jobs=${JOBS:-$(sysctl -n hw.ncpu)}

work=$(cd "$(mktemp -d "${TMPDIR:-/tmp}/lean2048.XXXXXX")" && pwd -P)
trap 'rm -rf "$work"' EXIT
# The folder differs from build to build, so it must not get into the result: it is written as /build,
# and Tcl/Tk are configured for a fixed place and installed elsewhere.
flags="-g0 -ffile-prefix-map=$work=/build"
place=/opt/lean2048-tcltk; tcltk=$work/stage$place; compat=$work/compat
mkdir -p "$compat/licenses"

unpack() {  # name, file, sha256
    local path=$deps/$1/$2; [ -f "$path" ] || path=$deps/$2
    echo "$3  $path" | shasum -a 256 -c -
    mkdir -p "$work/$1"; tar -xf "$path" -C "$work/$1" --strip-components=1
}
unpack tcl tcl9.0.4-src.tar.gz d0aed49230bc02a65c1e0229e65f34590a4b037ec40d546f32573b467f7551ea
unpack tk tk9.0.4-src.tar.gz d7a146d2917eb8b5cc95276dbf0e3d03c7464d2b19c1675357857c989301dbb4
unpack gmp gmp-6.3.0.tar.xz a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
unpack libuv libuv-v1.53.0-dist.tar.gz 21425fa398be98b51181a1885df31428092d5435c4373a396351e427322e5f1b

rm -rf "$work/tcl/pkgs/"*   # the extra packages in the Tcl archive are not used
(cd "$work/tcl/unix"
 ./configure --prefix=$place --disable-zipfs --without-system-libtommath CFLAGS="$flags" LDFLAGS="-Wl,-S"
 make -j"$jobs"; make install-binaries install-libraries install-headers DESTDIR="$work/stage")
(cd "$work/tk/unix"
 ./configure --prefix=$place --disable-zipfs --enable-aqua --with-tcl="$work/tcl/unix" CFLAGS="$flags" LDFLAGS="-Wl,-S"
 make -j"$jobs"; make install-binaries install-libraries install-headers DESTDIR="$work/stage")
for library in libtcl9.0.dylib libtcl9tk9.0.dylib; do
    chmod u+w "$tcltk/lib/$library"
    install_name_tool -id "@rpath/$library" "$tcltk/lib/$library"
    strip -S "$tcltk/lib/$library"
done
mkdir -p "$tcltk/licenses"
cp "$work/tcl/license.terms" "$tcltk/licenses/Tcl-license.txt"
cp "$work/tk/license.terms" "$tcltk/licenses/Tk-license.txt"

# Lean's own copies of these two are made for a newer macOS.
(cd "$work/gmp"
 ./configure --build=aarch64-apple-darwin --host=aarch64-apple-darwin --prefix="$work/gmp-done" \
     --enable-static --disable-shared CFLAGS="-O2 $flags"
 make -j"$jobs"; make install)
(cd "$work/libuv"
 ./configure --prefix="$work/libuv-done" --enable-static --disable-shared CFLAGS="-O2 $flags"
 make -j"$jobs"; make install)
cp "$work/gmp-done/lib/libgmp.a" "$work/libuv-done/lib/libuv.a" "$compat/"
for text in COPYING COPYING.LESSERv3 COPYINGv2; do cp "$work/gmp/$text" "$compat/licenses/GMP-$text.txt"; done
for text in LICENSE LICENSE-extra; do cp "$work/libuv/$text" "$compat/licenses/libuv-$text.txt"; done

zip=$out/Lean2048-macos-arm64.zip
python3 "$here/package.py" --toolchain "$lean" --tcltk "$tcltk" --compat "$compat" --out "$zip"
# The app must come out of the zip as it went in, with a signature that fits.
/usr/bin/ditto -x -k "$zip" "$work/unpacked"
diff -r "$root/build/Lean 2048.app" "$work/unpacked/Lean 2048.app"
codesign --verify --deep --strict "$work/unpacked/Lean 2048.app"
shasum -a 256 "$zip"
