#!/bin/bash
# Build Lean2048-linux-x86_64.tar.gz from pinned sources, without network access.
#
#   bash SRC/PACKAGE/build_linux.sh <sources> <out>
#
# <sources>  the Tcl and Tk archives named in veriapps-build.toml, as <sources>/<name>/<file> or <sources>/<file>
# Needs gcc, make, python3 and the headers of X11 and Xft (Debian 12: libx11-dev, libxft-dev).
# Lean is taken from $LEAN_TOOLCHAIN (default /opt/lean), Tcl/Tk is built in $WORK (default /build).
set -euo pipefail
[ $# = 2 ] || { echo "usage: bash SRC/PACKAGE/build_linux.sh <sources> <out>" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd -P); deps=$(cd "$1" && pwd -P); mkdir -p "$2"; out=$(cd "$2" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
lean=${LEAN_TOOLCHAIN:-/opt/lean}; work=${WORK:-/build}; jobs=$(nproc)
export TZ=UTC LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
export SOURCE_DATE_EPOCH=${SOURCE_DATE_EPOCH:-$(git -C "$root" log -1 --format=%ct)}

unpack() {  # name, file, sha256
    local path=$deps/$1/$2; [ -f "$path" ] || path=$deps/$2
    echo "$3  $path" | sha256sum -c -
    rm -rf "${work:?}/$1"; mkdir -p "$work/$1"
    tar -xf "$path" -C "$work/$1" --strip-components=1
}
unpack tcl tcl9.0.4-src.tar.gz d0aed49230bc02a65c1e0229e65f34590a4b037ec40d546f32573b467f7551ea
unpack tk tk9.0.4-src.tar.gz d7a146d2917eb8b5cc95276dbf0e3d03c7464d2b19c1675357857c989301dbb4

rm -rf "$work/tcl/pkgs/"* "$work/tcltk"   # the extra packages in the Tcl archive are not used
(cd "$work/tcl/unix"
 ./configure --prefix="$work/tcltk" --disable-zipfs --without-system-libtommath
 make -j"$jobs"; make install-binaries install-libraries install-headers)
(cd "$work/tk/unix"
 ./configure --prefix="$work/tcltk" --with-tcl="$work/tcltk/lib" --disable-zipfs --enable-xft --disable-xss
 make -j"$jobs"; make install-binaries install-libraries install-headers)
mkdir -p "$work/tcltk/licenses"
cp "$work/tcl/license.terms" "$work/tcltk/licenses/Tcl-license.txt"
cp "$work/tk/license.terms" "$work/tcltk/licenses/Tk-license.txt"

python3 "$here/package.py" --toolchain "$lean" --tcltk "$work/tcltk" --out "$out/Lean2048-linux-x86_64.tar.gz"
sha256sum "$out/Lean2048-linux-x86_64.tar.gz"
