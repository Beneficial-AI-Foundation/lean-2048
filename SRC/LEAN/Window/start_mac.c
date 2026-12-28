/* Where the Mac program starts. lean-gtk's own main first starts AppKit and runs our program when macOS says that the app
   has launched, which never happens without a screen. So the options that only print or play a script, as in the tests of
   the build, go to our program directly. The window, and --measure, which also opens it, take lean-gtk's way. */
#include <string.h>

int main(int argc, char **argv);                    /* lean-gtk, c/macos/lgtk_appkit.m */
int lgtk_appkit_client_main(int argc, char **argv); /* ours, apps/Lean2048Mac.lean */

int lean2048_start(int argc, char **argv) {
    int window = argc < 2 || strcmp(argv[1], "--measure") == 0;
    return window ? main(argc, argv) : lgtk_appkit_client_main(argc, argv);
}
