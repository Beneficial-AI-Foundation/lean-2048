import Window.Mac

def main (args : List String) : IO UInt32 := Lean2048.Window.mainWith Lean2048.Window.runMac args
