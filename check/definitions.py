"""Compares the three copied definitions with the current file of google-deepmind/formal-conjectures.
Usage: python3 check/definitions.py [path to a local Chapter17.lean]    (without a path it is downloaded)"""
import pathlib, re, sys, urllib.request

URL = ("https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/"
       "FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean")
NAMES = ["IsSelection", "HasSelection", "finiteFamily"]

def definition(text, name):
    m = re.search(rf"^def {name}\b.*?(?=\n\s*\n)", text, re.S | re.M)
    return re.sub(r"\s+", " ", m.group(0)).strip() if m else None

here = (pathlib.Path(__file__).parent.parent / "ZeroDimensional.lean").read_text(encoding="utf-8")
there = (pathlib.Path(sys.argv[1]).read_text(encoding="utf-8") if len(sys.argv) > 1
         else urllib.request.urlopen(URL, timeout=30).read().decode("utf-8"))
ok = True
for name in NAMES:
    same = definition(here, name) is not None and definition(here, name) == definition(there, name)
    ok &= same
    print(f"{name}: {'identical' if same else 'DIFFERENT'}")
sys.exit(0 if ok else 1)
