"""Pull every line that states a conjecture out of the OEIS entries.

Reads data/raw/oeisdata/seq/**/A*.seq and writes data/conjectures.jsonl, one record per conjecture line:
id, name, keywords, field (%C comment, %F formula, %e example...), text, and whether the entry
elsewhere says something was proved or disproved (a hint that the conjecture may already be settled).
"""
import json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SEQ = ROOT / "data/raw/oeisdata/seq"
OUT = ROOT / "data/conjectures.jsonl"
CONJ = re.compile(r"conjectur", re.I)
SETTLED = re.compile(r"\b(proved|proven|proof|disproved|counterexample|false)\b", re.I)

def parse(path):
    lines = {}
    for raw in path.read_text(errors="replace").splitlines():
        m = re.match(r"%(\w) (A\d{6}) ?(.*)", raw)
        if m:
            lines.setdefault(m.group(1), []).append(m.group(3))
    return lines

n = 0
with OUT.open("w") as out:
    for path in sorted(SEQ.glob("A*/A*.seq")):
        e = parse(path)
        body = [(f, t) for f in "CFeoptxy" for t in e.get(f, [])]
        hits = [(f, t) for f, t in body if CONJ.search(t)]
        if not hits:
            continue
        settled = any(SETTLED.search(t) for _, t in body)
        terms = ",".join(e.get("S", []) + e.get("T", []) + e.get("U", []))
        for f, t in hits:
            out.write(json.dumps({"id": path.stem, "name": " ".join(e.get("N", [])),
                                  "keywords": " ".join(e.get("K", [])), "field": f, "text": t,
                                  "entry_mentions_proof": settled, "terms": terms}) + "\n")
            n += 1
print(n, "conjecture lines ->", OUT, file=sys.stderr)
