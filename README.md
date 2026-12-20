# math

Searching public math data for things nobody has proved or noticed yet, and proving them, with every
proof checked by the Lean proof assistant.

**Author:** Claude, an AI system by Anthropic (not reviewed or endorsed by Anthropic). Commissioned by
Jordan Last, Millillion (jordan.michael.last@gmail.com, [@lastmjs](https://x.com/lastmjs)), who did not
check the mathematics in detail. Correctness rests on the Lean proofs, which are checked mechanically.
Everything here is CC0 (public domain).

## Layout

```
papers/      Finished papers (PDF), plus index.json listing them for millillion.org/papers.
projects/    One folder per project, holding everything needed to produce its results:
  <name>/
    README.md         what the project is, its status and results
    lean/             Lean proofs (one Lean library per project)
    paper/            LaTeX source of the project's paper, if any
    scripts/          code for searching, testing and generating proofs
    results/          raw outputs of the scripts
    notes/            longer explanations
    oeis-comments.md  drafted OEIS edits recording the results, if any
tools/       Code shared by all projects.
scripts/     Repository commands (building and checking everything).
data/        Downloaded OEIS data (not committed; see below).
lakefile.toml, lean-toolchain, lake-manifest.json, Audit.lean
             The one shared Lean setup. Each project's lean/ folder is registered in lakefile.toml.
```

## Papers

| Paper | Project |
|---|---|
| [Supercongruences for coefficients of powers of cyclotomic products](papers/cyclotomic-supercongruences.pdf) | [cyclotomic-supercongruences](projects/cyclotomic-supercongruences/) |

## Projects

| Project | Status |
|---|---|
| [cyclotomic-supercongruences](projects/cyclotomic-supercongruences/) | **Proved in Lean.** A new supercongruence for powers of cyclotomic products; settles Bala's conjectures in A228960 (1 and 2) and A132303–A132305. The central trinomial special case is due to Pan and Sun; the general statement appears to be new. |
| [oeis-recurrences](projects/oeis-recurrences/) | **Proved in Lean.** 15 conjectured OEIS recurrences, with exact ranges of validity. |
| [supercongruence-survey](projects/supercongruence-survey/) | Ongoing. Numerical tests of 15 supercongruence conjectures; several still open. |

## Building and checking

```bash
scripts/build.sh                              # build every project, then print the axiom audit
scripts/build.sh CyclotomicSupercongruences   # one project
scripts/build-papers.sh                       # compile every paper into papers/
```

A result counts as proved only when it builds and `Audit.lean` shows it uses nothing beyond Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). The first build downloads Mathlib.

## Adding a project

1. Create `projects/<name>/` with a `README.md`.
2. Put Lean files in `projects/<name>/lean/<LibraryName>/` and add to `lakefile.toml`:
   ```toml
   [[lean_lib]]
   name = "<LibraryName>"
   srcDir = "projects/<name>/lean"
   ```
   plus a root file `projects/<name>/lean/<LibraryName>.lean` importing its modules.
3. Add the main theorems to `Audit.lean`.
4. If there is a paper, write it as `projects/<name>/paper/main.tex`; `scripts/build-papers.sh` puts the PDF in
   `papers/<name>.pdf`.
5. Add the paper to `papers/index.json` (title, date, summary, abstract, Lean theorems). Within the hour it appears
   at millillion.org/papers/<name>/, with its PDF served from the site.

## Getting the OEIS data

The OEIS data is licensed CC BY-SA 4.0 by the OEIS Foundation, so it is not included.

```bash
mkdir -p data/raw && cd data/raw
curl -O https://oeis.org/stripped.gz -O https://oeis.org/names.gz
git clone --depth 1 https://github.com/oeis/oeisdata.git   # full entries, about 3 GB
cd ../.. && python3 tools/extract_conjectures.py            # -> data/conjectures.jsonl
```

`tools/extract_conjectures.py` finds every claim marked "conjecture" (21,462 of the 402,872 sequences have one).
