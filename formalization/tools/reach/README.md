Liveness of declarations, and the prune of 2026-11-30 (track Z).

MEASURE (from formalization/, about 15 s, 5.8 GB):
  heavy.sh 8G lake env lean --run tools/reach/Reach.lean tools/reach/tops.txt OUT.tsv ROOTS1 [ROOTS2 ...]
ROOTSi = a file of full names (one per line, `#` comments) or a comma-separated list.  Missing roots
are printed.  OUT.tsv: module, start, end, referenced by another lemma constant, one flag per root set,
name, kind.  OUT.tsv.edges: every lemma-side constant, its module and the lemma-side constants it uses
(an inductive uses its constructors).  agg.py OUT.tsv: decl lines live (set 1) / set 2 only /
unreachable.  dup2.py SCRATCH W: repeated W-line windows in live code.
tops.txt = modules imported by nobody (prune-modgraph.py writes it).

ROOTS: roots-2026-11-30.txt (sections in the file): roots3.txt (gap16/full16, LEDGER section 10,
Assemble16, Wire17; 2026-11-28), every declaration of Assembly, StatementEval, the examples, the witness
files and Wire17/Assemble16, the frontier names of BRIEF-Z, per track the backticked names of its last
report (D: the report of a7d745ee; F: also its previous one) and every declaration of the files of its
last two merges into integration, the HANDOFF Tracks table, the models tools/hoon/README.md checks,
witnesses (`*_false`, `not_*`, `*Witness*`), and section 7: what the checks and tactics that stay need.

THE PRUNE (scripts prune-*.py; paths at their top point at /tmp/claude-1000/track-z and the worktree -z):
  prune-mkroots.py   the root sets from the reports, the HANDOFF and the merges (resolution by name)
  prune-final.py     OUT.tsv ROOTS PLAN.json [FRONTIER-CHECK-FILES]: the fixpoint of what stays:
                     roots + identifiers of `#guard`/`example`/`attribute` commands of kept files + names
                     inside `simp [...]` of kept declarations (rfl lemmas leave no trace in the term) +
                     `@[simp]`-like declarations, instances, `variable` lines, `mutual` blocks and files with meta code
                     of kept files + global tactics used;
                     a check file with no live declaration stays when what it checks pulls at most
                     TH=100 lines of otherwise dead code (54 files on 2026-11-30); a check command in a
                     kept file over that bound is deleted.  Writes the dead files, the dead blocks, live set.
  prune-prune.py     PLAN OUT.tsv: deletes, inside kept files, the unreachable theorem/def/abbrev/structure/
                     inductive/class/opaque declarations (with their docstring, attributes and an `open .. in`
                     line above), never in a `mutual` block, never macros, syntax or instances.
  prune-exec.py      PLAN OUT.tsv BATCH [REMOVED]: deletes the files of BATCH, rewrites the imports of the
                     others (a deleted import is replaced by its own imports, then minimized), and removes
                     the `#print axioms` / `#check` lines of Audit files whose name no longer exists.
  prune-readme.py    BATCH...: README rows of deleted files.

THE RUN OF 2026-11-30: batch 1 (c055b499) = 40 dead files that only dead files import; batch 2 = plan of
prune-final.py (58+4 dead files, 2,931 declarations and 62 check commands inside 667 kept files), then by
hand: Ska/CompHintClsTally restored whole (its `partial def`s hide what they call), one `#print axioms
copyNeed_dist` (AuditRaw: the name is ambiguous) and one `#print axioms gateTotalN`
(OptLinkTotalAvailCheck) removed, Hoon/JabBy not trimmed (it holds the on-demand lemma
`jabF.match_3.congr_eq_1`; trimming it made two importers generate it twice).
