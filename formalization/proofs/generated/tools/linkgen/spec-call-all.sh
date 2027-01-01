#!/bin/bash
# proofs/generated/tools/linkgen/spec-call-all.sh (from formalization/): RUN THE THREE FAMILY WRITERS of the direct call of `%2` of
# the trap of `+run` into every place that holds their text.  Run it after a change of a writer; nothing else writes
# these six blocks.
#
#   spec-01.txt  the two cell-key leaves at `&` (spec-call-mono.py, pasted between two comment lines)
#   spec-01.txt  the leaves of `%done` / `%pick` at `|` and the join `..$@nary-n2` (spec-call-nary.py `put:`, to the end of the file)
#   spec-02.txt  the four leaves of `%next` at `&` (spec-call-mono-next.py `into=`)
#   spec-03.txt  the four leaves of `%next` at `|` (spec-call-nary.py `goals=N`, from its comment line to the end of the file)
#   spec-36.txt  the eight leaves of `%done` / `%pick` at `&`, keys `~` and atom (spec-call-mono.py `block`)
#   spec-38.txt  the join `..$@mono-call` (spec-call-mono.py `join next`: the entry alone)
set -e
D=proofs/generated/tools/linkgen
T=$(mktemp -d); trap 'rm -rf $T' EXIT
python3 -I $D/spec-call-mono.py $T/cell only=mono-call-done-cell only=mono-call-pick-cell
python3 -I $D/spec-call-nary.py $T/next goals=N
python3 -I $D/spec-call-mono.py $T/join join next
python3 -I $D/spec-call-all-paste.py $D/spec-01.txt "# premises as the atom-key leaves of spec-36.txt have them (\`hcn\` at \`BS\`, \`hbs\`, \`hg\`)." "# END of the cell-key leaves at mono \`&\`" $T/cell
python3 -I $D/spec-call-all-paste.py $D/spec-03.txt "# \`python3 -I proofs/generated/tools/linkgen/spec-call-nary.py OUT goals=N\`, its output pasted here)" "" $T/next
python3 -I $D/spec-call-all-paste.py $D/spec-38.txt "# \`..\$@mono-trap\` before the gate \`s6/comp/\$/run/\$@mono\`." "# THE TRAP AT \`mono\` \`&\`: the statement of the base" $T/join "'s6/comp/\$/run/\$/^0/\$@mono-call': dict("
python3 -I $D/spec-call-nary.py put:$D/spec-01.txt join
python3 -I $D/spec-call-mono-next.py into=$D/spec-02.txt
python3 -I $D/spec-call-mono.py $D/spec-36.txt block only=mono-call-done-nil-noring only=mono-call-done-nil-ring only=mono-call-parts-nil-noring only=mono-call-parts-nil-ring only=mono-call-pick-nil-noring only=mono-call-pick-nil-ring only=mono-call-done-atom only=mono-call-pick-atom
