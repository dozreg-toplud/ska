# check.py: the certificates of the dump

File: `proofs/generated/tools/linkgen/check.py`. Input: the dump `pill/skadump.jam` (see the document of
skadump). Output: a file of certificates, which `firstfact.py` then writes out as Lean data.

## 1. What it is for

The dump gives, for each bell, a formula and the `nomm` that SKA made of it. The proof needs the fact that
the two compute the same thing. Lean could search for a proof of that fact for each bell, and the search
would be slow. `check.py` does the search outside Lean and writes down the result, so that Lean only has to
follow it. What it writes down for one bell is called a certificate.

## 2. What a certificate is

A certificate is a tree with the shape of the formula. Each node names the rule that relates this part of
the formula to the matching part of the `nomm`. The rules are the constructors of the Lean type `Cert`
(`proofs/Link/Checker/Walk.lean`), and there is one or more for each Nock opcode.

1. A plain node says only which opcode it is. For example `n5 p q` is a `[5 p q]` whose two parts have the
   certificates `p` and `q`, and `n0 12` is `[0 12]`.
2. A node of a call says how SKA treated the call. For example `n9d q ax j key` is a `[9 ax q]` that SKA
   resolved to the bell in row `j` of the same table (a table is a set of bells that Lean checks together,
   and a row is one bell in it, see [`tables.md`](tables.md)), and `n9i q ax` is a `[9 ax q]` that SKA left as a
   call it does not know.
3. A node of a known branch says that SKA dropped half of a test. For example `six0 c` is a `[6 ...]`
   whose condition is known to be `0`, so the `nomm` holds only the first branch.
4. A node `fold v` says that SKA replaced a whole formula by the constant `v`.

Here is a real one, the top of the certificate of the arm `+need-ord-alloc-regs` in the table `NeedOrdAllocRegs`:

    def c7 : Cert :=
      Cert.n6 (Cert.n5 (Cert.lit (Ref.a 1701736302)) (Cert.n0 12))
        (Cert.cons (Cert.lit (Ref.r 27)) (Cert.n0 30))
        c6

It reads: the formula is a `[6 c y n]`. The condition `c` is `[5 [1 %none] [0 12]]`, since 1701736302 is
the atom `%none`. The first branch is a cell of a constant (noun number 27 of the table's noun store) and
`[0 30]`. The second branch has the certificate `c6`, which is defined just above it in the same file.

## 3. How it finds one

For each bell `check.py` walks the formula and the `nomm` together. Along the way it keeps what is known
about the subject, starting from the sock of the bell, in a small language of five forms: nothing known, an
atom, a known noun, a cell of two such, and "the part of the bell's subject at this axis". At each node it
picks the rule that fits and checks the rule's conditions against that knowledge. For example, a call node
`n9d` needs the formula at the axis to be known and equal to the formula of the callee's bell, and the
knowledge of the new subject to be within the callee's sock.

For a call it also needs to know something about the product of the callee. That is the callee's claim: a
statement in the same five forms about what the callee returns. `check.py` computes the claims of all bells
together as a least fixed point, because bells call each other in loops.

On the committed dump `check.py pill/skadump.jam --mode none --lean --out FILE` finds a certificate for
1,785 of the 1,955 bells (the line `ok 1785 failed 170` of its output). For the others it prints the
reason, most often "subject does not fit the callee", for example for the bell `s8/tarjan/$`, the
gate of `+tarjan`. A table can still hold such a bell as a row without a
certificate. Lean then proves nothing about that row, and a call into it is treated as a call with an
unknown product.

A failed bell is one for which this search found no certificate, and the proof does not need one for it. A
first fact is asked only for the arms that `tables.txt` lists. `firstfact.py` runs the search again for the bells of
one table, this time with the claims of their callees, and it stops with the message `fails the check` when a
listed arm still has no certificate. So every table that is committed has a certificate for each of its listed
arms. Some of the 170 pass there: an arm of the compiler that hands the product of one call to another fails in the run above,
which knows nothing of the product of the first call, and passes in its table, where the claim of the first
callee is known (`s6/comp/$/need-ord-alloc-regs/$`, in the table `NeedOrdAllocRegs`, is one). A bell that has no certificate in a table occurs
there only as a callee, and nothing is concluded from its row.

## 4. Why it does not have to be trusted

`check.py` is a search, and its answer is checked. The Lean function `chk` in `proofs/Link/Checker/` walks
a formula with a certificate and tests every condition again, and the claims are tested with it. Lean's
kernel runs `chk` on every row of every table. A theorem about `chk` then says that a row that passes has a
`nomm` which runs as `+mink` runs the formula. So a wrong certificate makes a table fail to build, and it
cannot make a false theorem.

## 5. How to run it

From `formalization/`:

    proofs/generated/tools/capped.sh -m 8G python3 proofs/generated/tools/linkgen/check.py pill/skadump.jam \
        --mode none --lean --out CHECK.pickle

`CHECK.pickle` is the input of `linkgen/regen.sh`, which writes the tables ([`tables.md`](tables.md),
section 7). It is not committed, because it
is made again from the dump in a few seconds. The modes `prod` and `prov` compute stronger claims and are
not used by the committed tables.
