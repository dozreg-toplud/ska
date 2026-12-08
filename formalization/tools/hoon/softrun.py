#!/usr/bin/env python3
"""softrun.py (track X1, 2026-12-04; LEDGER 10.2 rows 25, 26): the CONTRACT of n-ary code with soft
calls and of code that ends in +coerce-soft, EXECUTED on the real compiler.

  softrun.py OUTDIR [--set soft|live|flag|hint|pess|pess0 (a comma list)] [--break] [--slice K N]
      writes OUTDIR/lib.hoon (the library with four prints, see below) and OUTDIR/ck.hoon (the driver)
      [--cases FILE] the cases from a file (`      :-  %name  gate`, the formula and pool of --set)
      [--pre FILE]   Hoon text run once before the first case (track X3: the boot poke of
                     `regcorpus.py --softrun-cases`, which registers hoon.hoon's layers; the
                     driver is then run with runhoonreg.sh)
  RUNHOON_LIB=OUTDIR/lib.hoon runhoon.sh OUTDIR/ck.hoon 3000 > out.txt
      [--hint]       (track S2) run only the bells whose compiled nomm holds a hint (`%11`, `%12`,
                     `%mean`); with `regcorpus.py --softrun-cases reg`: the hinted members of the
                     registered corpus
      [--notr]       (track S3) no run: for every new key, whether its nomm holds a hint (as
                     --hint) and the number of trace-hint ops (`%hdp %hde %hmp %hme %hcp %hce`,
                     `Raw.trOp`) in its RAW n-ary and whole-subject straights (`nary.cache`,
                     `mono.cache`, before `+optimize`): the premise `SoftNoTr` of
                     `Glue/SoftContractNoTr.lean` executed; `softrun.py --sum-notr out.txt`
      [--skip FILE]  (track S3) with --hint: skip the bells whose mug (`0x..` as printed) is a line of
                     FILE (to resume a run cut by its timeout: the mugs of its `[%xt ..]` lines)
      [--falls]      (track S5) no run: `+coerce-soft` prints `[%xfall (mug b) n drop ring]` when it
                     makes n > 0 tries (`drop`: `dropping`, no fall emitted; `ring`: the fall is a
                     `%jsf`), and the driver prints `[%xfk name mug hin]` per new key (`hin` as
                     --hint): the pessimized straights WITH A FALL, `softrun.py --sum-falls out.txt`
      [--fall FILE]  (track S5) run only the bells whose mug is a line of FILE (those of --falls);
                     the interpreter prints `[%xjb (mug a) steps]` at a `%jsp`/`%jsf` to such a bell
                     `a`, `steps` the fuel of a fuel-bounded Nock on `[subject fol.a]` (0: out of
                     6,000), and the driver prints `[%xn steps ok]` before each n-ary run (`steps` of
                     `[s fol.b]`, `ok` +mink gave a product): an `%xjb` of the bell itself with the SAME
                     steps is the fall of `+coerce-soft` taken on `s` (any call of the bell inside the
                     run is a strict sub-computation, with fewer steps), at a subject on which +mink
                     ends: the self-call at the same fuel of Glue/SoftContractPess.lean;
                     `softrun.py --sum-fall out.txt`; [--fall-k K] at most K subjects per bell.  The
                     first four subjects follow the pessimized NEED (S4's `mkSub`: the bell's data
                     where the sock knows, the need's cells elsewhere, a leaf `0`, `1`, `[0 0]`,
                     `[[0 0] 0]` at each `this`, so they split and a try on an unknown part fails);
                     prints `[%xself mug n]` (the ends of the optimized n-ary straight that call
                     the bell itself by subject) and `[%xs idx split ends]` per such subject
      [--state]      (track S9, with --falls) at every pessimized `finish`, `+coerce-soft`'s state facts
                     of `fallRun_of` (Glue/SoftContractFallEntry.lean): `[%xst ..]` (see STATE);
                     `softrun.py --sum-state out.txt`
      [--pass]       (track S11) PassRun of Glue/SoftContractFallLeaf.lean EXECUTED: at every pessimized final
                     `finish` the copy keeps the plain straight `(finish ~)` beside the pessimized one (both RAW,
                     from the same state), and its interpreter is a recording oracle (the mug of every query,
                     `[bell mono args trace]` and `[%nok s f]`, in order); per pessimized bell, at subjects that fit
                     the bell and that BOTH needs split (built along the plain need: leaves `0 1 [0 0] [[0 0] 0]`,
                     then pool nouns), both straights run from block 0 on their args and the tones and the logs
                     are compared: `[%xpt name mug runs skip nosplit0 nosplit dtone dlog products queries]`;
                     [--pass-k K] at most K subjects per bell (64); [--pass-break] the control: the plain run
                     gets its first argument wrapped, so runs differ; `softrun.py --sum-pass out.txt`
      [--live]       (track S13, with --falls) at EVERY final `finish` (`~` and pessimized), the `live` fact of
                     `PlainLive` (as --state's) at the state handed to `+to-straight` at `~`: `[%xlv ..]`;
                     `softrun.py --sum-live out.txt`
      [--known NOUN] (track S5) poke the entry on the KNOWN subject NOUN (`[& NOUN]`, as `%full` does,
                     `+poke`: `(ska-poke [&+sub.ovo fol.ovo] ..)`) in place of the unknown `[| ~]`
  softrun.py --merge SUM.txt ..     (track S3) the `--sum -v` outputs of several runs as one table, one row
                                    per bell mug (a finished row over an unfinished one)
  softrun.py --sum out.txt [-v] [--hint]
                                    the table per kind of bell, and every difference (--hint: a
                                    pessimized bell with soft entries is the kind `pess-soft`)
  softrun.py --search OUTDIR SEED N, then softrun.py --found out.txt OUTDIR/cases.txt
      a light driver over N generated gates that return: which of them pessimize (row 26)
The tallies of 2026-12-04 are in softrun.txt.  The sets `pess` and `pess0` (sample `[[a b] [c d]]`)
have a formula and 256 more pool nouns of their own and cannot be mixed with the other sets.

The driver.  Per case (a gate, poked as sccreal.py does: `[8 [1 gat] 9 2 10 [6 0 7] 0 2]` on the
unknown subject `[| ~]`, from empty caches; or a formula of its own), for EVERY new key `b` of the
code table: its optimized n-ary form (`[%dire b |]`) and its optimized whole-subject form
(`[%dire b &]`), each run by the library's interpreter `+eval-blob` and compared with
`(mook (mink [s fol.b] ~))`, as toons (product, or the rendered trace), on up to 360 subjects `s`
that FIT `less.b`: the known parts are the bell's, each unknown part is filled from a pool of
nouns (atoms, cells, samples `[n x]`, `[n x y]`, `[n [a b] c d]` of several shapes), so that some
subjects have every part the callees take apart (the tries of a soft call pass: the optimistic
path) and some lack one (a try fails: the callee's subject version runs, `%jsp` / `%csl`), and
some lack a part that this function's own need takes apart (then `split need s` has no answer and
only the whole-subject form is run: the contract `BellContract` of `Ska/Contract.lean` is asked
where `split` answers).  A subject on which a fuel-bounded Nock interpreter written in the test
does not end in 6,000 steps is skipped (`+mink` has no fuel).

The prints of the library copy (nothing else is changed):
  [%xpess (mug b)]        in `member`: the final pass pessimizes (`need-pessimized` is not `need-new`)
  [%xsoft (mug b) n m]    in `finish`: `soft.gen` has n entries after +coerce-lazy, m of them with a
                          requirement (+soft-emit emits tries or fetches for them)
  %xj, %xc                in the interpreter: a `%jsp` / `%jsf` end, a `%csl` / `%csf` / `%csm` op runs
                          (the pessimistic path: the callee's subject version)
`--break` (LIVENESS): the interpreter of the copy gives the subject version `[sub 0]` in place of
`sub` at `%jsp` and `%csl`; every run that takes a pessimistic path must then differ or crash.
"""
import os, re, sys

D = os.path.dirname(os.path.abspath(__file__))
W = os.path.abspath(os.path.join(D, '..', '..', '..'))

# ---------------------------------------------------------------------------------------------
# the cases
SOFT = r'''
      :-  %swap  =>  ~  |=([a=@ b=@ c=@] |-(?:(.=(a 0) b $(a +(a), b c, c b))))
      :-  %fld   =>  ~  |=(s=[i=@ j=@ k=*] |-(?:(.=(i.s 0) k.s $(i.s .+(i.s), k.s [j.s k.s]))))
      :-  %rot3
        =>  ~  =<  a
        |%  ++  a  |=(s=[i=* j=* k=*] ?@(i.s j.s (b [j.s k.s -.i.s])))
            ++  b  |=(s=[i=* j=* k=*] ?@(j.s k.s (c [k.s +.j.s i.s])))
            ++  c  |=(s=[i=* j=* k=*] ?@(k.s i.s (a [i.s j.s -.k.s])))
        --
      :-  %pq2
        =>  ~  =<  p
        |%  ++  p  |=(x=* ?@(x 0 ?@(-.x 1 (q +.x))))
            ++  q  |=(x=* ?@(x 1 (r -.x)))
            ++  r  |=(x=* ?@(x 2 ?@(+.x (p x) (p +.x))))
        --
      :-  %deep
        =>  ~  =<  a
        |%  ++  a  |=(x=[p=* q=*] ?@(p.x q.x (b [-.p.x q.x])))
            ++  b  |=(y=[p=* q=*] ?@(q.y (a [+.y p.y]) (c [q.y p.y])))
            ++  c  |=(z=[p=* q=*] ?@(p.z (a z) (a [+.p.z q.z])))
        --
      :-  %w14  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %w17  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y)))
        --
      :-  %w18  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n [5 x])))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.-.y (a .+(m) +.-.y)))
        --
      :-  %w19  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s +.j.s] $(i.s .+(i.s), j.s 5, k.s [+.j.s -.j.s]))))
      :-  %w20  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s .+(i.s), k.s -.j.s))))
      :-  %w21  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s .=(i.s 3), k.s -.j.s))))
      :-  %w22  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s .?(k.s), k.s -.j.s))))
      :-  %x1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] $(i.s .+(i.s), j.s k.s, k.s j.s))))
      :-  %x2  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.-.j.s +.k.s] $(i.s .+(i.s), j.s [k.s k.s], k.s -.j.s))))
      :-  %x3  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) -.j.s [$(i.s .+(i.s), j.s +.j.s) $(i.s .+(.+(i.s)), k.s -.k.s)]))))
      :-  %x4  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x +.w] (b n w x)))
            ++  b  |=([m=@ y=* z=*] ?:(.=(m 8) [-.-.y z] (a .+(m) +.y -.z)))
        --
'''
# soft calls whose try FAILS on subjects where the function still RETURNS: the callee takes the
# part apart on one branch only, and the run does not reach that branch (track X1)
LIVE = r'''
      :-  %y1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) 0 ?:(.=(i.s 8) -.j.s $(i.s .+(.+(i.s)), j.s k.s, k.s j.s)))))
      :-  %y2  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) k.s ?:(.=(i.s 8) [-.j.s +.k.s] [1 $(i.s .+(.+(i.s)), j.s k.s, k.s j.s)])))))
      :-  %y3  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) w ?:(.=(n 8) [-.x -.w] (b n w x))))
            ++  b  |=([m=@ y=* z=*] ?:(.=(m 9) 0 ?:(.=(m 8) -.-.y (a .+(.+(m)) z y))))
        --
      :-  %y4  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) [j.s k.s] ?:(.=(i.s 8) [-.j.s -.-.k.s] [$(i.s .+(.+(i.s)), j.s k.s, k.s j.s) $(i.s 9, j.s -.k.s)])))))
      :-  %y5  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) k.s ?:(.=(i.s 8) -.+.j.s $(i.s .+(.+(i.s)), j.s [k.s j.s], k.s -.j.s)))))
'''
FLAG = r'''
      :-  %f6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.-.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %f8  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) -.j.s [0 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))))
      :-  %f19  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) +.j.s $(i.s .+(i.s), j.s 6, k.s -.j.s))))
      :-  %h1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.+.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %h2  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) -.j.s [0 $(i.s .+(i.s), j.s .+(i.s), k.s -.j.s)]))))
      :-  %h3  =>  ~  |=(s=[i=@ j=* k=*] |-(^-(* ?:(.=(i.s 9) [-.j.s +.j.s] [0 $(i.s .+(i.s), j.s 5, k.s -.j.s)]))))
      :-  %h4  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s [+.j.s 3]))))
      :-  %h6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s ~, k.s -.j.s))))
      :-  %h7  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %p1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] $(i.s .+(i.s), j.s +.k.s, k.s +.k.s))))
      :-  %p3  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s +.k.s] $(i.s .+(i.s), j.s +.k.s, k.s +.k.s))))
      :-  %p5  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.-.j.s -.k.s] $(i.s .+(i.s), j.s [+.k.s 5], k.s +.k.s))))
      :-  %p6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] $(i.s .+(i.s), j.s -.j.s, k.s -.j.s))))
      :-  %q1  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] ?:(.=(-.j.s 0) 0 $(i.s .+(i.s), j.s +.k.s, k.s +.k.s)))))
      :-  %q3  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] ?:(.=(-.j.s 0) 0 $(i.s .+(i.s), j.s +.j.s, k.s +.j.s)))))
      :-  %q6  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) [-.j.s -.k.s] ?:(.=(-.j.s -.k.s) 0 $(i.s .+(i.s), j.s 5, k.s 5)))))
      :-  %g1  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n x x)))
            ++  b  |=([m=@ y=* z=*] ?:(.=(m 0) [-.y -.z] (a .+(m) +.y)))
        --
      :-  %g2  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n [x x])))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) [-.-.y -.+.y] (a .+(m) +.-.y)))
        --
      :-  %g3  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5 5)))
            ++  b  |=([m=@ y=* z=*] ?:(.=(m 0) [-.y -.z] (a .+(m) +.y)))
        --
      :-  %g5  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y [1 (a .+(m) +.y)]))
        --
      :-  %p2  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] (b n x)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %p7  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x +.w] (b n x)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %p8  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] (b n x)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y [0 (a .+(m) +.y +.y)]))
        --
      :-  %q5  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %q7  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) 5 5)))
        --
      :-  %q8  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y [0 (a .+(m) +.y +.y)]))
        --
      :-  %q9  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x +.w] ?:(.=(-.x +.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %q10  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.-.x -.w] ?:(.=(-.-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y +.y)))
        --
      :-  %q11  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=* w=*] ?:(.=(n 9) [-.x -.w] ?:(.=(-.x -.w) 0 (b n x))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) -.y -.y)))
        --
'''
HINT = r"""
      :-  %hs1  =>  ~  !:  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s))))
      :-  %hs2  =>  ~  !:  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) 0 (b n 5)))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) -.y (a .+(m) +.y)))
        --
      :-  %hm1  =>  ~  |=(s=[i=@ j=* k=*] |-(~|(%boom ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %hm2  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[98 111]] ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %hm3  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[i.s]] ?:(.=(i.s 9) -.j.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %ho1  =>  ~  !:  =<  b
        |%  ++  a  |=([n=@ x=*] ?:(.=(n 9) x [x n]))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) y (a .+(m) y)))
        --
      :-  %hm4  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[-.j.s]] ?:(.=(i.s 9) k.s $(i.s .+(i.s), j.s 5, k.s -.j.s)))))
      :-  %hm5  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[-.j.s +<.k.s]] ?:(.=(i.s 9) k.s $(i.s .+(i.s), j.s k.s, k.s [5 j.s])))))
      :-  %hm6  =>  ~  |=(s=[i=@ j=* k=*] |-(~_([%leaf ~[->.j.s i.s]] ?:(.=(i.s 9) [j.s -.j.s] $(i.s .+(i.s), j.s [k.s 5])))))
      :-  %ho2  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] |-(?:(.=(n 9) x $(n .+(n)))))
            ++  b  |=([m=@ y=*] ?:(.=(m 0) y (a .+(m) y)))
        --
      :-  %ho3  =>  ~  =<  b
        |%  ++  a  |=([n=@ x=*] |-(?:(.=(n 9) -.x $(n .+(n), x [x n]))))
            ++  b  |=([m=@ y=*] [(a m y) m])
        --
      :-  %hm7  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) j.s =/(x $(i.s .+(i.s)) ~_([%leaf ~[-.x]] [x i.s])))))
      :-  %hm8  =>  ~  |=(s=[i=@ j=* k=*] |-(?:(.=(i.s 9) j.s =/(x $(i.s .+(i.s)) ~_([%leaf ~[-.x +<.x]] [x x])))))
"""
# gates whose FINAL pass pessimizes.  PESS0: the five of sccfall.py's corpus as they are (every
# path of them calls itself, so no run returns: a run crashes or is skipped by the fuel).  PESS:
# gates that pessimize AND return (found with `--search` and by hand, 2026-12-04): the need of
# a join of two branches is split only where both split it, so a base branch that reads deep
# (`-.+.a.s` ..) and a recursive branch that moves the leaves around (`a <- d <- b <- +.a`)
# give a need that grows by one leaf per sweep, and the kept join stops it after two sweeps
PESS0 = r'''
      :-  %u4-8
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] [-.a.s (p [[d.s a.s] [a.s b.s]])])
        --
      :-  %u4-9
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] [[?:(.=(-.s +.s) (p [[c.s a.s] [b.s c.s]]) (p [[c.s a.s] +.s])) ?:(.=(0 (p [[c.s a.s] [b.s c.s]])) ?:(.=(a.s 0) +.s -.a.s) (p [+.s [a.s b.s]]))] (p [[a.s c.s] [a.s c.s]])])
        --
      :-  %u4-53
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?:(.=(0 (p [[a.s d.s] [b.s d.s]])) ?:(.=(0 (p [[d.s a.s] [c.s b.s]])) ?:(.=(a.s c.s) +.c.s ?:(.=(+.s 0) [-.s +.s a.s b.s c.s d.s] -.s)) (p [[a.s b.s] [c.s b.s]])) (p [[c.s b.s] [c.s b.s]])))
        --
      :-  %u5-41
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] [?:(.=(-.s 0) ?:(.=(-.s 0) (p [[a.s c.s] [b.s d.s]]) -.s) ?:(.=(+.s 0) +.c.s -.a.s)) [?:(.=(0 (p [[b.s c.s] [a.s b.s]])) s -.s) (q [[b.s c.s] [d.s b.s]])]])
            ++  q  |=(s=[[a=* b=*] [c=* d=*]] (p [[a.s c.s] [c.s b.s]]))
        --
      :-  %u5-57
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] [?:(.=(a.s c.s) (p [[a.s d.s] [d.s a.s]]) -.a.s) ?:(.=(0 (q [[a.s b.s] [a.s c.s]])) ?:(.=(s 0) (p [[a.s b.s] [b.s d.s]]) (q [[d.s a.s] [d.s b.s]])) ?:(.=(0 (p [[a.s d.s] [a.s d.s]])) (q [[d.s c.s] [b.s c.s]]) (q [[d.s b.s] [c.s b.s]])))])
            ++  q  |=(s=[[a=* b=*] [c=* d=*]] [[(p [[c.s a.s] [d.s b.s]]) (p [[c.s d.s] [d.s a.s]])] [[(q [[b.s a.s] [a.s d.s]]) a.s] (p [[a.s d.s] [b.s a.s]])]])
        --
'''
PESS = r'''
      :-  %k1
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k2
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.a.s (p [[d.s +.a.s] [-.c.s b.s]]) (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k4
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s -.+.d.s -.+.+.a.s] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k5
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?:(.=(c.s 0) [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k6
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [+.a.s +.+.a.s -.b.s -.+.b.s -.d.s] [+.a.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k7
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(d.s [-.a.s -.b.s -.c.s -.+.a.s -.+.b.s -.+.c.s] [-.b.s (p [[c.s a.s] [+.b.s +.d.s]])]))
        --
      :-  %k8
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ~|(%boom ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])])))
        --
      :-  %k9
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] ~_([%leaf ~[-.a.s]] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])])))
        --
      :-  %k10
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s ~_([%leaf ~[-.+.a.s]] [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s]) ~_([%leaf ~[-.a.s]] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])])))
        --
      :-  %k11
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [(p [[d.s +.a.s] [+.c.s b.s]]) -.a.s]))
        --
      :-  %k12
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k13
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k14
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.+.a.s -.+.+.a.s] [-.a.s (p [[+.a.s b.s] [+.c.s d.s]])]))
        --
      :-  %k15
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.+.a.s -.+.+.a.s -.+.+.+.a.s] [-.a.s (p [[+.a.s b.s] [+.c.s d.s]])]))
        --
      :-  %k16
        =>  ~  !:  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.a.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k18
        =>  ~  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.a.s (q [[d.s +.a.s] [+.c.s b.s]])]))
            ++  q  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.b.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
      :-  %k19
        =>  ~  !:  =<  p
        |%  ++  p  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.a.s (q [[d.s +.a.s] [+.c.s b.s]])]))
            ++  q  |=(s=[[a=* b=*] [c=* d=*]] ?@(c.s [-.a.s -.b.s -.d.s -.+.a.s -.+.b.s] [-.b.s (p [[d.s +.a.s] [+.c.s b.s]])]))
        --
'''
SETS = {'soft': SOFT, 'live': LIVE, 'flag': FLAG, 'hint': HINT, 'pess': PESS, 'pess0': PESS0}
# the poked formula: the gate slammed on the tail of the subject; for `pess0` on the sample
# `[[a b] [c d]]` made of four parts of the subject (as sccfall.py), for `pess` on `[n [a b] c d]`
FOL = '[8 [1 gat.i.cases] [9 2 [10 [6 [0 7]] [0 2]]]]'
FOLS = {'pess0': '[8 [1 gat.i.cases] [9 2 [10 [6 [[0 12] [0 13]] [[0 14] [0 15]]] [0 2]]]]',
        'pess': '[8 [1 gat.i.cases] [9 2 [10 [6 [[0 12] [0 13]] [[0 14] [0 15]]] [0 2]]]]'}
# extra pool nouns for the sets on the sample `[[a b] [c d]]` (a list `c`, deep `a`, `b`, `d`)
POOLX = {'pess': 'quad', 'pess0': 'quad'}

DRIVER = r'''
=/  aa=(list *)  ~[0 9 8 5 [1 2] [[1 2] 3] [1 [2 3]] [[1 2] [3 4]]]
=/  nn=(list *)  ~[0 8 9 7]
=/  pair
  |=  f=$-([* *] *)
  ^-  (list *)
  =|  out=(list *)
  =/  ns  nn
  |-  ^-  (list *)
  ?~  ns  (flop out)
  =/  xs  aa
  |-  ^-  (list *)
  ?~  xs  ^$(ns t.ns)
  $(xs t.xs, out [(f i.ns i.xs) out])
=/  trip=(list *)
  =|  out=(list *)
  =/  ns  nn
  |-  ^-  (list *)
  ?~  ns  (flop out)
  =/  xs  aa
  |-  ^-  (list *)
  ?~  xs  ^$(ns t.ns)
  =/  ys  aa
  |-  ^-  (list *)
  ?~  ys  ^$(xs t.xs)
  $(ys t.ys, out [[i.ns i.xs i.ys] out])
=/  pool=(list *)
  ;:  weld
    aa
    (pair |=([n=* x=*] [n x]))
    trip
    (pair |=([n=* x=*] [n [x x] [[1 2] x]]))
    (pair |=([n=* x=*] [n [[3 4] x] [x 5 6]]))
  ==
=/  quad=(list *)
  =/  dd=(list *)  ~[3 [1 2] [1 2 3 4 5 6 7 8] [[1 2] [3 4] [5 6] [7 8] 9]]
  =/  cc=(list *)  ~[0 [1 0] [1 2 0] [[1 2] [3 4] 5 0]]
  =|  out=(list *)
  =/  cs  cc
  |-  ^-  (list *)
  ?~  cs  (flop out)
  =/  as  dd
  |-  ^-  (list *)
  ?~  as  ^$(cs t.cs)
  =/  bs  dd
  |-  ^-  (list *)
  ?~  bs  ^$(as t.as)
  =/  ds  dd
  |-  ^-  (list *)
  ?~  ds  ^$(bs t.bs)
  $(ds t.ds, out [[[i.as i.bs] [i.cs i.ds]] out])
=/  pool=(list *)  (weld pool `(list *)`POOLXHERE)
=/  np=@ud  (lent pool)
::  the unknown leaves of a cape
=/  holes
  |=  cape=*
  ^-  @ud
  ?:  =(cape &)  0
  ?:  =(cape |)  1
  ?@  cape  0
  (add $(cape -.cape) $(cape +.cape))
::  a subject that fits the sock: the known parts, and pool nouns at the unknown leaves
::  (the first of several unknown leaves is one of the counters `nn` four times in six)
=/  fill
  |=  [cape=* data=* idx=@ud many=?]
  ^-  *
  =/  k=@ud  0
  =<  -
  |-  ^-  [* @ud]
  ?:  =(cape &)  [data k]
  ?:  |(=(cape |) ?=(@ cape))
    ?:  &(many =(0 k) (lth (mod idx 6) 4))  [(snag (mod idx 4) nn) +(k)]
    [(snag (mod (add idx (mul k (add 37 (mul 11 idx)))) np) pool) +(k)]
  =/  h  $(cape -.cape, data ?@(data 0 -.data))
  =/  t  $(cape +.cape, data ?@(data 0 +.data), k +.h)
  [[-.h -.t] +.t]
::  `split` of Ska/Contract.lean
=/  split
  |=  [ned=* s=*]
  ^-  (unit (list *))
  ?@  ned  ~
  ?:  =([%none ~] ned)  `~
  ?:  =([%this ~] ned)  `~[s]
  ?@  s  ~
  ?:  ?=(%both -.ned)
    ?@  +.ned  ~
    =/  a  $(ned +<.ned, s -.s)
    ?~  a  ~
    =/  b  $(ned +>.ned, s +.s)
    ?~  b  ~
    `[s (weld u.a u.b)]
  =/  a  $(ned -.ned, s -.s)
  ?~  a  ~
  =/  b  $(ned +.ned, s +.s)
  ?~  b  ~
  `(weld u.a u.b)
::  Nock with fuel: [~ u] a crash (u is not 0) or out of fuel (u is 0), [[~ p] u] a product
=/  fnock
  |=  [s=* f=* u=@ud]
  ^-  [r=(unit *) u=@ud]
  =*  loop  $
  ?:  =(0 u)  [~ 0]
  =.  u  (dec u)
  =/  boom=[r=(unit *) u=@ud]  [~ +(u)]
  ?@  f  boom
  ?^  -.f
    =/  a  loop(f -.f)
    ?~  r.a  a
    =/  b  loop(f +.f, u u.a)
    ?~  r.b  b
    [`[u.r.a u.r.b] u.b]
  =/  op=@  -.f
  =/  ar=*  +.f
  ?:  =(0 op)
    ?^  ar  boom
    ?:  =(0 ar)  boom
    =/  ax=@  ar
    |-  ^-  [r=(unit *) u=@ud]
    ?:  =(1 ax)  [`s u]
    ?@  s  boom
    ?:  =(2 (cap ax))  $(ax (mas ax), s -.s)
    $(ax (mas ax), s +.s)
  ?:  =(1 op)  [`ar u]
  ?:  =(2 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    =/  b  loop(f +.ar, u u.a)
    ?~  r.b  b
    loop(s u.r.a, f u.r.b, u u.b)
  ?:  =(3 op)
    =/  a  loop(f ar)
    ?~  r.a  a
    [`.?(u.r.a) u.a]
  ?:  =(4 op)
    =/  a  loop(f ar)
    ?~  r.a  a
    ?^  u.r.a  boom
    [`+(u.r.a) u.a]
  ?:  =(5 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    =/  b  loop(f +.ar, u u.a)
    ?~  r.b  b
    [`=(u.r.a u.r.b) u.b]
  ?:  =(6 op)
    ?@  ar  boom
    ?@  +.ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    ?:  =(0 u.r.a)  loop(f +<.ar, u u.a)
    ?:  =(1 u.r.a)  loop(f +>.ar, u u.a)
    boom
  ?:  =(7 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    loop(s u.r.a, f +.ar, u u.a)
  ?:  =(8 op)
    ?@  ar  boom
    =/  a  loop(f -.ar)
    ?~  r.a  a
    loop(s [u.r.a s], f +.ar, u u.a)
  ?:  =(9 op)
    ?@  ar  boom
    ?^  -.ar  boom
    =/  a  loop(f +.ar)
    ?~  r.a  a
    =/  g  loop(s u.r.a, f [0 -.ar], u u.a)
    ?~  r.g  g
    loop(s u.r.a, f u.r.g, u u.g)
  ?:  =(10 op)
    ?@  ar  boom
    ?@  -.ar  boom
    ?^  -<.ar  boom
    =/  ax=@  -<.ar
    ?:  =(0 ax)  boom
    =/  a  loop(f ->.ar)
    ?~  r.a  a
    =/  b  loop(f +.ar, u u.a)
    ?~  r.b  b
    =/  new=*  u.r.a
    =/  tgt=*  u.r.b
    =/  e
      |-  ^-  (unit *)
      ?:  =(1 ax)  `new
      ?@  tgt  ~
      ?:  =(2 (cap ax))
        =/  h  $(ax (mas ax), tgt -.tgt)
        ?~  h  ~
        `[u.h +.tgt]
      =/  t  $(ax (mas ax), tgt +.tgt)
      ?~  t  ~
      `[-.tgt u.t]
    ?~  e  boom
    [e u.b]
  ?:  =(11 op)
    ?@  ar  boom
    ?@  -.ar  loop(f +.ar)
    =/  a  loop(f ->.ar)
    ?~  r.a  a
    loop(f +.ar, u u.a)
  boom
::
PREHERE=/  bad=@ud  0
|-  ^-  @
?~  cases  ~&([%xdone bad] bad)
~&  [%xcase nam.i.cases]
=.  nary.cache.state  *(map bell straight)
=.  mono.cache.state  *(map bell straight)
=.  sure.cache.state  *(map bell need-ordered)
=.  inl.cache.state  *(map bell nomm)
=/  old  code.long-ska.state
=/  fol=*  FOLHERE
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
=/  keys=(list bell)
  %+  murn  ~(tap by code.long-ska.state)
  |=([k=bell v=*] ?:((~(has by old) k) ~ `k))
|-  ^-  @
?~  keys  ^$(cases t.cases)
=/  b=bell  i.keys
?.  ?=(^ less.b)  $(keys t.keys)
=^  pn=prod  ..poke  (poke [%dire b |])
=^  pm=prod  ..poke  (poke [%dire b &])
?>  ?=(%ir -.pn)
?>  ?=(%ir -.pm)
HINTHERE=/  cn=straight-out  p.pn
=/  cm=straight-out  p.pm
=/  nh=@ud  (holes cape.less.b)
=/  tot=@ud  ?:(=(0 nh) 1 np)
~&  [%xb nam.i.cases `@ux`(mug b) n-args.cn nh]
=/  idx=@ud  0
=|  [runs=@ud skip=@ud nosp=@ud dn=@ud dm=@ud ok=@ud]
|-  ^-  @
?:  =(idx tot)
  ~&  [%xt nam.i.cases `@ux`(mug b) runs skip nosp dn dm ok]
  ^$(keys t.keys, bad (add bad (add dn dm)))
=/  s=*  (fill cape.less.b data.less.b idx (gth nh 1))
=/  ref  (fnock s fol.b 6.000)
?:  &(?=(~ r.ref) =(0 u.ref))  $(idx +(idx), skip +(skip))
=/  a=toon  (mook (mink [s fol.b] ~))
=?  ok  ?=(%0 -.a)  +(ok)
::  the whole-subject form
~&  %xm
=^  tm=tone  ..^poke
  (eval-blob [[[`@uvre`0 `s] ~ ~] ~] (~(got by blocks.cm) 0w0) cm ~ ~)
=^  am=toon  ..^poke  (eval-mook tm)
~&  %xe
=?  dm  !=(a am)
  ~&  [%xdiff %mono nam.i.cases `@ux`(mug b) idx]
  ~&  [%xdetail ^-(* s) mock=a ska=am]
  +(dm)
::  the n-ary form, where the subject splits
=/  args=(unit (list *))  (split need.cn s)
?~  args  $(idx +(idx), runs +(runs), nosp +(nosp))
?.  =(n-args.cn (lent u.args))
  ~&  [%xargs nam.i.cases `@ux`(mug b) n-args.cn (lent u.args)]
  $(idx +(idx), runs +(runs), dn +(dn))
=/  regs=(map @uvre (unit *))
  =|  out=(map @uvre (unit *))
  =/  r=@uvre  `@`0
  =/  v=(list *)  u.args
  |-  ^-  (map @uvre (unit *))
  ?~  v  out
  $(out (~(put by out) r `i.v), v t.v, r +(r))
~&  %xn
=^  tn=tone  ..^poke
  (eval-blob [regs ~] (~(got by blocks.cn) 0w0) cn ~ ~)
=^  an=toon  ..^poke  (eval-mook tn)
~&  %xe
=?  dn  !=(a an)
  ~&  [%xdiff %nary nam.i.cases `@ux`(mug b) idx]
  ~&  [%xdetail ^-(* s) ^-(* need.cn) mock=a ska=an]
  +(dn)
$(idx +(idx), runs +(runs))
'''


# ---------------------------------------------------------------------------------------------
# the search for gates whose final pass PESSIMIZES and which RETURN (the five of sccfall.py's
# corpus never return): one or two gates on the sample `[[a b] [c d]]`; every call sits in the
# cell branch of a test `?@(x.s ..)` and passes the four leaves permuted with `x` replaced by its
# head or tail, so the size of the sample falls at every call and every run ends
LEAF = ['a.s', 'b.s', 'c.s', 'd.s']


def gen_body(rnd, depth, guard, arms, used=()):
    # `used`: the leaves a test `?@` above already decided (a second test would be `mint-vain`)
    def call():
        x = guard
        sub = rnd.choice(['-.%s', '+.%s']) % x
        ls = [sub] + [l for l in LEAF if l != x]
        rnd.shuffle(ls)
        return '(%s [[%s %s] [%s %s]])' % tuple([rnd.choice(arms)] + ls)
    rec = lambda g=guard, u=used: gen_body(rnd, depth - 1, g, arms, u)
    leaves = LEAF + ['s', '-.s', '+.s', '0', '[a.s d.s]', '[-.s c.s]']
    if guard:
        leaves = leaves + ['-.%s' % guard, '+.%s' % guard]
    if depth == 0:
        return call() if guard and rnd.random() < 0.6 else rnd.choice(leaves)
    r = rnd.random()
    free = [l for l in LEAF if l not in used]
    if guard and r < 0.25:
        return call()
    if guard and r < 0.40:
        return '?:(.=(0 %s) %s %s)' % (call(), rec(), rec())
    if r < 0.55 and free:
        x = rnd.choice(free)
        return '?@(%s %s %s)' % (x, rec(guard, used + (x,)), rec(x, used + (x,)))
    if r < 0.70:
        t = rnd.choice(['.=(a.s 0)', '.=(a.s c.s)', '.=(-.s +.s)', '.=(b.s d.s)', '.=(+.s 0)'])
        return '?:(%s %s %s)' % (t, rec(), rec())
    if r < 0.88:
        return '[%s %s]' % (rec(), rec())
    return rnd.choice(leaves)


def gen_cases(seed, n, pre='s'):
    import random
    rnd = random.Random(seed)
    out = ''
    k = 0
    while k < n:
        arms = ['p'] if rnd.random() < 0.5 else ['p', 'q']
        bodies = [gen_body(rnd, rnd.choice([2, 3, 3, 4]), None, arms) for _ in arms]
        if not all('(p ' in b or '(q ' in b for b in bodies) or (len(arms) == 2 and '(q ' not in bodies[0]):
            continue
        txt = '      :-  %%%s%d-%d\n        =>  ~  =<  p\n' % (pre, seed, k)
        for i, (a, b) in enumerate(zip(arms, bodies)):
            txt += '        %s++  %s  |=(s=[[a=* b=*] [c=* d=*]] %s)\n' % ('|%  ' if i == 0 else '    ', a, b)
        out += txt + '        --\n'
        k += 1
    return out


SEARCH = r'''
|-  ^-  @
?~  cases  0
~&  [%xcase nam.i.cases]
=.  nary.cache.state  ~
=.  mono.cache.state  ~
=.  sure.cache.state  ~
=.  inl.cache.state  ~
=/  fol=*  FOLHERE
=^  [func=bell new=(list [pax=path tem=sock clue=*])]  long-ska.state
  (ska-poke [[| ~] ?>(?=(^ fol) fol)] long-ska.state ~(key by jets-hot.state))
=^  scc=(set bell)  sccs.cache.state
  (scc-of func calls.long-ska.state sccs.cache.state)
=^  raw=straight  cache.state  (compiled-mono func scc)
$(cases t.cases)
'''


# --hint (track S2): only the bells whose compiled nomm (+inlined's, else the table's) holds a hint
# (`%11`, `%12`, `%mean`: `Nomm.noHint` false); the others are compiled and not run
HINT = r'''=/  hin=?
  =/  n=*  (fall (~(get by inl.cache.state) b) nomm:(~(got by code.long-ska.state) b))
  |-  ^-  ?
  ?@  n  |
  ?^  -.n  |($(n -.n) $(n +.n))
  ?:  ?=(?(%11 %12 %mean) -.n)  &
  ?:  ?=(?(%0 %1) -.n)  |
  ?:  ?=(?(%3 %4) -.n)  $(n +.n)
  ?:  ?=(?(%5 %7) -.n)  |($(n +<.n) $(n +>.n))
  ?:  ?=(%2 -.n)  |($(n +<.n) $(n +>-.n))
  ?:  ?=(%6 -.n)  |($(n +<.n) $(n +>-.n) $(n +>+.n))
  ?:  ?=(%10 -.n)  |($(n +<+.n) $(n +>.n))
  ~|([%xhint-tag -.n] !!)
?.  hin  $(keys t.keys)
'''

# --notr (track S3): no run; per new key the hint flag of its nomm (as HINT) and the count of
# trace-hint ops (`Raw.trOp`) in its RAW straights (the caches hold them before `+optimize`)
NOTR = HINT.replace('?.  hin  $(keys t.keys)\n', '''=/  ntr
  |=  s=(unit straight)
  ^-  @ud
  ?~  s  0
  %+  roll  ~(val by blocks.u.s)
  |=  [bl=blob n=@ud]
  %+  add  n
  (lent (skim body.bl |=(p=pole ?=(?(%hdp %hde %hmp %hme %hcp %hce) -.p))))
=/  rn=(unit straight)  (~(get by nary.cache.state) b)
=/  rm=(unit straight)  (~(get by mono.cache.state) b)
~&  [%xnotr nam.i.cases `@ux`(mug b) hin (ntr rn) (ntr rm) ?=(^ rn) ?=(^ rm)]
?:  =(0 0)  $(keys t.keys)
''')


# --falls (track S5): no run; per new key the hint flag of its nomm (as HINT)
FALLS = HINT.replace('?.  hin  $(keys t.keys)\n', '''~&  [%xfk nam.i.cases `@ux`(mug b) hin]
?:  =(0 0)  $(keys t.keys)
''')

# --fall FILE (track S5): the fuel-bounded Nock of the driver as an arm of the interpreter's core
XFNOCK = DRIVER[DRIVER.index('=/  fnock\n') + len('=/  fnock\n'):DRIVER.index('\n::\nPREHERE')]

MKSUB = r'''=/  hedo  |=(n=* ?@(n [%none ~] ?:(?=(%both -.n) ?@(+.n [%none ~] +<.n) ?:(?=([%none ~] n) n ?:(?=([%this ~] n) [%none ~] -.n)))))
=/  telo  |=(n=* ?@(n [%none ~] ?:(?=(%both -.n) ?@(+.n [%none ~] +>.n) ?:(?=([%none ~] n) n ?:(?=([%this ~] n) [%none ~] +.n)))))
=/  mksub
  |=  [cape=* data=* ned=* leaf=*]
  ^-  *
  ?:  =(cape &)  data
  ?^  cape
    ?@  data  data
    [$(cape -.cape, data -.data, ned (hedo ned)) $(cape +.cape, data +.data, ned (telo ned))]
  |-  ^-  *
  ?@  ned  leaf
  ?:  |(=([%none ~] ned) =([%this ~] ned))  leaf
  [$(ned (hedo ned)) $(ned (telo ned))]
'''

# --falls (track S5): in `finish`, at a pessimized need, whether the BELL'S SOCK FORCES every cell
# that the compile's need `need-new` asks below a `this` of the pessimized need (the tries of
# +coerce-soft ask at most that: they test the registers of the compile's need after the bake):
# a cell cape that is not all unknown, or known data with that shape.  `[%xforced mug ?]`: `%.y`
# says no subject that fits the sock fails a try, so the fall is never taken
FORCED = r'''      ~?  ?=(^ pessimized)
        =/  hedo  |=(n=* ?@(n [%none ~] ?:(?=(%both -.n) ?@(+.n [%none ~] +<.n) ?:(?=([%none ~] n) n ?:(?=([%this ~] n) [%none ~] -.n)))))
        =/  telo  |=(n=* ?@(n [%none ~] ?:(?=(%both -.n) ?@(+.n [%none ~] +>.n) ?:(?=([%none ~] n) n ?:(?=([%this ~] n) [%none ~] +.n)))))
        =/  isno  |=(c=* ^-(? ?@(c !=(c &) &($(c -.c) $(c +.c)))))
        =/  leaf  |=(n=* ^-(? |(?=(@ n) =([%none ~] n) =([%this ~] n))))
        =/  shp
          |=  [n=* d=*]
          ^-  ?
          ?:  (leaf n)  &
          ?@  d  |
          &($(n (hedo n), d -.d) $(n (telo n), d +.d))
        =/  cov
          |=  [n=* c=* d=*]
          ^-  ?
          ?:  (leaf n)  &
          ?:  =(c &)  (shp n d)
          ?@  c  |
          ?:  (isno c)  |
          &($(n (hedo n), c -.c, d ?@(d 0 -.d)) $(n (telo n), c +.c, d ?@(d 0 +.d)))
        =/  frc
          |=  [p=* n=* c=* d=*]
          ^-  ?
          ?:  |(?=(@ p) =([%none ~] p))  &
          ?:  =([%this ~] p)  (cov n c d)
          ?&  $(p (hedo p), n (hedo n), c ?@(c c -.c), d ?@(d 0 -.d))
              $(p (telo p), n (telo n), c ?@(c c +.c), d ?@(d 0 +.d))
          ==
        [%xforced `@ux`(mug b) (frc u.pessimized need-new cape.less.b data.less.b)]
'''

# --state (track S9): the six facts of the compile state at `+coerce-soft` that `fallRun_of`
# (Glue/SoftContractFallEntry.lean) asks, at every pessimized `finish`: `g` the state before
# (`xg0`), `g'` after.  `[%xst mug fall drop dn hl dnd hcn lab acyc hu nbl ncond]`: `fall` the
# entry is a try (not `o`); `drop` mode %drop of g (asked %.n); `dn` the registers of `ned.bak`
# distinct; `hl` below `re-gen` of g; `dnd` those of the entry need distinct and `hcn` none a key of
# `cond` of g'; `lab` every block of g' at a label >= 1 jumping to labels >= 1 and `acyc` its jump
# graph acyclic (both: `DownRk rho` for some rank rho); `hu` the blocks at `[bo-gen g, bo-gen g')`
# fixed by unproxying with `cond` of g' (`+map-regs` of `+to-straight`'s unproxy); two controls:
# `huall` every block of g' so fixed, `downid` every jump to a lower label (`Down`, rho = id)
STATE_PRE = '      =/  xg0  gen'
STATE = r'''      =/  xst
        =/  xregs
          |=  n=need
          ^-  (list @)
          ?^  -.n  (weld $(n p.n) $(n q.n))
          ?-  -.n
            %none  ~
            %this  ~[r.n]
            %both  [r.n (weld $(n h.n) $(n t.n))]
          ==
        =/  xdist  |=(l=(list @) =((lent l) ~(wyt in (silt l))))
        =/  l0=(list @)  (xregs ned.bak)
        =/  l1=(list @)  (xregs ned.coerced)
        =/  bl=(map @uwoo blob)  blocks.gen
        =/  unp  |=(r=@uvre ?~(e=(~(get by cond.gen) r) r def.u.e))
        =/  hu=?
          %-  ~(rep by bl)
          |=  [[k=@uwoo bb=blob] acc=_&]
          ?.  acc  |
          ?.  &((gte k bo-gen.xg0) (lth k bo-gen.gen))  &
          =(bb ((map-regs unp) bb))
        =/  lab=?
          %-  ~(rep by bl)
          |=  [[k=@uwoo bb=blob] acc=_&]
          ?&  acc
              !=(0 k)
              (levy (get-jmps fin.bb) |=(j=jmp !=(0 there.j)))
          ==
        =/  vis
          |=  [ks=(list @uwoo) pat=(set @uwoo) dun=(set @uwoo)]
          ^-  (unit (set @uwoo))
          ?~  ks  `dun
          ?:  (~(has in dun) i.ks)  $(ks t.ks)
          ?:  (~(has in pat) i.ks)  ~
          =/  ub=(unit blob)  (~(get by bl) i.ks)
          ?~  ub  $(ks t.ks)
          =/  sub
            $(ks (turn (get-jmps fin.u.ub) |=(j=jmp there.j)), pat (~(put in pat) i.ks))
          ?~  sub  ~
          $(ks t.ks, dun (~(put in u.sub) i.ks))
        =/  acyc=?  ?=(^ (vis ~(tap in ~(key by bl)) ~ ~))
        =/  huall=?
          %-  ~(rep by bl)
          |=  [[k=@uwoo bb=blob] acc=_&]
          &(acc =(bb ((map-regs unp) bb)))
        =/  downid=?
          %-  ~(rep by bl)
          |=  [[k=@uwoo bb=blob] acc=_&]
          &(acc (levy (get-jmps fin.bb) |=(j=jmp (lth there.j k))))
        =/  xdst
          |=  p=pole
          ^-  (unit @uvre)
          ?+  -.p  ~
            %imm  `d.p
            %mov  `d.p
            %inc  `d.p
            %con  `d.p
            %hed  `d.p
            %tal  `d.p
            %spy  `d.p
            %nok  `d.p
            %cal  `d.p
            %caf  `d.p
            %cam  `d.p
            %csl  `d.p
            %csf  `d.p
            %csm  `d.p
          ==
        =/  xsrc
          |=  p=pole
          ^-  (list @uvre)
          =/  l=(list @uvre)  (get-regs p)
          =/  d=(unit @uvre)  (xdst p)
          ?~  d  l
          |-  ^-  (list @uvre)
          ?~  l  ~
          ?:  =(i.l u.d)  t.l
          [i.l $(l t.l)]
        =/  xgen
          |=  bb=blob
          ^-  (set @uvre)
          =/  w=(set @uvre)  ~
          =/  out=(set @uvre)  ~
          =/  ops=(list pole)  body.bb
          |-  ^-  (set @uvre)
          ?~  ops
            =.  out  (~(gas in out) (skip (get-regs fin.bb) |=(r=@uvre (~(has in w) r))))
            (~(dif in out) (silt par.bb))
          =.  out  (~(gas in out) (skip (xsrc i.ops) |=(r=@uvre (~(has in w) r))))
          =/  d=(unit @uvre)  (xdst i.ops)
          =?  w  ?=(^ d)  (~(put in w) u.d)
          $(ops t.ops)
        =/  xdefs  |=(bb=blob `(set @uvre)`(~(gas in (silt par.bb)) (murn body.bb xdst)))
        =/  xsize
          |=  m=(map @uwoo (set @uvre))
          (roll ~(val by m) |=([s=(set @uvre) n=@ud] (add n ~(wyt in s))))
        =/  xlive
          |=  bm=(map @uwoo blob)
          ^-  (map @uwoo (set @uvre))
          =/  lv=(map @uwoo (set @uvre))  (~(run by bm) xgen)
          |-  ^-  (map @uwoo (set @uvre))
          =/  nu=(map @uwoo (set @uvre))
            %-  ~(urn by bm)
            |=  [k=@uwoo bb=blob]
            ^-  (set @uvre)
            =/  df=(set @uvre)  (xdefs bb)
            =/  js=(list jmp)  (get-jmps fin.bb)
            =/  acc=(set @uvre)  (xgen bb)
            |-  ^-  (set @uvre)
            ?~  js  acc
            $(js t.js, acc (~(uni in acc) (~(dif in (~(gut by lv) there.i.js ~)) df)))
          ?:  =((xsize nu) (xsize lv))  lv
          $(lv nu)
        =/  unp0  |=(r=@uvre ?~(e=(~(get by cond.xg0) r) r def.u.e))
        =/  bl0=(map @uwoo blob)  (~(run by blocks.xg0) (map-regs unp0))
        =/  l0s=(set @)  (silt l0)
        =/  lvo=(set @uvre)  (~(gut by (xlive bl0)) o ~)
        =/  lvp=(set @uvre)  (~(gut by (xlive blocks.xg0)) o ~)
        =/  jlt=?
          %-  ~(rep by blocks.xg0)
          |=  [[k=@uwoo bb=blob] acc=_&]
          &(acc (levy (get-jmps fin.bb) |=(j=jmp (lth there.j bo-gen.xg0))))
        :*  %xst  `@ux`(mug b)
            !=(o then.coerced)
            ?=(%drop mode.xg0)
            (xdist l0)
            (levy l0 |=(r=@ (lth r re-gen.xg0)))
            (xdist l1)
            (levy l1 |=(r=@ !(~(has by cond.gen) r)))
            lab
            acyc
            hu
            huall
            downid
            ~(wyt by bl)
            ~(wyt by cond.gen)
            &((lth o bo-gen.xg0) (~(has by blocks.xg0) o))
            jlt
            (levy ~(tap in lvo) |=(r=@uvre (~(has in l0s) r)))
            (levy ~(tap in lvp) |=(r=@uvre (~(has in l0s) r)))
            ~(wyt in lvo)
        ==
      ~&  xst
'''


# --live (track S13): the `live` fact of `PlainLive` (S12's `--state` check) at EVERY final `finish` that
# reaches `+to-straight`, `~` or pessimized: the state `gen` handed to `+to-straight` at `~` (the plain
# finish; at a pessimized finish the same state, before `+coerce-soft`).  `[%xlv mug pes ent jlt live nlive
# nbad]`: `pes` the finish is pessimized; `ent`, `jlt`, `live` as `--state`; `nlive` the registers live at `o`
# in the blocks unproxied by `cond`, `nbad` those of them that are no register of `ned.bak`.  Asks whether
# "live at the entry => a register of the baked need" is an invariant of every final pass (track S13 aim 2).
_SL = STATE.rstrip('\n').split('\n')


def _cut(a, b):
    i = next(k for k, l in enumerate(_SL) if l.strip().startswith(a))
    j = next(k for k, l in enumerate(_SL) if k > i and l.strip().startswith(b))
    return _SL[i:j]


LIVE = '\n'.join(['      =/  xlv', '        =/  xg0  gen'] + _cut('=/  xregs', '=/  xdist')
                 + ['        =/  l0=(list @)  (xregs ned.bak)'] + _cut('=/  xdst', '=/  xdefs')
                 + _cut('=/  xdefs', ':*  %xst') + [
    '        =/  nbad=@ud  (lent (skip ~(tap in lvo) |=(r=@uvre (~(has in l0s) r))))',
    '        :*  %xlv  `@ux`(mug b)  ?=(^ pessimized)',
    '            &((lth o bo-gen.xg0) (~(has by blocks.xg0) o))',
    '            jlt',
    '            =(0 nbad)',
    '            ~(wyt in lvo)',
    '            nbad',
    '        ==',
    '      ~&  xlv'])


# --pass (track S11): PassRun of Glue/SoftContractFallLeaf.lean EXECUTED.  The library copy keeps, at
# every pessimized final `finish` (`done`, `need-pessimized` other than `need-new`), BOTH straights of
# the same compile state: the plain one `(finish ~)` and the pessimized one, in a new field `xpass`
# of `comp-cache` (`[p=plain c=pessimized]`); and its interpreter is a RECORDING oracle: every call
# (`%jmp %jsp %cal %csl`, and their `%jmf %jsf %caf %cam %csf %csm` forms) and every `%nok` puts the
# mug of its query (`[bell mono args trace]`, `[%nok subject formula]`) on a new field `xlog` of
# `comp-cache`, in order.  The driver runs, at subjects that fit the bell and that BOTH needs split,
# the RAW pessimized straight and the RAW plain one from block 0 with the args of the split, and
# compares the tones and the logs (= the oracle's final state)
PASS_CACHE = ['      xpass=(map bell [p=straight c=straight])  ::  (track S11) plain and pessimized',
              '      xlog=(list @)                 ::  (track S11) the queries of a run']
PASS_LOG = {
    '    =^  p=prod  cor  (poke %dire a.fin.b |)':
        '    =.  xlog.cache.state  [(mug [a.fin.b | (turn v.fin.b load) trace.gen]) xlog.cache.state]',
    '    =^  p=prod  cor  (poke %dire a.fin.b &)':
        '    =.  xlog.cache.state  [(mug [a.fin.b & ~[(load s.fin.b)] trace.gen]) xlog.cache.state]',
    '    =^  p=prod  cor  (poke %dire a.pole |)':
        '    =.  xlog.cache.state  [(mug [a.pole | (turn v.pole load) trace]) xlog.cache.state]',
    '    =^  p=prod  cor  (poke %dire a.pole &)':
        '    =.  xlog.cache.state  [(mug [a.pole & ~[(load s.pole)] trace]) xlog.cache.state]',
}
PASS_NOK = ('    =^  ton=tone  cor  (eval-top [(load u.pole) (load f.pole)] scry)',
            '    =.  xlog.cache.state  [(mug [%nok (load u.pole) (load f.pole)]) xlog.cache.state]')
PASS_DRV = r'''?~  xp=(~(get by xpass.cache.state) b)  $(keys t.keys)
=/  c0=straight-out  p.u.xp
=/  c1=straight-out  c.u.xp
=/  nh=@ud  (holes cape.less.b)
=/  tot=@ud  ?:(=(0 nh) 1 (min np PASSK))
~&  [%xpb nam.i.cases `@ux`(mug b) n-args.c0 n-args.c1 nh]
=/  idx=@ud  0
=|  [both=@ud skip=@ud nos0=@ud nos1=@ud dt=@ud dl=@ud ok=@ud nlog=@ud]
|-  ^-  @
?:  =(idx tot)
  ~&  [%xpt nam.i.cases `@ux`(mug b) both skip nos0 nos1 dt dl ok nlog]
  ^$(keys t.keys, bad (add bad (add dt dl)))
::  the subjects follow the PLAIN need (so both needs split): the bell's data where the sock
::  knows, the plain need's cells elsewhere, at each leaf `0`, `1`, `[0 0]`, `[[0 0] 0]` (the
::  first four) or a pool noun that varies with the leaf (the others)
=/  mkfill
  |=  [cape=* data=* ned=* idx=@ud]
  ^-  *
  =/  k=@ud  0
  =<  -
  |-  ^-  [* @ud]
  ?:  =(cape &)  [data k]
  ?^  cape
    ?@  data  [data k]
    =/  h  $(cape -.cape, data -.data, ned (hedo ned))
    =/  t  $(cape +.cape, data +.data, ned (telo ned), k +.h)
    [[-.h -.t] +.t]
  |-  ^-  [* @ud]
  ?:  |(?=(@ ned) =([%none ~] ned) =([%this ~] ned))
    [(snag (mod (add idx (mul k (add 37 (mul 11 idx)))) np) pool) +(k)]
  =/  h  $(ned (hedo ned))
  =/  t  $(ned (telo ned), k +.h)
  [[-.h -.t] +.t]
=/  s=*
  ?:  (lth idx 4)
    (mksub cape.less.b data.less.b need.c0 (snag idx `(list *)`~[0 1 [0 0] [[0 0] 0]]))
  (mkfill cape.less.b data.less.b need.c0 idx)
=/  a0=(unit (list *))  (split need.c0 s)
?~  a0  $(idx +(idx), nos0 +(nos0))
=/  a1=(unit (list *))  (split need.c1 s)
?~  a1  $(idx +(idx), nos1 +(nos1))
=/  ref  (fnock s fol.b 6.000)
?:  &(?=(~ r.ref) =(0 u.ref))  $(idx +(idx), skip +(skip))
=/  mkregs
  |=  v=(list *)
  ^-  (map @uvre (unit *))
  =|  out=(map @uvre (unit *))
  =/  r=@uvre  `@`0
  |-  ^-  (map @uvre (unit *))
  ?~  v  out
  $(out (~(put by out) r `i.v), v t.v, r +(r))
=.  xlog.cache.state  ~
=^  t1=tone  ..^poke
  (eval-blob [(mkregs u.a1) ~] (~(got by blocks.c1) 0w0) c1 ~ ~)
=/  l1=(list @)  xlog.cache.state
=.  xlog.cache.state  ~
=^  t0=tone  ..^poke
  (eval-blob [(mkregs u.a0) ~] (~(got by blocks.c0) 0w0) c0 ~ ~)
=/  l0=(list @)  xlog.cache.state
=?  ok  ?=(%0 -.t0)  +(ok)
=?  dt  !=(t0 t1)
  ~&  [%xpdiff %tone nam.i.cases `@ux`(mug b) idx -.t0 -.t1]
  ~&  [%xpdetail ^-(* s)]
  +(dt)
=?  dl  !=(l0 l1)
  ~&  [%xpdiff %log nam.i.cases `@ux`(mug b) idx (lent l0) (lent l1)]
  +(dl)
$(idx +(idx), both +(both), nlog (add nlog (lent l0)))
'''


def lib(brk, fall=None, forced=False, state=False, pas=False, live=False):
    src = open(os.path.join(W, 'desk/lib/nock-compilation.hoon')).read().split('\n')

    def ins(anchor, lines, after=False, sub=None):
        k = [i for i in range(len(src)) if src[i] == anchor]
        assert len(k) == 1, (anchor, len(k))
        if sub is not None:
            src[k[0]] = sub
        else:
            i = k[0] + 1 if after else k[0]
            src[i:i] = lines

    ins('    :+  |(moved !=(need-pessimized need.u.s-previous))',
        ['    ~?  &(done !=(need-pessimized need-new))  [%xpess `@ux`(mug b)]'])
    ins('      =.  gen  ~(soft-done comp gen)',
        ['      ~&  :*  %xsoft  `@ux`(mug b)  ~(wyt by soft.gen)',
         '              (lent (skim ~(tap by soft.gen) |=([o=@uwoo s=soft-call] ?=(^ req.s))))',
         '          =='])
    ins('    =^  p=prod  cor  (poke %dire a.fin.b &)', ['    ~&  %xj'])
    ins('    =^  p=prod  cor  (poke %dire a.pole &)', ['    ~&  %xc'])
    ins('    ?:  |(?=(~ req) dropping)  [[%next [[ned ~] ~ ~] [~ then.nex]] gen]',
        ['    ~?  ?=(^ req)  [%xfall `@ux`(mug b) (lent req) dropping ?=(^ (~(get by call.cole.jets.long-ska) b))]'])
    if forced:
        ins('      =/  res=next-resolved  [%next [[ned.bak ~] ~ ~] ~ o]', FORCED.rstrip('\n').split('\n'))
    if live:
        ins('      ?~  pessimized  (~(to-straight comp gen) res)', LIVE.split('\n'))
    if state:
        ins('      =^  coerced=next-resolved  gen', [STATE_PRE])
        ins('        (~(coerce-soft comp gen) u.pessimized res)', STATE.rstrip('\n').split('\n'), after=True)
    if pas:
        ins('      sure=(map bell need-ordered)  ::  what each reads first thing (+sure-of)', PASS_CACHE, after=True)
        k = [i for i in range(len(src)) if src[i] == '      (finish `need-pessimized)']
        assert len(k) == 1 and src[k[0] + 1] == '    cache', k
        src[k[0] + 1:k[0] + 2] = [
            '    ?.  &(done !=(need-pessimized need-new))  cache',
            '    cache(xpass (~(put by xpass.cache) b [(finish ~) (finish `need-pessimized)]))']
        for a, l in PASS_LOG.items():
            ins(a, [l], after=True)
        ins(PASS_NOK[0], [PASS_NOK[1]])
    if fall is not None:
        ins('    =^  p=prod  cor  (poke %dire a.fin.b &)',
            ['    ~?  (~(has in xset) (mug a.fin.b))  [%xjb `@ux`(mug a.fin.b) (xsteps (load s.fin.b) fol.a.fin.b)]'])
        ins('++  eval-blob',
            ['++  xset  ^-  (set @)  (silt `(list @)`~[%s])' % ' '.join(fall),
             '++  xsteps',
             '  |=  [s=* f=*]',
             '  ^-  @ud',
             '  =/  q  (xfnock s f 6.000)',
             '  ?:  &(?=(~ r.q) =(0 u.q))  0',
             '  (sub 6.000 u.q)',
             '++  xfnock'] + XFNOCK.split('\n'))
    if brk:
        ins('    =/  regs-new=(map @uvre (unit *))  [[`@`0 `(load s.fin.b)] ~ ~]', None,
            sub='    =/  regs-new=(map @uvre (unit *))  [[`@`0 `[(load s.fin.b) 0]] ~ ~]')
        ins('    =/  regs-new=(map @uvre (unit *))  [[`@`0 `(load s.pole)] ~ ~]', None,
            sub='    =/  regs-new=(map @uvre (unit *))  [[`@`0 `[(load s.pole) 0]] ~ ~]')
    return '\n'.join(src)


def gen(out, which, brk, sl, cases_text=None, pre='', hint=False, notr=False, skip=(), falls=False, fall=None, fall_k=None, known=None, state=False, pas=None, pas_brk=False, live=False):
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, 'lib.hoon'), 'w').write(lib(brk, fall, falls, state, pas is not None, live))
    body = cases_text if cases_text is not None else ''.join(SETS[w] for w in which)
    # the cases, one per `:-  %name`
    parts = re.split(r'(?m)^(?=      :-  %)', body)
    parts = [p for p in parts if p.strip()]
    if sl:
        k, n = sl
        parts = parts[k::n]
    hd = '=/  cases=(list [nam=@tas gat=*])\n  :~\n' + ''.join(parts) + '  ==\n'
    fols = set(FOLS.get(w, FOL) for w in which)
    assert len(fols) == 1, 'sets with different formulas'
    px = set(POOLX.get(w, '~') for w in which)
    assert len(px) == 1, 'sets with different pools'
    drv = DRIVER.replace('FOLHERE', fols.pop()).replace('POOLXHERE', px.pop()).replace('PREHERE', pre)
    sk = ('?:  (~(has in (silt `(list @)`~[%s])) (mug b))  $(keys t.keys)\n' % ' '.join(skip)) if skip else ''
    drv = drv.replace('HINTHERE', NOTR if notr else FALLS if falls else sk + HINT if hint else '')
    if known is not None:
        # (track S5) the entry poked as `%full` pokes it: the subject KNOWN (`&+sub`), not `[| ~]`
        assert drv.count('(ska-poke [[| ~] ') == 1
        drv = drv.replace('(ska-poke [[| ~] ', '(ska-poke [[& %s] ' % known)
    if pas is not None:
        # (track S11) the pass runs in place of the per-key runs; the caches' new fields emptied per case
        assert drv.count('=/  cn=straight-out  p.pn\n') == 1
        i = drv.index('=/  cn=straight-out  p.pn\n')
        drv = drv[:i] + MKSUB + PASS_DRV.replace('PASSK', str(pas))
        if pas_brk:
            # the control: the plain straight's first argument wrapped, so a run that reads it differs
            old = '(eval-blob [(mkregs u.a0) ~] (~(got by blocks.c0) 0w0) c0 ~ ~)'
            assert drv.count(old) == 1
            drv = drv.replace(old, old.replace('(mkregs u.a0)', '(mkregs ?~(u.a0 ~ [[%xbrk i.u.a0] t.u.a0]))'))
        # no whole-subject compile: only the n-ary straights are asked
        for old in ('=^  pm=prod  ..poke  (poke [%dire b &])\n', '?>  ?=(%ir -.pm)\n'):
            assert drv.count(old) == 1
            drv = drv.replace(old, '', 1)
        old = '=.  inl.cache.state  *(map bell nomm)\n'
        assert drv.count(old) == 1
        drv = drv.replace(old, old + '=.  xpass.cache.state  ~\n=.  xlog.cache.state  ~\n')
    if fall is not None:
        drv = drv.replace('HINTHERE', '')
        drv = drv.replace('=/  cn=straight-out  p.pn\n',
                          '?.  (~(has in (silt `(list @)`~[%s])) (mug b))  $(keys t.keys)\n=/  cn=straight-out  p.pn\n'
                          % ' '.join(fall), 1)
        assert drv.count('~&  %xn\n') == 1
        drv = drv.replace('~&  %xn\n', '~&  [%xn (sub 6.000 u.ref) ?=(%0 -.a)]\n')
        # the first four subjects follow the NEED (S4's `mkSub` of Glue/SoftContractPessCheck.lean):
        # the bell's data where the sock knows, else the pessimized need's cells with a leaf of
        # `0`, `1`, `[0 0]`, `[[0 0] 0]` at each `this`: they split, and a try on an atom leaf fails
        old = '=/  s=*  (fill cape.less.b data.less.b idx (gth nh 1))\n'
        assert drv.count(old) == 1
        drv = drv.replace(old, MKSUB + '=/  s=*\n  ?:  (lth idx 4)\n'
                          '    (mksub cape.less.b data.less.b need.cn (snag idx `(list *)`~[0 1 [0 0] [[0 0] 0]]))\n'
                          '  (fill cape.less.b data.less.b idx (gth nh 1))\n')
        # per bell: the ends of the OPTIMIZED n-ary straight that call the bell itself by subject;
        # per need-shaped subject: whether it splits and whether the fuel-bounded Nock ends on it
        drv = drv.replace('=/  cn=straight-out  p.pn\n', '=/  cn=straight-out  p.pn\n'
                          '~&  [%xself `@ux`(mug b) (lent (skim ~(val by blocks.cn) |=(bl=blob-out ?&(?=(?(%jsp %jsf) -.fin.bl) =(a.fin.bl b)))))]\n', 1)
        old = '=/  ref  (fnock s fol.b 6.000)\n'
        assert drv.count(old) == 1
        drv = drv.replace(old, old + '~?  (lth idx 4)  [%xs idx ?=(^ (split need.cn s)) !&(?=(~ r.ref) =(0 u.ref))]\n')
        if fall_k is not None:
            old = '=/  tot=@ud  ?:(=(0 nh) 1 np)\n'
            assert drv.count(old) == 1
            drv = drv.replace(old, '=/  tot=@ud  ?:(=(0 nh) 1 (min np %d))\n' % fall_k)
    open(os.path.join(out, 'ck.hoon'), 'w').write(hd + drv)
    print('%d cases' % len(parts))


def summ(path, verbose=False, hint=False):
    ls = [l.rstrip('\n') for l in open(path, errors='replace')]
    ls = [l for l in ls if l.startswith('[%x') or l.startswith('%x') or l.startswith('exit')]
    ex = [l for l in ls if l.startswith('exit')]
    ls = [l for l in ls if not l.startswith('exit')]
    h = len(ls) // 2
    if h and ls[:h] == ls[h:]:
        ls = ls[:h]
    else:
        # the harness evaluates twice: keep the first evaluation (up to the first %xdone)
        k = [i for i, l in enumerate(ls) if l.startswith('[%xdone')]
        if k:
            ls = ls[:k[0] + 1]
    pess, soft = set(), {}
    bells = {}   # (case, mug) -> dict
    cur = None
    mode = None
    diffs = []
    order = []
    for l in ls:
        if l.startswith('[%xpess'):
            pess.add(l.split()[1].rstrip(']'))
        elif l.startswith('[%xsoft'):
            f = l.strip('[]').split()
            m = f[1]
            a, b = int(f[2].replace('.', '')), int(f[3].replace('.', ''))
            o = soft.get(m, (0, 0))
            soft[m] = (max(o[0], a), max(o[1], b))
        elif l.startswith('[%xb '):
            f = l.strip('[]').split()
            cur = (f[1], f[2])
            bells[cur] = dict(nargs=f[3], holes=f[4], n=0, npess=0, m=0, mpess=0, t=None)
            order.append(cur)
        elif l == '%xn':
            mode = ['n', 0]
        elif l == '%xm':
            mode = ['m', 0]
        elif l in ('%xj', '%xc'):
            if mode:
                mode[1] += 1
        elif l == '%xe':
            d = bells[cur]
            d[mode[0]] += 1
            if mode[1]:
                d[mode[0] + 'pess'] += 1
            mode = None
        elif l.startswith('[%xt '):
            bells[cur]['t'] = l
        elif l.startswith('[%xdiff') or l.startswith('[%xargs'):
            diffs.append(l)
    kinds = {}
    noprod = False
    for key in order:
        d = bells[key]
        mug = key[1]
        kind = 'pess' if mug in pess else 'soft-try' if soft.get(mug, (0, 0))[1] else \
            'soft' if soft.get(mug, (0, 0))[0] else 'plain'
        if hint and kind == 'pess' and soft.get(mug, (0, 0))[0]:
            kind = 'pess-soft'
        t = d['t'] or ''
        # [%xt name mug runs skip nosplit differ-n differ-m products] (an older output: `runs=5 ..`)
        tf = [x.split('=')[-1].replace('.', '') for x in t.strip('[]').split()[3:]]
        NM = ['runs', 'skip', 'nosplit', 'differ-n', 'differ-m', 'ok']
        g = lambda nm: int(tf[NM.index(nm)]) if NM.index(nm) < len(tf) else -1
        row = (g('runs'), g('skip'), g('nosplit'), d['n'], d['npess'], g('differ-n'), d['m'], d['mpess'], g('differ-m'), g('ok'))
        noprod = noprod or row[9] < 0
        k = kinds.setdefault(kind, [0] * 11)
        k[0] += 1
        for i, v in enumerate(row):
            k[i + 1] += max(v, 0)
        if verbose:
            print(key[0], mug, kind, 'holes', d['holes'], 'nargs', d['nargs'],
                  'runs %d skip %d nosplit %d | nary %d pess-path %d differ %d | mono %d pess-path %d differ %d | products %d' % row,
                  '' if d['t'] else 'UNFINISHED')
    print('kind      bells  runs  skipped nosplit | n-ary runs  with a %jsp/%csl  differ | mono runs  with a %jsp/%csl  differ | runs with a product')
    for kind in ('plain', 'soft', 'soft-try', 'pess', 'pess-soft'):
        if kind in kinds:
            k = kinds[kind]
            print('%-9s %5d %5d %7d %7d | %10d %17d %7d | %9d %17d %7d | %s' %
                  tuple([kind] + k[:10] + [k[10] if noprod is False else 'not counted']))
    print('differences: %d' % len(diffs))
    for l in diffs:
        print('  ' + l[:600])
    print(' '.join(ex), '| %xdone:', [l for l in ls if l.startswith('[%xdone')])


def summ_notr(path):
    """--notr: per bell (first evaluation, one line per mug) the hint flag and the trace-hint ops of
    its raw n-ary / whole-subject straights; a hint-free bell with one is a counterexample of
    `SoftNoTr` (n-ary) or of its whole-subject twin."""
    seen = {}
    for l in open(path, errors='replace'):
        if l.startswith('[%xdone'):
            break
        if l.startswith('[%xnotr'):
            f = l.strip().strip('[]').split()
            mug, hin = f[2], f[3] == '%.y'
            tn, tm = int(f[4].replace('.', '')), int(f[5].replace('.', ''))
            seen.setdefault(mug, (f[1], hin, tn, tm, f[6] == '%.y', f[7].rstrip(']') == '%.y'))
    rows = {}
    for mug, (nam, hin, tn, tm, hn, hm) in seen.items():
        k = rows.setdefault(hin, [0, 0, 0, 0, 0])
        k[0] += 1
        k[1] += hn
        k[2] += tn > 0
        k[3] += hm
        k[4] += tm > 0
    print('nomm       bells  raw n-ary  with a trace op | raw mono  with a trace op')
    for hin in (False, True):
        if hin in rows:
            k = rows[hin]
            print('%-9s %6d %10d %16d | %8d %15d' % (('hinted' if hin else 'hint-free',) + tuple(k)))
    bad = [(m, v) for m, v in seen.items() if not v[1] and (v[2] or v[3])]
    print('hint-free bells with a trace op: %d' % len(bad))
    for m, v in bad:
        print('  ', v[0], m, 'n-ary', v[2], 'mono', v[3])


def first_eval(path):
    """The lines of the first evaluation (the harness evaluates twice): up to the first %xdone."""
    out = []
    for l in open(path, errors='replace'):
        l = l.rstrip('\n')
        out.append(l)
        if l.startswith('[%xdone'):
            break
    return out


def summ_pass(path):
    """--pass (track S11): the `[%xpt name mug both skip nos0 nos1 dtone dlog prod queries]` lines, one
    per bell (the output repeats), summed; and the bells with tries (`[%xfall ..]`)."""
    rows, fall = {}, set()
    for l in open(path):
        l = l.strip()
        if l.startswith('[%xpt '):
            f = l.strip('[]').split()
            rows[f[2]] = [int(x.replace('.', '')) for x in f[3:11]]
        elif l.startswith('[%xfall '):
            fall.add(l.strip('[]').split()[1])
    for nm, sel in (('all', rows), ('with tries', [m for m in rows if m in fall])):
        t = [sum(rows[m][i] for m in sel) for i in range(8)]
        print('%-10s bells %3d (with runs %3d)  runs %5d  skipped %4d  nosplit plain %4d pess %4d  '
              'differ: tone %d log %d  products %d  queries %d'
              % (nm, len(sel), sum(1 for m in sel if rows[m][0] > 0), *t))


def summ_state(path):
    """--state (track S9): the `[%xst ..]` lines, per fact the rows where it fails (`drop` is asked
    `%.n`, every other fact `%.y`), over all pessimized finishes and over those with a fall."""
    names = ['fall', 'drop', 'dn', 'hl', 'dnd', 'hcn', 'lab', 'acyc', 'hu', 'huall', 'downid']
    # track S12: the static facts of `PlainLive` at g (`Glue/SoftContractFallFrame.lean`): `ent` the entry o
    # a label of g below bo-gen, `jlt` every jump of g below bo-gen (JmpLt), `live` every register live at o
    # in the blocks of g unproxied by cond of g (`Live (unpM g) o`) a register of `ned.bak`; control
    # `livep` the same on the proxied blocks; `nlive` the number of registers live at o
    names2 = ['ent', 'jlt', 'live', 'livep']
    rows = []
    lines, acc = [], None
    for l in open(path):
        if acc is not None:
            acc.append(l.strip())
            if l.strip() == ']':
                lines.append('[%xst ' + ' '.join(acc[:-1]) + ']')
                acc = None
        elif l.startswith('[ %xst'):
            acc = []
        elif l.startswith('[%xst '):
            lines.append(l)
    for l in lines:
        t = l.strip().strip('[]').split()
        mug, fl = t[1], t[2:2 + len(names)]
        v = dict(zip(names, [x == '%.y' for x in fl]))
        v['nbl'], v['ncond'] = (int(x.replace('.', '')) for x in t[2 + len(names):4 + len(names)])
        ext = t[4 + len(names):]
        if ext:
            v.update(zip(names2, [x == '%.y' for x in ext[:len(names2)]]))
            v['nlive'] = int(ext[len(names2)].replace('.', ''))
        rows.append((mug, v))
    falls = [r for r in rows if r[1]['fall']]
    print('pessimized finishes %d (%d bells), with a fall %d (%d bells)' % (
        len(rows), len({m for m, _ in rows}), len(falls), len({m for m, _ in falls})))
    print('blocks max %d, cond keys max %d' % (max((v['nbl'] for _, v in rows), default=0),
                                              max((v['ncond'] for _, v in rows), default=0)))
    for n in names[1:] + [x for x in names2 if rows and x in rows[0][1]]:
        bad = [m for m, v in rows if v[n] == (n == 'drop')]
        badf = [m for m, v in falls if v[n] == (n == 'drop')]
        print('%-5s fails at %d (with a fall: %d) %s' % (n, len(bad), len(badf), ' '.join(sorted(set(bad)))[:300]))
    if rows and 'nlive' in rows[0][1]:
        nl = [v['nlive'] for _, v in rows]
        print('live at o: max %d, total %d, finishes with none live %d' % (max(nl), sum(nl), nl.count(0)))


def summ_live(path):
    """--live (track S13): the `[%xlv ..]` lines, per kind of finish (`~` / pessimized) the finishes where
    `ent`, `jlt`, `live` fail, and the registers live at the entry that are no register of the baked need."""
    rows, acc = [], None
    for l in open(path):
        if acc is not None:
            acc.append(l.strip())
            if l.strip() == ']':
                rows.append(' '.join(acc[:-1]))
                acc = None
        elif l.startswith('[ %xlv'):
            acc = []
        elif l.startswith('[%xlv '):
            rows.append(l.strip()[6:-1])
    rs = []
    for r in rows:
        t = r.split()
        rs.append((t[0], t[1] == '%.y', t[2] == '%.y', t[3] == '%.y', t[4] == '%.y',
                   int(t[5].replace('.', '')), int(t[6].replace('.', ''))))
    for pes, nm in ((False, '~ finish'), (True, 'pessimized')):
        x = [r for r in rs if r[1] == pes]
        print('%-10s finishes %d (bells %d)' % (nm, len(x), len({r[0] for r in x})))
        for i, n in ((2, 'ent'), (3, 'jlt'), (4, 'live')):
            bad = [r[0] for r in x if not r[i]]
            print('  %-5s fails at %d finishes (%d bells) %s' % (n, len(bad), len(set(bad)), ' '.join(sorted(set(bad)))[:400]))
        if x:
            print('  live at o: max %d, total %d; not a register of ned.bak: max %d, total %d' % (
                max(r[5] for r in x), sum(r[5] for r in x), max(r[6] for r in x), sum(r[6] for r in x)))


def summ_falls(path):
    """--falls: the pessimized straights (`[%xpess ..]`) and those with a fall (`[%xfall ..]` with
    `drop` false), one row per bell mug, with the hint flag of the key (`[%xfk ..]`)."""
    pess, fall, hin, case, cur, frc = set(), {}, {}, {}, None, {}
    for l in first_eval(path):
        f = l.strip().strip('[]').split()
        if l.startswith('[%xcase'):
            cur = f[1]
        elif l.startswith('[%xpess'):
            pess.add(f[1])
            case.setdefault(f[1], cur)
        elif l.startswith('[%xfall'):
            n, drop, ring = int(f[2].replace('.', '')), f[3] == '%.y', f[4] == '%.y'
            if not drop and n > 0:
                o = fall.get(f[1], (0, False))
                fall[f[1]] = (max(o[0], n), o[1] or ring)
            case.setdefault(f[1], cur)
        elif l.startswith('[%xforced'):
            frc[f[1]] = frc.get(f[1], True) and f[2] == '%.y'
        elif l.startswith('[%xfk'):
            hin.setdefault(f[2], f[3] == '%.y')
            case.setdefault(f[2], f[1])
    print('pessimized bells: %d; with a fall (tries, not dropping): %d' % (len(pess), len(fall)))
    rows = {}
    for m in pess | set(fall):
        k = ('fall' if m in fall else 'no-fall', {True: 'hinted', False: 'hint-free', None: 'not-a-key'}[hin.get(m)])
        rows[k] = rows.get(k, 0) + 1
    for k in sorted(rows):
        print('  %-8s %-10s %d' % (k[0], k[1], rows[k]))
    live = [m for m in fall if frc.get(m) is False]
    print('with a fall the sock does not force (a subject that fits the bell can fail a try): %d; forced: %d; '
          'not checked: %d' % (len(live), len([m for m in fall if frc.get(m)]), len([m for m in fall if m not in frc])))
    print('the bells with a fall (mug case tries ring hint forced):')
    for m in sorted(fall, key=lambda m: (case.get(m) or '', m)):
        print('%s %s tries %d %s %s %s%s' % (m, case.get(m), fall[m][0], '%jsf' if fall[m][1] else '%jsp',
              {True: 'hinted', False: 'hint-free', None: 'not-a-key'}[hin.get(m)],
              {True: 'forced', False: 'LIVE', None: '?'}[frc.get(m)], '' if m in pess else ' NOT-%xpess'))


def summ_fall(path):
    """--fall: per bell, the n-ary runs, those whose run takes the fall of +coerce-soft (an `%xjb` of
    the bell itself with the steps of `[s fol.b]`), and of those the ones where +mink gave a
    product (the others crash: +mink ends there too)."""
    bells, order, cur, run, selfn = {}, [], None, None, {}
    for l in first_eval(path):
        f = l.strip().strip('[]').split()
        if l.startswith('[%xself'):
            selfn[f[1]] = int(f[2].replace('.', ''))
        elif l.startswith('[%xs '):
            bells[cur]['xs'].append((f[2] == '%.y', f[3] == '%.y'))
        elif l.startswith('[%xb '):
            cur = f[2]
            bells[cur] = dict(case=f[1], n=0, fall=0, fallok=0, other=0, t=None, xs=[], holes=f[4])
            order.append(cur)
        elif l.startswith('[%xn '):
            run = dict(steps=f[1], ok=f[2] == '%.y', fall=False, other=False)
        elif l.startswith('[%xjb') and run is not None:
            if f[1] == cur and f[2] == run['steps']:
                run['fall'] = True
            elif f[1] == cur:
                run['other'] = True
        elif l == '%xm':
            run = None
        elif l == '%xe' and run is not None:
            d = bells[cur]
            d['n'] += 1
            d['fall'] += run['fall']
            d['fallok'] += run['fall'] and run['ok']
            d['other'] += run['other'] and not run['fall']
            run = None
        elif l.startswith('[%xt '):
            bells[cur]['t'] = l
    tot = [0, 0, 0, 0, 0]
    print('mug case holes self-ends | n-ary runs  fall taken  of them a product  of them a crash | a self-call with '
          'fewer steps only | need-shaped subjects: split, and +mink ends in 6,000 steps')
    for m in order:
        d = bells[m]
        print('%s %s %s %s | %d %d %d %d | %d | %s%s' % (m, d['case'], d['holes'], selfn.get(m, '?'), d['n'], d['fall'],
              d['fallok'], d['fall'] - d['fallok'], d['other'],
              ' '.join('%s%s' % ('s' if a else '-', 'e' if b else '-') for a, b in d['xs']) or '-',
              '' if d['t'] else ' UNFINISHED'))
        tot[0] += 1
        tot[1] += d['n']
        tot[2] += d['fall']
        tot[3] += d['fallok']
        tot[4] += d['fall'] > 0
    print('bells %d, n-ary runs %d, runs taking the fall %d (%d with a product), bells with such a run %d' % tuple(
        tot[:1] + tot[1:4] + tot[4:]))


def merge(paths):
    """--merge: the `--sum -v` rows of several runs, one per bell mug (a finished row wins)."""
    seen = {}
    pat = (r'(%\S+) (0x\S+) (\S+) holes \S+ nargs \S+ runs (-?\d+) skip (-?\d+) nosplit (-?\d+) \| nary (\d+) '
           r'pess-path (\d+) differ (-?\d+) \| mono (\d+) pess-path (\d+) differ (-?\d+) \| products (-?\d+)(.*)')
    for f in paths:
        for l in open(f):
            m = re.match(pat, l)
            if m and (m.group(2) not in seen or (seen[m.group(2)][2] and 'UNFINISHED' not in m.group(14))):
                seen[m.group(2)] = (m.group(3), [int(m.group(i)) for i in range(4, 14)], 'UNFINISHED' in m.group(14))
    rows = {}
    for kind, v, unf in seen.values():
        k = rows.setdefault(kind, [0] * 12)
        k[0] += 1
        for i, x in enumerate(v):
            k[i + 1] += max(x, 0)
        k[11] += unf
    print('kind      bells  runs  skipped nosplit | n-ary runs  %jsp/%csl  differ | mono runs  %jsp/%csl  differ | products | unfinished')
    for kind in ('plain', 'soft', 'soft-try', 'pess', 'pess-soft'):
        if kind in rows:
            print('%-9s %5d %5d %7d %7d | %10d %10d %7d | %9d %10d %7d | %8d | %d' % tuple([kind] + rows[kind]))
    print('bells:', len(seen))


if __name__ == '__main__':
    if sys.argv[1] == '--search':
        # softrun.py --search OUTDIR SEED N: the light driver over N generated cases; then
        # softrun.py --found out.txt OUTDIR/cases.txt > found.txt: the cases with a [%xpess ..]
        out, seed, n = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        os.makedirs(out, exist_ok=True)
        open(os.path.join(out, 'lib.hoon'), 'w').write(lib(False))
        cs = gen_cases(seed, n)
        open(os.path.join(out, 'cases.txt'), 'w').write(cs)
        open(os.path.join(out, 'ck.hoon'), 'w').write(
            '=/  cases=(list [nam=@tas gat=*])\n  :~\n' + cs + '  ==\n' + SEARCH.replace('FOLHERE', FOLS['pess0']))
        sys.exit(0)
    if sys.argv[1] == '--found':
        cur = None
        hit = []
        for l in open(sys.argv[2], errors='replace'):
            if l.startswith('[%xcase'):
                cur = l.split()[1].rstrip(']\n')
            elif l.startswith('[%xpess') and cur not in hit:
                hit.append(cur)
        parts = [p for p in re.split(r'(?m)^(?=      :-  %)', open(sys.argv[3]).read()) if p.strip()]
        for p in parts:
            if re.match(r'      :-  (%\S+)', p).group(1) in hit:
                sys.stdout.write(p)
        sys.stderr.write('%d cases pessimize: %s\n' % (len(hit), ' '.join(hit)))
        sys.exit(0)
    if sys.argv[1] == '--merge':
        merge(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1] == '--sum-falls':
        summ_falls(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == '--sum-pass':
        summ_pass(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == '--sum-live':
        summ_live(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == '--sum-state':
        summ_state(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == '--sum-fall':
        summ_fall(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == '--sum-notr':
        summ_notr(sys.argv[2])
        sys.exit(0)
    if sys.argv[1] == '--sum':
        summ(sys.argv[2], '-v' in sys.argv, '--hint' in sys.argv)
        sys.exit(0)
    which = ['soft']
    if '--set' in sys.argv:
        w = sys.argv[sys.argv.index('--set') + 1]
        which = list(SETS) if w == 'all' else w.split(',')
    sl = None
    if '--slice' in sys.argv:
        i = sys.argv.index('--slice')
        sl = (int(sys.argv[i + 1]), int(sys.argv[i + 2]))
    ct = None
    if '--cases' in sys.argv:
        ct = open(sys.argv[sys.argv.index('--cases') + 1]).read()
    pre = ''
    if '--pre' in sys.argv:
        pre = open(sys.argv[sys.argv.index('--pre') + 1]).read()
    skip = ()
    if '--skip' in sys.argv:
        skip = [l.strip() for l in open(sys.argv[sys.argv.index('--skip') + 1]) if l.strip()]
    fall = None
    if '--fall' in sys.argv:
        fall = [l.split()[0] for l in open(sys.argv[sys.argv.index('--fall') + 1]) if l.strip()]
    fall_k = int(sys.argv[sys.argv.index('--fall-k') + 1]) if '--fall-k' in sys.argv else None
    gen(sys.argv[1], which, '--break' in sys.argv, sl, ct, pre, '--hint' in sys.argv, '--notr' in sys.argv, skip,
        '--falls' in sys.argv, fall, fall_k, sys.argv[sys.argv.index('--known') + 1] if '--known' in sys.argv else None,
        '--state' in sys.argv,
        (int(sys.argv[sys.argv.index('--pass-k') + 1]) if '--pass-k' in sys.argv else 64) if '--pass' in sys.argv else None, '--pass-break' in sys.argv,
        live='--live' in sys.argv)
