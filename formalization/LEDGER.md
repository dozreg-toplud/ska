# LEDGER: what `Full` rests on (track G, 2026-11-28, fourteenth pass)

`Full` (`core/Statement.lean`) is proved by `Assembly.full_of` from one
structure, `Assembly.Gap lib pk InvC`, with eight fields.  This file traces
each field down to its OPEN LEAVES.  Every declaration named here is checked
to exist in `lemmas/Glue/AuditGlue.lean` (`#check`; track P's route
too, since M15 closed), and the theorems of
`lemmas/Glue/` have their axioms printed there (all within `propext`,
`Classical.choice`, `Quot.sound`).  A line that could not be verified is
marked *not checked*; names on a track branch that is not merged are marked
*(branch -x, not merged)*.  The marks *[255], not checked here* are from
the fourth pass (base 23a62c2).  The sixth pass is at base e4dfa5c (digest
[269]: every track merged through [269]); the names it adds from digest
entries [256] to [269] are checked in `AuditGlue.lean` (section "sixth
pass") unless marked *not checked*.  The seventh pass is at base c9f611e (digest
[272]); its names (digest [270] to [272] and track G's `inlAnnot` files)
are checked in `AuditGlue.lean` (section "seventh pass").  The eighth pass is at
base eb51715 (digest [282]); track G's new names are checked in `AuditGlue.lean`
(section "eighth pass"); names of other tracks from digest [273] to [282] are
*not checked here* (taken from the digest).  The ninth pass is at base 776fe98
(digest [292]); track G's new names are checked in `AuditGlue.lean` (section
"ninth pass"); names of other tracks from digest [283] to [295] are *not
checked here* (taken from the digest and the coordinator).

The tenth pass is at base 34b83be (digest [299]); track G's new names are
checked in `AuditGlue.lean` (section "tenth pass"); names of other tracks
from digest [296] to [299] and the brief are *not checked here*.

The eleventh pass is at base 812e4aa (digest [302]: every track merged
through [302], the FIXED compiler, pill 03d6233e...), with integration
75dffca (track D's leaves at 6e1dff4, track C) merged in; track G's new names are checked in
`AuditGlue.lean` (section "eleventh pass"); the names of other tracks from
digest [296] to [302] cited below were FOUND in the tree at 812e4aa (grep,
file named), not `#check`ed, except track D's four leaves (checked).

The twelfth pass is at base fbf606d (digest [305]); track G's new names are
checked in `AuditGlue.lean` (section "twelfth pass"); names of other tracks
from digest [303] to [305] are *not checked here* (taken from the digest).

The thirteenth pass is at base e4345c23 (digest [314]; K's [315] merge
09681a71 is NOT in this tree).  Its names, and the names of other tracks
from digest [306] to [314] that it cites, are checked in
`lemmas/Glue/AuditGlue13.lean` (a second audit file, so that neither audit
exceeds the 3500M cap); names from [315] are *not checked here*.

The fourteenth pass is at base b413dd78 with the integration branch 9000589d
merged in (3db60b97).  Its names are checked in `lemmas/Glue/AuditGlue14.lean`
(axioms of `gap14` and its parts); the names of other tracks it cites
(`InvK`, `inlAnnot_of_invK`, `pokeModel_fullReachP9U`, `GateRest6All`,
`kimid_false`, `pokeModel_fullReachP11`) were FOUND in this tree.  The
assembly is now `gap17` (section 10); sections 10a, 10b, 10c and 10d keep the lists of `gap16`, `gap15`, `gap14` and `gap13`.

## THE ASSEMBLY (thirteenth pass): where `Full` stands, in ONE theorem

`Glue.gap13` (`lemmas/Glue/Assemble13.lean`) proves the WHOLE `Gap` (all
eight fields), and `Glue.full13` proves `Full` from it by `full_of`.  It is
stated for track P's route and for any class pair `FM`, `FN`:

    gap13 Ar ref D (hR : Route13 Ar env jet fold frozen bf regOf jetsOf newOf)
      (hP : PokeLeaves13 Ar env jet fold frozen bf jetsOf newOf)
      (hC : CompLeaves13 S Ar libP ref D FM FN) (hK : ClassLeaves13 S libP FM FN)
      (hH : HaltLeaves13 Ar ref env jet fold frozen bf regOf) (hF : FormatLeaves13) :
      Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar)) (liftInv (enc flagsOf) (InvSM libP ref))

`lib` is `libP`, `pk` is the model on nouns of track P (`enc flagsOf`), and
`InvC` is `InvSM` (the memo invariant of section 3.2).  `Route13` holds only
CHOICES of parameters (the arms of P's route, `anaArmP` at the fuel
`anaFuel`, the four `env` equations, the shape of `regOf`).  The other five
records hold the LEAVES, one field each, listed with owners in section 10.

The class pair enters only through `ClassLeaves13` (the raw contracts, `OptIn`,
the entry and the totality of the pill's `+optimize` on the class).  That
record is closed under union (`classLeaves_or`).  It is PROVED with no leaf on
`FragX` (`classLeaves_fragX`), and on `PlainCalls` (`PlainCallsM = MonoCalls ∩
PlainM`, `PlainCallsN = NaryCalls ∩ PlainNC`) from track D's `KIMid` and the
two totality leaves (`classLeaves_plain`).  So:

- `gap13_fragX`: the class is `FragX`, and no class leaf is left;
- `gap13_fragXPlain`: the class is `FragX ∪ PlainCalls`, the LARGEST union
  for which both the model contract and every other model fact of the class
  exist today, with three class leaves left (`KIMid`, `OptTotalMono` and
  `OptTotalNary` on `PlainCalls`).

The strongest RESTRICTION of `Full` that the pieces support is therefore this
one.  It holds for the pokes of P's route on code whose every compiled nomm
lies in `FragX ∪ PlainCalls`, which is the content of the leaves `inFragM` and
`inFragN`.  Those two are FALSE of the real compiler today, because real
nomms carry hints, memo keys, `%6` with calls and baked n-ary entries.

THE CLASSES (rows) BY PIECE (columns).  A cell is a theorem name, or the
missing leaf with its owner.

| class | pill link of `+run` / `+compile-unary` | model contract (`RawMonoD` / `RawNaryD`) | raw `OptIn` | entry (`EntryMono` / `-Nary`) | optimizer totality |
|---|---|---|---|---|---|
| `FragX` (pure, `%6`) | K's gate on `DirOk` (`cu_gate_dir_sccDS`, `unaryFinish_of_rest5`); `FragX` admits a `%10` at axis 0, `DirOk` does not (A's `NoAx0`) | `rawMonoM_fragX`, `rawNary_fragX` | `optInMono_fragX`, `optInNary_fragX` | `entryMono_fragX`, `entryNary_fragX` (no leaf: `guardMonoX`, `guardNaryX`) | `optTotalMono_fragX`, `optTotalNary_fragX` (H) |
| `PlainCalls` (indirect calls, no `%6`, no direct call, no hint, nothing baked) | `DirOk` (K) | `rawMonoD_calls`, `rawNaryD_calls` restricted | `optInMono_plain`, `optInNary_plain` (D) | `entryMono_plainK`, `entryNary_plain` from `KIMid` (D) | MISSING `OptTotalMono` / `-Nary` (H finished on `FragX`: the alias pass reads only call-free blocks) |
| `MonoCalls ∩ NoSixM` (direct calls, no `%6`) | `DirOk` (K) | `rawMonoD_calls` (`CallTreeDB`) | MISSING `OptInMono` on `NoSixM` (D) | `entryMono_noSixN` from `OptInMono`, `ReadsInMono`, `KIMid`, `KeyUndefC` (D) and `NskEndC` (G) | MISSING |
| `NaryCalls` with direct calls (`CallTreeDNB`) | `DirOk` (K) | `rawNaryD_callTreeDN` | MISSING (D) | MISSING `GuardNaryC` with `%cal` / `%jmp` (G) | MISSING |
| `%6` with calls (`Six0B`) | `DirOk` (K) | `rawMonoD_six0` | MISSING: D's `IL` is false at `%6`, candidate `ATS6` | MISSING (D's `ATS6`) | MISSING |
| C's general relation (`RunOKGen`) | `DirOk` (K) | per example and at the top only (`finishLUC_contractGD`, `exCons_contract`, `runOKGen_cons00`): no `RawMono` class yet | MISSING | MISSING | MISSING |
| hinted (`CallTreeH`, `CallTreeHU`, J's 20 of 39 arms, `contract_spotArm`) | Q: `comp_run_hintC` (`HintOkC`) on `runLCH` | J at `finishLUCH`, NOT at `finishLUCM` (M16) | MISSING | MISSING | MISSING |
| soft calls (`CallEnv.sof`) | I: `csi_gate_ranked_soft` on `runLCS` | MISSING (M20; `runLCS` differs from the Hoon at `+mede`) | MISSING | MISSING | MISSING |
| baked n-ary | A: `bn_gateB` | MISSING (M5) | MISSING | MISSING (map path of `+to-straight`) | MISSING |

MISFITS (pieces that do not fit as stated), in the order found:

1. Track P's top `pokeModel_fullReachP6L` gives `pokeModel` on `%full`
   only.  `PokeModel` asks every non-hot ovum, and P's `OtherKeeps6` says only
   that the other pokes keep `PGood6`.  BRIDGED by a new leaf `PokeOther13`
   (P: `%dire`, `%fast`, `%jets ~` are the model's) and
   `pokeModel_of_fullOther`.
2. Track P's top takes the gate in the OLD record `UnaryGateAt`.  Track K's
   record is `GateRest5` (built into `UnaryGateAtS`, soft members admitted),
   and K's file says that no map leads from the new record to the old one.
   BRIDGED: `monoLinkGood6_of_rest5` (K's record asked at `PGood6` states
   and read at `.good5`) and `pokeModel_fullReachP6G` (P's proof of
   `pokeModel_fullReachP6` with it).  K's own top `pokeModel_fullReachP5S` is
   over `PGood5` and takes `SccOfIs`, which track Q found FALSE as stated.
3. Track P's top takes any fuel with `FuelOK`, `halting_of_cgMP` takes the
   fuel `anaFuel`.  BRIDGED: `Route13` fixes `anaFuel`, and `gap13` uses
   `fuelOK_anaFuel`.
4. THE STATE RESTRICTION (not bridged, not a short lemma).  `CompHyp` asks
   `unary`, `refMono`, `inlAnnot` and the rest on EVERY `InvB` table and
   cache, while the pill facts hold on REACHED states only.  K's record holds
   at `PGood6` states, and there it gives exactly the equality `refMono` /
   `unary` need (`unaryFinish_of_rest5`: the pill's `+compile-unary` is
   `finishLUCM (S := CSet)` of the code table's nomm, on `DirOk`).  Track Q's
   truthful `inlAnnot_of_inv` (from `InlPill` and `InvBSR`) also holds only on
   the states of an invariant, because `InvBS` over every `InvB` state is
   false (`invBS_false`).  The fix is a `CompHyp` relative to an invariant
   `I` of reached states, with `pokeS_sound` and `pokeS_invKept` re-proved
   relative to it and `InvC := liftInv (enc flagsOf) (InvSM ∧ I)`.  That is a
   restatement of the `PokeM` chain (`Ska/PokeModel.lean`), owner G.
5. The pill link fixes `S := CSet`.  `gap13` is generic in `S`, so it is
   used at `S := CSet`.  Fits.
6. M16 (hints) and M20 (soft calls) keep their classes out of
   `ClassLeaves13`, whose contracts are at `finishLUCM` / `finishLFC`.
   Track J's hinted contracts are at `finishLUCH`, and track I's soft model
   `runLCS` disagrees with the Hoon at `+mede` (the compiler is right, see
   below).
7. Track C's contracts in the general relation are not a class.  They are
   proved per example (`exCons_contract`) or at the top
   (`finishLUC_contractGD`), so they do not enter `ClassLeaves13` until C's
   `runOKGen_all` / `contract_all` exists.

DIGEST [306] TO [315] (beyond the table):
- [306], [312] P: `+eval-finalized` linked, the SCC loop rests on Q's
  `SccsLeafAt` alone, then nothing about `+scc-of`, `+tarjan` or the loop is
  assumed (`pokeModel_fullReachP6L` over `PGood6 = PGood5 + ColeDom`).
  FINDING of P: `hJC` was false as stated (`coleCohM_put_bad`), restated
  `JetsOfCole6`.
- [307], [313] F: the pass-loop fix (dab8478) is merged since [300].  On
  the fixed loop `passLoop_returns_k` (one component returns from
  `KruskalBT`, `RunHalts` and a push tree), `PassGrowG` proved.  `CgHalts`
  itself is still open, and `FinBranch` is entangled with the finiteness of
  the identities.
- [307] Q: `tarjanM_spec`, `sccsLeafAt_of_tarjan`, `tarjanExists`,
  `sccImage`, `sccOfKeeps_of`; P's `SccOfIs` FALSE as stated, true form
  `SccOfIsK`.
- [308], [315] K: `cu_gate_dir_sccDS` (soft members), `GateRest5`,
  `pokeModel_fullReachP5S`; at [315] (not in this tree)
  `pokeModel_fullReachP5U` without member gates and without `UnarySccsIs`.
- [309] J: 20 of 39 hinted arms, `contract_spotArm` (both halves at the top
  for Q's real `!:` arm).
- [310] C: `exCons_contract` (unconditional), `runOKGen_cons00`.
- [311] Q: THE `+inlined` BAKE CASE IS SAFE on the real compiler
  (`tools/hoon/annots2.hoon`: the bake leaves `[%0 2]`, which `+inlined`
  drops; `+eval-top` agrees with `+mink` on all 12 subjects).  `KC`,
  `DetK`, `sffOn_of_detK`; `InvBSR` is with track Q and still open (the
  analysis must hand the bake `DetK`).
- [314] I: `csi_gate_ranked_soft`.  The `+mede` MODEL DIFFERENCE is
  REPRODUCED (`tools/hoon/medesoft.hoon`, 5 cases): `+crash-need` asks
  `+soft-ask` at a soft block, the model's `%1` never does.  The
  coordinator checked the real compiler on those five gates against `+mink`
  on 40 subjects (formalization-keep/medemink-2026-11-28.hoon): all 40
  agree, so the compiler is right and the model is wrong.  Track I fixes the
  model (`medeLS`, `runLCS2`).
- `split-max` (track S since [301]) is still OPEN: `+msg-need-ord` is not
  monotone, and a real cycle would make the totality leaf `answers` false.

READ FIRST (twelfth pass, base fbf606d, digest [303] to [305]):
- **`EntryMono` on `PlainM` and `EntryNary` on `PlainNC` rest on `KIMid`
  ALONE**: `entryMono_plainK` (`Glue/SplitDefRun.lean`), `entryNary_plain`
  (`Glue/GuardNaryPlain.lean`), with D's four `*_plain` leaves.  On
  `NoSixM` (direct calls): `entryMono_noSixN` (`Glue/ProxCalls.lean`) from
  D's `OptInMono`, `ReadsInMono`, `KIMid`, the end-state leaf `KeyUndefC`
  (D: no key of `cond` is defined after the top `+kerf`, D's `IL.cond`
  there) and `NskEndC` (G: no split op splits a key).  `EntryNary` on a
  class with direct calls or baked immediates: not done.
- The renaming needs LESS than `ProxEnd`: the `%cel` disjunct of `Want`
  matters only for a register annotated somewhere, and the restricted
  annotation has no key, so `celAnn_renameN` under `RenAN` needs only
  `ProxOKN` (`wr`, and `nsk`: no key is split); the `src` clause (cross
  block, no invariant behind it) is gone.  `ProxEnd` is superseded, not
  proved.  CHECKED (`Glue/ProxPlainCheck.lean`): on all 2,856 `PlainN`
  nomms of `enumCX`, 7 direct calls and 7,920 `enumDX` nomms no key is
  split; 28 hand-made `PlainN` nomms DO test a key with `%cel`
  (`+crash-need` of a bond's need through a proxy), none splits one.
- On `PlainN`, `wr` and `nsk` are D's `IL.cond` (`topU_of`) plus `SDBody`
  (every split register is defined by an earlier op of its body), carried
  through `runLC` by a new frame `KS` (`ks_runLC`, `kernNeed_sd`: the only
  splits are `+kern-need`'s, after its `%mov`).  With direct calls `SDBody`
  FAILS (`+mono-try-call`'s split block) and 64 of the 7,920 `enumDX`
  states split a register with no definition; the invariant for `NskEndC`
  is: a split register is defined earlier in its body, or is no key and
  lies below `re`.
- On `PlainNC` nothing is baked, so the inputs are a run
  (`isRun_needOrdAllocRegs`) and `+to-straight` takes the RENAMING path:
  the map path is needed only with baked immediates.  `+coerce-lazy` is
  carried over `KPA` (`kpa_coerceLazyL`) and `KS`; `nary_noKey` restates
  the step `uD` inside D's `tn_all`.
- Other tracks, digest [303] to [305] (not checked here): D (6e1dff4):
  `splitSpecL`, `intoSpecL`, `liveRun_plain` unconditional, `topSAR_plain`,
  `topSAU_plain`, the four `*_plain` leaves; `IL` FALSE at `%6` as stated
  (183,638 runs), candidate `ATS6` + `PrepRedir`.  C (75dffca): `%6` under
  `%done` on the real result (`six_doneGD`), `runOKGD_sevenG`,
  `runOKGen_sevenGF`, `runOKGen_n1`; the first contracts only the general
  relation gives (`sixCallTest22_contractG`, `seven0Six_contract`); the
  example waits on `runOKGen_cons00`.  K (8cbe387): `comp_run_softChain`
  (`SoftChainOk`: 5 of the 6 soft compiles; r31 `fld` is a `%6` reading
  `+soft-less`), `comp_run_n2_softTailR`, `softBond_spec`,
  `comp_run_n1_nextF`; MODEL QUESTION passed to track I (owner of
  `runLCS`): `+mede` -> `+crash-need` asks `+soft-ask` at a soft block
  while the model's `%1` never asks (not reproduced on the real compiler).

READ FIRST (eleventh pass, base 812e4aa, digest [296] to [302]):
- `StraightA` IS A THEOREM from a sharper named hypothesis: `straightA_of`
  (`Glue/StraightRen.lean`) from `ProxEnd`, the three PROXY FACTS of the
  state the top `+kerf` leaves (`ProxOK`: `wr` no register a block writes
  or takes is a key of `cond`; `cel` a split of a key comes after a `%cel`
  of it in the body; `src` a block that splits or tests a key does not
  write or take its source).  None names the annotation.  So
  `guardMonoC_noSixP`: `GuardMonoC` on `NoSixM` from `KIMid` (D) and
  `ProxEnd`; `entryMono_noSixP`: `EntryMono` on `NoSixM` from D's
  `OptInMono`, `ReadsInMono`, `KIMid` and `ProxEnd`.  CHECKED
  (`Glue/StraightRenCheck.lean`, `#guard`): `ProxOK` holds after the top
  `+kerf` on 7 of 7 direct calls and on ALL 7,920 `enumDX` nomms (5,351
  with proxies).  `wr` is track D's `IL.cond` (`¬ Defd`) at that state.
- FINDING: the old route's fact (`RenOK`: no written register is merged
  with another by `unproxy`) FAILS on 640 of the 7,920 states (an inner
  `+kerf` reads its `%nok` / `%cal` result register through proxies).  The
  general lemma is `celAnn_rename`: `BlocksOKA bs K` and `RenA bs K f`
  (`f` sends no other written register or parameter onto a register whose
  guard matters in the block: annotated, split or `%cel`-tested there)
  give `NoPoison` and `CelAnn` of the renamed code with the renamed
  annotation.  `+chase` carries the annotation back through empty hops
  (`chase_back`, `ann_back`); a `%clq` whose two ends chase to one block
  loses `ClqYes` and gets `CellOut` from its no-end's edge condition.
- TRACK D's LEAVES ARE THEOREMS on the class with INDIRECT calls, no `%6`,
  no direct call, no hint (integration 6e1dff4, `Ska/RawInvCLLeaves.lean`):
  `optInMono_plain : OptInMono S Map PlainM`, `readsInMono_plain`,
  `optInNary_plain : OptInNary S Map PlainNC` (nothing baked),
  `readsInNary_plain`.  For `KIMid`: `kim_split`, `kim_into` PROVED with no
  hypothesis; the run clause only for goals meeting `IL ∧ LG`
  (`kim_run_plainIL`); the `GD`-only form is checked (0 failures on 2,856
  nomms under 7 goals) and is D's next step, with `LzS Q l ↔ kimLz Q l`
  and the DIRECT call in its inductions (to reach `NoSixM`).  So
  `EntryMono` on `PlainM` rests on `KIMid` (D: the run clause, and the
  bridge from D's `kimLz` form of `kim_split` / `kim_into` to `LzS`) and
  `ProxEnd` alone: **`entryMono_plain`** (`Glue/StraightPlain.lean`, on
  this branch after merging integration 75dffca); `EntryNary`
  on `PlainNC` still needs `GuardNaryC` (G, not started).  D also found
  `IL` FALSE at `%6` as stated (`+fork-need`'s `o0` / `o1` hop up to the
  join, `+fork`'s `insertHop` rewrites an old entry block; reached from the
  top only with a call): a candidate `ATS6` holds on every family, an OPEN
  leaf for `%6` with calls.
- M17 is FIXED in the Hoon (dab8478 `ska: the pass loop of +analyze culls
  only when it is stable`, merged 5bf349d at [300]; pill 03d6233e...,
  793,550 bytes, `tools/pillswitch-dab8478.md`).  Track F re-cut and
  re-proved the model (`Ana.passEnd`, `pass_stepW`), keeping the top
  statements (`analyze_iff`, `ska_callgraph_iff`, `cg_run`,
  `skaPoke_sound`); the R / `EvFrozen` route is deleted.  `CgHalts` is
  still a HYPOTHESIS: left are the quiet-pass lemma, `FinPushes` from
  `FinIdents`, `FinBranch` / `KruskalBT`, the fuel of `+run` (track F since
  [302]).
- NEW OPEN QUESTION: `split-max` in the sweep loop (track S since [301], no
  Lean): `+msg-need-ord` is not monotone, because the cut is applied in one
  branch only, so the sweep loop's need may shrink and a cycle is
  conceivable (T, B, G under cape `[[| |] [| |]]` shown to the user; added
  in 3bbfae4 by an earlier session).  Track S searches for a real cycle on
  the real compiler and measures candidate changes on copies.
- Other tracks ([296] to [302]): Q: `+tarjan` modelled and proved correct
  (`tarjanM_spec`, `tjSpec_flop`, equal to the real arm on 222 graphs),
  linked (`tarjanLinkAt_jug`), the miss of `+scc-of` (`sccG_miss_enc`),
  `inlinedM_returns`; `+tarjan` crashes on the EMPTY graph (guarded in
  `+ska-poke`, line 1884; `+scc-of` never passes it one); left: the bridge
  to P's `TarjanSpecN` (`SccsLeafAt`, `TarjanExists`).  A: `+run-shape`,
  all ten corpus cases (`rs_cls8`, `rs_done8`, `rs_n2dW`, `rs_n2iW`,
  `rs_n6DP`).  I: the per-member `%done` step on soft members
  (`mem_done_stepS`, `memGate_done_realS`): all 65 real compiles, soft ones
  included, under `hreq` and the run.  K: `monoLinkGood3_of_gateStr`
  (`UnaryGateAtStr`, no decoding fields), the corpus's soft tail call
  (`callLS_soft_tail`, `comp_run_n2_softTail`).  P:
  `pokeModel_fullReachP5` over `PGood5` (= `PGood4` + `InvB` + `SccsIs` +
  `ColeCoh`), `loopTotal_of`, `htRank_of`, `good5_full_step`;
  `loopLinkAt_flagsOfT` up to `SccsLeafAt`, `EvalFinAt`.  J: the direct
  call in the hinted classes (`lokSH_directF`, `regFT_direct`), 18 of 39.
  F: `InvBS` is FALSE as stated (`invBS_false`); its truthful form
  `InvBSR` (reached states) is OPEN with NO OWNER (track F is on halting).

READ FIRST (tenth pass, base 34b83be, digest [296] to [299]):
- `GuardMonoC` IS A THEOREM on `NoSixM` (no `%6`; direct and indirect
  calls included) under two named hypotheses: `guardMonoC_noSix`
  (`Glue/GuardCallsTop.lean`) from `KIMid` (owed by track D) and
  `StraightA` (track G); `entryMono_noSix`: `EntryMono` on `NoSixM` from
  D's `OptInMono`, `ReadsInMono` and these two.  See 2.c, TENTH PASS.
- FINDING (argued, no witness run): the ninth pass's `KerfA` is FALSE as stated (any `nex` with
  `FL` labels): `+kern-need` of a need with a register twice puts a split
  after a write of its register.  True form: `KerfG` (every sure need of
  the lazy `DN`: distinct registers below `re`), PROVED (`kerfG`).
- Other tracks ([296] to [299], and the brief): K: `monoLinkGood3_of_gate`
  (`MonoLinkGood3` from the gate), decoding (b), the 6 soft calls of the
  corpus are one tail call, `callLS_soft_tail`; I: `NM` decoded
  (`ml_decode`, `csiDec_of_loop`), soft members and `+soft-emit` cut; P: the
  SCC loop `srLoop` linked (`loopLinkAt_flagsOfT`) up to the leaves
  `SccsLeafAt` (`+tarjan`, Q) and `EvalFinAt` (`+eval-finalized`),
  `LoopRunAt` false on an empty SCC list (restated `LoopRunAtT`), `PGood4`;
  C: the top in `RunOKGD`; J: 18 of 39, `SurGBT`, `runOKGBT_sevenG`; D: the
  four leaves owed in the `LRL` form.

READ FIRST (ninth pass, base 776fe98, digest [283] to [295]):
- `rawEntry` WITH CALLS (2.c), `GuardMonoC`: the run-level induction is
  redone over `InvA` as `KPA` (`Glue/GuardCallsA.lean`,
  `Glue/GuardCallsD.lean`): stages `(K, bo, re)`, labels `FL` (below `bo`,
  no annotation) kept along stages, lazy labels `LzL`, lifting lemmas
  `KPA.emit'` / `KPA.addOps'` (the old side condition `BlockOK` plus `FL`
  targets; `+add-ops` only at an `FL` label, so never at a split block).
  PROVED: `kpa_monoBlocks` (from `KerfA`), **`kpa_callDM`** (the direct
  call, from `RunA` of its two parts and `KerfA`), `+copy`, `+past`,
  `runA_top`.  OPEN: `KerfA` (`+kern` in the middle of a run) and `RunA` of
  `runLCM` on the class (the other arms), then the final passes.  CHECKED
  (`Glue/GuardCallsCheck.lean`): `BlocksOKA` (all blocks, the greatest
  annotation) holds at the end of the run, after `+kerf` and on the finished
  code of the seven `CompDirectMCheck` calls (7 of 7) and of one nomm in 8 of
  `enumDX` (990 of 990): 0 failures at every stage, so `CelAnn` survives
  `+kerf` and `+to-straight` there; the whole `enumDX` does not finish within
  the 900 s cap.
- D's leaves (coordinator, [293]): `ArmsL.cons` and `ArmsL.n10` are FALSE
  as stated (`LR` assumes only `IL`, which admits two bonds at one label),
  so `liveRun_plainOf` was vacuous; true forms `LRL` (`LR` plus `LG`:
  `LabUniq`, entries below `bo`), `ArmsLL`, `liveRun_plainOfL`,
  `liveRun_plain_of_specs` (from `SplitSpecL`, `IntoSpecL`: checked, not
  proved); `labRun_plain`, `liveRun_n5`, `liveRun_n2` proved.  `OptInMono`,
  `ReadsInMono`, `OptInNary`, `ReadsInNary` are OWED BY TRACK D in the `LRL`
  form, on code with calls and no `%6`, as `Glue/GuardCalls.lean` states
  them (kept stable).  The `+copy` question (two bonds at one label) is
  CLOSED by check: 0 failures at every copy of 309,850 runs with `%6` and
  hints.
- M17: the author APPROVED the no-cull fix of the pass loop of `+analyze`
  ([286] to [289], no measurable benchmark effect); track F applies it on
  its branch with a new pill (793,550 bytes, sha256 03d6233e...).  PENDING:
  until it merges, `halting` stays false of the pill on integration.
- `InvBS` as stated is FALSE (track F, `invBS_false`: it quantifies over
  every `InvB` state); the truthful leaf is `InvBSR` (reached states).
  `InlPill`: track Q since [286]; every branch of `+inlined` is linked
  (`inl_pill_gate`), `InlPill` itself still needs (a) `D.inl` tied to the
  pill (P), (b) a fuel bound for `inlinedM`, (c) `SccQ` beyond the hit path
  of `+scc-of`, (d) P's `CacheGood.inlKeys` strengthened to `InlCoh`.
- K: `cu_gate_dir_sccH` (nesting closed by height, new hypothesis `HtScc`
  and lower callees); P: `PGood3` (= `PGood2` + `VarsKeys`), flags closed on
  the model (`flagsOf_poke`, `loopLinkAt_flagsOf` from `SccsLeafAt`,
  `LoopRunAt`, `LoopTotal`; needs `PGood4`); A: `+run-shape` modelled (683
  `#guard`s), 5 of 10 cases linked; J: `RegGBT` (runs under `%next
  (lazy-from-reg r)`), 17 of 39; C: `RunOKGen` complete as a definition, the
  top proved in it (`finishLUC_contractGD`), famC failures a harness
  artifact; I: soft calls MODELLED (`runLCS`, `finishLFCS`, 65 of 65), M20
  reduced to the pill step on soft members; Q: `+tarjan` since [291].

READ FIRST (eighth pass, base eb51715, digest [273] to [282]):
- `rawEntry` WITH CALLS (2.c): the path guard is done.  `entryOK_ofK`
  (`Glue/EntryPathD.lean`): `EntryOK` from `DefFirst`, `ReadsIn`, `NoPoison`
  and a must-be-a-cell ANNOTATION `CelAnn bl K` of the labels (an edge into
  a label with `K _ s` is the yes-edge of a `%clq s` whose no-edge goes
  elsewhere, or `s` is a cell at the end of the block); `entryOK_ofP`
  (`Glue/EntryPath.lean`, the one-step form `CelGuardP`) and `entryOK_of`
  are special cases.  CHECKED (`Glue/EntryPathCheck.lean`): 0 failures on
  the raw code of the seven `CompDirectMCheck` calls, of 7,920 direct-call
  nomms made from `enumCX` (mono and n-ary) and of `enumCX`; on OPTIMIZED
  code `CelGuardP` FAILS (2,037 + 1,999 + 949 + 949) but `CelAnn` holds on
  all of it: `+optimize` moves a `%tal` into the yes block of a `%brn`
  whose `%cel` stays in the predecessor (witness `[2 [6 [0 2] [0 3] [0 1]]
  [0 1]]`, no direct call).  Not needed by the chain (`EntryOK` is stated
  on raw code), recorded for the interpreter.
- `EntryMono` / `EntryNary` on the classes with calls follow from three
  named leaves (`entryMono_of`, `entryNary_of`, `Glue/GuardCalls.lean`):
  `OptInMono` (D), `ReadsInMono` (D, new name; `optInput_finishLUX_at` is
  its `FragX` case), `GuardMonoC` (G: `NoPoison` and `CelAnn` of the raw
  output).  Toward `GuardMonoC`: the all-blocks form `BlocksOKA`, the run
  invariant `InvA` (labels and jumps below `bo`), and `mtl_kpa`
  (`Glue/GuardCallsMono.lean`): `+mono-try-call` keeps `InvA`, the
  annotation growing only at its fresh split blocks.
- Track F owns `InvBS` since [282]; `InlPill` has no owner (a new track N).
- Track A's new topic `+run-shape` (3,284 cells, [273]) is under 1.4 / 10.1.

READ FIRST (seventh pass, base c9f611e, digest [270] to [272]):
- `inlAnnot`'s MODEL HALF is PROVED (2.e): `inlinedM` (`Glue/Inline.lean`)
  is checked against the real `+inlined` (`tools/hoon/inldump.hoon`, 20
  pokes, the 29 entries of `inl.cache` equal, 11 with calls inlined; no
  difference), and `inlAnnot_of` gives the field from the pill half
  `InlPill` (no owner) and `InvBS`.  FINDING: the model half as the sixth
  pass stated it (from `CodeOK`) is FALSE: `Annot.direct` does not say that
  the call's formula part RETURNS, which `+inlined` needs when it drops it;
  restated on `CodeOKS` (`AnnotS`, the return at a call with no memo key and
  a `+safe-fol-fol` formula part).  `InvBS` (the analysis gives `CodeOKS`)
  is a new leaf of the analysis, no owner.
- M15 CLOSED again (372dcb9: track I's `csSw_gate`, `csSwG`): `AuditGlue`
  imports `CompSccLoopInd`, `CompSccLoopClose`, `CompSccLoopPrint`,
  `CompSccOfAny`, `CompMonoLink`, `CompSccLoopMemDone`, `CompGen` and checks
  `csi_gate_loop`, `csi_gate_ranked`, `cccMiss_of_loop` and the `_np` forms.
- M18 CLOSED: `printId_pill` (track I), so `csi_gate_loop_np`,
  `csi_gate_loop_d_np`, `csi_gate_ranked_np` carry no `PrintId`.
- Track K's `cu_gate_dir_scc` (callees in SCCs of any size, 1.3) and its
  FINDING: the member invariant of the SCC loop must be `QK` (`AgreeIP` at
  `P ∪ S`), not `AgreeE ∧ Ext` (false mid-loop).
- Track C's `RunOKGen` is ADOPTED for the classes (2.b'), phase F of `%6`
  open.

READ FIRST (sixth pass):
- `halting` is FALSE of the compiler as it is (section 3, M17): the pass
  loop of `+analyze` does not end on `tools/hoon/takecycle.hoon`.  `Full`
  cannot be proved by `full_of` until the Hoon changes.
- `contract` on `FragX`: `rawEntry` has no leaf left (`guardFinalU`,
  `guardFinalF`, `compHyp_of_fragX₃`, 2.c).
- Build clash M15 was REOPENED: two `Compiler.sw_gate` (track I's loop and
  the optimizer link), section 9; closed again in the seventh pass.
- Track I's `PrintId` is TRUE of this pill and provable like `cg_print`
  (1.4, M18): the earlier reading that the pill's `print-comp` slogs was
  wrong.

Words: PROVED (a theorem, name and file, with its class of inputs), OPEN (no
theorem; stated as a `def … : Prop` where one exists), *composition only*
(follows from proved pieces and a definitional choice, but no theorem is
written yet), LEAF (a `def … : Prop` of `lemmas/Glue/` that names what is
missing, as a statement about the model or about the pill alone).

Branches: A `-a`, C `-c`, D `-d`, F `-e`, I `-i`, J `-b`, K `-g`, P `-p`,
G (this track) `-h`.

## 0. The routes, and the parameters they fix

`full_of` uses, besides the eight fields, only proved facts: `cueRoot`
(`Assembly.lean`), `ovumMold`, `pokeValid`, `listMoldIs`, `pokeDireBad`,
`mookOtherTwo_of`, `rendBaseIs_layer4`, `pokeFrame_corIn`, `pokeIs_of_frame`.

The fields `contract`, `halting`, `invStart`, `invKept` are about a model
`pk : Noun → Ovum → Option (Prod × Noun)` on NOUNS, from a model `pokeS A` on
states lifted by an injective `enc` (`liftPoke`, `liftInv`, `sound_lift`,
`invKept_lift`, `fullAnswers_lift`).  The theorems that produce the three
shapes:

- `PokeM.gap_of` (`Ska/PokeModel.lean`, from `CompHyp`, `AnaHyp`);
- `PokeM.gap_of_comp` (`Ska/PokeAna.lean`, `A.skaPoke = anaArm …`);
- NEW `Glue.gap_of_compM` (`Glue/InvMemo.lean`): the same on the invariant
  `InvSM` (section 4, M8), so that `halting` and the other three use ONE
  invariant;
- track P's `Compiler.gap_of_armP` (`Compiler/PokeLink.lean`) with
  `anaArmP` (`+ska-cole-update`, mismatch P2; no answer on an atom formula,
  P4) for `enc fl`, `invStart` at the pill's `cor`: THE ROUTE NOW
  (`gap_of_comp` does not apply to `anaArmP`);
- NEW `Glue.gap_of_armPM` (`Glue/InvMemoP.lean`): `gap_of_armP` on `InvSM`,
  with `Glue.halting_of_cgMP` for `halting` on the same invariant.

They fix `pk := liftPoke enc (pokeS A)`, `InvC := liftInv enc (InvS lib ref)`
(or `InvSM`), `A.skaPoke` the analysis arm, and `ref : Ref M Map J H` (the
reference compiler, free, tied to `A` by `CompHyp`).  Track P defines `enc
fl` (`Ska/PokeEnc.lean`: the state as the compiler's core, the flags of
`code` a parameter `fl`, mismatch P1), `enc_inj`, `cor_enc fl : cor = enc fl
emptySt`, `cor_enc_gap`.

BUILD CLASHES: none left (M15 CLOSED in the fourth pass, reopened in the
sixth by two `Compiler.sw_gate`, CLOSED again by 372dcb9: track I's
`csSw_gate`, `csSwG`; `AuditGlue` imports the loop files).  Track P renamed
its `Compiler.unitNoun_id_inj` to `unitNoun_id_injP`, track I renamed
`Comp.isLeaf` of `Ska/SccLoopMsg.lean` to `ordIsLeaf`.  `AuditGlue.lean` now
imports `PokeEnc`, `PokeLink`, `InvMemoP`, `SccLoopMsg`, `SccLoopCycle`
beside everything else (built as a single target at 3500M), the former
`AuditGlueP.lean` is folded in and removed, and `Glue/MonoCalls.lean`
imports `Ska/PokeEnc.lean` and uses track P's `Compiler.straight_toNoun_inj`
(its own copy, with `needOrd_toNoun_inj` and `tr_toNoun_inj`, is dropped).

## 1. `pokeModel : PokeModel pk`

Statement (narrowed by track N, 2026-12-01, see section 10): on every compiler core `cr` with
`CorIn cr` (a core that `PokeReach` reaches by issued pokes), and every ISSUED ovum (`%full`,
`%fast`, `%dire`: `Ska.Issued`; before, every ovum but a
hot `%jets`), the pill's inner `+poke` (`pokeN`) returns
`(pk cr ov).map fun r => C r.1.toNoun r.2`.  OWNER: track P (since
2026-11-27).

PROVED around it: the frame of `+poke` on every `CorIn` core
(`pokeFrame_corIn`, `pokeIs_of_frame`); validation first (`pokeN_validates`);
`%dire` on a bad bell (`pokeDireBad`).

Leaves (all track P now):
1.1 `enc`: PROVED (`enc`, `enc_inj`, `Compiler.straight_toNoun_inj`; the map
    of `cr`'s axes against `CSt`, README Gaps 23).  Left: every `PokeReach`
    core is in the image (maps are `IsMap mugF`, keys and values decode,
    `code`/`calls`/`seek` share keys, the flags are `fl` of the table: P1).
    Track P [255]: `full_step_enc` (the `%full` poke keeps the image of
    `enc`); next `Good st`, `PokeReachEnc` *([255], not checked here)*.
1.2 `+ska-poke` is `anaArmP` (P2): `pokeN_full_of` (`Compiler/PokeLink.lean`)
    gives `pokeModel` on `%full` with a cell formula from `FullBranchIs`
    (PROVED [247]: `fullBranchIs`, `pokeN_full`, `pokeModel_full`) and
    five named links `SkaLink`, `JetRootLink`, `SccLink`, `MonoLink`,
    `OptLink`.  TWO FINDINGS of track P: `JetRootLink` is FALSE as stated
    (`jetRootLink_false`: `jets` an atom crashes the test; restated
    `JetRootLinkR`), and `OptLink` is FALSE as stated ([255], reproduced on
    the real compiler: `(optimize [[%this ~] 1 ~])` crashes, `+bb-topo`
    reads block 0 with `+got:by`; `tools/hoon/optempty.hoon`), so
    `pokeModel_full` was VACUOUS.  Restated per state: `OptLinkOn OptTotal`
    for `optimizeP` (`optLinkOn_optimizeP`), `jetRootLinkG_of` (given
    `JetsGood`), `sccLink_of` (given `SccImage`), `skaLinkAt_of` (given
    `SpRestAt`), `pokeN_fullAt2`, `pokeModel_fullG` *([255], not checked
    here)*.  In `SkaLink`: the analysis part is linked
    (`ska_poke_iff`, `ska_poke_ana_iff_pill`, `analyze_iff`, `fol_loop_iff`,
    `resolve_iff`); `spRest`, the baking half (`+bake-graph`, `new-code`,
    the SCC loop with `+eval-finalized`, the writes of `seek` and `calls`,
    `+ska-cole-update`), has NO link (`SpRestAt`: 1,120 cells in 12 parts, none linked).
    Track P [260], [264]: `PGood` (the jets noun is seven `IsMap` parts,
    `JetsGood`, `CacheIn Cls`), `good_empty`, `good_full_step`,
    `pokeReachGood`, `pokeModel_fullReach`, `pokeModel_fullReachP`:
    `pokeModel` on `%full` at EVERY reachable core, from the named
    `SpRestGood` (none of its 1,120 cells linked), `SccImage` (reduced to
    `SccImageMiss`: 373 cells and `+tarjan` 837), `MonoLinkGood`,
    `OtherKeeps` (`%dire`, `%jets`, `%fast`), `UnaryKeeps`, `JetsOfGood`;
    `spRest_cut`, `spRest_of_parts` (the baking half cut into parts; 21
    pokes, no difference between model and Hoon).  Decided: the flags need
    a model `flagsOf` and `Closed` in `PGood` (M12).
    EIGHTH PASS, track P [274] *(not checked here)*: linked `newCodeLinkAt`
    (at `codeN = codeNoun fl code`), `datLinkAt`, `srSeek_run`,
    `srCalls_run`, `srK10_run`, `tailLinkAt_of` (from the jets leaf
    `TailEndAt`); `PGood2` = `PGood` + `CodeClosed` + `CacheGood` (K's
    clauses), every clause checked after each of 21 pokes
    (`tools/hoon/invdump.hoon`), `good2_empty`; kept by `%full` checked,
    not proved.  Not linked: `JetLinkAt` (`+cole-match` 557 cells),
    `BakeLinkAt`, `LoopLinkAt` (`flagsOf` undefined; `+tarjan` as one leaf
    `TarjanSpec`), `SpRestAt`.  Open choice: `jetsOf` has no `fl`.
1.3 `A.compileUnary` is the pill's `+compile-unary` (299 cells): tracks A,
    I, K.  PROVED: `cu_gate_scc_one_six_ts`, `cu_gate_scc_one_six_fol_ts`
    (one bell, `NoSelfCall`, `SixOk`, `FinSure`, `NoBakeOneC`);
    `cu_gate_scc_one_six_fix` (the same with the `ord` of `+shape-collapse`
    and `FixRet` in place of `FinSure`, track A); with direct
    calls `cu_gate_dir_csi` → `cu_gate_dir_arms` (`Compiler/CompSofPush.lean`,
    class `DirOk`, named hypotheses `CsiNeeds`, `CsiSures` on the product of
    `+compile-scc-in`), `cu_gate_dir_this` (every callee's need `%this` or
    `%none`), and track K's `cu_gate_dir_code` (`Compiler/CompSofArms.lean`:
    item (f) discharged on `DirOk` from facts of the code table, `SofBell`,
    `SfTable`).  Open: (f) on cell needs outside `DirOk` (`+sound-far` 329
    cells, `+need-soft` 134 cells: track K), (g) `nary.cache` threading.
    Its output is `finishLUCM` (`runLCM env true`), which now matches
    `RefSideM.refMono` (M3 closed).
    Track K [245]: a cache MISS is the normal way an outside callee is
    compiled (measured, `tools/hoon/calleecomp.py`: 37 pokes, 1,050
    `+callee-need` calls, 444 hits, 107 misses, nested `+compile-scc-in` up
    to 6 deep), so the link is THREADED: `ccc_miss`, `CccMiss`,
    `CompRunAtXT`, `crxt_of_x`, `sofBell_code`; [255] `cu_gate_dirT`,
    `cu_gate_dirExt`, `comp_run_dirT` (`Ext` on rests, `…RT` cases by
    `tools/gen/runt.py`; the old theorems are the no-miss case) *([255],
    not checked here)*.  Left: a miss inside the subject or formula of
    another direct call, `CallOkT` per call, the `CccMiss` reduction.
    Track A [250]: the bake model `Ska/BakeNeed.lean` (`needFits`,
    `bakeAll`, `bakeNeed`, `bakeNeedOrd`, `finishLFB`; 34 `#guard`s against
    the real final pass), links `nf_gate`, `bn_all`, `bn_testG`, `bn_loopB`,
    `bn_gateB` (`+bake-need` on every need and sock).  Not done: the top
    without `NoBakeOneO`, `+bake-need-ord` (268 cells).  In 11 real `%full`
    pokes no n-ary entry bakes (`imm` is `~`).
    Track A [258], [266]: `FixRet` is a THEOREM under `NormRun`
    (`fixRet_bound`: `size × wB depth + 1` rounds), and `NormRun` (no `pair
    none none` in a sure need) is a THEOREM on `SixOk` (`normRun_six`, by
    track D's `Clean`); tops `cu_gate_scc_one_six_cl`, `_bake_cl`, `_fol_cl`,
    `_bake_fol_cl` assume nothing on `+shape-collapse`.  Left: `NoSelfCall`,
    `NoAx0` / `FolMade`, `NoBakeOneO` / `BakeRunO`; `+to-straight` with `run`
    `|` (started: `tsr_rer`, `tsr_par`, `tsr_args`, `Compiler/CompStraightRun.lean`).
    Track K [259], [263]: `cu_gate_dirE` (the call's tail threaded, `AgreeE`
    at the final cache, `DirCallsT` recursive in the call's subject and
    formula); `ccc_scc_hit`, `calleeCompiled_one`, `cu_gate_dir_one` (no
    hypothesis on the compile of a one-bell callee); 107 of 107 misses of
    `+callee-compiled` take the `+scc-of` hit path.  Open: `+scc-of` on a
    singleton (409 cells and `+tarjan`, no owner), the general SCC (I),
    `hE0`, `CodeNoRing`, `CodeAna`.
    SEVENTH PASS, track K [271] (`Compiler/CompSccOfAny.lean`,
    `Compiler/CompMonoLink.lean`): `cu_gate_dir_scc`, the gate of
    `+compile-unary` on `DirOk` with callees in SCCs of ANY size, returning
    `finishLUCM env n` with a cache `CA'` that extends `CA` and keeps
    `AgreeE`, `RK`.  Its hypotheses: the state nouns `hgot`, `hv`, `hcl`,
    `hcsi` (the product of `+compile-scc-in`); `hE0 : AgreeE env (cuRest
    CA)`, `hR0 : RK SC0 inl (cuRest CA)` at the cache `+compile-scc-in`
    returned; the class `DirOk n`; the code table `EnvFrom`, `CodeNoRing`,
    `CodeAna`; `SccsGood SC0` (the meaning of `sccs`); `calls` a jug of
    sets; per callee `AnyCallee` (readable at the start, or outside the
    caller's SCC and `OneCallee`, track A's chain, or `SccCallee`, track I's
    loop with `MemGate` holding the nested misses).  Also
    `calleeCompiled_scc`, `envP`, `envP_agree`, `monoRaw_hit`,
    `monoLinkAt_of`, `compileUnaryP_gate`, `PGoodK` (for P: what `PGood`
    must also carry for `hE0`, `hR0`, `SccsGood`).  FINDING (K): `Q :=
    AgreeE env ∧ Ext` is FALSE mid-loop (each member run writes
    `sure.cache`; `nary.cache` gets the members only at the final
    `+uni:by`), so `MemGate` must be stated with `QK` (`AgreeIP` at `P ∪
    S`, `Compiler.QK`); track I's next `MemGate` on `%done` uses it.
    EIGHTH PASS *(not checked here)*: track A [273]: `+to-straight` with
    `run |` linked on every input (`tsr_jmp` .. `tsr_at`, `ts_at_any`,
    `tsAny_holds`); tops `cu_gate_scc_one_six_bake_all` / `_fol_all`
    assume only the state nouns, `SixOk`, `NoAx0` / `FolMade`,
    `NoSelfCall` (no `BakeRunO`).  Track K [280]: all 125 cells of
    `+compiled-mono` linked (`monoMissAt_of`, `monoLinkGood_of_image`);
    the run at `mono |` (`comp_run_dirTN`, `mem_runN`); left: decodings
    (a) `NM` as a `FinMap` of straights (I), (b) `CA'` a `cacheNoun`; the
    `|` miss at `AgreeIP`.
1.4 `A.compileScc` is the pill's `+compile-scc` (61 cells) over
    `+compile-scc-in` (2,519 cells on this pill): track I.  The loop is
    modelled (`SccLoop.lean`).  [251]: `Ranked c` (a bounded rank on
    entries that rises whenever `msg nn vn ≠ vn`; a HYPOTHESIS, argued from
    `+laze-collapse`) gives `loop_total`, `compileSccIn_total` (fuel
    `4·|scc| + |order|·(H+1) + 2`), `quiet_clean`, `cyc_not_ranked`; on the
    real compiler no split falls to `this` (305 SCCs,
    `tools/hoon/sccfall.py`).  The pill link: `csiFix` cut (`csiFix_cut`,
    `tools/gen/csifix.py`), `csf_fix`, `csf_enter`, `csf_trap`,
    `csf_trap_end`, `csf_trap_rec`; open: the loop link end to end.
    Track I [256], [263]: the loop link: `csi_gate_loop` (the pill's
    `+compile-scc-in` as a loop against `compileSccIn c false fuel`, with
    `MemGate`, three modes, the only hypothesis about `+run`),
    `csi_gate_ranked`, `cccMiss_of_loop` (under `Ranked`; checked since the
    seventh pass, M15 closed again).  Side hypotheses
    left: `hlevy`, `hkidsP`, `hdn`, `hdfs` (the DFS, 288 cells), `SccN`,
    `hR0`, and `PrintId` (`Compiler/CompSccLoopSt.lean`: the printer the
    loop pulls is the identity).  `PrintId` is a LEAF ABOUT TO CLOSE: in
    this tree `!@` takes its FIRST branch when the wing is MISSING
    (`?.((feel p.gen) q r)`, `desk/sys/hoon.hoon` line 10132), `comp-verb`
    is not defined, so `print-comp` is `same`: the pill's
    `print_comp.battery` is `[9 97710 [0 511]]`, the pull of `same`, as
    for `print-ska`.  So `PrintId` is provable like `cg_print`
    (`Compiler/SkaCallgraph.lean`); the comment in `CompSccLoopSt.lean` and
    digest [256] ("the pill slogs, the loop runs `(scow %ud counter)`")
    were a misreading (M18).  Track I told.  SEVENTH PASS [271]: PROVED,
    `printId_pill`, and the loop theorems without it: `csi_gate_loop_np`,
    `csi_gate_loop_d_np`, `csi_gate_ranked_np` (M18 closed).  Also
    `mem_gate_done_R` (`Compiler/CompSccLoopMemDone.lean`): `member` on
    `%done` at the gate level for a real SCC, both branches, with the run of
    `+run` at `mono |` and the product of `+coerce-soft` taken as given;
    `%must` / `%may` not linked (`+run-shape` 3,284 cells, `+laze-collapse`
    65, `+laze-may` 145, `+bake-need-ord` 268).
    EIGHTH PASS *(not checked here)*: track I [281]: `MemGate` on `%done`
    is a theorem for `cfgReal` with `QK` (`mem_done_step`,
    `memGate_done_real`, `memGate_done_K`); 65 `%done` compiles, no
    difference; `+coerce-soft` (757 cells) never taken on the corpus;
    MODEL GAP M20 (soft calls).  Track A [273], NEW TOPIC `+run-shape`
    (3,284 cells; what `member` runs in the modes `%must` / `%may`, since
    `dedicated-shape-pass` is defined; no model, no link): it is the
    `%must` / `%may` part of this leaf (`refNary`, `scc` through the member
    compile of `+compile-scc-in`); I's tally: 1,919 entries over 18 (case,
    goal) pairs, 10 nomm cases.  Then `+laze-collapse`, `+laze-may`,
    `+bake-need-ord`.
1.5 `A.optimize` is the pill's `+optimize`: PROVED on `FragX` (track H,
    `optimize_total_finishLUX`, `-LFX`, `opt_gate`).  Track P's `OptLink`.
1.6 `+scc-of` (409 cells by P's count, 430 tree cells by
    `tools/gen/nouns.py`), the jetted root (`JetRootLink`), `%jets` (298
    cells of the branch), `%fast` (288), `+compiled-mono` (115),
    `+compiled-nary` (107), `%dire` (122): track P, not linked.
    `+compiled-mono` LINKED by track K [280] (125 cells, 1.3).

## 2. `contract : Sound lib pk InvC`

Chain: `Gap.contract` = `(gap_of_comp A hC hA enc henc).1` (or
`gap_of_compM`, or P's `gap_of_armP`); `hC : CompHyp A lib ref`.  Routes to
`CompHyp`:

- `compHyp_of_pieces` (`Ska/CompHypOf.lean`): old (M1, M2, M3);
- `Glue.compHyp_of_piecesO` (`Glue/RawOptIn.lean`): `RawOptIn`, `OptRef`
  in place of `DInvS`, `optEq`, `optAlias`, `optSSA`; classes `Nomm → Prop`,
  `refMono` at `finishLUC`;
- NEW `Glue.compHyp_of_piecesM` (`Glue/MonoCalls.lean`): `CompPiecesM` =
  `CompRestM` (over `RefSideM`: `refMono` at `finishLUCM`, the classes
  `FM : MonoClass = CallEnv → Needs → Bell → Nomm → Prop`, `FN : NaryClass`
  also seeing cape and bake, taken at `D.env … b m` and `refN A ref …`) plus
  `RawOptIn`, `RawMonoD`, `RawNaryD`.  The old route is a special case:
  `compRestM_of_O` (a `CompRestO` on a class of `noDirect` nomms is a
  `CompRestM` on the lifted classes).
- NEW `Glue.compHyp_of_calls`: `CompHyp` from `CompRestM` on the classes
  with calls `MonoCalls`, `NaryCalls` and the two LEAVES `OptInMono`,
  `OptInNary`.

THE CLASSES WITH CALLS (`Glue/MonoCalls.lean`):
- `MonoCalls S lib` = `NCG` (hence `FragUFG`, `FragU`) ∪ `CallTreeDB`
  (track J's `CallTreeD`: direct calls, `QDirect` formula part, at the
  bell's subjects) ∪ `CallTreeAB` (track C) ∪ `TopTreeB` (track C) ∪
  `Six0B` (track C's `Six0`: `%6` with calling tests and nested branches).
  `rawMonoD_calls : RawMonoD S Map lib (MonoCalls S lib)` PROVED.
- `NaryCalls S lib` = `FragUN` ∪ `CallTreeAN` (track J's `CallTreeA` top) ∪
  `CallTreeDNB` (track J's `CallTreeDN`, the `%cal` and `%jmp` direct
  calls), nothing baked.  `rawNaryD_calls` PROVED.
- `noDirect_NCG`, `noDirect_fragUFG`, `six0_noDirect` PROVED (M3's "not
  checked" closed: `NC.noDirect`, `fragUFG_subNC`).

WHICH FIELDS OF `CompPiecesM` ARE DISCHARGED on `MonoCalls` / `NaryCalls`:

| field | status | leaf / theorem | owner |
|---|---|---|---|
| `rawMono`, `rawNary` | PROVED | `rawMonoD_calls`, `rawNaryD_calls` | done |
| `rawOptIn` | LEAF | `OptInMono S Map FM`, `OptInNary S Map FN` (`rawOptIn_of`); PROVED on `FragX` (`optInMono_fragX`, `optInNary_fragX`) | D |
| `optRef` | LEAF | `OptTotalMono S FM`, `OptTotalNary S FN` + `hpill` (`optRef_of_total`); PROVED on `FragX` (`optTotalMono_fragX`, `optTotalNary_fragX`); `hinj` PROVED (track P's `Compiler.straight_toNoun_inj`) | H (input side D), P (`hpill` = `OptLink`, restated `OptLinkOn`) |
| `rawEntry` | LEAF | `EntryMono S Map lib FM`, `EntryNary S Map lib FN` (`rawEntry_of`); PROVED on `FragX` with NO leaf (`guardFinalU`, `guardFinalF`, hence `guardMonoX`, `guardNaryX`, `rawEntry_fragX`; `compHyp_of_fragX₃`; generic `entryOK_of`; 2.c); with calls: `entryMono_of` / `entryNary_of` from `OptInMono`/`-Nary` (D), `ReadsInMono`/`-Nary` (D), `GuardMonoC`/`-NaryC` (G; `mtl_kpa`, `kpa_monoBlocks`, `kpa_callDM` over `InvA` (`KPA`); TENTH PASS: `guardMonoC_noSix` on `NoSixM` from the named hypotheses `KIMid` (D) and `StraightA` (G), `entryMono_noSix`; `KerfA` false as stated, `kerfG` proved; ELEVENTH PASS: `StraightA` PROVED from `ProxEnd` (`straightA_of`, `celAnn_rename`), so `guardMonoC_noSixP` from `KIMid` and `ProxEnd`, `entryMono_noSixP`; D's four leaves PROVED on `PlainM` / `PlainNC`, integration 6e1dff4); general `entryOK_ofK` | G, D |
| `refMono`, `refNary` | OPEN | pill link at `finishLUCM` / `finishLFC` | A, I, K |
| `inFragM`, `inFragN` | OPEN, FALSE today | every compiled nomm in `MonoCalls` / `NaryCalls` | C, J, K |
| `inlAnnot` | model half PROVED (`inlAnnot_of`), from two LEAVES | `InlPill` (pill half: `D.inl` is `inlinedM`), `InvBS` (the analysis gives `CodeOKS`); 2.e | none, none |
| `callee` | OPEN | `CalleeNeeds`; J's `NeedsRead`, I's `final_keeps` | I, J |
| `unary`, `scc`, `answers`, `stable`, `jetRoot`, `jets`, `fast` | OPEN | 2.h | A, I, K, P |

2.a `refMono` at `finishLUCM`, `refNary` at `finishLFC` (= `runLCM env
    false`, `finishLFC_eq_M`): the pill link of 1.3, 1.4 read as functions.
2.b The raw contract: PROVED on the classes above.  Earlier names:
    `rawMono_fragU`, `rawMono_fragUFG`, `rawMono_NCG`, `rawNary_fragU`,
    `Glue.rawMonoM_fragX`, `finishLUCM_bellContractCallTreeD`,
    `finishLUCM_bellContractCallTreeA`, `finishLUCM_bellContractTopTree`,
    `finishLUC_contractSix0`, `finishLFC_bellContractCallTreeA`,
    `finishLFC_bellContractCallTreeDN`.  `finishLFC_contractTailN` (the
    n-ary direct call at the top) is inside `CallTreeDN`.  Tables:
    `tableOK_classes`, `closed_entry`, `closed_selfCall`, `closed_selfWalk`,
    `closed_pairWalk` (recursion, self and mutual) under `NeedsRead`.
2.b' `inFragM`, `inFragN`: FALSE on real code for every class so far: no
    class has `%11` (hints), `%12`, `%mean`, memo keys, `%10` at goals with
    entries, or baked n-ary code (M5).  Track C (README Gaps 12.35): `%10`
    only at goals without entries (`LOKSE`, `lokSE_tenR`), `%6` with
    branches as hypotheses for the n-ary top (`finishLFC_contractGBN`), the
    tree of J's `R` (`finishLFC_contractRT`); not yet a class with a bell
    contract usable here.  Owners C, J, K.
    Track C [248]: `%6` under `%next` by the relation `RunOKLT` / `LOKT` /
    `LOKTE` (`Unwraps`, `Tree1`, `AskNodup`; checked on 29,400 runs), phase
    S reduced (`sixNextSimpleC_plain`).  FINDING: `RunOKLS` is FALSE in
    phase F (15,640 of 15,640 runs: `+fork` re-points the blocks of the
    goal's entries, `GrowU` and `front` fail), so F needs a new relation,
    and 11 of 13 `LOKS` goal lemmas need a fork-aware goal arm.  [255]: the
    first `%6` below the top, `six_nextGB`, `six_nextT`, `fourSix_contract`,
    `threeSix_contract`, `fourSixCall_contract` *([255], not checked
    here)*; left: `TagLSP` for `CallTreeA`, other parents, nested `%6`.
    Track J [252]: HINTS.  The semantics layers already handle hints; the
    compiler side is the new model `runLCH env snd mono`
    (`tools/gen/runlch.py`), `runLCH_eq`, `finishLUCH_eq`, `finishLFCH_eq`,
    `CompHintCheck` (39 formulas, blocks equal to the Hoon's; 780 real runs
    agree with `+mink` / `+mock`), first contract
    `finishLUCH_contractN11s`.  Gap: `Annot.mean` lacks the side conditions
    that `FrameRel.meaf` / `.meac` need.  Track Q (new): the pill link of
    the hint cases of `+run` against `runLCH`.  See M16.
    SIXTH PASS, classes ([256] to [269]).  Track J: `CallTreeH` (=
    `CallTreeD` with hints `n11s`, `n11d` whose tags are not kept, `ClueSafe`)
    and `CallTreeHU` (hints not kept around PURE formulas, `KindU`),
    `lokSH_callTreeH`, `finishLUCH_contractCallTreeHU`; kept STATIC hints at
    the top under `%done` (`n11sKept_done`, `finishLUCH_contractN11sKept`);
    5 of the 39 dumped real formulas are in a class.  Nested results can
    repeat entry labels (4 of 22), so the relations' distinct-labels clause
    must change.  Track C [262]: `tagLSP_callTreeA`, the class `Six1` (`%6`
    at the top or under `[4 p]` / `[3 p]`), `finishLUC_contractSix1`; NO
    other parent admits a `%6` by copy; C, J, D hit the same wall
    (non-flat needs, repeated entry labels), so C's next session designs ONE
    relation `RunOKG` for arbitrary lazy goals.  SEVENTH PASS, track C
    [270] (`Ska/CompGen.lean`): `RunOKGen` = `FrameG` (`LabDisj`, `GrowG` /
    `RepointG`, per-label fronts) + `SemCoreG` (`nec`, `FrontsG`, `sem` /
    `semB` under `AgreeG`); every frame clause holds on 308,850 runs;
    `RunOKLS.toGen`, `FillSemL.cons`, `AgreeG.toLB`.  ADOPTED by the
    coordinator as the one relation of the classes; HOLE: phase F of `%6`
    has no semantic clause yet (`[brz proxy kid0 kid1]`, a precondition on a
    non-input register); C's next session settles it by an executable check
    first.  So M16's restatement (`refMono` at `finishLUCH`) waits on C's
    port of the top to `RunOKGen`.  For the glue, C proposes
    `six1_noDirect`, `rawMonoD_six1`, `Six1B` in `MonoCalls` (*not
    written*).  Track Q [257], [268]: `HintOk` = `DirOk` and every `n11s` /
    `n11d` (kept tags included: `comp_run_n11s_kept`, `comp_run_n11d_kept`),
    `comp_past_if` (`+past-if` linked), `comp_run_hint`, which now takes a
    hypothesis `HintSound` (`Compiler/CompRunHintClass.lean`; trivial on the
    old class, not yet derived from `SfClosed`).  Left for Q: a hint inside
    a direct call, `n12` (318 cells), `mean`.
    EIGHTH PASS *(not checked here)*: track Q [275]: hints inside direct
    calls (`comp_run_n2_directMMH`), class `HintOkC` (`DirOk` + every
    `%11` + `%12` + direct calls with hinted parts, `comp_run_hintC`);
    `HintSound` DERIVED from the table (`hintSound_of_tab`,
    `comp_run_hint_tab`, `comp_run_hint_ana` under `CodeAna` + `CallOk`;
    table checked on 16 real pokes, `tools/hoon/hinttab.hoon`); `%12`
    linked (`comp_run_n12H`); `%mean` cut only.  Track J [276], [280]:
    kept DYNAMIC hints at the top under `%done` with traces (`RunOKGBT`,
    `FrameOK`, `finishLUCH_contractN11dKept`), 12 of the 39 dumped
    formulas with a contract (`contract_d21`, `contract_d14`, `DoneAllT`);
    FINDING sent to C: `RunOKGB` does not compose with a push (three
    requirements on `RunOKGen`).
2.c `rawEntry` (LEAF `EntryMono`, `EntryNary`).  WHAT IT STATES: on the
    RAW code `s` of a bell (before `+optimize`), entered with `[x]` (mono) or
    the split of `x` (n-ary) for `x` fitting the bell, for every oracle, scry
    gate, state and trace, `Opt.EntryOK = ReadsOK ∧ ArgsOK ∧ LocalOK`
    (`Ska/Opt.lean`): on every path from the entry, every real read reads a
    defined register, every argument a pending pass moves is defined, and
    every `%imm`/`%mov`/`%con`/`%hed`/`%tal` reached with no pending
    parameters executes.  It is what `Opt.Keeps` assumes of an entry
    (`bellContract_of_keeps`).
    IS IT TRUE AS STATED: yes, on every subject, fitting or not
    (`Glue/EntryCheck.lean`): along the path of the model's interpreter from
    the entry, on the raw output of both final passes, with 45 subjects
    (atoms where cells are wanted, non-loobean tests included): `enumX`
    183,600 runs per pass, `enumCX` 178,200 runs per pass under four oracles;
    every run ends by `endOf`, none is stuck, no configuration fails a part.
    What guards a `%hed`/`%tal`: the `%cel` that `+kern-need` emits in the
    same op list (`kernBoth`: `mov r d, cel d, hed d rh, .., tal d rt, ..`;
    the head's ops between write fresh registers; 1,824 outputs have a
    `%hed`/`%tal` not right after its `%cel`).  No raw output passes `~`
    (3,360 n-ary outputs pass arguments), so no register is poisoned.
    PROVED (`Glue/Entry.lean`): `entryOK_of`: `EntryOK` from `DefFirst` (a
    field of D's `OptIn`), `Compiler.ReadsIn nargs`, `NoPoison` (no reachable
    jump passes `~`), `CelGuard` (every `%hed s`/`%tal s` of a reachable
    block after a `%cel s` of its body with no write of `s` between) and at
    least `nargs` entry values; one invariant `EInv` kept by every `Step`
    (`einv_step`).  `Closed`, `ArityOK`, `TwoNA` and the liveness at `0` are
    not needed.  On `FragX` (`Glue/EntryFragX.lean`): `DefFirst` and
    `ReadsIn` are D's (`optIn_finishLUX`/`-LFX`, `optInput_finishLUX_at`/
    `-LFX_at`), so `entry_finishLUX`, `entry_finishLFX`, `entryMono_fragX`,
    `entryNary_fragX`, `rawEntry_fragX` and `compHyp_of_fragX'` (`CompHyp`
    from `CompRestOE` = `CompRestO` without `rawEntry`) rest on the two LEAVES
    `GuardMonoX`, `GuardNaryX` (`NoPoison` and `CelGuard` of `finishLU`,
    `finishLF` output).  `EntryNary` needs no relation of the cape to the
    bell: the cape only removes look checks, never a `%cel`.
    FOURTH PASS (`Glue/GuardKern.lean`, `Glue/GuardRun.lean`).  PROVED the
    freshness fact of `+kern-need`: `kernBoth_guard`, `kernLoop_guarded`
    (with track D's `KR`), `kernNeed_guarded`: its ops are a `GuardedBody`.
    Between `cel d` and `tal d rt` lie `hed d rh` (writes the fresh `rh`,
    above `d`) and the head's ops, which write only registers of the head
    need (not `d`: `Distinct`, or `d` fresh for a `%pair`) or registers
    allocated after `d` (`KR.defs`).  PROVED the steps that keep
    `BlocksOK`: `blocksOK_emitted` (a block passing no `~` with a guarded
    body), `addOps_ok` (a guarded list in front: `GuardedBody` is a
    property of a list alone, every guard of the old body lies inside it,
    and `+add-ops` puts one whole `+kern-need` output in front, never a
    part), `blocksOK_insertHop`, `sureLoop_guard` (`+sure-loop`, under D's
    `raw_sureLoop` hypotheses).  Where a `~` comes from: only `+sect`'s
    threading (`sectStep`: a proxy one branch made); on `FragX` a run leaves
    `cond` as it is (D's `KeepX`, field `cnd`), so `+sect` is `SameBlocks`
    (`sect_spec`).
    FIFTH PASS (`Glue/GuardStep.lean` .. `Glue/GuardTop.lean`).  PROVED the
    run-level induction, as an all-blocks invariant with no label
    bookkeeping: `KP P m` (every run of `m` keeps `Inv` = `BlocksOK` and
    `drop = false`, with a result in `P`), the tactic `kpb`, and `KP` of
    every arm `run`/`runL` reaches on `FragX`.  The ops of every `+add-ops`
    of a run have no `%hed`/`%tal` (`NoSplit`, `guardedBody_of_noSplit`;
    the table in `GuardStep.lean`: `+split-need`, `+into-need`,
    `+copy-need-make-ops`, `+crash-need`, `+mede`, `+collapse-lazy-atom`);
    only `+kern-need` makes splits, and no run of `FragX` reaches `+kern`
    (no `+kerf`, the fork of a `%6` is not big).  `run_kp` (first
    fragment), `runX_kp` (`FragX`: `%6` by C's `sixBody_apart`,
    `sixNextSimple_apart`, `forkSure_spec`, `sect_spec` with `KeepR.cnd`,
    `KeepR.size`; the `KeepX` facts need the goal's registers below `re`,
    which holds of every sub-goal: `jmp0`s and fork-fresh registers),
    `runX_blocksOK` (the top run).  So the leaves are now the final passes
    alone, stated exactly from the run's end state: `GuardFinalU`
    (`+kerf`, `+to-straight`), `GuardFinalF` (`+need-ord-alloc-regs`,
    `+coerce-lazy`, the baked constants, `+to-straight`), with
    `guardMonoX_of`, `guardNaryX_of`, `compHyp_of_fragX''`.
    SIXTH PASS (`Glue/GuardFinal.lean`, `Glue/GuardFinalTop.lean`): the
    two final-pass leaves are THEOREMS, `guardFinalU`, `guardFinalF`, so
    `guardMonoX : GuardMonoX`, `guardNaryX : GuardNaryX`, and
    `compHyp_of_fragX₃`: `CompHyp` on `FragX` from `CompRestOE` alone.
    `+kern`: `kernStepG`, `kernListG` carry `BlocksOK` beside track D's `KI`
    (each gate puts one `+kern-need` output in front, guarded by
    `kernLoop_guarded` from `KI`'s facts: the entry's sure need `Distinct`,
    below `sub`, the source register not in it).  `+coerce-lazy`:
    `coerceStepG`, `coerceLazyLG` beside D's `CoI` (`sureLoop_guard`).
    `+to-straight`: `blocksOK_rename` (the renaming path keeps `BlocksOK`
    when the renaming sends no register a body writes onto another,
    `RenOK`; `+chase` returns a jump of the end or the hop of a block,
    `chase_keeps`, by fixpoint induction with no rank).  On the map path
    of `finishLU` the renaming is `renReg ∘ unproxy` (`toStraightF_run`):
    `unproxy` fixes every defined register (no defined register is a key of
    `cond`, `KI`) and sends the others to themselves or to `sub`, which is
    not defined; `renReg` is injective.  On `finishLF` there is no proxy
    (`cond` stays empty) and the renaming is `renReg`.  D's statements were
    usable as they are; nothing was restated.  Examples on a nested `%6`
    (`[6 [0 2] [6 [0 6] [0 3] [0 1]] [1 0]]`) in `GuardFinalTop.lean`.
    With calls: `EntryMono`, `EntryNary` on `MonoCalls` / `NaryCalls` are
    still leaves (the guard holds on `enumCX`; needs D's `OptIn` with calls
    and a run-level `KP` for the call arms).  No pill link: model facts.
    SEVENTH PASS, the first blocker with calls: `entryOK_of`'s hypothesis
    `CelGuard` is FALSE on the raw code of a direct call.  `+mono-try-call`
    guards its split by a `%clq` TERMINATOR of another block, not by a `%cel`
    of the same body: in `Ska/CompDirectMCheck.lean`, case `%dt` (`[8 [1 R]
    [9 2 [0 1]]]`, `#guard`ed equal to the real compiler), block 4 is `[hed 2
    4, tal 2 3]` with no `%cel 2`, reached from block 5 `clq 2 (jmp0 4)
    (jmp0 2)` (also `%dn`: blocks 7 and 8).  So `EntryMono` on `CallTreeDB`
    needs `entryOK_of` with a PATH guard (`EInv` carrying "register `s` is a
    cell" along the yes-edge of `clq s` into a block that splits `s` before
    writing it), then `KP` for the call arms with that guard, then D's
    `OptIn` with calls for `DefFirst` / `ReadsIn` (D: `ArmsL` = `n5`,
    `cons`, `n10`, `n2` left).  Not started.
    EIGHTH PASS (`Glue/EntryPath.lean`, `Glue/EntryPathD.lean`,
    `Glue/EntryPathCheck.lean`, `Glue/GuardCalls.lean`,
    `Glue/GuardCallsMono.lean`).
    - THE PATH GUARD.  `ClqYes f s o` (`f` is `%clq s z w` with `w.there ≠
      o`), `EntryCell bl o s` (`o ≠ 0`, every reachable edge into `o` is a
      `ClqYes _ s o`), `CelGuardP` (every reachable split of `s` has a
      `%cel s` before it in the body, or `EntryCell`, `s` no parameter, no
      write before); `EInvP = EInv ∧ CellP`, `einvP_step`,
      **`entryOK_ofP`** (`CelGuard` is the special case: `celGuardP_of`,
      `entryOK_of'`).  The general form, a data-flow certificate:
      `CellOut K o b s`, `CelAnn bl K` (fields `par`, `zero`, `edge`,
      `split`), `einvK_step`, **`entryOK_ofK`**, `celAnn_of_P`.
    - CHECKED FIRST (`Glue/EntryPathCheck.lean`, `celGuardPB`, `celAnnB` =
      the greatest annotation by a fixed point, `tallyK`): on the seven
      calls of `CompDirectMCheck` the old guard fails on all, the path
      guard holds raw and optimized, and `EntryOK` holds along the path
      (45 subjects, four oracles) raw and optimized; on `enumDX` (the 3,960
      nomms of `enumCX` with every indirect call made direct, to `bellR`
      keeping the formula part and to `bellR2` with `[1 R2]`; 7,920 nomms)
      the raw mono code has a path-only split in all 7,920 and meets
      `CelGuardP` in all; the raw n-ary code (`finishLFC envD`, `%cal` /
      `%jmp`, no `+mono-try-call`) meets the old `CelGuard`; `enumCX`
      (`finishLUC envR`, `naryC`) too.  0 raw failures.
    - THE OPTIMIZER BREAKS `CelGuardP` (and `CelGuard`), not `CelAnn`:
      optimized `enumDX` mono 2,037 of 7,843, n-ary 1,999 of 7,920,
      `enumCX` 949 and 949 of 3,960 fail `CelGuardP` and all meet `CelAnn`.
      Witness `[2 [6 [0 2] [0 3] [0 1]] [0 1]]` (no direct call): block 0
      `[cel 0, hed 0 10] brn 10 7 8`, block 7 `[tal 0 13] hop 6`; the
      `%cel` is in the predecessor.  Not needed by the chain: `EntryOK` is
      a hypothesis on RAW code and `Opt.Keeps` carries the run through
      `+optimize`.  77 of the 7,920 mono codes: `optimizeF 30` returns
      `none`; it is FUEL (the first, 48 blocks, is optimized at fuel 100
      and meets `NoPoison` and `CelAnn`).
    - THE LEAVES with calls (`Glue/GuardCalls.lean`): `entryMono_of`
      (`EntryMono` from `OptInMono`, the new `ReadsInMono`, `GuardMonoC`),
      `entryNary_of` (from `OptInNary`, `ReadsInNary`, `GuardNaryC`);
      `guardMonoC_fragX` (on `FragX` the new leaf is the old one).
      `GuardMonoC` = `NoPoison ∧ ∃ K, CelAnn` of `finishLUCM` output: G.
      `ReadsInMono`, `ReadsInNary` (`ReadsIn` at the argument count; the
      n-ary one with `nargs = countArgs need`): D.  `OptInMono`,
      `OptInNary`: D (`ArmsL`).
    - THE RUN-LEVEL INDUCTION, started (`Glue/GuardCallsMono.lean`):
      `BlocksOKA bl K` (the all-blocks form, `celAnn_of_blocksOKA`,
      `blocksOKA_of_blocksOK`), `InvA K g` (`BlocksOKA`, not dropping,
      every block and jump below `bo`, `K` below `bo`), `emitA` (`+emit`
      with the annotation growing at the fresh label only), `mtl_tail` (the
      split block, then its `%clq`), **`mtl_kpa`**: `monoTryLoop` keeps
      `InvA` with `K'` equal to `K` below the old `bo`, result below `bo`
      without `K'`.  WHY `KP` cannot be reused: `Inv` is `BlocksOK`, which
      is FALSE once a split block exists, so every `KP` lemma is vacuous
      after the first direct call; the arms must be redone over `InvA` with
      the result predicate "below `bo`, no `K`" on goals and results (the
      label bookkeeping the fifth pass avoided: `+emit` takes `bo`, `+re`
      registers; `+insert-hop`, `+add-ops`, `+fork` rewrite existing
      blocks, which keeps `K` only if they never rewrite a split block).
      Not done: `monoBlocks`, `callDM`, the other arms over `InvA`, the
      final passes (`+kerf`, `+to-straight` renaming keeps `CelAnn` along
      `RenOK`).
    NINTH PASS (`Glue/GuardCallsA.lean`, `Glue/GuardCallsD.lean`,
    `Glue/GuardCallsCheck.lean`).
    - `KPA K0 b0 r0 P m`: from `InvA K g` at a stage extending the base
      `(K0, b0, r0)`, every run of `m` ends in `InvA K' g'` at a stage
      extending the start (`XB`: `bo`, `re` grow, `K'` agrees with `K`
      below the old `bo`), with `P K' g'.bo g'.re` of the result.  Inputs
      are stated at the base and stay true (`FL.up`, `LzL.up`, `GFL.up`);
      `KPA.bind'` makes the end stage the base of what follows.
    - The lifting lemmas: `KPA.emit'` (a block meeting the old `BlockOK`
      whose jumps go to `FL` labels keeps `InvA`, `K` unchanged, the new
      label `FL`), `KPA.addOps'` (a guarded list at an `FL` label: not a
      split block, so its splits are `%cel`-guarded; a `CellOut` by `%cel`
      survives the prefix), `KPA.same`, `KPA.re'`, `KPA.mtc` (from
      `mtl_kpa`).  `kpa_copyNeed` is `kp_copyNeed` ported by script with
      asserted replacements.  `+insert-hop` and `+fork` are not needed: on
      code with no `%6` they are not reached (`Ska/CompSimBody.lean`).
    - PROVED: `kpa_simpleNextL`, `kpa_monoBlocks` (from `KerfA`),
      `kpa_copyLazyL` / `kpa_mergeForks` / `kpa_mergeBonds` / `kpa_copyL`,
      `kpa_pastL`, `kpa_needOrd`, `kpa_callTail`, **`kpa_callDM`** (both the
      drop and the `+mono-try-call` path, every goal with `GFL`, from `RunA`
      of the two parts and `KerfA`), `invA_gen0`, `runA_top`.
    - OPEN, in order: `KerfA` (`+kerf` in the middle of a run: `+kern`'s
      `+add-ops` at the lazy's labels, `FL` by `LzL`, needs `kernNeed`'s
      output guarded there, i.e. track D's `KI` mid-run); `RunA` of `runLCM
      env true` on the class (cons, `%0`, `%1`, `%3`, `%4`, `%5`, `%7`,
      `%10`, the indirect call `callL`: the old `GuardX` proofs over `KPA`);
      then `+kerf` and `+to-straight` at the top.
    - CHECKED: `blocksOKAB` (`BlocksOKA` on ALL blocks with the
      greatest annotation, `GuardCallsCheck.lean`) at the three stages of
      `finishLUCM envD` (end of the run, after `+kerf`, finished code):
      0 failures on 7 of 7 `CompDirectMCheck` calls and 990 of 990
      (`enumDX8`, one nomm in 8 of `enumDX`, `#guard`ed); the full 7,920
      timed out at 900 s.  So the run-level target of `RunA` / `runA_top`
      is true there, and the final passes keep the annotation (step 4:
      the renaming of `+to-straight` maps it, no counterexample).
    TENTH PASS (`Glue/GuardCallsB.lean`, `GuardCallsK.lean`,
    `GuardCallsL.lean`, `GuardCallsR.lean`, `GuardCallsTop.lean`,
    `GuardCallsCheckD.lean`).
    - `RunG`: `RunA` for goals whose lazy has `DN` entries (`LzS (DN re)`:
      every sure need, root, forks and bonds, has distinct registers below
      `re`).  PROVED: `kerfG` (`+kerf` mid-run: each gate's `+kern-need`
      is guarded, `kernNeed_guarded`, at an `FL` label), the lazy arms
      (`kpa_splitL`, `kpa_intoL`, `kpa_medeL`, `kpa_collapseLazyAtomL`,
      `lzL_fromL`, `kpa_forl`, `kpa_doneBlocks`, `kpa_bombL`), the calls
      (`kpa_callDMG`, `kpa_callLI`), every arm and **`runG_lcm`**
      (`RunG (runLCM env true sup nm)` on `NoSixC`, the rest fail), the top
      `+kerf` (`top_kerfA`), **`guardMonoC_noSix`**, `entryMono_noSix`.
    - NAMED HYPOTHESES: `KIMid env` (TRACK D: a run of the class, `+split`
      and `+into` keep `LzS (DN re)`; the result's `DN` is what `+kerf`
      needs, the halves' `DN` is what the sub-goals need; CHECKED at the end
      of the top run on 7 of 7 calls and 198 of 198 `enumDX`, one in 40,
      `GuardCallsCheckD.lean`); `StraightA env` (TRACK G: the final pass
      takes `InvA K` with an unannotated start block to a cell annotation of
      the finished code; CHECKED by the third stage of `GuardCallsCheck`).
    - OPEN, in order: `StraightA` (the old `RenOK` route fails as such with
      calls: an inner `+kerf` leaves proxies in `cond` for the register its
      `%nok` / `%cal` writes, so unproxying merges a written register with
      another; rename `K` with the registers and prove `+chase` keeps the
      edge condition); `KIMid` (D); `GuardNaryC` (its run is `runLCM env
      false`: the direct call is `callL`'s `%cal` branch, plus
      `+need-ord-alloc-regs` and `+coerce-lazy`).
    ELEVENTH PASS (`Glue/StraightRen.lean`, `Glue/StraightRenCheck.lean`).
    - The final pass on the run `[sub]` is `renameBlocks` by `f =
      renReg sub 1 ∘ unproxy` (`toStraightF_run`).  PROVED:
      **`celAnn_rename`** (`BlocksOKA bs K` and `RenA bs K f` give
      `NoPoison` and `CelAnn new (fun l s => ∃ s0, K l s0 ∧ f s0 = s)`;
      `RenA`: for every register `s` annotated at, split in or
      `%cel`-tested in a block (`Want`), `f` sends no other register the
      block writes or takes onto `f s`), `chase_back` / `ann_back` (the
      annotation goes back through empty hops), `blocksOKA_start` (the
      unannotated start block moved to `0`), `blocksOKA_np` (the annotation
      restricted to registers that are no keys of `cond`, from `ProxOK`'s
      `wr` and `cel`), `renA_prox` (`ProxOK` gives `RenA` for
      `renReg ∘ unproxy`), **`straightA_of`** (`StraightA` from
      `ProxEnd`), **`guardMonoC_noSixP`**, `entryMono_noSixP`.
    - NAMED HYPOTHESIS `ProxEnd env` (open, track D or G): the state after
      the top `+kerf` meets `ProxOK` (`wr`, `cel`, `src`; above).  `wr` is
      D's `IL.cond` (`¬ Defd`) there; `cel` holds because a key is read
      only by `+kern-need` / `+collapse-lazy-atom` ops at a lazy label,
      which start with the `%cel`; `src` because a kerf's register is
      written only by the `%nok` / `%cal` block emitted after the kerf,
      never in one of its lazy blocks.  CHECKED: 7 of 7, 7,920 of 7,920
      (`tallyP`), the old fact failing on 640.
    - With track D's leaves (integration 6e1dff4, merged here at 75dffca):
      D's class `PlainM` (indirect calls only) is inside `NoSixM`
      (`noSix_of_plain`), so `guardMonoC_plain` and **`entryMono_plain`**
      (`Glue/StraightPlain.lean`): `EntryMono` on `PlainM` from `KIMid` and
      `ProxEnd` alone (D's `optInMono_plain`, `readsInMono_plain`).
    - OPEN, in order: `ProxEnd` (a run invariant on `cond` beside `InvA`:
      every arm, as `KPA` carries `InvA` only); `KIMid`'s run clause in the
      `GD` form (D); `GuardNaryC` (its run is `runLCM env false`; the final
      pass bakes and may take the MAP path, whose renaming is built while
      it runs: `mapBlocks` must be shown to be `renameBlocks` by its final
      map, injective, before `celAnn_rename` applies); `%6` with calls
      (D's `ATS6`).
    - TWELFTH PASS: `ProxEnd` superseded by `ProxOKN` (`wr`, `nsk`) under
      the narrower `RenAN` (`celAnn_renameN`, `renA_proxN`,
      `blocksOKA_npN`, `Glue/ProxPlain.lean`).  On `PlainN`: `proxEndN_of`
      (D's `IL.cond` and `SDBody`), `splitDefEnd_plain` (frame `KS`,
      `Glue/SplitDefBase.lean`, `Glue/SplitDefRun.lean`), so
      **`entryMono_plainK`**: `EntryMono` on `PlainM` from `KIMid` alone.
      `GuardNaryC` on `PlainNC`: **`guardNaryC_plain`** (renaming path,
      `kpa_coerceLazyL`, `ks_coerceLazyL`, `nary_noKey`), so
      **`entryNary_plain`** from `KIMid` alone.  On `NoSixM`:
      `guardMonoC_noSixN`, `entryMono_noSixN` from `KIMid`, `KeyUndefC` (D)
      and `NskEndC` (G).  OPEN: `NskEndC` (the `KS` frame with the direct
      call's arms and the invariant "defined earlier in the body, or no key
      below `re`"), `KeyUndefC` (D's `IL` with the direct call), `KIMid`'s
      run clause in the `GD` form (D), the n-ary pass with baked immediates
      (the map path: `mapBlocks` = `renameBlocks` by its final map), `%6`
      with calls (D's `ATS6`).
2.d `optRef`: see the table; with calls the input side of track H's
    totality (`opt_total_*` need `FragX` because the alias pass reads only
    call-free blocks) is open.
2.e `inlAnnot`.  WHAT IT STATES: the nomm `D.inl long jets hot b` of
    `+inlined` stands for the bell's formula on its subjects (`Annot lib
    (realOf long.code) (Fits b.less) b.fol nm`).  THE HOON (`+inlined`,
    lines 3304 to 3394, calls `+scc-of`): a structural copy of
    `nomm:(~(got by code) b)` on every constructor, in which a direct call
    `[%2 p q [~ c k]]` with `k = ~`, `+safe-fol-fol q`, `c` not hot, `+scc-of
    c` = `{c}`, `c` not in its own `calls`, becomes `[%7 p' m]`, `m` the
    inlined nomm of `c` (recursively, memoized in `inl.cache`), unless
    `nomm-size m` exceeds `inline-max` (48).
    SEVENTH PASS (`Glue/Inline.lean`, `Glue/InlineCheck.lean`,
    `Glue/InlineAnnot.lean`):
    - MODEL: `inlinedM code calls hot single fuel b` (`inlWalk` the trap,
      `nommSize` = `+nomm-size`, `inlOK` the test; no cache: it is the
      function `inl.cache` memoizes; `single c` = "`+scc-of c` is `{c}`";
      fuel: the callee chain goes down the condensation of `calls`, so one
      more than the number of bells of `code` is enough).
    - CHECKED on the real compiler: `tools/hoon/inldump.hoon` (20 pokes in
      a row: 16 through the `%full` branch by hand with an unknown subject,
      4 real `%full`; a small callee, one over `inline-max`, a chain of two,
      a callee whose own inlining takes it over 48, recursive callees, an SCC
      of two, a non-safe formula part, a memoized call, `%9` arms, a `%spot`
      hint), `tools/hoon/inlcheck.py` → `Glue/InlineData.lean`; the 29
      entries of `inl.cache` are `inlinedM` of their bells (`inlFailing =
      []`), 11 with calls inlined.  NO DIFFERENCE.  Not exercised: a hot
      callee (`jets-hot` stays `~`).
    - FINDING (M19): the model half as stated in the sixth pass (from
      `CodeOK`) is FALSE.  `Annot.inline` needs the dropped formula part `q`
      to RETURN on every subject; `Annot.direct` says only "if it returns,
      it is the callee's formula", and `+safe-fol-fol` admits `[%0 a]`.
      Witness (argued, `InlineAnnot.lean` header): `fol = [7 [6 [3 0 1] [1 0
      0 1 0] [1 5]] [2 [0 1] [0 7]]]` knowing nothing, callee `[1 0]`;
      `CodeOK` holds, the inlined nomm returns `0` on an atom where the
      formula crashes.  The real analysis does not make that call direct
      (the join of the two products does not know axis 7).
    - RESTATED and PROVED: `AnnotS` (= `Annot`, and at `direct` with `k =
      none`, `safeFolFol q`: `q` returns on every subject of `P`),
      `CodeOKS`, `AnnotS.toAnnot`; `inlWalk_annot` (ONE induction on the
      `AnnotS` derivation; the inlined call is `Annot.inline`, the callee's
      `Annot` restricted by `Annot.mono` along `Img lib P b ⊆ Fits c.less`);
      `inlinedM_annot` (induction on the fuel = the callee chain; no
      measure, no use of `calls`, `hot`, `single` or the size test);
      `inlAnnot_of`: the field `inlAnnot` from two LEAVES:
      - `InlPill lib D` (the pill half; OWNER track Q since [286]: every
        branch of `+inlined` linked, `inl_pill_gate`, [291]; left: (a) to
        (d) of READ FIRST, ninth pass; the map below, [282]): on every `InvB` state
        `D.inl … b = some nm` gives `inlinedM (realOf long.code) calls hot
        single fuel b = some nm` for some fuel, `calls`, `hot`, `single`;
      - `InvBS M lib` (the analysis half; OWNER track F since [282], with a
        real-compiler check of every direct call with a `+safe-fol-fol`
        formula part first): the code table of every
        `InvB` state meets `CodeOKS` (what `InvB.codeOK` gives, plus the
        return at every droppable direct call; from the analysis's sock at
        the call: the formula is known, so the axes `q` reads exist).
    THE PILL HALF, map for a new track: the arm is `0x5dde` of `K`
    (`Compiler/CompInlined.lean`, body cut by `tools/gen/inlined.py`:
    `inlBodyN` 1,311 cells = `inlGet` 21, `inlHit` 3, `inlMiss` 1,272 =
    `inlHot` 64, `inlGot` 24, `inlAfter` 29, the trap `inlTrap` 1,134 with
    branches cons 59, `%2` 324, `%3` 32, `%4` 32, `%5` 61, `%6` 90, `%7` 61,
    `%10` 63, `%11` 111, `%12` 61, `%mean` 80).  Linked: `inl_body_at`,
    `inlBody_eq`, `inline_off_at` (`|`), `inl_trap_pure` (the walk is the
    identity on a pure nomm and keeps the cache), `inl_gate_miss`,
    `inl_gate_hit`, `inl_gate` under `InlOK` (pure nomms only);
    `safe_fol_fol_pill` (`Compiler/Safe.lean`); `+scc-of` by track K
    (`CompSccOfOne`, `ccc_scc_hit`, `CompSccOfAny`).  Missing: the `%2`
    branch with an `info` (324 cells: `hot`, `+has:in` of `calls`, the
    call of `+scc-of`, the recursion `inlined-loop` into the gate itself,
    which needs an induction on the fuel, `+nomm-size`, no link), the other
    branches on non-pure children (every branch rebuilds; `%11` both
    shapes), and the cache coherence: every entry of `inl.cache` is
    `inlinedM` of its bell on the current table (kept by a miss; the table
    only grows; `%jets`, `%fast` delete or clear entries).  K's
    `cu_gate_dir_scc` and `PGoodK` take `inl : Noun → Option Nomm` as a
    parameter: `InlPill` is what ties it to `D.inl`.
2.g `callee : CalleeNeeds (D.env …) (refN A ref …)`: tracks I, J.  I's
    `final_member`, `final_keeps` give (b), (c) under `Hyp` (`kidsOnly`,
    `shape` = the disabled `shape-check` assert, `msgSelf`; `msgAbs` now
    PROVED, `msgOrd_abs`); J's `NeedsRead` is the shape of `final_keeps`.
2.h `unary`, `scc`: tracks A, I, K (with 1.3, 1.4).  `answers` (no owner):
    WHAT IT STATES: from every `InvS` state, `compileStep A st b m` returns
    on every bell on which the reference compiler has a form: `A.sccOf`
    (`+scc-of`, 430 cells) returns, and `compiledMono` (`+compiled-mono`,
    115 cells: cache or `+compile-unary`, 299 cells) or `compiledNary`
    (`+compiled-nary`, 107 cells: cache or `+compile-scc`, 61 cells, then
    `(~(got by m) b)`, a crash unless `b` is in the SCC) returns.  THE
    BLOCKER: the sweep loop of `+compile-scc-in` (2,519 cells) does not end
    in general on the model: track I's `cyc_never` (`Ska/SccLoopCycle.lean`)
    is a member compile meeting `Hyp` under which the loop never returns
    (and it is not `Ranked`: `cyc_not_ranked`; under `Ranked c` the loop
    ends, `loop_total`, [251]);
    on the real compiler 145 SCCs all end (at most 5 sweeps,
    `sccstress.py`).  So `answers` needs a property of the member compile
    (I's candidate: `msg` without the cap a join, the compile monotone, the
    shapes bounded by the capes), then totality of `+scc-of` (a finite graph
    search) and of `+optimize` (1.5, `FragX` only).  Size: I's candidate
    property is the open research step; the rest is one totality theorem per
    arm (about 1,000 cells).  `stable`, `jetRoot`, `jets`, `fast`: no owner
    (P's branch map of `+poke` covers their arms).

2.i WHAT `contract` RESTS ON when every compiled nomm is in `FragX`
    (`compHyp_of_fragX'`, `Glue/EntryFragX.lean`, then `gap_of_armPM`):
    - model facts: `inlAnnot`'s model half is PROVED (`inlAnnot_of`, 2.e)
      from the analysis leaf `InvBS` (no owner: `CodeOKS`, the return of a
      droppable formula part, which `CodeOK` lacks: M19);
      `callee` (2.g, I, J); the totality in `answers` (2.h: `Ranked` of the
      real member compile, track I).  The guard leaves are CLOSED
      (`guardFinalU`, `guardFinalF`; `compHyp_of_fragX₃` needs only
      `CompRestOE`);
    - pill links: `refMono`, `refNary` (2.a: `+compile-unary`,
      `+compile-scc`, now threaded through cache misses, K), `unary`,
      `scc`, `hpill` of `optRef` (P's `OptLink`, false as stated, restated
      `OptLinkOn`; the rest of `optRef` is PROVED on `FragX`,
      `optRef_fragX'`), `inlAnnot`'s pill half `InlPill` (`+inlined`,
      body 1,311 cells, the `%2` branch 324 and the cache coherence open,
      and `+scc-of`, 430; no owner), `stable`, `jetRoot` (`JetRootLinkR`), `jets`,
      `fast`;
    - class membership: `inFragM`, `inFragN` (every nomm the analysis
      compiles is in `FragX`; false in general, 2.b').
    `rawOptIn`, `rawMono`, `rawNary` and `rawEntry` are discharged on
    `FragX` with no leaf.

## 3. `halting : FullAnswers pk InvC`

ELEVENTH PASS: M17 is FIXED (dab8478, merged at digest [300], pill
03d6233e...; see M17).  The paragraph below describes the OLD compiler; on
the fixed one `halting` rests on `CgHalts` (track F: the quiet-pass lemma,
`FinPushes` from `FinIdents`, `FinBranch` / `KruskalBT`, the fuel of
`+run`).

FALSE OF THE OLD COMPILER (digest [265], M17).  The pass loop of
`+analyze` does not end on `tools/hoon/takecycle.hoon`: one `%full` poke on
the fresh core (subject 0, a hand-built formula: a root with a 3-slot shift
register, two relay chains of lengths 2 and 4 feeding complement sites;
`%rec` takeovers at a constant-subject site of the root after `+cull`).
Reproduced by the coordinator (`runhoon.sh takecycle.hoon 240`: `%poke-1`,
no `%poke-1-returned`, exit 124); instrumented, the root identity runs
7,283 passes with the `%st` hash periodic (period 18 from pass 7).  So
`EvFrozen`, `FinPushes`, `CgHalts`, hence `Halts`, are FALSE, and for any
`pk` that meets `pokeModel` (1) the poke has no answer at `cor`, where
`InvC` holds (section 4): `halting` is false as stated until the Hoon
changes (the user's decision; track F's candidates: keep the member's datum
on `+cull` and restart a re-push from it, or cull only at the end of the
pass loop).  What depends on it: the field `halting`, hence `Full` through
`full_of`; the hypothesis `CgHalts` of `fullAnswers_of_cgM`,
`fullAnswers_of_cgMP`, `halting_of_cgMP` (the theorems stay true, their
hypothesis cannot be met); 3.1 entirely.  Not affected: `contract`,
`invStart`, `invKept`, `libSlam`, `libFormat`, `mookFormat`, `pokeModel`
(no field but `halting` asks the analysis to end), and 3.3, 3.4 as
statements.

Chain: `fullAnswers_lift henc` of `FullAnswers (pokeS A) InvC'`:
- NEW `Glue.fullAnswers_of_cgM` (`Glue/InvMemo.lean`): `FullAnswers (pokeS
  A) (InvSM lib ref)` at the analysis fuel `anaFuel env regOf`, from `hC`,
  `hA`, `CgHalts`, `BakeEnds`, `RootAnswers`, with NO hypothesis on `InvB`
  (M8 closed);
- `Glue.fullAnswers_of_cg` (on `InvS`, with `∀ L, InvB lib L →
  MemoNoCallees L.memo`, which `InvB` does not give): superseded;
- `fullAnswers_of_loops` (`Ska/PokeHalt.lean`, `AnaEnds`).

3.1 `CgHalts lib env regOf`: track F.  `finPushes_of_freeze`
    (`Ska/PassFreeze.lean`): `FinPushes` from (i) `FinIdents`, C
    `PassMoves`, R `EvFrozen`; C now PROVED along every chain
    (`passMoves_chain`, `Ska/PassMoves.lean`), so `finPushes_of_freezeC`:
    `FinPushes` from (i) and R alone, given `MemoNoCallees` (which `InvSM`
    carries) and `PassHyp` at the start.  (i) reduced to `FinBranch` and
    `KruskalBT` (stated only) by König (`finIdents_of_kruskal`,
    `Ska/PassIdents.lean`).  OPEN: R (`EvFrozen`), `FinBranch`, the fuel of
    `+run`.  Track F [249]: 66 cores designed for a `%rec` takeover cycle
    of a persistent member's transient callees
    (`tools/hoon/passmeasure-take.py`): all return, at most 10 passes, no
    `%st` recurrence, no re-push; the mechanism is argued from the Hoon,
    not proved, and there is no Lean yet (next: `Covers`, one covering
    claim, `EvFrozen` and `FinBranch` from it).  SUPERSEDED by [265]:
    `takecycle.hoon` is a `%rec` takeover cycle that never ends, so R is
    FALSE (section 3 head, M17).  Track F's next session (no Lean): the
    mechanism table, a minimal witness, candidate fixes measured on COPIES
    of the Hoon, a recommendation with a diff not applied.
    EIGHTH PASS, track F [279] *(tools only)*: the CAUSE of the cycle (a
    culled member re-pushed from the bunt takes a sibling's kid over by
    `%rec`); minimal witness `tools/hoon/takemin.hoon`; three fixes on
    copies (`tools/hoon/passfix.py --fix keep|endcull|late`), RECOMMENDED
    `endcull` (no cull inside the pass loop; termination from `FinIdents`
    and a quiet-pass bound, `EvFrozen` unnecessary), not applied; the
    coordinator's checks pass (`takecycle.hoon` returns with it; 21 pokes
    identical).  WAITING for the user's decision (M17).
3.2 `MemoNoCallees`: in the invariant `InvSM` (PROVED kept:
    `Glue.pokeS_memo`, `anaArm_memo`; on P's route `pokeS_memoP`,
    `anaArmP_memo`; start: `invSM_init`).  On P's route the halting field is
    `Glue.halting_of_cgMP` (`FullAnswers (liftPoke (enc fl) (pokeS A))
    (liftInv (enc fl) (InvSM lib ref))` from `CgHalts`, `BakeEnds`,
    `RootAnswers`, `hA : A.skaPoke = anaArmP … (anaFuel env regOf) …`).
3.3 `BakeEnds` (the worklist of `+bake-graph` ends within `bf`): OPEN, no
    owner; `bakeLoop_mono`, `bakeLoop_grows`; no measure.
3.4 `RootAnswers` (no owner).  WHAT IT STATES: after the analysis of a
    `%full` poke from an `InvS` state, if the root is not a jetted arm with
    a hot driver, the reference compiler gives the root bell a whole-subject
    form (`ref … r.1 true = some x`).  It needs: the root bell is in the new
    code table (`realOf r.2.1.code r.1 = some nm`, an analysis fact) and
    `finishLUCM env nm` returns on it (the run of `+compile-unary` from an
    empty state: `+comp` returns, `+kerf`, `+to-straight`), for the
    reference read as the pill's compiler: the same totality as `answers`
    for one bell, plus the run of `+comp` (5,590 core axis, the
    `runLCM` model) returning on every nomm the analysis makes.  Size: a
    totality theorem of `runLCM` on the nomms of `+fol-loop` (the model is
    fuelled; the tracks prove contracts GIVEN a result).
3.5 `hC : CompHyp`: section 2.
M9/P3 (fuel): P's `FuelOK`, `fuelOK_anaFuel` (the analysis side).

## 4. `invStart : InvC cor`

CLOSED for `enc fl`: track P's `invStart_cor` (`cor_enc`: axis 14 of `cor`
is `[0 [[0 0 0 0 0 0 0] 0 0 0 0 0] 0 0 0 0 0 0]`, by kernel) on `InvS`, and
the third component of `Glue.gap_of_armPM` on `InvSM` (`invSM_init`).

## 5. `invKept : InvKept pk InvC`

Statement (narrowed by track N, 2026-12-01): `%fast` keeps `InvC` (`%full` and `%dire` keep it
by the contract; no other poke is issued).  It is the `%fast` case of:

`(gap_of_armPM …).2.1` on `InvSM` (`pokeS_invKept` and `pokeS_memoP`), the
same hypotheses as section 2 (or `gap_of_compM` for `anaArm`).

## 6. `libSlam : SlamIsNock lib`

PROVED for `Glue.libP` (`Glue/LibPill.lean`): `libP_slam` (`slam :=
slamGate nock`).  The compile-side theorems quantify over every `lib`, so
`libP` can be the `lib` of `Full`.

## 7. `libFormat`

For `libP` (`rendBase`: `+scow %p` on `%hand`, `+rend:mook` at the trace `~`
on `%spot` and `%hunk` of a cell, `rendLeaf` elsewhere; `softTank`: the unit
the pill's `(soft tank)` returns; `skipMsg n`: the cord of `+skip` at `yel =
n + 1024`), `libP_format` gives `LibFormat libP` from three LEAVES:
7.1 `RendLeafIs`, `HandIs`: PROVED (`libP_rendLeaf`, `libP_hand`).
7.2 LEAVES about the pill alone (no `lib`), no owner:
    - `RendRestTonFree`: `+rend:mook` on `%spot` and on `%hunk` of a cell does
      not depend on the trace (`mook.rend.hunk` 99 cells, `mook.rend.spot`
      315; they reach `+smyt`, `(soft path)`, `(soft spot)` 148 cells,
      `+scow %ud` in layers 1 to 4);
    - `SoftTankUnit`: `(soft tank)` returns a unit on every noun
      (`soft.gate.battery` 27, `soft.battery` 33, `tank.battery` 241 cells);
    - `SkipMsgTonFree`: the cord of `+skip` returns and does not read the
      trace (`mook.skip.msg` 118 cells, over `+scow %ud` and `+crip`).
    Cells by `tools/gen/nouns.py` (tree count); the entry formulas are small
    but call library arms of layers 1 to 4 (`+scow` is 17 cells calling
    `+co`).  Each leaf is a totality of a printing gate plus independence
    from the sample's trace.

## 8. `mookFormat : EvalMookMsgIs lib`

For `libP`: `libP_evalMook` from `EvalMookSame` (the cord of `+eval-mook`,
`mookMsgF`, `eval_mook.battery` 326 cells, on every `CorIn` core, is that
of `+skip` at layer 4) and `SkipMsgTonFree`.  LEAF, no owner.

## 9. MISMATCHES

M1. `DInvS` vs `OptIn`: RECONCILED (`CompPiecesO`, `CompPiecesM`).
M2. `optEq` with one `sfuel`: RECONCILED (`OptRef`), `hinj` PROVED
    (track P's `Compiler.straight_toNoun_inj`, used by `MonoCalls`).
M3. `runLC` vs `runLCM env true`, and classes blind to `env`, `N`:
    RECONCILED (`RefSideM`, `RawMonoD` with `MonoClass`, `compRestM_of_O`;
    `NCG`, `FragUFG`, `FragX`, `CallTreeA`, `TopTree`, `Six0` shown
    `noDirect`; `CallTreeD` plugs in directly).
M4. `sccSur` vs `shapeCol`: the model side needs nothing (`RawNary` and
    `RawNaryD` hold for every `ord`); the pill link must output `shapeCol`.
    Track A: `+shape-collapse` linked against `shapeCol` with forks and
    bonds (`fx_gate`, `i12_gate`, `fr_gate`, `oi_gate`, `ic_gate`), and
    `cu_gate_scc_one_six_fix` (`Compiler/CompShapeColRet.lean`): the
    one-bell top with `ord = scOrd fuel p.1 cape` (the `ord` of
    `+shape-collapse`), NO `FinSure`, one hypothesis `FixRet` (the fuel of
    `fixLoop`).  With `RawNaryD` for every `ord` the model side composes:
    M4 is down to `FixRet` (and the `sure.cache` entry `sccSur p.1 cape`,
    which `CsiSures` reads).
M5. Baking: every n-ary class has nothing baked; the compiler bakes.  Owner:
    track A (since 2026-11-27).
M6. `NoSelfCall`, one-bell SCCs: the `cu_gate` tops; model side has
    recursion (`closed_selfWalk`, `closed_pairWalk`), the pill side needs
    `csiFix` (track I).
M7. `callee` and `shape`: `shape` is the disabled `shape-check` assert;
    `msgAbs` PROVED (`msgOrd_abs`); the sweep loop does not end in general
    on the model (`cyc_never`), so a property of the member compile is
    needed (track I).
M8. `MemoNoCallees` not in the invariant: RECONCILED (`InvSM`;
    `gap_of_compM`, `fullAnswers_of_cgM` for `anaArm`; `gap_of_armPM`,
    `fullAnswers_of_cgMP`, `halting_of_cgMP` for `anaArmP`).
M9. Fuel: P3 (`FuelOK`, `fuelOK_anaFuel`).
M10. `FinPushes`: track F reduces it to `EvFrozen` (and (i)); both FALSE
    of the current compiler (M17).
M11. `pokeModel` over `liftPoke`: track P (`enc`, `cor_enc`).
M12 (P1). The flags `[nomm pure total]` of each `code` entry are not in
    `VarEntry`; `enc` takes them as a parameter; `+compile-unary` reads them;
    the image of `PokeReach` cores needs a model of the flags (open; read
    from the Hoon, not tested on the compiler).  Decided [264]: a model
    `flagsOf` and `Closed` in `PGood` (track P).
M13 (P2). `+ska-cole-update` reads the new bells, their `seek`, the hot
    rings; `anaArm`'s `jetsOf j reg'` cannot see them, so `anaArm` is not
    the pill; `anaArmP` replaces it.  Consequence: `gap_of_comp`,
    `gap_of_compM`, `fullAnswers_of_loops`, `fullAnswers_of_cgM` are for
    `anaArm`; their `anaArmP` twins: `gap_of_armP`, `gap_of_armPM`,
    `fullAnswers_of_cgMP` (DONE).  `AnaEnds`, `BakeEnds`, `CgHalts` do not
    mention the arm and are unchanged.
M14 (P4). A `%full` with an ATOM formula: the pill crashes in the mold
    `fol=^`, the analysis model answers (`Shape.other` gives `[%0 0]`), so
    `PokeModel` with `anaArm` is false there; `anaArmP` answers nothing on
    an atom.  The pill side (`+validate-ovum` crashes) is not proved.
    `FullAnswers` asks only cell formulas, so halting is unaffected.
M15. Build clashes (section 0): CLOSED in the fourth pass (P's
    `unitNoun_id_injP`, I's `ordIsLeaf`; `AuditGlueP` folded into
    `AuditGlue`; `MonoCalls` uses P's `straight_toNoun_inj`).  No clash left
    among the files `AuditGlue` imports.  REOPENED in the sixth pass:
    `Formalization.Compiler.sw_gate` is declared both in
    `Compiler/CompSccLoopStep.lean` (track I, the sweep step; imported by
    `CompSccLoopInd`, hence `CompSccLoopClose`) and in
    `Compiler/OptLinkSwGate.lean` (the optimizer link), so no file can import
    both; `AuditGlue` leaves out I's loop files.  Fix: track I renames its
    `sw_gate` (e.g. `sweep_gate`).  CLOSED in the seventh pass: 372dcb9 renamed
    track I's `sw_gate` to `csSw_gate` and `swG` to `csSwG`; `AuditGlue`
    imports the loop files and checks the three theorems.
M16 (in the making). Hints: track J's `runLCH env snd mono` is a THIRD model
    of `+run` beside `runLC` and `runLCM env true` (the hint cases are its
    only difference: `runLCH_eq`, `finishLUCH_eq`, `finishLFCH_eq`).  The
    glue states `refMono` at `finishLUCM` and the classes over `runLCM`, so
    once the analysis's nomms with `%11` are in a class, `RefSideM.refMono`,
    `RawMonoD`, `RawNaryD` and `inFragM` / `inFragN` must be restated at
    `finishLUCH` / `finishLFCH` (with an `_of` lemma from the hint-free
    classes, as `compRestM_of_O` did for M3), and track Q's pill link must
    land on `runLCH`.  Owners: J (model), Q (pill), G (glue).  Sixth pass:
    Q's `comp_run_hint` covers every `n11s` / `n11d` (kept tags too) under a
    NEW hypothesis `HintSound` (not yet derived from `SfClosed`), so the
    restated `refMono` at `finishLUCH` will carry it; J's classes
    `CallTreeH`, `CallTreeHU` hold 5 of the 39 real formulas.  Not restated
    yet (the glue waits for C's `RunOKG`, 2.b').
    EIGHTH PASS: Q's `HintSound` is derived from the table
    (`hintSound_of_tab`, [275]), so the restated `refMono` at
    `finishLUCH` carries `CodeAna` and `CallOk` instead.
M17. `halting` is FALSE of the current compiler (digest [265], section 3):
    the pass loop of `+analyze` does not end on `tools/hoon/takecycle.hoon`.
    `CgHalts`, `EvFrozen`, `FinPushes`, `Halts` are false.  A Hoon change
    (the user's decision) is needed before `Full` can be proved.  NINTH
    PASS: the author APPROVED the no-cull fix ([286] to [289]: cull only
    when stable; no measurable benchmark effect); track F applies it on its
    branch (new pill 793,550 bytes, sha256 03d6233e..., `pillswitch` note,
    model of the pass loop changed in place, then halting on the new loop).
    PENDING, not done: until it merges, M17 stands on integration.
    ELEVENTH PASS: FIXED.  Hoon commit dab8478 (the `endcull` hunk and
    three comments), merged 5bf349d at [300]; pill sha256 03d6233e...,
    793,550 bytes, names switched by `tools/pillswitch-dab8478.md`; arms
    whose Nock changed: the `$` of the pass loop, and five arms with
    unchanged source whose `?=` over hint tags is reordered (`+know`, arm
    14302 of `ana`, `+hinted`, `comp-run-shape`, `comp-run`).  Track F
    re-cut `Ana.passEnd` and re-proved `pass_stepW`, keeping `analyze_iff`,
    `ska_callgraph_iff`, `cg_run`, `skaPoke_sound`; the R / `EvFrozen` and
    `passOn_moves` routes are deleted.  `CgHalts` stays a hypothesis
    (section 3).
M18. `PrintId` (track I's loop theorems) rested on a misreading: `!@` takes
    its FIRST branch when the wing is MISSING (`desk/sys/hoon.hoon` line
    10132), so with `comp-verb` not defined `print-comp` is `same`
    (`print_comp.battery = [9 97710 [0 511]]`) and `PrintId` is provable
    like `cg_print` (1.4).  No entry of this ledger said the pill slogs;
    the misreading was in `Compiler/CompSccLoopSt.lean`'s comment and
    digest [256] (corrected in [269]).  CLOSED in the seventh pass:
    `printId_pill`, `csi_gate_loop_np`, `csi_gate_ranked_np` (track I).
M19. `inlAnnot` from `CodeOK` is FALSE (2.e): `Annot.direct` lacks the
    return of the formula part that `+inlined` drops.  Restated on
    `CodeOKS` / `AnnotS` (`Glue/InlineAnnot.lean`); the analysis must give
    `InvBS`.
M20 (eighth pass, track I [281]). `runLC` / `runLCM` do NOT cover SOFT
    calls (`CallEnv.sof`): 6 of the 65 dumped `%done` member compiles
    (`%swap`, `%fld`, `%rot3`) take the soft-call path, so `refMono` /
    `refNary` at `finishLUCM` / `finishLFC` are false on them until the
    model has soft calls (track I's running session), and the classes
    (`inFragM`, `inFragN`) must exclude or model them.  Owner I.
    FOURTEENTH PASS: track I's FIXED soft model `runLCS2` / `finishLFCS2`
    agrees with the Hoon (the old `runLCS` missed two callers of
    `+crash-need`, the `+mede` difference); classes with soft calls can now
    be stated on `runLCS2`.  Not yet a class of `ClassLeaves13`.

## 10. THE HYPOTHESES OF `full17`, one open leaf each (seventeenth pass; the reach narrowed to the issued pokes, track N, 2026-12-01)

`full17 Ar D hR hP hU hC hS hSo hK hH : Ska.Full` (`Glue/Assemble17.lean`), through `gap17 ..
: Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar)) (liftInv (enc flagsOf) (InvSMIR Ar libP
(refS D) I17))` and U's theorem `Assembly.cueLink`; `gap17_plainH` is the instance on `gap15`'s
classes with J's `HintClsBX` (`hK` from `ClassLeaves15 CSet libP HintClsBX`).  Axioms:
`propext`, `Classical.choice`, `Quot.sound`.  The text of this section before the narrowing is
in git at 3539a28c (and, before the soft reference, at 4a5287e7).

THE REFERENCE (G2, 2026-12-01, `Glue/RefSoft.lean`).  Track I found `CompLeaves16.scc` FALSE at
`refR D` (`tools/hoon/softopt.hoon`, cases `f6`, `q1`, `q5`: an SCC member that makes a soft call
gets the pessimistic `%csl` / `%jsp` in `nary.cache`; `refR`'s `callLR` crashes where `sof`
holds, so `refR` is `none` there).  `callee` was false with it (at `refN` of `ref0`, `none` at
such a member, for every caller of it).  `gap17` is now at `refS D`: `refR D` where it answers,
I's soft model `softR D` (`finishLFCS2` of `D.inl` under `snP long`) where it does not.  The
contract side keeps `ref0 D`'s code (no soft call: `inFrag`, `optPill` unchanged) with the needs
of `refS D` (`callee`, `inFrag` at `refN Ar (refS D)`); the soft bells are ONE record,
`SoftLeaves`.  `ONE ASSEMBLY`: `gap_of_leaves` over the reference (`gap16` at `refR D` by
`compHyp16`, `gap17` at `refS D` by `compHypS`).
KNOWN FALSE OF THE REAL COMPILER (since I7, 2026-12-01): `CompLeaves16.scc` at an SCC with a member
whose `+inlined` nomm holds a HINT (finding F3, `scc` below: every n-ary reference runs a model with no
hint case and is `none` there; a `~/` gate that calls a sibling arm has the arm's `%fast` hint in its
nomm; `tools/hoon/sccreal.py --pess-fast`, `Ska/SccLoopPessCheck.lean`).  (Until I6, 2026-12-01, `CompLeaves16.scc` and `callee` were,
at an SCC whose FINAL pass pessimizes (I5, `tools/hoon/pessfinal.py`: `r4-9`, one gate calling itself;
`member` on `%done` puts `(finish `need-pessimized)`, `+coerce-soft`, where `need-pessimized` is not
`need-new`; 5 of 349 members of `sccfall`'s corpus, and 8 of the 839 n-ary functions of `ream` of
hoon.hoon, `tools/hoon/pessreal.hoon`).  Repaired by the reference: `D.pes`, `softR D` ends at it
(`Comp.finPes`, the model `coerceSoftM` of `+coerce-soft`, `Ska/CoerceSoft.lean`, checked on the compiler
in `Ska/SccLoopPessCheck.lean`), `refS D` is `softR D` at a pessimized n-ary form, and its need there is
the pessimized one (`refS_pes_need`); ONE new leaf, `SoftLeaves.pess`; see `scc` below.)  (Until K11, 2026-12-01, `GateRest8All` was, at hinted
keys with a miss or a ring callee, through `GateRestH.calls` (`tools/hoon/hintcalls.hoon`); restated
to `GateRestH` OR `HintGateAt`; since K13 `GateRestH` is the hinted twin of `GateRest8`, no escape
clause, its fields on the nomm, the cache and the straight checked at all 206 hinted keys.)  (Until 2026-11-30 `PokeLeaves17.model` was, through
P's `BakeLinkAt`: the model's bake had the raw floor `less.c` where the pill, since 59ea2b06, has
the NORMAL floor `norm-sock less.c`, `desk/lib/nock-compilation.hoon` 1804, 1810.  Track Q
changed `bakeOf` in place to the normal floor, so `bakeGraph`, the route's `anaArmP` and
`BakeLinkAt` are the pill's bake; rerun on the pill's library: `bakehalt-same.hoon` all 219 runs
`%same`, one variant fewer than the `--unfix` copy from `%p3` on, `bakehalt-tie.hoon` 0 ties,
`sprestdump.hoon` 21 of 21.)  Truth risks otherwise as 10a (`OptRing` only on straights with
uniform rings).

THE "ring+soft" MODEL GAP IS CLOSED (I3 d895e143, on integration with I4's merge).  It was: at a
member that makes a soft call AND calls (with no key) a callee that has a ring in `call.cole`,
`callLS` crashed and `softEmit` gave `none` at `rin`, so `refS` was `none` while the compiler emits
`%csf` / `%jsf` / `%caf` (`tools/hoon/softring.hoon`, cases `ra`, `rb`, `rc`: such members exist).
The ring is now a parameter of the soft model: `callLS` emits `jumpOpR` / `callOpR` of
`env.ring b` and gives `+soft-new` `rin = env.ring b`; `softEmit` emits the ops of `rin.s`.  So
`softR D` (`finishLFCS2` at `D.env`, which holds the rings) answers at ring+soft members, and the
ring+soft exceptions below are gone.  What is left there is what is left at every soft member
(`scc` below: `RingEraseF` of `finishLFCS2` now covers ring ops in soft code), and the pill link of
the soft run at a ring (`callLS_soft_tail` / `callLS_soft_tailK` and K's `CompRunAtXTS (runLCS2 ..)`
ask `env.ring b = none`).
THE REFERENCE (G2, `Glue/RefSoft.lean`): `refS D`, K's ring model `refR D` where it answers, I's
soft model `softR D` where it does not (track I: `CompLeaves16.scc` is false at `refR D` at a
member that makes a soft call, `tools/hoon/softopt.hoon`).  THE ONE MODEL GAP left at `refS`:
the soft model has no ring, the ring model no soft call; "ring+soft" below names a member that
makes a soft call AND calls, with no memo key, a callee that has a ring in `call.cole`.  No test
has produced one.

THE POKES (track N, 2026-12-01).  `Reach.poke` of `core/Statement.lean` admits `Outer` ovums:
`[%full s f]`, `[%fast reset p]`.  The lemma side now speaks of the ISSUED pokes only
(`Ska.Issued`, `lemmas/Hot.lean`: `Outer`, or `[%dire bell flag]`, which only the interpreter
issues):
- `PokeReach` (`Compiler/EvalCall.lean`, the cores of `CorIn`): its step is an `Issued` poke.
- `PokeIs`, `Assembly.PokeModel`: the pill's poke is the model's on `Issued` ovums.
- `ReachI` (`Ska/Statements.lean`): the external steps are `full` and `fast`; `%dire` enters
  only inside `top` (`+eval-top`) and `mook` (`+eval-mook`), where the interpreter model issues it.
- `Assembly.InvKept`: `%fast` keeps the invariant (`%full` and `%dire` keep it by the contract).
- `PokeOther13` (`%dire`, `%fast`), `PokeDire` (was `PokeDireJets`): `Issued` ovums only.
- `JetsOvum` (was `HotOvum`): every `%jets` poke; the model-side keep lemmas (`ReachOn.kept`,
  `pokeS_invKept*`) are asked of every ovum that is not one, i.e. of `%full`, `%fast`, `%dire`.
So nothing is assumed of a `%jets` poke (of any shape) or of a noun that is no ovum.  A noun
that is no ovum (`[%fast reset p]` with `reset` no flag) crashes by the THEOREMS `ovumMold` /
`pokeValid`, used in `reach_model` and `reach9_of`.  `Ska.Hot` (a `%jets` that names a jet)
is still read by track P's older keep lemmas (`OtherKeeps3..9`, `otherKeeps9_of`,
`pokeReachGood*`, `JetsSettle9`, `JetsAtom9`, `NonJets9`, `PokeLinkHot*.lean`), which `full17`
does not use; an `Issued` poke is not `Hot` (`Ska.not_hot_of_issued`).
A `%dire` AT ANY BELL is still a step, and must be: `Reach.mook` runs `+eval-mook` on any noun,
and `+eval-rend` pokes `[%dire -.dat |]` with the head of a `%meaf` frame of that noun
(`desk/lib/nock-compilation.hoon` 10063), so the bell of an interpreter's `%dire` can be any
noun, not only a callee of compiled code.  That a `%dire` that returns is at a valid key of
`code` is, since P11 (2026-12-01), the THEOREM `direOnKeys` (below); at a valid key everything
is P's theorem `direPokeAt`.
With no `%jets` poke, `jets-hot` is `~` at every reached state (`PGood9.hot`, kept by all three
kinds), and `jets.long-ska` changes only by `%full` (`+ska-poke`) and `%fast`; `%dire` keeps
`long-ska` whole (`direPokeAt`).  `PokeStateR.jets` (`jets16_of`) and the route's `jetsPoke`
now serve no step; they are derived or choices, not leaves, and are left in place.

KNOWN FALSE OF THE REAL COMPILER: only at ring+soft (`CompLeaves16.scc`, `callee`,
`UnaryLeaves17.cache`, `SoftLeaves.jets`), by the model, at an input no test has produced.
KNOWN FALSE AS STATED AND REPAIRED HERE: `DireLeaves.naryHit` asked the class of the `nary`
straights at every `PGood6` state with `jets-hot = ~`; `PGood` has no clause on that class, so a
`PGood6` state with another straight at a `nary` key refuted it.  Since P11 it is a clause of
the invariant (`PGood.inCls : CacheIn`, both caches), so no field.

THE HYPOTHESES (record, field, owner, status).

`CompLeaves16 Ar D FM FN I17 (Rd17 Ar) true` (at `refR D`, the contract side at `ref0 D`):
- `unaryAt` (K, I): `UnaryAtR Ar (refR D) true`, by `unaryAtR_of` from `UnaryOutR Ar true` (K:
  `unaryOutR_of_gate8`, `Glue/UnaryGate8.lean`, from `GateRest8All flagsOf OptTotal` (K: ONE
  record over both halves where `jets-hot = ~`, since K10: `GateRest8` at a hint-free key,
  `GateRestH` at a hinted one, `UnaryOutH` by `unaryOutH_of_gateH`) and `FlagsLoob flagsOf` at
  `PGood6` (P)),
  `UnaryEnvIsR D true` (K, I), `UnaryCacheOKR Ar (refR D) true` (I, K), `OptRing` (H).
  **`UnaryOutR Ar true` is FALSE as stated (K2, 2026-11-30)**: every `~+` with a constant hint
  leaves a hint-free key whose nomm holds a memo-keyed direct call, `+compile-unary` emits
  `%cam` / `%csm` there (`tools/hoon/dirokdump.hoon`).  Since K3 (2026-11-30) the ring models
  `callDMR` / `callLR`, and since K5 the plain `callDM` / `callL` / `callLS`, have the memo-key case
  (checked, `Ska/CompMemoCheck.lean`): `ring.eraseU` / `eraseF` (`RingEraseU` / `RingEraseF`) are no
  longer refuted at memo-keyed nomms (all 10 memo roots pass; in general still to prove).  Since K6
  the pill link of the memo-key branch of `+run` is proved (`comp_run_n2_directNTTG` /
  `comp_run_n2_directXTTG` at any key, `Compiler/CompRunDirectRing{,N,M}.lean`).  Since K7 the
  contract classes admit it: `CallOk*` / `CallNounM*` take the key, `DirOk n memo` holds the memo
  call at `memo = &`, the class inductions hold at every `memo` (`partRT_n2_key` /
  `partRTN_n2_key`, `Compiler/CompRunKeyPlain.lean`).  Since K8 (2026-12-01) the flag is gone:
  `DirOk` holds the memo call, its users build `CallOkT` at any key (`callOkT_of_E`; a cell key
  reads only `sure.cache`, `tools/hoon/memomiss.hoon`), `GateRest8All` is at hint-free keys and
  `UnaryOutH` at hinted keys.  Open: the SCC member compile at a memo key (`DirCallsP`).
  Since K9 (2026-12-01, `tools/hoon/memoscc.hoon`): `GateRest8.callees` asks `AnyCalleeH` only of
  `keyBells` (callees called at a key that is not a cell: a callee called only at a cell key is
  not compiled, no `nary` / `sure` entry, though its SCC is in `sccs.cache`); `table` is not
  refuted at a callee SCC whose member has a memo-keyed call (the compiler compiles it whole,
  `%cam` / `%csm`): its strict branch is false there (`DirCallsP` asks key `~`), its soft branch
  (`MemRunS`'s `DirOk` case, `DirCallsTN` keyed) admits it, unproved at a key (track I).
  `HintOk` holds the memo call; `HintOkC` / `HintOkM` not yet (the hinted direct call
  `CompRunHintDir.lean` is keyless).
  Since K10 (2026-12-01): the ring link of `%2` is generic in the run (`CaseDMR`, `PartRTR .. R`),
  so `HintOkC` / `HintOkM` hold the memo-keyed call (`partH_n2_key` at `R = runLCH`); the gate of
  `+compile-unary` is proved once over the run link (`cu_gate_dirTG` -> `finishLUR R`), the hinted
  gate `cu_gate_hintM` (-> `finishLUCH`); `UnaryOutH` is PROVED from `GateRestH` (in
  `GateRest8All`).  `GateRestH` is NOT checked on the real compiler.  Its `calls` reads each direct
  callee's need and sure at the cache after `+compile-scc-in` (the hinted class is not threaded);
  `+compile-unary` runs `+compile-scc-in` first (the n-ary forms of the SCC, whose runs compile the
  callees, `desk/lib/nock-compilation.hoon` 3402-3420), so this may hold, except where the mono run
  calls a callee the n-ary run did not compile; it is false where a callee has a ring (`calls` asks
  the `call.cole` entry `~`).  Its `uniform` (`RingUniform` of `finishLUCH env.noRing`) is unproved.
  Since K11 (2026-12-01, `tools/hoon/hintcalls.hoon`): `GateRestH.calls` is FALSE at a reached
  state at 8 of 206 hinted keys: a MISS (a direct callee that `+inlined` put into the n-ary form,
  e.g. `[%full 5 [11 %bout [7 [[1 A] [0 1]] [9 2 [0 1]]]]]` with `A` a non-recursive arm calling a
  loop: `+compile-scc-in` does not compile `A`, the mono run does) and a RING (an arm of a
  `%fast`-registered core called directly under a hint).  `GateRestAt` at a hinted key is now
  `GateRestH` OR `HintGateAt` (the hinted gate itself at that key, OPEN: asked at the miss and ring
  keys); the rest of `unaryOutH_of_gateH` is unchanged.
  Since K12 (2026-12-01): `HintGateAt` is CHECKED TRUE on the real compiler at all 206 hinted keys
  (`hintcalls.hoon` `%gate`: the real straight erased of rings is `+compile-unary`'s at `call.cole ~`
  and the cache the real run left, where `calls` holds; one ring per callee).  The hint cases of the
  hinted run are threaded in place (`partH_n11s*`, `partH_n11d*`, `partH_n12`, `partH_mean`,
  `partH_n2_key` over `PartRTR .. runLCH`, any `Y`); open for the miss keys: the threaded structural
  cases against `runLCH` (the H tower of `runhintr.py` copies the non-threaded `CompRunR*`), the
  threaded class induction, gate and record; for the ring keys: a hinted run whose `%2` is `callDMR`.
  Since K13 (2026-12-01): **`HintGateAt` is GONE, the hinted gate is proved at every key.**  The H
  tower is threaded in place (`runhintr.py` copies the threaded `CompRunT*`), against the hinted
  run through rings `runLCHR` (`Ska/CompRingRunH.lean`, by `runlch.py`; `runLCH` is its no-ring
  instance, `runLCHR_noRing`); the classes are threaded over `CallOkTG` (`comp_run_hintM` at any
  `Y`); `cu_gate_hintM`, `hintCallsM_of_E`, `cu_gate_hint_sccDS` (`Compiler/CompUnaryHint.lean`);
  `GateRestAt` at a hinted key is ONE record, `GateRestH`, the hinted twin of `GateRest8`:
  - `csi`, `agree`, `rest`, `dec`, `top`, `ana`, `table`: as `GateRest8` (I, P, A): believed;
  - `hint` (`HintOkM`: no `%10` at axis 0), `means` (the trap of a constant `%mean` has a code
    entry), `callees` (`AnyCalleeH` of `hintKeyBells`): checked true on the compiler at all 206
    hinted keys (`hintcalls.hoon` `%rec`; `callees` up to `D` and the need, which are `table`'s);
  - `erase` (`RingRel (finishLUR (runLCHR env ..)) (finishLUCH env.noRing ..)`, the hinted
    `RingEraseU`) and `uniform` (both straights `RingUniform`): checked true on the compiler at all
    206 keys (`%erase`, `%uniform`: the real straight, which is the run through rings by the proved
    gate, erased of its ring ops is the run at `call.cole ~`); as theorems they are the hinted twins
    of `RingLeaves.eraseU` / `uniR` / `uni0` (`RunSim` between `runLCHR env` and `runLCH
    env.noRing`, track R): unproved.
    SINCE TRACK R2 (2026-12-01) BOTH ARE THEOREMS (`Comp.ringsH keysCongr_treap`, `Ska/CompRingHint.lean`)
    and are no longer fields of `GateRestH`.
  `unaryOutH_of_gateH` is proved from the record (it takes `FlagsLoob` as `unaryOut_of_gate8` does).
- `direGood` (P): `DireGood6 Ar`.
  `callDMR` / `callLR` have the memo-key case (checked, `Ska/CompMemoCheck.lean`); open: its pill
  link, then `DirOk` widens in place.  The plain `callDM` / `callL` have none, so `ring.eraseU` /
  `eraseF` (`RingEraseU`) are FALSE at memo-keyed nomms until they get it.
- `direGood`: GONE (P8, 2026-12-01): `DireGood6 Ar` is `direGood6_route hR` (`Glue/PokeOtherFast.lean`),
  `direGood6_of` of the route's `+scc-of` and `direKey_of` of its `+compile-unary` (`compileUnaryP_key`,
  `Compiler/CompUnaryMiss.lean`: the gate crashes at a bell not in `code`; checked `tools/hoon/direkey.hoon`).
- `scc` (I): `+compile-scc` gives `refR`'s n-ary forms up to rings and keeps `CacheOKR`, at `I17`.
- `answers` (I + no owner): the compile returns where it runs, at `Rd17`.
- `inFrag` (C, J, K, A): `InFragOnH CSet Ar libP (noRingD D) snP FM FN Tr14`.
- `optPill` (P): the pill's `+optimize` on `ref0`'s forms.
- `inlPill` (no owner): `+inlined` is `inlinedM`.
- `callee` (I, J): `CalleeNeeds (D.env ..) (refN Ar (ref0 D) ..)`.
- `ring` (K): `RingLeaves CSet libP D snP Tr14` (`eraseU`, `eraseF`, `uniR`, `uni0`); since track R (2026-12-01) the
  simulation is proved (`Ska/CompRingSim.lean`: `runLCMR_sim`, `runLCMR_rings`, `preStraightU`, `preStraightF`),
  and `eraseU` / `eraseF` ask ONE statement, `StraightErase (TreapMap mugF)` (`+to-straight` commutes with the
  erasure of the rings; `ringEraseU_of_straight`, `ringEraseF_of_straight`); `uniR` / `uni0` ask that
  `+to-straight` keeps `BlobOk` and, at hinted nomms, the simulation over `runLCH`.
  GONE (track R2, 2026-12-01): `RingLeaves CSet libP D snP Tr14` is the THEOREM `ringLeaves`
  (`Glue/RingLeavesR.lean`, at any `D`), and the field `ring` left `CompLeaves16`.  How each field is
  discharged: `eraseU` = `Comp.ringsU keysCongr_treap env nm` (first part); `eraseF` = `Comp.ringsF
  keysCongr_treap env nm ord cape bake` (first part); `uniR` = the second parts of `ringsU` (hint-free
  `m = &`) and `ringsF` (`m = |`), and the third part of `Comp.ringsH keysCongr_treap env snd nm` (hinted
  `m = &`: `finishLUCH env.noRing`); `uni0` = the third parts of `ringsH` (`m = &`) and `ringsF` (`m = |`).
  `GateRestH.erase` = `ringsH` first part, `GateRestH.uniform` = `ringsH` second and third parts: both
  fields REMOVED from the record (`UnaryGate8.lean`).  All rest on ONE fact of the map, `keysCongr_treap`
  (`Compiler/TreapRing.lean`): two treaps with the same key set list their keys in the same order
  (`TreapMap.rap_keys_congr`, at any `mug`: no exception at equal mugs), so `+to-straight`'s folds number
  the registers alike on block maps equal up to rings (`toStraightF_rel`, `Ska/CompRingStraight.lean`).
  THE SOFT MODEL UP TO RINGS is proved too (`Ska/CompRingSoft.lean`): `Comp.ringsS` (`RingsRel env.rings
  none` of `finishLFCS2 env snd tapS` and `finishLFCS2 env.noRing snd tapS`, under `KeysCongr` and `TapMap
  tapS`), on the pill's maps `softR_rings` / `softR_uniform` (`Glue/RingSoftR.lean`): `softR D` and `softR
  (noRingD D)` agree up to rings, each with the rings of its environment.  This is the "soft model's
  `RingEraseF`" that `SoftLeaves.jets` names below; it is NOT yet used there (that leaf also needs
  `RingBlindD`, G's, on a concrete `D`).
- `optRing` (H): `OptRing Ar`.
`hR : Route14 Ar env jet fold frozen bakeFuel` (P, CHOICES): the route's arms are P's models
(`regOfP`, `jetsOfP`, `newOfP`, `anaFuel`, `bakeFuel`, `sccOf = sccOfP`, `compileUnary =
compileUnaryP flagsOf`, `jetsPoke = jetsPokeP flagsOf`, `fastPoke = fastPokeP`, ...).  Believed
true (each a link of P's).
`hR : Route14 Ar env jet fold frozen bakeFuel` (P, CHOICES): the arms of `Ar` are P's models
(`he`, `threshold`, `softSpot`, `registerFast`, `skaPoke`, `jetRoot`, `optimize`, `sccOf`,
`compileUnary`, `jetsPoke`, `fastPoke`, `compileScc`).  Each is an equation that defines an arm
of `Ar`; believed true (each a link of P's).  `jetsPoke` now serves no step.

`hP : PokeParts17 Ar` (P, D, K), on the issued pokes only; since P12 (2026-12-01) every field
is asked where the assembly uses it (a reached state, or `UnaryRun Ar`: a reached state, or the
state of a `%full` after `+ska-poke` from one, after `+scc-of`; `Glue/Assemble16.lean`):
- `spRest` (P; since P13, 2026-12-01): `∃ env jet fold frozen bf, Route14 Ar env jet fold frozen bf ∧
  SpLeavesReach env jet fold frozen bf` (at the instance the route is `route17`: `jetP`, `fold = &`,
  `frozen = |`, `bakeFuel`; the existential is there because this leaf alone reads `jet`, `fold`, `frozen`,
  `bf`).  `SpLeavesReach` (`Glue/PokeDireReach.lean`) is, at a reached `PGood9` state, for the analysis'
  `gr`, `r` and `E := spE jet fold frozen st root r` (`SpLeavesAt8`):
  - `BakeLinkAt .. E (bf E)`: `nock (srS3 ..) srBake = (bakeGraph E (bf E)).map [baked vars']`.  OPEN,
    NOTHING OF `+bake-graph` IS LINKED (P13 did not get to it).  The cores, by Hoon path
    (`tools/pillarms/armtab.json`; none is in `cited.json` yet, and there is no generator): `s8/bake-graph`
    (the gate), `s8/bake-graph/$/^0` (`pick`, with its `rep:in` gate `^0/$/^0`: two `huge:so`), `^1` (`idc`),
    `^2` (the `|-` of the worklist) with five inner cores `^2/$/^0` .. `^2/$/^4` (the print trap, `res`, the
    gate of the final `rep:by`, the two `roll` gates; which is which is not yet read off the Nock), `s8/know`
    (`$`, `$/^0`, `$/^0/$/^0`), `s8/norm-sock`, `s8/uni-sock`, `s10/so/huge` (linked: `so_huge_gate`,
    `Compiler/Lib.lean`), `s10/so/purr`.  The model is `Bake.bakeGraph` (`Ska/BakeGraph.lean`: `pick`,
    `pickGate`, `newStep`, `touchStep`, `bakeStep`, `bakeLoop` with fuel, `finalStep`).  Order for the next
    agent: `pickGate` against `^0/$/^0` (25 cells without the shared nouns), `pick` (`get:ju`, `rep:in`;
    `rep_gateP` of `Compiler/PokeLinkTailJets.lean` is the `rep:by` run over `repO`), `+know` (the large
    one), then the two rolls, one step of the worklist, the loop by induction on the model's fuel, the final
    pass.  The equation also says the model ends within `bf E` where the pill ends (`BakeEnds`, LEDGER 3.3).
    Checked on the pill's library: `bakehalt-same.hoon`, `sprestdump.hoon`.
  - `SrEndAt` (where the poke's regs are `RegsOK` and `new` is a list of `[p s *]`): `srEnd` (`+flop`,
    `+ska-cole-update` on the keys of `new-code`) gives `jetsOfP` and `newOfP`.  OPEN; `srEndAt_of`
    (`Compiler/PokeLinkColeUpd.lean`) reduces it to the gate fact of `+cole-match` and a fact of the model.
  - `regs : AnaRegsGood env`: the model of the analysis keeps `RegsOK` and `NewOK` of the regs.  OPEN, a fact
    of the model alone: F's `allRG` (`Ska/RegsKeep.lean`) gives it from `FastKeep env (RegsOK ∧ NewOK)`,
    which needs `+register-fast` to keep `RegsOK` (`registerTemplateP_regsOK` is there, the summary of the
    run as in `regFast_keeps` is not).
  `SpRestReach Ar` (the field until P13: `SpRestAt` at the reached states) is the THEOREM
  `spRestReach_of_leaves` (`spRestAt_of_leaves` with the proved `newCodeLinkAt`, `loopLinkAt_good6`,
  `tailLinkAt_of`, `spLeavesAt7_of_8At`; the `env` of `SpRestReach` is the route's, an `Env` being its four
  fields).  THE PILL'S `%full` IS THE MODEL'S on every `CorIn` core is the THEOREM `pokeFull_of`.
- `dire : DireParts Ar`:
  - `unaryKeeps` (D): `UnaryKeeps Ar OptTotal (UnaryRun Ar)`, `+compile-unary` gives a straight
    of the class and keeps the class of both caches (`CacheIn`; the `mono` half is the
    invariant's, the cache's `mono` is the state's).  Believed true; pill half (`+optimize`
    returns) checked, also at planted caches (`tools/hoon/plantcache.hoon`); open.
  - `restKeys` (K): `UnaryRestKeys6 flagsOf OptTotal (UnaryRun Ar)`: `RestKeys` of the cache
    `+compile-unary` returns at a key (every key of `sure.cache` is a bell, every entry of
    `inl.cache` is a key of the table with a nomm value, every key of `nary.cache` is a key of
    the table).  Believed true; checked (`%mkey`, `%nkey` of `direoff.hoon`, `%keys` of
    `plantcache.hoon`); open.  SINCE P13 (2026-12-01) `RestKeys` HAS TWO CLAUSES (every key of
    `sure.cache` is a bell; every entry of `inl.cache` is a nomm at a key of the table): the third,
    "every key of `nary.cache` is a key of the table", is the theorem `naryKeys_of_closed`
    (`Compiler/CompMonoLinkTop6.lean`) from the gate's `RK` and the state's `SccsIs`.  The two left are
    ONE rest predicate, `KeysR code` at the rest of the returned cache (`restKeys_iff`), which the
    state's cache has (`keysR_of_good`) and which the only two writes of these maps keep: the member
    gate's `=.  sure.cache  (~(put by sure.cache) b sur)` (Hoon 3550) at a member of an SCC of
    `sccs.cache`, a bell (`keysR_put_sure`), and `+inlined`'s `cache(inl (~(put by inl.cache) b new))`
    (Hoon 3325, called at the member, 3492, and at inlined callees, 3350) of a nomm at a bell where
    `(~(got by code.long-ska) b)` returned (`keysR_put_inl`).  WHAT THE SCC FILES MUST EXPORT (track
    I / K; P13 did not edit them): (i) the rest predicate `R` of `QK`, `CalleeCompiledP`, `SccLoopAt`
    is `RK SC0 inl` everywhere, and the member gates ask `R` to be BLIND to `sure.cache` (`hRR` of
    `memGate_done_real`, `mem_done_step`, `Compiler/CompSccLoopMemStep.lean`; the same hypothesis,
    word for word, in `CompSccLoopSweepStep`, `CompSccLoopSoftMemDone{,2}`, `CompSccLoopStrGen`):
    weaken `hRR` to "kept by `putF mugF b v` into `sure.cache` at a member `b`
    of `S`" (`rKP_sure` gives it for `RKP`, `keysR_put_sure` for `KeysR`: the members of `S` are
    bells, `hbell`); (ii) carry `RK SC0 inl ∧ KeysR code` through `calleeCompiled_one`,
    `calleeCompiled_oneK`, `calleeCompiled_scc[A]` (where they re-prove `RInl` across `+inlined`, `keysR_put_inl` is
    the extra step; `KeysR` ignores `nary`, `mono`, `sccs`: `keysR_congr`) and out
    of `cu_gate_dir_sccDS`, `cu_gate_hint_sccDS`; (iii) the field `rest` of `GateRest8` /
    `GateRestH` (the cache after `+compile-scc-in`) then reads `RK .. ∧ KeysR code`.  With (i) to
    (iii) `restKeys` is `restKeys_iff` at the gate's output, and `naryKeys` the same at
    `naryMiss_of_gate`'s cache: both leaves go.
  - `leaves : DireLeaves Ar OptTotal (UnaryRun Ar)`, on a `+compile-scc` that returns at the SCC
    of a key (`jets-hot = ~`): `naryCls` (D: the key's straight in the map it returns and every
    straight of the `nary` cache it returns are `OptTotal`), `naryKeys` (K: `RestKeys` of the
    cache it returns, the same statement as `restKeys` at the other gate).  Believed true;
    checked as above; open.
  THE GAP OF `unaryKeeps` / `naryCls` (P13, 2026-12-01), ONE STATEMENT, NOT PROVED: `OptTotalRing`
  (`Glue/PokeDireReach.lean`): `RingUniform s → RingUniform s' → RingSameN s s' → OptTotal s' →
  OptTotal s`.  `+optimize` is proved total (`optTotal_of_inv`: `StInv`, `DInvR`, `ReadsIn`) only on
  raw RING-FREE forms: `FragX` outright, the assembly's classes as the leaves
  `ClassLeavesH.totalMono` / `totalNary`.  The compile gives the key's straight WITH rings
  (`finishLUCMR env nm`, or `RingSameN` to `finishLUCH env.noRing ..`: `unaryOut_of_rest`), and ties
  the `nary` entries it adds to the reference only by `SameO` (of the optimized forms,
  `UnaryCacheOKR`), which does not carry totality.  So the two leaves would follow from
  `OptTotalRing` (owner H, the sibling of the leaf `OptRing`), the raw tie `CacheOKRaw` for the added
  `nary` entries (I / K), and the class membership `inFrag` at the `UnaryRun` tables; this derivation
  is NOT written.  First blocker: no theorem moves the pill's `+optimize` across `RingSame`.  The
  `mono` half of `unaryKeeps` cannot be dropped the way `restKeys` lost its `mono` clause:
  `UnaryKeeps` is asked at `PGood` and any `sc`, and the gate's record needs `PGood6`, a key and
  `jets-hot = ~`, which at a `UnaryRun` state come from `reach9_of`, which uses `unaryKeeps`.
  THEOREMS since P12 (2026-12-01), no longer fields: `full` (`pokeFull_of`, above);
  `cacheKeeps : UnaryCacheKeeps6` and `sccsIs : UnarySccsIs6` (`unaryCacheKeeps_of_gate8`,
  `unarySccsIs_of_gate8`, `Glue/PokeDireReach.lean`: K's record gives `AgreeE`, `RK`, `CacheDec`
  of the cache `+compile-unary` returns at both kinds of key, `unaryCache_of_gate8`);
  `keysValid : SkaKeysValid` (`skaKeysValid`, `Compiler/PokeLinkHot.lean`; `KeysValid` and
  `MemoCells` are clauses of `PGood9`: `skaPokeB_keys`, `Ska/PokeBake.lean`, and
  `skaPoke_cells`, `Ska/IdentCell.lean`).
  TRUTH AT UNREACHED STATES (P12): until P12 the compile leaves were asked at every `PGood` /
  `PGood6` state, where `nary.cache`, `sure.cache`, `inl.cache` are constrained in their keys
  only.  The compile reads them in three ways: the callee's need (`need` of its `nary`
  straight), a Boolean of `+need-soft` on its `sure` entry, and the nomm of `inl.cache` (ANY
  nomm at a key, for the invariant).  `tools/hoon/plantcache.hoon` (12 keys, 96 planted caches,
  both gates): no plant refutes `+optimize` returning, the keys or `sccs`; the model half of
  `OptTotal` (the pill's `+optimize` is `optimizeF`) cannot be run in Hoon, so "true at every
  `PGood6` state" is UNKNOWN for `unaryKeeps` / `naryCls` and believed for the keys; they are
  asked at `UnaryRun` now.
  THEOREMS since P11 (2026-12-01): `fullKeeps` (`fullStep9`), `onKeys : DireOnKeys`
  (`direOnKeys`), `leaves.naryHit` (`PGood.inCls`), `leaves.imageH` (`imagesAt`),
  `leaves.naryMiss` (`naryMiss_of_gate`).
  GONE: `direJets` (`PokeDireJets`), `JetsSettle9`, `JetsAtom9`, `NonJets9` (inside `reach`).

`ClassLeavesH CSet libP FM FN` (C, D, G, H, J); in `gap17_plainH` it is `ClassLeaves15 CSet libP
HintClsBX`: `totalPlainM`, `totalPlainN`, `totalPlainDM` (H), `kdm` (D), `guard` (G, `SDWEndC`),
`hint : HintLeaves CSet libP HintClsBX` (`optIn` D, `entry` G / D, `total` H), and since
2026-11-30 (C) `frag0 : HintLeaves CSet libP (fun _ _ => Frag0B)` (the same three facts on C's
`Frag0B`, `Frag0` (with `%4` since C4, `%3` since C5, `%5` since C6, `[0 1]` since C8, a `%6` on its `%done` spine since C9: `cm2_done_n6`; since C10 the `%6` relation is one over `%done` and `%pick`; since C11 a `%6` whose test is a `PickFrag` (a `%6` of `%6`s, or a `[7 p q]` with `p` of `ConsFrag` around one) is in `Frag0`: `closed0_n6` from `doneGS_pickFrag` and `tagSG_pickFrag`; since C12 a test may be a `%4`, `%3`, `%5` of any `Frag0` nomm (a test is a `Frag0` nomm of the shape `PickFrag`), and one induction `frag0_all` gives `NextGC0`, `DoneGS` at `%done` and at `%pick` (with the tag clause)), now a member of `FM15` with raw contract
`rawMonoH_frag0B`, no premise; since C13 `Frag0` is ONE class (no `PickFrag`, no `n6g`): a leaf is any hint-free, call-free nomm without `%6` (`[0 0]`, `%10` included; `nextGC0_leaf`, `doneGS_leaf`), the cons under `%pick` is in (`cm2_pick_cons`), and `[7 p q]` takes any `p` when `q` holds no `%6` (`NextG7`); OUTSIDE still: `[7 p q]` with a `%6` in `q` and `p` not of `ConsFrag` (phase F), a `%10` holding a `%6`, an atom formula as a direct part of a non-leaf constructor, and a `%7` nomm holding a `%6` whose formula is `[8 b c]`, `[9 a c]` or an inlined `[2 b c]`: `Frag0.n7` has the formula `[7 b c]` only).
  SINCE C14 (2026-12-01): `Frag0B` is a class of the NOMM alone, `nm.pure = true ∧ Comp.shapeOK nm = true`
  (`GlueConsFragC.lean`): `Comp.Frag0 lib P f nm` is on the subjects of `P` and reads the formula through `+mink`
  only, and `Comp.frag0_of_annot` (`CompGenAnnot0.lean`) gives it from the annotation that `RawMonoH` hands, with
  ANY annotated formula (`[8 b c]`, `[9 a c]`, an inlined `[2 b c]`, a constant `%6` test, `%memo`, folded
  literals, atom formulas); `Comp.frag0_iff`: for an annotated nomm, `Frag0` iff `pure` and `shapeOK`.  So
  `inFrag`'s whole-subject half is asked only of the nomms that are not `pure` and `shapeOK`
  (`inFragOnH_of_rest`, `Glue/InFragPure.lean`).  `shapeOK` fails on: a `[7 p q]` whose `q` holds a `%6` and
  whose `p` holds a `%3`, `%4`, `%5`, `%6` or `%10` (phase F, `NextGXU`), and a `%10` that holds a `%6`.
  The leaf `frag0 : HintLeaves .. Frag0B` (D, G, H) is now on this wider class.
  SINCE C15 (2026-12-01): a `%10` that holds a `%6` is in `Frag0` (`Frag0.n10` structural, `closed0_n10`,
  `doneGS_of_simple`: `+into` of a sure goal is the third way of `ConsHow`, the product of a binary nomm the
  parameter `K` of `MinkCC` / `ConsSemPre`).  `shapeOK` has ONE clause left, so `inFrag`'s whole-subject half and
  the leaf `frag0` are asked, among hint-free call-free nomms, exactly of those that contain a `[7 p q]`
  (formula `[7 b c]`, `[8 b c]`, `[9 a c]` or an inlined `[2 b c]`) whose `q` holds a `%6` and whose `p` holds
  a `%3`, `%4`, `%5`, `%6` or `%10` (phase F, not started: its blockers are README Gaps 12 item 12 (t)).
  SINCE C16 (2026-12-01): the class is UNCHANGED (`shapeOK` still has its one clause).  Done: `sem` assumes
  `AgreeGA` (blocker 1; `SemG`, `SemGW`, `SemGD`, `SemGDB` in place), and phase F was run on the real compiler
  (`tools/hoon/fragf.hoon`, 13,608 cases, all same).  The statement of blocker 2 is read off the compiler
  (`tools/hoon/fragfdump.py`, 4,176 fresh lazy labels): the fills of a run's fresh lazy block read registers
  made after the run, the run's result's SURE registers, and registers made BEFORE the run that are not its
  goal's (a cons's head register in its tail's block), so `sem`'s premise on `ned` gets three disjuncts
  (README Gaps 12 item 12 (u)).  NEW BLOCKER: `GrowU` (`JumpsU`, the rank `upRk` of the top) is false of the
  whole run of a `[7 p q]` whose `p`'s `+fork` re-points a lazy block of `q` (44 of 576 compiles; three `#guard`s
  in `CompGenClassCheckX.lean`), so `RunOKGD.grow` and `ClosedXN7` are false as stated there and the top needs
  another measure.
  SINCE C17 (2026-12-01): the class is UNCHANGED (`shapeOK` still has its one clause).  The new blocker of C16
  is removed: the measure is `Ranked` (the blocks go down in SOME rank, every jump below `bo`), carried by
  `GrowR` (`GrowU` with `Ranked` kept in place of `JumpsU`) in `RunOKGD`, `TopSG`, `NextGC`, `NextGCS`,
  `NextGC0`, `NextG7`, and by `JNewG` beside `GrowG`; checked on the real compiler first (8,024 runs of 576
  compiles, 0 failures) and on the model (`#guard`s); `GrowR.transG` is the frame of a whole `[7 p q]` of
  phase F, `ranked_insert` the tool for `+fork`.  Still open: `sem`'s three-disjunct premise on `ned`, `p` at
  any `x`, `FrontRG` of the fork, `+collapse-lazy-atom` per label, the cons with re-pointing parts, `+into`
  over trees (README Gaps 12 item 12 (v)).

`HaltLeaves16 Ar D I17` (since 2026-11-30, F5: `CgHalts` is DERIVED in `gap_of_leaves` by
`cgHalts_of_rg` at `JG := RegsGood ∘ regOfP`; `CgHalts`, `AnaHalts`, `AnaEndsN` take the jets
predicate `JG`, asked at the states of the invariant):
- `kruskal`: NO LONGER A HYPOTHESIS (2026-12-01): `kruskalBT : KruskalBT` is proved, `lemmas/Ska/KruskalBT.lean` (track W, Nash-Williams' minimal bad sequence, Lean core only); the field is gone from `HaltLeaves16`.
- `fast`: NO LONGER A HYPOTHESIS (F9, 2026-12-01): `regFastRet : RegFastRet RegsGood` is proved
  (`Compiler/RegisterFastHalts.lean`: `+index-arms` and `+register-template` return, `idxTrap_ret`,
  `rtBat_ret`; `huge:so` and `darn:so` answer, `hugeMk_some`, `darn_child`; the loops, `rfL1_ret`,
  `rfL2_ret`); the field is gone from `HaltLeaves16`, which now asks `root` only.  History:
  `RegFastRet RegsGood` (the pill's `+register-fast` returns on tidy socks at
  `RegsGood`).  That it KEEPS `RegsGood` is PROVED since 2026-11-30 (F6, `regFast_keeps`,
  `Compiler/RegisterFastOK.lean`, from the field below and P's `normTidy`), and `RegFastOK
  RegsGood` is `regFastOK_of` (`fastOK_pill` with `Route14.registerFast`).
  "Returns" is still a field (F7, 2026-12-01): no tidy input crashes the gate
  (`tools/hoon/fastret.hoon`, 132 adversarial runs at `RegsGood` registrations), the gate is
  cut (`tools/gen/rfcut.py`, `Compiler/RegisterFastCut.lean`), and `+safe`, `+fast-parent`
  and `((sane %tas) b)` return (`sf_run`, `fp_run`, `sane_tas`, `Compiler/RegisterFastRet.lean`);
  since F8 (2026-12-01) also the label (`rfLabel_run`, `scot_ud`), every call of the gate on
  its subject in `ana` (`rfAllClue_run` .. `rfDarn_run`, `rfPast_run`, `rfSocks_run`) and the
  normalize trap of `+register-template` (`rtNormBat_ret`, `rtNorm_ret`); open: `+index-arms`
  returns (P's cut `idxArm`/`idxBat`/`idxTrap`, on integration) and the tail of
  `+register-template`, the template of the sock loop not `%void`, the two loops, the gate's run.
- `idxSets` (P, new 2026-11-30): `IdxSets`, `+index-arms` keeps `arms` a jug of sets.
- `regs`: GONE from the record (F6, 2026-11-30): at `I17` it is P's `PGood7.regsOK` (`RegsOK
  (regOfP st.jets)`, on the pill of the non-empty `%fast` path) through `regsGood_of_ok`;
  `gap_of_leaves` takes it as `hJ`, which `gap16` still asks.
- `root` (no owner): `RootAnswersOnR Ar libP (refR D) I17`.
`hU : UnaryLeaves17 Ar D` (since G2; `UnaryAtR Ar (refS D) true` by `unaryAtS_of`: `unaryAtR_of`
with K's `unaryOutR_of_gate8`, the ONE place K's gate enters `gap17`):
- `gate8` (K): `GateRest8All flagsOf OptTotal` (`+compile-unary` at hint-free keys is the ring
  model).  Believed true; open.  At a callee SCC whose member has a memo-keyed call only its
  soft branch can hold (K9, `tools/hoon/memoscc.hoon`).  After K's merge it covers both halves:
  its hinted half `GateRestH` (`calls`, `uniform`) is UNKNOWN (not yet checked; K testing).
`hU : UnaryLeaves17 Ar D` (`UnaryAtR Ar (refS D) true` by `unaryAtS_of`; `gate8` and `flags`
also feed `direPokeAt`):
- `gate8` (K): `GateRest8All flagsOf OptTotal`: `GateRest8` at a hint-free key, `GateRestH` OR
  `HintGateAt` at a hinted one.  Believed true (K12: `HintGateAt` checked at all 206 hinted
  keys, `tools/hoon/hintcalls.hoon`); open.  At a callee SCC whose member has a memo-keyed call
  only the soft branch of `table` can hold (K9, `tools/hoon/memoscc.hoon`).
- `flags` (P): `FlagsLoob flagsOf` at `PGood6` states.  Believed true (`flagsLoob_flagsOf` from
  `FlagSol`, not wired).
- `env` (K, I; G picks `D`): `UnaryEnvIsR Ar D` (RESTATED, G4, 2026-12-01, `Assemble17.lean`):
  where the pokes run `+compile-unary` (`UnaryRun`), an environment at which K's record
  `GateRestAt` holds compiles the key's nomm as `D.env` does.  Until G4 it had no premise on
  `need`, `sure`, `sof` and was UNSATISFIABLE (see THE INSTANCE below).  Believed true for a `D`
  that is the loop's fixed point; checked, `tools/hoon/unaryenv.hoon` `%run`.
- `cache` (I, K): `UnaryCacheOKR Ar (refS D) true`, since G4 at `UnaryRun` states.  Believed true
  (the ring+soft exception is gone with the ring in the soft model, I3/I4).

`hC : CompLeaves16 Ar (refS D) D FM FN I17 (Rd17 Ar)`:
- `scc` (I): `+compile-scc` gives `refS`'s n-ary forms up to `SameO` and keeps `CacheOKR` at
  `refS`.  TRUE at the soft members now (was KNOWN FALSE at `refR`, I's `softopt.hoon`).
  Ring+soft: no longer false (the soft model has the ring, I3/I4).  Open: the loop link `csi_gate_ranked_soft2F` (`Ranked`,
  `SweepLeft`, `MemDoneCallS2` = `FinGateS2` + K's run link), `D` the loop's fixed point.
- `scc` (I): `+compile-scc` gives `refS`'s n-ary forms up to `SameO` and keeps `CacheOKR`.
  True at the soft members (was known false at `refR`); FALSE at ring+soft.  Open: the loop link
  `csi_gate_ranked_soft2F`, `D` the loop's fixed point.
  I5 (2026-12-01, `Glue/SccLeaf.lean`): **FALSE where the final pass pessimizes** (F1, above): the
  reference needs `(finish `need-pessimized)` (one more piece of `D`; model, pill link and contract of
  `+coerce-soft`: none exists).  F2: the first conjunct has no `CacheOKR` premise, and on a hit the
  returned entries are old ones: restate with `hok` in front (`SccAt`; `compileStep_specOnR` has it).
  I6 (2026-12-01): F1 and F2 REPAIRED IN THE STATEMENT.  The reference has the pessimized finish
  (`D.pes`; `softR`, `refS`, `SoftLeaves.pess`, above), and the field is `SccAt` (`CacheOKR` of the start
  in front of both conjuncts, in `CompStateOnR.scc` and `CompLeaves16.scc`; `hReach` gone).  Open: the pill
  link of `+coerce-soft` (the pessimized branch of `mem_gate_done_RS2` is still the pill's `finish` at
  `[~ np]`), the straights through the loop gate, `DFix` at a concrete `D`.
  `sccAt17_of`: the field from `SccFinal Ar F I17` (I, K, A, P: the pill's loop, per new `nary` entry
  `finishLFCS2` at the final pass's data `F`, which has the finish since I6), `DFix D F I17` (the ONE condition on `D`:
  the soft model at its pieces is the soft model at the final pass's data, so the straight does not
  depend on the cache the compile starts from: `tools/hoon/sccwrites.hoon`, 7 SCCs, three caches each) and `SoftAgree Ar D` (R; where nothing pessimizes).  `hring` of
  `csi_gate_ranked_soft2F` is `rinOk_cole17`.
  I7 (2026-12-01): **the pill link of `+coerce-soft` is done** (`Compiler/CompCoerceSoft.lean`:
  `cos_gate`, the arm cut by Hoon path; `fin_gate_ts_BS` / `FinGateS2` / `finGateS2_of` over the sample
  `pessimized`, `+to-straight` of the coerced subject by `tsAny_holds`; nothing is assumed of
  `+coerce-soft` or of the registers any more).  `mem_done_stepS2` takes "the model answers at the
  pessimized need" (`hans`) and exports the entry it writes; `csi_gate_ranked_soft2F` takes the bell's
  `call.cole` entry (`cole_envOf17` at an `I17` state).  The `%jsf` and `dropping` branches were checked
  on the compiler first (`sccreal.py --pess-fast`).
  **FINDING F3 (I7): `scc` is FALSE at a hinted n-ary member.**  `refR D .. b false` is `finishLFCR`
  (`runLCMR env false`) and `softR D` is `finishLFCS2` (`runLCS2`): neither run has a hint case
  (`| _ => none`), so `refS D .. b false = none` when the nomm of `+inlined` holds a hint, while the
  compiler compiles the member and puts it into `nary.cache`: `CacheOKR .. c'` fails.  Exact input:
  `fast-r4-9` of `sccreal.py`'s `FASTCK` (the gate `p` of I5's `r4-9` as `~/  %p` in a `~%  %rt  ~  ~`
  core, poked through a formula that holds the core's construction): the member's nomm holds the arm
  formula of `p` 10 times with its `%fast` hint (`+inlined` puts `[9 2 0 7]` in), the dump has the
  compiler's straight (45 blocks), the model is `none` (`#guard PessData.fast.map pesOk = [2, 2]`) and
  agrees block for block on the nomm without the hints `+run` drops (`dropHints`).  It does not need
  pessimization or a ring: any hint in an n-ary member's nomm does it.  Repair (not done): the hint
  cases of `runLCHR` added to `runLCS2` and `runLCMR env false` in place.  Still open after it: the
  entries through the loop (`memDoneEnt_realS2` is the `%done` gate with the entry `FinEnt`, and
  `MlDone` of `Compiler/CompSccLoopDoneEntries.lean` the invariant of the final fold; the fold itself,
  `fin_fold` with a list-indexed invariant, is not threaded: README Gaps 21.22 (10)), the
  gate's hypotheses, `DFix`.  `SoftAgree` does not follow from `ringsS` alone (Gaps 21.22 (10) (iv)).
- `answers` (I + no owner): the compile returns where `refS` answers, at `Rd17`.  Believed true
  (all 145 `sccstress` SCCs end); open.
- `inFrag` (C, J, K, A): `InFragOnH CSet Ar libP (noRingD D) snP (refN Ar (refS D)) FM FN Tr14`.
  Believed true on the classes' nomms; open.
  Since T (2026-12-01): its statement is `answers17_refS` from the route and TWO leaves: `UnaryReturns Ar`
  (as `root`) and `NaryReturns Ar (refS D)` (I: `+compile-scc` returns and holds the bell where `refS` has
  an n-ary form and `nary.cache` none); `+scc-of` returns by `sccOfP_total`.  The field stays in the record
  until `Assemble16.lean` is free (replace it by the two leaves).
- `inFrag` (C, J, K, A): `InFragOnH CSet Ar libP (noRingD D) snP (refN Ar (refS D)) FM FN Tr14`:
  `ref0`'s compiled nomms are in the class, with the needs of `refS` (at a soft member `ref0` is
  `none`: vacuous there).  Believed true on the classes' nomms; open.
- `optPill` (P): the pill's `+optimize` on `ref0`'s forms.  Believed true; open.
- `inlPill` (no owner): `+inlined` is `inlinedM`.  Believed true; open.
- `callee` (I, J): `CalleeNeeds (D.env ..) (refN Ar (refS D) ..)`.  TRUE at callers of soft
  members now (was KNOWN FALSE at `refN` of `ref0`), and at callers of ring+soft members (the
  soft model has the ring, I3/I4).
  I5: FALSE at the callers of a member the final pass pessimizes (they read `need-pessimized`,
  the reference's need is `need-new`; `pessfinal.py`), `r4-9` itself included (it calls itself).
- `ring` (K): `RingLeaves CSet libP D snP Tr14` (`eraseU`, `eraseF`, `uniR`, `uni0`).  Believed
  true (all 10 memo roots pass, `Ska/CompMemoCheck.lean`); open.
- `callee` (I, J): `CalleeNeeds (D.env ..) (refN Ar (refS D) ..)`.  True at callers of soft
  members; FALSE at a caller of a ring+soft member.
- `ring` (K): `RingLeaves CSet libP D snP Tr14` (`eraseU`, `eraseF`, `uniR`, `uni0`; first
  blocker `RunSim`, `Ska/CompRingSim.lean`).  Believed true (all 10 memo roots pass); open.
- `ring` (K): GONE (track R2, 2026-12-01): `RingLeaves CSet libP D snP Tr14` is the theorem
  `ringLeaves` (`Glue/RingLeavesR.lean`); the field left `CompLeaves16`.
- `optRing` (H): `OptRing Ar`.  Believed true (on straights with uniform rings); open.

`hS : StableLeaves Ar D` (A's theorems at `refR`; `PokeStateR` at `refS` by `pokeState17`):
- `ringBlind` (G, on `D`): `RingBlindD D`.  Believed true; waits on a concrete `D`.
- `stableD` (G, on `D`): `StableDR Ar D`.  Believed true; waits on a concrete `D`.
- `sndFrame` (Q): `SndFrame Ar`.  Believed true; open.

`hSo : SoftLeaves Ar D` (owner I; `contract`, `pess` also C, J), at a bell whose n-ary form is the soft
model's (`SoftAt`: `refR` does not answer, a soft call; or the final pass pessimizes, `D.pes`):
- `contract` (I, C, J): the contract of the soft code, at a soft-only bell that is not pessimized.
  Believed true; open.
- `pess` (I, C, J; NEW, I6 2026-12-01): the contract of the code finished with a pessimized need, which
  ends in `+coerce-soft` (`Comp.coerceSoftM`: tries on the entry registers, and where one is not a cell
  the subject rebuilt by `+soft-cons` into the bell's own subject version, `%jsp` / `%jsf`).  No model of
  its run and no class has it; the code itself is checked on the compiler (`Ska/SccLoopPessCheck.lean`).
  Believed true; open.
- `stable` (I, G on `D`): `+ska-poke` keeps the soft code up to `SameO` (at `SoftAt`; `D.pes` is kept by
  `StableDR` through `PiecesEq.pes`).  Believed true; open.
- `jets` (I, G on `D`): at `jets-hot = ~` the soft code moves to another jets noun up to `SameO`
  (`%jets` and `%fast`).  Believed true: a jets noun that gives a callee of a cached soft member
  another ring (K's finding: rings change at `%jets ~`) changes only the ring ops of the soft
  code (`callLS` and `softEmit` read the ring only in `jumpOpR` / `callOpR` and the entry's
  `rin`, I3/I4), and `SameO` is up to rings; it needs the soft model's `RingEraseF` and
  `RingBlindD`, as `refR_jets_moves` does.  The `%jets` use is DROP BY NARROWING anyway; the
  `%fast` use stays (`%fast` empties the caches when `call.cole` changes).
- `jets` (I, G on `D`): at `jets-hot = ~` the soft code moves to another jets noun up to
  `SameO`.  It has no ovum in it and serves `%fast` (`fast16_of`), so it stays; its `%jets` use
  (`jets16_of`) serves no step now.  FALSE at ring+soft as stated (any two jets nouns); believed
  true across a `%fast` (which empties the caches when `call.cole` changes).

`hK : ClassLeavesH CSet libP FM FN` (C, D, G, H, J): `rawMono`, `rawNary`, `optInMono`,
`optInNary`, `entryMono`, `entryNary`, `totalMono`, `totalNary`; in `gap17_plainH` it is
`ClassLeaves15 CSet libP HintClsBX` (`totalPlainM`, `totalPlainN`, `totalPlainDM` (H), `kdm`
(D), `guard` (G), `hint` and `frag0 : HintLeaves ..` (D, G, H; C's `Frag0` one class since
C13)).  Believed true; open.

`hH : HaltLeaves16 Ar (refS D) I17` (`CgHalts` derived by `cgHalts_of_rg`; `RegFastOK RegsGood`
is `regFastOK_of idxSets regFastRet`):
- `kruskal`: NO LONGER A HYPOTHESIS (2026-12-01): `kruskalBT : KruskalBT` is proved, `lemmas/Ska/KruskalBT.lean` (track W, Nash-Williams' minimal bad sequence, Lean core only); the field is gone from `HaltLeaves16`.
- `fast`: NO LONGER A HYPOTHESIS (F9, 2026-12-01): `regFastRet : RegFastRet RegsGood` is proved
  (`Compiler/RegisterFastHalts.lean`); the field is gone from `HaltLeaves16`.
- `root` (no owner): `RootAnswersOnR Ar libP (refS D) I17` (a whole-subject form: `refS` is
  `refR` there).  Believed true; open.
  Since T (2026-12-01, `Glue/Answers17.lean`): DERIVED by `rootAnswers17` / `haltLeaves17` from the route,
  `UnaryLeaves17`, `optRing` and ONE leaf, `UnaryReturns Ar` (`+compile-unary` returns at every key of a
  `PGood6` state with `jets-hot = ~`; the same as `MonoRunTotal`: under K's record the model run answers);
  `full17_root` is `full17` with `hH` replaced by it.  Checked: `tools/hoon/answers.hoon` (README Gaps 34).
  Since T2 (2026-12-01, `Ska/RunTotalCases.lean`): the model run returns on every case but `%6` under `%next`
  (`runLCHR_ret`, class `RunPre`), `+kerf` at the top returns; `MonoRunTotalOn D` (the leaf at the states of `D`)
  follows from THREE leaves, `monoRunTotalOn_of_leaves`: `SixNextReturns` (the case `%6` under `%next`),
  `StraightReturns` (`+to-straight`), `RecordRunPre D` (K's record gives `RunPre`; `OrdAlloc` of the callees'
  needs is a fact of the cache that no field holds, so the leaf is to be asked at reached states, not at every
  `PGood6` state).  `UnaryReturnsOn Ar D` is the pill form (`unaryReturnsOn_of`).
  Since T3 (2026-12-01, `Ska/RunTotalLeap.lean`, `Ska/RunTotalSix.lean`): `SixNextReturns` is PROVED (`sixNextReturns`,
  `Comp.sixT`: phases L, K, S, F), and `RecordRunPre D` is reduced (`recordRunPre_of`) to ONE cache invariant,
  `CalleeNeedsAlloc D` (every need `+callee-need` hands out for a callee of a key's run is `Comp.OrdAlloc`; checked,
  `tools/hoon/ordalloc.hoon`, 341,166 needs).  `rootAnswers17` / `haltLeaves17` / `full17_root` / `answers17` take
  `UnaryReturnsOn Ar (UnaryRunAt Ar)` (the leaf at the states where a poke runs `+compile-unary`), which
  `unaryReturnsOn_run` gives from TWO open leaves: `StraightReturns` (`+to-straight` returns; not started) and
  `CalleeNeedsAlloc (UnaryRunAt Ar)`.
- `idxSets`: GONE (G2): P's theorem `idxSets` (`Compiler/PokeLinkRegTem.lean`).
`hH : HaltLeaves16 Ar (refS D) I17` (`CgHalts` derived by `cgHalts_of_rg`):
- `fast` (F): `RegFastRet RegsGood`, the pill's `+register-fast` returns on tidy socks at
  `RegsGood` (`tools/hoon/fastret.hoon`, 132 runs).  Believed true; open (F is changing it).
- `root` (no owner): `RootAnswersOnR Ar libP (refS D) I17`.  Believed true; open.

DERIVED, no longer hypotheses: `PokeLeaves17` (`PokeParts17.leaves`), every reached core a
`PGood9` state's with valid keys (`reachGood_of`, `reach9_of`), `%full` keeps `PGood9`
(`fullStep9`), a `%dire` that returns is at a valid key (`direOnKeys`), `PokeDire` (`pokeDire_of`), `PokeOther13`
(`pokeOther13_of_fast`), `DireKey` (`direKey_of`), `DireGood6` (`direGood6_route`), `UnaryAtR`
(`unaryAtS_of`), `PokeStateR` (`pokeStateS`), the bake leaf (`pokeBakeOK`, `BakeDrops`),
`FormatLeaves13` (M), `CueLink` (U), the registrations' `RegsGood` (`PGood7.regsOK`), `FastSub`,
`IdxSets` (P), `KruskalBT` (W), `OvumMold` (`ovumMold`).

KNOWN FALSE OF THE REAL COMPILER: none at `refS` (`scc` and `callee` where the final pass pessimizes, I5, are repaired by `D.pes`, I6, above); since the ring in the soft model (I3/I4) the
ring+soft exceptions of `scc`, `callee`, `UnaryLeaves17.cache` and `SoftLeaves.jets` are gone.  `CompLeaves16.scc` and
`callee` at the soft members (track I's finding) are repaired by `refS`.

NO OWNER: `CompLeaves16.inlPill` (L), `answers` outside I (M), `HaltLeaves16.root` (M).  G owns
NO OWNER: `CompLeaves16.inlPill`, `answers` outside I, `HaltLeaves16.root`.  G owns
`RingBlindD`, `StableDR` and the env half of `UnaryEnvIsR` (they wait on a concrete `D`).

THE INSTANCE (G3, 2026-12-01, `Glue/Instance17.lean`): `full17_inst T hP hU hC hF hQ hSo hK hH`
is `full17` at the concrete arms `ArP` and data `DOf T` (`T : FinTab`, the SCC loop's final
`need`, `sure`, `sof`, `ord`: no model of it exists).
- `hR`: DISCHARGED (`route17`, 12 fields `rfl`).  FINDING: the route has no equation for `jet`,
  `fold`, `frozen`; here `jetP` (the gate `jetted`), `&`, `|`, fixed only through `hP.full`.
- `hS.ringBlind`: DISCHARGED (`ringBlind_DOf`, every `T`).
- `hS.stableD`: REDUCED to `hF : FramePoke ArP T` (`FrameAt`: `code` the flags of the bells an
  old bell reaches (P, `flagsOf_poke`), `need`, `sure`, `sof`, `ord` of `T` (I: the loop's
  frame), `inl` (the frame of `inlinedM`)); the reached bells themselves by `reach_frame`.
  FINDING: `PiecesEq.env` compares environments as functions, so `D.env` must answer only at
  the bells a bell reaches (`envD` is masked); an unmasked `envOf CODE ..` fails `StableDR`.
- `hC.inlPill`: true by definition at `DOf T` (`inlPill_DOf`); the record `hC` is still asked whole.
- `hU.env : UnaryEnvIsR (DOf T) true` WAS **UNSATISFIABLE AS STATED, for every `D`** (it quantified
  over every `need`, `sure`, `sof`; `Glue/Instance17Check.lean`; `tools/hoon/unaryenv.hoon`: 5 of 7
  reached hint-free keys hold a direct call, three shapes of callee need).  So `full17` was vacuous.
  REPAIRED (G4): see SATISFIABILITY below.

SATISFIABILITY (G4, 2026-12-01): `full17` WAS VACUOUS, twice over, and both are repaired.
1. `UnaryLeaves17.env` (above).  Now `UnaryAtR` comes from `UnaryOutD` (the pill's
   `+compile-unary` is the model at `D.env`) and `UnaryCacheOKR` (`unaryAtR_of`), and `UnaryOutD`
   from K's gate at one record (`unaryOut_of_rest`) and the tie `UnaryEnvIsR Ar D`, whose premise
   is the record (`unaryOutD_of_gate`).
2. THE SAME DEFECT ONE LEVEL UP: `UnaryAtR`, `UnaryCacheOKR`, `CompStateOnR.unary` and
   `CompLeaves16.answers` at `Rd17` were asked at EVERY `PGood6` state (`Rd14` did not say
   "reached").  `PGood6` has no clause on the straights of `nary.cache` nor on the values of
   `sure.cache`; `+compile-unary` reads the callees' needs there; the reference is a function of
   the table.  So two `PGood6` states with one table and two caches refute, for every reference,
   the half that had no premise on the cache: "the code is the reference's" of `UnaryAtR` and of
   `CompStateOnR.unary` (and `UnaryOutD` at every `PGood6` state: `unaryOutD_cacheBlind`,
   `Glue/Instance17.lean`; on the real compiler `unaryenv.hoon` `%doc`: the callee's `nary.cache`
   entry replaced by another bell's, the caller's code differs at 4 of 4, no crash).  The halves
   with the premise `CacheOKR` (`UnaryCacheOKR`, `answers`) are not refuted by that cache (it
   breaks the premise); `CacheOKR` does not bind `sure.cache`, which the compile also reads, so
   they were UNKNOWN there.  Now `Rd14` says "reached" (`reachOn14` / `reachOn16` had the fact in
   hand) and all four are asked at `UnaryRun` states (a reached state, or the state of `%full`
   after `+ska-poke` from one, after `+scc-of`).
What a satisfying `D` needs is that the code, the callees' needs and the `nary` forms a run of
`+compile-unary` gives at a reached state are a function of the table, `jets-hot` and the bell,
not of the cache's history: `unaryenv.hoon` `%run` (the warm run against the empty cache at the
same table, at every key after each of 9 pokes, 4 of the 12 keys hinted: code 67 of 67, needs
36 of 36, `sure` 36 of 36, `nary` forms 99 of 99 equal), and A's `stable.hoon` (every cache entry against a cold compile, 1,394
pairs).

EVERY HYPOTHESIS OF `full17`, READ FOR THE SAME DEFECT (a quantifier over an environment, a need,
a class, a table or a state that nothing ties to the compiler's own).  "Shape" is what was read;
no hypothesis below is proved satisfiable in Lean (that needs the model of the SCC loop).
- `hR : Route14`: SATISFIABLE, proved (`route17`).  `jet`, `fold`, `frozen` are witnesses, not
  free parameters: nothing but `hR` reads them, `BakeDrops` is proved at every triple, and a
  triple at which `hR` and `hP.full` both hold is one at which the model's poke is the pill's.
  At `ArP` they are `jetP`, `&`, `|`; `jetP` is read against the Hoon (1863 to 1868; the molds
  `regs` 712 and `jets` 757: `core` second and `arms` fourth of the registrations, `call.cole`
  at axis 126, the seek `&` when `dat` has no entry); it cannot be run (`coleMatchP` is the
  pill's gate read back).
- `hP.full`: shape sound (every `CorIn` core is a reached one).  Unknown; believed.
- `hP.fullKeeps`, `hP.dire.onKeys`, `DireLeaves.naryHit`: at reached states.  Believed.
- `hP.dire.unaryKeeps` (every `PGood` state, ANY bell and ANY set `sc`), `cacheKeeps`, `sccsIs`,
  `leaves.imageH`, `leaves.naryMiss` (every `PGood6` state): UNKNOWN at unreached states.  They
  speak of the class and the shape of what `+compile-unary` / `+compile-scc` RETURN, not of its
  equality with a reference, so an arbitrary cache does not refute them by the argument of 2;
  not refuted, not checked off the reached states (`naryMiss`: N's note above).  The same
  restriction to `UnaryRun` / reached states would make them safe; they are P's and K's.
- `hU.gate8 : GateRest8All` (every `PGood6` state with `jets-hot = ~`): shape sound, the
  environment is existential, so `agree` can take the needs of whatever cache is there.  Its
  fields `csi`, `table`, `callees` at an unreached state with an arbitrary cache: UNKNOWN.
- `hU.flags`: a fact of the table.  Believed (P's `flagsLoob_flagsOf`, not wired).
- `hU.env`, `hU.cache`: repaired (1, 2).  Satisfiable iff a run's output is a function of the
  table; checked (`%run`).
- `hC.scc`, `hC.answers` (at `I17` / `Rd17`, reached since 2): shape sound.  Believed.
- `hC.callee`: at EVERY `InvK` table, EVERY jets noun and EVERY `jets-hot`.  Alone it is
  satisfied by `need = none`; with the others it is the fixed-point equation of the loop.  At
  `DOf T` the jets noun enters only through the rings and `hotP`, and `T.need` does not read it:
  at `jets-hot = ~` nothing but the rings depends on it (`ringBlind_DOf`); at `jets-hot ≠ ~` two
  jets nouns can give a callee two inlined nomms, so `T.need` must be `none` wherever they
  differ, which costs nothing (no pill-side leaf is asked at `jets-hot ≠ ~`).  No contradiction
  found; UNKNOWN at unreached `InvK` tables (model-internal: no pill statement there).
- `hC.inFrag` (any `N`: here `refN Ar (refS D)`), `hK : ClassLeavesH` (every `snd`, `env`, `N`,
  under the class premise `FM snd env N bl nm`): the class is a predicate OF `env` and `N`, so
  the quantifiers are tied by it.  `hK` alone holds at the empty class, `inFrag` alone at the
  full one; that ONE pair of classes has both is the open contract of the compile (C, D, G, H,
  J).  UNKNOWN; not the defect.
- `hC.optPill`, `hC.ring`: model-internal, at every `InvK` table, jets noun, `jets-hot`.
  `optimizeP` is the pill's gate read back, so `optPill` says the pill's `+optimize` returns on
  the model's forms; `callOpR` / `jumpOpR` are total in the ring noun (`ringOfNoun`), so an
  arbitrary jets noun cannot crash the ring run alone.  Believed.
- `hC.inlPill`: true by definition at `DOf T`.
- `hC.optRing : OptRing Ar`: over ALL pairs of straights, untied to the compile.  `TreapMap` is
  the subtype of canonical maps, so `RingSameN` ties the two block by block; where the pill's
  `+optimize` crashes `optimizeP` is the identity, so the leaf also asks that it crashes on both
  or neither.  UNKNOWN off the compiler's image; believed (H).
- `hS.ringBlind`: proved at `DOf T`.  `hS.stableD`: at reached states; at `DOf T` it is
  `FramePoke`.  Believed (`stable.hoon`).
- `hS.sndFrame : SndFrame Ar`: over EVERY `env`.  Not the defect: the two sides are one function
  at two `+sound`s that agree on every nomm of an old entry whatever the need asked (a closed
  table whose old entries are kept), so the environment does not matter.  Believed.
- `hSo : SoftLeaves`: `contract` at every `InvK` table, jets noun, `jets-hot` (model-internal,
  the soft twin of `hK` with `inFrag`: UNKNOWN); `stable` at reached states; `jets` at ANY two
  jets nouns: at `DOf T` only the rings and `hotP` (empty at `~`) read the jets noun, so the two
  sides differ in ring ops only.  No contradiction found.
- `hH.root`: at reached states.  Believed.
At `ArP`, `DOf T` everything that reads `T` is ONE record, `FinTabOK T F FM FN X`
(`Glue/Instance17.lean`), and `full17_inst T F hP hG hFl hO hQ hK hT : Ska.Full`.

CALLEE-WISE, AND ONE MACHINE-CHECKED WITNESS (G5, 2026-12-01).
1. The runs read an environment at the direct calls of the nomm only (`Ska/CompEnvCongr.lean`:
   `runLCMR_congr`, `runLCHR_congr`, `runLCS2_congr`, the finishers `finishLUCMR_congr`,
   `finishLUCH_congr`, `finishLFCR_congr`, `finishLFCS2_congr`; the unary run reads neither `sof`
   nor `sure`; the hinted run also the purity of the traps of its constant `%mean`s; at a call
   with a CELL memo key the need is not read, `memoNeed`, and is not asked: K's record does not
   pin it there, so asking it would be unsatisfiable).  So
   `hU.env : UnaryEnvIsR Ar D` is restated callee-wise (`Comp.EnvOnC` / `Comp.EnvOn` between the
   environment of K's record and `D.env` on the key's nomm), and at `DOf T` it is a THEOREM
   (`unaryEnvIsR_DOf`) from the field `FinTabOK.env` (the needs K's gate reads at the direct
   calls of the key whose memo key is not a cell are `T`'s) and the new leaf `means`.  The mask of `envD` is proved harmless
   (`envAt_envD`, `reach_callee`, `reach_inl`: every bell a run reads is reached from the bell).
2. `hC.scc` is restated with `CacheOKR` of the start in front of both conjuncts (I5's F2; the one
   use, `compileStep_specOnR`, had it), and at `DOf T` it is a THEOREM (`scc_DOf`) from track I's
   `SccFinal ArP F I17` (field `fin`), the callee-wise `fix` (track I's `DFix` is `dFix_DOf`) and
   `agree` (R's `SoftAgree`).  `hReach` is gone.
3. `FinTabOK T F FM FN X`, the fields and their owners: `env` (K, I), `means` (P, NEW:
   `MeanCalls`, the trap of a constant `%mean` is among the `calls` of the entry; believed true,
   checked `tools/hoon/meancalls.hoon`, 60 of 60 traps after 52 pokes), `cache` (I, K), `fin` (I,
   K, A, P; KNOWN FALSE where the final pass pessimizes, F1: the place of `D.pes`), `fix` (I; G on
   `T`), `agree` (R), `answers`, `root` (I, no owner), `inFrag` (C, J, K, A), `optPill` (P),
   `callee` (I, J), `ring` (K), `frame` (G; P for `code`), `softContract`, `softStable`,
   `softJets` (I; C, J).  Each is asked at the tables in `X`; `full17_inst` takes `X` everything.
4. SATISFIABLE IN LEAN AT THE TABLES WITH NO KEY: `finTabOK_noKeys` (for every `T` that gives no
   need there and every `F` empty there), `finTabOK_witness` (`T` all `none`, `F` empty), at
   `ArP`, `DOf T`, any classes; the pill's start state has such a table (`noKeys_empty`).  It is
   the first hypothesis record of `full17_inst` with a machine-checked witness; it says nothing
   of a table with a key.  The other records (`hP`, `hG`, `hFl`, `hO`, `hQ`, `hK`) have none.
5. STILL ASKED OFF THE REACHED STATES.  Glue side: `inFrag`, `optPill`, `callee`, `ring`,
   `softContract`, `softJets` at every `InvK` table (model-internal; `Tr14` is `InvK` by
   definitional unfolding in `Glue/LeafStable.lean` and `Glue/RefSoft.lean`, which also use
   `ring` at ANY jets noun for the moves across `%fast`: a parameter `Tr` in `CompLeaves16`,
   `SoftLeaves`, `refR_jets_moves` is needed first); `hU.gate8 : GateRest8All` at every `PGood6`
   state with `jets-hot = ~` (its users `reach9_of`, `pokeDire_of` are P's).  Poke side (another
   track's, listed only): `DireParts.unaryKeeps` (`UnaryKeeps`, every `PGood` state, any bell and
   set), `cacheKeeps` (`UnaryCacheKeeps6`) and `sccsIs` (`UnarySccsIs6`) (every `PGood6` state, at
   a key), `DireLeaves.naryCls`, `naryKeys` (every `PGood6` state with `jets-hot = ~`, at a key),
   `keysValid` (`SkaKeysValid`, the model alone, every `PGood9` state with valid keys); `imageH`
   and `naryMiss` are theorems from `GateRest8All` since P11, so they inherit its range.

EVERY LEAF WHERE THE ASSEMBLY USES IT (G6, 2026-12-01; on integration 9897de60: `Reach.run`,
track R2's `ringLeaves`, track I6's `pes`).  This block SUPERSEDES items 3 and 5 above.

1. THE EXACT HYPOTHESES OF `full17_inst` (`Glue/Instance17.lean`):
   ```
   theorem full17_inst (T : FinTab) (F : FinData) {FM : MonoClassH} {FN : NaryClass} (hP : PokeParts17 ArP)
       (hG : GateRest8All flagsOf OptTotal) (hFl : ∀ st, PGood6 OptTotal st → FlagsLoob flagsOf st.long.code)
       (hO : OptRing ArP) (hQ : SndFrame ArP) (hK : ClassLeavesH CSet libP FM FN)
       (hT : FinTabOK T F FM FN (TabReach ArP)) : Ska.Full
   ```
   `TabReach Ar L` (`Assemble14.lean`): `L` is the table of a reached state, or of `%full` after
   `+ska-poke` from one.  `TrOf Rd L j h`: `L`, `j`, `h` are the table, jets noun and `jets-hot`
   of a state where the compile step runs (`Rd`).  The fields of `FinTabOK T F FM FN X`, each
   also under `X` of its table: `env`, `means`, `cache` at `UnaryRun` states; `fin`, `fix`,
   `agree`, `softStable`, `softJets`, `root` from `I17` states; `answers` at `Rd17` states;
   `inFrag`, `optPill`, `callee`, `softContract`, `softPess` at `TrOf (Rd17 ArP)`; `frame` from
   `I14` states.  NO field is asked at an unreached table any more.
2. WHAT CHANGED IN THE GENERAL THEOREM (`full17`, `gap17`): `CompLeaves16 .. I Rd Tr` and
   `SoftLeaves Ar D I Tr` take the tables `Tr` of the contract-side leaves (`gap17`:
   `TrOf (Rd17 Ar)`; `gap16`: `Tr14`), `SoftLeaves` / `SoftAgree` / `WritesLe` the states `I` of
   the soft moves and of the agreement.  `refR_sameO_of_ref0`, `refR_jets_moves`, `stable16_of`
   have no `RingLeaves` hypothesis (R2's theorem at `Tr := True`) and `InvB` for `InvK`;
   `jets16_of` / `fast16_of` move the reference from the jets noun of a reached state to the
   jets noun after the poke (that one is any noun still: `softJets` at a pessimized form is the
   one leaf that reads it, and where nothing pessimizes it is a theorem, item 5).
3. `env`, RESTATED (the caveat of G5's point 5; `UnaryEnvIsR`, `Assemble17.lean`).  Question: does
   K's record pin the need at a call the run DROPS (pure callee, product unused,
   `nock-compilation.hoon` 3940: `+callee-need` is not called, the callee is not compiled)?
   ANSWER: K's record does speak of such a callee (`GateRest8.callees` / `GateRestH.callees` are
   on `keyBells` / `hintKeyBells`, syntactic lists: every direct call with no cell key), but it
   pins the need outright only (i) where the callee is readable at the start (`NeedRead`: the
   entry of `nary.cache`, `map-local` or `top`) and (ii) at a one-bell callee with no call
   (`OneCalleeA` / `CompOne`: `env.need b = some st.need` of a run that the record gives).  At an
   SCC that goes through the loop the pin is `∀ s, compileSccIn .. = some s → env.need b' = s.ml
   b'` (`SccLoopDataSDSw`, `SccLoopDataDSSw`, `Compiler/CompSccOfSweep.lean`): CONDITIONAL on the
   loop model returning, which no hypothesis gives at a callee the pill never compiles.  So "every
   environment at which the record holds agrees with `D.env`" (G5's form) could be unsatisfiable
   there (two records, two needs).  SMALLEST HONEST RESTATEMENT, done: SOME record holds and
   agrees with `D.env` (`∃ NM CA need sure sof, GateRestAt .. ∧ ..`).  Where the record pins the
   needs the two forms are the same; `unaryOutD_of_gate` no longer takes `GateRest8All` (the
   record comes with the agreement).  No Hoon test: nothing here is a claim about the compiler.
4. THE FRAME, PROVED: `code_frame` (the code entry of an old bell, as the compile reads it, is
   kept by `+ska-poke`: `addsTo_addCode`, P's `flagsOf_loop`, `loopTotal_of`, `noAx0_poke`,
   `tarjanExists`) and `inl_frame` (its inlined nomm is kept at `jets-hot = ~`: `inlWalk_le`,
   the walk reads its parameters at the direct callees only and is monotone in the recursion;
   `inlinedM_le`, monotone in the fuel; `inlOf_adds`, by P's `reach_old`, `inScc_old`).
   `FramePoke Ar T X` asks only `FrameTab`: `T.need`, `T.sure` at the bells an old bell reaches,
   `T.sof`, `T.ord`, `T.pes` at the bell.
5. `softR_jets_moves`, PROVED: at `jets-hot = ~` the soft code of a form that is not pessimized
   moves to any jets noun (R2's `softR_rings` and `softR_uniform`, `RingBlindD`, H's `OptRing`).
   `FinTabOK.softJets` is asked at the pessimized forms only.
6. NOT DONE.  (a) `UnaryReturnsOn Ar D` (track T2): `Glue/Answers17.lean` on integration 9897de60
   is T1's (`UnaryReturns Ar` at every `PGood6` state, which T2 showed unprovable), so `root` and
   `answers` are fields as before.  (b) A second witness of `FinTabOK` at a table with ONE key:
   every field there is one of the open leaves at a concrete nomm (`inFrag`: the contract class;
   `optPill`: the pill's `+optimize` on the form; `fin`: the pill's loop), none of which has a
   proof at any key.  (c) `softStable` where nothing pessimizes: it needs the frame of `snP` for
   `finishLFCS2` on the inlined nomm (`SndFrame` is for `finishLUCH` on the table's nomm).

SATISFIABILITY (G6):

| hypothesis | where asked | status |
|---|---|---|
| route (`route17`) | n/a | proved |
| `hP.full` | `CorIn` cores | believed, no witness |
| `hP.dire.*` | off reached states (P's list, item 5 of G5 above) | unknown there; P's |
| `hG : GateRest8All` | every `PGood6` state with `jets-hot = ~` | unknown off reached states; its users `reach9_of`, `pokeDire_of` are in closed files |
| `hFl` | `PGood6` states | believed (a fact of the table) |
| `hO : OptRing` | all pairs of straights with uniform rings | unknown off the compiler's image |
| `hQ : SndFrame` | reached, every `env` | believed |
| `hK : ClassLeavesH` | tied by the class | open contract |
| `hT.env` | `UnaryRun` states, calls with no cell key | ONE record (G6): satisfiable whenever some record of K's gate has `T`'s needs; believed (`unaryenv.hoon` `%run`) |
| `hT.means` | `UnaryRun` states | checked true, 60 of 60 (`meancalls.hoon`) |
| `hT.cache` | `UnaryRun` states | believed |
| `hT.fin` | `I17` states | believed since track I6 (the pessimized finish is in `SccFinal`); the pill link of `+coerce-soft` is open |
| `hT.fix` | `I17` states | the fixed-point condition, callee-wise, with `T.pes` and the ring of a pessimized bell |
| `hT.agree` | `I17` states, where nothing pessimizes | G6: reached only (was every table); R's, open |
| `hT.answers`, `root` | `Rd17` / `I17` | believed (`answers.hoon`); to be `UnaryReturnsOn` (T2) |
| `hT.callee` | `TrOf (Rd17 ArP)` | G6: reached only; the equation that pins `T.need` |
| `hT.inFrag`, `optPill`, `softContract`, `softPess` | `TrOf (Rd17 ArP)` | G6: reached only (was every `InvK` table, any jets noun and `jets-hot`); open |
| `hT.frame` | `I14` states | G6: only the final data `T` (`FrameTab`); the flags and the inlined nomm are PROVED |
| `hT.softStable` | `I17` states | believed (`stable.hoon`) |
| `hT.softJets` | `I17` states, pessimized forms, any new jets noun | G6: PROVED where nothing pessimizes; open at a pessimized form |
| `ring` (was a field) | n/a | PROVED by track R2 (`ringLeaves`) |
| the whole record `hT` | tables with no key | PROVED: `finTabOK_noKeys`, `finTabOK_witness` |

The record `hT` has ONE machine-checked witness (the tables with no key); a second one at a
table with a key is not within reach (item 6 (b)).  The other records (`hP`, `hG`, `hFl`, `hO`,
`hQ`, `hK`) have none.

## 10a. THE HYPOTHESES OF `gap16`, one open leaf each (sixteenth pass, superseded by 10)

Since 2026-11-30 `gap16` is `gap_of_leaves` at `I14`, `Rd14`, `hz = false`: its arguments are now
`hR hP hC hS hK hH hB hF` (`hS : PokeStateR Ar D I14` holds the four fields `stable`, `jetRoot`, `jets`,
`fast` listed below under `CompLeaves16`; `hB` the bake leaf of `HaltLeaves16` below).

`gap16 Ar D hR hP hC hK hH hF : Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
(liftInv (enc flagsOf) (InvSMIR Ar libP (refR D) I14))` (`Glue/Assemble16.lean`),
`full16 : Ska.Full`, the instance `gap16_plainH` (`gap15`'s classes, `ClassLeaves15`
unchanged).  Reached states `I14`, `Rd14`, `Tr14` as `gap14`.  Base fdb08081.
- THE CACHE IS COMPARED UP TO RINGS (misfit 11 gone; `Glue/PokeOnR.lean`): `CacheOKR Ar ref
  long jets hot c` = every cached `s` has some `s'` with `ref .. = some s'` and `SameO Ar s s'`
  (`RingSameN` of `Ar.optimize s` and `Ar.optimize s'`: K's `RingSame` of the blocks, same need,
  same `nargs`; the OPTIMIZED forms, because the poke returns `Ar.optimize` of the cached
  form).  The LEDGER's raw form is `CacheOKRaw` (`RingSameN s s'`); `cacheOKR_of_raw` turns it
  into `CacheOKR` under the optimizer leaf `OptRing`.  `InvSR := InvB ∧ CacheOKR`,
  `InvSMIR := (InvSR ∧ MemoNoCallees) ∧ I`.  `CompHypOnR`: `unary`, `scc`, `stable` give the
  reference forms UP TO `SameO` (so a reference that differs from the real compile only in
  rings is allowed: the hinted arms below), `CacheOKR` in `unary`, `scc`, `jets`, `fast`.
  `pokeS_soundOnR`: a cached straight's contract from its reference form's by K's
  `execEntry_ringEq` (`bellContract_sameO`); the needs are equal (`needOf_eqOnR`).
- THE REFERENCE IS K's RING MODEL (`Glue/RefSideR.lean`): `refR D := refDHR CSet D snP`:
  `finishLUCMR (D.env ..)` of a hint-free nomm, `finishLUCH (D.env ..).noRing (snP long)` of a
  hinted one (NO hinted ring model exists; the real hinted compile is then the reference's up
  to rings, which `CompHypOnR.unary` allows), `finishLFCR` of `D.inl`.  Its contract comes
  from the NO-RING reference `ref0 D := refDH CSet (noRingD D) snP` (`gap15`'s, at `env.noRing`):
  `refDHR_rel` (K's `RingRel` between the two at `Tr14` tables, from `RingLeaves`),
  `refN_refDHR` (same needs, with `OptRing`), `contractR_of`, `compHypOnR_of`.  So EVERY class
  leaf of `gap15` carries over unchanged (`ClassLeavesH`, `ClassLeaves15`), now at
  `noRingD D`: a class of ring-free code is a class of `ref0`, and code WITH ring callees needs
  no new class lemma (its contract is `ref0`'s through K's transfer).
- `ringFree` / `CodeNoRing` / `GateRest6All` DO NOT APPEAR (misfit 9 gone): the poke side is
  the record `PokeLeaves16` (`model`, `good`) and `unary` is `UnaryAtR` (`unaryAtR_of` splits
  it into `UnaryOutR` (K), `UnaryEnvIsR` (K, I), `UnaryCacheOKR` (I, K)).
- `bf := bakeFuel` in the route (`Route14 Ar env jet fold frozen bakeFuel`); `bake16_of_drops`
  gives the bake leaf from Q's `BakeDrops` (`bakeEnds_of_drops`); Q's tie-tolerant
  `bakeEnds_of_dropsT` (BakeHaltTie, not in this base) gives it the same way.

KNOWN FALSE OF THE REAL COMPILER: none known on 2026-11-28; since 59ea2b06 (the normal bake
floor) `PokeLeaves16.model` is false as `PokeLeaves17.model` is (section 10).  (Truth risks: `stable` if a new bell changes an
old callee's need.  `OptRing` is asked only of straights with UNIFORM rings (`RingUniform`: one
ring function gives the ring of every call op and end, as one compile at one `call.cole`
emits); on a straight that mixes `%jmp b` and `%jmf b`, `+alias` could merge blocks equal only
after erasure, so the universal form would be suspect.  The Hoon's passes treat
`%caf`/`%csf`/`%jmf`/`%jsf` as `%cal`/`%csl`/`%jmp`/`%jsp`, lines 7160 to 7234, 8619 to 8742.)

NO OWNER (size S < M < L):
- `Assembly.CueLink` (M; NEW 2026-11-30, the leaf of the user's `CueCorrect`, a hypothesis of
  `full_of` and of `full13`..`full16` beside the `Gap`): the pill's `+cue` (arm `cue` of layer 2,
  `axTwo` / `axCue`) on an atom returns what `cue` of `core/Cue.lean` returns, both ways.
  `+cue` and `+rub` have no pill link; `cut`, `met`, `by`, `need` have.  The Hoon-to-Lean
  direction needs: Lean's fuel `a.log2 + 2` always suffices (a cell tag needs a one bit).
- `CompLeaves16.stable` (M): `refR` after `+ska-poke` agrees UP TO RINGS on old bells (the
  ring of an old callee may change in `+ska-cole-update`; `SameO` absorbs it).
- `CompLeaves16.jets` (M): `%jets ~` keeps `CacheOKR (refR ..)`: K's finding is exactly the
  case `CacheOK` missed; needs `OptRing` and "the new ring changes only ring ops".
- `CompLeaves16.fast` (S-M): `%fast` keeps `CacheOKR`.
- `CompLeaves16.jetRoot` (M), `HaltLeaves16.root` (M: `RootAnswersOnR`).
- `FormatLeaves13` (4 x S-M, pill only).
- `CompLeaves16.inlPill` (L), `ClassLeaves15.totalPlainM/N/DM`, `HintLeaves.total` (L each).
- `CompLeaves16.answers`, the part outside I (M; `split-max`).

The hypotheses with owners (record, field, owner, one line each):

`Route14 Ar env jet fold frozen bakeFuel` (CHOICES; `bf` fixed to Q's `bakeFuel`).

`PokeLeaves16` (K; replaces `PokeLeaves14`, whose `gate` field is the false record):
- `model` (K): `Assembly.PokeModel (liftPoke (enc flagsOf) (pokeS Ar))`: K's
  `pokeModel_fullReachP9W` from `spLeaves` (P), `GateRest8All` (K), `restKeys` (K),
  `unaryKeeps` (D), `otherKeeps` (P), `PokeOther13` (P).
- `good` (K): every `PokeReach` state is `PGood6` (`pokeReachGood6K` at `GateRest8`).

`CompLeaves16` (at `refR D`, the contract side at `ref0 D`):
- `unaryAt` (K, I): `UnaryAtR Ar (refR D)`; from `unaryAtR_of`: `UnaryOutR` (K: WHAT K's RECORD
  MUST GIVE, below), `UnaryEnvIsR D` (K, I), `UnaryCacheOKR` (I, K), `OptRing` (H).
- `direGood` (P): `DireGood6 Ar` (as `gap15`).
- `scc` (I): `+compile-scc` gives `refR`'s n-ary forms up to rings, keeps `CacheOKR`.
- `answers` (I + no owner), `stable`, `jetRoot`, `jets`, `fast` (no owner).
- `inFrag` (C, J, K, A): `InFragOnH CSet Ar libP (noRingD D) snP FM FN Tr14` (`gap15`'s, at
  `env.noRing`, needs of `ref0`).
- `optPill` (P): the pill's `+optimize` on `ref0`'s forms.
- `inlPill` (no owner), `callee` (I, J: `CalleeNeeds (D.env ..) (refN Ar (ref0 D) ..)`).
- `ring` (K): `RingLeaves CSet libP D snP Tr14`: `eraseU` (`RingEraseU (D.env ..) nm` at
  hint-free table nomms), `eraseF` (`RingEraseF` at `D.inl`): K's simulation of `runLCMR env`
  against `runLCMR env.noRing`; `uniR`, `uni0` (`RingUniform` of `refDHR`'s and `ref0`'s code:
  `callOpR b (env.ring b)`, and no ring at `env.noRing`).
- `optRing` (H): `OptRing Ar`: `+optimize` keeps `RingSameN` on straights with uniform rings.
  `UnaryOutR`'s hinted half also gives `RingUniform` of both sides.

`ClassLeavesH CSet libP FM FN` (unchanged; `gap16_plainH`: `ClassLeaves15`, as section 10b).

`HaltLeaves16`: `cg` (F: `passLoop_returns_wc`, the width open), `bake` (Q:
`bakeEnds_of_dropsT` at `bakeFuel`), `root` (no owner, `RootAnswersOnR`).  `FormatLeaves13` (no
owner).

WHAT K's RECORD MUST LOOK LIKE (`GateRest8`, K's running step): `GateRest6All` with
- no `noRing` / `ringFree` / `CodeNoRing` field;
- `env := envOf CODE COLE need sure sof` with `env.ring b = ringOf COLE b` (`CallOk` restated
  as K's step 1 says, `ColeAt` in place of `CallNounMR.cole`, `RingNoun` of the `call.cole`
  values from P's `PGood9`, `jets-hot = ~` from P's `reach_hotEmpty`);
- the link `unaryOut_of_gate8` to `finishLUCMR env e.nomm` (in place of `finishLUCM`): this is
  `UnaryOutR`'s hint-free half;
- for hinted keys, `dir : HintOkM` and the code up to `RingSameN` of `finishLUCH env.noRing
  (sfSnd cod) e.nomm` (`UnaryOutR`'s hinted half; misfit 10).

MISFITS (renumbered; unowned leaves first, above):
1. (was 10) HINTED ARMS END TO END: `UnaryOutR`'s hinted half needs K's hinted twin of the
   record (`dir : HintOkM`, Q's `comp_run_hint_anaM`), K/I's `UnaryEnvIsR` hinted half, J's
   `HintClsB` membership, D/G/H's `HintLeaves`.  The contract side is done (`HintClsB` in
   `FM15`), now through `ref0` too.
2. (was 4) left: `UnaryEnvIsR` (was `UnaryEnvIs14`, not attempted), `UnaryCacheOKR`.
3. (was 1) `PokeOther13` (P): a leaf.
4. (was 6) M20 (soft calls) keeps its class out.
5. (was 7) C's contracts are per example.
6. NEW, mild: the hinted reference with ring callees is `finishLUCH` with the rings dropped,
   so `UnaryOutR` compares it up to rings; a hinted ring model (`finishLUCHR`, K/J) would make
   it exact.  Not needed for truth.
GONE: 9 (`CodeNoRing`; no record field in `gap16`), 11 (`CacheOK` by equality), 8 (`KIMid`).
Not used yet: P's `pokeModel_fullReachP12`, P's `PGood9` exports (they feed K's `GateRest8`,
not `gap16` directly).

Toward `SDWEndC`: as in 10c.

QUESTIONS TO THE AUTHOR (open): (a) `WidthFin` (F); (b) `split-max` (S).

## 10b. THE HYPOTHESES OF `gap15`, one open leaf each (fifteenth pass, superseded by 10)

`gap15 Ar D hR hP hC hK hH hF : Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
(liftInv (enc flagsOf) (InvSMI libP (refDH CSet D snP) I14))` (`Glue/Assemble15.lean`),
`full15 : Ska.Full`; the instance **`gap15_plainH`** (`hK := classLeaves15_of hL`) and
`gap15_fragX` (no class leaf).  The reached states (`I14`, `Rd14`, `Tr14`) are `gap14`'s.
- THE REFERENCE IS THE MODEL WITH HINTS: `refDH CSet D snP` is `finishLUCH (D.env ..)
  (snP long)` of the table's nomm (`snP long := sfSnd (codeNoun flagsOf long.code)`, Q's model
  of `+sound` on the table), `refD`'s n-ary half (`Glue/RefSideH.lean`: `RefSideMOnH`,
  `ContractLeavesOnH`, `contractOnH_of`, `compHypOnH_of`, `refSideMOnH_refDH`).
- THE CLASS FACTS ARE AT `finishLUCH`: `ClassLeavesH S lib FM FN` (`FM : SndT → MonoClass`,
  each mono field for every `snd`); every `ClassLeaves13` class on hint-free nomms is one
  (`classLeavesH_of13`, `finishLUCH_eq`); `classLeavesH_or`; J's hinted class `HintClsB` is one
  (`classLeavesH_hint`, its raw contract J's `rawMonoH_hintCls` + `hintContract_holds`, no
  hypothesis) given `HintLeaves`.  M16 IS PLUGGED on the contract side.
- `KIMid` IS GONE (misfit 8): `runGX_lcm env` (`Glue/GuardCallsX.lean`) proves `InvA` of every
  run on `NoSixC` from D's `kimidX_noSix` with NO hypothesis (`RunGX`: `GU r goal := GX r goal ∧
  LU goal` in place of `GD`; `GU.gd` gives `GD`, so `kerfG`, `kpa_simpleNextLG`,
  `kpa_monoBlocksG` are reused); `top_kerfAX`; `entryMono_plainKX`, `entryNary_plainX`
  (`Glue/PlainX.lean`) have NO hypothesis; `classLeaves_plainX` needs only H's totality.
- `unary` on `%full`: K's record (at `finishLUCM`) and `UnaryEnvIs14`, moved to `finishLUCH` by
  `dirOk_noHint` (K's record asks `DirOk`, which has no hint) and `finishLUCH_eq` (`unaryMid15`).

NO OWNER (for the coordinator; size = my estimate of the work, S < M < L):
- `CompLeaves15.stable` (M): `refDH` at the table after `+ska-poke` agrees with the old one on
  old bells, at `I14` states (needs: `+ska-poke` only adds code entries, `D.env` and `snP` of
  an old bell unchanged; truth risk if a new bell changes an old callee's need).
- `CompLeaves15.jetRoot` (M): the contract of the jetted root, at `I14` states.
- `CompLeaves15.jets` (S-M): `%jets ~` keeps `CacheOK (refDH ..)` (the cache's forms do not
  depend on `jets` / `hot`).
- `CompLeaves15.fast` (S-M): `%fast` keeps `CacheOK (refDH ..)`.
- `HaltLeaves15.root` (M): `RootAnswersOn` at `refDH`, `I14` states (the root's nomm compiles).
- `FormatLeaves13` (4 x S-M, pill only): `RendRestTonFree`, `SoftTankUnit`, `SkipMsgTonFree`,
  `EvalMookSame`.
- `CompLeaves15.inlPill` (L): `InlPill libP D`, the pill half of Q's `+inlined` = `inlinedM`.
- `ClassLeaves15.totalPlainM`, `.totalPlainN` (L), `.totalPlainDM` (L), `HintLeaves.total`
  (L): the pill's `+optimize` returns on the raw code of `PlainCalls`, `PlainCallsDM` and J's
  hinted class (H's `optimize_total_finishLUX` extended to calls and hints).
- `CompLeaves15.answers`, the part outside I (M): `split-max` (S's question).

The hypotheses with owners (record, field, owner, one line each):

`Route14` (CHOICES, as `gap14`): `env.he`, `env.threshold`, `env.softSpot`,
`env.registerFast`, `skaPoke` (P's concrete route), `jetRoot`, `optimize`, `sccOf`,
`compileUnary`.  (`bf` is free: Q's `bakeEnds_of_drops` asks `bf := bakeFuel`.)

`PokeLeaves14` (as `gap14`): `spLeaves` (P), `gate` (K; P, I, A: `GateRest6All`, see misfits
9 and 10), `restKeys` (K), `unaryKeeps` (D), `otherKeeps` (P), `other` (P: `PokeOther13`).

`CompLeaves15` (`CompLeaves14` at `refDH`):
- `unaryEnv` (K, I): `UnaryEnvIs14 D` (at `finishLUCM`; carried to `finishLUCH` on `DirOk`).
- `unaryCache` (I, K): `UnaryCacheOK14 Ar (refDH ..)`.
- `unaryDire` (P, then proved): `unaryDire_of` proves it from P's ONE lemma `DireGood6 Ar`
  (at a `PGood6` state, when `+scc-of` returns `q` and `+compile-unary` returns on it: the
  bell is a code key, `q.1 = sccSet code b`, and `{st with cache.sccs := q.2}` is `PGood6`:
  the `%dire` twin of `mid_key` and `good6_mid`) and `unaryEnv`, `unaryCache`.
- `scc` (I), `answers` (I + no owner), `stable`, `jetRoot`, `jets`, `fast` (no owner).
- `inFrag` (C, J, K, A): `InFragOnH`, every compiled nomm of an `InvK` table is in
  `FM (snP long)`; for `gap15_plainH`, `FM15`: hint-free `FragX` ∪ `PlainCalls` ∪
  `PlainCallsDM`, or J's `HintClsB` (`hcV`, `HintTab`, `FitH`).  J's wider class (`hcW`,
  `InFragHW`) drops in by replacing `HintClsB` in `FM15` and `classLeavesH_hint`'s raw contract
  by J's `RawMonoH` of it (any `RawMonoH` class works: `ClassLeavesH.rawMono`).
- `optPill` (P): the pill's `+optimize` on `refDH`'s forms (hinted forms now included).
- `inlPill` (no owner), `callee` (I, J).

`ClassLeaves15` (the class leaves of `gap15_plainH`; NO `KIMid`):
- `totalPlainM`, `totalPlainN`, `totalPlainDM` (no owner, H's form): `OptTotal`.
- `kdm` (D, in progress): `KdmMonoSpec` (D's `optInMono_plainD_of`, `readsInMono_plainD_of`).
- `guard` (G): `GuardMonoC` on `NoSixM`: from `StraightA` (`guardMonoC_noSixX`, checked on 7/7
  direct calls and 990/990 samples) or from D's `KeyUndefC` and G's `SDWEndC`
  (`guardMonoC_noSixWX`).
- `hint` (`HintLeaves`): `optIn` (D: `OptIn` of `finishLUCH` on `HintClsB`), `entry` (G, D: the
  guard of `runLCH`: `RunGX` arms for `%11`/`%mean` are not written, `runLCM` fails there),
  `total` (no owner, H's form).

`HaltLeaves15`: `cg` (F; `WidthFin`, a question), `bake` (Q, H2; `bakeEnds_of_drops` with
`bf := bakeFuel`), `root` (no owner).  `FormatLeaves13` (no owner).

WHAT COVERS HINTED ARMS, AND WHAT DOES NOT YET (M16): the contract side (`refDH`,
`ClassLeavesH`, `HintClsB` in `FM15`) speaks of `finishLUCH`.  The leaves that must ALSO speak
of `finishLUCH` before a reached hinted arm is covered end to end:
- K: `GateRest6All` (`dir : DirOk` excludes every hint, misfit 10) needs a hinted twin with
  `dir : HintOkM e.nomm = true` and the link "+compile-unary IS `finishLUCH (envOf ..)
  (sfSnd cod) e.nomm`" (a hinted `unaryFinish_of_rest5` / `unaryOut_of_gate`).  What it needs of
  Q: `comp_run_hint_anaM` (`PartH env (sfSnd cod) msup ctx (XM E msup) n region` against
  `runLCH env (sfSnd cod) true msup`, from `slot? 7 ctx = some compK`, `slot? 52 ctx = some
  cod`, `CodeAna cod`, `HintOkM n`, `HintCallsM env cod ctx E msup n`), used where K's link now
  uses the `DirOk` run link, at `cod := codeNoun flagsOf code` (so `sfSnd cod = snP long`).
- K, I: `UnaryEnvIs14` at `finishLUCH` (the record's `env` and `D.env` give `runLCH` the same
  result: `runLCH` also reads `env.pure`, `env.need` of `%mean` traps, J's `HintTab`).
- J: membership `HintClsB` on real arms (`HintTab`, `FitH` at `Fits bl.less`); 20 of 57 real
  arms today.
- D, G, H: `HintLeaves` (above).
With these, `unaryMid15` uses the hinted twin instead of `dirOk_noHint`; nothing else in
`gap15` changes.  TRACK K's RING CASE (`callLR`, `runLCR`, `runLCMR`; a callee of `%fast`
called through `%jsf` / `%jmf`): `finishLUCM` gets a ring variant; `refDH` must then be built
on it (one more compile function in `RefSideMOnH` and `ClassLeavesH`, the same pattern).

MISFITS still open (11 first: it is the coordinator's priority):
11. NEW (track K's ring finding, integration 887d54eb; `tools/hoon/ringdump.hoon` part B):
    a callee registered AFTER its caller was compiled gets its ring at a `%jets ~` poke
    (not `Hot`), and with no driver `hot-stale` drops nothing, so the cached caller keeps
    `%jmp` / `%jsp` while a fresh compile emits `%jmf` / `%jsf`.  So every leaf that says "a
    cache entry IS the reference compile at the current state" is FALSE after such a poke:
    `CacheOK` (`Ska/PokeModel.lean`, by equality) inside `InvS` / `InvSMI`, hence
    `UnaryCacheOK14`, the `CacheOK` halves of `unaryDire` / `unaryMid15` / `scc`, `jets`,
    `fast`, and the old `cacheKeeps`.  NOT DONE THIS PASS (the ring model is not in this base;
    `CacheOK` is a shared file and the whole poke chain of `Glue/PokeOn.lean` reads it).  The
    exact restatement, under new names:
    - `CacheOKR ref long jets hot c := (∀ b s, Treap.get c.mono b = some s → ∃ s', ref long
      jets hot b true = some s' ∧ RingSame s s') ∧ (the same for `c.nary` at `false`)`, with
      `RingSame s s'` = the blocks have the same erasures (K's `RingSame`) and `s.need =
      s'.need`, `s.nargs = s'.nargs` (the `%full` need comparison and the `nargs` of
      `contract` read them);
    - `InvSR := InvB ∧ CacheOKR`; `CompHypOnR` = `CompHypOn` with `CacheOKR` in `unary`, `scc`,
      `jets`, `fast`; `pokeS_soundOnR`: a cached straight's `BellContract` from its reference
      form's by K's `execEntry_ringEq` (the contract speaks only of how a straight RUNS);
    - `UnaryCacheOKR` (I, K), and `jets` (no owner) now TRUE in the ring case: `%jets ~` keeps
      `CacheOKR` because the new ring changes only erasure-equal ops.
    This replaces the hypothesis `ringFree` / `CodeNoRing` (misfit 9): K's record no longer
    needs the callees ring-free once the cache is compared up to `RingSame` and the reference
    is built on `finishLUCMR` (K's `finishLUCMR_eq` under `RingFreeN` keeps the old case).
    `jets-hot` is empty at every reached state (P, `PGood9`, `reach_hotEmpty`), so no `hot`
    clause is needed.
1. `PokeOther13` (P): a leaf.
4. Left of it: `unaryEnv`, `unaryCache` (K, I); `unaryDire` is now P's `DireGood6`.
6. M16 PLUGGED on the contract side (above); its poke side is misfit 10.  M20 (soft calls)
   keeps its class out.
7. C's contracts are per example.
8. GONE: no `KIMid` in `gap15` (`gap13_fragXPlain`, `classLeaves_plain` keep it: superseded).
9. `CodeNoRing` in K's record is false of the real compiler.
10. NEW: K's `GateRest6All` asks `DirOk` of every key of every `PGood6` state; `DirOk` has no
    hint (`dirOk_noHint`) and real tables have hinted arms, so the record is false of the real
    compiler once a hinted arm is reached.  Owner K (the hinted twin above).
Not used yet: P's `pokeModel_fullReachP12` (`PGood8 := PGood7 ∧ InvK` at reached states):
moving there needs K's record at `PGood7`/`PGood8`.

Toward `SDWEndC` (the `guard` leaf's body-local route): as in 10c.

QUESTIONS TO THE AUTHOR (open): (a) `WidthFin` (F); (b) `split-max` (S).

## 10c. THE HYPOTHESES OF `gap14`, one open leaf each (fourteenth pass, superseded by 10)

`gap14 Ar D hR hP hC hK hH hF : Assembly.Gap libP (liftPoke (enc flagsOf) (pokeS Ar))
(liftInv (enc flagsOf) (InvSMI libP (refD CSet D) I14))` (`Glue/Assemble14.lean`), and
`full14 : Ska.Full`.  MISFIT 4 IS BRIDGED: the pill facts of `CompHyp` are asked only where
the compiler runs.
- `Glue/PokeOn.lean`: `CompHypOn A lib ref I Rd` (`unary`, `answers`, `contract` at `Rd`
  states; `scc`, `stable`, `jetRoot`, `jets`, `fast` at `I` states), `ReachOn` (`I` kept by
  every poke that names no jet; `Rd` at every `I` state and at the state of `%full` after
  `+ska-poke`, at the root), `pokeS_soundOn`, `pokeS_invKeptOn`, `gap_of_armPMOn`,
  `halting_of_cgMPOn`.  The one change of proof: `%full` compares the needs of the first and
  the last state directly (the state in the middle need not satisfy `I`).
- `Glue/PiecesOn.lean`: the contract from pieces asked at the tables of `Tr` only
  (`contractOn_of`, by `refOn Tr ref`, the reference cut down to the `Tr` tables, which lets
  `rawEntry_of`, `optRef_of_total`, `rawOptIn_of`, `keeps_of_optIn` be used unchanged);
  `refD S D`, the reference compiler that IS the model, so that `refMono`, `refNary` are
  theorems (`refMono_refD`, `refNary_refD`).
- The reached states: `I14 st := PokeReach (enc flagsOf st) ∧ InvK libP st.long` (the pill's
  own reachability, and track Q's `InvK`, a theorem: `invK_ana14` from `skaPokeB_soundK` at
  P's root sock); `Rd14 Ar st b := InvK ∧ (PGood6 st ∨ st is the state of `%full` after
  `+ska-poke` from a `PGood6` state and b its root)`; `Tr14 long := InvK libP long`.
  `reachOn14` proves `ReachOn` (`PGood6` from `PokeReach` by K's `pokeReachGood6K`:
  `good6_of_reach14`; `kept` because the pill's poke is the model's, `pokeModel14`);
  `invStart14`.

The hypotheses (record, field, owner, one line each):

`Route14` (CHOICES): `env.he`, `env.threshold`, `env.softSpot`, `env.registerFast`;
`Ar.skaPoke = anaArmP … (anaFuel env regOfP) bf regOfP jetsOfP newOfP` (P's concrete
`regOfP`, `jetsOfP`, `newOfP`: the old leaves `jetsOfGood`, `jetsOfCole` and the shape of
`regOf` are theorems now), `jetRoot`, `optimize`, `sccOf`, `compileUnary = compileUnaryP flagsOf`.

`PokeLeaves14` (`pokeModel`; K's top `pokeModel_fullReachP9U` over `PGood6`):
- `spLeaves` (P): `SpLeavesGood` (`BakeLinkAt`, `TailEndAt`) at `PGood6` states.
- `gate` (K; fields owed by P, I, A): `GateRest6All flagsOf OptTotal`, the record of
  `+compile-unary` at every key of a `PGood6` state.  Its field `noRing : CodeNoRing` is NOT
  an invariant of the real compiler (K: a callee of a compiled bell can have a ring); the true
  restriction is "no callee's ring has a hot driver": owner K for the field, plus a clause on
  `hot` in P's state invariant.
- `restKeys` (K): `UnaryRestKeys6`, the keys of `sure` and `inl` in the returned cache.
- `unaryKeeps` (D): `UnaryKeeps`.
- `otherKeeps` (P): `OtherKeeps6`.
- `other` (P): `PokeOther13`, `%dire`, `%jets ~`, `%fast` are the model's.
Gone since `gap13`: `jetsOfGood`, `jetsOfCole` (P's theorems at `jetsOfP`), `cacheKeeps`,
`sccsIs` (K: from the gate, `unaryCacheKeeps6_of_gate`, `unarySccsIs6_of_gate`).  Track P's
newer top `pokeModel_fullReachP11` (over `PGood7`; leaves `SpLeavesGood8`, `AnaRegsGood`,
`OtherKeeps7`, K's gate) is NOT used: K's `P9U` composes with K's record directly; moving to
`P11` needs `I14 → PGood7` and K's record at `PGood7`.

`CompLeaves14` (`contract`, `invKept`, `halting`, through `CompHypOn`):
- `unaryEnv` (K, I): `UnaryEnvIs14 D`: at a key of a `PGood6` state the `env` of K's record
  gives `finishLUCM` the result `D.env` gives (the compile does not depend on the cache's
  `need` / `sure` beyond `D.env`).  With it and `gate`, `unary` on the `%full` path is proved
  (`unaryOut_of_gate`, `unaryMid14`: the pill's `+compile-unary` IS `finishLUCM` of the key's
  nomm, on `DirOk`).
- `unaryCache` (I, K): `UnaryCacheOK14`, the cache `+compile-unary` returns holds reference
  forms (its `nary` entries from `+compile-scc-in` are `refD`'s).
- `unaryDire` (K, P): `+compile-unary` on the `%dire` path (a `PGood6` state, any bell; K's
  record covers the keys of the state after `+scc-of` in `%full` only, `good6_mid`).
- `scc` (I): `+compile-scc` on the `%dire` path, at `I14` states.
- `answers` (I, rest no owner; `split-max`, S): at `Rd14` states.
- `stable`, `jetRoot`, `jets`, `fast` (NO OWNER): at `I14` states.
- `inFrag` (C, J, K, A): `InFragOn`, every compiled nomm of an `InvK` table is in the class.
- `optPill` (P): the pill's `+optimize` on `refD`'s forms of `InvK` tables.
- `inlPill` (Q, the pill half, no owner): `InlPill libP D`.  `inlAnnot` is PROVED from it
  (`inlAnnot_of_invK`, in `contractLeaves14`).
- `callee` (I, J): `CalleeNeeds` at `InvK` tables.
Gone since `gap13`: `refMono`, `refNary` (theorems at `refD`), `inlAnnot` (Q), `unary` on the
`%full` path (K's record with `unaryEnv`, `unaryCache`).

`ClassLeaves13` (unchanged; `S := CSet` fixed): on `FragX` none (`gap14_fragX`).  On
`PlainCalls`, `classLeaves_plain` asks `KIMid`, which is FALSE (track D, `kimid_false`):
`gap13_fragXPlain` rests on a false leaf.  The corrected `kimidX_noSix : KIMidX S Map NoSixC
env` is proved on all of `NoSixC`; the switch (`RunGX`, `classLeaves_plainX`) is the next step
on this track.

`HaltLeaves14`: `cg` (F: `CgHalts`; F's `passLoop_returns_ws` rests on `KruskalBT`,
`RunHalts`, the closure invariant and the width hypothesis `WidthFin`, a question to the
author), `bake` (Q, H2: `BakeEnds`), `root` (NO OWNER: `RootAnswersOn`, at `I14` states).

`FormatLeaves13` (NO OWNER): `RendRestTonFree`, `SoftTankUnit`, `SkipMsgTonFree`,
`EvalMookSame`.

MISFITS still open (numbers of the thirteenth pass):
1. `PokeOther13` (P): a leaf, the `%dire`, `%jets ~`, `%fast` links.
2. GONE (K's top reads K's record).  3. GONE (`Route14` is P's concrete route).
4. BRIDGED.  Left of it: `unaryEnv` (the cache independence of K's `env`), `unaryCache`,
   `unaryDire` (the `%dire` path has no `PGood6` lemma after `+scc-of`).
5. GONE (`gap14` is at `S := CSet`).
6. M16 (hints) and M20 (soft calls) keep their classes out of `ClassLeaves13`.
7. C's contracts are per example.
8. NEW: `KIMid` is false (D): the `PlainCalls` class must move to `KIMidX`.
9. NEW: `CodeNoRing` in K's record is false of the real compiler (above).

Toward `NskEndC` (the direct-call guard, `MonoCalls ∩ NoSixM`): the frame of `SDW` is
`KSW` / `GrowSD` (`Glue/SplitDefW.lean`: a step relates its states by `GrowSD`, blocks old or
`SDBody`, new `cond` keys at least the old `re`, `re` grows; `sdw_grow`; the combinators of
`KS`).  Left: the primitive steps of `SplitDefBase.lean` (`putBlock`, the allocations,
`+proxy` by `proxy_fresh`) in `KSW`, then `SplitDefRun.lean`'s text with `KSW`, then the arms
of `+mono-try-call` and `callDM`.

QUESTIONS TO THE AUTHOR (open): (a) the WIDTH of the analysis (track F's `WidthFin`: is the
number of branches of the pass loop bounded?); (b) `split-max` in the sweep loop (track S: the
cut fires on real code; S recommends a `sticky` variant; no decision yet).

## 10d. THE HYPOTHESES OF `gap13`, one open leaf each (thirteenth pass, superseded by 10)

This section is the list of the fields of the five records of `gap13`
(`Glue/Assemble13.lean`), on the class `FragX ∪ PlainCalls`
(`gap13_fragXPlain`).  Each item gives the leaf, its owner, its size where
known (cells of the pill by `tools/gen/nouns.py`, or lemmas), and whether it
is CHECKED executably.  The items of the twelfth pass that are not a field
of `gap13` are under "Not a field" at the end.

`Route13` (CHOICES, not leaves): `env.he`, `env.threshold`, `env.softSpot`,
`env.registerFast`; `Ar.skaPoke = anaArmP … (anaFuel env regOf) …`,
`Ar.jetRoot`, `Ar.optimize`, `Ar.sccOf`, `Ar.compileUnary = compileUnaryP
flagsOf`; the shape of `regOf`.  Each is met by the choice of `env`, `Ar`,
`regOf`; no witness of the whole record is written yet.

`PokeLeaves13` (`pokeModel`, section 1):
- P1 `spLeaves` (P): `SpLeavesGood`, i.e. `BakeLinkAt` (`+bake-graph`) and
  `TailEndAt` (the jets, `+ska-cole-update`) at `PGood6` states.  Size: the
  rest of `SpRestAt` (1,120 cells in 12 parts, the loop and the new code
  linked).  CHECKED: `TailEndAt` with `jetsOfP` on 32 pokes is P's running
  step.
- P2 `gate` (K, fields owed by P): `GateRest5` at `PGood6` states (`got`,
  `nomm`, `cole`, `csi`, `agree`, `rest`, `dec`, `top`, `dir`, `envFrom`,
  `noRing`, `ana`, `table`, `callees`).  K's open parts: `LeafQ` restated,
  `GInv`, the cache after a sweep call, r31 (`fld`, a `%6` reading
  `+soft-less`).  Not checked as a whole.
- P3 `jetsOfGood`, P4 `jetsOfCole` (P): the jets read back.  Not checked.
- P5 `unaryKeeps` (D): `+compile-unary` keeps the optimizer's class.
- P6 `cacheKeeps` (K / Q): from the gate in K's [315] (not in this tree).
- P7 `sccsIs` (K / Q): SUSPECT as stated (K, [308]); gone in K's
  `pokeModel_fullReachP5U` ([315], not in this tree).
- P8 `otherKeeps` (P): `%dire`, `%jets`, `%fast` keep `PGood6`.  CHECKED
  (`invdump2.hoon`, 32 pokes, `%cdom` included).
- P9 `other` (P, NEW, misfit 1): `PokeOther13`, the pokes other than
  `%full` are the model's.  Size: `%dire` 122, `%jets` 298, `%fast` 288
  cells.  Not checked.

`CompLeaves13` (`contract`, `invKept`, through `CompHyp`, section 2):
- C1 `refMono` (A, I, K): the whole-subject reference code is
  `finishLUCM` of the code table's nomm.  K's record gives the equality at
  `PGood5` states on `DirOk` (`unaryFinish_of_rest5`); the field asks every
  `InvB` table (misfit 4).
- C2 `refNary` (A, I): the n-ary reference code is `finishLFC` with
  `D.ord`, `D.bake`, `D.inl`.  Size: `+compile-scc` 61, `+compile-scc-in`
  2,519, `+run-shape` 3,284 cells; I's `csi_gate_ranked_soft`, A's
  `rs_cls8`, `rs_done8` (all ten corpus cases).  Misfit 4 as C1.
- C3 `inFragM` (C, J, K): every compiled nomm is in `FragX ∪ PlainCalls`.
  FALSE of the real compiler (hints, memo keys, `%6` with calls).
- C4 `inFragN` (C, J, A): the same for n-ary nomms, nothing baked.  FALSE
  whenever the compiler bakes (M5); in 11 real `%full` pokes no n-ary entry
  bakes.
- C5 `optPill` (P): the pill's `+optimize` is `Ar.optimize` on the
  reference code (`OptLinkOn`, `optLinkOn_optimizeP`; `OptLink` false as
  stated on empty code).
- C6 `inlAnnot` (Q): over EVERY `InvB` state (misfit 4).  `InvBS` is false
  (`invBS_false`); the truthful `inlAnnot_of_inv` needs `InlPill` (every
  branch of `+inlined` linked, `inl_pill_gate`; the `%2` branch 324 cells
  and the cache coherence `InlCohM` left) and `InvBSR` (Q, open: the
  analysis must hand the bake `DetK`).  CHECKED: the bake case on the real
  compiler ([311], 12 subjects); `inlinedM` against `+inlined` (20 pokes).
- C7 `callee` (I, J): `CalleeNeeds` (I's `final_keeps`, J's `NeedsRead`).
- C8 `unary` (A, I, K): `Ar.compileUnary` gives the reference form.
  Misfit 4 as C1.
- C9 `scc` (I): `Ar.compileScc` gives the reference forms.
- C10 `answers` (I, rest no owner): the compile returns.  Under `Ranked`
  the sweep loop ends (`loop_total`); `split-max` (S) may break it.
  CHECKED: 145 SCCs end on the real compiler (`sccstress.py`).
- C11 `stable`, C12 `jetRoot`, C13 `jets`, C14 `fast`: NO OWNER.

`ClassLeaves13` on `FragX ∪ PlainCalls` (`classLeaves_or`,
`classLeaves_fragX`, `classLeaves_plain`):
- K1 `KIMid` (D): the run clause in the `GD` form.  CHECKED: 7 of 7 calls,
  198 of 198 `enumDX` at the end of the top run; 0 failures on 2,856 nomms
  under 7 goals.  D's running step.
- K2 `OptTotalMono (PlainCallsM)`, K3 `OptTotalNary (PlainCallsN)` (H is
  finished, NO OWNER now): the pill's `+optimize` returns on raw code with
  indirect calls.  Track H's proof needs `FragX` because the alias pass
  reads only call-free blocks.  Not checked on `PlainCalls`.

`HaltLeaves13` (`halting`, section 3):
- H1 `cg` (F): `CgHalts` on the fixed pass loop.  `passLoop_returns_k`
  (one component, from `KruskalBT`, `RunHalts`, a push tree) and
  `PassGrowG` are proved; `FinBranch` is entangled with the finiteness of
  the identities.  CHECKED on traces (10,532 cases, 24,460 pushes; largest
  pass count 62).
- H2 `bake` (NO OWNER): `BakeEnds`, the worklist of `+bake-graph`; no
  measure.
- H3 `root` (NO OWNER): `RootAnswers`, the root bell has a whole-subject
  form (the totality of `runLCM` on the analysis's nomms).

`FormatLeaves13` (`libFormat`, `mookFormat`, sections 7, 8), NO OWNER, not
checked:
- F1 `rendRest`: `RendRestTonFree` (`mook.rend.hunk` 99, `mook.rend.spot`
  315, `(soft path)` / `(soft spot)` 148 cells).
- F2 `softTank`: `SoftTankUnit` (27 + 33 + 241 cells).
- F3 `skipMsg`: `SkipMsgTonFree` (`mook.skip.msg` 118 cells).
- F4 `evalMook`: `EvalMookSame` (`eval_mook.battery` 326 cells).

To widen the class (each step adds a union by `classLeaves_or`):
- `MonoCalls ∩ NoSixM` (direct calls): `OptInMono` on `NoSixM` (D),
  `ReadsInMono` (D), `KeyUndefC` (D), `NskEndC` (G; CHECKED: no key is
  split on 2,856 + 7 + 7,920 states).  THIRTEENTH PASS
  (`Glue/NskProxy.lean`): `NskEndC` is a theorem from `KeyUndefC` and the
  frame target `SDWEndC` (`nskEndC_of`, `entryMono_noSixW`), where `SDW`
  says that every split register is defined earlier in its body, or is no
  key and lies below `re`; `+proxy` keeps `SDW` (`proxy_fresh`: its key is
  the old `re`; `sdw_proxy`); the old frame's `SDS` is the first disjunct
  (`sdw_of_sds`).  Left: the `KS` frame re-run with `SDW`, then the
  direct-call arms.  `OptTotalMono` (no owner);
- the n-ary side with direct calls or baked immediates: `GuardNaryC` there
  (G: the map path of `+to-straight`), `OptInNary` (D);
- `%6` with calls: D's `ATS6`;
- hints, soft calls, baking: M16, M20, M5 first (misfit 6).

Not a field of `gap13` (kept from the twelfth pass): M16 (hints, J, Q, G),
M20 and the `+mede` model fix (I), `split-max` (S), `PrintId` (CLOSED),
the state restriction of `CompHyp` (misfit 4, G).

### 2026-12-01: `Reach.poke` narrowed to `Outer` (the author's decision)

`core/Statement.lean`: a reach step by a poke now asks `Outer ovo` (`[%full s f]` or
`[%fast reset p]`) where it asked `¬ Hot ovo`.  A `%jets` poke of any shape, a `%dire` poke
from outside and a malformed ovum are no longer reach steps; the only `%dire` pokes are the
interpreter's own, inside `Top`.  `Hot` and `jets` moved to `lemmas/Hot.lean`
(`not_hot_of_outer`); `reach_model` (`lemmas/Assembly.lean`) is the one lemma that
eliminates `Reach`.  NOT YET DONE: the lemma-side reach relations (`ReachI`, `PokeReach`)
and the poke leaves still speak of every non-`Hot` ovum, so `full17` still assumes the
leaves that serve only the pokes no longer admitted (`JetsSettle9`, `JetsAtom9`, the
malformed ovums of `NonJets9`, the `%jets` half of `PokeDireJets`, `OvumMold` outside
`%full` / `%fast` / `%dire`).  They are to be dropped by narrowing those relations.
