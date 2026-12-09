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
    `+laze-collapse`) gave `loop_total`, `compileSccIn_total` (fuel
    `4·|scc| + |order|·(H+1) + 2`) for the loop with the cap on `sur`;
    SINCE 2026-12-04 (Hoon 2b315ccb, no cap, `+meet-sure`; track I13) the
    end of the loop is the FIELD `ends` of `Ranked`, not a theorem, and
    `compileSccIn_total` returns at `r.fuel st0`; `quiet_clean`,
    `cyc_not_ranked` stand, `loop_total` for any measure; on the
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
    ends: since 2026-12-04 by the field `ends` of `Ranked`, which ASKS for
    it, the proof [251] having counted the ticks before the cap on `sur`
    that the Hoon of 2b315ccb removed);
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

## 10. WHAT IS LEFT: every hypothesis of `full17_inst`, in ONE table (track G7, 2026-12-01)

This section was rewritten from scratch on 2026-12-01.  The text it replaces (the history of each
leaf, pass by pass) is in git at 7ab5490f.  Sections 10a to 10d below are older: they list the
hypotheses of `gap16` to `gap13`, which are still in the tree but are not the top theorem.

### 10.1 The theorem
COORDINATOR, 2026-12-04, AFTER TRACK N7: THE TOP THEOREM `full17_top` TAKES SIX HYPOTHESES
(`hD`, `hO`, `hQ`, `hK`, `hA`, `hT`).  `hG` is gone from `full17_top` (it remains a hypothesis of
`full17_inst`).  Two steps: (1) `hG` AS IT WAS STATED WAS FALSE (10.3 F9): it asked the gate
record at every key of every `PGood6` state, and at a state whose key has no `sccs.cache` entry
the gate writes one while the field `rest` says the map is unchanged.  N7 restated
`GateRest8All fl Cls W` with a class `W` of pairs (state, bell) and the top takes it at
`UnaryRun ArP` (the pairs the poke opens the record at).  (2) At that class `hT.env` asks the
same record, `gateRest8All_of_finTab` (`Glue/GateTableLeaves.lean`), so `hG` was a second copy
of a part of `hT` and `Glue/Top17.lean` passes that theorem.  Nothing is PROVED by the removal:
row 7 of the table below is now a part of rows 18 to 24 (`hT`), and what stands under it is
`GateLeavesAll` (`gateRest8All_of_leaves`: 14 named leaves per pair).  Until the table is
rewritten, read "`hG`" in it as "the gate record under `hT.env`".

N4 (2026-12-04): `hG` AND `hT.env` ASK ONE MORE FIELD.  The records `GateRest8` and `GateRestH` have
the field `inlIs : InlEnt (inlSt st.long.code) st.cache.rest.1 → inl = inlSt st.long.code`: where every
entry of the state's `inl.cache` is the model's nomm of its key, the record's `inl` is the model of
`+inlined` on the state's table.  The binder `∃ inl` stays: `GateRest8All` is asked at every `PGood6`
state, `PGood6` lets `inl.cache` hold any nomm at a key of the table, and with `inl` fixed outright
the record would be false there (its `rest` holds `InlEnt inl` of the cache after `+compile-scc-in`),
so `hG` would be unsatisfiable.  The clause holds at every reached state: `reachInl_of`
(`Glue/PokeDireReach.lean`), with every keeper proved (empty state, `%fast`, the table growth of
`%full`, the gate's own in `%full` and `%dire`).  CHECKED on the compiler by N3 (`tools/hoon/inlcoh.py`,
112,206 checks).  `gateRestAt_inlSt` gives the record at `inl := inlSt ..` under the clause.

N5 (2026-12-04): `OneStat` IS A THEOREM AT THE TABLE (`Glue/OneStatTab.lean`).  For a bell alone in its
SCC with no self call, at the callee's environment `envFinT cf L b` (rings of `call.cole`), the callers'
`envOf CODE COLE T.need T.sure sof` and `inl := inlSt` of the table, `oneStat_tab` gives `OneStat` and
`oneCalleeS_tab` gives the disjunct `OneCalleeS` of `CalleeHSDSw` (the field `table` of `GateRest8` and
`GateRestH`).  Derived from state facts of `PGood5`: the code entry and flag of every callee and trap, no
hot driver, `D c`, `ht c < ht b` at EVERY `ht` with `HtRank` and `HtScc` (`ht_reach`), `envb` reading the
table at the callee, and `SofIsTest`.  LEFT in `table` for that disjunct, all on the table: `OneTabCls`
(the class of the nomm, a need at each callee, the VALUE of the test at each keyless direct call, a
constant at each `%mean`), that the model's compile answers at the table's environment with the table's
need and sure need of `b`, `TrapCalls`, `FinalStillT`, ring nouns in `call.cole`, and `D` holding the
bells of `sccs.cache`.  NOT DONE: the records still bind `env`'s `need`, `sure` and `D` under `∃`, so
the theorem is not yet applied inside a record (it needs the tie `need = T.need`, `sure = T.sure` at
the bells the key reaches, which `FinTabOK.env` gives only at the keyless direct calls of the key).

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
KNOWN FALSE OF THE REAL COMPILER: NOTHING after I9 (2026-12-01); the two statements that were are
repaired, one in the model and one in the statement.  Of the two pill links they left open, I10
(2026-12-01) proved the first (`tm_mean`: the `%mean` branch of `+soft-emit`; `MeanTN` is gone) and
reduced the second (`OneCalleeS.link` is `calleeCompiled_oneS`; open are the gate `+inlined` and
K's run link, `OneRunS`) (10.3).  I11 (2026-12-01): one conjunct of `OneCalleeS` was KNOWN FALSE on
the compiler ("the `code` entry holds the nomm of `+inlined`", 14 of 33 one-bell compiles,
`tools/hoon/onecallee.txt`) and is removed; no proof used it.
(a) `CompLeaves16.scc` (through `SccFinal.nary`) at an SCC with a member whose `+inlined` nomm holds a
DEFERRED `%mean` (the nomm `%mean` with no constant from `+mean-konst`: a `~_` whose trap reads the
subject; input: case `hm3` of `tools/hoon/sccreal.py --hint`, index 16): the soft run now has it
(`+callee-need` of the trap's arm, `%hmp` / `%hme`, `+soft-new` of kind `%mean` with `aux`, the `%mean`
branch of `+soft-emit`), and the model gives the compiler's straight at all 47 compiles of the corpus.
(b) `GateRest8All.table` at a MISS callee alone in its SCC with no self call whose nomm holds a hint or a
direct call (`tools/hoon/onecall.hoon`): the table has the disjunct `OneCalleeS` at the soft model.
F3 was REPAIRED by I8 at every other hint (F3 of I7: every n-ary reference ran a model with no hint case; a
`~/` gate that calls a sibling arm has the arm's `%fast` hint in its nomm, `!:` code a `%spot` at every
node): the soft run `runLCS2` has the hint cases of `+run`, checked block for block (`scc` below).  (Until I6, 2026-12-01, `CompLeaves16.scc` and `callee` were,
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

K14 (2026-12-04) on row 7 and `OneRunS`.  `OneRunS` is still a hypothesis.  A table of every
case of the pill's n-ary `+run` against its link to `runLCS2` is at the head of
`lemmas/Compiler/CompRunSoftChain2.lean`.  It shows that the soft shape `CompRunAtXTS (runLCS2
..)` is proved at `%7`, at `SoftFree` nomms under unproved leaves, at the corpus soft tail
call, and since K14 at three hint cases (dropped static tag, dropped dynamic tag, kept static
tag).  So for a callee whose run has no soft event `OneRunS` needs the class theorem at `mono`
`|` with hints (a pill link still open: the hint parts are now at either `mono`, the direct
call at `mono` `|` is not yet at any model `R`), a model equation `runLCS2 = runLCHR .. false`
on that nomm (a model fact), the gate `+inlined` with `InlKeep` (a pill link still open), and
the cache facts after the run (state facts).  For a callee with a soft event it needs the soft
shape of every case its nomm uses, which is MISSING for most cases.

```
theorem full17_inst (T : FinTab) (F : FinData) {FM : MonoClassH} {FN : NaryClass}
    (hSp : SpLeavesReach envP jetP true false bakeFuel) (hD : DireParts ArP)
    (hG : GateRest8All flagsOf OptTotal)
    (hO : OptRing ArP) (hQ : SndFrame ArP inlP) (hK : ClassLeavesH CSet libP FM FN)
    (hSt : StraightReturns) (hA : CalleeNeedsAlloc (UnaryRunAt ArP))
    (hT : FinTabOK T F FM FN (TabReach ArP)) : Ska.Full
```

It is in `lemmas/Glue/Instance17.lean`, and it is `full17` (`lemmas/Glue/Assemble17.lean`) at the
concrete arms `ArP` (every arm is P's model or the pill's gate read back, `route17`) and the
concrete data `DOf T`.  Its axioms are `propext`, `Classical.choice`, `Quot.sound`.  `Ska.Full` is
the statement of `core/Statement.lean`.

Three things in it are parameters and not hypotheses.
- `T : FinTab` is the final data of the SCC loop per table, `jets-hot` and bell (`need`, `sure`,
  `sof`, `ord`, `pes`).  A MODEL OF IT EXISTS since 2026-12-01 (track M): `tabOf cf`
  (`Glue/TabOf.lean`), the loop model `compileSccIn` on the SCC of the bell at the table of the
  bells below it, with the sweeps' compile modelled (`runShape`, `lazeCollapse`, `lazeMay`,
  `Ska/RunShape.lean`); `cf` is the fuel of `+inter2-collapse`, and the table is the one at
  `jets-hot = ~` with no ring.  CHECKED against the compiler (`tools/hoon/tabdump.py`,
  `Ska/TabModelCheck.lean`): need, sure need, `ord`, pessimized need and inlined nomm at 241 keys of
  73 one-poke tables and at 1133 keys of the 152 tables of 31 runs of up to 6 pokes; it is NOT
  evaluated at `ream`.  The theorem is still stated for every `T` that satisfies the record `hT`:
  no field of `hT` is proved at `tabOf cf` without a named hypothesis (rows 14 to 24 say which).
- `F : FinData` is the data of the pill's final pass (track I).
- `FM`, `FN` are the contract classes of whole-subject and n-ary code.  `hK` and `hT.inFrag`
  tie them: `hK` alone holds at the empty class and `inFrag` alone at the full one.

The words used in the column "asked at".
- REACHED: a state `st` with `PokeReach (enc flagsOf st)`.  The steps of `PokeReach` are the
  issued pokes only: `%full`, `%fast`, and the interpreter's own `%dire`.  Nothing is assumed of
  a `%jets` poke or of a noun that is no ovum.  At a reached state `jets-hot = ~` (`PGood9.hot`).
- `I14 st`: reached, and `InvK libP st.long`.  `I17 st`: `I14 st` and `PGood9 OptTotal st`.
- `Rd17 ArP st b`: where the compile step runs.  It is a reached `PGood6` state at any bell, or
  the state of `%full` after `+ska-poke` from one at the root bell, with `jets-hot = ~`.
- `UnaryRun ArP st b`: an `Rd17` state after `+scc-of` put its `sccs`.  This is where the pokes
  run `+compile-unary`.  `UnaryRunAt ArP st` is `∃ b, UnaryRun ArP st b`.
- `TrOf (Rd17 ArP) L j h`: `L`, `j`, `h` are the table, jets noun and `jets-hot` of an `Rd17` state.
- `TabReach ArP L`: `L` is the table of a reached state, or of `%full` after `+ska-poke` from
  one.  Every field of `hT` carries this premise on its table.

### 10.2 The table

Status words.  PROVED AT A WITNESS: a Lean theorem gives the hypothesis at some input.  CHECKED:
a test on the real compiler passes, and the test is named.  BELIEVED: no test and no proof, and
no known counterexample.  KNOWN FALSE: a counterexample is named.  SUSPECTED FALSE: the
counterexample is read off the definitions and was not run.  OPEN means that no proof exists.

| # | hypothesis | what it says, in one line | asked at | owner | status | reduces to, or the next step |
|---|---|---|---|---|---|---|
| 1 | `hSp.leaves` (`SpLeavesAt8`) | The pill's `+bake-graph` is the model `bakeGraph` (`BakeLinkAt`), and the jets tail of `+ska-poke` gives `jetsOfP` and `newOfP` (`SrEndAt`). | Reached `PGood9` states, with the route's `jetP`, `fold = &`, `frozen = \|`, `bakeFuel`. | P | PROVED by P17 (2026-12-01): `spLeavesReach17 : SpLeavesReach envP jetP true false bakeFuel` (`Glue/PokeLeaf17.lean`), no hypothesis; `full17_inst T F spLeavesReach17` type-checks, the argument `hSp` is still in the statement of `full17_inst` (the edit of `Instance17.lean` is the coordinator's).  The gate `jetted` (`jetLinkAt_of`, `Compiler/PokeLinkJetted.lean`; `+cole-match` returns on tidy bells, `coleMatchP_some`, `Compiler/PokeLinkColeTotal.lean`), `SrEndAt` (`srEndAt_jetsOfP`, `Compiler/PokeLinkSrEnd.lean`).  `JetLinkAt` is asked at the bells with a tidy code requirement only: the worklist slams the gate on site bells of datums (`bgInv_stepInv`, `pokeBakeOK`).  CHECKED before the proof: `tools/hoon/jettedmodel.hoon`, the gate against `jetP` written apart at the 18 `%full` pokes of `hotempty.hoon` (1 to 21 bells per poke, `call.cole` not empty from the fourth on): `%diff 0`, no crash, every bell and template tidy.  Before P17: `BakeLinkAt` CHECKED on the pill's library (`bakehalt-same.hoon`, 219 runs `%same`; `sprestdump.hoon`, 21 of 21), a theorem from `JetLinkAt` since P16 (`Compiler/BakeStep.lean`, `Compiler/BakeFinal.lean`, `Hoon/TailCall.lean`, `Glue/BakeLeaf.lean`), the pieces since P14 and P15 (`Compiler/BakeCut.lean`, `BakeLink.lean`, `BakeTouch.lean`, `BakeKnow.lean`; `knowGo_ten_zero` is on no nomm of the compiler). | Nothing.  Note 10.4 (b) has the map of the cores of `+bake-graph`. |
| 2 | `hSp.regs` (`AnaRegsGood envP`) | The model of the analysis keeps `RegsOK` and `NewOK` of the registrations. | The model alone. | P, F | PROVED by P17 (2026-12-01): `anaRegsGood_pill` (`Compiler/RegisterFastPost.lean`), a part of `spLeavesReach17`.  F's `allRG` reduces it to `+register-fast` (`anaRegsGood_of_fast`, `Compiler/PokeLinkAnaRegs.lean`); `NewOK` by F's abstract run (`regFast_keeps_new`); `RegsOK` by `regFast_keeps_ok`, from `regFast_post`: the returns of the pill's gate on any two socks, the path it registers at a non-empty list of atoms.  STATEMENT CHANGED: `RegsOK` asks the elements of `root` and `batt` to be non-empty lists of atoms where it asked cells; with cells only the gate does not keep the path keys of `core` (the key is `[label i.past]`, `i.past` an element of `root` or `batt`, lines 1178 to 1199; READ, not run).  CHECKED: `%relu 0` of `jettedmodel.hoon` at the 18 pokes (root registrations only in that corpus). | Nothing. |
| 3 | `hD.unaryKeeps` (`UnaryKeeps ArP OptTotal (UnaryRun ArP)`) | `+compile-unary` returns a straight on which `+optimize` is total, and keeps that class in both caches. | `UnaryRun` states. | D | CHECKED for the pill half, that `+optimize` returns (`direoff.hoon`, `plantcache.hoon`).  The model half cannot be run in Hoon.  OPEN. | It would follow from `OptTotalRing` (owner H, a definition in `Glue/PokeDireReach.lean`, not proved and not a hypothesis), the raw tie `CacheOKRaw` for added `nary` entries, and row 21.  That derivation is not written.  See note 10.4 (c). |
| 4 | `hD.restKeys` (`UnaryRestKeys6`) | In the cache `+compile-unary` returns, every key of `sure.cache` is a bell and every entry of `inl.cache` is a nomm at a key of the table. | `UnaryRun` states, at a key. | K | CHECKED (`direoff.hoon` `%mkey`, `%nkey`, and `plantcache.hoon` `%keys`).  OPEN. | It is `KeysR code` at the gate's cache (`restKeys_iff`).  It closes in a few lines once the SCC files export what note 10.4 (a) lists. |
| 5 | `hD.leaves.naryCls` | The same as row 3 for `+compile-scc` at the SCC of a key. | `UnaryRun` states, `jets-hot = ~`, at a key. | D | As row 3. | As row 3. |
| 6 | `hD.leaves.naryKeys` | The same as row 4 for the cache `+compile-scc` returns. | As row 5. | K | As row 4. | As row 4. |
| 7 | `hG : GateRest8All flagsOf OptTotal` | At every key, SOME record of K's gate holds: `+compile-scc-in` on the key's SCC returns, the needs and sures of the environment are those of the cache after it, the nomm is in the class of the run (`DirOk` or `HintOkM`), and every callee the run compiles is in the table of callees with a model of its compile. | EVERY `PGood6` state with `jets-hot = ~`, at every key.  This is wider than the reached states. | K | CHECKED at reached states for three fields of the hinted half: `hint`, `means`, `callees` hold at all 206 hinted keys (`hintcalls.hoon` `%rec`).  Of the other fields, `csi`, `agree`, `rest`, `dec`, `ana` are CHECKED at reached states as far as execution states them (X1, 2026-12-04, `tools/hoon/gatefields.py`: `+compile-scc-in` returns from the state's cache, from the cache without the SCC, and from an empty one; the `nary` and `sure` keys agree; `nary` is closed under `sccs`; `sccs`, old `inl` entries and `mono` are unchanged; every direct callee and trap of a code entry has an entry: 116 states, 2,648 keys, 7,944 compiles, none fails; not stated: the `FolMade` clause of `ana`).  `top` and `table` are BELIEVED: they are about the pill's Nock at gates of `+compile-scc-in`, not about a value the compiler returns, and execution states of them only what `TabModelCheck` and `sccreal.py --hint --one` already check.  UNKNOWN at an unreached `PGood6` state, where the cache is arbitrary.  `table` was KNOWN FALSE until I9 (2026-12-01) at a key that calls, with no cell memo key, a callee that is not in the cache after `+compile-scc-in` (a MISS of K11: the n-ary run inlined it and the whole-subject run compiles it), that is alone in its SCC, does not call itself, and whose `+inlined` nomm holds a hint OR a direct call: `OneCalleeA` asks `SixOk` of that nomm and the plain run `runLC`, the other disjunct asks an SCC that goes through the loop.  RUN ON THE COMPILER: `tools/hoon/onecall.hoon` (output `onecall.txt`), 4 witnesses at 4 keys, 3 of them hint-free (`[%full 5 (cn 31)]`, `[%full 5 [4 (cn 32)]]`, `[%full 5 [(cn 33) [0 1]]]`, `[%full 5 [11 %bout (cn 34)]]`: the callee `(cl n)`, a non-recursive arm that calls a loop; its nomm holds one direct call and no hint), and `ho1` of `sccreal.py --hint` for a hint.  REPAIRED IN THE STATEMENT: the first disjunct of `CalleeHDS` / `CalleeHSDS` / `CalleeHSDSw` is `OneCalleeA` OR `OneCalleeS` (`Compiler/CompSccOfSoft.lean`): the soft final pass `finishLFCS2` answers on the callee's nomm with the need the environment reads (CHECKED on the compiler at the one-bell compiles of `ho1`, `ho2`, `ho3`: `finOkH = 0`).  Since I10 (2026-12-01) the pill link of that one-bell compile is a THEOREM, `calleeCompiled_oneS` (`Compiler/CompSccOfSoftOne.lean`: `csi_gate_one_soft` is the pill's gate on `[b ~ ~]`, the end `calleeOne_putD` is shared with `calleeCompiled_oneKD`), and the disjunct asks instead: the model's facts of the callee's compile (the run `runLCS2` answers, `+shape-collapse` at some fuel, no argument left, the registers, `+sure-of` gives what `env` reads, `finishLFCS2` gives `st`, `env` reads its need), the rings of the callee's environment are ring nouns and those of `call.cole`, and `OneRunS` at every `(P, Pf)` that does not hold the bell.  `OneRunS` is what is OPEN: the gate `+inlined` at the miss cache returns the nomm (track A: linked for `pure` and `indPure` nomms only), and K's threaded run link `CompRunAtXTS (runLCS2 ..)` holds from the entry state with `QK` after it (the conjunct of `MemDoneCallS2` at `S = [b ~ ~]`).  I11 (2026-12-01): the conjuncts of `OneCalleeS` are CHECKED on the compiler one by one at the 33 one-bell compiles of `sccreal.py --hint` (with a hint, with a soft call, with a direct call): `tools/hoon/sccreal.py OUT --hint --one` (output `onecallee.txt`: the SCC is `[b ~ ~]` and `sccs.cache` holds it, `inl.cache` holds the nomm, `b` is missing in `nary.cache` and `sure.cache` after the run, the need and the `sure` entry read after the case are the straight's and `sur`, 33 of 33 each) and `oneConj` of `Ska/SccLoopHintCheck.lean` (the run answers with the compiler's `laz`, `o`, `soft.gen`; `shapeCol` is `+shape-collapse`; no argument left; `ned-final`; `+sure-of`: all 47 compiles).  ONE CONJUNCT WAS KNOWN FALSE and is REMOVED: "the `code` entry of the bell holds the nomm" at 14 of the 33 (`=(nomm nomm:(~(got by code.long-ska) b))` is `|`: `+inlined`, line 3352, puts a small one-bell callee in; e.g. case `ho2`, the bells with mugs 334674293 and 1759881920); no proof used it.  NOT checked by execution: the rings (`call.cole` is empty in the corpus; `rinOk_cole17` proves them at an `I17` state) and the pill relation `CompRunAtXTS` itself. | `OneRunS`: the gate `+inlined` on a nomm with hints or direct calls (A's `inl_gate_fuel` is the general link, at `InlCoh` caches), and K's run link `CompRunAtXTS (runLCS2 ..)`, which has no hint case yet.  Then restrict the hypothesis to `UnaryRun` states, as rows 3 to 6 are.  Its users `reach9_of` and `pokeDire_of` are in the poke files. |
| 8 | `hO : OptRing ArP` | For two straights with uniform rings that are equal up to rings (`RingSameN`), the two outputs of `+optimize` are `SameO`. | ALL such pairs of straights.  This is wider than the compiler's image. | H | CHECKED on the compiler's own straights (X1, 2026-12-04, `tools/hoon/ringmove.py`): 2,701 pairs of cold compiles of one key under two `call.cole` that are equal up to rings and not equal, both uniform (`+coerce-soft` ends, soft tries and memo calls among them), and every pair of `+optimize` outputs is equal up to rings; before it `optring.hoon` (2026-11-28: 70 generated pairs, 20 real ones, and the non-uniform pair that breaks the statement without `RingUniform`).  OPEN.  Where the pill's `+optimize` crashes `optimizeP` is the identity, so the leaf also says that it crashes on both or on neither. | No theorem moves the pill's `+optimize` across `RingSame` yet.  `OptTotalRing` (row 3) is its sibling. |
| 9 | `hQ.mono` (`SndFrame.mono`) | After `+ska-poke`, `+sound` of the new table gives the same whole-subject hinted code (`finishLUCH`) on the table's hinted nomm of an old bell. | `I14` states, every environment. | Q | CHECKED (X1, 2026-12-04): on the models, `finishLUCH` with `+sound` of the new table against the old one's at the 60 hinted old keys of 121 steps, seven environments (`Ska/SndFrameCheck.lean`: 420 comparisons, no difference; 371 fail with `+sound` constant false); on the compiler, `+sound-far` pointwise on the table before and after 102 `+ska-poke`s at the sub-nomms of every old key (`tools/hoon/gatefields.py`: 786,384 queries, no difference).  Its consequence is CHECKED: `stable.hoon` finds every cache entry equal to a cold compile after each of 50 pokes (1,394 pairs).  OPEN. | It follows from "`+sound` reads the nomms of the bells a nomm calls, which for an old bell are old" and a congruence of the run in `snd`.  That congruence does not exist. |
| 10 | `hQ.nary` (`SndFrame.nary`, NEW in G7) | The same for the n-ary soft model `finishLFCS2` on the nomm `inlP` gives for an old bell.  The run asks `+sound` at the branches of a `%6` under `%next`. | `I14` states, every environment, shape and finish. | Q | CHECKED (X1, 2026-12-04): `finishLFCS2` with `+sound` of the new table against the old one's at 778 old keys of 121 steps, seven environments (five not the compiler's), two finishes (`Ska/SndFrameCheck.lean`: 10,892 comparisons, 7,138 where both answer, no difference; 572 fail with `+sound` constant false), and the pointwise test of row 9.  OPEN. | As row 9.  It is used only by `softR_poke_moves`. |
| 11 | `hK : ClassLeavesH CSet libP FM FN` | The contract of the compile on the classes: raw code of a class nomm meets the contract (`rawMono`, `rawNary`), is in the optimizer's invariant (`optInMono`, `optInNary`), has the right entry (`entryMono`, `entryNary`), and `+optimize` is total on it (`totalMono`, `totalNary`). | Every `snd`, environment and needs under the class premise. | C, D, G, H, J | OPEN.  This and row 21 are the open contract of the compile.  For the classes `FM15 CSet libP HintClsBX`, `FN15 CSet libP` the raw contracts are PROVED (`rawMonoH_hintClsX`, `rawMonoH_frag0B`). | `classLeaves15_of` reduces it to `ClassLeaves15 CSet libP HintClsBX`: `totalPlainM`, `totalPlainN`, `totalPlainDM` (H), `kdm` (D), `guard` (G), `hint` and `frag0` (D, G, H).  README Gaps 12 item 12 has what is outside `Frag0`. |
| 12 | `hSt : StraightReturns` | `+to-straight` returns on what the whole-subject run on `%done` and `+kerf` leave, for a nomm of the class `RunPre`. | The model alone: no state and no table. | T | PROVED by T5 (2026-12-01): `straightReturns : StraightReturns` and `runEnds : RunEnds` (`Glue/Answers17.lean`), no hypothesis.  GONE from the top theorem at the merge (coordinator, 2026-12-01): the field `ReturnLeaves17.straight` and the argument `hSt` of `full17_inst` are removed, `unaryReturns17` passes `straightReturns`.  CHECKED before the proof on a wider driver (`tools/hoon/bgcheck.py --gen`): 660 formulas (the phase F formulas with a static and a dynamic `%11`, `%mean` with a constant trap and with a trap over the subject, `%12`, a direct call of an arm that calls itself, so that `+inlined` leaves it, and `[0 0]`, at the top, before the fork and in the branches), 65,534 runs in mode `%run`, 1,476 of them of a direct call: every made label has a block, every jump's block is there, no cycle of passed blocks, an end that is not a `%hop` stays, a passed block that was there keeps its target or hops to a block that is not a `%hop`, before and after every run, no violation.  The clause "bodies do not shrink" of T4's check IS violated (28 runs: `+insert-hop` moves the ops of a lazy block), and nothing rests on it. | Nothing.  T4: `+to-straight` returns under one block statement (`Ska/StraightTotal.lean`), the run keeps `BG`, `+kerf` and `+chase` after it (`toStraight_of_run`).  T5: `Up` keeps the complete graph `GX` (every made label has a block, the chains of passed blocks end); only `+oo` breaks it, so `+fork` runs on `Up g g' NoG` between `+oo` and the fill, with what it fills and the ending chains as conjuncts of `forkLoop_ret` / `forkForks_ret` / `forkBonds_ret` (README Gaps 34 item 11). |
| 13 | `hA : CalleeNeedsAlloc (UnaryRunAt ArP)` | Every need K's record has for a callee of a key's run passes the two asserts of `+need-ord-alloc-regs` (`Comp.OrdAlloc`). | `UnaryRun` states, every record of K's gate. | T, I | CHECKED: `ordalloc.hoon`, every need of `nary.cache` and `mono.cache` after every poke, 341,166 needs, none fails.  X1, 2026-12-04, `tools/hoon/gatefields.py`: the same two asserts where that test has no case, at the entries whose need is `need-pessimized` (28 pessimized bells) and after cold compiles: 8,411 needs, none fails.  OPEN. | An invariant "every need of `nary.cache` is `OrdAlloc`" kept by `+compile-scc-in`, read through `NeedRead` of K's record.  No field of `PGood6` says it. |
| 14 | `hT.env` | Some record of K's gate holds at an environment whose needs, at the direct calls of the key with no cell memo key, are `T.need`. | `UnaryRun` states. | K, I | CHECKED: `unaryenv.hoon` `%run`, the warm run against a cold cache at the same table gives the same code (67 of 67) and needs (36 of 36).  OPEN.  No known counterexample since I9 (with row 23 it was false at a caller of a hinted n-ary member, F3, 10.3). | It says that the needs are a function of the table and not of the cache's history.  The model of `T` exists (`tabOf cf`, 10.1); the agreement clause of K's records (`henv`: the environment reads the model's final need and sure need at the members) is PROVED at it, by definition (`tabOf_agree`, `tabOf_below`, `Glue/TabOf.lean`).  OPEN at it: K's gate at that environment (`Ranked` of the table's configuration, `SweepLeft`, `MemDoneCallS2`, `OneRunS`).  CHECKED: two histories of compiles per table give the same data at every key (`tabdump.py --hist`: 241 keys one poke, 1186 keys across pokes, 1273 keys of `ream`; no difference). |
| 15 | `hT.means` (`MeanCalls`) | The trap of every constant `%mean` of an entry is among the `calls` of the entry. | The table of a `UnaryRun` `PGood6` state. | P | CHECKED: `meancalls.hoon`, 60 of 60 traps after 52 pokes, none missing.  OPEN. | It should be a clause of P's `PGood4` beside `InfoCalls`.  Note 10.4 (d) states the clause and the keep lemmas. |
| 16 | `hT.cache` | `+compile-unary` keeps `CacheOKR` at the reference `refS (DOf T)`. | `UnaryRun` states, at a key. | I, K | BELIEVED.  No known counterexample since I9: the soft reference answers at a hinted bell (I8) and at a deferred `%mean` (I9), F3 of 10.3. | I's and K's cache leaf, open.  It does not depend on how `T` is defined; at `tabOf cf` it waits on the same links as row 14. |
| 17 | `hT.fin` (`SccFinal ArP F`) | Every entry the pill's `+compile-scc` adds to `nary.cache` is the soft model `finishLFCS2` at the final pass's data `F`, pessimized finish included. | `I17` states. | I, K, A, P | BELIEVED: no known counterexample since I9.  F3 (10.3) is repaired in the model: the hints (I8) and the deferred `%mean` (I9), CHECKED on the compiler, the whole straight, at the 47 `%done` compiles of `sccreal.py --hint` (`Ska/SccLoopHintCheck.lean`: `finOkH = 0` at all).  The pill link of `+coerce-soft` is proved (`cos_gate`).  OPEN.  Since I10 (2026-12-01): the `%mean` branch of `+soft-emit` (line 5411) is LINKED (`tm_mean`, `Compiler/CompSccLoopSoftTryMean.lean`), so the gate `finish` (`FinGateS2`, `finGateS2`) has no premise `MeanTN` any more, and none that the registers of the baked need are a run (`isRun`: `+to-straight` is `tsAny_holds`); `MemDoneCallS2` lost both conjuncts.  The final fold carries the entries: `fin_scc_entries` (`Compiler/CompSccLoopDoneEntries.lean`) gives, after the pill's `final` on the soft model, `FinEnt` at every member of `map-local`.  Since I11 (2026-12-01) `SccFinal` IS A THEOREM FROM NAMED LEAVES: `sccFinal_of_cases` (`Glue/SccFinalOf.lean`), for any `F`, `I` and a route whose `+compile-scc` is `compileSccP flagsOf` (`ArP`: `rfl`), from `SccCase` at every state of `I`: the HIT is proved (`sccGate_hit`, `csi_hit`), the decode is proved (`sccFinal_of`), the LOOP is proved from `LoopHyp` (`sccGate_loop`: `csi_gate_ranked_soft2F` at the invariant `doneInvS2`, threaded through every gate above `fin_scc_gate` as `DoneInv`; `soft2_entries`; `UniSpec`), and `FinEnt` pins the shape and the finish of the compile (`FinAt`, `pesOf`).  It is NOT used by `full17_inst` (no edit of `Instance17.lean`). | LEAVES of `sccFinal_of_cases`: `LoopHyp.ranked`, `sweepMay`, `sweepMust`, `doneCall` (the gate's own), the side facts of the sample, `fdata` (`F` admits `FinAt`'s data; `FinS2 D` is the smallest), `nested` (the entries nested compiles write, `mono.cache` kept: `RK` with the content of nested writes), `SccCase.one` (the one-bell compile: `csi_gate_one_soft` with `OneRunS`), and, before `FinTabOK.fix` can hold at `FinS2 D`, the state of the pass in `DoneInv.I`.  README Gaps 21.22 (11).  The older text: Thread the list-indexed invariant of `fin_fold` / `fin_scc_gate` above `fin_scc_gate` (`trap_loop`, `csf_fix_loop`, `csi_gate_loop`, `csi_gate_loop_d` / `csi_gate_ranked` with their `mlstr.py` copies, `csi_gate_ranked_dec`, `csi_gate_ranked_soft2F`), then `UniSpec`, the hit, the decode, `RK` with nested writes; the gate's own hypotheses (`Ranked`, `SweepLeft`, K's run link in `MemDoneCallS2`, `hans`).  README Gaps 21.22 (10). |  [M3:] Thread the list-indexed invariant of `fin_fold` / `fin_scc_gate` above `fin_scc_gate` (`trap_loop`, `csf_fix_loop`, `csi_gate_loop`, `csi_gate_loop_d` / `csi_gate_ranked` with their `mlstr.py` copies, `csi_gate_ranked_dec`, `csi_gate_ranked_soft2F`), then `UniSpec`, the hit, the decode, `RK` with nested writes; the gate's own hypotheses (`Ranked`, `SweepLeft`, K's run link in `MemDoneCallS2`, `hans`).  README Gaps 21.22 (10).  A candidate `F` at the model of `T` exists: `finT cf` (`Glue/TabOf.lean`, the model's final data); it is not linked to the pill's final pass. Since I14 (2026-12-04, pill of Hoon 2b315ccb): the invariant of the final pass reads the model state (`DoneInv.I s0 done st ML`), so `FinS2 D` and `LoopHyp.fdata` speak of the state the model's final pass reaches from the state the sweeps left (`PassEnt`, `passAt`); what `fix` (row 18) asks of this `F` is the named leaf `FinBridge` (`Glue/SccFinalBridge.lean`, `fix_of_bridge`), a statement of the models alone; the 18 side facts of the sample are DERIVED (`loopSide_of`, `Glue/SccFinalSide.lean`) from `AgreeIP`, `RK`, `SccsGood`, the `sccs` entry and `call.cole`; the one-bell gate fact is decoded (`sccGate_one`) from the value `csi_gate_one_soft` gives.  LEAVES LEFT: `ranked` (with `ends`), `loop`, `sweepMay`, `sweepMust`, `doneCall`, `fdata`, `nested`, the hypotheses of `csi_gate_one_soft` (`OneRunS`), `FinBridge`.  EXECUTED on the new compiler: `sccloop.py` prints the committed `SccLoopData.lean` byte for byte (the guards `traceOk`, `bOk`, `detOk`); `gatefields.py --set seq` and `--set pess`: 1540 + 39 keys, three caches each, every field passes. |
| 18 | `hT.fix` | The final pass's data is `T`'s: the nomm is `inlP`, the shape is `T.ord`, the pessimized need is `T.pes`, and the environment is the table's at `T` at the direct calls. | `I17` states. | I, G | CHECKED in its consequence: `sccwrites.hoon`, 7 SCCs at three caches each give the same straights.  OPEN.  Since I9 the field also asks the environment's NEED at the trap of every `%mean` of the nomm (`Comp.trapBells`, the third clause of `EnvOn` at `mono` `|`: the deferred `%mean` reads `+callee-need` of the trap's arm) and that those traps are reached; the traps are among the entry's `calls` (`meancalls.hoon`, 60 of 60, 21 without a constant). | It is the fixed-point condition of the loop.  PROVED AT `tabOf cf` with `F := finT cf` FROM NAMED HYPOTHESES (`tabOf_fix`, track M2): (L1) `FinalStillT`, the final pass moves no entry; the table answers at the bell; the bell is in its own SCC list; `CalleeOf` at every direct call and trap of the inlined nomm (a fact on `+inlined`, open).  L1 follows (`finalStillT_of`) from `Hyp.kidsOnly` on `%must` (`cfgT_kidsOnly`, proved given that the calls of the inlined nomm inside the SCC are `kids`) and the shape equation at the final views, which `shape_of_collapse` reduces to `CollapseAgree` (`+shape-collapse` of the lazy need of `+run` is `+laze-collapse` of the `laze` of `+run-shape`).  `CollapseAgree` is PROVED (track M3, `collapseAgree_frag`, `Ska/CollapseRun.lean`) where the member's nomm is built from cons, `%0`, `%1`, `%2` with no known callee, `%3`, `%4`, `%5`, `%7`, `%10`, `%12` only, and OPEN at the direct `%2`, `%6`, the hints `%11` and `%mean` (README Gaps 35 (h)).  L1 is EXECUTED: the compiler's own assert `%shape-moved` (lines 3603 to 3610), switched on in `tabdump.py`'s `lib-assert.hoon`, fires nowhere on the 73 one-poke cases, the 31 runs and `ream`; in the model the same test is code `7` of `keyOk` (`Ska/TabModelCheck.lean`), which occurs at no key.  Track M4: L1 itself for an SCC whose members are in the fragment `simFrag false` (no hint, no `%mean`, no keyed call, `%6` under `%done` / `%pick` only), from named hypotheses (`finalStillT_frag`: `hin`, `CallsOK`, both compiles answer); 49 of the 113 loop SCC members of the one-poke corpus meet the nomm test and the soft-free test (`Ska/CollapseCheck.lean`). |
| 19 | `hT.agree` (`SoftAgree`) | Where the ring reference and the soft model both answer and nothing pessimizes, their codes are `SameO`. | `I17` states. | R | CHECKED (X1, 2026-12-04, `Ska/SoftAgreeCheck.lean`): both models evaluated at the compiler's dumped data; where both answer (87 + 191 table keys, 617 over all 152 tables; 79 `%done` compiles; the 8 ring roots and 10 memo roots) they give the SAME straight, and the ring model never answers alone.  OPEN. | A success-conditional simulation of `runLCMR env false` by `runLCS2`, one induction over the nomm.  It does not follow from `ringsS` alone. |
| 20 | `hT.naryReturns` (`NaryReturns ArP (refS (DOf T)) (TabReach ArP)`) | Where the reference has an n-ary form and `nary.cache` has none, `+compile-scc` returns and its map holds the bell. | `Rd17` states. | I | CHECKED: `answers.hoon`, `%dire` without `mono` at every key returns.  OPEN.  Since I8 / I9 it is asked at hinted members too (the soft reference answers there). | The totality of the SCC loop. |
| 21 | `hT.inFrag` | Every nomm the no-ring reference compiles is in the classes `FM`, `FN`, with the needs of `refS`. | `TrOf (Rd17 ArP)`. | C, J, K, A | BELIEVED on the classes' nomms.  OPEN, with row 11. | `inFragOnH_of_rest` (`Glue/InFragPure.lean`) leaves the nomms that are not `pure` and `shapeOK`.  C18 (README Gaps 12 item 12 (w)): the premise on the registers the fills read is one predicate (`NedOK`, kept registers `KeepN`) in the four `sem`s and the fronts; its sure-register disjunct `SuOf` is OFF until the cons, `%6`, the six tail steps of the old tower and `FrontSG` keep the sure registers (65 marked uses: `SuOf.off`, `NedOK.two`, `keepN_suOf`, `keepN_to_cut`); C19 (item 12 (x)): `%6` in both relations and the `%next` steps of `%3` / `%4` / `%5` now keep and pass the sure registers with no temporary lemma (the six tail steps of the old tower are over any kept sets; the copy block keeps the merged need, `copy_okR`; `SureApart` of the classes is what the fills need); `SuOf` is still OFF, 22 marked uses are left in 8 files: the cons, the unary steps and the leaves under `%done` / `%pick`, `FrontSG`; `shapeOK` is unchanged. |
| 22 | `hT.optPill` | The pill's `+optimize` returns, and decodes, on the forms of the no-ring reference `ref0 (DOf T)`. | `TrOf (Rd17 ArP)`. | P | BELIEVED.  OPEN. | Totality of `+optimize` on the model's forms: rows 11 (`totalMono`, `totalNary`) and 21. |
| 23 | `hT.callee` | The needs `T` gives to the calls of a bell are the needs of the reference's n-ary forms.  This equation pins `T.need`. | `TrOf (Rd17 ArP)`. | I, J | BELIEVED.  No known counterexample since I9 (with row 14 it was false at a caller of a hinted n-ary member, F3, 10.3). | The fixed-point equation.  At `tabOf cf` it is blocked by L1 (row 18) and by L3: the soft model's finish answers at the final data, and the need does not depend on the rings (CHECKED at the 3 keys of the one-poke corpus with a ring in `call.cole`, `Ska/TabModelCheck.lean`; not proved). |
| 24 | `hT.frame` (`FrameTab`) | `+ska-poke` keeps `T.need` and `T.sure` at the bells an old bell reaches, and `T.sof`, `T.ord`, `T.pes` at the old bell. | `I14` states, old bells. | G, I | BELIEVED.  Its consequence is CHECKED by `stable.hoon`.  OPEN. | The loop's frame.  At `tabOf cf`: the `sof` part is PROVED as stated (`tabOf_frame_sof`, track M2), because the table's test is MASKED to the bells the bell reaches (`sofT`, `sofMask`); that the masked test is the compiler's test at every argument a compile passes is EXECUTED only (the check of 10.1 evaluates the masked test and gives the compiler's data at every key).  The `need` / `sure` / `pes` parts follow from the frame of one SCC's run (`tabOf_frame_of`, hypothesis `hrun`: open, it needs the congruence of `+sound-far` and `+hinted` in the code table and Q's `SndFrame.nary`); `ord` is open.  CHECKED across pokes: `tabdump.py --seq` then `--hist`, 831 (old key, poke) pairs, no difference; the model's table at an old key does not move across a poke on the 152 tables (`Ska/TabModelCheck.lean`).  The flags and the inlined nomm of an old bell are PROVED (`code_frame`, `inl_frame`). |
| 25 | `hT.softContract` | The contract of the soft code at a bell where the ring reference does not answer and nothing pessimizes. | `TrOf (Rd17 ArP)`. | I, C, J | CHECKED by execution (X1, 2026-12-04, `tools/hoon/softrun.py`): the optimized code of the 180 bells whose final pass emits soft tries (83 gates; 30 of the bells are hinted, the field `softHinted`), run by the Hoon interpreter against `+mink` as toons on subjects that pass the tries and subjects that fail one: 30,784 n-ary runs (12,558 through `%jsp` / `%csl`) and 69,187 whole-subject runs, no difference; liveness: 2,486 and 1,695 differences when the pessimistic callee gets a wrong subject.  OPEN: soft calls are in no contract class. | A class for soft calls. |
| 26 | `hT.softPess` | The contract of the code that ends in `+coerce-soft`. | `TrOf (Rd17 ArP)`, pessimized bells. | I, C, J | CHECKED by execution (X1, 2026-12-04, `tools/hoon/softrun.py --set pess`, `pess0`): the optimized code of 22 pessimized bells (17 of gates that pessimize AND return, found on that day; the 5 of `sccfall.py` never return) against `+mink`: 1,391 n-ary runs (519 through a pessimistic op) and 12,630 whole-subject runs, no difference; 779 of the subjects of the 17 return a product.  OPEN.  The code itself is CHECKED (`Ska/SccLoopPessCheck.lean`). | A model of the run of that code, and a class. |
| 27 | `hT.softStable` | `+ska-poke` keeps the soft code of a PESSIMIZED form, up to `SameO`. | `I17` states. | I, R | CHECKED (X1, 2026-12-04, `tools/hoon/ringmove.py`): the cold compile of a pessimized bell before and after a `+ska-poke`, 1,082 pairs (4,518 with the other bells), raw and optimized: ALL EQUAL (no `+ska-poke` of the corpus changes the ring of an old key).  OPEN.  Where nothing pessimizes it is PROVED since G7 (`softR_poke_moves`). | R's `softR_rings` with `pes`, that is `coerceSoftM` up to rings.  Then the field goes as the proved case did. |
| 28 | `hT.softJets` | At `jets-hot = ~` the soft code of a PESSIMIZED form moves to any other jets noun, up to `SameO`. | `I17` states. | I, R | CHECKED (X1, 2026-12-04, `tools/hoon/ringmove.py`): the cold compile of a pessimized bell at the state's `call.cole` against four others (emptied, a ring at every key, at every other key, every ring replaced; 464 pairs) and across a `[%jets ~]` / `%fast` poke that brings rings to bells compiled without (12 pairs), raw and optimized: none different, the difference is in the ring ops only.  OPEN.  Where nothing pessimizes it is PROVED (`softR_jets_moves`). | As row 27. |

The whole record `hT` is PROVED AT A WITNESS: `finTabOK_noKeys` and `finTabOK_witness` prove
`FinTabOK` at the tables with no key, which include the table of the pill's start state.  So
its fields do not contradict each other there.  They say nothing of a table with a key.  Rows 1
to 13 have no witness.

Notes of the tracks on row 7 and `OneRunS` (they stood inside the table until 2026-12-04):

K16 (2026-12-04) on row 7 and `OneRunS`.  `OneRunS` is still a hypothesis.  Done: the kept dynamic
tag and the constant `%mean` are stated once over the run state (`RunSt`) and linked on `runLCS2`
(`crxts_n11d_kept`, `crxts_mean_konst`, `Compiler/CompRunSoftKept.lean`); the constant `%mean` is
at either `mono` (`comp_run_mean_no`, `partH_mean_no`).  The gate `+inlined`, READ FROM THE HOON:
it writes `inl.cache` (the put of a miss) and `sccs.cache` (`=^ s sccs.cache (scc-of c ..)` at a
direct call with no key, a `safe-fol-fol` formula and no driver), never `nary`, `mono`, `sure`;
`+scc-of` returns `sccs` as it is when `c` has an entry and otherwise only adds keys.  Proved of
the pill: `inl_pill_keep` (`nary`, `mono`, `sure` are the same nouns after the gate, under
`SccQ`).  `InlKeep` (`CompSccOfAnyK.lean`) asks `sccs` EQUAL: this does not follow and is false
of the gate at a cache where such a callee has no `sccs` entry (not reproduced on the compiler;
whether a reached state has such a cache is NOT checked).  `SccQ` (the pill link of `+scc-of`,
Tarjan) has NO instance anywhere, so `inl_pill_gate` itself still rests on it.  Still open for a
callee with no soft event: the direct call at `mono` `|` at any model `R`
(`CompRunDirectRingN.lean`), `comp_run_hintM` at either `mono`, `InlKeep` restated (grow) with
`RKD` / `eMD_start`, `RInl` tied to `InlCoh`, the model equation `runLCS2 = runLCHR .. false`.

K17 (2026-12-04) on row 7 and `OneRunS`.  `OneRunS` is still a hypothesis of the table, but it
is now a THEOREM from named facts: `oneRunS_of_run` (`Compiler/CompSccOfSoftOneRun.lean`).  THE
INVARIANT, executed before it was proved: `sccs.cache` is closed under `calls` where `+inlined`
runs (`SccsClosed`), so the `+scc-of` inside `+inlined` always takes its hit branch and returns
the same noun.  `tools/hoon/sccsclosed.py` (see `tools/hoon/README.md` for the counts): on
`sccreal.py --hint`, `hintcalls.hoon`, `tabdump.py` (one poke, both sequences) and `ream`, every
one of 23 994 such calls hits and returns `sccs.cache` unchanged, the bell `+inlined` is called on
always has an entry, and the whole closure holds at every one of 4 396 entries checked; the
variant where the three other writers drop the map fires (the check is live).  So K16's worry
("`InlKeep` is false of the gate at a cache where a callee has no entry") names a cache that the
corpora never reach, and `InlKeep` stays as stated.  PROVED OF THE PILL: `inl_trap`, `B2Env`,
`SccQ`, `GateP`, `inl_gate_fuel`, `inl_pill_gate`, `inl_pill_keep` take a domain `D` of bells
(default: every bell; `+scc-of` and the recursive gate are asked in `D` only, the code's direct
calls `callBells` must stay in `D`); `sccQ_closed` is the FIRST INSTANCE of `SccQ` (one `sccs`
noun, the bells with an entry, the hit branch `sccBat_hitN`); `inl_pill_closed`: on a closed
cache the gate returns `[NR MO SC INL' SU]` with the same `SC`; `inlKeep_closed`: `InlKeep` and
`InlCoh` after the gate.  NO `PGood*` CARRIES the invariant (`CacheGood` has `SccsGoodM` only), nor
`InlCoh` at the miss rests (`RInl` speaks of the keys of `inl` only): they are the fields
`closed`, `info` of `InlGateSt` and the hypothesis `hcoh` of `oneRunS_of_run`.  What keeps
`closed`: the miss branch of `+scc-of` puts every function reached that has no entry (Tarjan
over the reached subgraph; no pill link), at its four call sites; `calls` of an old bell does not
change.  STILL OPEN for a callee with no soft event (the two other hypotheses of
`oneRunS_of_run`): `hrun`, the class theorem at `mono` `|` with hints (the direct call of
`CompRunDirectRingN.lean` at any `R`: DONE for the link, `comp_run_n2_directNTTG` with the model
equations `hRc`, `hRd`, and `PartRTNR` is `PartRTR` at `R`; left: `res_n2_directNR` at `R`,
`runhintmclass.py` with `mo` a variable, `%mean` at `|` under a constant), and `hsim`, the
model equation `runLCS2 .. (ofGen g) = (R ..).map embS`.

N1 (2026-12-04) on the two state facts of `oneRunS_of_run`.  Proved: `+scc-of` (the pill's gate read
back, `sccOfP`) keeps `sccs.cache` closed under `calls` at every bell (`sccOfP_closed`, from
`scoMiss_spec` now saying that every noun reached has a pair); a growing table keeps it where the
entries are SCCs of keys (`sccsClosedM_code`); K17's noun form follows (`sccsClosed_of_M`), and
`InlGateSt.info` is `InfoCalls` (`info_of_infoCalls`).  NOT done: `SccsClosedM` is not a field of
`CacheGood`.  Closure alone is kept by `+scc-of` at every bell, but a growing table keeps it only with
the keys clause (the keys of `sccs` are keys of `code`), and no clause below `SccsIs` of `PGood5` gives
the keys: `cacheGood_code` is called by `good3_mid` and `good3_full_step` at `PGood3`.  The keys clause
itself cannot go into `CacheGood`: `+scc-of` at a bell that is no key puts that bell, and
`cacheGood_sccs` is asked at every bell.  The field also needs one more argument at
`cacheGood_sccs`, whose second caller is `Glue.dire_mid`.  `InlCoh`
as a state fact was not started.  See `reports-2026-12-04/track-N1.md`.
N2 (2026-12-04) on the same two facts.  `SccsClosedM` IS now a field of `PGood5` (`sccsClosed`,
beside `sccsIs`), with every keeper: `SccOfKeeps` has a third conjunct (`sccOfP_closed`), the
`%full` keepers use `sccsClosedM_code`, `%fast` writes neither `long` nor `sccs.cache`
(`good7_fast`), `%dire` goes through `Glue.dire_mid`.  So `InlGateSt.closed` and `InlGateSt.info`
are THEOREMS at every `PGood5` state, hence at every reached state (`inlGateSt_good`,
`inlGateSt_reached` at `PGood9`, `inlGateSt_i17`; `Compiler/InlGateState.lean`), together with the
fields `codeN`, `callsN`, `cole`, `coleMap`, `hotMap`, `sing`; `inlM` (the chain's `inl` is the
model) stays a hypothesis.  `hcoh` is REDUCED, not proved: `hcoh_of_entries` gives it from the
clause "every entry of `inl.cache` is the chain's `inl` of its key" at the rests with `RKD`, which
the SCC chain does not carry yet (`RInl` speaks of the keys of `inl` only).  See
`reports-2026-12-04/track-N2.md`.
K18 (2026-12-04) on row 7, `hrun`.  The hint class theorem of the n-ary `+run` is now ONE
statement over `mono`: `comp_run_hintM` (`Compiler/CompRunHintMeanClass.lean`, generated by
`tools/gen/runhintmclass.py` from the one text of `CompRunHintCall.lean`) is at `XMo mo E msup`
(`XM` at `&`, `XN` at `|`) against `runLCHR env snd mo msup`, with `HintCallsM mo` asking
`CallOkMo mo` of every direct call (`CallOkTG` at `&`, `CallOkTNG` at `|`: `sof` false or a memo
key) and, at `|`, a constant at every `%mean` (`partH_mean`, one statement over `mo`).  The direct
call at `|` is `partH_n2_key` at `mo := false` through `comp_run_n2_directNTTG` and
`res_n2_directNR`, which are against any run whose case `%2` is `callLR` (`CaseDNR`, the twin of
`CaseDMR`; `caseDNR_runLCMR`, `caseDNR_runLCHR`).  So `hrun` of `oneRunS_of_run` is a theorem
(`hrun_hint`), and `oneRunS_of_hint` gives `OneRunS` at a callee of `HintOkM` from: `InlGateSt`
and `hcoh` (state, track N1), `HintCallsM false` of the nomm at `EMD` / `ExtE EMD` (the calls:
`CallOkTNG` of every direct call at the rests of the loop), `HintSoundM`, and `hsim`.  K20
(2026-12-04): `hsim` IS NOW A THEOREM, `runLCS2_simH` (`Compiler/CompSoftOffHint.lean`), under
`HintCallsM false` and `HintSoundM` themselves, so `oneRunS_of_hint` no longer asks it;
`callLS_sim` is against `callLR` at any ring.  Left for `OneRunS` at a callee with no soft event:
`InlGateSt` and `hcoh` (state), `hd` (`CallOkTNG` at `EMD` from the loop state, not started) and
`hs` (`HintSoundM`, from `soundAt_of` once `+sound-far` returns on the hinted formulas).  Until
K20 it was A HYPOTHESIS: `hsim`, the model equation `runLCS2 .. (ofGen g) = (runLCHR .. false ..).map embS`
(no pill in it; `callLS_sim` of `Ska/SccLoopSoftEq.lean` is against `callL` with no ring, the
equation needs it against `callLR`, and the hint cases of `runLCS2` lifted).  On the dumped corpus
(`tools/hoon/scchintdump.txt`, the 33 one-bell compiles of `tools/hoon/onecallee.txt`) 11 of 33
have a nomm of `HintOkM` with no deferred `%mean` and `soft.gen` empty after the run; the other
22 have a soft event (a keyless direct call with `sof` yes), so they need the soft shape (K14's
table).  K21 (2026-12-04): `hs` IS A THEOREM (`hintSoundM_of_ana`, `Compiler/CompUnaryHint.lean`:
`HintSoundM .. (sfSnd CODE)` from `CodeAna` and the code entries of the calls), and
`oneRunS_of_step` gives `OneRunS` at `sfSnd CODE` from `InlGateSt`, `hcoh`, `CodeAna`, `HintNoSoft`
and the per-call step (`CallOkTNG` of one direct call at `EMD`, a hypothesis).
`hintCallsM_of_E` is one recursion over `mono` with `E`, `Y` free and the per-call step a
hypothesis; at `|` it asks `HintNoSoft` (`sof` false at every direct call with no memo key, a
constant at every `%mean`).  `oneRunS_of_noCall`: `OneRunS` at a callee whose nomm has NO direct
call (7 of the 11 soft-event-free one-bell compiles) from `InlGateSt`, `hcoh` and `CodeAna`
alone.  Left: (i) `InlGateSt.inlM` and `hcoh` (N2: the entries clause in `RInl`); (ii) a callee
WITH a direct call (4 of the 11): `hd` needs the induction hypothesis `CCBelowD`, which
`OneCalleeS` does not pass to `OneRunS` (the statement change is in the K21 report, section 5),
and `callOkTN_of_IP` at `CallOkTNG`; (iii) the 22 compiles with a soft event.
K22 (2026-12-04), K21's 5.4: THE VALUE OF THE PILL'S PUSH OF `sof` IS A THEOREM
(`Compiler/CompSofValue.lean`).  `sof_value` (`CompSofPush.lean`): the push is
`!s && (t || hinted p || hinted q)` at any `mono`, any noun at `rin`; `sof_test`: it is the model's
`sofTest (sfSnd CODE) env.cod sure` where `+sound-far` returns in the model; `sof_off`,
`sofRetN_of_ana`: `SofRetN` and its ring form (the `sof` field of `CallNounMTG .. (A 1) (A 1)`) from
the model fact `env.sof .. = false`, `CodeAna`, the code entries, `SoundFarRet`, and `SofIsTest`
(`env.sof` IS the test at that call: `CallEnv.sof` is a free function, so this equation is the one
static fact left; for the table's environments it is `sofT_eq` of `Glue/TabOf.lean`).  The model
reads a crash of the three gates as `|` where the pill crashes: excluded by the static facts, and
on 593 direct calls of four corpora no gate crashes when asked eagerly (`tools/hoon/sofpush.txt`).
`SofRetN` can now leave `MemCallOk` (the edit is in the K22 report, section 4; not made, the
`CompSccOf*` files were held).
K25 (2026-12-04): `OneRunS` AT A ONE-BELL CALLEE WITH A DIRECT CALL IS A THEOREM
(`Compiler/CompSccOfSoftCall.lean`).  `callOkTNG_of_IP` (`CompSccOfAnyK.lean`): the per-call lemma
at `mono` `|` inside a loop, through the callee's ring, concluding `CallOkTNG` (and `CallOkTN` at no
ring: `callOkTN_of_IP` is that instance).  `callOkTNG_one`: the step of `oneRunS_of_step` at `EMD`,
the nested compile of the callee from the induction hypothesis `CCBelowD` that `OneCalleeS` passes,
the pill's push of `sof` `|` from `SofOffTest` (`sof` false and `SofIsTest`) by `sof_off_ana`.
`oneRunS_of_calls`: `OneRunS` at `sfSnd CODE` from `InlGateSt`, `CodeAna`, `HintOkM`, `Above`,
`CCBelowD` and the static facts of the calls (`OneCallOk` at every callee, a need at every callee
whose need is read, `SofOffTest` at every direct call, a constant at every `%mean`).
`oneCalleeS_of_calls`: the disjunct `OneCalleeS` of the table from the model's facts of the
compile and those static facts.  `OneCalleeS` itself is UNCHANGED: the static facts are premises
of the theorem that builds it, not conjuncts (no statement of the table changes).  Executed: the
static facts hold at the 4 one-bell compiles of the corpus with a direct call and no soft event,
and the compiler's `sof` is `sofTest` at all 40 direct calls of the 47 compiles (`callConj`,
`Ska/SccLoopHintCheck.lean`).  11 of the 33 one-bell compiles now have `OneRunS` as a theorem.
Left: the static facts at the table's environment (Glue), the 22 compiles with a soft event.
K28 (2026-12-04): `OneRunS` AT A ONE-BELL CALLEE OF THE SOFT CLASS IS A THEOREM FROM STATIC FACTS
(`Compiler/CompSccOfSoftCall.lean`).  `cccMiss_soft` (`CompSccOfOne.lean`): the compile of a miss
inside `+callee-compiled` does not read `soft.gen` (K26's hypothesis `CccSoftBlind`, closed by
opening the push of `+scc-of`, `ccc_scc_eq`, beside `ccc_csi_eq`).  `softChainOk2_of_shape`: the
class `SoftChainOk2` from the shape `softShape` of the nomm (`Ska/SoftShape.lean`) and a static fact
per soft call; its two model-only clauses are S1's theorems.  `softCallOk_one`: `SoftCallOk` of the
soft tail call at `EMDS` from `SoftCallStat` (`OneCallOk`, no ring, a need, `sof` `&` and
`SofIsTest`) under `CCBelowD`.  `oneRunS_of_soft`, and `oneRunS_of_calls` / `oneCalleeS_of_calls`
over `OneStat` (the hinted class with direct calls, or the soft class).  Executed: the shape and
the static facts hold at the soft call of each of the 20 corpus compiles of the class (`softCls`).
31 of the 33 one-bell compiles now have `OneRunS` from static facts; no model-only hypothesis is
left at them.  Left: the static facts at the table's environment (Glue); the 2 compiles whose soft
call runs under `%next` beneath a kept `%spot`.

N3 (2026-12-04): `RInl` now carries it.  Its third conjunct is `InlEnt inl INL` ("every entry of
`inl.cache` is `inl`'s nomm of its key"; the old conjunct is `InlEnt.cases`), `InlKeep` returns the
same, `inlKeep_closed` proves it from `InlCoh` (stated at every key now) and the new field
`InlGateSt.inlC`, the converse of `inlM`.  So `hcoh_of_entries` is a THEOREM from `InlGateSt` at
every rest with `RKD`, and `oneRunS_of_run` / `_hint` / `_step` / `_noCall` no longer ask `hcoh`.
`InlGateSt` itself is a theorem with no hypothesis at every `PGood5` state at `inl := inlOf ..`
(the model as a function of the bell's noun; `inlGateSt_good`, `inlGateSt_reached`).  EXECUTED:
`tools/hoon/inlcoh.py`, 112,206 checks of "every entry is `+inlined` of its key at its state" on
ten drivers, none fails.  LEFT: the START of the chain.  The gate records (`GateRestH.rest`,
`Glue/UnaryGate8.lean`, and its predecessors) ask `RK (sccsNoun st.cache.sccs) inl (cuRest CA)` for
an `inl` they quantify (`∃ inl`), which is now the claim that every entry of the state's
`inl.cache` is that `inl`'s.  It becomes a state clause (`InlEnt (inlOf ..) st.cache.rest.1`, a
field of `PGood9` where `hot` is constant) once the records FIX `inl := inlOf ..` of the state:
the `%full` / `%dire` keeper of the clause is the `RK` the gate returns, at that same `inl`.

### 10.3 What is KNOWN FALSE, and at which input
**Found on 2026-12-04, all in hypothesis records of pill links (no model differs from the
Hoon), each by an executed count.**
- F4, REPAIRED (track K26, `tools/hoon/softcall.py`, `softcall.txt`).  The read-only conjunct
  `NeedRead` of `SoftCallOk` (the soft tail call of the class `SoftChainOk2`) held at only 9 of the
  20 corpus soft calls: at the other 11 the callee has no `nary.cache` entry and `+callee-need`
  compiles its SCC inside the soft call (for example `hs2`, bell 1316669386 calling 1522796146).
  `SoftCallOk` now threads the rest through `+callee-need` (`CallNounMT` from `x` to `x0`), as the
  direct call does; `softCallOk_of_read` gives the new form from the old one.
- F5, REPAIRED (tracks I16, I17, `tools/hoon/sweepleaf.py`, `sweepleaf.txt`).  `LoopHyp.sweepMay`
  / `sweepMust` were `SweepLeft`, whose per-call record asks a callee outside the SCC to be a HIT
  of `nary.cache`: false at 935 of 10,208 direct calls and `%mean`s of 2,412 sweep compiles (683
  on `ream`); `+run-shape` compiles the callee on the spot.  Smallest input `miss1`
  (`sweepleaf.py --small`; the corpus case `tree`): `ad = |=([a=@ b=@] |-(?:(.=(0 a) b $(a (dc a),
  b .+(b)))))`.  `LoopHyp` now sits on the gate that allows the miss (`SweepLeftT`,
  `csi_gate_ranked_soft2T` over a rest predicate, `sccGate_loop`).  Also read off the definitions,
  not counted: the old class `RsClsE6` was `False` at every `%11`, `%12`, `%mean`.
- F6, REPAIRED (found by track I17, repaired by track I18; the same script, column (R)).
  `SweepCallLeftT.cole` and `MeanLeftT.cole` asked that a callee of a sweep compile has NO
  `call.cole` entry: false at 60 direct calls (48 in `sccreal.py --pess-fast`, 57 of the 60 are
  members).  Smallest input `ring1`:
  `~% %ra ~ ~ |% ++ f ~/ %f |=(l=* ?@(l 0 (f +.l))) --` (3 of 3 sweep compiles).  Now
  `ShapeCallT` has one field `rin : ∃ rin, RinAt ctx b rin`, the clause `cole` is gone from both
  records, and the gate `csi_gate_ranked_soft2T` proves `RinAt` of every bell by `rinAt_sweep`
  from the side fact `LoopSide.hot` (no ring of `call.cole` has a `jets-hot` entry; from
  `PGood9.hot`).  `RinAt` is false at 0 of 10,245 calls on eleven corpora (94 at registered
  bells).  The loop model itself holds at rings: `sccloop.py --ring`, 6 formulas, 7 SCCs of
  registered gates, `traceOk` / `bOk` / `detOk` on all 7.  "Jetted" (`xs.jet b`, a hot driver)
  is 0 of the calls and cannot be nonzero in scope.
- F7, REPAIRED (run side: track K31; SCC side: track K35, `softCallOk_of_state`, `softCallOk_mem`,
  `SoftCallStat`, `softCallOk_one`, `oneRunS_of_soft` through the callee's ring, `RinOkN` / `RinAt`;
  what follows on the SCC side is the state before K35) (found by track I18, a print in `+run`, `sweepleaf.txt`).  `SoftCallOk` (the soft tail call
  of the class `SoftChainOk2`, `Compiler/CompRunSoftChain.lean`) asks `env.ring b = none` and
  `CallNounMT` (no `call.cole` entry at the callee): 22 of 606 soft direct calls of `+run` go
  to a registered bell (20 in `sccreal.py --pess-fast`, 16 of them in a loop's own `%done`
  pass; 2 in `ring4`, where the poked formula's one-bell SCC calls the registered `a` softly).
  The count is of soft calls of `+run`, not of instances of the record.  None is in the corpus
  `real`, whose driver registers nothing, so the 33 one-bell compiles are not touched.  Cure:
  `SoftCallOk` over `CallNounMTG` with `RinAt ctx b (env.ring b)` and `RinOkN`, as `CallOkTNG`
  has (`crd_head6MTG` is already through a ring); then `softCallOk_of_state` / `softCallOk_mem`.
  K31: `SoftCallOk` now asks `RinOkN (env.ring b)` and `CallNounMTG .. (env.ring b)`; the old
  record is the instance `softCallOk_of_noRing`.  Executed (`softcall.py --ring`,
  `softcallring.txt`): every conjunct holds at 19 of 19 (3 of I18's 22 calls are at `mono` `&`,
  where `+soft-new` does not run: not instances of the record).  STILL ASK `ring = none`:
  `softCallOk_of_state`, `softCallOk_mem`, `SoftCallStat` (`CompSccOf*`).
  ON REAL CODE (track X3, `tools/hoon/regcorpus.py`, `regcorpus.txt`: the boot poke of
  `hoon.hoon` registers its six layers, then 17 gates of `hoon.hoon` are poked through their
  ARM so that the `~/` hint runs under a registered parent; 200 registrations, 228 ringed code
  entries): 3 of the 7 class-shaped soft tail calls of one-bell compiles have a ringed callee
  (7 of 13 with the made cases).  Smallest input: `(sub s)` on an unknown `s=[@ @]`, root bell
  651928218 tail-calls `/sub/one/k135 2` softly.  So the count "31 of 33" of row 7 is a count
  on a corpus that registers nothing.
- The corpus `real` registers NOTHING (its driver pokes each gate as a constant), and every
  count taken on it before 2026-12-04 is blind to rings.  On `regcorpus` (track X3): ringed
  callees are 420 of 1,535 direct calls of one-bell compiles, 781 of 2,682 of final passes,
  2,679 of 9,099 of sweeps; 70 of 480 one-bell compiles are of a ringed bell; `+inlined`
  replaces 1,620 calls, 1,096 of a ringed callee.  The clause of F6 before its repair was
  false at 2,709 of 9,443 sweep calls (111 of the 206 swept SCCs).  Unchanged with rings:
  `sofpush.py`, `sccsclosed.py`, `inlcoh.py`, `gatefields.py`, `softrun.py`.  A hot driver
  stays 0 (`jets-hot = ~`).  Wet gates with a gate in the sample (`turn`, `roll`) get no ring.
- F10, REPAIRED (found by track N8, `tools/hoon/gateleaf.py`, `gateleaf.txt`; repaired by track N9,
  2026-12-04, second session).  THE REPAIR: `CodeAna` asks `Bake.NoAx0 m` in place of `FolMade m`
  (no proof read more of `FolMade` than `folMade_noAx0`); `InvB.bellNV` (no code key has a void
  sock, kept in `skaPokeB_sound` by `skaPokeB_keys`); `Glue.codeAna_of_good`: `CodeAna` at every
  `PGood5` state.  The field `ana` left `GateLeaves`: 11 named leaves stand (7 + 4).  Executed
  first (`tools/hoon/voidkeys.py`, `voidkeys.txt`): 27 cases on one registered state, 75 states,
  21 inputs built to carry a void sock (the `%2` guard fired 22 times, `+pop` met a void product
  10 times): 0 void keys in `code`, `calls`, `vars`, `seek`, `call.cole`, `memo`, `nary`, `mono`,
  `inl`, `sure`, `sccs`.  The author, 2026-12-04: "calls with void socks are not analyzed through
  and %void products are turned into *sock in +pop when finalizing"; the model has both
  (`Ska/Analysis.lean` 321, `popGo` 596).  CORRECTION to the text below: a non-void clause did
  exist, `PGood9.keys : KeysValid` (track P), unusable for `ana` because the gate record is asked
  at `PGood6` states; `bellNV` overlaps it (both corollaries of `skaPokeB_keys`).  The records
  that carry `CodeAna` as a field (`GateRest8`, `GateRestH`, the older `CompMonoLink*`) now carry
  the weaker conjunct.  The nine `_fol*` lemmas have the statements of their base lemmas now
  (kept: `tsmsix.py` reads one).  AS FOUND: UNDER `hT.env`: the field
  `ana` of the gate records is `CodeAna` (`Compiler/CompSofCode.lean`), which asks `FolMade m`
  of the nomm of every code entry (some run of the model's `+fol-loop` returns `m`).  The
  entries are outputs of `+know`, which (with `fold` on: `!@(off:bake-mode & |)`, and
  `off:bake-mode` does not exist) turns a read of a known part into a literal and keeps the
  `body` of a hint node.  Input: the state after the boot poke and the case `dec` of
  `regcorpus.py`, bell mug 997.096.941: under its `%mean` the entry has
  `[%2 [%0 1] [%1 f] info]` where `body` is `[0 2]`, and `+fol-loop` on `[0 2]` gives `[%0 2]`
  in every state.  A necessary condition fails at 173 of 738 hinted entries.  Execution plus a
  reading of `folStep`; `¬ FolMade` is not a Lean theorem.  Cure: `NoAx0 m` in place of
  `FolMade m` (the proofs read only `folMade_noAx0`); then `ana` follows from the invariant
  except `b.less ≠ Sock.void`, which has no clause (`InvB.bellNorm` allows `%void`; 0 of 1,357
  keys on the corpus).
- The leaves `trap` and `means` of the gate record are invariant clauses since track N8
  (`PGood4.sites : SiteCalls`, keeper through `+know` and `+bake-graph`); executed first: they
  hold at every state of the registered corpus (57 of 57 `%mean` nodes at the last state, 33
  of them with no constant).  12 named leaves stood under the gate record then; 11 since N9 (F10).
- `NC` KEEPS `cond`'S VALUES; THE JUMP BOUND `JB`; THE CONSUMER'S TEST (track C9z, 2026-12-09, continuation of C9y,
  `reports-2026-12-09/track-C9z.md`; add36205 .. fee3cb96).  `NC` has a field `cf : CFM m` (`CondFresh`: a neutral step
  changes `cond` only at registers it allocates; read off every `cond` write, `+proxy` the only neutral writer; `NC.ofQM`,
  `NCR.ofQM` take one more argument).  New `Ska/RawInvCLKUJump.lean`: the jump bound `JB` (from `RG`: the DI family holds it
  at every state), kept by every `NC` step (`JBelow.freshNJ`); `NC.rFrom` (a neutral step under `JB` makes no new path from
  an old label).  `kuStepsGS_of` has an implicit switch `Sm` (C9y 7.2 step 1).  EXECUTED (scratch copy of
  `SectCountRun.lean`): `JB` at the end of every sub-run (a bound frozen at the sub-run's start `bo` FAILS at 0 + 9 + 5 + 0 +
  102 n-ary runs); at every `+sect` no register of `stackRegs R Gs ++ sarR nex0.laz ++ sarR nex1.laz` or of a soft call's
  `req` has a defining block (346 unary, 512 `enumC`, 897 n-ary runs); `softV ⊆ softX Rq s` FAILS at the `Rq := fun _ =>
  []` every DI product uses (0 + 58 + 12 + 8 + 198 n-ary runs): the DI product must run at an `Rq` holding the soft calls'
  `req` registers.  Non-breaking.  Axioms [propext, Classical.choice, Quot.sound].
- TWO OF `CondFam`'S STEP FIELDS PROVED; WHAT C11 MUST GIVE (track U14, 2026-12-09, continuation of U13,
  `reports-2026-12-09/track-U14.md`; .. b668439f).  New `Ska/CondFamStep.lean`, both at the product `AndI DI CondFam`:
  `condFam_brn` (the `brn` field for a goal with no tree: `%pick`, the only goal the fork path emits `brn` at),
  `condFam_neutral` (the neutral steps writing no `cond` entry, `NC` and `KC`), `kuStepsIS_condFam` (the product's state
  bundle for `sameS` / `same` over steps `NCRh Hh m` and `KC m`); generic `CondWhy.step`, `NewWhy.why`, `noReach_step`,
  `defAt_keep`, `gBlind_DI` (DI does not read the top's ghost).  `CondFam` is a structure with two new clauses `bo` (`g0.bo ≤
  s.g.bo`; without it every writer field is false) and `lz` (`LabsLt laz0 g0.bo`; `condFam_start` takes it).  ARGUED FALSE as
  `KUStepsGS` quantifies: `brn` at every goal (at `%next` the old tree is dropped), `tail` over every block, `kerf` at a soft
  lazy block (`+soft-ask` defines nothing there).  Open: fork, kerf, sect (executed true by U13).  For C11 (report 7):
  `collapse` with its defining step or a ghost mark, `same` at `NCRh Hh m` / `KC m`, `brn` at `%pick`, the product as `AndI
  (CondFam ..) DI` with a combinator letting the first family's field read the second before the step.  Axioms [propext,
  Quot.sound].
- `DFRunEnd` ASSEMBLED FROM `DFStepOpen` (track O51x, 2026-12-09, `reports-2026-12-09/track-O51x.md`; 858bedfb .. 2a904f17, on O51w's
  commits).  New `Ska/DFEndRun.lean`: `dfRunEnd_of` (`DFRunEnd env snd nm` from ONE bundle `DFStepOpen` and `hacyc`: the blocks at the
  run's end have a falling rank, `RG.rk`, C8's `DI` family), `kuStepsGS_DFG` (every field of `kuStepsGS_of` from a proved lemma; at `Nw
  = true`, `Sm = false`, `Rq := fun _ => []`, `Rk := runLCS2`).  `DFStepOpen`: CALCULUS ASKS FALSE AS STATED NOW: `narrow` (every `NCR`
  step a `NeuDF` step; `NC.addOps'` / `NC.emit'` admit any ops and blocks) and `forl` (60 of 118, O51w); OPEN: `sect`; RUN FACTS,
  EXECUTED: `ent` (`hent`, a new inductive `EntStep` of 12 steps), `kerf`, `lazyShut`, `collapse` (`CandC`), `fork` (`hrc`, `hok`),
  `join` (`JoinKid`), `tail`, `tailBond` (`TailRun`), `leaf` (`LeafRun`); `simple` (`SimpleRun`, executed at the 9,686 `%0 ax` leaves);
  `hop` (argued, not executed).  FINDING: `dfG_hop` asked a hop body reading no register, false at every hop the run makes (the hint
  epilogues `%hde tag toke`, `%hme b subV` read a fresh register): `dfG_emitTop`, `dfSide_emitTop`, `dfG_hop`, `dfSide_hop` relaxed to
  bodies reading only orphans.  New `DFSide` parts for `past`, `pastIf`, `lazyBound`, `pastFork`, `leap`, `drop`.  Calculus asks
  (report 7): a narrowing class on `same` (`neuDF_*` the witnesses), `+forl` + `+re` + the tail as one field in `kur_n3G` / `kur_n5G`,
  `SixHist` carrying the family at both branch starts.  Axioms [propext, Classical.choice, Quot.sound].
- SIX OF `CondFam`'S STEP FIELDS PROVED AT C11'S SWITCHES; `CondStepOpen` RESTATED (track U15, 2026-12-09, continuation of
  U14, `reports-2026-12-09/track-U15.md`; 642c0197 .. 83b86810).  At `Ac = some condPd`, `Nr = true`: `same` / `sameS`
  (`kuStepsIS_condFam` at `NCRh Hh m Op true`), `brn` at `%pick`, `hop`, `simpleNext` (instances of the new generic
  `condFam_emit`: a block emitted under the top), `forl` at the collapse mark (`condFam_forl`); new `tw_elEs_noTree`,
  `tw_treeEs_move`.  DESIGN FINDING: the product with `DI` (U14 7.4) cannot be the run's family (`RunCondAt`'s start gives
  no `DI`, and `DI`'s bundle asks `DISectF`, built from `RunCondAt`): `CondFam` carries `DI`'s jump part itself (`rg`,
  `jf`).  `CondStepOpen` extends `KUBinI` and lists the 22 unproved fields (`inc` new); `CondStepOpen.steps` adds the
  proved ones.  ARGUED FALSE as quantified: `tail`, `inc` (both drop a `%next` goal's tree), `kerf` at a soft lazy block;
  `hopJoin` probably.  Open: `fork` (`insertHop`), `sect` (`SixHist`), `pastFork`, `kerf` elsewhere, 14 not analysed.
  `runCondAt_runKH` waits for C16's `kur_runH`.  Axioms [propext, Classical.choice, Quot.sound].
- `NeedCoverImp` IS FALSE IN GENERAL; F2'S LINK AT THE LIVE FALLS THROUGH `ShapeOK` (track SR5, 2026-12-09, continuation of
  SR4, `reports-2026-12-09/track-SR5.md`; 28705889 .. 4a5f9eb2).  New `Glue/NeedCoverMean.lean`: `not_needCoverImp_mean`
  (`+run-shape` gives a `%mean` clue only the arm's need, `+mink` pushes the whole trap: crash traces differ; the compiled
  code pushes `a(v)`, line 3054, by design) and `not_needCoverImp_fold` (`Annot.fold` drops a computation whose depth
  depends on the subject; likewise `six0`, `six1`, `inline`, `memo`, `n8l`), both at a faithful nomm and table with no
  drop.  New `Glue/NeedCoverLaze.lean` (`LzHolds`, the top bridge `lzHolds_of_may`, the laze operations), `Glue/NeedCoverRun.lean`
  (`GoalRel`, `ShapeOK`, `needCoverImp_of_shapeOK`, `rebuildMink_of_shapeOK`, cases `n1`, `n0` at 0, `n7`).  F2 at the 5 live
  falls: `f2Test` (M, executed) or `DropFree` + `CapeNorm` (both executable, executed at u4-8 / u5-41) + `∀ n, ShapeOK` (C,
  OPEN; itself false at the two witnesses: needs "every `%mean` clue read whole" and "every dropped computation of one depth";
  no `%mean` at the dumped falls or in the 109 sweep compiles, EXECUTED `Glue/NeedCoverLazeCheck.lean` 1.3 s).  Next blocker:
  `KeysNodup` along the run.  Axioms [propext, Classical.choice, Quot.sound].
- `KD` AND `RB` DELETED ONTO THE ORDER; `KC` AN ABBREVIATION OF `Trip` (track M50, 2026-12-09 evening, Opus, M46 recs 1
  to 4; `reports-2026-12-09b/track-M50.md`; 1e3ff9f8).  `KD` (with `Ska/CompDropKeep.lean`) and `RB` are DELETED: all 158
  users read the order (`(h.up g x g' e).re` / `.bo` / `.drop`, `h.reBo`).  Changed statements: a premise `RB m` / `KD m`
  replaced by `UpM m` that every caller had (`TagCS.of_k`, `StepTag.of_k`, `kur_rb`, `kur_rbN`, `DAx.rb`, `kumB`,
  `CFM.ofKC`, the `kcs_liftS_*` / `kcsMW_lift` / `kcsDIW_lift` / `FW.lift*` family, `trip_ab_of_bt`, `kurD_ofSCR`, the
  `hlift` of three `kcsP_` lemmas, `NRK.rb` -> `NRK.up`; renames `ku_ofUp`, `up_pastIfL`, `up_coerceLok`); `KC` is an
  `abbrev` of `Trip`'s relation instance.  The deletion exposed copies: `+mono-try-loop`'s order lemma existed three
  times (one `up_monoTryLoop` / `up_monoTryCall` now), `up_collapseHead` generic, the fork-free arms `up_simpleNext` ..
  `up_run` in `GenUp.lean`.  `WO` stays (its `bind'` reads `bo`).  Of the six clause calculi of M41 none is left.
  `lemmas/` -372.
- `forkL_ret` READ OFF `+fork`'S SPEC; THE OPENERS OF `+fork` COUNTED (track M49, 2026-12-09 evening, Opus, M37 rec 1;
  `reports-2026-12-09b/track-M49.md`; 3550136c).  Changed statements: only the spec's (`RkH` also says the block at a
  moved label's rank has no parameters and does not hop; `fkSureX` states the final blocks exactly at `drop = false`,
  no premise; `forkNeedGo_spec` loses an unused instance argument).  `forkL_ret`'s 18 `Up` fields come from
  `forkLoop_specX` and `rg_forkL`'s classification of the end state; the existence walk keeps only the run, `drop`,
  the tags and `HopB` (`TK`, `forkLoop_tk` mutual); the old `_ret` walk deleted (683 -> 590; `ChainsEnd` and `ReachK`
  cost most, no spec field states them).  `fs_forkSure`, `needGo`, `boT_forkL` read off the spec (`forkNeed_post`,
  `forkLoop_fresh` deleted).  Census: 95 openers left (4,450 lines), each with a reason (spec 817, totality 712, keeps
  508, step calculus 379, two runs 298; `forkL_park` an exact instance).  `lemmas/` -154.
- THE TWO GENERIC RUNS OF `+run` ARE ABBREVIATIONS OF ONE RUN `runLCX` (track M52, 2026-12-09 morning, Opus, M48
  recs; `reports-2026-12-09b/track-M52.md`; 1d36fd09).  `runLCX env call hint` covers all seven `CM` runs with calls:
  the hint law `hint : Option ((Nomm -> NeedOrd -> Bool) x Bool)` is its FIRST PATTERN COLUMN (an inner `match` would
  leave a stuck match at every `unfold` that reaches a hint nomm), `runLCG := runLCX .. none`, `runLCHG snd mono :=
  runLCX .. (some (snd, mono))`.  636 unfold sites in 162 files got `runLCX` added next to the abbrev by M48's script,
  0 proof changes; `pastIfL` and `meanKonst` moved into `CompRunLC.lean`; `tools/runtext.py` rebuilds the run texts
  for the code-emission readers (outputs byte-identical).  NOT done: `runLCS2` as an instance over the monad (only 4 of
  14 cases equal after erasing `liftS`; the rest would need seven parameters, four of them lambdas); one `lcModX` for
  `lcModC`/`lcModM`/`lcModMH` works by `rfl` but costs +21, reverted.  Live run texts left: `runLCX` (`CM`) and
  `runLCS2` (`CMS`).  `lemmas/` + `tools/` -50.
- THE DEF-FIRST FAMILY'S `+fork` WALK READS ITS LEAVES OFF `+fork`'S SPEC; THE WALK ITSELF DOES NOT MOVE (track M54,
  2026-12-09 morning, Opus, M49 rec 4, M22 revisited; `reports-2026-12-09b/track-M54.md`; cb1989d0 5d6b03df 55a63d72).
  The leaves (`+oo`, `+copy-tag`, `+proxy`, `+fork-sure`, the counters of `+insert-hop`, the kid jumps) and the fresh
  labels of the returned entries are read off the spec (`FkSp.oo_eq` / `copyTag_eq` / `proxy_eq` / `insertHop_eq`,
  `fkSureX`, `forkForks_specX` / `forkBonds_specX`); `oo_full`, `copyTag_full`, `mem_forkCons`, `mem_bondCons` deleted;
  `forkSure_gen` 20 -> 11, `forkL_noA` 11 -> 4, `dAx_noD` 28 -> 19.  NO-GO for the rest: `FI` holds at INTERMEDIATE
  states of `+fork` (`fi_island` at `g14`, after both loops and `%brz`, before both `+insert-hop`), and the spec states
  only the ends of whole runs; the per-island content (`DFEndIsland`, `DFEndForkLoop`) is reach and liveness transport,
  not a projection.  Deslop pilot: the def-first `fork` field costs 0.98 of before (2,440 -> 2,389), floor 0.79 even
  with every walk line gone; M22's verdict stands.  `DFEndForkLoop` and `RawInvCLKURun` import `ForkSpec` now.
  `lemmas/` -70.
- `+kern-need` OPENED ONCE BY A STEP SPEC (track M55, 2026-12-09 noon, Opus, M51 recs 1 to 4;
  `reports-2026-12-09b/track-M55.md`; 4b91d8cd).  Seven declarations in `Ska/CompCoerce.lean` (47 lines, below every
  opener): `kGrow` / `kGrow_app` (the accumulator's shape), `kernLoop_none` / `_this` / `_pair`, `kernBoth_open` (the
  inversion of a returned `%both` run) and `kernBoth_close` (its converse).  22 openers in seven files read them
  (1,129 -> 840: each 14-to-18-line `bind_some` opening is one `obtain`); `kernPre`, `kernBoth_split`, `kernBoth_suf`
  deleted; `tools/gen/kernlt.py` fixed (`g'.re`).  Census of `+kern-need` openers 41 -> 19 rows left, each with a
  reason (totality, linking, two-run, step calculus).  NOT kept: one model of `+kern`'s walk (M51's spec re-applied,
  `kern_walkR` deleted, W derived, a `SoftWalk` record shared with `ColWalkS`): +114, because the spec describes the
  whole walk in its own terms and needs a bridge to each kept statement; patch
  `scratch-2026-12-09b/track-m55/m55-item1-kernspec-softwalk.diff`.  `lemmas/` -239.
- `+fork-sure` BY ITS EXACT END STATE (track M58, 2026-12-09 afternoon, Opus, M53 rec 2, M54 candidates, M53 rec 1;
  `reports-2026-12-09b/track-M58.md`; 379ae2fc 0e818c11 e6b46cca 6e809caf).  `forkSure_run` (`Ska/CompForkNeed.lean`,
  4 lines over `forkNeedGo_run`): the run exists and its end state is given exactly (`re` by twice the need's
  registers, `bo + 1`, the join and the two kid hops put unless `drop`), with the two copies and `FR`.  Read off it:
  `fkSureX` (89 -> 75, the three puts at explicit states), `forkSure_inv` 33 -> 12, `forkSure_frame` 19 -> 10 (M54's
  `cond` candidate is `rfl` on the end state), `forkSure_rel`, `cs_forkSure`, `forkSure_spec`, `forkSure_other`,
  `forkSure_tk`, `kus_forkSure`, `forkL_park`'s second `+fork-sure`.  `FkSp.insertHop_eq` gives the hop end and
  `par = []`: `insertHop_hop` deleted, `insertHop_gen` and `Raw.insertHop_eq` projections.  The `fk_` walks read their
  labels off `FkOut.labs` (`ll_of_FR`) and give registers only (statements narrowed, the caller `kur_forkL` same):
  190 -> 130, `NCn`, `FE`, `FE.mono`, `fork_yes_mem`, `ll_of_FE` deleted; `labsOf` .. `labUniq_of_nodup*` moved
  verbatim from `CompGenPlaceRun` to `RawInvCLLab`.  NOT done: `FkOut.labs` from `g.bo + 1` (about 0 to +4, on
  paper).  `+fork-sure` openers 37 -> 29 rows.  `lemmas/` -151.
- A HOARE WALK OVER THE RUN DOES NOT PAY; `up_runLC` / `up_runLC6` DELETED (track M59, 2026-12-09 afternoon, Opus,
  M56 recs 1 and 2, deslop target 5; `reports-2026-12-09b/track-M59.md`; 32997c22).  Kept: `up_runLC` and
  `up_runLC6` (with `Compiler/CompRunTagsSix.lean`) deleted, their class premise never used; `tail_tags` and `Audit`
  read `up_runLCAll`.  NOT kept (patch `scratch-2026-12-09b/track-m59/m59-hoare-walk.patch`): `hoare_runLCX`, a Hoare
  walk over `runLCX` (`Raw.Trip` with a frame `F` of the lazy needs held above, one triple per helper, the class as a
  parameter closed under the kids), 488 lines, and `tag_all` as its instance (204 against 307): +385 on its best
  instance, about -300 over all 7 unary rows.  Of the 45 goal rows over `runLCX`, 7 are unary; 15 are RELATIONAL
  (the post names the goal at entry: `GRes`, `FrX`, `LiveC`, sar counts, `RunPost`; 1,639 lines), 16 are two-model
  (`PartR*`'s `link` against the Nock, `RunOKGen`; 1,440), 3 inductions over a pass's verdict, 1 total correctness.
  `lemmas/` -36.
- STEP SPECS FOR THE COMBINATORS MOST OPENED BY HAND (track M60, 2026-12-09 afternoon, Opus, M55 recs 3 and 5;
  `reports-2026-12-09b/track-M60.md`; 1c701916 964e9bc2 c3f320e9).  A census of hand openings (an unfold followed by
  a chain of `bind_some`-like steps): 2,329 openings over 10,085 lines in 203 of 353 `CM` / `CMS` definitions; a third
  of the lines open the run models.  Step specs in M55's form, each in the lowest module every opener imports:
  `monoTryLoop_none/_this/_pair/_both` (`CompDirectM`; 13 openers, -218), `copyNeed_pp/_pb/_bb/_bp` (`CompRun`; 14
  openers, -222), `copyL_open` (`CompLazyAgree`, the exact end state; 31 openers, -161; the older `copyL_apart` sat in
  a module only 2 of 39 opener files import, and is now read off it).  Openers that reason on intermediate states
  (`tryLoop_live`) or read the emit's names were left.  `tools/gen/kernlt.py` is a MANIFEST row now (`kernlt`, with
  BEGIN/END markers in `CompWholeKern`).  No statement changed, nothing deleted.  `lemmas/` -570.
- `+mede` STATED ONCE ON THE SOFT RUN (track M57, 2026-12-09 afternoon, Opus, M47 rec 2;
  `reports-2026-12-09b/track-M57.md`; 494ff5ed).  `Ska/MedeSpec.lean` (imports only `CollapseSpec`): the loop in
  closed form (`medeOut`: its ops with their blocks, its asks, the next register; `MedeEff` pointwise),
  `crashNeedS_spec` and `medeLoopS_spec` at `drop = false`; the walk (`MedeV`, `MedeWalkS`, `medeLS_spec`, with
  `medeL_spec` its empty-soft-map case and `mede_spec` read off it); the register level (`medeOps`, `medeOps_sem`,
  `medeLoop_plain`, `medeGate_plain`, `mede_plain`).  `medeLoopS`, `medeLS`, `medeOk`, `medeLoopS_lifts`, `medeAt`,
  `medeLS_lifts` moved in unchanged (`SccLoopSoft2Eq` a stub).  NINE separate walks of the loop DELETED with their
  `+crash-need` helpers (`MedeW` 184, `medeLoop_specR` 109, `RInv` 90, `MedeS` 76, the `quiet_` / `keeps_` /
  `keepsA_` / `wr_` / `df_` pairs; orphans `crashFill_sub`, `opsWr_fill`, `wr_sureRequireLook`): every gate-level
  reader proves its predicate from `medeGate_plain`.  19 consumers re-proved, statements same.  Stop rule 1,120 ->
  998; the walk layer alone (163 lines, 7 readers) is about +100 and stays.  `+crash-need` spec of its own NOT done (no
  reader left).  `+mede` openers 72 -> 53.  `lemmas/` -57.
- THE ORDER LEMMAS OF THE RUNS ARE INSTANCES OF ONE WALK PER RUN MODEL (track M56, 2026-12-09 noon, Opus, M50 rec 5,
  deslop target 5 in small; `reports-2026-12-09b/track-M56.md`; 4e7fcbc5).  `walk_runLCX` (`Ska/RunWalkLC.lean`): one
  induction over `runLCX env call hint` (the seven `CM` runs) for a predicate `P` on the computation closed under bind,
  `pure` and a crash, with one obligation per helper (`re`, `emit`, `setTag`, `liftO`, `splitL`, `intoL`, `copyL`,
  `medeL`, `collapseLazyAtomL`, `lazyShut`, the `%6` phases, the call law; `needOrdAllocRegs` and `kerf` at a `some`
  hint).  `up_runLCAll` (every nomm, no class) is its instance; `up_runLC` and `up_runLC6` are one line each (their
  `PlainOk` / `SixOk` premise was never needed).  `walk_run` (`Ska/RunWalk.lean`) does the same for the fork-free
  `run` over `QuietSteps`: `up_run`, `kt_run`, `kc_run` one line each, 15 helpers only they used deleted, the tactic
  `gen_upx` deleted.  Census of 113 whole-run inductions: only predicates on the computation (10 rows, 5 now
  instances) fit a walk whose bind carries no middle fact; 65 rows are pre/post on the goal (`tag_all`, the `PartR*`
  family: they need a Hoare walk), 17 two-run relations, 13 result posts, 8 on the soft run.  `lemmas/` -283.
- `+fork-need`'S LOOP WALKED ONCE (track M53, 2026-12-09 morning, Opus, M49 recs 1 to 3;
  `reports-2026-12-09b/track-M53.md`; 560e1863 d53dbe2a).  `forkNeedGo_run` (`Ska/CompForkNeed.lean`, 30 lines, below
  `ForkSpec`): the run exists, its end state is EXACTLY `{ g with re := g.re + 2 * (flattenNeed ned).length }`, both
  outputs copy the need (`NCopy`) from fresh registers (`FR`).  Read off it, same statements: `forkNeedGo_spec` 87 ->
  13, `forkNeedGo_ret` 58 -> 8, `kus_forkNeedGo` 25 -> 11 (a fourth walk of the same four cases), `needGo`,
  `forkSure_spec`, `forkSure_other`, `forkSure_tk` 26 -> 16; deleted `needGo_re`, `emir_tk`, and `forkSure_out` (a
  word-for-word copy of `forkSure_other`).  `FR` with `perm4`/`perm6`/`perm10` and `distinct_of_nodup` moved verbatim
  into `CompForkNeed`.  NOT done, by the stop rule: a totality companion of `+fork`'s spec (the spec assumes the run,
  has no tags or block kind at the output entries and no fork pairing for them: about 50 saved against about 600);
  the `fk_` walks as `ForkWalk` instances (the `join` law fails: `D` grows by the need's registers; the count bound is
  about outputs).  `+fork` census 95 -> 91 rows.  `lemmas/` -181.
- `+kerf`'S SPLIT READ OFF ONE LEMMA (track M51, 2026-12-09 morning, Opus, one spec of `+kern`;
  `reports-2026-12-09b/track-M51.md`; f3a70f2d).  `kerf_split` (11 lines, `CompWholeKern.lean`) replaces the
  eight-line hand split of `+kerf` at 12 openers (`finishTop_genQ/A/G`, `finishTop_gen`, `indirect_prefix`,
  `finishLU_compDone`, `kerf_specL`, `kerf_ofSure`, `kerfSAB`, `kerfSpecL`, `kerfT_res`, `kerf_out`); no statement
  changed.  The family-free spec of `+kern` (`KernSpec.lean`: `KernWalkS`, `kernS_spec`, `kern_specP`, the KernPW and
  WalkR facts derived) was BUILT AND REVERTED by the stop rule: 795 old lines against 970 (+175), because the spec
  must restate the per-call content of BOTH models (KernPW and WalkR) and the derivations save only about 225 against
  a 411-line spec; saved as `scratch-2026-12-09b/track-m51/patch/m51-kernspec-full.diff`.  Census: 120 openers of
  `+kerf`/`+kern` at the base, 113 left, each with a reason (largest: `+kern-need` 39 rows / 1474 lines, the walk's
  step invariants 16 / 1132).  `lemmas/` -69.
- FIVE RUNS OF `+run` ARE ABBREVIATIONS OF TWO GENERIC RUNS (track M48, 2026-12-09 evening, Opus, M44 rec 1, M8,
  M29 rec 5; `reports-2026-12-09b/track-M48.md`; eab45a6b).  `runLCG env call` (`CompRunLC.lean`: the case `%2` is
  `call` applied to the runs of `p` and `q`) and `runLCHG env snd mono call` (`CompRunLCH.lean`: the same run plus the
  hint cases `n11s`, `n11d`, `mean`, `n12`); `runLC`, `runLCM`, `runLCMR` are `abbrev`s of the first at `callL`,
  `callLM`, `callLMR`, `runLCH`, `runLCHR` of the second.  No statement changed.  All 707 unfold sites took a
  MECHANICAL edit (the generic ADDED next to the abbreviation in `simp` / `unfold` / `rw`: replacing it fails where the
  goal is a variable, smart unfolding is keyed on the head constant), 0 proof changes; the generator templates that
  write unfold sites edited, `runlcm.py`, `runlcmr.py` deleted, `CompRingRunH.lean` no longer generated.  M29's "375
  unfold sites" is not a blocker.  Per-model case lemmas used by `rw` stay (`rw` keys on the head).  `lemmas/` +
  `tools/` -601.
- `+collapse-lazy-atom`'S SPEC STATED ONCE, ON THE SOFT RUN (track M47, 2026-12-09 evening, Opus, M43 recs 1 to 3;
  `reports-2026-12-09b/track-M47.md`; edf88ed4).  `collapseLS_spec` (`ColWalkS`: the plain records plus the growth of
  the soft entries' `req`) is the one spec; `collapse_spec` keeps its statement and is its case at the empty soft map
  through `collapseLazyAtomLS_lifts`.  The soft definitions and the lift moved unchanged into the low module
  `Ska/CollapseSpecSoft.lean` (from `CompCall`, `SccLoopSoft*`, `CollapseArms`, `RawInvKern`, `CompRunSoftLift2`; no
  import line changed, no cycle); the plain route (`walkSeq`, `collapseGate_eq`/`_rec`, `colSeq_spec`, `ColWalk.nil`
  / `.trans`) deleted.  Read off the soft spec: `dfGS_collapse` (286 -> 249), `colWalkS_walkR` for `coll_node` +
  `nodeW1_coll` (189 -> 96), `ColHead.spec`, `rfr_collapse`, `collapseLazyAtomLS_none`.  `ColVOK.blk` dropped
  (`ColVOK.back` loses a hypothesis), `colOpsAt_reads` names the call.  The soft spec costs 286 against the plain
  route's 151 and the derivations pay it back (568 -> 396).  `lemmas/` -24; the helper's net from `3ac3a931` -278.
- THREE CALCULI DELETED ONTO THE ORDER `GUp` (track M46, 2026-12-09 evening, Opus, M41 recs 1, 3, 4;
  `reports-2026-12-09b/track-M46.md`; c10ae276).  `KM` (with `KMP`, `kmp_*`, `TagsUp`, the tactic `km`), `BoUp` and
  `BoM` are DELETED: their 87 users read `UpM` / `GUp` (`km_`/`boUp_`/`bom_X` became `up_X`, conclusion the stronger
  `UpM`; `up_monoTryLoop` generic in the map).  Changed statements: `ltag_up` takes `KeysUp g.tags g'.tags` (the
  deleted `TagsUp` unfolded), `BoUpS.liftS` and `boUpS_softSteps` take `UpM m` (stronger, every caller had it); 746
  same.  `KD` and `RB` stay as projections of the order (users in other tracks' files: `KD` 42, `RB` 117), their
  atomic laws now `KD.ofUp` / `rb_ofUp`.  `KC.iff_trip`, `KC`'s laws from `Trip`'s.  The other keeps and carried
  premises not converted (blocked by other tracks' files, no laws, or not shorter: `bind'` still proves transitivity).
  At the merge with M45 `km_sectThread` / `km_sect` went (their users read `up_sect`).  `lemmas/` -297.
- `+sect`'S SPEC GIVES THE SPLIT'S THREE BLOCKS EXACTLY AND A TOTALITY COMPANION (track M45, 2026-12-09 evening,
  Opus, continues M26; `reports-2026-12-09b/track-M45.md`; 3784e23f).  Changed statements: only the spec's
  (`SectThr.chain` gives the join's put with `thTns ths ++ bt.par` and each end's new hop); new `sectThread_total` (the
  threading returns when both ends hop to one join that has a block).  Read off it: `k6s_sect` (445 -> 167; it needed
  only the pointwise `blocks` clause, the exact puts matter only for sums over the map, `HoonMap` has no
  extensionality), `sectThread_ret` (453 -> 124, one `Up.step`), `kurD_sectThread`, `sectThread_keys` (78 -> 11),
  `km_sectThread`, `rg_sect`.  Census: 44 openers left, none a projection (the spec, M41's combinators, linking,
  `CMSim`, `sect_ret` a totality).  At the merge `km_sectThread` took M41's form (`KM.ofUp (up_sectThread ..)`).
  `lemmas/` -730; the helper's net from `22be7dfa` -1,216 (M26 -486).
- THE MODEL VOCABULARY BY HAND; THREE MORE COPIES STATED ONCE (track M44, 2026-12-09 evening, Opus, M40 recs 1, 3;
  `reports-2026-12-09b/track-M44.md`; 4ab0767b).  No kept statement changed.  The vocabulary of `runLCM env true` and
  `runLCH env snd true` is one-line instances over the generic lemmas (`LOKSM.toF := LOKSR.toF (Md := lcModM env
  true) H`) in `CompDirectMTailP` and `CompHintLOKS`; `CompDirectMLS`, `CompHintLS`, `CompHintLSDirect`, `lokh.py`,
  `runinst.py` gone, `loksm.py` and `lokclosure.py` shrink; the direct-call instances need no text at the model.
  Names that must stay per model: `rw` with a generic equation fails on the head `LCMod.run`, dot notation looks up the
  head constant.  `alias_readAv`: the body of `alias_defFirst` and `alias_readsIn` once over `Av` and a cut `E`.
  `finishLUX_prep` (the shared 150-line prefix of `optIn_`/`stIn_finishLUX`), `frameRun_n2` from `kdl_frame_callL`,
  `n11dKept_done` the `.run` of `n11dKept_doneOK`.  Stopped: `RunOKN`/`RunOKNV`, M36's hypothesis swaps, the run
  definitions that differ in `%2` (one run over the call law is a rewrite).  `lemmas/` -745, generators -415.
- ONE FORM AND ONE ORDER FOR THE RELATION CALCULI, PILOTED (track M41, 2026-12-09 evening, Opus, M38 recs 1, 2;
  `reports-2026-12-09b/track-M41.md`; f14871e7).  Changed statements: only the definitions `KD`, `KT`, `QM`
  (`structure` -> `abbrev` of `Raw.Trip`'s relation instance); 547 theorem statements `same`.  `Ska/Trip.lean` (the
  section `Trip` moved from `RawInvCAT`, names kept, plus `Trip.rel`, `ofRel`, `ofSame`, `foldl'`); `RB`, `KM` get one-line
  equivalences (`rb_iff`, `KM.iff_trip`).  THE ORDER `GUp` (`Ska/GenUp.lean`): `re`, `bo`, `id` up, `drop` kept, the keys of
  `blocks`, `tags`, `cond` kept (a census of the state writers finds no primitive that lowers them), with `UpM` its
  calculus, 21 atomic laws and the four walk bundles; `up_forl`, `up_softBond` from the specs alone, `up_sect`,
  `up_forkL` from the walks (the specs' conditions are real).  Of 48 relation calculi 6 are clauses of the order
  (`BoUp`, `KM`, `KMP`, `KD`, `BoM`, `RB`), 10 are keeps, 32 neither.  `RB` 188 -> 31, `KM` 144 -> 30 (projections
  `rb_ofUp`, `KM.ofUp`), `KD`, `BoUp` little.  Verdict: the form is uniformity (-19), the order breaks even at four
  projections (+15) and pays where helpers were walked by hand.  `lemmas/` +88 (file headers).
- `+collapse-lazy-atom`'S SPEC IN THE COND FAMILY; THE SOFT SPEC MEASURED (track M43, 2026-12-09 evening, Opus,
  continues M39; `reports-2026-12-09b/track-M43.md`; 2fe047b3).  No statement changed (`collapseL_open` `same`).
  `collapseL_open` (`CondFamCol`) read off `collapse_spec` (68 -> 53); its helpers `colSrc_spec`, `colOps_spec`,
  `colGate_spec`, `colWalk_spec` and their last users' helpers `walkList_prepD`, `walkLazy_prepD` deleted (252 -> 53,
  ratio 0.21, under the deslop bar of a third); no `CondFam*` opener of the helper is left.  The soft spec of
  `collapseLazyAtomLS` (`ColWalkS`: the plain records plus the growth of `req`, `colReq`) is proved with no premise in
  scratch (330 lines) but NOT landed: beside the plain spec it does not pay (def-first ratio 0.42 to 0.46); the
  `DFNeu` tail of `dfGS_collapse` and the `kcs` run facts do not move.  `raw_collapse` cannot read blocks pointwise
  (`XOK` has no extensionality law).  Helper net from `3ac3a931`: -254 (M33 +91, M39 -135, M43 -210).
- THE HINT AND DIRECT TREES AT THE MODEL; `TInvA` OVER THE AVAILABILITY PREDICATE (track M40, 2026-12-09 evening, Opus,
  M36's leftovers; `reports-2026-12-09b/track-M40.md`; 581a0419).  The H copies were not needed: track C's
  constructors over any model (`XMd`) carry the hint inductions at `lcModMH env`, glued by the five-line `kindWU`;
  `CompHintLSCons`, `CompDirectMLSCons`, `CompHintLSU` and `tools/gen/lokhu.py` gone, the H tree induction is the HU
  one through `CallTreeH.toU` (`finishLUCH_contractCallTreeH` a one-line instance); `LOKSM.toF` stays (a dot-notation
  user).  `coI_finish` shared by `finishLFX_prep` and `guardFinalF`.  `TInvA` takes `Av` (statements change only in the
  `+alias` availability family; `TInvA (AvP bl G) bl G` is the old one): `alias_readsIn` reads one invariant at
  `AvP ∧ UN`, `TInvU` and the six `tavU_*` gone (`OptLinkTotalAvail` 472 -> 199).  NOT done: `LoopRS` for `LoopR` (the
  straight conjunct climbs into `Glue/`, gain at most 481).  `lemmas/` -1,039, generators -183.
- `+collapse-lazy-atom`'S SPEC PAST BREAK-EVEN (track M39, 2026-12-09 evening, Opus, continues M33;
  `reports-2026-12-09b/track-M39.md`; e9a7a823).  One statement weakened, by the brief: `collapseLazyAtomL_toL` drops
  the unused `[HoonMapKeys Map]`; every other statement `same` (`stmt_cmp`).  `collapseSpecL`, `colWalk_cw` (was
  `collapseGate_cw`), `colWalk_kill` with `defsOf_colOps`, `colOpsAt_reads` (were `collapseGate_step`,
  `collapseWalk_prep`), `ga_collapse`, `collapseL_isSome`, `collapse_down` read off `collapse_spec` (509 -> 334 with
  three new spec laws, `ColChain.apart` back).  The spec moved below `CompDown` (`CollapseSpec.lean` imports only
  `CompLazyAgree`; six laws that need `entries`/`ProxyFor` in the new `Ska/CollapseSpecU.lean`).  The helper's net
  from `3ac3a931` is now -44 (M33 +91, M39 -135).  Not projections: `raw_collapse` (an abstract `X` of the new map,
  `HoonMap` has no extensionality), `collapseL_regLike`/`lazyReg` (state equality), `collapse_ok` (below the
  definitions).  Soft records not done (a soft `ColWalk` ~150 lines against 200 of run facts).
- ONE SPEC OF `+collapse-lazy-atom` WITH NO PREMISE; TEN LEMMAS READ OFF IT (track M33, 2026-12-09 afternoon, Opus, M26's
  method; `reports-2026-12-09b/track-M33.md`; 41a329e0).  No statement changed (`stmt_cmp`: every replaced lemma
  `same`).  `Ska/CollapseSpec.lean`: `collapse_spec` for `collapseLazyAtomL ⟨laz, th⟩ g = some (a, g')`, generic in
  `Map` and `S`: `th.args = []`, and either the need is equivalent to `none` (`a = none`, `g' = g`) or
  `+sure-require-look` made the need, `ColHead` gives `r`, `there` and the head state for each of the four shapes, and
  unless dropping `ColWalk r there gH g' vs` holds with one exact record per visit (the look call, the source: `r` or a
  proxy carrying the block's tag, the block exists; every block gets the exact `colOps` of its visits in front; `cond`
  grows only by the proxies).  `collapsePre_spec`, `collapseL_this`, `keeps_`/`keepsA_collapseLazyAtom`,
  `collapseL_none`, `wr_`, `frame_collapseL`, `collapseL_tag`, `cs_collapse` derived (1,061 -> 513).  Verdict: GO for
  the shape (ratio 0.48), not yet for the lines: `lemmas/` +91 (the spec is 644 lines).  Lemmas proved by a combinator
  calculus (`SC`, `GTrip`, `KP`) gain nothing; the soft version is not covered.
- A RANK IN `+fork`'S SPEC; `rg_forkL` READ OFF THE END STATE (track M37, 2026-12-09 evening, Opus, continues M34;
  `reports-2026-12-09b/track-M37.md`; 3a269d82).  Changed statements: only the spec's (`fkSureX` keeps the old blocks,
  the three `_specX` gain a rank conjunct); `rg_forkL`, `rg_forkSure`, `rg_sect`, `forkLoop_spec`, `forkL_spec`,
  `sr_forkL`, `kpa_forkL`, `fs_forkL`, `downParV_forkL`, `forkL_ret` unchanged.  `RkB`/`RkR`/`RkH`: every jump of a made
  block falls in the rank ψ or is the owner's hop; in an entry's island the `%brz` at `z` has rank `4z + 3`, the kids
  `4z + 2`, their join `4z + 1`, the moved label `4z` (label order is not a rank: a nested re-pointing allocates the
  outer moved label first).  ψ is passed in and returned agreeing below the start.  One classification of the end
  state's jumps (`JF`, four kinds of block) gives every fact of `rg_forkL`.  The walks `rg_forkLoop/Forks/Bonds`, the
  island `Isl`, the `JReach` rank deleted (871 -> 205 lines, spec +240).  NOT done: `forkL_ret` (the 18-field `Up`
  post; about 200 lines to gain at high risk).  `lemmas/` -440.
- FOUR GENERATED FAMILIES STATED ONCE OVER THE RUN; THE STRONGER TEXT KEPT, THE WEAKER ITS INSTANCE (track M36, 2026-12-09
  afternoon, Opus, continues M32; `reports-2026-12-09b/track-M36.md`; 0ee8c20a).  No statement used outside its family
  changed.  The direct call's run lemmas over a run `R` whose `%2` is `callLM env true` (`hR` by `rfl` at `runLCM env
  true` and `runLCH env snd true`; new generator `runinst.py` writes the instances).  `CallTreeG lib env N Dh`: the
  direct constructor's premise a parameter, `CallTreeD`/`CallTreeDN` its abbreviations, their lemmas stated once over
  `LCMod`.  The bake chain with `TsAny` (`tsAny_holds`), the `_B` chain its instances, `bakeany.py` deleted.  The `%7`
  texts with any `MinkC7` and `RunOKGBQ.minkAsP` moved up.  `RawInvOutR.lean` (a copy with `DownRk ρ` for `Down`)
  deleted: the rank texts stand, the `Down` ones are instances at `ρ := id`.  `finishLFX_prep` once.  NOT done, with
  reasons: ranks 3, 7, 12, 13 of table32 differ by hypotheses no theorem discharges.  `lemmas/` -1,170, `tools/gen`
  -293; census removable live lines 2,382 -> 1,758.
- THE STEP CALCULI MEASURED: ONE FORM WITH DIFFERENT CONTENT; `Trip.of_end` PILOTED ON `+forl` (track M38, 2026-12-09
  afternoon, Opus, continues M35; `reports-2026-12-09b/track-M38.md`; b3ba0642).  No statement changed (246 same).  Census
  (`Calc.lean` over the compiled environment, `scratch-2026-12-09b/track-m38/`): 79 calculi on a run, 75 state-level by
  definition (70 relate start, answer and end; 5 two-run simulations); 64 have per-helper lemmas, 1,102 lemmas and
  15,889 lines over 176 helpers, plus 995 laws (7,208 lines: 531 combinator laws in 3,826 lines that each calculus
  proves again, 464 atomic-step laws).  By shape: totality `Ret` 3,513, pre/post 4,041, count 4,731, relation or kept
  clause (48 calculi) 2,253, simulation 1,351.  Skeleton 29% of the per-helper lines, statements 25%, content 46%.
  Pilot: `Trip.of_end` (one end-state rule for `HT`, `GTrip`, `BTrip`, `BoT`, `Trip`) and `rg_hop`; `ht_forl`,
  `hr_forl`, `forl_ret`, `kus_forl` read off `forl_spec` (75 -> 51 lines).  Verdict: merge the FORM (every calculus an
  instance of `Trip`: the 531 combinator laws become `Trip`'s 10) and the 48 relation calculi into the one order; the
  pre/post, count, totality and simulation content stays.  `lemmas/` -10.
- THE "EVERY TRACE" COPIES ABSORBED BY ONE BOOLEAN INDEX; FOUR CENSUS FAMILIES AND THE DOC-NAMED COPIES STATED ONCE (track
  M32, 2026-12-09 afternoon, Opus, continues M29; `reports-2026-12-09b/track-M32.md`; 0574616a).  No statement used
  outside its family changed.  `AtTr every A t` (`A t`, or `∀ t', A t'`): `RunOKGBQ every`, with `RunOKGB` and `RunOKGBT`
  its abbreviations; `SemGBT`, `SemGBBT`, the copied structure and `finishTop_genBT` deleted; `runOKGBQ_sevenL`,
  `unaryGBQ_ok`, `runOKGBQ_of_next` and the `RunOKGBQ` projections give the trace copies as one-line instances.
  `six_doneQ` takes the bounds of the needs the fork holds: `six_doneGB`, `six_doneGBW`, `sixTopD_six` and the generated
  `six_doneGBN`, `six_doneGBWM`, `six_doneGBWN` its instances (`CompSixLSR` 492 -> 141).  A stronger copy downstream
  moved up, the weaker one its instance (`monoTry_goW`, `n5Pre_okK`, `kernGate_okW`, `kern_specW`; `CompKernW.lean`
  merged into `CompWholeKern.lean`).  NOT done: `RunOKN`/`RunOKNV` (different fields and `sem`; one structure breaks the
  anonymous constructors in 21 to 28 files), the generated families (need the source stated over the run).  `lemmas/`
  -3,113; census removable live lines 3,311 -> 2,382.
- `fs_forkL` FROM THE EXACT SPEC OF `+fork`'S LOOP (track M34, 2026-12-09 afternoon, Opus, continues M30;
  `reports-2026-12-09b/track-M34.md`; b01a020f).  Changed statements: only the spec's three `_specX` (a last conjunct
  `Made ...`); `fs_forkL`, `downParV_forkL`, `downParV_forkStack`, `fs_forkSure`, `forkLoop_spec`, `forkL_spec`,
  `kpa_forkL`, `sr_forkL`, `rfrom_agree`, `downParV_agree` unchanged.  `MadeB B ρ es ks u b`: a block the run made has
  as parameters a sure need of the input tree at its owner, and every register a jump passes is a returned tree's
  register at `u` or the jump is the owner's hop; `Made` over `[lo, hi)`; `NodeX` gains `own` and `made`.  `DPV` needs
  no rank: a path of the end state projects by owners onto a path of `g` (`proj`).  The mutual `fs_forkLoop/Forks/Bonds`
  and the `+insert-hop` splice chain deleted (1,340 -> 757 lines, spec +151).  What still needs the rank: `RPres`
  (`reach`, by `rg_forkL`'s rank) and `NoCyc` in `downParV_forkL`/`downParV_forkSureW`.  NOT done: `fk_` (a bound on an
  abstract `D`) and `CollapseRun`'s `+fork` walks (two runs in lock step) are not per block.  `lemmas/` -626.
- EXACT SPECS OF `+forl`, `+soft-bond`, `+past-fork`; NO-GO FOR SMALL HELPERS (track M35, 2026-12-09 afternoon, Opus;
  `reports-2026-12-09b/track-M35.md`; ccc7244f).  No statement changed.  `forl_spec`: `forl r o` at `g` returns
  `(g.bo + 1, g.bo + 2)` and `forlEnd r o g` (`re` +2, `bo` +3, the join and the two side blocks unless dropping), by
  `rcases g; cases drop <;> rfl`; `softBond_eq` over the call's entry in the soft map; `pastFork_eq`.  32 effect
  lemmas rewritten over them (2,124 -> 1,884 lines, spec declarations included).  Verdict (PLAN-DESLOP 4.4): NO-GO
  for all three (`+forl` 88% of today, `+soft-bond` 98%, `+past-fork` slightly worse).  What did not move: the
  statements, and the six STEP CALCULI (HT, GTrip, Ret/Up, SCR, BTrip, KUS), each proved step by step over the same
  steps, which an end-state equation does not shorten.  `+lazy-shut` skipped (its effect is `+kern`'s); `+soft-new`
  already its own spec.  `lemmas/` -93.
- `kpa_forkL` FROM THE EXACT SPEC OF `+fork`'S LOOP; THE `QuietSteps` WALKS INSTANCES OF THE WALKS WITH A POST (track M30,
  2026-12-09 afternoon, Opus, continues M27; `reports-2026-12-09b/track-M30.md`; 1a2717e9).  Changed statements: only
  the spec's (`FkY` gains `ownE`, the owner of a moved body is an entry; `FkFront` carries `E (ρ o)`; `forkLoop_specX`,
  `forkForks_specX`, `forkBonds_specX`, `fkSureX`); their other caller `sr_forkL` compiles unchanged; `kpa_forkL`,
  `forkLoop_spec`, `forkL_spec`, the ten `qs_` walks unchanged.  `qs_goodSteps`: a `QuietSteps` predicate paired with
  every run's post is a `GoodSteps` instance at `G = True` (no law changed: `QuietSteps.bind` covers every `a`); the
  `qs_` walks are one-liners, the Quiet section of `ArmWalkNeed` deleted.  `invA_moved` (`KPA.same` for `+fork`):
  `kpa_forkL` sorts the final blocks by `FkY.old`, `NodeX` and `PutX`; the mutual `kpa_forkLoop/Forks/Bonds`,
  `KPA.insertHop'`, `KPA.copyTag'` deleted.  NOT done: `forkForks_ret` (629-line closure) needs eight more spec facts
  (a role map, the island chain, exact tags, ...): about 680 new against 654 old alone; exact tags do not make `rg_`
  or `fs_` projections (neither reads a tag).  `lemmas/` -124.
- TWO MORE `CrInv` THEOREMS INSTANCES; A GUARDED SOFT BUNDLE; THE LAST `%6`/`%2` RESTATEMENTS GONE (track M31, 2026-12-09
  afternoon, Opus, continues M28; `reports-2026-12-09b/track-M31.md`; 6e99efca).  `stmt_global`: 56,965 same, 3 changed
  (`as_crashNeedS`, `as_sureNoneS`, `as_sureLoopS` gain the guard; used only in their family), 4 moved.  `comp_run_n4C`,
  `comp_run_n3C` are `linkM_four`/`linkM_three` at `crInv_gInv` (232 -> 27).  `SoftStepsG A Q P` (the ask guarded by
  `A ned`): `kcsOA_crashNeedS`, `kcsOA_medeLoopS`, `kcsT_sureNoneS`, `kcsT_sureLoopS` instances (whole files -4); the other
  373 lines of guarded walks need a bind with a post on the step's result (`look`), a guard on the source register
  (`src`) or a relation of two needs (`pair`).  `comp_run_n2` and the four R restatements removed with 5 audit rows,
  `res_n6_nlR`'s row added (the audit prints the same facts).  `cr6s_s01` an instance of `cr6_s01_step`.  The five
  `CrInv` theorems left stay for reasons: `CrCopyOk` is weaker than `CopyH`, `CrRes` stronger than `GRes`, `Cr2Parts`
  covers fewer goals than `PartM`.  `lemmas/` -285.
- ONE SPEC OF `+sect` WITH NO PREMISE; TWENTY `+sect` LEMMAS READ OFF IT (track M26, 2026-12-09 midday, Opus, M18's method;
  `reports-2026-12-09b/track-M26.md`; 92e1f744).  No statement changed (`stmt_cmp`: 21 rewritten theorems `same`).
  `Ska/SectSpec.lean`: `sectThread_spec` gives `SectThr`, every block exact (the join gets the fresh registers as new
  parameters in front, the two ends hop with the new arguments in front, no jump target changes; `re` up by `|ths|`; the
  new parameters' definitions are distinct proxies a branch made whose tag does not name `rid`, and `cond` re-points
  exactly those; `bo`, `id`, `drop`, `tags` kept; a `chain` clause gives the final state as one equation); `sect_specF`
  covers `+sect` whole.  Derived: `sectThread_desc`, `downParV_sectThread`, `sect_frame`, `rg_sectThread`, `sectS_rel`,
  `ks_sectThread` and 14 more, 1,720 -> 604 lines, 33 helpers deleted.  NOT derived: `k6s_sect` (needs the put blocks
  exactly), `rg_sect` (the `RG` chain through emits and tags), the totality lemmas (a spec starts from a run that
  returned).  CU9's fact ("no entry of `laz0` reaches `barg` before `+sect`") is NOT given: it is about the state the
  branch runs leave; the spec carries "not reached" across `+sect` (no jump target changes).  `lemmas/` -486.
- THE SECOND `+run` INDUCTION OVER `CrInv` IS AN INSTANCE; `comp_run_n2` TAKES THE `linkT_ind` FORM (track M28,
  2026-12-09 midday, Opus, continues M23; `reports-2026-12-09b/track-M28.md`; c300dcb6 on 620332c4 = 740bec44 + aadf98cb).
  ONE statement changed, by the coordinator's decision: `comp_run_n2` (read by nothing outside `Compiler/CompRun*`) is
  now `comp_run_n2L`'s statement, an alias; `comp_run_all_c` (a 69-line second proof of the whole `+run` induction over
  `CrInv`) is `comp_run_all_l` at `crInv_gInv`, 15 lines, and `cr2_model` went.  `kcsW_walkLazyS/Forks/Bonds` were a
  second copy of `kcsN_walkLazyS` and went; the `kcsOA_*` walks did NOT become `SoftSteps` instances (`ask` is
  unconditional, the OA fact holds only at a clean need).  `cr6f_s03` an instance of `cr6_f03_step`, `runt.py`'s
  `cr6s_s01T`/`cr6f_s03T` from the step generics' proofs; `kerf_inv` reads `kerfT_res`; the seven printed `%6`
  restatements and their 7 `Audit.lean` rows went (`runr.py` writes the four R ones `AuditRunDirect` prints as text).
  `stmt_global.py`: 56,972 same, 1 changed, 7 moved.  `lemmas/` -261, `tools/gen` +80.
- THE THREE CONS RUNS ARE ONE TEXT; THE KEPT DYNAMIC TAGS ONE THEOREM; THE REG VERSIONS INSTANCES (track M29, 2026-12-09
  midday, Opus, continues M24; `reports-2026-12-09b/track-M29.md`; 483698f4).  No statement used outside its family
  changed; no field, switch, family or premise added.  `lokS_cons_runMd` covers the three cons runs (each part the
  strict fact or the flag-free fact), `lokS_cons_runFMd`/`HMd` deleted (3,162 -> 2,234).  `surGBT_n11dKeptB` covers both
  kinds of kept dynamic tag; `surGBT_n11dKept`, `surGBT_n11dQuiet` and `regGBT_n11dKept` are instances; `hintsur.py` 317
  -> 266 (1,993 -> 1,512).  `regGBT_four`/`three`, `collapseL_lazyReg` through `SurGBT.toReg`, `CompHintSurOps.lean`
  deleted (1,940 -> 1,814); three copies of `doneG_of_next` its instances.  NOT done: M20's ring `%2` premise is false
  (`callLMR`'s bell-free case is `callL`: `LCMod` needs no new field), and one parametrized run definition would break
  375 unfold sites (134 in `Compiler/CompRun*`).  `lemmas/` -1,567; census removable live lines 4,886 -> 3,311.
- THE NEED WALKS WITH A POST ON THE RETURNED LIST, PROVED ONCE; NO OUTPUT BUNDLE FOR `+fork` (track M27, 2026-12-09
  midday, Opus, continues M12 and M21; `reports-2026-12-09b/track-M27.md`; 8c3874a6).  No statement changed
  (`stmt_cmp.py`: 20 kept statements `same`).  A new bundle `GoodSteps P G` (`Ska/ArmWalkPost.lean`): the laws of
  `NeedSteps` plus `addOps : G ops -> E o -> ...`, `G []` and `G` kept by the conses `+add-ops` receives; 15 need loops
  with a post on their result (`gs_intoLoop` carries `G` of the growing accumulator, `gs_copyNeed` gives `G` of the
  returned list).  The KB, KSB and KPA need walks are its instances at `G = NoSplit` (360 -> 66); `kpa_forkNeedGo` from
  `forkNeedGo_spec` by `KPA.same`.  `+kern-need`'s `SDBody` is not a law (it holds after `+kern-both`'s `mov`), so it
  stays a run fact.  NOT done, does not pay: a `+fork` output bundle (KPA's walk would be no shorter; `forkForks_ret`
  needs label roles and exact tags `FkX` lacks; `rg_` the islands' order; `fs_` the register-to-label map).
  `lemmas/` -98.
- `+fork`'S SPEC WITH EXACT PUTS; `sr_` DERIVED; THE PILOT ON `+fork` WITH THE DEF-FIRST FAMILY IS NO-GO (track M22,
  2026-12-09 morning, Opus, continues M18; `reports-2026-12-09b/track-M22.md`; 6e7dd53f).  No statement changed.
  `forkLoop_specX` (`forkLoop_spec` its projection) adds `FkY`: past a frontier every new label has an owner among the
  entries and every block there is an exact put (`PutX`: a join, a kid whose arguments are the parameters of a copy of
  its join's need, a `%brz`, an empty hop, or the owner's old block ending in a hop); `NodeX` gives each node's join at
  the counter `g.bo` and its kids' hops.  `sr_` 737 -> 125 lines.  NOT derived: `rg_`, `fs_` (a rank for `DownRk` needs the
  order of one entry's repeated islands, which `PutX` does not carry), and `fi_`, the def-first family's `dfGS_fork`
  closure (2,433 lines): `+fork` rewrites the entries' blocks, so the per-island content of the family
  (`DFEndIsland` 635 + `DFEndForkLoop` 585 = 50% of the closure) stays in any derivation, above the pilot's third.
  Spec 850 -> 1,093 lines; the five walks it reaches 1,974 -> 290; net on `lemmas/` -400.
- THE LINK PREMISES `UnaryLink` AND `NaryLink` EXECUTED AS STATED: 0 DIFFERENCES ON 346 KEYS (track M25, 2026-12-09
  morning, Opus, test-only; `reports-2026-12-09b/track-M25.md`; harness `scratch-2026-12-09b/track-m25/` (`m25dump.py`,
  `M25Check.lean`, `run-all.sh`, about 2 minutes)).  Nothing instantiates `UD` / `F` (nothing calls `direParts_of`), so
  the intended instances were taken from `unaryOut_of_rest`, `UnaryEnvIsR`, `FinTabOK` (`env = envD tabOf`, `snd = snP`,
  `F = finT`).  `tabdump.py`'s driver re-run with every `nary.cache` straight dumped, `+compile-unary` and `+compile-scc`
  cold (the `%full` mid state) and warm (after history A), on the 73 one-poke cases (241 keys) and `--reg regsmall` (20
  cases, 105 keys, 40 with real rings); the re-dumped tables are byte-identical to `tabdump.txt` / `regtabdump.txt`.
  `UnaryLink`: 275 hint-free straights the same noun as `finishLUCMR`, 71 hinted ones agree with `finishLUCH` (32 the
  same noun, 39 up to rings, all uniform); `mono` gains no pair in 692 compiles; 830 new `nary` pairs equal the history-A
  straight.  `NaryLink`: the map entry equals the `nary` entry in 692 compiles, 747 new pairs equal history A.
  `FinForm`: the history-A straight equals `finishLFCS2` at all 346 keys.  Liveness control: 346 of 346 differ against
  the next key's model.  Not checked: `PGood` / `UnaryRun` (warm runs stand for reached states), the twins against
  `tabOf` / `envFinT` / `CSet` themselves.
- `+run`'S LINK: THE COPIES M19 LEFT BY IMPORT ORDER ARE INSTANCES (track M23, 2026-12-09 morning, Opus, continues M19;
  `reports-2026-12-09b/track-M23.md`; 740bec44).  No statement changed; `Audit.lean` not edited.  The `%6` originals
  against `runLC` (20 printed, 8 helpers deleted) moved UP into the new top file `CompRunSixInst.lean` as instances of
  the case stated once (`linkM_six` at the model equation `runLC_six`), 971 -> 366, and their R copies follow (891 ->
  210; `runr.py` copies the instances, 14 unprinted R copies no longer written).  `%7` stated once on any run state
  (`LinkM`, `linkM_seven`, the new low file `CompRunLinkM.lean`; `CompRunStSeven` removed), 246 -> 155.  The indirect
  `%2` in `CompRunFiveL` is `linkT_ind` (`CompRunStInd` moved below it), 187 -> 31, and the results in `CompRunResAll`
  are instances in `CompRunStRes`, 287 -> 42.  NOT done: `comp_run_n2` in `CompRunTwo` (127 lines), stated over the
  weaker `CrInv`/`Cr2Parts` that `CompRunCall` reads.  `lemmas/` -1,711; build time of the changed files flat.
- M20'S RECOMMENDATIONS 1, 2, 4 AND PART OF 3: TRACK C'S `runLC` ORIGINALS ARE INSTANCES OF THE TEXT OVER THE MODEL
  (track M24, 2026-12-09 morning, Opus, continues M20; `reports-2026-12-09b/track-M24.md`; 8ce72644).  No statement used
  outside its family changed.  The generic texts over `LCMod` now stand where their originals stood (`lokS_seven env ..
  := lokS_sevenMd (lcModC env) ..`), so `CompLSR.lean` and its copy of the closure are gone (28 files, 15,865 ->
  13,130); the generators read the originals' text back (byte-equal outputs).  A statement with a `match` cannot be an
  instance (its own `match_1`): `runLC_n5_done_split` and 8 other unused instances deleted.  Family 4 through the
  EXISTING `IsReg` conversions (moved up unchanged; a new pair had collided with them), the SurGBT versions in the new
  hand file `CompHintSurKeep.lean`, `hintsurops.py` retired with its manifest row (1,877 -> 1,603).  `sarRun_plainOf`
  and `labRun_plainOf` at `mono` false through `runLCM_false` and `plainN_plainD` (1,866 -> 1,570).  NOT done:
  `RunOKNV` is not `RunOKN` plus fields (`CondFresh` replaces the `cond` equality, `SemNV` holds over every later
  `cond`), and `LoopRS` is already `LoopR ∧ MlStr`; only `binaryNV_ok` became `(binaryGV_ok ..).toNV` (-278).
  `lemmas/` -3,583; census `dups20.py` removable live lines 6,067 -> 4,886.
- THE SOFT TWINS OF THE LOOP WALKS PROVED ONCE OVER THE STATE OF THE MONAD (track M21, 2026-12-09 morning, Opus,
  continues M16; `reports-2026-12-09b/track-M21.md`; 9e520252).  NO premise deleted; the 8 changed statements are inside
  the `BindSteps` family, their types unchanged.  `BindSteps` takes the state `σ` of `StateT σ Option` as a parameter (no
  new field); a new bundle `SoftSteps Q P`; the soft walks proved once in `Ska/ArmWalkSoft.lean` (`walkLazyS`, `kern`,
  `mede`, collapse, coerce, the BoUp need loops): 602 -> 343 lines; net on `lemmas/` -225.  NOT done: KB and KSB's walks
  with side conditions: `NoSplit` / `SDBody` of the lists passed to `+add-ops` hold only as invariants carried through the
  walk (the accumulator of `+into-loop`, the lists `+copy-need` and `+kern-need` return), not as a fact of the lists, so
  a `Good` bundle needs walks with a postcondition on the returned list (a different bundle shape); the `kcsOA` / `kcsW`
  walks in `Compiler/CompRunAllReqOA.lean` (119 lines) could be instances too.
- THE LARGEST LIVE NEAR-COPIES OUTSIDE `+run`'s LINK STATED ONCE OVER A MODEL OF THE RUN: -7,261 LINES (track M20,
  2026-12-09 morning, Opus; `reports-2026-12-09b/track-M20.md`, ranked tables `scratch-2026-12-09b/track-m20/table0.md` /
  `table1.md`; d5cab3ae and its two predecessors).  NO premise deleted, no statement used outside a family changed.  The
  `LOKS` constructors and their `runLCM` / `runLCH` / `KindU` copies stated once over a model of the run `LCMod`
  (`Compiler/CompLCMod.lean`, 196 lines; `CompLSR.lean` written by the new `tools/gen/lokr.py`; `loksm.py`, `lokh.py`,
  `lokhu.py` write one-line instances): 9,679 -> 4,749 lines.  Track D's frame and liveness arms (`RawInvCL*`) over the
  model in place, the inductions at `lcModC` / `lcModM env true/false`, 52 copies deleted, `kdl_labRun` / `kxf_labRun`
  one induction over `mono` (`labRunMb`): 5,636 -> 3,286.  `ksd_run` / `kxs_run` one induction (`sarRunMb`): 870 -> 693.
  Removable live lines by the census 9,345 -> 6,067.  Not merged (one example each in the report): copies with a stronger
  invariant (`RunOKN` -> `RunOKNV`) or other hypotheses, generated definitions of different runs; family 4 (a copy up to
  the sure need) needs two conversion lemmas and an inverted import order; track C's `runLC` files (1,736 live lines)
  stay a near-copy of `CompLSR.lean` (generators read their text).
- THE REST OF `+run`'s PILL LINK PROVED ONCE OVER THE RUN MODEL: -11,079 LINES (track M19, 2026-12-09 morning, Opus,
  continues M15; `reports-2026-12-09b/track-M19.md`; 9eab975a, 6628b1af, 15b78ea3, cc27ebdd).  NO premise deleted, no
  statement used outside a family changed.  By M15's method (the generic statement on the run state above the first
  copy, a wrapper taking the model's equation, every copy an instance, the generators writing instances): `%6` 9,206 ->
  1,834 lines (279 declarations), the indirect `%2` with `%12` 1,660 -> 421, the results `res_*` 1,826 -> 612, `%7` 229 ->
  86, and KM's 33 walks instances of `Ska/ArmWalk*` (240 -> 72).  `CompRunTNGRBase.lean`, `CompRunTNGRFive.lean` (no
  longer written by their generators, imported by nothing) removed with their manifest entries.  Build time of the
  changed files 97.5 s -> 64.1 s.  Left by import order (a generic cannot sit above an original below its own
  dependencies): the `%2` originals in `CompRunFiveL` / `CompRunTwo` (330 lines), `CompRunResAll` (345), `comp_run_n7` /
  `comp_run_n7C`, the `runLC` tower of `%6` (2,815, printed by `Audit.lean`); no generic yet for the `%7` copies at other
  run states and `res_n7` (about 135).
- ONE FULL FUNCTIONAL SPEC OF `+fork`'S LOOP (`Ska/ForkSpec.lean`); FOUR WALKS DERIVED FROM IT, 1,237 -> 165 LINES (track
  M18, 2026-12-09 night, Opus; `reports-2026-12-09b/track-M18.md`; 6fc4a763).  NO premise deleted, no statement changed.
  `forkLoop_spec` (`forkForks_spec`, `forkBonds_spec`) and `forkL_spec`, generic in `Map` and `S`, no family, no
  premise: the counters grow by stated amounts (`re` by 2·regs + labels, `bo` by 1 + 5·labels), the returned trees are
  copies (`LCopy`) with fresh, apart registers and labels (`FR`), nothing changes at `drop`; at `drop = false`, `FkX`
  with an owner map `ρ`: every old block is the same or, at an entry, the old block with an empty hop to a new label it
  owns; every new block is one of four puts (join, kid hop, `%brz`, moved body); new tags and `cond` keys come from the
  owner; `JoinsAt` gives the join of every node.  Derived: `forkL_fkI` (542 -> 64), `forkL_tie` (336 -> 22),
  `forkLoop_fresh` / `forkL_fresh` (172 -> 44), `fkl_spec` (162 -> 26), `Compiler.forkL_spec` (25 -> 9); the spec 850
  lines; net on `lemmas/` -193.  NOT reached (2,262 lines): `rg_`, `fs_` (need the kid hop's arguments, exact labels, a
  role per label), `sr_` (node identity), `ret` (totality: the spec assumes the run returned), `kpa_`, `fi_` (def-first,
  not tried).  Verdict on PLAN-DESLOP 4.4: the families the spec reaches cost 0.07 to 0.26 of before (GO), but the spec
  records new blocks by shape and owner only; M18's first recommendation: exact puts (node identity, kid arguments).
- THE CONTRACTS `hK.rawMono` AND `hK.entryNary` EXECUTED ON REAL CODE: 0 DIFFERENCES; `inFragOnH_of_rest.hM` FALSE ON
  REAL CODE (track M13, 2026-12-09 night, Opus, test-only; `reports-2026-12-09b/track-M13.md`; harness: a copy of
  `tools/hoon/softrun.py` with modes `--raw`, `--raw-alt`, `--sum-raw` in `scratch-2026-12-09b/track-m13/`).  `RawMonoH`
  (A4): the raw whole-subject straight of `+compile-unary` (`finishLUCH`, before `+optimize`) on any fitting subject gives
  what `+mink` gives when every call is answered as `+mink` would; `EntryNary` (A9): the raw n-ary straight of
  `finishLFC` on the split of a fitting subject satisfies `Opt.EntryOK` on every path and oracle.  Classes: `FM` / `FN`
  are implicit and `FM15 × FN15` fails `inFrag`, so every new bell of the registered corpus (25 cases) was taken, by kind
  and hint flag.  Raw callees against `+mink`: 430 bells, 6,970 whole-subject and 4,478 n-ary runs, 0 differences, 0
  `EntryOK` reports; a six-noun oracle: 1,379 bells, 88,256 + 72,357 runs, 0 reports; controls fire on broken subjects.
  B32 FALSE: of 92 real whole-subject keys that answer, 82 fail every necessary condition of `FM15` (the smallest is
  `dec`'s loop `[6 [5 [0 30] [4 0 6]] [0 6] [9 2 10 [6 4 0 6] 0 1]]`: a `%6` and a call, and neither `PlainN` nor `PlainD`
  allows a `%6`): `FM15` holds no hint-free loop, a second blocker of the implicit classes beside `inFrag`.  B29 (the four
  finish facts) holds on 105 + 241 tables; B23 holds where tested, its call part is never reached (no real `PlainN` key
  has a call), and the model optimizer equals the pill's `+optimize` on 471 of 471 ring-free n-ary straights up to 1,500
  bytes.  M13 recommends: retire the `FM15` route, state A9 at every finish of `+compile-scc-in`, restate B23 at
  ring-free straights.
- THE THREE FALSE PREMISES OF THE MIDDLE PASS'S KEY STEP NARROWED TO THEIR USE, 0 FAILURES (track M17, 2026-12-09 night,
  Opus, after M14; `reports-2026-12-09b/track-M17.md`; 7e3ae511).  Statements of premises of `Opt.midKey_ExU_of` changed
  (each narrowed form implies the old): `hopen`'s third disjunct is `KidOrphan bl (ExN bl true cp ge k) K ∧ SskByp bl K`
  (was `SskByp bl K`); `MidCoreRes` (c): `SskByp bl D → ∀ E, EdgeIn bl' J kp E none ∧ ¬ ExU bl' true cp ge E J → Dom bl' D
  E` (was `¬ SskByp bl D`: a relay knower dominates the kept sources after, all `mid_core_sig` used); `MidCopyRes` takes
  `MidSrcCopy`'s three COPY-decision hypotheses and its JOINED clause holds at that `v` only (was `∀ v`).  Consumers changed
  only at the narrowed case (`mid_kid_of_open`, `midKey_ExU_open`, `mid_core_sig`, `midCoreAfter_of`, `midSrcCopy_of`).
  Re-executed with M14's harness: G10 0 failures (loop all vacuous, corpus 14 COPY checks), G9 2,384 loop checks 0
  failures (all 476 relay knowers dominate after), G3 2,316 loop checks 0 failures; the corpus has no COPY decision.  The
  narrowed G3 is still false on the control map `relayPar`, which fails `RelayLive`, so not against the key step.
- FOUR CASES OF `+run`'s PILL LINK PROVED ONCE OVER THE RUN MODEL: -7,413 LINES (track M15, 2026-12-09 night, Opus,
  whack-a-mole session; `reports-2026-12-09b/track-M15.md`; 0ffbccf8, 119c32f3, 2c66924f, 80b152f8).  NO premise deleted,
  no statement used outside a family changed.  The generic statements already existed on the run state but sat BELOW
  the copies; moved unchanged into `Compiler/CompRunStTen.lean`, `CompRunStLeaf.lean`, `CompRunStFiveL.lean`, above the
  first copy of each case; a 12-line `linkT_*` wrapper per case takes the model's equation as its only hypothesis; every
  copy is a 9 to 11 line instance.  `%10` 1,352 -> 88 lines, cons 2,195 -> 94, `%3`/`%4` 3,334 -> 160, `%5` 1,120 -> 72
  (8 files each); with the generic lemmas 9,119 -> 1,651.  The generators write the instances (`runr.py`, `runt.py`;
  counts of `runn.py`, `runhintr.py`); `CompRunTNGRCons.lean` deleted with its manifest entry.  Build time of the changed
  files 303 s -> 69 s.  Left: `%6` (251 declarations, 8,208 lines; its generic runs through the fork and kerf lemmas),
  the indirect `%2` (1,660), the results `res_*` (1,826), `%7` (97, no generic).
- ONE FAMILY-FREE SPEC OF `+kerf`; THE PILOT'S MEASUREMENT ON ONE HELPER IS NO-GO (track M11, 2026-12-09 night, Opus,
  whack-a-mole session; `reports-2026-12-09b/track-M11.md`; fbab4e8b).  NO premise deleted, no statement changed.
  `KerfSpec` / `kerf_spec` (`Ska/DFEndKern.lean`): every run of `kerfS`, no hypothesis: the hop at the fresh label, the
  fresh register, `Quiet`, the soft entries kept but their `req`, every changed `cond` key a proxy of `r` (`kernS_cnd`),
  and at a sane state the `WalkR` / `ReqGrow` walk.  Read off it: the cond family's `condFam_kerfU` (76 -> 44 lines) and
  the def-first family's `dfGS_kerf` + `candC_kerf` (76 -> 48); `softSt_kerf` NOT (7 lines, 16 by the spec).  Net on
  `lemmas/` +64 (the spec 101 lines, saved 60).  Why it did not move further: the families' clauses are NOT monotone in
  the state order, so each keeps its own glue (for example a reason per new `cond` key); `di_kerf` / `mo_kerf` sit before
  the spec in the import order; the combinator families are already 4 to 11 lines.  Input to `PLAN-DESLOP-2026-12-09.md`.
- `+fork`'S LOOPS WALKED ONCE OVER A BUNDLE OF CLOSURE LAWS; NINE TRACKS ARE INSTANCES (track M12, 2026-12-09 night,
  Opus, whack-a-mole session; `reports-2026-12-09b/track-M12.md`; 2ff9a9bb, e8c3cdac).  NO premise deleted, no statement
  changed.  New `Ska/ForkWalk.lean`: `NeedSteps` (the laws `+fork-need` and `+fork-sure` need: `pure`, `bind`, `re`,
  `emit`, ...) and `ForkSteps` (with the laws of the loops); the walk proved once (`fw_forkNeedGo` .. `fw_forkL`).  The
  loop walks of BK, FB, BTrip, KSB, KM and the `+fork-sure` walks of KD, KT, KC, KB are one-line instances (496 -> 307
  lines); net on `lemmas/` -142.  Theorems that open a fork loop: 138 (5,753 lines) -> 102 (5,382).  NOT merged: the
  walks that prove their own clause about the returned trees or need facts of the start state (`rg_`, `ret`, `fs_`,
  `kpa_`, `lc_`, `tkf_`, `forkLoop_fresh`, `fkl_spec`); `FkI` / `forkL_fkI` describe blocks by edges and definition
  sites only and assume `drop = false`, so they cannot give BK / FB's "old body unchanged".
- THREE PREMISES OF THE MIDDLE PASS'S KEY STEP ARE FALSE AS STATED, TWO VACUOUS; THE KEY STEP HOLDS (track M14,
  2026-12-09 night, Opus, test-only; `reports-2026-12-09b/track-M14.md`, harness `scratch-2026-12-09b/track-m14/M14.lean`
  with each statement beside its mirror).  Executed on O50j's 1,817 loop middle steps (3,422 step-level instances) and
  the 73 corpus middle steps (87 instances): `hopen` (G10) fails 7,191 of 7,191 loop checks, all in its third disjunct
  `SskByp K` at a K that is no orphan (smallest: 4 blocks, level 0, a pass that changes nothing); `mid_kid_of_open` uses
  that disjunct only at an orphan, which had 0 checks.  `MidCoreRes` (G9) fails 476 of 2,384 in `¬ SskByp D` of clause
  (c) (440 of 448 at its use site `midGuardTest_of`: the only knower is an empty `hop [none]` block the pass keeps).
  `MidCopyRes` (G3) fails 4 loop and 779 corpus checks in clauses (i) and `RelayInto` (ii), 0 of 3,208 where a COPY
  decision exists, the only case its user `midSrcCopy_of` applies it in.  `MidTwinTest` (G6), `MidRelayTest` (G7): vacuous
  everywhere.  `MidKey` over the unions holds at every step where a premise fails: each premise is wider than its use.
  Also: O50's harness levels omit the orphan case of `KidAt` from `ExN` (they differ from the Lean definition on 655 of
  1,817 loop maps and 11 of 68 corpus maps), so the O50 tracks' vacuous and pass counts were on slightly other sets.
- THE NEED LOOPS, THE LAZY LOOPS, THE ARMS AND `+sect` WALKED ONCE OVER CLOSURE LAWS (track M16, 2026-12-09 night, Opus,
  whack-a-mole session, M12's pattern; `reports-2026-12-09b/track-M16.md`; 40bd6457).  NO premise deleted, no statement
  changed (804 kept declarations in 18 files checked by script).  New `Ska/ArmWalkNeed.lean` (`BindSteps`, `QuietSteps`,
  15 need-loop walks) and `Ska/ArmWalk.lean` (`GetDropLaw`, `ProxyLaw`, `EmitLaw`, `SectSteps`; the lazy-loop walks, the
  arms and `+sect`).  QM, SimM, KC, KD, KT, FB instances throughout; BK, TKS for `+sect`; KSB for `+split`, `+into`,
  `+walk-lazy`.  Need loops 683 -> 244 lines, lazy loops 603 -> 203, `+sect` 100 -> 79; the arm composites were already 3
  to 20 lines per track and only break even.  Total 1,527 -> 799; net on `lemmas/` -664.  Not merged: KB and KSB (laws
  with side conditions `NoSplit`, `BlockOK`, `SDBody`), KSB's `+sect` (frame read from the state), KM (in
  `Compiler/CompRun*`), the soft twins of `RawStSoft.lean` (another monad).
- AT THE UNARY RUN `CondStepOpen` ASKS ONE FIELD, `sect` (track CU9, 2026-12-09 night, Fable, stopped early by the
  account's limit; no report file, the hand-over is `scratch-2026-12-09/track-cu9/NEXT.md`; 56a1f193, 0ac30ac6).  NO
  premise deleted: `UnaryDIOpen` stands because `runCondAt_runKH` still asks `sect`.  `leaf` asks nothing by the new
  clause `CondFam.pk` (both targets of every `%pick` goal of the stack are labels the run made, with a block, that no
  entry of the run's goal tree reaches; `CondFam.pickAns`, `condFam_leaf` with no exclusion); `colForl` and `colInc`
  ask nothing (`condFam_colForlE`, `condFam_colIncE` in the new `Ska/CondFamCol.lean`, `CondFam.dropSub`).  Calculus:
  a guard parameter `Gd` on `ColForlAt` / `ColIncAt` (default none), `MsCol`, `colForlK` / `colIncK`,
  `KUStepsG.forlK` with a new last binder, `KUStepsGS.or`, `kur_colForlU` / `kur_colIncU`.  `runCondAt_runLCS2` (the
  n-ary run) still asks `leaf`, `fork`, `colForl`, `colInc`, `lazyShut`, `kerf`, `mede` where the soft map is not
  empty, and `sect`.  THE BLOCKER OF `sect`: an entry rewritten by `+sect` gets a parameter of the join block `barg`
  as its definition, so the family must know that no entry of `laz0` reaches `barg` before `+sect`, and `CondFam` has
  no clause that names `barg` through the two branch runs; CF1's owner map (`ρ barg = th.there`) gives no-reach of
  `barg` only when the `%6` goal's target is unreached.  Nothing found false.  This line is superseded by
  `PLAN-DESLOP-2026-12-09.md`: no CU10.
- THE REACH CLAUSE `DFReach` IS THE FOURTH CONJUNCT OF THE DEF-FIRST FAMILY; `kerf` AND `collapse` LEAVE `DFStepOpen`
  (track DF6, 2026-12-09 night, Fable, stopped early by the account's limit; no report file, the hand-over is
  `scratch-2026-12-09/track-df6/NEXT.md`; 4b7c50c3 .. 738a3ab6).  NO premise deleted: `dfRunEnd_of` still takes
  `DFStepOpen`, EIGHT fields open (`forl`, `sect`, `lazyShut`, `fork`, `join`, `tail`, `tailBond`, `leaf`).  The family
  is `DFGR = DFGS ∧ DFReach` (laws `gFam_DFGR`, start `dfReach_gen0`); the clause is the author's: from the target of
  one live goal a lazy block of another goal is reached only through the join block of a `%6` whose branches are still
  being compiled.  `kerf`, `collapse` and the first part of `lazyShut` are theorems (`candC_kerf`, `candC_collapse`,
  `candC_lazyShut` from `candC_of_reach`).  THE PRICE: five open fields are WIDER than before: `forl` and `sect` are
  stated at `DFGR`, `fork` has a second conjunct (the clause after `+fork`), `tail` and `tailBond` have a second
  conjunct (`RLike` at a jump of the tail block that is no target of the old top).  `DFReach` is PROVED through
  sameS, collapse, past, copy, copyAll, split, into, simpleNext, pastIf, lazyBound, hop, epil, ohOff / ohRe / ohNeed,
  mede, kerf, lazyShut, leaf (`dfR_hleaf`), forkSure, pastFork, hopJoin (`dfR_hopJoin`), leap, drop, park; under a
  rider through tail (`dfR_tail`) and tailBond (`dfR_tailBond`); ASKED after `+fork`, `+sect`, `+forl`'s test blocks
  and at a tail block's jump to a `LabNil` label.  First blockers: CF1's `FkI.edge` gives plain reach where the clause
  needs reach avoiding a set (`track-df6/FKI-EDGE-ask.md`); the calculus says only "no parameter" of a `LabNil` label
  and of `ForlAt`'s `o`.  `dfGS_collapse`'s premise is NARROWED to a register of the root need.  EXECUTED: the clause
  0 failures at 285,380 checks; the plain form of (T) 0 failures on two of three corpora (the third run was cut).
  Nothing found false.  This line is superseded by `PLAN-DESLOP-2026-12-09.md`: no DF7.
- AT THE UNARY RUN FOUR FIELDS OF `CondStepOpen` ASK NOTHING, `leaf` IS PROVED BUT AT THE FOLDED `%pick` TEST (track CU8,
  2026-12-09 night, Fable; `reports-2026-12-09/track-CU8.md`; 28f391ce .. 38379b7e).  NO premise deleted yet
  (`UnaryDIOpen`, `RunGlobals.rc` stand).  `CondStepOpen` has a parameter `E` (the run's state fact); `runCondAt_runKH`
  takes it at `E = fun s => ¬ SoftNE s` (a weaker premise).  There `kerf`, `lazyShut`, `mede` (`condFam_kerfE`,
  `condFam_lazyShutE`, `condFam_medeE`) and `fork` (`condFam_forkE`, CF1's `condFam_fork` wired: `KUStepsG.forkK` hands
  the state before `re`) ask nothing, and `leaf` is the theorem `condFam_leaf` except at the pure answers of `%1 0` /
  `%1 1` at a goal `%pick` with riders (FALSE as quantified there: the riders' roots sit at both targets, the answer
  keeps one).  Calculus: CALC-MS, a parameter `Ms` on `KUStepsG` / `KUStepsGS`, the fields in `MsAt` form (the old
  ones at `Ms = none`).  NEW CLAUSES: `CondFam.re` (`g0.re ≤ s.g.re`); `CondWhy`'s tree reason carries `g0.re ≤ df`.
  EXECUTED, NOT ADDED (0 failures of 3200 runs, 337 with a rider at a `%pick`): both targets of every `%pick` goal of
  the stack are labels the run made, with a block, that no entry of the run's goal tree reaches.  STILL ASKED AT THE
  UNARY RUN (4): `leaf` (those answers), `colForl`, `colInc`, `sect`; at the n-ary run all eight (the four above only
  where the soft map is not empty).  Track CU9.  Axioms [propext, Classical.choice, Quot.sound].
- `condFam_fork` PROVED: `re` AND `+fork` (`+insert-hop`) KEEP THE COND FAMILY (track CF1, 2026-12-09 night, Fable;
  `reports-2026-12-09/track-CF1.md`; b8b04cc3; new file `Ska/CondFamFork.lean`).  The statement is the field `fork` of
  `CondStepOpen` with FOUR hypotheses in place of its `GXl`: `g0.re ≤ rc`, `rc` defined in no block, in no tree of the
  stack, in no req need.  The last three are the calculus' potential at the state BEFORE `re` (`condFam_fork_gxd`,
  `gxd_fresh`); the first needs a one-line side clause of `CondFam` (the register counter of a run's state is at or
  past its start's).  THE PATH LEMMA `forkL_fkI` has no family in it: an owner map `ρ` (the identity on old labels;
  every jump of the end is a path of the start between the owners; `+insert-hop` moves the body of `ob` to a fresh
  label owned by `ob`); `cond` gains only proxies of `rc`; every register of the forked tree is a parameter of a join
  block its label owns.  The field is NOT yet removed: the site (`KUStepsG.forkK` at `Fk = true`) must hand the
  potential before `re` (track CU8 wires it).  Not executed (the proof went through at the first design).  Axioms
  [propext, Classical.choice, Quot.sound].
- THE RAW N-ARY CONTRACT WITH NO PREMISE ON A SMALLER CLASS; `rawNaryD_dirFrag` KEEPS ITS THREE PREMISES (track RN1,
  2026-12-09 night, Fable; `reports-2026-12-09/track-RN1.md`; cee1477e .. e72194d2).  `rawNaryD_halfCalm : RawNaryD S Map
  lib (HalfFrag lib sixCalm)` has NO hypothesis: the members of `HalfAnn` whose parked `%6` heads are calm (both
  branches `+whole`, `passBoth = some []`: such a head never forks or leaps at a parked goal, `sixParkRuns_calm`); all
  164 executed `%done` compiles and the 84 members are in it (executed membership only).  `NextAnn` / `HalfAnn` take
  the admitted heads `X` as a parameter; `rawNaryD_done` is the generic core.  NOT DELETED: `SixForkPark`,
  `SixLeapCopy`, `DirFragDone`.  WHY (first blockers): `+sect` threads a proxy the branch made through the join block
  (`cond` at `k` goes from `(df, tag)` to `(tn, tag)`), and the class `RunOKGen` (`SemG`, `FrontsG`: quantified over `cf`
  agreeing with the BRANCH's final `cond`) says nothing about the final program then: a redesign of `SemG` / `AgreeGA`,
  not a lemma; phase F has no semantic proof in the tower at any goal; `SixLeapCopy`'s step (b) fails as a black-box
  use of the rest's class and reduces to the fork.  The three premises touch NO executed real compile.  WHAT THE
  TOP'S `hK.rawNary` ASKS BEYOND THIS (README Gaps 37; nothing of it proved): MEMBERSHIP (no theorem takes a reference
  compile to `DirFrag` / `HalfAnn`; `DirFrag` leaves out the indirect call, the direct call with a key, soft calls, a
  callee with a ring, hints, `%12`), THE BAKE (the classes are at the empty bake; `DOf` bakes at the bell's sock), the
  other three n-ary fields of `hK`.  Axioms [propext, Classical.choice, Quot.sound].
- THE PREMISE `DISectDefs` IS DELETED; `CondStepOpen.mono` PROVED (track CU7, 2026-12-09 night, Fable;
  `reports-2026-12-09/track-CU7.md`; 8b44170f .. a7da41a6).  `RunGlobals.cnt` and `UnaryDIOpen.cnt` are gone with the
  definition: the DI side runs at `dFam_keyDK` with the floor `keyDK` (commit A), the stack tie counts the stack above
  the floor (CALC-TIE: `TieD Dl`, `gxd_tieF`), so `sectCnt_at` / `sectCnt_of_slots` have no premise; the req source
  clause of the old premise is `MI.out`, asked in `+sect`'s pre (`Sq`) and given by `kuStepsGS_DMO` (the existing
  premise `RunGlobals.ask`, not widened).  `RunGlobals` asks `rc`, `ask`, `mid`; `UnaryDIOpen` asks `rc` only.
  `RunCondAt` STARTS FROM THE CALCULUS' POTENTIAL `GXD (keyDK fun _ => false) s.g (reqPot s.soft ++ sarR laz)` (commit
  C), and both consumers (`diSectCond_at` in `kuStepsGS_prod` and in `kuStepsGS_DI`) give it by theorem.  `mono`
  left the bundle (`monoKeep_condFam`, `Ska/CondFamMono.lean`; `MonoKeep` has a floor `Ml`).  OPEN in `CondStepOpen`
  (8): `leaf`, `fork`, `colForl`, `colInc`, `lazyShut`, `kerf`, `mede`, `sect`.  WHAT THEY NEED: at a soft map with
  keys `+soft-ask` moves a tree register into a `req` and the first reason of `CondWhy` is lost (`lazyShut`, `kerf`,
  `mede`, `colForl`, `colInc`); linearity at the fields that sit in `KUStepsG` (`leaf`, `fork`: the full CALC-MEAS);
  the path lemma of `+insert-hop` (`fork`).  At the UNARY run every field is read at an empty soft map
  (`condFam_kerfU`), so `runCondAt_runKH` needs only linearity and the path lemma (track CU8).  Axioms [propext,
  Classical.choice, Quot.sound].
- TWO FALSE PARTS OF `DFStepOpen` FOUND BY EXECUTION AND REPAIRED; NO FIELD LEFT THE BUNDLE (track DF5, 2026-12-09
  night, Fable; `reports-2026-12-09/track-DF5.md`; 78a9f3a4, 6930e9d6).  EXECUTED (registered compiles, 396 witnesses,
  1500 random nomms): `PickDrop` FALSE at 1400 of 2652 folded `%pick` tests (`[6 [1 0] [0 2] [0 3]]`), so the field
  `leaf` was unsatisfiable; `TailRun.drop` false at 80 pairs (`%3` / `%4` / `%5` on `%next`); `TailRun.held` holds at
  9264 tail blocks.  REPAIRED: `LeafRun.pick` is gone, `dfGS_pickKeep` has no premise, by the new clause `DFSelf` of
  `DFApart` (the two branch targets of a `%pick` goal the run is at or will be at do not reach each other);
  `TailRun.drop` has the fourth alternative `DefAt` (the block defines the register) and holds where executed.
  OPEN in `DFStepOpen` (10, unchanged): `forl`, `sect`, `kerf`, `lazyShut`, `collapse`, `fork`, `join`, `tail`,
  `tailBond`, `leaf` (`LeafRun.bomb` left).  WHAT THE REST NEEDS: a reach clause in LABEL form (executed, 0 failures at
  285,380 checks; `track-df5/NEXT.md` 4b: from no target of an element the run will be at is an entry label of a lazy
  tree reached without passing a pending `+fork` join or that element's own target), about 45 sites; the calculus
  asks `CALC-TAILBOND-ask.md` (`tailBondO`, `OhSince`) and `CALC-FORL-ask.md`; `join`, `sect`, `fork` wait for
  `RunCondAt`.  THE DF LINE IS PAUSED HERE (coordinator): one field in two agent runs.  Axioms [propext,
  Classical.choice, Quot.sound].
- THREE CALCULUS STEPS (CALC-JOIN2, CALC-TAIL, CALC-START) AND THE FINDING ON THE START OF `RunCondAt` (track CU6,
  2026-12-09 evening, Fable; `reports-2026-12-09/track-CU6.md`; f92b9796 .. 3bca3ab1).  NO field of `CondStepOpen`
  proved: nine open (`leaf`, `fork`, `colForl`, `colInc`, `lazyShut`, `kerf`, `mede`, `sect`, `mono`).  FINDING: none
  is provable from `RunCondAt`'s start (`RG`, `RunPre`, `LL`, `GXl`, the req bound): nothing there says that no key
  of `cond` and no definition is at or above `re`, and the run's measure reaches no field but `sect` (every other is
  `KeepI .. noD ..`).  TESTED (794 adversarial variants, 0 failures; `+collapse-lazy-atom` and `+forl` one step): the
  calculus' own potential `GXD (keyDK K0) s.g (reqPot s.soft ++ every tree of the stack)`, everything below `re`,
  holds at every step; it IS `CondLt` and linearity, so `CondFam` gets no new clause.  ROUTE (coordinator): the
  potential is carried to the branch starts and both consumers of `RunCondAt` give it by theorem; no new premise.
  CALC-START (175cd098): at a floor `Dl`, `KUStepsGS.sect` hands the potential at both branch starts (`SectBD`);
  `kuStepsGS_of` generic in `Dl`.  CALC-JOIN2 (f92b9796): `hopJoin` is handed the two branch runs (`Rj`, `rjK`).
  CALC-TAIL (c96060b3): at a law of made registers `tail` is asked in its site form (`tailO`, `incO`, `ohOff`;
  `TailSite`, `TailJE`).  LEFT (track CU7): the DI side at `dFam_keyDK` with the floor; `DISectDefs` from the count
  (its fourth clause, a req's source is not in its own need, is out of the count's reach: a clause of `DI`);
  `RunCondAt`'s start restated with both consumers; CALC-MEAS (the open fields asked at the run's measure); the
  fields.  Axioms [propext, Classical.choice, Quot.sound].
- `DFStepOpen.hop` PROVED; THE FAMILY HOLDS THE HINT REGISTERS (track DF4, 2026-12-09 evening, Fable;
  `reports-2026-12-09/track-DF4.md`; 982e460c .. f549c54e).  New clause `DFG.hold` (`DFHold`, the ghost field
  `GMark.held`): a register a ghost of the stack holds (the token of a dynamic hint, the sub-need of `%mean`, from the
  step that makes it to the epilogue block that reads it) is below `re`, is its own original, is defined by no block
  modulo `unproxy`, and is in no tree of the stack and in no req need; carried through every construction of `DFG`.
  `kuStepsGS_DFG` and `dfRunEnd_of` stand at `Oh := some f` (CALC-HOP) with the ghost's laws as hypotheses (`GHeld`
  meets them); `hop` left the bundle.  `join` narrowed (CALC-JOIN: `JoinKid.bd0`, `bd1`, `gnx` from the calculus, `low`
  by `joinLow_of_pre`).  CALC-DF (979ed5e7, additive): at a law `Oh`, `KUStepsG.hop` is asked only at a body with no
  register (`RegFree`).  Merged from the calculus line: CALC-JOIN2 (f92b9796: `hopJoin` is handed the two branch runs,
  the run relation `Rj`), CALC-TAIL (c96060b3: the site forms `TailSite`, `TailJE` at `tailO`, `incO`).  WIDENED, NOT
  EXECUTED: `TailRun.held` (the tail's block defines no held register); it rests on "no push between the make and the
  tail" (track DF5 executes it first).  OPEN in `DFStepOpen` (10): `forl`, `sect`, `kerf`, `lazyShut`, `collapse`, `fork`
  (`hok`, waits for `RunCondAt`), `join`, `tail`, `tailBond`, `leaf`.  Axioms [propext, Classical.choice, Quot.sound].
- THREE CALCULUS CHANGES (CALC-COL, CALC-JOIN, CALC-HOP) AND `tail` PROVED (track CU5, 2026-12-09 day, Fable;
  `reports-2026-12-09/track-CU5.md`; 0aaac483 .. 986ced10).  CALC-COL: the switch `Cs` (default the old statements):
  `+collapse-lazy-atom` with `+forl` / `%4`'s block is ONE calculus step (`colForl`, `colInc`), since the family
  `CondFam` fails between the two.  CALC-JOIN (the DF line's ask): `KUStepsG.hopJoin` hands `gnx` (the parked goal is no
  `%next`), the two empty bodies and, under `TpOn Tp`, the state before the park.  CALC-HOP (the DF line's ask): the
  switch `Oh`, fields `ohRe`, `ohNeed`, `epilO`; `epilI` takes the registers made for the epilogue's op.  `KUBinI.tail`
  has a switch `Tn`: the block defines the dropped goal's registers (every call site audited); `condFam_tail`,
  `condFam_emitG` with a `blockDefs` alternative: the field `tail` of `CondStepOpen` is PROVED.  The bundle stands at
  `Cs = true` and `Fk = true` (the unary lemmas are generic in `Fk`).  FINDINGS: `mono`, `lazyShut`, `kerf` need
  `CondLt` (every key of `cond` below `re`), a clause no family has; a CYCLE: `CondFam` wanted the DF family's
  linearity, the DF family's `fork` wants `DI × SoftSt`, whose `sect` wants `RunCondAt`; so `CondFam` gets its own
  linearity clause (coordinator; look at the count `keyDK` first) and the DF line's `hok` waits for `RunCondAt`.
  OPEN in `CondStepOpen` (both run kinds): `leaf`, `fork`, `colForl`, `colInc`, `lazyShut`, `kerf`, `mede`, `sect`,
  `mono` (track CU6).  Axioms [propext, Classical.choice, Quot.sound].

- `DFStepOpen.simple` PROVED; THE FAMILY IS `DFG ∧ DFSide ∧ DFBare` (track DF3, 2026-12-09 day, Fable;
  `reports-2026-12-09/track-DF3.md`; 3564f99d .. a07604d8).  New clauses (`Ska/DFEndBare.lean`): `DFBare.bare` (an element
  of the goal stack whose goal is `%done` has no rider) and `DFBare.soft0` (a goal stack none of whose goals has a target
  has no soft entry); `gFam_DFBare`.  `simpleRun_of`: `SimpleRun` from the family, the field deleted.  Sub-premises of
  the fields left proved and removed: `TailRun.soft0`, `JoinKid.done`, `LeafRun.axis`, `LeafRun.imm` (`tailRun_imm`), the
  bombs' `TailRun` but `drop` at a `%next` goal (`tailRun_bomb`, `tailRun_bombNN`).  `joinLow_of_pre`: `JoinKid.low` from
  the family before the park (for CALC-JOIN, which the calculus line has since made: a4a1628e).  FINDINGS: `tail` /
  `tailBond` are not provable from the family as stated (the fields are over an arbitrary block; what the block reads
  first and defines is known only at the calculus' about 25 call sites: a CALC-TAIL ask); `PickDrop` looks false as
  stated at `[6 [1 0] a b]` at a goal with no register (not executed); `fork`'s `hok` is `SoftSt`'s entry clause and
  wants the product with `DI × SoftSt` at the DF switches.  OPEN in `DFStepOpen`: `forl`, `sect`, `hop`, `kerf`,
  `lazyShut`, `collapse`, `fork`, `join`, `tail`, `tailBond`, `leaf` (track DF4).  Axioms [propext, Classical.choice,
  Quot.sound].

- THE FAMILY `DFG` REWORKED: `ent` IS GONE FROM `DFStepOpen` (track DF2, 2026-12-09 day, Fable, with four helper
  subagents for the file-by-file repair; `reports-2026-12-09/track-DF2.md`; 307b1f31, 704cbf1f).  `DFOrph` asks its claim
  at every target of an UNMARKED element (ghost class `GMark`; `Pm` marks the pending element of `+fork` / `+fork-sure`
  and the parked goal of a `%6`), and a pending key is live only at a target of a marked `%next` element.  `DFG` has
  two new clauses: `apart` (of two unmarked elements neither's target reaches a target of the other when the other
  holds a register) and `top` (the element the run is at is unmarked).  EXECUTED before the proof (396 witnesses, 501
  registered compiles, DF1's witness, 1500 random nomms): 0 failures except the states between `+forl` and its test
  block; a wider clause (a register at any label unreachable from the other unmarked targets) tested FALSE.  PROVED:
  the seven laws `gFam_DFG` at `Tp := no mark`, `dfG_gen0`, `dfOrph_end` and `dfCoEnd_of_DFG` (without `DownRk`), and
  EVERY field lemma of the 13 `DFEnd*` files without its `hent` hypothesis; `EntStep` deleted; `kuStepsGS_DFG` at
  `Pm := some on`.  CALC-DF (additive): `KUStepsG.park` (a `%6` at a goal with no register parks its goal with the
  mark), `pkG` in `hopJoin`, `GFam.dup0` only at `Tp = none`.  FINDINGS: `TailRun.drop` is FALSE as stated (10 `%4`
  tail blocks of the random nomms: a dropped register at a fork label of the top's lazy is defined by the block
  there and reached from the unmarked sibling's target; the alternative "the block at `x` defines `q`" holds where
  executed); `JoinKid.low` is a fact of the state before the park.  OPEN in `DFStepOpen`: `forl`, `sect`, `hop`,
  `simple`, `kerf`, `lazyShut`, `collapse`, `fork` (`hok`), `join`, `tail`, `tailBond`, `leaf` (track DF3; CALC-HOP and
  CALC-JOIN asked of the calculus line).  Axioms [propext, Classical.choice, Quot.sound].

- THE FAMILY `CondFam` TESTED AFTER EVERY STEP AND SIMPLIFIED; `hopJoin` PROVED (track CU4, 2026-12-09 day, Fable;
  `reports-2026-12-09/track-CU4.md`; 11c690c3 .. 30d1f506).  THE TEST (794 adversarial `enumF` variants at `sndD`, every
  4th corpus record, `enumF` at `sndS`, the unary tables, 800 random terms of depth 4 with constants under `%pick`):
  the family holds with 0 failures WITHOUT the pending reason and without any mark, when `+collapse-lazy-atom` and the
  block that takes its atom (`+forl`'s, `%4`'s) count as ONE step; with a check between them
  `[7 [3 [0 1]] [6 [0 1] [0 2] [0 3]]]` fails (kept guard `checks/Ska/SectCondOrph.lean`); without the orphan 215 of 794
  fail.  A soft reason and a dead-code reason were never needed in an executed run; "every changed definition is from
  `g0.re` on" is FALSE (an old root of the goal's need is the atom of `+collapse-lazy-atom`).  `CondWhy` has TWO reasons
  now: defined, or a register of a need of the goal stack, at a block the run made that the goal's lazy blocks do not
  reach; or an orphan.  The pending reason is removed (`hopJoin` and `sect` drop the two branch elements' ghosts, so
  both fields were false at any family that reads marks; coordinator: accepted).  `KUStepsG.hopJoin` asks a goal with
  no register at `Nr = true` (its one call site has none); `condFam_hopJoin`, `condFam_emitG` (an emit under a stack
  whose elements regroup).  CONSEQUENCE: `collapse` alone and `fork` at `Fk = false` are false as quantified at the
  family; they are to be replaced by composite calculus steps (CALC-COL: collapse with `forlTestO` / `%4`'s block as
  one step; `fork` at `Fk = true`).  OPEN (both run kinds): `tail`, `leaf`, `fork`, `inc`, `collapse`, `lazyShut`,
  `kerf`, `mede`, `sect`, `mono` (track CU5).  Axioms [propext, Classical.choice, Quot.sound].

- TEN OF THE 21 FIELDS OF `CondStepOpen` PROVED (track CU3, 2026-12-09 day, Fable; `reports-2026-12-09/track-CU3.md`;
  3623a0a5 .. fde3951f): `split`, `into`, `copy`, `copyAll` (`condFam_walk`, ONE lemma for every step that walks trees
  with ops in front, over the DF line's `WalkR`; new file `Ska/CondFamWalk.lean`), `pastIf`, `lazyBound`, `past`
  (`condFam_hopTag`), `forkSure` (the old root's registers become parameters of the join block), `meanBond`, `softBond`.
  FINDINGS: (1) `KUStepsGS.softBond` was false at `CondFam` at a goal with forks or bonds (`+soft-bond` bonds
  `sure.laz.nex` alone and drops them): the calculus field is narrowed at `Nr = true` to a sure goal, which its one
  caller has.  (2) `CondWhy`'s second reason now asks that its label HAS A BLOCK, not `o < bo`.  (3) None of the 11
  fields left is "only work": `lazyShut` is false as quantified when the hop block `o` is older than the run;
  `kerf`, `lazyShut`, `mede`, `collapse` at a soft block need a soft reason (`+soft-ask` moves tree registers into a
  soft call's `req`); `tail`, `inc`, `hopJoin`, `leaf`, `collapse` at a sure crash drop a tree, and the orphan is born
  only under linearity (a tree register is defined nowhere and is in no other need); `hopJoin` is false at a goal with
  registers (its call site has none); `leaf` at a constant on `%pick` loses the dropped target's label; `fork` needs a
  path lemma for `+insert-hop`.  COORDINATOR'S DECISIONS (BRIEF-CU4, D1 to D6): a fourth, soft reason; linearity as a
  clause of the family (from a proved count family by product where one has it); `emit` + `+lazy-shut` one calculus
  step; `hopJoin` narrowed to a goal with no register; a dead-code reason for the folded `%pick` leaf if the test asks
  for one.  OPEN (both run kinds): `tail`, `leaf`, `fork`, `hopJoin`, `inc`, `collapse`, `lazyShut`, `kerf`, `mede`,
  `sect`, `mono` (track CU4).  Axioms [propext, Classical.choice, Quot.sound].

- `RunCondAt` RESTATED WITH THE ORPHAN ALTERNATIVE, EVERY CONSUMER A THEOREM AGAIN; `pastFork` PROVED (track CU2,
  2026-12-09 day, Fable; `reports-2026-12-09/track-CU2.md`; 85c41578, da3dc1b4).  EXECUTED before any proof (kept guard
  `checks/Ska/SectCondOrph.lean`): the family-level clause after every step and at every sub-run boundary, adversarial
  `sndD`: without the alternative 63 of 794 fail, with it 0 of 4760 in each of three forms (the last: undefined modulo
  `unproxy`, DF1's `OrphA`).  `RunCondV` has a second alternative (a register made by the run, below the end's `re`,
  defined in no block, not in the result's tree, not in the req registers); `RunCondAt` concludes it at
  `some (reqPot s'.soft)` and takes `∀ y ∈ reqPot s.soft, y < s.g.re`; `CondSite` and `CondWhy` (third reason
  `g0.re ≤ df ∧ Orph ..`) likewise; `sectCondOK_of_site`, `condSite_of_runsV`, `diSectCond_at`, `CondFam.runCondV`,
  `gFam_condFam`, `condFam_leap` / `_drop` / `_neutral` / `_emit` / `_forl` at the restated statements.  NEW:
  `RunCntAt` (`runCntAt_runLCS2`, `runCntAt_runKH`, `RunCntAt.frame`: an orphan stays one through a sub-run),
  `Orph.keep` / `Orph.keepG` (one lemma for every step, from the step's count), `abbrev Orph` under `OrphA`.  FINDING:
  with the orphan reason `same` at the classes `NCR` / `KC` is false as quantified (a step of the class may put a defining
  op in front of an old block); cured by the switch `Ns = true`.  `condFam_pastFork`.  OPEN in `CondStepOpen` (both run
  kinds): `split`, `into`, `pastIf`, `lazyBound`, `copyAll`, `leaf`, `fork`, `forkSure`, `hopJoin`, `inc`, `collapse`,
  `lazyShut`, `kerf`, `softBond`, `meanBond`, `mede`, `sect`, `mono`, and `past`, `copy`, `tail` of `KUBinI` (track CU3).
  Axioms [propext, Classical.choice, Quot.sound].

- `DFStepOpen.ent` IS FALSE AT A REACHABLE STATE; `PesOpen` AND SEVEN FIELDS OF `SoftK1Facts` ARE THEOREMS (track DF1,
  2026-12-09 day, Fable; `reports-2026-12-09/track-DF1.md`; 714366aa .. f7ba24d2).  FINDING: a `%1 k` under `%pick y n`
  emits nothing and answers `%next` at `y` itself (the test is folded); `[7 p [1 k]]` then runs `p` at a top whose target
  `y` the sibling branch's result already reaches, so the top's target is no entry of the stack.  Witness under `%done`:
  `[6 [6 [0 2] [7 [[0 2] [0 3]] [1 0]] [6 [0 6] [1 0] [1 1]]] [1 0] [1 1]]` (the `+split` of the cons).  The 501 compiles
  and 396 witnesses never have the shape ("616 of 616 executed").  What holds at such a top (100 of 100 at 1500 random
  nomms): no register, no rider, and `DFOrph`'s claim at its target; false at the pending element of `+fork` /
  `+fork-sure`, which the family cannot tell apart, hence CU1's mark `Pm` and top predicate `Tp`.  The rework of
  `DFOrph` (the claim at every unmarked target, not at entries) is track DF2.  PROVED, each a field of an open bundle
  before: `DFStepOpen.narrow` (`sameStep_neuDF`, `kuStepsGS_DFG` at `Ns := true`), `dfRunEnd_of`'s `hacyc` (`RG` at the
  run's end), `fork`'s `hrc` (`dfSide_reFresh`, at `Fk := true`), all of `PesOpen` (`pesOpen_finStages`; `DFStages` lost
  `pes`), `SoftK1Facts.lab`, `jmp`, `ent`, `heads` (`softPre_facts`), `k0`, `ned` (the exact block at `plain`:
  `SoftEntP.callX`, `jmpX`, `SoftEntG.intoP`, `lastTo`, `SoftPend.pl`, new clauses of the soft run's family), `sese`
  (`softEmit_sese`, `Ska/DFEndSese.lean`); `orphA_neuK` (an orphan stays one through a neutral step).  OPEN:
  `DFStepOpen`'s `forl`, `sect`, `hop`, `ent`, `simple`, `kerf`, `lazyShut`, `collapse`, `fork` (`hok`), `join`, `tail`,
  `tailBond`, `leaf`; `DFStages.softTry` at kind 2 and `SoftK1Facts.gaps`.  Axioms [propext, Classical.choice, Quot.sound].

- `RunCondAt` IS FALSE AS STATED (AT EVERY `snd`); THE CALCULUS CHANGES FOR `DFG` LANDED (track CU1, first part,
  2026-12-09 day, Fable; `reports-2026-12-09/track-CU1.md`; 4df0d6c5 .. d8866182).  FINDING: at a `snd` that calls a
  formula sound whose product no cons makes, `%6` hands a soft cell need to a branch ending in `%3`,
  `+collapse-lazy-atom` at the root cell need drops the leaf registers, and proxies an inner `%6` made keep them as
  definitions: defined in no block, in no tree.  Witness `checks/Ska/SectCondDead.lean` (trap
  `[[0 2] [6 [0 2] [7 [3 0 1] [6 [0 2] [0 6] [0 7]]] [0 7]]]` of a `%mean`): the clause fails at 216 of 4760 dead-branch
  variants at the adversarial `snd`, at 0 at the suite's.  COORDINATOR'S DECISION: restate `RunCondV` / `CondWhy` with one
  more alternative, the definition is an ORPHAN (`DFOrph`'s notion: below `re`, defined nowhere, in no stack tree, in no
  req need; executed 0 of 4760 at both `snd`), not a law of `snd` (the real `+sound-far` is lawful, but a law would be
  threaded through every `∀ snd`).  In progress on the same track.  CALC-O51: `+forl` + `re` + the test block are ONE
  calculus step (`forlTestO`, `forlTest_of_parts`, `keepI_forlTest_tail`); `SixHist` hands the family at both branch
  starts (`SectB`).  CALC-ENT (for DF1's finding below): `GFam` has a top predicate `Tp`, `KUStepsG` / `KUStepsGS` a
  pending mark `Pm` (`+fork`'s and `+fork-sure`'s pending element) and `Fk` (`fork` over `re` and `+fork`);
  `kuStepsGS_of` at any `Pd`, `Op`, `Hg`; every switch defaults to the old statement.  `runCondAt_runKH` stands under
  `CondStepOpen runKH` (both run kinds have one open bundle, 19 fields).  Axioms [propext, Classical.choice, Quot.sound].

- `MidRelayStop` AND `MidCorePass` PROVED FROM ONE STRUCTURAL PREMISE EACH: `RelayLive`, `MidCoreSeg` (track O50t,
  2026-12-09, continuation of O50s, `reports-2026-12-09/track-O50t.md`; dd5d153d .. 9bf82804).  Aim 0, the property of
  compiler output behind `MidRelayStop`: `RelayLive` (the target `Z` of a relay with arguments has, at every level, a live
  entry other than the relay).  EXECUTED (`R6.lean` modes `KQ`, `KP`, `KG`): holds at all 482 trace maps of 59 corpus entries
  (954 and 549 at their 6 middle-step inputs), 127 with excluded edges; fails at every failing synthetic map (725 of 733:
  `Z`'s other predecessors dead behind a decided test side; 8: the relay is `Z`'s only predecessor); kept by
  `+remove-hops` (0 of 1,437) and `+remove-empty-middle` (0 of 1,584), NOT by `+remove-useless-branching` (1 of 1,585, O50s's
  joined example), so not a `StInv` field.  `Opt.midRelayStop_of` (from `RelayLive`, acyclicity, `TwoNA`; `rj_end_par`,
  `rj_relay_args`, `relayArgs_chain`); `Opt.midCorePass_of` by path splicing from `MidCoreSeg` (a narrowing; its stronger
  form holds at all 1,029 guard cores in use).  `CoreUsed` asks `T` not a relay (narrows `MidCorePass`, `MidCoreRes`).
  `midKey_ExU_of` takes the test sides without arguments.  Axioms [propext, Classical.choice, Quot.sound].
- THE `~` FINISH'S CONTRACT `PlainContract`, SHARED BY BOTH HINT-FREE SOFT FIELDS; `live` OF `PlainLive` FAILS AT HINTED
  BELLS (track S13, 2026-12-09, continuation of S12, `reports-2026-12-09/track-S13.md`; 0c5c6d1e .. f6d0ec82, SR2's commits
  cherry-picked, identical to the landed ones).  Aim 0: the leaf stays at `h = A 0` (every soft field of `LinkedLeft` takes
  `TrOf (Rd17 ArP)`, `Rd17` has `st.hot = A 0`: `hot_of_trOf17`).  `PlainContract` (`BellContract` of every `~`-finish
  straight): `softContract`'s raw leaf at an unpessimized bell is exactly it (`softContractRaw_of_plain`,
  `softContractRaw_of_soft`); where `refR` answers it is a theorem (`plainContract_refR`: `rawNary` at the no-ring form,
  `bellContract_ringSameN`); `plainContract_of` from `hK.rawNary`, `LinkedLeft.inFrag`, `.callee` and ONE premise `PlainSoft`
  (C, OPEN: the contract where `refR` does not answer, a soft call).  `softPessRaw_tab` now asks `DFRunEnd` (I), F2 as SR2's
  `f2Test` (M, executed at all 38; weakened from `readsSelf`), `PassFrameT` (C), `PlainContract`.  EXECUTED `softrun.py
  --live` (cut in ream): `live` of `PlainLive` fails at 70 `~` finishes of 20 bells, all hinted; holds at all 823 hint-free
  and all 56 pessimized ones.  Axioms [propext, Classical.choice, Quot.sound].
- `softHinted`'S `br` LEAF: THE 12 FAILURES EXPLAINED, THE WEAKER BRACKET `TrimBrE` (track SH1, 2026-12-09,
  `reports-2026-12-09/track-SH1.md`, written by the coordinator; 56ea5c0d .. e6012092).  All 12 straights fail at the join of
  the deferred `%mean` that `+soft-emit` emits (plain side `%hmp a v`, a `%defer` key; fail side `%hdp %mean rub`; epilogue
  `brz f` to `%hme a v` / `%hde %mean rum`): path-sensitive with keys as registers still fails at 5 (165, 550, 591, 867, 984),
  with keys' registers as values at none of 1,076 (`tools/hoon/softhintbr.py`).  New `Glue/SoftHintBr.lean`: `TrimBrE E` (hint
  ops of `E`'s keys read as keyless `%hunk` frames), `trimBrE_false` (`TrimBr` at `E = ∅`), `trimBrE_mono`,
  `trimBrE_of_trimBr`, `keptW`, `BrW`, `brW_of_trimBr`, `trim_keeps_brW`, `trimKeepsBr_of_E`.  EXECUTED
  `checks/Glue/SoftHintBrCheck.lean` (13 s): `TrimBrE` at `keptW` at every trim call inside the model's `+optimize`.  ONE
  premise left: `TrimKeepsBrE` (`trim_keeps` / `trimWalk_safe` with `E` on `brOp`, in `Ska/OptTrim*`).  Route for the S line:
  `SoftOptLeaves.br` becomes `BrW` (report 7).  Axioms [propext, Classical.choice, Quot.sound].
- THE UNARY RUN AT EVERY CALCULUS PARAMETER; THE SWITCH `Ns` (track C16, 2026-12-09, continuation of C15,
  `reports-2026-12-09/track-C16.md`; 42f01076 .. 991b6140).  `kur_runHAdd` (the unary run lemmas) at every `Op`, `Hg`, `Ac`,
  `Nr`, `Dl`, `Fl` as `kurs_runCn` is, under `[OpBase true Op] [HintOk Op Hg] [DLo Dl Df] [FlInh Fr Fl]` (instances at the
  defaults; new class `FlInh`: a ghost related by `Fl` to every caller ghost, which `GFam.or` needs to enter a sub-run from
  the A side); `KUStepsGS.or`, `GFam.or` generalized; new `softNE_tailBondS`, `epilHist_orNE`.  `Nr` / `Ok` cannot express
  `NeuDF` (`AddOk` sees neither a new block's jumps nor the state after the step): new switch `Ns` (default false) on `NCRh`,
  `KUStepsG`, `KUStepsGS`; at true `same` / `sameS` are asked only at `SameStep` (`+re`, `+id`, `getCond`, `+set-tag`,
  `+need-ord-alloc-regs`, `doneBlocks`); `kuStepsGS_of` takes `hsame` at any class with the autoParam `hC` (default `NCR`).
  `epil`, `prol`, `inc`, `tailBond`, `prolBond` under `OkSel Ok`.  Non-breaking: `kur_runH`, `kurs_run` and every caller
  unchanged.  `sameStep_neuDF` proved in scratch (`c16/FitNeuDF.lean`), to go beside `NeuDF` in `Ska/DFEndSame.lean`.
  Axioms [propext, Classical.choice, Quot.sound].
- KIND 0 (`%call`) PROVED IN `softInv_k1` (track O49l, 2026-12-09, the O49 line resumed after O49k,
  `reports-2026-12-09/track-O49l.md`; 9e30f89b .. d977b5de).  One proof over the kind: `SoftK1` widened to `kin ≤ 1`, new
  `softPes_step` (`merge`, the re-emitted `plain`, `pes`); `softFreeF_agree` over a label predicate, `softClaim_of` over
  special labels, `softInv_of_step` at an old definition at any label (generalized in place).  `SoftK1Facts`: new field `k0`
  (`last` hops to `plain`, the old `plain` block, not a head), `gaps` one conjunct at kind 0 (no try register but `pro` live
  at `out`), `ned` asked at kind 1 only (derived at kind 0); new `softEmit_kin`.  `DFStages` now asks: `softTry` at kind 2
  only (the `%mean` step with tries; never exercised, [36]), `SoftK1Facts` at kinds 0 and 1 (EXECUTED [30], [33] every
  field, [29], [22]), `PesOpen` (EXECUTED [26]).  Kind 2 not done (the flag is tested again at the re-emitted `epil`).
  Guards K1Check 17 s, SoftCheck 55 s, EndCheck 48 s, FormCheck 50 s, BridgeCheck 9 s.  Axioms [propext, Classical.choice,
  Quot.sound].
- `ParkSix` GONE: THE LEAP RUNS PROVED UP TO THE COPY STEP; `RunG7` OVER A REGION PREFIX; `SixHead`'S TEST FIELD (track B32,
  2026-12-09, continuation of B31, `reports-2026-12-09/track-B32.md`, written by the coordinator; 57cf1758 .. c935b6e1).  `RunG7` takes a
  trailing `pre : List Nat := []` (`NextG7` the instance at `[]`, `KidG7` restated at `[rid]`); `SixHead` asks `NextGC0 lib N env P fc
  c` (proved where `NextAnn.six` builds a head, `Glue.SixPart.nextGC0`; executed by BF3: excludes no head).  New
  `Ska/CompGenLeapRun.lean`: `Comp.runG7_sixLeap` (the parked head whose first step is `+leap` in `RunG7 (fun _ => True)`: the rest
  leaps no more, `leap_twice`, `passN_posL`, `sixNextLC_leap_none`, so no fuel induction; the rest by `+kerf`, phase S, `SixForkPark`
  or `closed0_n6_ent`); `SubSure`, `needCut_rec_sub`, `lazyLeap_parkSub`.  `ParkSix` replaced by `SixLeapCopy` (C: only the copy step
  of the leaping head, `Comp.LeapCopyG`; executed through the whole cons, 4,128 leap runs per env).  `rawNaryD_dirFrag` asks
  `DirFragDone`, `SixLeapCopy`, `SixForkPark`.  Axioms [propext, Classical.choice, Quot.sound].
- `FinNodeAsk` A THEOREM FROM THE RUN'S END AND `FinQuietAsk`; `DMOAsk.colT` NARROWED; THE MAP OF THE UNOWNED RUN FACTS (track W29,
  2026-12-09, `reports-2026-12-09/track-W29.md`; 485cfa98 .. abcec8cf).  `finNodeAsk_of (hend : MeanRunEnd) (hQ : FinQuietAsk) :
  FinNodeAsk` (`MI`'s tree clause at an entry bonded by `HeadNext` gives every case but a quiet node); `FinQuietAsk` (at a `%mean` key
  with no `req` and a root no op defines, the final tree's node is not quiet; EXECUTED in a stronger form by W28v's FinNodeTest bit 4:
  never at 2,376 witness and 483 registered finishes); `treeEs_sub_elEs`; `MeanRunEnd` gains `HeadNext` (`meanRunEnd_of`).
  `DMOAsk.colT` asks only `get soft nex.th.there = none` (`softNone_of_head`: every key below its head, below `bo`; a pure narrowing).
  The coordinator applied W29's glue patch: `NaryRunFacts`' `FinRunFacts` asks `finQuiet : FinQuietAsk` instead of `FinNodeAsk`.  Map
  (report 3), cheapest first: `colT`'s target half (`DFSt.ent` as a family beside `BondAll`), `FinQuietAsk` (a run clause: at a live
  key at least one stack tree is non-quiet), `intoQ` / `fromQ` (false in the abstract; need run clauses), `ArgNoKey` (a family: no
  `cond` key a register of a need, a tree or a jump argument), the robust kids and `RubLoop` (no route known).  Axioms [propext,
  Classical.choice, Quot.sound].
- `+pass` SOUND AT `+mink`; `+leap`'S FILL (track B31, 2026-12-09, continuation of B30, `reports-2026-12-09/track-B31.md`;
  231897c6 .. 9284c091).  New `Ska/CompGenPass.lean`: `passN_nommF` (by induction on fuel; `[10 …]` through `slot_edit_beside`,
  `edit_peg`, `editLoop_sound`), `passN_mink`, `passBoth_mink` (on annotated nomms via `nomm_fwd`).  New `Ska/CompGenLeapFill.lean`:
  `lzS_sem` (one cut: a clean need holds / fits on the product iff the rest does there and `by` on the subject), `leap_parkFill`;
  `leapLoop_parkAt` / `leap_parkAt` generalized in place over a semantics `F` (`LeapSem`).  `sixNextLC_leapStep` (a step that is not
  kerf, phase S or fork is `+leap`, the rest at one less fuel, `copyAll`); `TailAnn.annot`; `SixPart.annot` without its purity
  hypothesis; `ParkSix` / `parkHalfSix` carry the head's annotation `SixAnn` (narrower; B26's execution covers it).  Open: `copyAll`'s
  frame in `RunOKGen`, the fuel as a parameter of `nextG7_sixKerf` / `nextG7_sixNone` / `SixForkPark`.  `rawNaryD_dirFrag` asks
  `DirFragDone` (2,238), `ParkSix` (leap runs), `SixForkPark`.  Axioms [propext, Classical.choice, Quot.sound].
- `DFG`'s `sameS` A THEOREM AT `NeuDF`; `forl` FALSE AS A SEPARATE STEP (track O51w, 2026-12-09, continuation of O51v,
  `reports-2026-12-09/track-O51w.md`; 8e1b6dcd .. a8cf9be1).  New `Ska/DFEndSame.lean`: `dfGS_sameS` at `Nw = true`, any `Rq` with
  `SoftPot`, at a new class `NeuDF` (steps keeping the blocks below `bo` and `cond`, new blocks defining only fresh registers);
  the six steps `same` sees are in it (`neuDF_re`, `neuDF_idM`, `neuDF_getCond`, `neuDF_setTag`, `neuDF_doneBlocks`,
  `neuDF_needOrdAllocRegs`); `kuStepsGS_of`'s `hsame` is at `NCR`, which admits steps that break `DFG`: a CALCULUS narrowing by
  `NeuDF` is needed (fit checked in scratch at `NCR ∧ NeuDF`); `DFG` held at all 526 `+set-tag` steps.  EXECUTED: `forl` FALSE as a
  separate step (`DFOrph` holds before and fails after at 60 of 118 `+forl` steps, exactly where `r` is `+collapse-lazy-atom`'s fresh
  register: the join defines it); after the `%clq` / `%eqq` tail `DFG` holds at 118 of 118: a CALCULUS ask (merge `+forl`, the `+re`
  and that tail into one step).  `LeafRun.axis` held at 9,686 of 9,686 `%0 ax` leaves (9,110 `%next`, 360 `%pick`, 216 `%done`).
  `DFG`: 16 of 18 (open: `forl`, `sect`, both calculus asks).  Axioms [propext, Classical.choice, Quot.sound].
- `TailKeep` A THEOREM (`tailKeep_run`) (track BF4, 2026-12-09, continuation of BF3, `reports-2026-12-09/track-BF4.md`; b311475b ..
  a4dbef9a).  `tailKeep_run` from the branches in `KidG7` and the test in `NextGC0` (both executed by BF3); `HopKeep` (`up`, `clear`,
  `put`, `trans`, `mono`: `+sect`'s threading keeps every block's label and hop target, the parameters except at the join);
  `sectThread_frame` / `sect_frame` extended in place; `tailKeep_of` builds the test's `PremG` itself (`UpBelow`, `Clear` through
  `+sect`, the `%brn` block, `+lazy-shut`'s `+kern`).  `SixForkRest` (now in `Ska/SixForkRunTail.lean`) asks the run's own clauses,
  the witness, `KidFronts`; `runG7_sixFork` takes `KidG7` (`Ka`, `Kb`) and the test (`Hc`).  `KidFronts` needs the B line's kid
  class with `RunOKGen` in it.  Axioms [propext, Classical.choice, Quot.sound].
- `NaryFacts`, `callee` AND `hO`'S USE FROM ONE BUNDLE `NaryRunFacts` (track L2, 2026-12-09, glue from MAP1, report in the
  coordinator's notes; 3a786ba7 .. 8b551510).  New `Glue/NaryFactsOf.lean`: `NaryRunFacts F W` (`RunGlobals`: `RunCondAt`,
  `DISectCount CondCk`, `DMOAsk (AndI DI SoftSt)`, `MidKeeps (RobustKids N)`; `FinRunFacts` at every finish of `F` at a `W` state:
  `RunPre`, `SoftCases`, `CovNode` (theorems at `envD`, not yet at `finT`'s env), `DFRunEnd`, `DFStages`, `FinNodeAsk`, `ArgNoKey`;
  `StrRunFacts`: robust kids, `RubLoop`), `naryFacts_of`, `finFacts_of_run` (`StInv`, `TotInv`, `BakeRegs` theorems).  New
  `Glue/CalleeOf.lean`: `codeInv_of_rd17`, `good6_of_rd17`, `refOptFacts_rd17`, `calleeLeft_of : NaryRunFacts finT (Rd17 ArP) →`
  the `callee` field word for word.  New `Glue/SoftMovesOf.lean`: `sameO_softR`, `sameO_softR_tab` (`hO`'s one use in `softR_moves`
  from `OptTotal` of the source form), `rd17_of_i17`.  FINDING: `hO` and `LinkedLeft.callee` could both be replaced by
  `NaryRunFacts finT (Rd17 ArP)` (after `softR_moves` takes the pair's `SameO`): a SWAP of top hypotheses, put to the user.
  Axioms [propext, Classical.choice, Quot.sound].
- `NaryRunFacts finT (Rd17 ArP)` ASKS ONLY THE LINES' RUN FACTS (track L3, 2026-12-09, continuation of L2; 0f0e5688).  New
  `Glue/FinEnv.lean`: `finCtx_tab` (`FinCtx`: `RunPre`, `SoftCases`, `CovNode` at `{ e with ring := R }` for `envFinT L c = some e` and
  any rings, on `+inlined` with no hot bell, at `ordT L c`: `runPre_of_env`, `envFinT_at` under L1 (`finalStillT_tab`), `covNode_of_run`
  at `refCol_ordT`; `runLCS2_noRing_nex`, `envFinT_noRing`, `runAgree_tab`), `naryCtx_finT`, `naryFacts_finT`; `good6_of_rd17`,
  `codeInv_of_rd17` moved there.  `FinRunFacts` lost `pre` / `cases` / `cov` to `FinCtx`; `NaryCtx F W` new; `finFacts_of_run` takes
  `FinCtx`, `naryFacts_of` takes `NaryCtx`.  `NaryRunFacts finT (Rd17 ArP)` asks: `RunCondAt` (U / C), `DISectCount` (C13: `DISectDefs`),
  `MidKeeps` (O50), `DMOAsk (AndI DI SoftSt)` (no owner), at every finish `DFRunEnd` (O51), `DFStages` (O49), `FinNodeAsk`, `ArgNoKey`
  (no owner), at every straight the robust kids and `RubLoop` (no owner).  Axioms [propext, Classical.choice, Quot.sound].
- WHAT THE FALL'S CONTRACT USES OF F2; `NeedCover` AT DROP-FREE RUNS (track SR4, 2026-12-09, continuation of SR3,
  `reports-2026-12-09/track-SR4.md`; 97f29180 .. 60c952e8).  The forward half needs a ONE-WAY FUEL BOUND (when `+mink` ends on the
  subject at `n`, it ends on the rebuilt subject at `n` with the same result: the fall calls the bell by subject at `n` with no
  Nock step and `OracleFwdAt n 1` answers below `n + 1`), the backward half a fuel-free one-way agreement; a fuel-free F2 does NOT
  suffice (`rebuild_ends_of_contractFwdAt` on `not_contractFwdAt_of_selfCall`).  New `Glue/SoftReadsFuel.lean`: `RebuildBound` (the
  minimal form), `rebuildBound_of_mink`, `fallLeaf_of_bound`, `bellContractAt_of_bound`, `oracleFwdAt_dropCall`.  New
  `Glue/NeedCoverDrop.lean`: `impureEnv`, `DropFree` (decidable), `NeedCoverImp` (C: `NeedCover` at the may need of the run with
  every callee impure), `needCover_of_dropFree`, `rebuildMink_of_dropFree`, `dropFree_of_noPure`, `not_dropFree_drop`,
  `needCover_this`; `rebuildMink_of_forced` (the 33 forced registered falls ask nothing).  EXECUTED: `DropFree` true at all 5 live
  `pess0` falls (u4-8, u5-41 against the dumps; u4-9, u4-53, u5-57 by the source); on the registered sweeps 556 of 2,487 compiles are
  not drop-free, all with a pure callee (`tools/sweeps/NeedCoverDropReg.lean`; `DropFree` exact on the corpus).  Axioms [propext,
  Classical.choice, Quot.sound].
- THE CALCULUS' FLOOR `Dl`, PER-BLOCK CLASS `Ok`, FRAME LAW `Fl` (track C15, 2026-12-09, continuation of C11,
  `reports-2026-12-09/track-C15.md`; babdc546 .. af81c7b5).  Each a new `Option` parameter defaulting to `none` (every field the
  old one; no file outside the calculus edited): `Dl` on `KUStepsGS` (at `Sm = true` `sect` asked only at measures above the floor;
  a family at `Dl = some defD` sees `GXD defD`; `dLo_keyDK`; `kurs_sixNext*`, `kurs_runCn`, `kurs_run` at every `Dl`); `Ok` on
  `KUBinI`, `KUStepsG`, `KUStepsGS` (at `some K` the blocks `hop`, `tail`, `hopJoin`, `brn` emit meet `K` at the emitting state and
  label, `same` / `sameS`'s added ops too via `NCRh`'s `AddOk`; the per-op class an instance `opsK P`: `okSel_opsK`, `addOk_opsIn`,
  `ncrh_opsK`); `Fl` on `GFam` (`enter` relates the sub-run's ghost to the caller's, `leave` asks it; `kur_frAnd` an instance of
  `kur_wrap`; `kurRG_frame`, `kurRG_sub`, every run lemma, `gFam_and` at every `Fl`).  Open: the run at `Ok = some K` (a per-site
  run fact; not executed), `epil` / `prol` / `prolBond` / `inc` / `tailBond` not under `Ok`; `kur_runH` (C14's files) at the
  defaults.  Axioms [propext, Classical.choice, Quot.sound].
- `DISoftAt` OUT OF `UnaryDIOpen`; `DISectDefs` EXECUTED; THE UNARY RUN AT `Sm` (track C14, 2026-12-09, continuation of C13,
  `reports-2026-12-09/track-C14.md`; 43cb3cf3 .. b56c755d).  MAP1 found `UnaryDIOpen.soft : DISoftAt` FALSE (`not_diSoftAt`), so
  the `hD` / `hK` mono routes through `UnaryDIOpen` were vacuous: `UnaryDIOpen` now asks `rc : RunCondAt runKH` and `cnt :
  DISectDefs CondCk runKH` only (the whole-subject run uses the family `DISoftU = SoftNE ∨ AndI DI SoftSt`, `softAt_of` at each
  `%6` arm's start; `kuStepsGS_DI` restated, `softNE_softBond`, `softNE_meanBond`, `kuStepsIS_orNE`, `monoKeep_DISoftU`,
  `gFam_DISoftU`).  The unary run carries `Sm`: `kur_runHAdd` takes `TieD Sm R Gs (addD (Df K) F)`, sub-runs by `kurRG_sub` under
  `KRT`; `kurRG_liftS`, `kur_callLMH`, `kur_sixNextLC`, `kur_callPathDM`, `KUStepsGS.or`, `KUStepsG.ofLiftS` and the kerf /
  collapse / finM lemmas generic in `Sm`; `kur_runH` unchanged; `kuStepsGS_DI` at `Sm = true` with `sectCnt_at`.  EXECUTED: all
  four clauses of `DISectDefs` at every `+sect` (346 unary, 28 reach one; 512 `enumC`; 897 n-ary, 560 reach one): nothing fails.
  Open: clause (iii) (freshness at `kernS`'s `softAsk`); clauses (i) / (ii) from the run's count once `sect` has the floor
  (C15's `Dl`).  Axioms [propext, Classical.choice, Quot.sound].
- `NeedCover` FALSE FUEL FOR FUEL; F2 FROM THE MAY NEED (track SR3, 2026-12-09, continuation of SR2, `reports-2026-12-09/track-SR3.md`;
  2f1b9826 .. dcc49c96).  FINDING (`not_needCover_drop`, `Glue/NeedCover.lean`): `+run-shape` drops the subject need of a pure
  call whose product is unused (Hoon ~4474) but `+mink` runs the call, and how deep depends on parts the need does not read: at
  `[7 [2 [0 1] [1 dropC]] [1 0]]` the plain need is `%none` in both modes (`dropShape`, `dropNeed`), `dropC` pure and total
  (`dropC_total`), at fuel 5 `+mink` ends on subject 0 and runs out on subject 1 (the final results agree; only the fuel
  differs); also at a `%mean` with a known constant clue and formula-formulas left out of the nomm.  Proved:
  `coverLe_collapse_may` (the `%must` collapse reads at least the `%may` union; TESTED on `SccLoopShapeCheck`'s 109 compiles,
  `Glue/NeedCoverCheck.lean`), `coverLe_collapseOf_run`, `collapse_covers_branches`, `diff_of_bake` / `needCover_bake`,
  `needCover_mono`, `needCover_of_may`, `rebuildMink_of_may` (F2 at the pessimized need from `NeedCover` at the may need `m`).
  F2's link asks `NeedCover lib b.less m b.fol` (C, false at a drop); the executed route `∃ d, f2Test` (M) unchanged.  Coordinator's
  decision: SR4 checks whether the fall's contract needs fuel equality from F2 and restates F2 fuel-free if not.  Axioms
  [propext, Classical.choice, Quot.sound].
- `DISectCount` OUT OF `downPar_finishLFCS2_treap`; `DISectDefs` IN ITS PLACE (track C13, 2026-12-09, `reports-2026-12-09/track-C13.md`;
  10a0bd24 .. b0c6ba2c).  The DI product runs at `Rq := reqPot` (O46's req potential; `softPot_req`; C9z's unfiltered `Rq` cannot
  meet `SoftPot.ask`: the source stays in the count in `kurs_collapseRootS`) and at `Sm = true`: `kuStepsIS_prod` takes `SoftPot Rq`;
  `fam_runEnd`, `di_runEnd`, `runSoftKeyR_of`, `runEndDPV_of` at any `Rq` (`h0 : Rq HoonMap.empty = []`) and `Sm` (`tieD_nil`);
  `kuStepsGS_DMO` at any `Rq` / `Sm`.  `DownParVRunAt.lean`: membership and uniqueness proved (`slot_uniq`, `sectCnt_of_slots`,
  `sectCnt_at`: every virtual parameter in exactly one slot; a slot one label, or a `%pick` rider's root at both targets, below
  `bo` by `ElOK`); `sectCondOK_of_site` takes `SectCnt` (`sectCnt_of_gxd` from the old premises).  `downPar_finishLFCS2_treap`,
  `runEndDPV_prod`, `meanRunEnd_of`, `kuStepsGS_prod` ask `DISectDefs` (at every `+sect`: (i) `DefUniq` and every definition below
  `re`, UNTESTED; (ii) no virtual parameter defined in a block, TESTED by C9z; (iii) no req need holds its own source, a theorem at
  the run's end, `softCntSt_of`).  The unary side (`UnaryRunDI` at `runKH`) still asks `DISectCount`.  Axioms [propext,
  Classical.choice, Quot.sound].
- THE CALCULUS ASKS OF `CondFam` (track C11, 2026-12-09, `reports-2026-12-09/track-C11.md`, written by the coordinator; 06129fe5 ..
  4763977d).  Non-breaking: `collapse` as a ghost mark (a law `Ac`: `collapse`'s post at `acG Ac γ x`, `forl`'s pre there, a new
  field `inc` for `%4`'s block, `KUStepsG.incK`; `kur_n3G` / `n4G` / `n5G` at every `Ac`); a narrowing switch `Nr` (`NCRh`'s last
  parameter `Kc`: at `true` `same` / `sameS` admit no `cond` writer, `brn` asked at `%pick` only); `keepI_both` (the first family
  of a product reads the second before the step; `keepI_and` its instance); `kurs_meanS`, `kurs_runCn`, `kurs_run` at every `Op`,
  `Hg`, `Ac`, `Nr` under `[OpBase] [HintOk]`.  Open: `tail` narrowed and `kerf` at a soft lazy block stay family premises (executed
  by U13); `kur_runH` / `kur_runHAdd` / `ofLiftS` at the defaults (C14's files); H15's per-block `Ok`; the frame law.  Axioms
  [propext, Classical.choice, Quot.sound].
- TOP NARROWED: `LinkedLeft` WITHOUT `rest` AND `finRest` (track TOP1, 2026-12-09, from MAP1's finding, `reports-2026-12-09/track-TOP1.md`;
  8b1c6f14).  The two fields were theorems with no premise: new `Glue/Linked17Rest.lean`: `sofChoice_exists : ∀ st COLE, ∃ sof,
  SofChoice st COLE sof` (the former `finRest`), `restAll_sofChoice : RestAll (fun st _ => SofChoice st) W` at any `W` (the former
  `rest`); `finTabOK_of_left` and `full17_linked` use them.  `#check @Glue.full17_linked` identical; `#print Glue.LinkedLeft`
  differs only by the two removed fields (checked by the coordinator).  `LinkedLeft` asks `inFrag`, `callee`, `softContract`,
  `softPess`, `softHinted`.  Coordinator's decision under the standing rule (a pure narrowing).  Axioms [propext,
  Classical.choice, Quot.sound].
- THE `%next` TEST EXCLUDES NO HEAD; `TailKeep` EXECUTED; `KidG7` (track BF3, 2026-12-09, continuation of BF2,
  `reports-2026-12-09/track-BF3.md`; 6a41d746 .. a5dbf46c).  EXECUTED (`checks/Glue/SixForkTest.lean`, 21 s): the candidate
  `SixHead` field (the test in `NextGC0`) excludes no head (B26's 2,064 sites: 3 distinct tests, the frame at 72 runs per env,
  12 at `ofSure [this r]`, 240 semantic runs agree with `+mink`; inside the 5,160 fork runs per env the test's frame at its goal;
  BP1's calling test `cxY` too); `TailKeep` holds at all 5,160 fork runs per env.  FINDING: BF2's plan for `tailKeep_run` fails
  as written: the kids carry the parked block's tag, so `NextG7`'s `TagOK (rid :: region)` fails at every fork run, and BF2's
  `TagCS` of the branches is false at 1,032 of 5,160 (a calling branch's `+kern` proxies the kid's block under the outer tag).
  New `Ska/SixForkRunTail.lean`: `sect_frame` (no tag premise; `sectStep_frame`, `foldlM_sectStep_frame`, `sectThread_frame`),
  `tailKeep_of` restated without `TagCS`, `forkL_park` widened in place, `forkL_park_state`, `premG_kid`, `kid_tag`,
  `entries_kid`, `labUniq_kid`, `KidG7` (`NextG7`'s conclusion under `TagOK region`, no `cond` clause; its decided parts
  executed).  For the B line: a tag-region parameter on `RunG7` (`KidG7` an instance) and the `SixHead` test field.  Axioms
  [propext, Classical.choice, Quot.sound].
- `DFG`'s `leaf` A THEOREM: 15 OF 18 (track O51v, 2026-12-09, continuation of O51u, `reports-2026-12-09/track-O51v.md`;
  af9d6010 .. 06dc8558).  `dfGS_hleaf` (`Ska/DFEndLeaf.lean`) under ONE premise `LeafRun` (run fact), each part at its operator:
  `%0 0`: `TailRun` at the bomb block (EXECUTED 180/180); `%1 k` on `%done`: `TailRun` after `+re` at the `imm` block (38/38);
  `%1 0` / `%1 1` on `%pick`: `PickDrop` (30/30; the dropped target another element's, its kills covered); not executed:
  `LeafRun.axis` at the leaf sites, the bomb for other constants on `%pick` (none in the corpus).  `dfGS_bomb`, `dfGS_leafBomb`,
  `dfGS_leafImm`, `dfGS_pickKeep`, `dfGS_leafPick`, `dfGS_leafAxis`; `dfGS_htail`, `dfGS_htailBond`, `dfGS_hleaf` fit
  `kuStepsGS_of`'s fields (elaborated in scratch).  WEAKER: `dfG_emitBlk` / `TailRun`'s `hjt` (false at all 180 bombs: the dropped
  target is a `+fork` kid's, hopping to the join) asked at `NotEntry`; `V3` / `TailRun.drop` (false at 2 of 180) take `NotEntry` or
  `OrphA`; all 2,682 old blocks hold again.  `dfG_simpleNext` -> `dfGS_simpleNext`, `dfG_leafAxis` -> `dfGS_leafAxis` (with
  `DFSide`); `DFSide.of_same` lets `re` grow; `DFG.of_reLe` (`DFG.of_same` its instance).  Open: `fork` (O51q), `forl`, `sameS`,
  `sect`.  Axioms [propext, Classical.choice, Quot.sound].
- `DFG`'s `fork` A THEOREM (track O51q, 2026-12-09, continuation of O51p, `reports-2026-12-09/track-O51q.md`; 4d9b4673 .. 362a2838).
  New `Ska/DFEndForkInd.lean`: the loop induction over a ghost stack `GS` (the forked tree's entries as nodes of one `%done` rider
  on a fixed base; the invariant `FI` after every step, a transitive frame `FFr` carrying the pending zones, so `forkForks`'
  interleaving is step by step); step lemmas `fi_same`, `fi_proxy`, `fi_forkSure`, `fi_brz`, `fi_island`; case theorems
  `fi_loopStep`, `fi_forksCons`, `fi_bondsCons`; the mutual `fi_forkLoop` / `fi_forkForks` / `fi_forkBonds`; `dfGS_fork` (`hfork`
  at `DFG ∧ DFSide`) under three run facts, all EXECUTED: `hent` (616/616), `hrc` (`rc` a fresh orphan, 158/158), `hok` (no
  entry a soft head or soft `last`, 158/158).  No label distinctness needed.  With O51u / O51v: `DFG` 16 of 18 (open: `forl`,
  `sameS`, `sect`).  Axioms [propext, Classical.choice, Quot.sound].
- `CallBlockPick` PROVED; `+leap` AT THE PARKED GOAL STARTED (track B30, 2026-12-09, continuation of B29,
  `reports-2026-12-09/track-B30.md`, written by the coordinator; 194a41dd .. 1f6eb783).  `Comp.callBlockPick`
  (`Ska/CompNaryTopDone.lean`: `callN_run`, `kerfLBM` from the state after `[brn r z o]` lowered to `g0.re`, `RunOKLS.toGen`,
  `runOKGD_done_of_gen` at `r`); `doneGS_tailN` at every `pk` with no premise; `CallBlockPick` gone from every statement.
  In-place generalizations: `kerfLBM`'s `hsl` to `x < k` (three generated callers, manifest `same`), `runOKGD_done_of_gen` at any
  `r` / start, `unaryGD_ok`, `unaryConv`, `unaryKeep` (`Ska/CompFourTop.lean`).  New `Ska/CompGenLeapPark.lean`: `leap_parkAt`,
  `leapLoop_parkAt`, `lazyLeap_parkAt`, `ParkAt` (`+leap` at the parked goal leaves a rest parked again or entry-free).
  `rawNaryD_dirFrag` asks `DirFragDone` (2,238), `ParkSix` (the leap runs), `SixForkPark`.  Open: `+leap` (no `+mink`-level
  `passN` / `passBoth` lemma).  Axioms [propext, Classical.choice, Quot.sound].
- `DFG`'s `tail` AND `tailBond` THEOREMS: 14 OF 18 (track O51u, 2026-12-09, continuation of O51t, `reports-2026-12-09/track-O51u.md`;
  db4a3c99 .. 90e21fd9).  EXECUTED: `dfG_emitBlk`'s premises at the 20 block sites of `runS` / `callS` (`track-o51/u/u1..u4`, the
  corpus reaches 12): the run-fact record `TailRun` holds at all 2,682 blocks after two restatements in `Ska/DFEndStep.lean`
  (`LiveOut` leaves out registers the block defines: else 667 fail, the call block and `%4`'s block define `pro`; `hU` is 'a new
  tree register at `bo`, no key, `NoLiveGs`' with the pending-key case `PendK`, `DFOrph`'s second alternative: `Untouched`
  fails at 642 (`%11`'s token, `%mean`'s sub-need, `+fork`'s test register), without `PendK` 47; `hdl` uses `NoLiveGs`).  New
  `Ska/DFEndTail.lean`: `dfGS_tail`, `dfGS_tailBond` (at `Nw = true`) under `TailRun`; `Ska/DFEndLeaf.lean`: `dfG_leafAxis` (`leaf`
  at `%0 ax`, `ax ≠ 0`, with `dfG_simpleNext`'s premises).  Open: `leaf`'s `%0 0`, `%1 k` (at `%done`: `dfGS_tail` instances,
  `TailRun` not executed there; at `%pick`: a new step lemma), `fork` (O51q), `forl`, `sect`, `sameS`.  Axioms [propext,
  Classical.choice, Quot.sound].
- `MonoEntry` A THEOREM FROM `MonoEntryRun` (track H16, 2026-12-09, continuation of H15 / HT1, `reports-2026-12-09/track-H16.md`;
  0b5e3900 .. 485d2f69).  New `Glue/MonoLeavesRun.lean`: `MonoEntryRun FM` (three run facts at `runLCH env.noRing snd true ~`:
  `PoisRunEnd` at the members with a `%6`, S, EXECUTED by `MonoLeavesPoisEndCheck`; `RunBrH`, `LiveUndefH` at the members, M,
  EXECUTED by `MonoTrimCheck`), `monoEntry_of_run` (`MonoEntry` from `NoRingRead FM`, `UnaryEnd (ClassUD FM)` and `MonoEntryRun`:
  `monoEntry_of` at `nn = false`, `poisEnd_of_kerf ∘ poisCtxKerf_of_end`, `bracketReads_of`); `classLeaves15_of_end` moved there,
  asking `MonoEntryRun` instead of `MonoEntry` (no `EntryFacts` premise left).  `poisFam_leap` (`PoisFam`'s `leap` law; `entUnder_leap`,
  `allE_leap`); `PoisFam.sub` / `.top` take `EntUnder` (weaker).  The three run facts wait for the calculus (C11: `NoFrame`, `Hg`,
  the frame law; a state- and label-dependent `ok g o ops`).  Axioms [propext, Classical.choice, Quot.sound].
- A MAP OF `MidKeeps`; `MidGuardRelay` AND THE LEVEL INDUCTION PROVED; `MidRelayStop` NOT IMPLIED BY THE INVARIANTS (track
  O50s, 2026-12-09, continuation of O50r, `reports-2026-12-09/track-O50s.md`; dcf48322 .. ac786e2c).  The map (report 3): 13
  open rows of `MidKeeps (RobustKids N)` at `ge = true` with kinds, executions, routes.  Proved: `Opt.midGuardRelay_of`
  (`MidGuardRelay` from `MidRelayStop`; `Opt.mid_test_at`), `Opt.midKey_ExU_of` (`MidKey` over the unions from the kid
  transport `hopen` and the named premises: the level induction tying `midKey_ExU_open` to `mid_src`; `midKey_le`,
  `keptPath_sub`); `midGuardTest_of` takes `MidRelayStop`.  `MidRelayStop` now over KEPT domination (`¬ KeptDom (ExN k) M q`,
  the old form its level 0; a STRONGER premise).  EXECUTED: the 387 relay-kid guard cores have no relay end; the registered
  corpus's 101 stopping relays in 16 entries (51,286 triples): 0 kept-dominated.  FINDING (`R5.lean` mode `KS`, every map
  passing `TotInv` and the arity): on O50j's loop middle steps the kept form FAILS at 1,425 triples and O50r's full form at 8
  (all at tests the pass joins): both forms hold for real code, NOT as consequences of the invariants.  Axioms [propext,
  Classical.choice, Quot.sound].
- EVERY STEP OF `+fork`'S LOOP AT `DFG` (track O51p, 2026-12-09, continuation of O51o, `reports-2026-12-09/track-O51p.md`,
  written by the coordinator; 462736ac .. a2051e2e).  New `Ska/DFEndForkLoop.lean`: `dfGS_proxy` (`+proxy r o`, `r < re`, a
  neutral step through `dfG_neutral`: it compares keys by membership, `keysTo_grow`), `dfGS_iso` (blocks into an isolated
  zone; `softReg_on`, `SoftSese.on`, `gEntry_on`) with instances `dfGS_forkSureAt` (the nested `+fork-sure` at reserved
  labels; `forkSure_gen`, `fsBlocks`) and `dfGS_brz`; `dfGS_close` (proxy, `%brz`, island for one entry), `dfGS_bo`,
  `iso_keep`.  `liveK_of_below` / `rFrom_of_below` over a predicate (the old statement its instance).  `fork` needs only the
  mutual induction over `forkLoop` / `forkForks` / `forkBonds` (`forkForks` interleaves two entries' steps: the invariant
  after each step with a list of open zones) and two `StackEq` steps: NO new premise.  Axioms [propext, Classical.choice,
  Quot.sound].
- `ForkLay` A THEOREM; `SixForkRest` ASKS `TailKeep` (track BF2, 2026-12-09, continuation of BF1, `reports-2026-12-09/track-BF2.md`;
  703c081b .. 4414e502).  New `Ska/SixForkRunLay.lean`: `forkL_park` (`+fork` at the parked goal exactly: nine blocks, the proxy
  `p`, `cond`, tags, the kids' halves), `sixNextForkC_apart` (the forking branch of `%6` in its steps), `forkLay_of_tail`
  (`ForkLay` from the run's `+fork` and `TailKeep`), `tailKeep_of` (`TailKeep` from the tail's steps; no purity, no `hcp`:
  hinted `+past-fork` by `pastFork_lab`, `labUniq_pastSix`), `runLC_six_fork`; `runG7_sixFork` moved there.  `SixForkRest` asks
  `TailKeep` at the run's own `+fork` instead of `ForkLay` (the labels fixed by `forkL_park`).  FINDING: the test at `%next [this
  rc]` cannot come from `DoneGS … true` (a `%pick` goal, another code path): it must be added to `SixHead` (`NextGC0 lib N env P fc
  c` or narrower).  Open: `TailKeep` from the run (report 7.1), `KidFronts`, the witness.  `rawNaryD_dirFrag` asks the same three.
  Axioms [propext, Classical.choice, Quot.sound].
- THE CALCULUS' OP CLASS `Op` AND THE HINT GHOST LAW `Hg` (track C10, 2026-12-09, `reports-2026-12-09/track-C10.md`;
  e19483f3 .. f98611f7).  `Op : Option (Pole → Prop)` on `NCRh`, `BlobOk`, `KUBinI`, `KUStepsG`, `KUStepsGS` (default `none`
  reduces to the old forms: no consumer edited): at `some P` `NCRh` keeps every block's ops in `P` (`KeepSt (OpsIn P)`) and
  the bodies of `hop`, `tail`, `hopJoin`, `tailBond`, `brn` meet `P`; `OpBase Hh Op` (instance-implicit) and every case
  lemma at any `Op` under it; `keepNoTr_*` -> `keepOps_*` at any `P`; new `Ska/RawInvCLKUOp.lean`: `noFrame_of_trOp`,
  `opBase_noFrame` (every step the calculus proves itself is `NoFrame`).  `Hg : Option (Γ → Pole → Γ)` with fields `epil`,
  `prol`, `prolBond` (`True` at `none`), `HintOk`, `epilI`, `prolI`, `prolBondK`; `kur_n11dG` at every `Op`, `Hg` (the
  formula at the moved ghost, the prologue gives back `γ`).  Open: `kurs_meanS` / `kurs_runCn` / `kur_runHAdd` at `Op`, `Hg`
  (the `match` on `meanKonst`; plan in report 3); the frame law (aim 3); H15's state-dependent `Ok g o ops` (design in report
  4: `OpBase` cannot hold for `PoisFam`, so each case lemma takes its blocks' `Ok`).  Axioms [propext, Classical.choice,
  Quot.sound].
- `PoisCtxKerf` A THEOREM FROM `PoisRunEnd` (track H15, 2026-12-09, continuation of H14, `reports-2026-12-09/track-H15.md`;
  a8981fe9 .. 1b3241b7).  `poisCtxKerf_of_end`: `PoisCtxKerf` from ONE premise `PoisRunEnd` (S: the family at the end of the
  top run; its annotation part EXECUTED at `nm1` and all 792 family nomms; its `CondSt` part from track D's `Raw.IL`).  New:
  `PoisFam` (ghost = the marks of pending forks), `gFam_poisFam` (seven laws), `poisFam_drop`, `PoisFam.top_end`; not
  proved: the stack law `leap`.  No `PoisStepOpen` stated (two fields false for `PoisSt`: a read op added by `NC.addOps'`
  breaks the annotation at 1 of 7 cases at `nm1`, executed; a `hop` / `tail` body writing a register its target's facts tell
  loses `+sect`'s fact, argued).  EXECUTED: H14's `hE` in `poisSt_kerf` FALSE at `nm1` and 786 of 792 (the top `brn`'s targets
  get facts from its edges); the corrected `KernGate` (facts and guards at a lazy entry avoid its need registers, below `re`)
  holds at all 792; `poisSt_kernGate` / `poisSt_kerf` generalized in place (`kernGate_none` the old form); every block outside
  `D` jumping into `D` is an enclosing `%6` branch's end (column 19, 0 failures).  Calculus ask: an op class `Ok g o ops` on
  `+add-ops` and the bodies of `hop` / `tail` / `hopJoin` / `brn` (sent to C10).  Axioms [propext, Classical.choice, Quot.sound].
- F2'S TEST AT EVERY PESSIMIZED BELL WITH A FALL; THE LINK'S FIRST STEP (track SR2, 2026-12-09, continuation of SR1,
  `reports-2026-12-09/track-SR2.md`; b3f918c3 .. 24b8a5b9).  New `Glue/SoftReads.lean`: F2 from `∃ d, f2Test d np0 c.need b`
  (`f2Test := forcedS np0 np b.less || readsSelf d np b`; `forcedS` S5's static 'forced' test in Lean, agreeing with S5's
  Hoon result at all 38), `rebuildMink_of_f2Test`; EXECUTED true at all 38 pessimized bells with a fall (pess0 5 of 5:
  u4-8, u4-9, u4-53, u5-41, u5-57, true at depths 0..5; the registered corpus's 33, all in `ream`, all forced; `--set pess`
  has no try).  `callT` (SR1's model): a call of a known formula no table or inline analysis answers gives `same` on an
  exact subject (SR1's guard true from depth 0).  The link: `coverLe_kept` (the kept join `finish` takes as the pessimized
  need reads at least what the canonical plain need reads), `rebuildMink_of_kept` (F2 at that need from ONE premise
  `NeedCover lib b.less (bakeNeedOrd n b.less) b.fol`: C, open, not executable: the plain need covers what `+mink` reads on
  every subject of the sock).  New `Glue/SoftReadsData.lean`, guard `Glue/SoftReadsCheck.lean` (~1 s), sweep
  `tools/sweeps/SoftReadsReg.lean` (6 s, reads `tools/hoon/readsdump-reg.tsv`); `sccreal.py --reads-lib`, `--reads-lean`,
  `--reads-tsv`; MANIFEST row `readsdata`.  Axioms [propext, Quot.sound].
- BP1'S WIDER `%6` TEST WIRED: `DirFragDone` AT 2,238 HARNESS NOMMS; `CallBlockPick` (track B29, 2026-12-09, continuation of
  B28 and BP1, `reports-2026-12-09/track-B29.md`, written by the coordinator; 157f2d54 .. cb59f28a).  `closed0_n6_ent`,
  `Closed0N6`, `closed0_n6`, `nextG7_sixKerf`, `nextG7_sixNone` take ANY test in `DoneGS … true` (the `+past-fork` sides
  through `WrapL`); `c.pure = true` dropped from them and from `SixHead` (so `ParkSix` and `SixForkPark` cover hinted tests
  too, BP1's 944 parked sites, executed); `doneGS_tailN` / `doneGS_tailAnn` at every `pk` (under `%pick` the run of `p`,
  `runOKGD_sevenG`, `+copy`, the tags proved; `tagCS_callBlockPick`, `RunOKGD.copyBunt`); `SixBr := SixPart headF`; the test
  of `NextAnn.n6`, `NextAnn.six`, `HalfAnn.n6` is `SixPart (fun _ => true)`.  `rawNaryD_dirFrag` asks `DirFragDone` (C, at
  2,238 of 12,714 harness nomms, 4,128 fewer), `ParkSix` (the leap runs), `SixForkPark`, and the NEW `CallBlockPick` (C: the
  call block `[brn r z o]` / `+kerf` / `[cal b sub pro]` at `%pick`; executed through BP1's contract, 990,720 runs).
  `Ska/PastForkClass.lean` folded into `DirFrag`.  Axioms [propext, Classical.choice, Quot.sound].
- `PlainFrame` A THEOREM; THE PLAIN `~` FINISH EXISTS; F2 WIRED (track S12, 2026-12-09, continuation of S11,
  `reports-2026-12-09/track-S12.md`; 7271cd65 .. 86cae7c7).  New `Glue/SoftContractFallFrame.lean`: `goJ_live` (two programs
  with the same blocks run alike on registers agreeing on what is live at the entry: a lock-step simulation on
  `Path.Step`, no rank), `execPole_agrR`, `plainFrame_of : PlainLive g ned o → PlainFrame lib g ned o`; `softAns_tab`
  generalized over `pes` in place (`softR_of_finish` its converse direction for the old caller); `plainAt_tab` (the `~`
  finish's existence).  EXECUTED (`softrun.py --state` `ent`, `jlt`, `live`): 0 failures at the registered corpus's 112
  pessimized finishes and pess0's 10 (the control on proxied blocks fails at 76 and 6).  The raw leaf `softPessRaw_tab`
  (now at `h = A 0`) asks `DFRunEnd` (I), `∃ d, readsSelf d s.need c` (M, executed at u4-8 / u5-41; F2 =
  `rebuildMink_of_readsSelf`), `PassFrameT` (C, executed: `PlainLive`, static facts of the final state), and `∀ c0,
  PlainAt .. c0 → BellContract .. c0` (open).  `PassFrame` asks `PlainLive`; SR1's commit cherry-picked (99e8ec80).
  Axioms [propext, Classical.choice, Quot.sound].
- `dfG_emitTop` GENERALIZED: `dfG_emitBlk` (track O51t, 2026-12-09, beside O51o, `reports-2026-12-09/track-O51t.md`;
  38a7df50 .. 81908f43).  `dfG_emitBlk` / `dfSide_emitBlk` (`Ska/DFEndStep.lean`): the new block's body may define registers
  (below `re'`, no key, not the originals of anything live at an entry of the rest, `hdl`) and read registers the new top
  kills at `bo` or orphans; its jumps may go to `LabNil` labels outside every soft region (`OutL`), each with `LiveOut`; it
  may drop old targets (`hjt`) and the old top's trees (`V3`); new tree registers may be `Untouched`; helpers `LiveK.reads`,
  `LiveK.of_agree`, `Untouched.ne_live`, `liveOut_tgt`.  `dfG_emitTop` / `dfSide_emitTop` stay as ~10-line instances (no
  statement changed).  Not through `dfG_neutral` (read off the code: `%4`'s `pro`, made by `+collapse-lazy-atom`, is an
  orphan read at the goal's target, which stays an entry of the old stack).  `tail` / `tailBond` / `leaf` NOT stated; `tail`
  is `dfG_emitBlk` at `E := (G, R)`, `E' := (%next sur o, rs ++ R)` under a run-fact record (a)-(f), NOT executed.  DFG: 12 of
  18.  Axioms [propext, Classical.choice, Quot.sound].
- THE FORK STEP'S ENTRY FRONT PROVED; `SixForkPark` FROM `SixForkRest` (track BF1, 2026-12-09, beside B29,
  `reports-2026-12-09/track-BF1.md`; 48733efd .. 5645d3e5).  New `Ska/SixForkRun.lean`: `frontRG_fork` (the entry's
  `FrontRG` at the re-pointed label from the kids' fronts: a jump into `o` runs the empty fill, `[hop o1]`, `[brz rc k0 k1]`
  on the witness's test value, the kid's fill, the join's parameters as `mov`s, the old body; `runs_movsOf`,
  `execBlob_join`, `entA_join`, `execBlob_brz`, `entA_repoint`, `ForkLay.repoint`; stated at any re-pointed label);
  `runG7_sixFork`: `SixForkPark`'s body from the new premise `Comp.SixForkRest` (C: the run at the parked fork goal except
  its entry front: frame, `nec`, `sem`, `semB`, growth, `ResG`, tags, the layout `ForkLay`, a witness clause, `KidFronts`).
  EXECUTED: `ForkLay` at all 1,292 fork runs (`checks/Glue/SixForkLay.lean`, 1.7 s).  NOT swapped in (not a pure narrowing:
  it drops the front, adds `ForkLay`, `KidFronts`, the witness); the one-line wiring in `parkHalfSix` (report 7.1) is the B
  line's.  Axioms [propext, Classical.choice, Quot.sound].
- `DFG`'s `fork`: THE ROOT STEP AND ONE ISLAND (track O51o, 2026-12-09, continuation of O51n,
  `reports-2026-12-09/track-O51o.md`; 5312a6f6 .. 3cdf953d).  `dfGS_forkSure` takes the kids as `mk x.2.i F Bd` under `hE`
  (the kids' entries carry `laz`'s registers at its entry labels; `hn` gone; the field `hforkSure` its instance `F = Bd = []`
  through `tw_entries_none hn`; at `F, Bd = laz.fork, laz.bond` it is `+fork`'s root step).  New `Ska/DFEndIsland.lean`:
  `dfGS_island` keeps `DFG` and `DFSide` through one island's `+insert-hop` over a ghost stack `Gs -> Gs'` (the island's
  shape `IslAt`; `liveK_isl_back` / `fwd` / `chain`, `rFrom_isl_fwd`, `softReg_*`, `softSese_isl`); its one premise beyond the
  loop's state: the entry label no soft head nor soft `last` (run fact; O51n's 158/158).  Open for `fork`: the ghost form of
  `+proxy` (`keysTo` filters keys: liveness over augmented blocks must depend on keys only by membership), the nested
  `+fork-sure` at reserved labels (`SoftSese.grow` below `bo`), the `%brz` emit, the `forkLoop` / `forkForks` /
  `forkBonds` induction (report 7: the ghost-stack design).  Axioms [propext, Classical.choice, Quot.sound].
- `CondStepOpen` FALSE AS QUANTIFIED: THE `collapse` FIELD; `RunCondAt` OPEN AGAIN (track U13, 2026-12-09, continuation of
  U12, `reports-2026-12-09/track-U13.md`; 6cd78879).  EXECUTED at EVERY step (`checks/Ska/SectCountRun.lean` checks every
  step of `runS`; new guard `checks/Ska/SectCondFamStep.lean`, 29 s): with `rid` the run's own region head (as `RunCondAt`
  uses the family) `CondFam`'s clause holds after every step (corpus, unary, `enumC`; the `+fork` pending case at exactly the
  24 witnesses); at a `rid` no tag holds (and at runs with no region) it FAILS at 18 + 42 + 12 + 6 + 60 n-ary and 1 + 3
  unary runs, always at `collapse`: `+collapse-lazy-atom` puts proxies of its atom register into `cond` before the next block
  defines it (`+forl`'s parameter in `%3` / `%5`, the `inc` block in `%4`); witnesses `MeanForkCheck.enumF` record 40,
  `HintSoftCheck.regs` record 0.  FIX TESTED: the atom register pending until its defining step: the clause then holds
  after every step at every head.  A CALCULUS ask (report 7.1: `collapse` + the defining step as one field, or a ghost mark
  like `Pd`), and (7.2) `KUStepsG.same` admits a standalone `+proxy` (a `cond` writer) so `same` at `CondFam` is false over
  the class: restrict `same` to steps that write no `cond` entry, or name `CondSameOpen`.  No statement changed.
- THE CALCULUS' CLASSES TOO WIDE FOR A BLOCK-CONTENT FAMILY (track HT2, 2026-12-09, continuation of HT1,
  `reports-2026-12-09/track-HT2.md`; 72974c0f .. 9519292f).  FINDING (proved, `Glue/MonoBr.lean`: `not_neutral_brAll`):
  `kur_runH` asks `KUStepsGS` at `Hh = true`, three of whose fields are FALSE for any family implying the bracket at the
  end: the neutral class `NCRh true` contains `addOps o A` for ANY ops (`NC.addOps'`); `hop` / `tail` accept any body
  (`BlobOk true` asks only `b.par = []`); the hint cases (`kur_n11dG`, both `%mean` forms) keep the caller's ghost through
  the body's run (`GFam.leave` cannot recover the level).  So no U12-style `BrStepOpen` is stated (it would be false); a
  reads family for `LiveUndefH` fails the same way.  The coordinator's route (run invariants through `kur_runH`) is
  CORRECTED: the calculus needs (report 7) an op class `Op` on the neutral steps and on `hop` / `tail` / `hopJoin` (the
  hint switch generalized), the hint pair as ghost-moving steps, a frame law relating a sub-run's ghost to the caller's.
  `tu_out`'s `ReadsIn` half is one call of `readsIn_toStraight` (moved with `downRk_mapVals` into `Ska/RawInvCLTopU.lean`;
  `tu_down` its instance).  `RunBrH`, `LiveUndefH` stay (M, executed).  Axioms [propext, Classical.choice, Quot.sound].
- `PassRun` EXECUTED (0 DIFFERENCES) AND A THEOREM UP TO `PlainFrame` (track S11, 2026-12-09, continuation of S10,
  `reports-2026-12-09/track-S11.md`; 2c2e8acf .. 0fff7c0d).  EXECUTED (`softrun.py --pass`, `--pass-k`, `--pass-break`,
  `--sum-pass`: the library copy keeps the plain `~` finish beside every pessimized final straight, its interpreter logs
  every oracle query; at subjects both needs split the two raw straights' results and logs compared): registered corpus 56
  bells, 673 runs (393 at the 33 with tries), pess0 2 runs (318 subjects out of fuel), X1's pess 17 bells, 1,088 runs: 0
  differences; the control differs (199 results, 55 logs).  `SoftW` gains `disj`, `fit`, `pass`; `tries_go` strengthened;
  `coerceSoftM_fall` generalized to `coerceSoftM_go` (the fall, the pass, blocks below `bo` kept); `FallEntry` names its
  program; new `PlainFrame` (C, open, executed through `PassRun`), `passRun_of`, `PassFrame`; `PassRun` conjuncts in
  `fallRun_finishLFCS2_treap`, `fallRun_softR`.  The raw leaf `softPessRaw_tab` asks `DFRunEnd` (I), F2 `RebuildMink` (M),
  `PassFrameT` (C), the plain `~` finish `c0` (`PlainAt`, existence not derived) and `c0`'s `BellContract` (no longer
  `hP`).  Axioms [propext, Classical.choice, Quot.sound].
- `RunG7` OVER THE LABELS IT MAY RE-POINT; THE FORK RUNS OF `ParkSix` FROM `SixForkPark` (track B28, 2026-12-09,
  continuation of B27, `reports-2026-12-09/track-B28.md`; c313bf8b .. 0d03887d).  `RunG7` takes `R` (the goal labels it may
  re-point; growth `GrowFrom R`, re-pointing `RepointG g0 g1 a → R a`; `NextG7` its instance at no label; `GrowR.toFrom`,
  `GrowFrom.toR`, `RunG7.monoR`); `runOKGen_consG0` takes the parked head at `R = fun _ => True` (`frameG_consG`,
  `cd_front_part`, `consFill_park` generalized with a branch for a re-pointed parked block through `FrontRG`; new
  `cd_lab_part`; `ConsSemPreOf` drops two unread hypotheses); `parkHalfSix` takes the fork runs from the NEW premise
  `SixForkPark` (C: a `%6` of `SixHead` at the parked goal whose first step is `+fork` is in `RunG7 (fun _ => True)`; its
  frame EXECUTED at the head's own run, every 4th of the 2,064 sites at 24 goals, 1,292 fork runs, each re-pointing the
  parked block; its semantics only through the whole cons, B26's 5,160 per env).  `ParkSix` only the leap runs (4,128 per
  env).  `rawNaryD_dirFrag` asks `DirFragDone`, `ParkSix`, `SixForkPark`.  Axioms [propext, Classical.choice, Quot.sound].
- `PoisSt` ON THE STATE: THE `+sect` AND TOP `+kerf` STEPS LIFTED (track H14, 2026-12-09, continuation of H13,
  `reports-2026-12-09/track-H14.md`; 04bbb0e2 .. da601b7b).  New `Glue/EntryPoisRun.lean`: `PoisSt` = `CondSt` (`cond`'s keys,
  its definitions and every block register below `re`, no definition a key; `condSt_of_IL`: part of track D's `Raw.IL`) +
  `PoisCtx` of the view; `CondKeep` (`cond` keeps an older `cond`'s entries; `condKeep_sect`: `+sect` re-points only proxies
  made since its `condBefore`); `poisSt_re`, `poisSt_proxy` (`vmap_put_fresh`), `poisSt_emit`, `poisSt_addOps`;
  `sectThread_descSt`, `condSt_sect`, `PoisSt.sect` (`hlt`, `hck`, `hdk`, `hW` of `poisCtx_sectThread` from `CondSt` +
  `CondKeep`); `poisSt_kerf`, `poisSt_kernGate`, `PoisSt.kerfAnn` (the top `+kerf`, `PoisCtxKerf`'s annotation).  EXECUTED
  (column 18, informative): blocks outside `D` jump into `D` at 1 of 2 `+sect`s of `nm1`, 384 / 768 famA, 432 / 648 famD,
  384 / 576 famE (older than both ends, a hop with arguments, below the join: probably an enclosing `%6`'s end, not
  checked), so `hBj` / `hBf` stay.  Open: the induction over `runLCH` (`+insert-hop`, `%brn`, calls, hints not lifted);
  `poisSt_kerf`'s hypotheses not executed; `PoisCtxKerf` stays (S, executed).  Axioms [propext, Classical.choice, Quot.sound].
- F2 `RebuildMink` A THEOREM FROM A DECIDABLE TEST; A MODEL OF WHAT `+mink` READS (track SR1, 2026-12-09, beside S10 / S11,
  `reports-2026-12-09/track-SR1.md`; ce6b2bff).  New `Glue/SoftRebuild.lean`: `Reads.ai` runs a formula on a description of
  two subjects (a known noun, the same noun, nothing, two cells; one case per case of `minkStep`; calls need a known
  formula from a call table or analysed inline, or the same subject and formula; a test the sock decides takes one
  branch); `ai_sound` (sound at every fuel once its call table is checked), `needSuff_of_reads` (need-sufficiency
  `NeedSuff`), `rebuildMink_of_readsSelf : readsSelf d np b = true → RebuildMink lib b np0 np` (with `agree_rebuild`,
  S7's `fits_rebuild`; axioms [propext, Quot.sound]).  So F2 asks ONE premise `∃ d, readsSelf d c.need b = true` (M,
  decidable per depth), EXECUTED true at the only two live falls (`Glue/SoftRebuildCheck.lean`, ~1 s: u4-8 from depth 1,
  u5-41 from depth 2; false at every depth at the need that reads nothing).  Not wired (S line); not proved at every
  pessimized bell (needs a link from the compiler's lazy need to `Reads.ai`).
- THE `sect` COUNT BEHIND A SWITCH; THE STACK TIE (track C9y, 2026-12-09, continuation of C9x, `reports-2026-12-09/track-C9y.md`;
  531f7acd .. fd919f54).  `KUStepsGS` has `Sm : Bool := false`: at `false` `sect` is the old field, at `true` it holds at
  every measure `D` counting the stack below the arm (`TieD true R Gs D`) with `softX Rq` and both branch trees' registers
  (`KUStepsGS.sectK` reads both; the `+fork` site frames `+sect` by `kur_frameX` at `[rCond]`; `gxd_tieD` gives `GXD noD`
  of `stackRegs R Gs ++ softX ++ ri`).  `kurs_runCn` takes the tie at every `Sm` (`∀ F R γ Gs, TieD Sm R Gs (addD (Df K) F)
  → ..`; every push site proves its tie, `TieD.le`, `tie_arith`; sub-runs by `kurRG_sub`); new `stackRegs`, `TieD`, `KRT`;
  `kurRG_frame` takes the run at the framed stack.  Non-breaking: `kurs_run`, `kur_runH`, `kur_runHAdd`, every instance
  unchanged (11 constant-family `kum_bin` / `kur_bin` calls name `(γ := ()) (Gs := [])`; case lemmas take the tie as an
  autoParam).  `DISectCount` unchanged (OPEN, EXECUTED): the consumer left (report 7.2: the DI run gives `GXD noD`, the
  premise asks `GXD defD`: test 'no register of `l` has a definition yet' first).  Axioms [propext, Classical.choice,
  Quot.sound].
- `DFG`'s `hopJoin` A THEOREM; THE `fork` ROUTE TESTED (track O51n, 2026-12-09, continuation of O51m,
  `reports-2026-12-09/track-O51n.md`; c519b2b3 .. 3eb6c044).  New `Ska/DFEndJoin.lean`: `dfGS_hopJoin` under ONE premise
  `JoinKid` (run fact, EXECUTED 263/263: `DFOrph`'s two alternatives at both kids' targets, entries or not, a pending key's
  target among `Gs`; reach facts `cross`, `goal`, `low`; the two hops empty-bodied, `G` no `%next`, a `%done` goal
  without rider); O51m's 8 failures: the goal `%pick` with one kid's target a target of `G` itself (a constant branch).
  `fork` TESTED at 158/158 calls (`rc` a fresh orphan; `laz`'s entry labels distinct, never `th`, all reached from `th`,
  parameter-free hop blocks; at 108 one entry label a soft key, never a head / `last` / `plain`; at 36 a lower entry
  reaches one of them); `DFNeu.body` with a re-pointing map is NOT enough (each island's join defines the entry's old
  tree registers, which `DFNeu.newDef` forbids; the trees move to the kids' fresh labels, `W2` fails at `oy`): a
  three-piece plan (report 7.1).  `DFG` theorems now 12 of 18 (open: fork, tailBond at `Nw = true`, tail, forl, leaf,
  sect, sameS).  Axioms [propext, Classical.choice, Quot.sound].
- THE `+past-fork` ROW MAPPED; A WIDER `%6` TEST'S CONTRACT EXECUTED (track BP1, TEST ONLY, 2026-12-09, beside B27 / B28,
  `reports-2026-12-09/track-BP1.md`; 799ef566 .. 11690d45).  The row: 4,640 harness nomms, 4,896 `%6` sites, each test the
  harness call; by step: under `%done` 352, phase S at an entry-free goal 3,440, a cons head parked behind a hinted tail 944
  (`+leap` 118, `+kerf` 826), a `%7`'s first part at results with an entry 160 (`+leap` 20, `+kerf` 40, `+fork` 100); at every
  `%done` / phase-S site `+past-fork` binds each branch at its own label (no `+lazy-shut`).  CANDIDATE: the test of
  `NextAnn.n6`, `NextAnn.six`, `HalfAnn.n6` widened to `SixPart (fun _ => true)` (pure `shapeOK` or a calling chain): 4,128 of
  the 4,640, the 164 real compiles and 84 members kept, nothing outside the row; the 512 left in other rows (both parts
  hinted 288, a `%7` whose first part is no calling chain 224).  Its contract EXECUTED (`checks/Glue/BakeDirPast.lean` 21 s;
  `tools/sweeps/BakeDirPast.lean` 421 s, `same`): `NextGC0`'s frame at all 99,072 runs per env, all 990,720 runs against
  `+mink` agree at three callees (232,100 valued): 0 failures.  `lemmas/Ska/PastForkClass.lean`: the definition only.  For the
  B line (report 7): widen the test, `SixBr := SixPart headF`, drop `SixHead`'s `c.pure = true`; new: `doneGS_tailAnn` at
  `pk = true`, `closed0_n6_ent` without `c.pure`; `ParkSix` widened over the 944 parked sites (executed).
- `MidKeeps` ASKS THE ARITY; THE STOPPING RELAY AS A STRUCTURAL FACT (track O50r, 2026-12-09, continuation of O50q,
  `reports-2026-12-09/track-O50r.md`; 1a67fa2c .. 77bca847).  `Compiler.MidKeeps` asks `ArityOK` of the map, supplied by
  the structural loop through `StInv` (every pass keeps it; `RawLevelOneReads`, `readsLoop_of_robust` take `StInv`;
  `unaryFacts_of` gets it from `finishLUCH_stInv`, statement unchanged; `TotInv` untouched); `mid_src`, its users and
  `midGuardTest_of` take `NoLti` and the arity: the reachable-relay cases gone from both premises.  New `MidRelayStop`
  (STRUCTURAL FACT of the input: a relay where the rewrite of a test side stops dominates no other block reachable after;
  EXECUTED on the corpus's 73 middle steps, 0 of 101) closes `MidSrcByp`'s first clause by `mid_relay_side` (`MidSrcByp`
  is its meet clause alone).  `MidCorePass` / `MidCoreAfter` generalized to the chain end `M` (the old clause its
  empty-chain case; EXECUTED 0 of 9,485 non-relay kids, 0 of 387 relay kids), removing the joined case; `MidGuardRelay`
  only at a chain end that is a relay (TESTED: 0 of 387 relay-kid guard cores; not proved: `MidRelayStop` needs full
  domination, the guard gives kept domination).  `full17_linked`: the same four hypotheses.  Axioms [propext,
  Classical.choice, Quot.sound].
- `TrimBr` AND `ReadsIn` AT `finishLUCH` THEOREMS FROM TWO RUN FACTS (track HT1, 2026-12-09, beside H14,
  `reports-2026-12-09/track-HT1.md`; 7a2c9d61 .. d513eb57).  New `Glue/MonoTrim.lean`: `trimBr_finishLUCH` from `RunBrH`
  (M: at the `LUFin` state, after the top `+kerf`, the trace hints are bracketed, `BrFrom`, on every block reachable from
  the `+kerf` block from the empty stack); `+to-straight` keeps the bracket (`trimBr_renStart`: the block moved to 0, any
  register renaming by `brOp_ren` / `brBody_ren`, the chase past bypassable blocks).  New `Glue/MonoReads.lean`:
  `readsIn_finishLUCH` from `TopLiveH` (every register live at the `+kerf` block of `unpM g` is `sub`; `stOut_ren`,
  `rawSt_luFin`), `topLiveH_of` (U's `LUEnd.noDefLive`, in `UnaryEnd`, plus the new `LiveUndefH`, M: a live register no
  block defines is `sub`); `bracketReads_of` (`monoEntry_of`'s `hB` at a class read at no ring, from `NoRingRead`,
  `UnaryEnd (ClassUD FM)`, `RunBrH`, `LiveUndefH`; NOT wired into `MonoEntry`).  EXECUTED (`checks/Glue/MonoTrimCheck.lean`,
  46 s): the registered corpus (105 keys), `tabdump.py` (241), the 792 family nomms, a new hinted family `famH` (1,620,
  1,368 push a frame): nothing fails.  Axioms [propext, Classical.choice, Quot.sound].
- `RunCondAt` A THEOREM UNDER `CondStepOpen`; THE AUTHOR'S DOMINANCE EXECUTED (track U12, 2026-12-09, continuation of
  U11, `reports-2026-12-09/track-U12.md`; f183bda3 .. 966ada55).  The author confirmed the design (the comment above
  `+$  cond` in `desk/lib/nock-compilation.hoon`, 'placeholder' now a poisoned register).  EXECUTED (whole corpus and
  witnesses, non-vacuous at 0 + 9 + 2 + 0 + 24 runs): a definition `+sect` threads into the join is defined in a block on
  every path from the branch's start to its jump into the join, OR is a register of the root of the branch's result tree
  (needed at the branch's start); the block-only form fails at exactly the 24 MeanForkCheck witnesses where `RunCond`
  fails.  `CondFam`'s clause holds at every sub-run's start and end against every enclosing run (the pending case needed at
  exactly those 24), and at a region id no tag holds.  New `Ska/CondFam.lean`: `CondFam` (`Pd := some (rc :: ·)`, `Fr :=
  some ⟨(· = []), [], rfl⟩`), `gFam_condFam`, `condFam_leap`, `condFam_drop`, `CondFam.runCondV`, `CondStepOpen.steps`;
  new `Ska/CondFamRun.lean`: `runCondAt_runLCS2`, `runCondAt_runKH` under the ONE premise `∀ g0 rid laz0, CondStepOpen Rk
  g0 rid laz0` (OPEN; executed only at sub-run starts and ends).  `SectCountCheck` split (`checks/Ska/SectCountRun.lean`
  the harness; `SectCountCheck` 40 s, `SectCountNary` 46 s), `runS` carries the enclosing runs; new
  `checks/Ska/SectCondFamCheck.lean` (43 s).  Calculus asks: `cond` values kept by `NC` steps; old blocks never jump at or
  above the old `bo`.  Axioms [propext, Classical.choice, Quot.sound].
- `ParkSix` NARROWED TO THE LEAP AND FORK RUNS (track B27, 2026-12-09, continuation of B26,
  `reports-2026-12-09/track-B27.md`; 50e2c167 .. 7b2f376b).  `runOKGen_consG0`'s `Hps` holds only at the parked goal
  (weaker; the five `pk = false` callers unchanged); `Glue.parkHalf_at` reads the parked half run by run (`parkHalf` its
  instance); `Glue.parkHalfSix` proves B26's whole `ParkSix` (`ParkHalf` at `SixHead`) from the narrowed premise, the
  `+kerf` runs by `nextG7_sixKerf`.  New `Ska/CompGenSixNone.lean`: `RunOKGen.noneEnt` (a run at the goal's sure part is a
  run at a goal whose entries ask nothing), `nextG7_sixNone` (phase S reads only the sure part: the entry-free run of
  `closed0_n6_ent`), `PremG.toSure`, `SimpleStep`.  `ParkSix` (C) now only where the parked `%6` head leaps or forks: 9,288
  of 49,536 runs per env (4,128 leap, 5,160 fork; B26's sweep, no failure); `DirFragDone` unchanged (6,366).  Open: `+leap`
  has no semantics in any tower; the fork needs a re-pointed entry with its `FrontRG` (the `%7` row too).  Axioms
  [propext, Classical.choice, Quot.sound].
- `N b true` (WHOLEANS) A THEOREM; F1 IN THE RAW LEAF OF `softPess` (track S10, 2026-12-09, continuation of S9,
  `reports-2026-12-09/track-S10.md`; 144beb43 .. f436b4ae).  New `Glue/SoftContractWhole.lean`: `wholeAns_tab`,
  `wholeAnsN_tab` (at `true` `refDHR` is `monoRun`, at `envD` for a hint-free nomm, at its no-ring form for a hinted one;
  totality from `monoRun_isSome`, `straightReturns` of `Glue/Answers17.lean`), `realRun_pre` (`RunPre` on the code entry's
  nomm at every environment with `envD`'s `need` and `cod`).  New `Glue/SoftContractFallLeaf.lean`: `softPessRaw_tab` (the
  raw leaf at a pessimized table bell, at the reference's needs, under SOFTANS's six code-table invariants), `fallRun_softR`
  (F1 from `DFRunEnd`), `passLeaf_of` (the passing subjects from `PassRun`, C, NOT executed: where both needs split the
  subject the soft run is the plain `~` finish's, and the plain finish's `BellContract`, the raw contract class
  `softContract` also asks).  The leaf asks `DFRunEnd` (I, O51's), F2 `RebuildMink` (M, executed), `PassRun`, the plain
  `BellContract`.  `fallRun_finishLFCS2_treap` gains a conjunct (the code need's shape; stronger, no outside caller);
  `SoftEntry` / `softEntry_of` renamed `FallEntry` / `fallEntry_of` (clashed with `SoftContractOpt`'s).  Axioms [propext,
  Classical.choice, Quot.sound].
- `DFG`'s `meanBond`, `forkSure`, `rst` THEOREMS (track O51m, 2026-12-09, continuation of O51l,
  `reports-2026-12-09/track-O51m.md`; e91af182 .. 5820170d).  New `Ska/DFEndBond.lean`: `dfGS_newBond` (`+soft-new` then
  `+soft-bond` with any entry fields, for `tailBondS`'s soft path too) and `dfGS_meanBond` its instance, under ONE premise
  `FreshT` (no block jumps to the prologue hop `prol`, no lower element targets it; run fact, EXECUTED 357/357 `%mean`
  soft bonds, `DFOrph` / `DFSt` before and after).  New `Ska/DFEndFork.lean`: `dfGS_forkSure` directly (the join's
  parameters define old tree registers, so neither `dfG_neutral` nor `dfG_emitTop` fits), premise `hent` (EXECUTED
  616/616).  `dfGS_rst` (no premise: `DFG` / `DFSide` never read the ghost), `DFSide.congr`.  `DFG` theorems now: copy,
  copyAll, split, into, mede, kerf, lazyShut, collapse, meanBond, forkSure, rst; open: fork (TESTED 158/158), hopJoin
  (`DFOrph` after it 263/263; 'both kids' targets are entries' FALSE at 8 of 263), leaf, sect, tail, forl, sameS.
  Axioms [propext, Classical.choice, Quot.sound].
- F1 AT THE FINAL PASS; THE SIX STATE FACTS EXECUTED AND DERIVED (track S9, 2026-12-09, continuation of S8,
  `reports-2026-12-09/track-S9.md`; 03addd30 .. 27e0350f).  EXECUTED (`softrun.py --falls --state`, tally in
  `tools/hoon/softrun.txt`): the six facts of `fallRun_of` before and after `+coerce-soft` at every pessimized finish, the
  registered corpus's 56 bells (33 with a fall) and pess0's 5 (u4-8, u5-41 among them): 0 failures; two controls fail as
  they should ('every block fixed by unproxying' at 76 finishes, rank = id at 34).  New `Glue/SoftContractFallState.lean`:
  `coerceSoftM_in` (`+coerce-soft` keeps `cond`, its entry need distinct, its registers and new blocks the code's or
  fresh), `fallRun_of_start`, `fallRun_finishLFCS2_treap` (F1 at the final pass, at the need of the same finish taken at
  `~`, from `DFRunEnd` (I, O51's premise) and `BakeRegs` (a theorem at the top); `drop` and `DownRk` from `RG`,
  `softDoneSt_treap`, `runLFSt_treap`).  WEAKER hypothesis of `fallRun_of`, `softEntry_of`, `toStraightF_entryMap`,
  `rewriteInputGo_num`: 'no key of `cond`' became '`unproxy` fixes the entry need's registers'.  `N b true` (T): no
  totality lemma for `refDHR .. b true`; the parts exist (`runLCHR_ret` with `RunPre .. true`, `sixT_of`, `kerf_ret`,
  `finPes_of` at `~`), the first missing step `RunPre` at `(envD .. b true)` on `realOf`'s nomm.  Axioms [propext,
  Classical.choice, Quot.sound].
- `ParkSix` EXECUTED (NO FAILURE); `+kerf` IN THE NEW TOWER (track B26, 2026-12-09, continuation of B25,
  `reports-2026-12-09/track-B26.md`; 35ed5f11 .. 510473c1).  EXECUTED (`checks/Glue/BakeDirSix.lean`, every 4th nomm, 21 s;
  the full sweep `tools/sweeps/BakeDirSix.lean`, 75 s, `same`): each of the 2,064 is a top cons `[[6 c a b] q]`;
  `NextGC0`'s frame at all 24 entry-free goals and two envs (2 x 49,536 runs; the parked head leaps 4,128, `+kerf`s
  23,736, forks 5,160, phase S 16,512); the code of `[7 S R]` agrees with `+mink` on all 148,608 runs (2,592 valued runs at
  a forking compile).  New `Ska/CompGenKerf.lean`: `Comp.kerf_runOKGen` (`+kerf` for `RunOKGen`; `RunOKLS.toGen` does not
  apply to a `%6` result), `Comp.KerfStep`, `Comp.nextG7_sixKerf` (a `%6` with a pure `DoneGS` test and `NextGC0`
  branches in `NextG7` at flat goals where it `+kerf`s).  TESTED: the `%7` row cannot be restricted to `this`-only results
  (none of the 672; under `%done` the head forks at 300 of 480 results with an entry).  `ParkSix` stays (C): `+leap`,
  phase S at a goal with an entry, the fork left.  Axioms [propext, Classical.choice, Quot.sound].
- `MidGuardRelay` AND `MidSrcByp` NARROWED; CLEAN RELAYS UNREACHABLE (track O50q, 2026-12-09, continuation of O50p,
  `reports-2026-12-09/track-O50q.md`; 82bea6a5 .. ee9b13f6).  `mid_guardEdge` generalized in place to the kid's chain end
  `M` (a guard edge after, or the remainder): `mid_chainEnd_only`, `chainEnd_keptDom`, `chainEnd_pred` (over the kept
  edges, no full `Dom K M`); `MidCoreAfter` asks the joined clause only at a kid that is no relay.  `rj_clean` (the
  relays a test jump's rewrite passes are clean), `clean_unreach` (a clean relay is unreachable after under `NoLti` and
  arity); arity is not in `TotInv`, so `¬(NoLti ∧ ArityOK)` sits inside the two premises (`RawInvAT.ar` has it).
  `MidGuardRelay` asks only: `M` a relay, or a reachable chain relay without `NoLti` / arity, or `q`'s test joined at `M`;
  `MidSrcByp` clause 1 only a relay `M` with `q ≠ M` (the `q = M` case proved), or the same reachable-relay case.
  EXECUTED (registered corpus, 73 middle steps): 174 relay sides, `M` a relay at 101 (97 with `M = L`), a chain relay
  reachable after at 0, a relay `M` dominating another block 0.  FINDING: `Dom bl' M q` without `mid_dom` is false in
  general (a `%hop` from another reachable block into the chain is rewritten past `M`).  `MidCorePass`'s joined clause:
  no guard-edge core in the registered corpus (58 of 61 entries ran, 3 timed out at 300 s); its only execution stays
  O50p's (0 of 9,485).  Axioms [propext, Classical.choice, Quot.sound].
- F1 `FallRun` A THEOREM OVER THE COMPILE STATE (track S8, 2026-12-09, continuation of S7, `reports-2026-12-09/track-S8.md`;
  2d157b44 .. ebdb83a7).  New `Glue/SoftContractFallRun.lean`: `softConsM_run` (the poles of `+soft-cons` put `rebuild` in
  `rub`), `failBlock_run`, `SoftW` / `coerceSoftW_spec` (the walk of `+coerce-soft`), `tries_go`, `coerceSoftM_fall`; new
  `Glue/SoftContractFallEntry.lean`: `toStraightF_entryMap` (`toStraightF_entryU` on the map path: the entry need mixes the
  code's registers with fresh ones), `softEntry_of` (both paths of `+to-straight`), `fallRun_of`.  `mapBlocks_ren`
  (`Ska/DefFirstRunStraight.lean`) gains a conjunct (its renaming names registers as the starting map does; its one caller
  `toStraightF_keep` fixed); `holds_of_splitAt` generalizes `holds_of_split`.  The raw leaf of `softPess` at the live falls
  now asks F1's six state facts at `+coerce-soft` (I, NOT executed: `NDist ned`, `ned`'s registers below `g.re`, `drop`
  false, `NDist nd` with no register of `nd` a `cond` key, `DownRk ρ g'.blocks`, the emitted blocks kept by unproxying),
  F2 `RebuildMink` (M, executed by S7), `N b true` (by `refS_true`: the whole-subject compile of `b` succeeds; open), the
  passing subjects (S4 7.2, open).  Axioms [propext, Classical.choice, Quot.sound].
- `GFam`'S FRAME `Fr`; THE RUN AT EVERY MEASURE `addD (Df K) F` (track C9x, 2026-12-09, `reports-2026-12-09/track-C9x.md`;
  5363f48b .. 8e3263af).  `GFam` takes `Fr : Option (FrP Γ) := none` (`FrP` a ghost predicate with a witness, which
  `GFam.or` needs; an autoParam field broke the `⟨..⟩` instances): `enter` gives `FrAnd Fr γ`, `leave` asks it,
  `kurRG_frame` threads it (`kur_frAnd`); `gFam_and`, `GFam.or`, `GFam.ofGen` and every `Fg`-taking theorem generic in
  `Fr`; no instance edited.  `DISectCount`'s first stage as a MEASURE SHIFT (no step lemma changed): `addD` (`addD D []`
  is `D` by `rfl`), `gxd_addD`, `kur_addD`, `kur_frameX` (`kur_frameG` its `E = []` instance), `kurRG_addD`,
  `kurRG_addApp`, the lifts `DAx` / `KUSteps` / `KUStepsS` / `DFam.addD`; `kurs_runCn` and the new `kur_runHAdd` at every
  `addD (Df K) F`; every sub-run of both runs framed at the registers its caller holds (the cons pair, `%2`, `%5`, `%6`,
  `%10`, `%11d`, `%12`, `%mean`, both `+fork` paths, the leap's recursion); `kurs_run` / `kur_runH` keep their statements
  (`F = []`); the case lemmas' sub-run hypotheses take `∀ F`.  Left for `DISectCount` (report 7.2): the `sect` field
  reading the count, the tie of `F` to the stack's registers, the consumer (the DI run is at `noD`, `DISectCount` asks
  `GXD defD`).  Axioms [propext, Classical.choice, Quot.sound].
- THE STATE STEP OF `+sect`'S THREADING; A FINER FRAME (track H13, 2026-12-09, continuation of H12,
  `reports-2026-12-09/track-H13.md`; c0cd2ca3 .. b3bbd657).  New `Glue/EntryPoisThread.lean`: `sectThread_desc` (what
  `sectThread` does to the state: the join's new parameters, the ends' new arguments, `cond` re-pointed exactly at the
  threaded proxies, `SectSel`), `sectView` (the view after it is `poisCtx_sect`'s lookup `bl'` with the swap `swapL ths`),
  `poisCtx_sectThread` (the state step).  `PoisBlk.mono` / `PoisBlk.ren_fixed` generalized in place: target guards only
  for the registers a block may poison at that edge (`PoisEdge`; the old statements instances, 9 callers fixed);
  `poisBlk_sectOut` gives `hB` from `hBj` / `hBf` on the old annotation.  The state facts (`hW`, `hck`, `hdk`, `hO`,
  `hDin`, `hjp`, `hlt`, distinct ends, `hBj`, `hBf`) EXECUTED: columns 14 to 17 of
  `checks/Glue/MonoLeavesPoisSectCheck.lean`, 0 at all 792 nomms (16 / 17 may be partly vacuous: the outside jumps into
  `D` not counted).  Open: the run invariant through `runLCH`, the top `+kerf`: `PoisCtxKerf` stays the named premise
  (S, EXECUTED).  `MonoEntry` unchanged.  Axioms [propext, Classical.choice, Quot.sound].
- THE CLASS BEYOND REAL CODE: `%10` TOPS, FLAT RESULTS, HINTED PARKED HEADS (track B24, 2026-12-09, continuation of B23,
  `reports-2026-12-09/track-B24.md`; 1006c394 .. 7f35acb8).  `doneGS_of_nextGC0` takes a `%10` (`runLC_n10_simple`), so
  `HalfAnn.top` accepts a `NextAnn` cons or `%10` (+217 harness nomms); new `Ska/CompGenFlatRes.lean`: `FlatAt` (`%next`
  at a flat need, `%done`, `%pick`; `flat_pastL`, `flat_copyL`, `flat_splitL`, `flatAt_n0` / `n1` / `n7` / `cons`),
  `Glue.FlatK` (`FlatK.flatAt`), `SevenRes` (`SevenRes.g7`); both `n7x` take `q` of the class with `SevenRes`, and
  `TailCalls`' `%7` takes `p` of the kind (+308); `NextAnn.cpark` takes a hinted head of the kind (`nextGC0_consPark`
  read only `NextGC0` of the head: +2,223).  Every old form an instance.  EXECUTED (`checks/Glue/BakeDirDone.lean`,
  section Track B24, Bool mirrors; `flatKB` flat at `%done` at all 1,869 of its nomms): `DirFragDone` (C) still at no
  real compile (164 / 84), on B22's harness asked at 4,284 fewer nomms (8,430 of 12,714 left; 4,640 need `+past-fork`,
  the rest the class at a flat goal with an entry).  Axioms [propext, Classical.choice, Quot.sound].
- THE LIFT OF `NextAnn` TO `NextG7` FALSE AT ITS `%6`; A PARKED `%6` HEAD AS `ParkSix` (track B25, 2026-12-09,
  continuation of B24, `reports-2026-12-09/track-B25.md`; 531bed1a).  FINDING (executed, `checks/Glue/BakeDirDone.lean`
  section Track B25): at a flat flag-free goal whose bond is not `this`-only, `+fork` re-points the goal's entry
  (`insertHop`), which `NextG7` forbids: `[6 [0 2] [0 2] [0 3]]` at `[bunt ~ [2 [[this 5] ~]]]` turns block 2 into
  `[hop 10]` (both branches `consShape`); the harness's parked `%6` heads take only `+leap` (472 of 3,776) or `+kerf`
  (3,304), 2,360 would take `+fork` at a pair bond.  `ParkHalf` takes the head's clause as a parameter (`parkHalf` the
  instance at `NextG7`); new `SixHead`, `SixBr` (`SixBr.nextG7`, `SixBr.annot`), `NextAnn.six`, and the premise
  `ParkSix := ParkHalf at SixHead` (C; its contract NOT run).  `rawNaryD_dirFrag` asks `DirFragDone` and `ParkSix`, neither
  at a real compile (164 / 84 in `HalfAnn` without the new constructor); on B22's harness `DirFragDone` at 6,366 of 12,714
  (4,640 in a `%6` test), `ParkSix` at 2,064.  Axioms [propext, Classical.choice, Quot.sound].
- `+sect` ON THE LOOKUP: `poisCtx_sect` (track H12, 2026-12-09, continuation of H11, `reports-2026-12-09/track-H12.md`;
  3211cd1d .. a42018a1).  New `Glue/EntryPoisSect.lean`: `poisCtx_sect` (the re-pointing as the swap `df_i <-> tn_i` on
  the blocks reachable from the join) from `poisCtx_ren_on` (generalized in place: H11's form the instance with no extra
  guards), `PoisBlk.addGuard`, `passFactS_ext` (parameters put in front), `PoisBlk.sectEnd` (the branch ends against the
  new join).  Its hypotheses are what the run must carry: EXECUTED at every `+sect` (`checks/Glue/MonoLeavesPoisSectCheck.lean`,
  25 s; all 792 family nomms in scratch, 346 s: every column 0, non-vacuity column non-zero).  FINDING (executed): the run
  invariant's witness must take the LEAST guards: with the greatest candidate guards `hAg` / `hP` fail at 192 of the 384
  `+sect`s of `famE` that add parameters; with the least states they hold everywhere.  Open: the state step after
  `sectThread`, the run invariant through `runLCH`, a finer frame for `hB` (an outer end into an outer join inside an inner
  `D`), the top `+kerf`: `PoisCtxKerf` stays the named premise (S, EXECUTED).  `MonoEntry` unchanged.  Axioms [propext,
  Classical.choice, Quot.sound].
- ONE CONTRACT OVER THE SLACK (A1); THE RAW LEAF OF `softPess` AT THE LIVE FALLS (track S7, 2026-12-09, continuation of
  S6, `reports-2026-12-09/track-S7.md`; 43fad2e3 .. f2c58550).  `SlackContract k` is the one bell contract; `BellContract`
  (what the classes prove) and `BellContractAt` (what `Sound` and the top ask) are abbreviations at `0` and `slackOf mono`;
  `ContractFwd := ContractFwdAt 0`, `OracleFwd n := OracleFwdAt n 0` (a call's bound `n + m.toNat * k`, `n` by `rfl` at
  `k = 0`: the 82 unfolding files unchanged).  `bellContract_of_keeps` and the ring transfers are one lemma each over an
  implicit slack; S6's copy `bellContractAt_of_keeps` and the bridges (`.toAt`, `.toFwd`, `oracleFwdAt_iff`,
  `contractFwdAt_zero_iff`) removed; `ContractFwdAt.mono`, `SlackContract.mono` (so `BellContract` -> `BellContractAt`
  still: the top stays a narrowing).  The top's text byte for byte S6's (PrintTop).  New `Glue/SoftContractFall.lean`:
  `bellContractAt_of_fall` (the raw `BellContractAt`, S2's `SoftK true`) from F1 `FallRun` (C: at a subject the plain need
  does not split, the run is the oracle's answer to the bell by subject on `rebuild c.need b.less x`) and F2
  `RebuildMink` (M: `+mink` on the rebuilt subject equals it on the subject, fuel for fuel), both EXECUTED
  (`Glue/SoftContractFallCheck.lean`, ~2 s: u4-8 and u5-41's raw straights, leaves 0, 1, 7, fuel 0..12; at u4-8 the rebuilt
  subject differs at leaves 1 and 7), plus `N b true` and the passing subjects (S4 7.2, open); `fits_rebuild`,
  `fallLeaf_of`.  Axioms [propext, Classical.choice, Quot.sound].
- `DISectCount` RESTATED (THE OLD UNIQUENESS FALSE); U10'S REACH QUESTION HOLDS EVERYWHERE (track U11, 2026-12-09,
  `reports-2026-12-09/track-U11.md`; c986b057).  EXECUTED (`checks/Ska/SectCountCheck.lean`, 87 s): (0a) at EVERY sub-run
  the definition a proxy reads sits on the sub-run's main line and no entry of the goal's tree reaches it (bit `16384`:
  the registered corpus 257 + 171 + 55 + 18 and the 396 witnesses; non-vacuous, bit `32768`, at 9 + 2 corpus runs and the
  24 witnesses where `RunCond` fails; the unary side never puts such an entry); (0b) C9w's caveat is REAL: at
  `[[6 [6 x [5 [6 a b c] w] r] b' c'] d]` a `%pick` goal's rider sits at both targets and the old clause "one label only"
  fails at 192 of 256 runs (C9w's shape never puts the `%pick` element on the stack).  `DISectCount` now also allows a
  register at two labels both below the arm's start `s0.g.bo` (WEAKER; bit `8192`, nothing fails); `CondSite` takes a
  bound (`sectCondOK_of_site`, `condSite_of_runs`, `condSite_of_runsV` generalized; `diSectCond_at` passes the arm's
  start).  `CondFam` cannot meet `GFam.leave` (it drops the top's ghost for every ghost): a calculus change (report 7.1,
  track C9x).  Axioms [propext, Classical.choice, Quot.sound].
- `MidCorePass`'S `¬ SskByp K` FALSE; `MidSrcByp` AT A RELAY SIDE (track O50p, 2026-12-09, continuation of O50o,
  `reports-2026-12-09/track-O50p.md`; f8bf4711 .. e7d25a7d).  FINDING (executed): on 2,458 witness middle steps, 387 guard
  cores in use have an empty `%hop` kid (by hand: kid 100 hops to 32, `T = 33`): `¬ SskByp K` is now a HYPOTHESIS of
  `MidCorePass` / `MidCoreAfter`, the relay kid goes to the new `MidGuardRelay` (S; executed only inside the `MidKeeps`
  checks, 0 LOST).  `midJoinedTest_of` closes the guard case from the new structural fact `MidGuardDom` (`P` tests `s0`
  and the guard's join dominates `P`; EXECUTED 110/110, 86/86 H, 190/190 E); `MidJoinedRest` is the relay kid only.
  `mid_relay_side`: `MidSrcByp` clause 1 at a relay side when the rewritten side `M` is no relay and no relay of the chain
  is reachable after (the joined case included); new `sskChain_pred_mem`, `relay_seg_pred`, `sskChain_into`,
  `meet_of_only`; `mid_kid_pred` generalized in place.  `MidCorePass` is the joined clause only (0 of 9,485 cores).
  Axioms [propext, Classical.choice, Quot.sound].
- TOP NARROWED: `LinkedLeft.softPess` / `.softHinted` ASK `BellContractAt` (OPTION A2 ADOPTED); THE DEFECT GUARDED ON
  REAL CODE (track S6, 2026-12-09, continuation of S5, `reports-2026-12-09/track-S6.md`; 8088d5da .. a9984ff9).
  `OracleFwdAt`, `ContractFwdAt`, `slackOf`, `BellContractAt` moved into `Ska/Contract.lean`; `Sound.dire_code` asks
  `BellContractAt`; `interp_fwd_at` / `interp_fwd_of_at` replace `interp_fwd_step` / `interp_fwd` (`meek`, `weak` run
  the interpreter at level `2 * (k + 1)`); `Sound` is the old `SoundAt` (`SoundAt`, `Sound.toAt`, `meek_of_soundAt`
  gone: no copies).  THE TOP: `#check @full17_linked` identical; `#print LinkedLeft` differs in exactly the two fields
  (and `LinkedLeft.mk`'s two arguments): `BellContract libP (refN ArP (refS (DOf tabOf)) long jets hot) b false
  (ArP.optimize s)` -> `BellContractAt libP ...` (same arguments), WEAKER by `BellContract.toAt`; `core/` untouched.
  Coordinator's decision under the standing rule (a pure narrowing).  WITNESS (`Glue/SoftContractFallsCheck.lean`,
  `#guard`s, ~1 s; data `Glue/SoftContractFallsData.lean` from the new MANIFEST row `pessfalls`, `sccreal.py --pess
  --falls`): at the compiler's own compiles of u4-8 `0x5a2.ae96` and u5-41 `0x4409.0a57` the model's pessimized finish
  matches block for block (`pesOk`, `csOk` = 0), `fallOf` (S4's `fallR` over the record and the fill) holds before and
  after the optimizer (a computable stand-in, not the pill's `ArP.optimize`: (E0) EXECUTED, not proved), under two
  oracles; `+mink` crashes at fuel 11 / 5 and does not end with one less.  `softPess_of_leaves` / `softHinted_of_leaves`
  take a `BellContractAt` raw leaf (`SoftOptLeaves`, `softOpt_contract`, `softField_of`, `softField_noTr` take a kind
  `w : SoftK`); `bellContractAt_of_keeps` repeats `CompHypOf.bellContract_of_keeps` (merging needs A1).  Open: the raw
  leaf of `softPess` at the live falls (S5's F1, C; F2, M).  Axioms [propext, Classical.choice, Quot.sound].
- `MidJoinedTest` AND THE CORE'S RELAY CLAUSE PROVED (track O50o, 2026-12-09, continuation of O50n,
  `reports-2026-12-09/track-O50o.md`; 53a2e736 .. 89a70e56).  `MidJoined` records the lost fact (the register through
  `%mov` copies, new `MovReg`; the value; `k + 1 ≤ m`); `midJoinedTest_of`: `MidJoinedTest` from `MidGuardTest` and the
  narrower `MidJoinedRest` (S; its guard case EXECUTED: the guard's join dominates every consumer, 86/86 on H, 190/190 on
  E; its other cases as O50m's runs, every lost fact on `s0`, 110/110); `midJoined_guardEdge_at`.  `not_sskByp_tested`:
  the core's join is no relay, so `MidCorePass` loses that clause (left: `¬ SskByp K` and no other side of `q` chains to
  `K`; a COPY kid can be an empty hop block); `midSrcCopy_all` feeds `MidCopyRes` into `mid_src`'s `hC`; `MidCoreRes` /
  `MidCopyRes` narrowed to the lost register.  Chain-end lemma for `MidSrcByp`: `sskChain_dom`, `sskChain_end_pred` (the
  transport after the pass open).  `GuardEdge` KEEPS `Dom` (TESTED: kept dominators add 42 guard edges on 8,456 E-mode
  maps, 0 on H); the proved `KeptDom` widening is kept as a patch (`scratch-2026-12-09/track-o50o/keptdom-widening.patch`),
  not merged.  Axioms [propext, Classical.choice, Quot.sound].
- THE GHOST LAW `Pd` AND THE FORK PATH'S `brn` IN THE CALCULUS (track C9w, 2026-12-09, `reports-2026-12-09/track-C9w.md`;
  7e6f3263 .. f6cf88b5).  `KUStepsG` / `KUStepsGS` take a last parameter `Pd : Option (Γ → Nat → Γ) := none` (a function,
  not U10's relation: `kurRG` keeps the caller's ghost across a run and `keepI_and` / `.or` work pointwise): `fork` gives
  the pending element `pdG Pd γ rc` (`γ` at `none`); the new field `KUStepsGS.brn : PdOn Pd (..) := by exact trivial` is
  the fork path's tail, back to the caller's `γ` with the test goal `this rc` (`brnK`: `brn` at `some f`, `tail` at
  `none`); `sect` takes the start invariant through `PdStart` (the old premise at `none`).  Every consumer unchanged
  (DI, DMO, prod, BodyFam, nonEmpty, `kuStepsGS_of`, DFG) except `.or` (`pdStart_or`; its `brn` from `Ka.tail`, `brnK`);
  the calculus generic in `Pd` (`kurs_run`, `kurs_runCn`, the case lemmas, `kur_runH`, `.or`, `.toHr`, `ofLiftS`).
  `RunCondAt` no longer blocked by the calculus (U's `CondFam` with `Pd := some (fun γ rc => rc :: γ)`, report 7.1).
  `DISectCount`'s change NOT made (plan 7.2: `kur_frameX`, the induction at every extra potential, ~25 framed sub-runs;
  CAVEAT to test first: its uniqueness clause with `GXD` at a rider of a `%pick` goal).  Axioms [propext,
  Classical.choice, Quot.sound].
- `DirFragDone` ASKED AT NO REAL COMPILE (track B23, 2026-12-09, continuation of B22, `reports-2026-12-09/track-B23.md`;
  6206c5db .. e45c91d3).  `Comp.nextG7_n4`: `%4` at flat flag-free goals (the sure part asks nothing), no premise
  (`closed0_n4` its instance); `collG` covers goals with entries (fronts proved, not vacuous); `NextAnn.half` takes a parked
  head of the new `headF` (`nextG7_headF`, `nextG7_entFree4`); `ParkHalf` / `runOKGen_consG0` ask the head only at flat
  flag-free goals (the parked goal's sure part is `bunt`).  `collapsePre_spec`, `walkThis`, `collPre_fit`, `four_pre` no
  longer ask the goal's jump apart from the entry labels (never read; the parked head's jump can be its entry's label;
  callers mechanical, incl. `CompCollapsePre`, `CompFourLS`); `FrontsS.frontsG` asks labels apart only at result
  entries on goal labels; `entFree4` asks the `%4` operand `%6`-free (164 / 84 still pass).  EXECUTED
  (`checks/Glue/BakeDirDone.lean`, the Lean `headF`): 164 of 164 `DirFrag` compiles and the 84 members in `HalfAnn`:
  `DirFragDone` (C) is now only the class premise beyond real code.  `NextAnn.n6` (`closed0_n6`), `ConsPark` allows a
  `%6` tail: 1,536 of B22's 12,714 nomms; the rest mapped (`%10` part 1,358; `%7` first part 794; both halves 1,848;
  `%6` test 4,640; elsewhere 2,538).  Axioms [propext, Classical.choice, Quot.sound].
- `DFG`'s `collapse` A THEOREM (track O51l, 2026-12-09, continuation of O51k, `reports-2026-12-09/track-O51l.md`;
  d9fe351f .. 8e03318b).  `dfGS_collapse` (`Ska/DFEndKern.lean`): the field keeps the stack's goal, under the one
  premise `CandC` at `KernPx` of the walked labels (run fact; EXECUTED as O51j's `candL`, 145 collapse calls, in a
  stronger form).  Read off the model (no run): at `%this r` `r` is the root's register (killed at the target) or fresh;
  at `%none` / `%pair` `r` is fresh and never defined; at `%pair` / `%both` `there` is a fresh bomb block.  So the
  proxies of a fresh `r` are orphan reads, and `CandC` now skips reads whose original is an orphan (`OrphA`; WEAKER than
  `candL`); `dfG_neutral`'s exempt reads: orphan or key; `NodeW1` / `wk_walk*` take a cover flag `cv` (the old statement
  at `cv = true`); `dfSide_walk` allows new blocks (the bomb); `vOpsL_bo` at any fresh label; `KernEx` a bound `lo`.
  New `coll_node`, `nodeW1_coll`, `collapseHead_spec`, `srcStep_spec`, `CandC.mono`.  `DFG` theorems now: copy,
  copyAll, split, into, mede, kerf, lazyShut, collapse; open: hopJoin, tail, forl, leaf, fork, forkSure, sect, meanBond,
  rst, sameS (map in report 3 and 7, untested).  Axioms [propext, Classical.choice, Quot.sound].
- `PoisCtx` TAKES A REQUIREMENT; ITS STEP LEMMAS (track H11, 2026-12-09, continuation of H10,
  `reports-2026-12-09/track-H11.md`; 0dbabd12 .. 6688b4e5).  `PoisCtx bl Rq ctx gd` takes `Rq : Nat → Option BrFacts`
  (`start`: `ctx o ≤ F` where `Rq o = some F`; H10's entry set is the instance `rqAt o noF`) and the local conditions
  of one block as `PoisBlk` (`PoisBlk.mono`, `PoisCtx.rq_mono`, `PoisCtx.entry`; `poisCtx_ren` the every-block case of
  `PoisBlk.ren`).  New `Glue/EntryPoisStep.lean`, the step lemmas on a lookup: emit (`poisCtx_upd`, `_upd_same`,
  `_emit`, `poisBlk_noG`, `poisBlk_hop0`), the `brn` (`poisBlk_brn`), `addOps` (`poisBlk_addOps`), `insertHop`
  (`poisCtx_insertHop`), `renView_put`, and `poisCtx_ren_on` (a renaming on a jump-closed set; the boundary blocks an
  obligation, `PoisBlk.ren_fixed` when the targets stay).  FOUND: `+sect`'s re-pointing is the swap `df <-> tn` on the
  blocks reachable from the join; the fixed-boundary form FAILS at the join when `df` may hold `~` at the yes end, so
  the ends are proved against the new join directly (`tn`'s guards: `(rCond, other side)` + `df`'s renamed).  Open:
  `+sect`, the run induction, the top `+kerf`: `PoisCtxKerf` stays the named premise (S, EXECUTED).  `MonoEntry`
  unchanged.  Axioms [propext, Classical.choice, Quot.sound].
- THE `softPess` DEFECT IS REACHABLE (by test); OPTION A2 PROVED BESIDE THE TOP (track S5, 2026-12-09, continuation of
  S4, `reports-2026-12-09/track-S5.md`; 24acd517 .. df075112).  EXECUTED (`softrun.py --falls`, `--fall`, `--fall-k`,
  `--known`): at pess0's u4-8 `0x5a2.ae96` and u5-41 `0x4409.0a57` (hint-free, so `softPess`) a subject fitting the bell
  takes the fall, the code calls the bell itself by subject with the whole run's steps, and `+mink` ends (a crash; the same
  when the entry is poked on a known subject): `softPess` is false there, `LinkedLeft` unsatisfiable, `full17_linked`
  VACUOUS as it stands (by test; no Lean witness yet).  The registered corpus has none (56 pessimized straights, 33 with
  a fall, all in ream, every tried cell forced by the sock; ~1,100 runs agree); X1's `--set pess` has 17 with no try.
  New `Glue/SoftContractFw.lean`, `Glue/SoftContractFwCheck.lean`: `OracleFwdAt` (two fuels: n-ary calls, calls by subject),
  `ContractFwdAt` (calls by subject k fuel ahead), `BellContractAt` (slack 1 n-ary, 0 by subject), `SoundAt`; pure
  weakenings `Sound.toAt`, `BellContract.toAt`, `contractFwdAt_zero_iff`; `interp_fwd_at` (two levels of calls per fuel),
  `interp_fwd_of_at`, `meek_of_soundAt`; `contractFwdAt_of_selfCall`, `contractBwd_of_selfCall` (a fall meets the new
  contract given F1 (C, the fall's run) and F2 (M, need-sufficiency at the rebuilt subject; executed at the 4 fall runs));
  `bellContractAt_fall`, `pesS_contractAt` (S4's witness meets the new contract).  Decision memo report 7: A2 (weaker
  `softPess` / `softHinted`, `BellContract` stays what the classes prove; ~12 files, 25 declarations) recommended.
  COORDINATOR: A2 adopted as a NARROWING of the top (S6).  Axioms [propext, Classical.choice, Quot.sound].
- `RunCondAt` WEAKER; ITS FAMILY PROOF BLOCKED BY THE FORK'S PENDING `rCond` (track U10, 2026-12-09, continuation of U9,
  `reports-2026-12-09/track-U10.md`; 6753b6af .. 0a10e272).  `RunCondAt` takes both branches' start pre (`LL`, `GXl`;
  `diSectCond_at` passes C9t's `h0`, C9v's `h1`); `RunCondV` loses `th` and the clause "the target does not reach the
  label" (`condSite_of_runsV` derives it from the entries clause by `noReach_old`).  EXECUTED (bit `4096` in
  `checks/Ska/SectCountCheck.lean`): the writers' clause never fails on the unary side (346 runs) or the registered
  corpus, and fails at exactly the 24 of 396 `MeanForkCheck` witnesses where `RunCond` fails (U6): in a `%6` fork path the
  fork's proxies read `rCond`, defined nowhere and in no tree until the `brn` tail (only a count frame register, which a
  family cannot see; the generic `tail` cannot discharge it).  CALCULUS ASKS: for `RunCondAt`, a ghost relation `Pd` in
  `KUStepsGS` (the fork's post choosing the pending element's ghost) and the fork path's tail as its own `brn` field; for
  `DISectCount`, the `sect` field at the run's measure and the whole stack's registers.  `full17_linked` unchanged.
  Axioms [propext, Classical.choice, Quot.sound].
- `GuardEdge` KEEPS FULL `Dom`; `MidTestSide` FROM NAMED CASES (track O50n, 2026-12-09, continuation of O50m,
  `reports-2026-12-09/track-O50n.md`; 71eafe0e .. 46a04e23).  Aim 0 (the coordinator's `Dom` vs `KeptDom` test): O50m misread
  the runner, whose `guardEdge` already checks FULL domination (each level's context keeps the map's dominators); re-run
  with them passed explicitly (`scratch-2026-12-09/track-o50n/N.lean`): O50m's counts exactly, 0 misses: `Dom` kept, no
  Lean change.  New `Ska/OptKidMidSide.lean`: `midTestSide_of`, `mid_jmp_side`, `rj_stop`, `rh_stop` (a jump into a
  non-relay is not rewritten), `midGuardTest_of`, `mid_edgeIn_kept`, `mid_core_val`, `mid_core_sig`, `midCoreAfter_of`,
  `midSrcCopy_of`; `mid_guardEdge`, `midJoined_guard_cons` ask the `~` knower only when a `~` edge is kept after
  (stronger).  `MidKeeps` asks `MidJoinedTest`, `MidTwinTest`, `MidRelayTest`, `MidCorePass`, `MidCoreRes`, `MidCopyRes`
  (narrower than `MidSrcCopy`), `MidSrcByp` at relays, O50h's relay kid, the worlds (SIMULATION LEMMAs, covered inside
  O50h's key step and O50m's `jgStep`).  `Dom J T` for the consumer under `MidJoined` not derived (two ways in report
  7.1).  Axioms [propext, Classical.choice, Quot.sound].
- `TenShapeG7` PROVED: `rawNaryD_dirFrag` ASKS ONLY `DirFragDone` (track B22, 2026-12-09, continuation of B21,
  `reports-2026-12-09/track-B22.md`; 44e4ef95 .. d565d956).  `ConsSplitAt` over the way (`WayRun`: `+split`, or `+into` with
  the halves swapped, `SplitOKD.swap`; field `kn` from `intoL_isSome`): `ConsHow false (edit a)` at any goal;
  `consGAt_of_way` the core of `consGAt_of_run` and `consGAt_of_ten` (now at any goal); `cb_intoRec`, `cbLoop` over
  `walkLoop`; `ConsSemPreOf` / `FrontsSGConsOf` over the way, `frontSG_consG` at any product; `nextGCS_consGAt` the core
  of `closedS_cons_of`, `closedS_ten_of`, `tagCA_ten`; `Glue.tenShapeG7`.  `rawNaryD_dirFrag` asks ONE premise,
  `DirFragDone` (C; at no member; on real code at the 4 `%done` records of one nomm).  TESTED (`checks/Glue/BakeDirDone.lean`,
  27 s): the outside nomm parks a `%7` chain running `[4 [0 6]]` first; a head `consShape`, `tenShape` or such a `%7`
  covers all 164 compiles and the 84 members (`halfAnnF`), needing only `%4` at a flat goal (`ClosedSN4`); on a calling
  harness 12,714 of 15,365 class nomms are outside `halfAnnF` (the first call: a `%6` test 4,640, both cons halves 1,932,
  a `%10` part 1,358, a `%7`'s first part 1,508, elsewhere 3,276).  Axioms [propext, Classical.choice, Quot.sound].
- `PoisCtx` AT EVERY INTERMEDIATE STATE; `PoisCtxRaw` A THEOREM (track H10, 2026-12-09, continuation of H9,
  `reports-2026-12-09/track-H10.md`; 8307568c .. 4ee72a76).  EXECUTED (new `checks/Glue/MonoLeavesPoisMidCheck.lean`, 60 s;
  a text copy of `runLCM` logging a snapshot through a logging map type `LM`, a guard that its final blocks and `cond`
  equal `runLCM`'s): the static annotation exists at the end of every sub-run (the view unproxied by that moment's
  `cond`), every check column 0: every 4th nomm of `famA` / `famD` / `famE` with no requirements (198 nomms, 2790 states,
  488 with a `~`), every 8th with the enclosing branches' `(rCond, side)` as requirements (99 nomms, 1395 states, 244
  with a `~`); not vacuous (without guards exactly the `~` states fail).  FINDINGS: requirements are never needed at a
  snapshot; the no-requirement form is NOT monotone (the `brn`'s emit adds `(rCond, side)` to old branch blocks): the
  inductive form carries requirements.  `PoisCtx` takes an entry set `E` (old statement at `E = (· = 0)`);
  `poisCtx_start` (the start relabel); `poisCtxRaw_of_kerf` (`PoisCtxRaw` a theorem); `poisEnd_of_kerf` (`PoisEnd` from
  the named run fact `PoisCtxKerf`, S, with the `RawSt` clause "no jump to `0`"; EXECUTED at `nm1` and the 792 family
  nomms).  Axioms [propext, Classical.choice, Quot.sound].
- `HeadHop` CARRIED: `DFSide.head` A THEOREM AT THE PRODUCT; BRANCH 1's START PRE IN `SixHist` (track C9v, 2026-12-09,
  continuation of C9u, `reports-2026-12-09/track-C9v.md`; 6ed42aae .. 98f7e1a0).  `SoftSt` is `SoftI ∧ (HeadHop ∧ SoftLay)
  ∧ stack` (not in `SoftI`: it is upstream of `DFEndStep` and the old `RunOK` clause); `SoftLay` (an entry's `plain`,
  `last` and key consecutive: `+sect` needs every key old or new since branch 1's start); `EntOK` excludes `HL` (the label
  after every soft key); `headHop_ofKeep`, `SoftSt.keepSt`, `SoftSt.dfHead`, `dfSide_of_prod` (supplies O51's `hhop` and
  `hsoft`); every `SoftSt` half re-proved (`tailBond` by O51j's `headHop_softBond`).  NEW IMPORT EDGE: `DownParVSoftSt`
  imports `DFEndStep` (no O51 file may import `DownParVSoft*`, `MeanRunProd`, `DownParFinOf`).  `SixHist` ends with `∧ LL
  l1 s3.g ∧ GXl s3.g.re (sarR l1)` (branch 1's ride record in `kurs_sixNextFork` / `kurs_sixNextSimple`);
  `sixJoin_of_hist` hands it on; `diSectCond_at` binds it as `h1` for U's `RunCondAt`.  Axioms [propext,
  Classical.choice, Quot.sound].
- `DFG` THROUGH `+kerf` AND `+lazy-shut` (under `CandC`) (track O51k, 2026-12-09, continuation of O51j,
  `reports-2026-12-09/track-O51k.md`; 32821da7 .. dd9df007).  `Ska/DFEndStep.lean`: `WalkR` with a parameter `E` (default
  `False`; `cond` one clause `WKey` per changed key; `rd` allows `LK ∨ E`); `ReqGrow` with `E` (`src` may be `E k p.1`: the
  exemption at the KEY, the node walk knows no head); `E`, `hEp`, `hC` threaded through `dfSide_walk`, `dfGS_merge`,
  `dfGS_hopWalk` (old callers `E := False`); `CandC` takes the soft map and `HeadC` adds each soft key's head (as O51j's
  `candL` tested).  New `Ska/DFEndKern.lean`: `kernLoop_w` (`+kern-need` with no distinctness premise), `nodeW1_kern`,
  `kern_walkR`, `dfGS_kerf`, `dfGS_lazyShut` (`DFG`, `DFSide`, the new target an entry; one premise `CandC` at `KernPx`, a
  run fact EXECUTED 646/646); `NodeW1` takes the source predicate, a cond-indexed exempt set, a lower bound on `re`,
  `CondLt`.  `DFG` theorems: copy, copyAll, split, into, mede, kerf, lazyShut; open: collapse (its field keeps the goal:
  no fit to `dfGS_merge`'s frame), hopJoin, tail, O51f's list.  Axioms [propext, Classical.choice, Quot.sound].
- THE GUARD TRANSPORT OVER THE PASS; `MidJoined`'s CONSUMERS (track O50m, 2026-12-09, continuation of O50l,
  `reports-2026-12-09/track-O50m.md`; cb9de71c .. 93e4a4d1).  EXECUTED (`scratch-2026-12-09/track-o50m/M.lean`, `jgStep`):
  at every JOINED residual whose edge `X -> jo.there` is a guard edge before, every test below `L` sending a block to
  side `1 - v0` is a guard edge after: 0 misses (O50j's 2,458 witness steps: 8 residuals, 4 consumers; 541 consumer
  variants: 102 residuals, 186 consumers; 11,816 random steps and 1,347 variants: no residual); every lost fact is on
  `s0`; 18 early misses were a runner artifact (repeated block names), now skipped.  New `Ska/OptKidMidGuard.lean`:
  `mid_guardEdge` (a guard's COPY core gives a `GuardEdge` after), `midJoined_guard_cons` (the residual's guard excludes
  its consumers after), `exU_guard`.  `SskByp` asks the `%hop` end (only real relays bypassable); `mid_meet_direct`
  needs only `¬ SskByp E0`; `MidSrcByp`'s clause 2 `SskByp J ∨ SskByp E0`.  `MidKeeps` asks `MidSrcByp` (relays),
  `MidSrcCopy`, `mid_guardEdge`'s hypotheses (knowledge after, `Dom J T`, `K` / `J` not relays, `q` not joined;
  EXECUTED), `MidJoined`'s copy-at-relay case, O50h's relay kid, the worlds.  QUESTION (coordinator's): `GuardEdge` asks
  full `Dom J P`, the runner checks domination over live edges.  Axioms [propext, Classical.choice, Quot.sound].
- THE HINT SWITCH `Hh` AND THE NOMM CLASS `Cn` (non-breaking); `HeadHop` EXECUTED (track C9u, 2026-12-09, continuation
  of C9t, `reports-2026-12-09/track-C9u.md`; 17a3efcc .. 21e652e5).  `KUBinI`, `KUStepsG`, `KUStepsGS` take `Hh` (default
  `true`); the blocks of `tail`, `hop`, `hopJoin`, `tailBond` satisfy `BlobOk Hh` (at `true` just `b.par = []`); `same` /
  `sameS` use `NCRh Hh` (at `true` `NCR`); `kurs_runCn` runs over a nomm class with `CnOK Cn Hh` (`kurs_run` its one-line
  instance, kept for its 17 callers); `cnOK_noHint` (S3's class: `SoftNoTr` at `Hh := false`, `Nw := true`, `I := NoTr ∧
  kin ≠ 2`, report 7.1); `ncrh_doneBlocks`.  FINDING: C9t's design missed `hopJoin` (any body) and `NCR`'s `+add-ops` of any
  ops: both restricted.  Every instance and `kurs_run` caller unchanged.  EXECUTED: O51j's `HeadHop` with `HeadNext` after
  every hooked step of `SoftStStepCheck` (new guard `allH 300`): 0 failures over 483 records; carrying it in Lean waits
  for a base with O51j (design report 7.3).  U9's branch-1 export not taken (it touches U9's `diSectCond_at` line;
  recipe report 7.4).  Axioms [propext, Classical.choice, Quot.sound].
- ONE WALK FOR `+split` AND `+into`; `DirFragDone` MAPPED (track B21, 2026-12-09, continuation of B20,
  `reports-2026-12-09/track-B21.md`; ec2cb4d6 .. 2aa538fa).  New `Ska/CompGenWalk.lean`: `walkLoop` (`splitLoop`, `intoLoopL`
  equal to it), `walkLoop_okD` (the per-label spec once for any step; `splitLoop_okD`, `splitL_okD` its instances); `SplitP`
  takes the product `K` and `+into`'s middle registers; new `Ska/CompGenInto.lean`: `Comp.intoL_okD` (per label at a lazy
  goal), `Comp.SplitOKD.runAt`.  `TenShapeG7`'s steps c-e left (the cons split over the way, its `edit a` sites, the cons
  interfaces at edit, `closedS_ten_of`).  EXECUTED (new `checks/Glue/BakeDirDone.lean`, 22 s): of 501 `%done` compiles of
  real code, 164 in `DirFrag`, 160 of them in `HalfAnn`; the other 4 are one nomm (a cons whose hinted calling tail parks a
  pure `shapeOK` head not of `consShape`): labels apart, the finish agrees with `+mink` (40/40; 694/694 over the 164).
  Widening `NextAnn`'s parked head to any pure `shapeOK` nomm covers all 164 and the 84 members (needs `TenShapeG7` over
  `Frag0`).  `DirFragDone` is a run fact of the whole class (calls in a `%6` test, both cons halves calling): not by
  narrowing `HalfAnn` alone.  `rawNaryD_dirFrag` asks `DirFragDone`, `TenShapeG7` (C).  Axioms [propext, Classical.choice,
  Quot.sound].
- `BodyKeepAt` A THEOREM ON BOTH SIDES (track U9, 2026-12-09, continuation of U8, `reports-2026-12-09/track-U9.md`;
  e2e44fe8 .. 5ecf0bd2).  `bodyKeepAt_runLCS2`, `bodyKeepAt_runKH`, no premise left: `BodyKeepAt` asks the calculus' start
  pre (`LL laz s.g`, `GXl s.g.re (sarR laz)`), `diSectCond_at` passes C9t's `h0` from `sixJoin_of_hist`; the unary run kind
  `runKH` runs with the jet rings dropped (`noRing`, `noRing_eq`, `runKH_eq`; `kur_runH` covers ring-free envs).
  `BodyStepOpen` proved field by field and deleted: `fork` by `forkL_fresh`, `softBond_ent`, `meanBondS_ent`, the class
  `BKOn` (U8's `BKS` over the state's `Gen` part, as `QuietOn`) with `bks_kernS`, `bks_lazyShutS`, `bks_kerfS`,
  `bks_medeLS`, `bks_collapseLazyAtomLS`, `bks_softBond`, `bks_meanBondS`, `bks_monoBlocks`.  `downPar_finishLFCS2_treap`
  loses `hbk`, `UnaryDIOpen` loses `bk`: the `+sect` facts left are `RunCondAt` (needs branch 1's start pre exported in
  `SixHist`: a calculus ask) and `DISectCount` (EXECUTED).  Axioms [propext, Classical.choice, Quot.sound].
- `softPess` IS FALSE AS FORMALIZED AT PESSIMIZED FORMS WITH TRIES (a hypothesis of the top; FOR THE USER) (track S4,
  2026-12-09, continuation of S3, `reports-2026-12-09/track-S4.md`; 94fec27b .. 55ce15ef).  PESSCOMP's forward half is
  FALSE, and so is the text of `softPess` (a field of `LinkedLeft`) wherever a pessimized straight has tries and a subject
  fails a try while `+mink` returns: the fall block of `+coerce-soft` tail-calls the bell itself by subject (`%jsp` /
  `%jsf`) with no Nock step between, and `ContractFwd` at fuel `n` grants an oracle answering only calls below `n`
  (`OracleFwd`, `interp_fwd_step`'s levels).  The compiler is right (executions agree; the backward half unaffected): the
  proof framework's fuel accounting is the issue.  New `Glue/SoftContractPess.lean`: `oracleSteps_dropCall`,
  `oracleFwd_dropCall`, `not_contractFwd_of_selfCall`, `not_contractFwd_of_selfCall_one`, `execEntry_fall`,
  `not_bellContract_fall`; `Glue/SoftContractPessCheck.lean`: `plainS_contract` (the plain finish of `[0 6]` meets
  `BellContract`), `pesS_not_contract` (the pessimized one does not), `#guard fallR` (r4-9's real pessimized straight runs
  as its own bell's call on a failing subject; r4-9 loops there).  If such a form is REACHABLE the top is vacuous; the fix
  (the oracle answering the bell's own call at the same fuel, two levels per fuel in `interp_fwd`) changes what the top's
  contract hypotheses mean: THE USER DECIDES (S5 sizes it).  ream `--hint`: 19 more bells, 0 differences (78 of ~620).
  Axioms [propext, Classical.choice, Quot.sound].
- `DFSide.head` FROM `HeadNext` + `HeadHop`; (N4) TAKES EXEMPT READS UNDER `CandC` (track O51j, 2026-12-09, continuation
  of O51i, `reports-2026-12-09/track-O51j.md`; ff3f141f .. 990249c2).  EXECUTED (`track-o51/j1.lean`, `j2.lean`): at the
  47 walked calls where C9s's reach fact fails, `DFOrph` in its pending-key form holds after the step (47/47), and at
  all 646 walked `+kerf` / `+lazy-shut` / `+collapse-lazy-atom` calls before and after (no pending target is an entry);
  without the pending-key alternative it fails 47/47 (the proxy key read at the walked label is live at the sibling
  kid's target and excused at the pending join).  `Ska/DFEndStep.lean`: (N4) as `DFNeu.read` refused these reads; it now
  accepts them as exempt reads under ONE premise `CandC` (candidate C in `DFG`'s terms, run fact, EXECUTED 646/646; reads
  only the post stack: no ghost mark needed); `RAv`, `liveK_neu_fwd`, `DFNeu.read`, `dfG_neutral` widened (old statements
  the instance `E := False`).  `DFSide.head` is `HeadNext` + `HeadHop` (the block at `k+1` a hop to `k` passing nothing;
  OPEN, a calculus state fact: sent to C9u); `dfSide_of_DI` loses `hhead`; `headHop_softBond`, `HeadHop.keep`.  `DFG`
  theorems: copy, copyAll, split, into, mede; open: kerf, lazyShut (WalkR's `cond` to grow by `+kern`'s proxies, exempt
  reads in `rd` / `ReqGrow.src`), collapse, hopJoin, tail, O51f's list.  Axioms [propext, Classical.choice, Quot.sound].
- THE CORPUS CHECK OF `MidKeeps` AT `ge = true`: 0 LOST; `mid_src` FROM TWO SIMULATION PREMISES (track O50l, 2026-12-09,
  continuation of O50k, `reports-2026-12-09/track-O50l.md`; d9482229 .. 78de8266).  EXECUTED (per-map 300 s budget, all 73
  registered-corpus middle steps): 0 LOST; 13 kept the robust kids, 55 have no bad block, 5 outside the premise (`trimBr`
  fails on the raw entry and the step's map: entries 165, 268 twice, 557, 591); 14 hit the budget after printing their
  class (in `goneG`, the `+alias` soundness count); on the other 59, `goneG` found 71 excluded edges, none by the guard
  clause alone, all gone in `+alias`.  New `Ska/OptKidMidSrcRank.lean`: `mid_src` by strong induction on rank (an
  induction on the `Src` derivation inside), conclusion `MidRes` (knows after, a kid after, or the JOINED residual
  `MidJoined`, which covers `joined_side`'s two guarded cases: at `ge` O50i's smallest miss is one, the fact really lost
  and the block not dead), from the named `MidSrcByp` (dominators the pass bypasses) and `MidSrcCopy` (`Src.copy`), both
  SIMULATION LEMMA, executed inside O50i's plain transport.  `MidKeeps` asks those two, `MidJoined`'s consumers, O50h's
  bypassable kid and COPY guard on a relay, the worlds.  Axioms [propext, Classical.choice, Quot.sound].
- `MeanRunEnd` PROVED; `SixHist` CARRIES THE BRANCH START'S LABELS AND REGISTERS (track C9t, 2026-12-09, continuation of
  C9s, `reports-2026-12-09/track-C9t.md`; .. 2faf7c5f).  New `Ska/MeanRunEndOf.lean`: `meanRunEnd_of` (`kuStepsGS_DMO` over
  `kuStepsGS_prod`, `fam_runEnd`, `diFam_DMO`, `MI.frame`): `downPar_finishLFCS2_treap` loses `hend`; it asks
  `hask : DMOAsk (AndI DI SoftSt)` (the three EXECUTED state facts `hintoQ`, `hfromQ`, `hcolT` bundled; `kuStepsGS_DMO`
  takes `DMOAsk D`) besides `RunCondAt`, `BodyKeepAt`, `DISectCount`, `FinNodeAsk`, `ArgNoKey`, `BakeRegs`, `hpre`, `hC`,
  `hcov`.  `SixHist` carries `LL l0 s4.g ∧ GXl s4.g.re (sarR l0)` at branch 0's start (U8's ask; `kur_ride` records the
  ridden run's pre and potential; `sixJoin_of_hist` hands them over; consumers fixed: `soft_sixHistH`, `sectFacts_of_hist`,
  `diSectCond_at`, `softSt_sect`).  FINDING (S3's ask): `tail` (n11d's `%hdp`, `%mean`'s `hmp` / `hcp` prologues, the call
  and `%6` blocks) and `tailBond` (the kind-2 entry) also take any blob, so no `KUStepsGS` instance at a no-hint family
  exists with only `hop` / `meanBond` restricted: a `BlobOk Hh b` premise on `hop`, `tail`, `tailBond` and `kurs_run` over
  `Cn` (about 38 signatures, 20 call sites) is the design.  Axioms [propext, Classical.choice, Quot.sound].
- `PoisEnd` FROM A LOCAL STATIC CERTIFICATE `PoisCtxRaw` (track H9, 2026-12-09, continuation of H8,
  `reports-2026-12-09/track-H9.md`; c245d3d8).  New `Glue/EntryPoisCtx.lean`: `PoisCtx bl ctx gd` (per block the facts at
  every entry, per possibly-`~` register a set of guard facts; six local conditions, one block and one edge at a time),
  `poisAnn_of_ctx` (it gives the certificate `PoisAnn`), `poisCtx_ren` (an injective register renaming keeps it),
  `poisCtxEnd_of_raw` (the unproxied view at the top `+kerf` gives `PoisCtxEnd`), `poisEnd_of_ctx`.  `PoisEnd` follows from
  the named `PoisCtxRaw` (S, OPEN; EXECUTED at `nm1` and all 792 `famA` / `famD` / `famE` nomms, scratch `h9/Full.lean`;
  guard `checks/Glue/MonoLeavesPoisCtxCheck.lean`, 41 views, 45 s).  FINDINGS: `ctx` as the facts common to all states is
  too strong (a fact carried through a join parameter); guards limited to blocks where a least-certificate state is
  poisoned fail on all 192 `famE` nomms.  `PoisCtxRaw`'s proof needs a run invariant through every branch of `runLCH`
  (the run emits the `brn` after its branches; an enclosing `+sect` can re-point a threaded key).  `MonoEntry`
  unchanged: `PoisEnd`, `TrimBr`, `ReadsIn`.  Axioms [propext, Classical.choice, Quot.sound].
- `DirFragHot` PROVED: THE N-ARY TOP PER LABEL (track B20, 2026-12-09, continuation of B19,
  `reports-2026-12-09/track-B20.md`; aaa9da53 .. 2c485cea).  TESTED first (`checks/Glue/BakeDirHot.lean`, 59 s): each
  label's block gets one piece of ops per entry there (the shell's and the inner tree's), and the pieces compose because
  the registers of entries sharing a label are apart (`LabDisj`, at all 21,549 hot nomms, 21,486 repeating a label; at
  the 5,388 of `hotS` the pieces clause, the jump at no label, the registers distinct and below `re` all hold).
  `Comp.coerceList_spec` / `coerceLazyL_spec`, `coerceList_regs` / `coerceLazyL_regs` conclude per label (`FilledAt`,
  `FillRegs`; old statements instances by `FilledAt.single` / `.ofNodup`, `FillRegs.ofNodup`); `Comp.finishTopF_genB` reads
  `AgreeG` and asks only the jump at no label (`RunOKGF true` is `RunOKGD`).  `Glue.rawNaryD_dirFrag (H : DirFragDone)
  (HT : TenShapeG7)` treats hot and cold members alike; `Glue.dirFragHot`.  Edited outside the B files (generalized in
  place, old statements instances): `CompUnproxyFill.lean`, one-line fixes in `CompNestFinalP.lean`,
  `CompUnproxyTop.lean`; `atL` lemmas moved to `CompNestCoerce.lean`.  `rawNaryD_dirFrag` asks `DirFragDone` (no member)
  and `TenShapeG7` (member 12).  Axioms [propext, Classical.choice, Quot.sound].
- `hbond` AND `hshutT` GONE: `DMO` AT `Nw = true`; THE `kerf` REACH FACT FALSE AS STATED (track C9s, 2026-12-09,
  continuation of C9r, `reports-2026-12-09/track-C9s.md`; 51d7d4cb .. 526002a9).  The field `tailBond` asks `NewSur c sur`
  (a `%mean` entry bonded at its own need); `kuStepsGS_DMO` at `Nw = true` over any family `D` with `hD : D -> DI`,
  `DMO D = D × ((MI × OS) × BondAll)`, `BondAll` = `HeadNext` (every soft entry's head is the hop after its key, giving
  `Bonded`): W28v's FALSE `hbond` is gone (`mo_tailBond`, `headNext_softBond`, `bondAll_same`); the `lazyShut` field asks
  `o + 1 = bo` (`kur_stepPost`, `liftS_emit_last`; `kur_postE` its instance): `hshutT` is gone; new projection premise
  `hDS` met at `AndI DI SoftSt` by `softSt_headLt`.  `kuStepsGS_DMO` asks `hintoQ`, `hfromQ`, `hcolT` (EXECUTED).  W28v's
  patch applied: `downPar_finishLFCS2_treap`'s `hE` from `MeanRunEnd` (OPEN) and `FinNodeAsk` (EXECUTED).  EXECUTED (O51e's
  runner, 1564 walk calls): the reach fact for `kerf` / `lazyShut` / `collapse` FAILS at 47 (11 `+kerf`, 36 `+lazy-shut`),
  all in branch 1 of a `%6`; allowing paths through a pending fork element's target (candidate C) it holds at all 1564
  (not stated: the stack does not mark pending elements).  `NewReq` unchanged (W28u's routes not needed).  Axioms
  [propext, Classical.choice, Quot.sound].
- `SixNextA false` PROVED: THE HINTED RUN KEEPS `InvA false` ON EVERY NOMM (track H8, 2026-12-09, continuation of H7,
  `reports-2026-12-09/track-H8.md`; f80c1120 .. 16430067).  New `Glue/GuardCallsSix.lean`: `kpa_sixNextLC` (every step of
  the `%6` branch under a `%next` goal: `+fork` with emir, insert-hop and the `brz` re-tests, `+sect`, `+leap`, `+kerf`,
  the fork and simple branches), `runGX_lch_false`, `topKerfA_lch_false`, `kpa_sectThread`.  `+sect` closed without a
  frame through the branch runs: `InvA` gains `kre` (every annotated register below `re`), so `+sect`'s fresh join
  parameters are never annotated; the two fork-end `lens-hop`s keep the edge clause.  `emitA`, `mtl_tail` take the new
  registers below `re`; `guardH_of`, `monoEntry_of` ask `SixNextA` only at `nn = true`.  `MonoEntry` (at `nn = false`)
  asks `PoisEnd` at `%6` members (S, EXECUTED), `TrimBr`, `ReadsIn` (C/M, EXECUTED).  NOTE: `MonoLeavesGuardCheck`'s
  `invAB` does not check `kre`.  Axioms [propext, Classical.choice, Quot.sound].
- EVERY RUN KEEPS OLD BODIES OFF ITS TREE'S ENTRIES (under `BodyStepOpen`) (track U8, 2026-12-09, continuation of U7,
  `reports-2026-12-09/track-U8.md`; db39ec15 .. 3c6405ee).  New `Ska/BodyKeepRun.lean`: the family `BodyFam g0 E`
  (self-contained: a product beside `DI` would be circular, `DI`'s `+sect` half asks `BodyKeepAt`), its bundle
  `kuStepsGS_bodyFam`, `gFam_ofSub`, `copyAll_lab`, `sect_out`, `forl_bf`, `monoKeep_bodyFam`; `bodyKeep_runLCS2`
  (n-ary), `bodyKeep_runKH` (unary, ring-free envs), from the named `BodyStepOpen` (`+fork`'s branch entries fresh, the
  soft steps' frame, the bond trees' fresh entries, `mono` `&`'s call blocks; the body half EXECUTED by U7, the label
  half not) and the start facts `LabLt`, `LL laz`, `GXl s.re (sarR laz)`.  BLOCKER: at `diSectCond_at` (branch 0's run
  from `s4`) `LabUniq l0` and `GXl s4.re (sarR l0)` are missing: `SixHist` should carry them (CALCULUS ASK); then
  `BodyKeepAt` becomes a theorem.  `RunCondAt`, `DISectCount` not started.  Axioms [propext, Classical.choice,
  Quot.sound].
- THE SOFT CONTRACTS' `br` LEAF: `SoftNoTr`; THE `--hint` SOFTRUN (track S3, 2026-12-09, continuation of S2,
  `reports-2026-12-09/track-S3.md`; 5fdbdb5e .. 96b54ace).  EXECUTED (`softrun.py --hint`, registered corpus): 241 hinted
  bells finished, 0 differences (202 hinted, soft-call-free, not pessimized; 1 pessimized; 38 with soft calls; 25,106
  n-ary and 40,246 whole-subject runs; ream cut at 59 of ~620).  New `Glue/SoftContractNoTr.lean`: `SoftNoTr` (M, open:
  `finishLFCS2` of a hint-free nomm has no trace-hint op; EXECUTED `softrun.py --notr`, 561 hint-free bells, 0 with a
  trace op), `softBr_of_noTr`, `softOptLeaves_of_noTr`.  Open because `KUStepsG.hop` in `kurs_run` takes every blob:
  CALCULUS ASK, a nomm class closed under sub-nomms excluding the hint cases.  `softContract`, `softPess` ask `raw`,
  `facts`, `entry`, `SoftNoTr`; `softHinted` `raw`, `facts`, `entry`, `br`.  `softrun.py`: `--notr`, `--skip`, `--merge`.
  Axioms [propext, Classical.choice, Quot.sound].
- `MeanTieAsk`, `SoftEmitAsk` AT THE RUN'S END; `hbond` FALSE AT A REACHED STATE (track W28v, 2026-12-09, continuation
  of W28u, `reports-2026-12-09/track-W28v.md`; c83ab317 .. dc18be05).  New `Ska/MeanRunFin.lean`: the coerce walk's
  invariant `FW` (a root may be pending inside a node: `sure-loop` can ask a `%none` part first; `fw_sureLoop`: every
  pending root is later asked or `mov`-defined), `fw_node`, `kcsN_coerceLazyLS`, `fw_coerceLazyLS`, `meanTieAsk_of`,
  `softEmitAsk_of_run`, from `MeanRunEnd` (`DI`, `MI` at the run's end; OPEN) and `FinNodeAsk` (a node clause of the
  final tree, `MI.tree` without its bunt case; EXECUTED `w28v/FinNodeTest.lean`: 2376 witness and 483 corpus finishes,
  0 failures); `SrcOut` is W25's `softTop_fin`.  FINDING: `kurs_run` at `kuStepsGS_DMO` cannot give `DMO` at the end:
  it is at `Nw = false`, where no `DI` bundle exists (only beside `SoftSt` at `Nw = true`), and inside `%mean`'s
  prologue `mo_softBondK` reads `hbond` right after `+soft-new`, where the entry is unbonded: `hbond` is FALSE at a
  reached state (the checks ran only at sub-run boundaries).  FIX (calculus, sent to C9s): `MI` / `OS` at `Nw = true` with
  `tailBond`, a premise `NewSur c sur` in `RawInvCLKURunS.lean`; the `hE` plug-in patch `w28v/downParFinOf.patch`.  Axioms
  [propext, Classical.choice, Quot.sound].
- `DirFragLabs` AND `PlaceSteps` PROVED (track B19, 2026-12-09, continuation of B18, `reports-2026-12-09/track-B19.md`;
  77b8536a .. 53f754e7).  The induction `runPL_runLC` (B18's draft, `Ska/CompGenPlaceTop.lean`) and `nodup_done`, no
  premise; `Glue.dirFragLabs` (`Glue/DirFrag.lean`); `Comp.placeSteps` (new `Ska/CompGenPlaceSteps.lean`: `+fork` by
  `forkL_fresh` from the mutual `forkLoop_fresh` of `CompGenJump.lean`, which replaces `forkLoop_labsLt`; `+leap` by
  `placesL_leap`).  `rawNaryD_dirFrag` asks `DirFragDone` (no member), `TenShapeG7` (member 12), `DirFragHot` (no
  member), all C.  TESTED (`checks/Glue/BakeDirHot.lean`, 48 s, 5,388 hot nomms): without the shells the labels are
  apart and the jump not among them at all 5,388, but `+coerce-lazy` gives different blocks with and without the shells
  at 38 (each has a shell whose sure has looks): `DirFragHot`'s route as stated is FALSE; next, `coerceLazyL_spec` and
  `finishTopF_genB` for a label repeated as a shell over its inner tree.  Axioms [propext, Classical.choice,
  Quot.sound].
- `TopKerfA` A THEOREM AT THE HINTED RUN UNDER `SixNextA` (track H7, 2026-12-09, continuation of H6,
  `reports-2026-12-09/track-H7.md`; 828e2cdb .. 5ba2a536).  `RunGX nn Jx`, `RunRX Jx` take the goal's jump fact `Jx`
  (`True` at `runLCM`, `NoA` at the hinted run); each case stated once over `RawStCases`' case texts (`runGX_consG`,
  `runGX_n3G`, `runGX_n4G`, `runGX_n5G`, `runGX_n7G`, `runGX_n10G`, `runGX_n2G`; `runLCM`, `runLCH` instances by `rfl`);
  the hint cases (static and dynamic `%11`, `%12`, `%mean` with and without a constant, `runGX_meanH`); `%6` at a
  non-`%next` goal (`runGX_n6G`); `rs_runX`, `top_kerfAX` from any `KIMidX`.  New `Glue/GuardCallsH.lean`:
  `runGX_lch`, `topKerfA_lch` at every `nn` for every nomm whose `%6` cases meet the named premise `SixNextA` (S, open:
  `sixNextLC` keeps `InvA false`; its first blocker is `+sect`'s `jabBlock`, which needs the fork ends' blocks unchanged
  by the branch runs, a frame `runOK_runLCH`'s `Keep` can give); `sixAll_of_count` (vacuous without `%6`, hints
  included).  `MonoEntry` asks `SixNextA false` (at each `%6`), `PoisEnd` (at `%6` members), `TrimBr`, `ReadsIn`.
  `NoPoison` holds when `nn = true` or `sixCount = 0`.  Axioms [propext, Classical.choice, Quot.sound].
- `SoftStOpen` GONE; `NC.sim` (track C9r, 2026-12-09, continuation of C9q, `reports-2026-12-09/track-C9r.md`; 2a54bd0c ..
  f3f1c4c7).  `softSt_sect` (`Ska/DownParVSoftStep.lean`: the three labels `+sect` re-points come from the fork; every
  `plain` / `last` is older than the branch or newer than branch 1's start, `RunPost.grow` of both runs; frame by
  `rg_sect` from `fr_bot`): the `SoftStOpen` structure is deleted, `kuStepsGS_prod`, `runEndDPV_prod`,
  `downPar_finishLFCS2_treap` lose that argument.  `NC` has `sim : SimM m` (U7's ask); `NC.ofQM`, `NCR.ofQM` take the
  `SimM` twin, `bind'`, `bindE`, `ite'`, `fail`, `emit'`, `oo'` carry it; new `nc_needOrdAllocRegs`; `+sect`'s `get` lifted
  at the class `True` (`kuStepsI_true` with optional class and flag); files edited for `NC`: `RawInvCLKURunS`,
  `RawInvCLKURunCases`, `RawInvCLKUStepsS`, one `NCR` site of `UnaryRunSteps`.  FINDING: W28u's ask `kin ≠ 2` in
  `NewReq false` is FALSE as stated: the `%mean` prologue (`nock-compilation.hoon:4370`, `soft-new prol %mean`) puts a
  kind-2 entry through `KUStepsIS.new` at `Nw = false` (`kurs_meanS` -> `tailBondK` -> `rbs_softNew`;
  `kurs_meanBondS`); the corpus reaches it (`MeanRunCheck` `allC 10783`: 8 `%mean` entries with a `req`); two routes in
  the report's section 7.  `downPar_finishLFCS2_treap` asks `hpre`, `hC`, `hcov`, `RunCondAt`, `BodyKeepAt`,
  `DISectCount`, `SoftEmitAsk`, `BakeRegs`, `ArgNoKey`.  Axioms [propext, Classical.choice, Quot.sound].
- `DFG` THROUGH `+mede` (no `medeAt`); THE SOFT-ASK FRAME `ReqGrow` (track O51i, 2026-12-09, continuation of O51h,
  `reports-2026-12-09/track-O51i.md`; 985c3ff5 .. 1067f7ed).  EXECUTED first (`track-o51/i1.lean`): `DFOrph`'s pending-key
  form before and after every `+mede` with a soft node, all 91 calls of the registered compiles (the 68 that ask the
  soft map included): it holds, and at every one the head block is a hop to its key passing nothing (the new virtual
  definitions at the head never kill a key live at a pending join).  `Ska/DFEndStep.lean`: `ReqGrow X F sf sf'` (each
  soft entry's `req` grown by `X k`, each source defined by the ops in front of its head); `liveK_neu_fwd` /
  `liveK_neu_back` with the virtual ops before and after; `dfG_neutral`, `dfSide_walk`, `dfGS_merge`, `dfGS_hopWalk`
  take `ReqGrow` (old statements the instance `noAsk`, `ReqGrow.refl`); `WalkR` gets the asks; `MedeW`, `medeW_crash`,
  `medeW_loop`, `NodeW1`, `nodeW1_mede`, `wk_walkLazy` / `wk_walkForks` / `wk_walkBonds` over `CMS`; `dfGS_mede` premise
  `hent` only.  NEW open premise `DFSide.head` (every soft head hops to its key, passing nothing; a state fact for the
  calculus to supply with `DI`; EXECUTED at the 91).  `DFG` theorems: copy, copyAll, split, into, mede.  Open: kerf,
  lazyShut, collapse (O51h's reach fact, then a wider `ReqGrow.src`), hopJoin, tail, O51f's list.  Axioms [propext,
  Classical.choice, Quot.sound].
- THE COPY GUARD AS AN EDGE EXCLUSION OF `ExN` (track O50k, 2026-12-09, continuation of O50j,
  `reports-2026-12-09/track-O50k.md`; 5c1866f6).  CORPUS RUN (`G C`, once, 7000 s): 8 of 73 middle steps checked, 0 LOST
  (2 kept, 6 with no bad block; the 14 excluded edges all gone in `+alias`, none from the new clause alone); timed out
  in the ninth step (over 100 minutes interpreted).  `Opt.GuardEdge`, `ExN`'s third clause under a flag `ge` (`ge =
  false` the old levels, `KidGate` there); `exN_gone` at every `ge` from `kidCopy_turn`, `meet_cut`,
  `kg_keptDom_dropped` (the old `kidCopy_dropped` and the edge case both from them); `KSim.levels` carries the clause
  over `+remove-hops` and `+remove-useless-branching` (and returns each level's dead hops, `KSim.deadHop`);
  `RobustKids`, `RawLevelOneReads`, `readsLoop_of_robust`, `UnaryEnd` at `ge = true` (weaker raw hypotheses,
  `exN_mono`); `joined_side`, `SideBad` gain a guard-edge case.  Checker: `guardEdge`, `copyCore` in
  `checks/Ska/KidKeptCheck.lean`, a `ge` flag through `nextCtxK` .. `midCls`; `witJG2`, `witJoinedGuard` kept.
  `MidKeeps` asks ONE premise: `+remove-empty-middle` keeps a robust kid at every bad block at the `ge = true` levels
  (per-pass invariant; EXECUTED on the hand witnesses, 2,924 witness and 13,415 random maps, 8 corpus steps).  `mid_src`
  not attempted.  Axioms [propext, Classical.choice, Quot.sound].
- 13 OF 14 `SoftSt` HALVES PROVED; `PLFresh` GONE (track C9q, 2026-12-09, continuation of C9p,
  `reports-2026-12-09/track-C9q.md`; 245983e9 .. 3d1e2236).  EXECUTED (new `checks/Ska/SoftStStepCheck.lean`, 37 s): a
  copy of `runLCS2` checking `SoftSt` after each of the 14 steps on the registered corpus (257 / 171 / 55 records):
  none fails, every step reached.  New `Ska/DownParVSoftStep.lean`: the halves of forl, collapse, past, simpleNext,
  pastIf, lazyBound, leaf, fork, forkSure, hopJoin, lazyShut, kerf, mede, plugged into `kuStepsGS_prod`: `SoftStOpen`
  is `+sect`'s half alone (open, executed).  `PLFresh` leaves `downPar_finishLFCS2_treap`: it follows from
  `RunPost.grow` of `runOK_runLCS2` (`EpilHist` records the pinned stack's top, the epilogue block and the goal;
  `kurs_meanS` one line).  C9p's `lab_pastL` ask was unnecessary (`pastL_lab` in `RawStEnt.lean`).  `NC.sim` (U7's ask)
  not done (needs U7's file on the base).  Axioms [propext, Classical.choice, Quot.sound].
- `hsoftBond`, `hmeanBond` PROVED; THE LABEL BOUND AN `MI` FIELD (track W28u, 2026-12-09, continuation of W28t,
  `reports-2026-12-09/track-W28u.md`; f811f999 .. 37c4ce43).  `MI.elt` (every entry label of every stack element below
  `bo`, W28t's `hlabT`) proved at every field and law (new target labels bounded by `DI` after the step; the
  `RawStEnt.lean` `*_lab` lemmas); EXECUTED first (a `hold` gate in `RawStRunCheck`: nothing fails, held trees have
  entries in 388 of 396 witness runs).  New `Ska/MeanRunBond.lean`: `mi_bondMove`, `os_bondMove`, `mo_softBondK` (from
  `hbond` and the old tree clause at the call's target), `mo_meanBondK` (no premise).  `hshutT` EXECUTED at the two
  `+lazy-shut` of `sixNextLCS` (`sixNextLCSG`, met in 102 witness runs, nothing fails).  `kuStepsGS_DMO` asks five
  state facts, all EXECUTED: `hintoQ`, `hfromQ`, `hbond`, `hcolT`, `hshutT`.  CALCULUS ASKS: `NewReq false c` with `c.kin
  ≠ 2` (`hbond` an `MI` field); the `lazyShut` field with the freshness of `o` (`hshutT` a theorem).  The finish (`hE`)
  not started.  Axioms [propext, Classical.choice, Quot.sound].
- THE BODY FRAME OF A STEP (`BodyKeepAt`'s step facts) (track U7, 2026-12-09, continuation of U6,
  `reports-2026-12-09/track-U7.md`; a7619528).  STATED AND EXECUTED (scratch `track-u2/u7-frame*.lean`, a stack-aware copy
  of `SectCountCheck` that crashes where the frame fails; too slow for a guard): every step keeps every old body up to ops
  put in front, except `+fork` (`forkL`), which keeps it off the entries of the tree it forks (its `+insert-hop`s move
  them); `+sect`'s `jabBlock`s change only parameters and ends.  All 346 unary and 897 n-ary runs agree; without the
  fork exclusion 10 of 50 `MeanForkCheck` witnesses (stride 8) fail.  New `Ska/BodyKeepStep.lean`: `BK E m` (the frame
  class, combinators, primitives), `bk_forkL`, `bk_sect`, `bodyKeep_ofSim` (a `SimM`, `FreshNJ` step keeps every old
  body), `SimM` lemmas for `lazyBound`, `pastIfL`, `collapseHead`, `copyAll` (every `NC` constructor has one).  BLOCKER:
  a whole-run proof needs `NC` to carry `sim : SimM m` (a calculus field; sent to C9q aim 3).  `RunCondAt` not started.
  Axioms [propext, Quot.sound].
- `DISoftAt` OUT: `downPar_finishLFCS2_treap` THROUGH THE PRODUCT `DI × SoftSt` (track C9p, 2026-12-09, continuation
  of C9o, `reports-2026-12-09/track-C9p.md`; 8d9cf4d8 .. 69dc6aad).  The false premise `DISoftAt` (`not_diSoftAt`) is no
  longer asked: `runEndDPV_prod` (new `Ska/DownParVSoftProd.lean`, with `kuStepsGS_prod` at `Nw = true`).  In its
  place: `hF : PLFresh` (every `plain` / `last` after a `runLCS2` run is old or `>=` the old `bo`; run fact, EXECUTED
  `checks/Ska/PLFreshCheck.lean` at every sub-run of the registered corpus, not vacuous) and `hO : SoftStOpen CondCk`
  (the `SoftSt` halves of 14 steps: forl, collapse, past, simpleNext, pastIf, lazyBound, leaf, fork, forkSure, sect,
  hopJoin, lazyShut, kerf, mede; open, not executed).  `EpilHist` in `tailBond`'s pre under `Hr`; `kurs_meanS` pins
  before the epilogue (`hmr` an autoParam); `newFree_of_epilHist`; halves proved: neutral, hop, tail, split, into,
  copy, drop, tailBond, `softSt_copyAll`, `softSt_leap`, `softSt_pastFork`; `diSectCond_at` (the body of
  `diSectCond_of` at `SoftAt` of the branch start).  `di_runEnd`, `runSoftKeyR_of`, `runEndDPV_of` at any `Nw`.  No
  consumer in another track's file changed.  Axioms [propext, Classical.choice, Quot.sound].
- `DirFragLabs` FALSE UNDER `shapeOK` TOO: `shapeDeep`; THE PLACES RUN INVARIANT (track B18, 2026-12-09, continuation
  of B17, `reports-2026-12-09/track-B18.md`; b9537a3b .. 282bbd55).  `shapeOK` treats a call as fine and its `noSix`
  does not count a `%6` inside a call, so a root fork reaches a hinted non-`consShape` part, `+past` parks it and
  `+copy` merges the parked and unparked copies: labels repeat.  WITNESSES at `cxEnvT`: `[2 [7 [[[0 1] CALL] [0 1]] [6
  [0 2] [0 2] [0 3]]] [1 k] bl]` (labels `[12,5,6,10,5,6]`), `[7 [[[0 1] CALL] [0 1]] [2 [6 ..] [1 k] bl]]`.  EXECUTED
  (`checks/Glue/BakeDirHot.lean`): 2,862 of 17,920 such nomms repeat; the 2,016 passing `Comp.shapeDeep` (`shapeOK` at
  every depth, the calls' `%6` counted) are all apart.  `DirFrag` and `DirFragLabs` ask `shapeDeep`; all 84 members
  have it (`#guard`).  NOTE for `inFrag`: reachable code beyond the corpus that fails `shapeDeep` needs another class.
  `sixCold` moved to `Comp`.  New `Ska/CompGenPlaceRun.lean`, `Ska/CompGenPlaceInd.lean`: `RunPL` (no ghost in the
  result; `placed_extend`), `labUniq_of_nodup`, `rf_fresh`, `pastL_place`, `copyL_place`, `copyAll_place`,
  `splitL_place`, `intoL_place`, `binPL`, `halvesPL`, `binSurePL`, the three `%6` branches, `sixNextLC_PL`, under the
  named `PlaceSteps` (`+fork`'s trees fresh and apart, `+leap` keeping places and nodup; C).  The induction
  `runPL_runLC` is drafted (`b18/CompGenPlaceTop-wip.lean`), not built.  Axioms [propext, Classical.choice, Quot.sound].
- `noNone` UNDER A FLAG; THE POISON CERTIFICATE THROUGH THE FINAL PASS (track H6, 2026-12-09, continuation of H5,
  `reports-2026-12-09/track-H6.md`; 2dfb54a1 .. 43888aed).  `noNone` under one flag `nn` of `BlocksOKA`, `InvA`, `KPA`,
  `RunG`, `RunGX`, `RunA`, `KerfA`, `KerfG`, `MtlPost`, `TopKerfA`, `StraightA` (every lemma for every `nn`, the old
  statements at `true`: the `%6`-free classes keep `NoPoison`); `guard_finishLUR` concludes `(nn = true -> NoPoison) ∧
  CelAnn`.  EXECUTED (`checks/Glue/MonoLeavesTopKerfCheck.lean`, 60 s): at H4's `nm1` and the 792 nomms of
  `famA` / `famD` / `famE`, `TopKerfA true` fails exactly at the 786 threading nomms and `nm1`, `TopKerfA false` holds at
  all 793.  `PoisAnn` takes a block lookup; `poisAnn_rename` (`Glue/StraightRen.lean`: through `renameBlocks`, chase
  included, from `renView`), `poisAnn_finishLUR` (any finish's certificate from the named run fact `PoisEnd`, EXECUTED
  true at the 793); `chase_step` in `Glue/GuardFinal.lean` (`chase_keeps` its instance).  `MonoEntry` (at `nn = false`)
  asks `TopKerfA false`, `PoisEnd` (S, EXECUTED; both need `runLCH`'s `%6` and hint branches over `KPA false`) and
  `TrimBr`, `ReadsIn` (C/M, EXECUTED).  Axioms [propext, Classical.choice, Quot.sound].
- THE COMBINED CALL STEP `tailBond` BEHIND THE SWITCH `Nw` (non-breaking) (track C9o, 2026-12-09, continuation of
  C9n, `reports-2026-12-09/track-C9o.md`; fceafcf9 .. 77d03287).  Aim 0 passed (`NewReq Nw c` defeq the old type at
  `false`).  CALCULUS: `KUStepsIS`, `KUStepsGS` take a trailing `Nw : Bool := false`; `new` asks `NewReq Nw c`; the new
  field `tailBond : NewOn Nw (..)` makes emit, `+soft-new` and `+soft-bond` one step (`tailBondS`);
  `KUStepsGS.tailBondK` at any `Nw`; `kurs_callLS`, `kurs_meanS`, `kurs_callArg`, `kurs_keyBlockS`, `kurs_kerfBlockS`
  through it; `kurs_run`, `kuStepsGS_of` at any `Nw`.  Every instance in other tracks' files elaborated with no edit.
  `softSt_tailBond` (the `SoftSt` half, on `o_softBond`'s proof; `softBond_spec` asks only `drop = false`),
  `di_tailBond` (the `DI` half), `kuStepsIS_prod` (the product's state bundle at `Nw = true`: `not_kuStepsIS_softSt`
  no longer applies).  NAMED: `NewFree` (a kind-2 entry's epilogue is no `plain` / `last`; run fact, not executed):
  needs a pinned history at `kurs_meanS` (as `SixHist` for `+sect`) and a frame "`runLCS2` makes only fresh `plain` /
  `last`".  `downPar_finishLFCS2_treap` unchanged.  Axioms [propext, Classical.choice, Quot.sound].
- `~` ARGUMENTS ALLOWED AT THE ENTRY: THE POISON CERTIFICATE `PoisAnn` (track H5, 2026-12-09, continuation of H4,
  `reports-2026-12-09/track-H5.md`; c4fea9af .. 2cf41569).  MAP: `NoPoison` fed only `Pure` in `einv_step`, read only at
  real reads (`%mov` and a jump argument copy `~`; `ArgsOK` asks presence only); `InvA.ok.noNone` carries it to the
  finish; `OptIn` and the optimizer never use it.  FINDING (EXECUTED, `checks/Glue/MonoLeavesPoisAnnCheck.lean`, 34 s):
  the path-insensitive clause "a `~` parameter is unread before redefinition on every block path" is FALSE at H4's
  `nm1` (blocks 31, 32 read the poisoned join parameter 22 under a re-test of the flag `brn 4`) and at all 786 nomms
  where `+sect` threads (three nested-`%6` families, 792 nomms); the path-sensitive certificate `∃ W, PoisAnn c.blocks
  W` (abstract states closed under feasible edges, `%brn` / `%brz` facts carried by jump arguments) holds at all of
  them; the 346 keys, 7,920 `enumDX` nomms and 7 direct calls pass no `~`.  `Glue/Entry.lean`: `PoisAnn`, `EInv` over
  it (track G's file generalized, old statements instances); `entryOK_ofK` takes `PoisAnn` (`poisAnn_of_noPoison`);
  `EntryFacts.noPoison` -> `poisAnn`; one-argument fix in `Glue/SoftContractOpt.lean`.  `MonoEntry` asks `TrimBr`,
  `ReadsIn` (C/M, EXECUTED) and `PoisAnn` at the finish (S, EXECUTED, open where `+sect` threads); `TopKerfA` stays
  false at threading members until `noNone` leaves `BlocksOKA` / `InvA`.  Axioms [propext, Classical.choice, Quot.sound].
- THE OLD `DirFragLabs` WAS FALSE AT HINTED `%6` TESTS; LABELS AT THEIR PLACES (track B17, 2026-12-09, continuation
  of B16, `reports-2026-12-09/track-B17.md`; 9be05ae7 .. 8e1e21f1).  At a `%6` whose test holds a direct call,
  `+past-fork` wraps each branch `[o laz]` in `[o [*sure ~ [o laz]~]]` (Hoon line 5753; the model matches), so `o`
  appears twice: `[6 CALL [0 2] [0 3]]` at `%done` gives labels `[3, 3, 4, 4]`.  EXECUTED (`checks/Glue/BakeDirHot.lean`,
  35 s): 21,486 of 21,549 hot nomms repeat a label, all 21,549 apart without the shells' entries (sure need `none`);
  all 23,439 cold nomms apart, all 84 members cold; the ghost-position clause holds at all 41,376 `shapeOK` runs (it
  breaks only at unreachable pairs).  `rawNaryD_dirFrag` asks `DirFragDone` (no member), `TenShapeG7` (member 12),
  `DirFragLabs` narrowed by `sixCold env nm = true` (nodup, 49 members, tested), and NEW `DirFragHot` (`RawNaryD` on
  `DirFrag ∧ ¬ sixCold`, at no member; route: the `d = true` top accepting "labels apart without shells"), all C.
  COORDINATOR'S DECISION: hinted `%6` tests STAY in `DirFrag` (real code has them; `inFrag` covers all reachable code).
  New `Ska/CompGenPlace.lean`: `PlacedL`, `nodup_of_placed`, `placed_copyLazyL`, `nodup_copyLazyL` (B16's merge block
  proved), `placed_prune`, `placed_splitLoop`, `placed_intoLoopL`, `placed_fromL`.  Axioms [propext, Classical.choice,
  Quot.sound].
- C9n AND O51i STOPPED AT THE WRAP-UP WITH NO COMMIT (reports `reports-2026-12-08/track-C9n.md`, `track-O51i.md`).
  C9n's FINDING (argued from the Hoon and the model, not yet in Lean): no pre at `+soft-new` alone keeps `SoftSt`: on
  the kind-0 call path `+soft-new` sets head = last = plain = `o`, and `SoftEnt.last` asks the block at `o` (the call
  block, hopping to kerf's `out` < `o`) to hop to `o`, so `SoftI` is false between `+soft-new` and `+soft-bond`
  whatever the pre; the `softBond` field (pre True) is false at the product too; `meanBond`'s kind-2 entry needs
  `epil ∉ PL`.  PROPOSED: one combined calculus step (emit, `+soft-new`, `+soft-bond`) behind a trailing `Nw : Bool
  := false` switch (`NewReq Nw c`, `NewOk Nw`, a `tailBond` field carrying `kin ∈ {0,1}`), non-breaking if one
  elaboration point holds (to check in a scratch file first).  O51i: the soft-ask frame designed (`SoftGrow`), not
  started.
- `hmede` A THEOREM; THE ASK GATES CHECKED (track W28t, 2026-12-08, continuation of W28s,
  `reports-2026-12-08/track-W28t.md`; 0fe36e33 .. a7d848c5; wrap-up stop).  W28s's worry was unfounded: a kept `%mean`
  root sits on a pure path of the need (every sibling `none`), so `+mede`'s loop reaches it before any other ask and
  `MW` holds between any two steps.  `Ska/MeanRunAsk.lean`: `MedeP`, `mw_crashInl`, `mw_medeLoop`, `kcsMW_medeGate`,
  `mo_mede`, `MW.root` (`kuStepsGS_DMO` loses `hmede`); `mw_ask`, `mw_softAsk` take the root clause at the current
  state; `mi_drop` loses an unused premise.  EXECUTED (`checks/Ska/RawStRunCheck.lean` ask gates `AskG`,
  `checks/Ska/MeanRunCheck.lean`, 82 s): `hbond`, `hcolT`, `MI.tie` / `SrcOut` after every step of `+mede`'s loop,
  nothing fails on the 396 witness runs and the corpus; `hshutT`'s gated site is never reached.  `kuStepsGS_DMO` asks
  `hintoQ`, `hfromQ`, `hbond`, `hcolT` (EXECUTED), `hshutT` (unreached), `hsoftBond`, `hmeanBond` (open; they need
  "every stack entry label below `bo`", which `DI` does not give).  Axioms [propext, Classical.choice, Quot.sound].
- `DirFragLabs`' JUMP CLAUSE PROVED FOR EVERY NOMM; THE PREMISE NARROWED TO THE LABELS' NODUP (track B16, 2026-12-08,
  continuation of B15, `reports-2026-12-08/track-B16.md`; 468e9e9d .. b5aed0b8).  New `Ska/CompGenJump.lean` (beside
  `RunOKGen`): `BoT` (`Raw.Trip` with `bo` growing; leaves from the `FB` body frames, `BoT.ofFB`), `JumpOver`,
  `runJO_runLC` (every nomm of `runLC`, `%6` and every call kind, no class premise: goal labels below its jump give
  result labels below; key step `boT_copyL`), `jump_not_label_done`; `rawNaryD_dirFrag` uses it.  `DirFragLabs` ends
  in `((entries nex.laz).map Prod.fst).Nodup` (the jump dropped from the list: a theorem now).  EXECUTED
  (`b16/TestNodup.lean`): 36,716 class nomms at `cxEnv` all apart; the relative clause "goal's labels apart => result's
  apart" FAILS 6,144 of 201,696 runs, all at forked goals run by a `%10` whose `v` calls (parking), which `shapeOK` code
  should never make: a proof must use `shapeOK`.  `rawNaryD_dirFrag` asks `DirFragDone` (no member), `TenShapeG7`
  (member 12), `DirFragLabs` (nodup, 49), all C.  Axioms [propext, Classical.choice, Quot.sound].
- THE THREE SOFT CONTRACT FIELDS FROM ONE RECORD OF LEAVES (track S2, 2026-12-08, continuation of S1,
  `reports-2026-12-08/track-S2.md`; 81f825b2 .. c1793eb0; wrap-up stop).  New `Glue/SoftContractOpt.lean` (BESIDE the
  top): `softOpt_contract` (the optimizer step), `softEntry_of`, `softField_of`, `softField_noTr`,
  `softContract_of_leaves`, `softPess_of_leaves`, `softHinted_of_leaves` (each field's text word for word) from
  `SoftOptLeaves`: `raw` (C: no class of `finishLFCS2`), `facts` (OPTFACTS), `br` (`TrimBr`, from the unproved `NoTr`;
  false at 12 hinted straights), `entry` (`EntryOK` at every split).  EXECUTED (`tools/hoon/softrunreach.py`,
  path-sensitive): the bad blocks of all 20 straights where static `ReadsIn` fails are UNREACHABLE (index 332: side 1
  of `brz r82` with `r82 = r42` already 0); static `NoPoison` fails on 25 raw straights (332, 242 in `softContract`'s
  scope; 502, 698, 747, 954 with no soft call, hint op or pessimization), each passing `~` on a feasible path only to
  a parameter nothing reads, which `EntryOK` allows.  Open: PESSCOMP (a renaming simulation of `execEntry`, or a
  gen-level `RawNaryD`), `NoTr`, the `--hint` softrun mode (written, not run).  Axioms [propext, Classical.choice,
  Quot.sound].
- `MidKeeps (RobustKids N)` FALSE WITH COPY DECISIONS TOO; AN EDGE-EXCLUSION CLAUSE EXECUTED (track O50j, 2026-12-08,
  continuation of O50i, `reports-2026-12-08/track-O50j.md`; 9b9bbcb9; stop rule, no proof work).  Aim 1: the 4 JOINED
  misses have no consumer; with a test of the lost register added (476 variants) 22 lost facts have one, 14 dead after
  by the moved COPY kid, 8 NOT (live blocks reached another way): `MidKey` misses 8 times, `MidTestSide`'s decided case
  false there.  COUNTEREXAMPLE (`checks/Ska/KidJoinedGuardWitness.lean`, `#guard`, 1.3 s): `witJG2` (13 blocks;
  `TotInv`, `RubLoop`, the robust form raw and after the other two passes) loses the form at the first
  `+remove-empty-middle` for 3 <= N <= 99: the pass joins both sides of the test at block 32, and the bad block 45
  ends with two kept predecessors, both guarded sides of one COPY kid, which `Guard` (one dominating side) cannot
  name; the model's `+alias` drops 45 before and after (the loop's reads unaffected).  `witJoinedGuard` (18 blocks)
  likewise with two COPY kids.  EXECUTED: the COPY guard as an EDGE exclusion (a third clause of `ExN`) keeps both
  witnesses, changes no verdict on 2,924 witness and 13,415 random maps (its 336 extra edges all dropped by `+alias`),
  and `MidKey` then misses 0 of 5,175 edges; the corpus run is NOT done (stopped at 5 of 73 at the wrap-up).
  COORDINATOR'S DECISION: take the edge-exclusion route (proof route, below the top), corpus run first.
- THE `+sect` RUN FACTS TESTED ON BOTH SIDES; `RunCond` FALSE, `RunCondV` (track U6, 2026-12-08, continuation of U5,
  `reports-2026-12-08/track-U6.md`; 28438e59 .. e9ae6d9d).  EXECUTED (new `checks/Ska/SectCountCheck.lean`, 42 s, the
  calculus' goal stack; 346 unary runs, 897 n-ary runs = registered corpus + 396 `MeanForkCheck` witnesses): unary
  `RunCondAt`, `BodyKeepAt`, `DISectCount` hold (`DISectCond` vacuously: no unary `+sect` threads a definition);
  n-ary `BodyKeepAt`, `DISectCount`, `DISectCond` hold; C4's `RunCond` as a run fact of `runLCS2` is FALSE at 24
  witnesses (index 100: a branch run reads, through a proxy, its own result tree's root, defined by no block yet).
  `RunCondAt` restated over `RunCondV` (also a register of the result tree at a new label nothing reaches), true at
  every sub-run; new `Ska/SectRunCond.lean`: `condSite_of_runsV` (C9m's `condSite_of_runs` its special case: to
  become an instance).  `DISectCount`'s drop half is gone (`DI` carries `RG.drop`); the rest needs the `sect` field
  at the run's measure (calculus).  Axioms [propext, Classical.choice, Quot.sound].
- `NskEndC` AT THE HINTED RUN A THEOREM; `TopKerfA` / `NoPoison` FALSE AT A `%6` NOMM (track H4, 2026-12-08,
  continuation of H3, `reports-2026-12-08/track-H4.md`; ed270aa3 .. afc479dd).  `ks_runLCH` (`runLCH env snd true`
  keeps any frame invariant on every nomm, the `%6` and hint branches, `ks_sect`; `ks_runLCM` its instance);
  `sdwEndC_lch`, `nskEndC_lch` on every nomm: `guardH_of`, `monoEntry_of` lose `hN`.  `KIMidX` over the run and a
  goal-jump predicate (`C R Jx`; old callers `goalJ_true`); new `Ska/RawInvCLKIMidH.lean`: `kimidX_lch` (track D's
  register fact at the hinted no-ring run).  `SDInv`: `front` generalized, new field `recond`.  WITNESS
  (`checks/Glue/MonoLeavesPoisonCheck.lean`, `#guard`): at `[7 [6 [0 2] [6 [0 6] [0 14] [0 15]] [0 7]] [6 [0 2] [0 6]
  [0 7]]]` (no hint, call or ring) `+sect` gives the join a parameter for a proxy one branch made and the other
  branch passes `~` (blocks ending `hop [~ 6] -> 9`): `InvA` and `NoPoison` of the finished straight FAIL.
  Poisoned parameters are by design (SSA), so the route must tolerate them (`MonoEntry`'s `NoPoison`,
  `TopKerfA`); EXECUTED true at all 346 table keys.  Axioms [propext, Classical.choice, Quot.sound].
- `DISoftAt` IS FALSE AS STATED; THE RUN END OVER ANY FAMILY PROJECTING TO `DI` (track C9m, 2026-12-08, continuation
  of C9l, `reports-2026-12-08/track-C9m.md`; 6e0bd581 .. 7073320e).  `not_diSoftAt` (Lean, a hand state: no block,
  `bo = 2`, empty soft map, one bond entry at label 0: `DI`, `LL` hold, `SoftAt` needs labels `>= 1`): so
  `downPar_finishLFCS2_treap` was vacuous until the premise is replaced (an internal lemma: the top unchanged).
  `DIFam` (laws, a projection to `DI`, the start at `gen0`): `di_runEnd`, `runSoftKeyR_of`, `runEndDPV_of` over it,
  old statements at `diFam_DI`.  New `Ska/DownParVSoftSt.lean`: `SoftSt` (`SoftI`; every stack entry `>= 1`, `< bo`,
  no `plain` / `last`), `gFam_softSt`, `gBlind_softSt`, `diFam_soft`, `softAt_of`, the `SoftSt` halves at the neutral
  steps, hop, tail, `+split`, `+into`, `+copy`, drop (`softSt_keepLift`).  BLOCKED, proved: `not_kuStepsIS_softSt`
  (`KUStepsIS.new` accepts any entry, so no bundle of a `SoftI` family exists; `meanBond` likewise; `DFG` too,
  `not_dfSt_softNew`): a pre at `+soft-new` (`NewAt`, `Ska/RawStCall.lean`) and at `meanBond` is next.  No calculus
  statement changed.  Axioms [propext, Classical.choice, Quot.sound].
- `DFG` THROUGH `+into`; `+mede` UNDER ONE PREMISE, FALSE AT 68 OF 2438 (track O51h, 2026-12-08, continuation of
  O51g, `reports-2026-12-08/track-O51h.md`; d0bf2420 .. 80113710).  `Ska/DFEndStep.lean`: `WalkR` (`MergeR` with
  fresh-register writes and reads checked only where first; `MergeR.toWalkR`; O51g's `NodeMR` / `mr_walk*` restated
  over it), `dfGS_into` (premise `hent` at a `%next` top), `dfGS_halves` (`dfGS_split`, `dfGS_into` its instances),
  `dfGS_hopWalk` (copy, split, into, mede), `dfGS_mede` under `medeAt`.  `dfGS_merge` takes `WalkR`, its label
  premise on the output trees.  EXECUTED (`track-o51/h5.lean`): `medeAt` FALSE at 68 of 2438 `+mede` calls (all in
  the registered compiles, none in the 396 witnesses): a soft node whose need does not fit the constant, so
  `+crash-need` adds a request to the soft map, which `dfG_neutral` assumes fixed: a frame that lets it grow is
  next.  Open: `mede`, `kerf`, `lazyShut`, `collapse` (a reachability fact of the walked labels), `hopJoin`, `tail`
  (fields that accept any body), and O51f's list.  Axioms [propext, Classical.choice, Quot.sound].
- THE THREE SOFT CONTRACTS MAPPED (track S1, 2026-12-08, `reports-2026-12-08/track-S1.md`; 610285fb, README Gaps 38,
  no Lean).  `softContract`, `softPess`, `softHinted` do NOT come from `hK`'s classes: `RawNaryD` is stated at
  `finishLFC`, `none` at every soft call and every hint; `finishLFCS2_of_finishLFCR` holds only where the ring model
  answers.  Each needs a raw contract of `finishLFCS2` (soft regions, `+soft-emit`, `+coerce-soft`, the n-ary hint
  cases) plus a class-free optimizer step (`bellContract_of_keeps`: `OptTotal` at OPTFACTS, `OptIn` by `TrimBr`,
  `EntryOK` by `entryOK_ofK`).  EXECUTED by classifying `RawInvRegCheck`'s data: `TrimBr` FAILS at 12 straights
  (soft `%mean`, all `softHinted`), static `ReadsIn` at 20 (19 `softHinted`, index 332 in `softContract`'s scope):
  those two routes are false there.  COORDINATOR'S DECISION: the three fields STAY (no new class on the top); the
  soft raw contract is built beside the top, a field dropped only when proved (a narrowing).
- `MI` / `OS` UNDER ASKS; `MeanTieAsk` AT ONE ASK (track W28s, 2026-12-08, continuation of W28r,
  `reports-2026-12-08/track-W28s.md`; e7f65044 .. a5cbffe6).  `Ska/MeanRun.lean`: `SoftMono` (the soft map grown by
  asks), `MeanSureAt.mono`, `MI.ask` (`MeanTieAsk`'s content at a single ask).  New `Ska/MeanRunAsk.lean`: the walk
  invariant `MW`, the node clause `MQ` (read at the start state as `DI`'s `AskV`), `mw_kernS`, `mo_kerf`,
  `mo_lazyShut`, `mo_collapse`: `kuStepsGS_DMO` loses `hkerf`, `hlazyShut`, `hcollapse` and asks the state facts
  `hbond` (every `%mean` entry bonded; EXECUTED `w28s/BondTest.lean`, 396 witness runs per `snd` and the corpus,
  0 fail), `hshutT`, `hcolT` (no `%mean` / soft entry at the label `+lazy-shut` / `+collapse-lazy-atom` reads; not
  executed), with `hmede`, `hsoftBond`, `hmeanBond` open.  `copyOneSide_grow`, `oneSideIn_grow`, `allOneSide_grow`,
  `NotLive.mono` take `SoftMono` (weaker).  FINDINGS: inside one node's loop `+mede` asks one part and defines the
  others by `imm` after, so `MI.tie` fails between for a `%mean` root in a later part (a pending-part clause is
  needed); `hbond` is an `MI` field if `KUStepsIS.new` gets `c.kin ≠ 2`.  Axioms [propext, Classical.choice,
  Quot.sound].
- MEMBER 7 PROVED; `DirFragDone` AT NO MEMBER; MEMBER 12 BY `TenShapeG7` (track B15, 2026-12-08, continuation of
  B14, `reports-2026-12-08/track-B15.md`; 836f3452 .. df6abd7b).  `runOKGen_park` parks any result, entries and
  forks included (`entries_parkL`: the parked result's entries are the run's, up to order), so `nextGC0_pastL`,
  `runGC0_runPast`, `nextGC0_consPark`, `nextGC0_tenPark` and `ParkHalf`'s hinted kind lose their entry-free
  premises; `NextAnn.halfC` over any `NextAnn`, new `n7c`, `n7x`.  `HalfAnn.n7c` takes a `tenShape` head given the
  named premise `TenShapeG7` (a pure `%10` of `consShape` parts in `NextG7` at every goal; C; needs `+into` at a lazy
  goal, sized over 1,000 lines): the guard is 84 of 84.  `rawNaryD_dirFrag` asks `DirFragDone` (at no member; kept
  for the class beyond), `TenShapeG7` (member 12) and `DirFragLabs` (49 members), all C.  EXECUTED (`BakeDirCheck`,
  new section): the result's jump is above every label at `%done` (84 members, 14,096 small nomms) and as a run fact
  at `%next` goals with entries (19,360 runs), no failure.  Axioms [propext, Classical.choice, Quot.sound].
- `MonoKeep` AT `DI` A THEOREM; THE UNARY `+sect` REDUCED OVER THE RUN KIND (track U5, 2026-12-08, continuation of
  U4, `reports-2026-12-08/track-U5.md`; 476e1704 .. db867faf).  New `Ska/UnaryRunMono.lean`: `Raw.monoKeep_DI`
  (`UnaryDIOpen` loses `mono`).  `runOK_liftS`, `runOKK_runKH` (`runOK_runLCH` lifted into the soft run);
  `sixJoin_of_hist`, `sectFacts_of_hist`, `diSectF_of`, `diSectCond_of`, `DISectCond`, `RunCondAt`, `BodyKeepAt`,
  `DISectCount` take the run kind `Rk` with `hR : RunOKK Rk` (autoParam at the n-ary run; every n-ary statement the
  same term).  FINDING: `ArgNoKey` cannot be a field of the count (jump arguments are usually defined, `+fork-need`'s
  sides pass registers the branch tree still holds: counted twice; a capped term breaks `DAx.emir`; the real
  invariant excludes the keys remembered for `+sect`, which `kurRG` cannot index): it stays `LUEnd.argNoKey`.
  `UnaryDIOpen` asks `DISoftAt` (OPEN, shared), `RunCondAt runKH`, `BodyKeepAt runKH` (OPEN, not executed on unary
  runs), `DISectCount CondCk runKH` (OPEN).  Axioms [propext, Classical.choice, Quot.sound].
- `hK`'S MONO GUARD A THEOREM (track H3, 2026-12-08, continuation of H2, `reports-2026-12-08/track-H3.md`;
  c2146ecc .. 1289a1ed).  The frame `KS` / `KSB` takes the state invariant as a parameter (class `SDInv`; G's frame
  the `SDS` instance); `ks_runLCM` covers `PlainD` with direct calls (`ks_runLC` its instance); `SDWK` (`SDW` +
  `CondBelow`): `sdwk_monoTryLoop`, `ks_monoBlocks`, `sdwEndC_plainD`, `nskEndC_plainD`, **`guardMonoC_plainDM`**
  (no hypothesis; `Glue/SplitDefW.lean`); `classLeaves15_of_end` loses `hG`.  `guardH_of`, `monoEntry_of` ask
  `TopKerfA` only at members with a hint or a `%6` and `NskEndC` only off `PlainD` (the rest by `runLCH_eq`).
  EXECUTED (`checks/Glue/MonoLeavesGuardCheck.lean`, 24 s): `TopKerfA` (an annotation with `InvA` and `FL`) at all
  346 keys (71 hinted, 141 with a `%6`), three witnesses that the check is not vacuous.  `MonoEntry` asks `TopKerfA`
  and `NskEndC` at the hinted run (S, EXECUTED), `TrimBr`, `ReadsIn` (C/M, EXECUTED).  Mechanical `I := SDS` in
  `Glue/GuardNaryPlain.lean`, `Glue/PlainX.lean`.  Axioms [propext, Classical.choice, Quot.sound].
- `hforkK`, `hsectK` THEOREMS; `hent` ONLY AT `%next` TOPS (track C9l, 2026-12-08, continuation of C9k,
  `reports-2026-12-08/track-C9l.md`; a3cf4084 .. 2b6aa847).  New `Ska/TieKeepFork.lean`: `forkL_tie`, `sect_tie`
  (`forkSureO_tie`'s pattern; `TKS` beside `TieGrow`, whose `bind'` needs `FreshNJ` that `+sect`'s block edits
  break); `kuStepsGS_DMO` loses `hforkK`, `hsectK`.  EXECUTED (O51e's runner, `track-c9/c9l/h3.lean`, registered
  corpus and the 396 `MeanForkCheck` witnesses): `hent` holds at 21298/21298 sub-run starts at `%next` tops, FAILS
  at 4/923 `%pick` tops (`%6` on `%pick`: branch 0 runs from the shared pick goal while branch 1's result is on the
  stack), so it is asked only at `%next` tops; it depends on the top element, so it is no family field (not
  plumbed).  `+forl` fused with the `%clq` block and the test goal: `DFOrph` at 63/63.  O51f's dropped-target fact
  is FALSE as stated (180/180 `+bomb`, 30/30 `%1` on `%pick`) while `DFOrph` holds after them: a weaker fact is
  needed.  `DISoftAt` (every `DI` state) is presumably false as stated: the `SoftSt`-beside-`DI` route is sized
  (report 3).  No calculus statement changed.  Axioms [propext, Classical.choice, Quot.sound].
- L1 IS A THEOREM; `LinkedLeft` LOSES `fix` (a NARROWING of the top) (track L8, 2026-12-08, continuation of L7,
  `reports-2026-12-08/track-L8-left.md`; 51d2c513 .. 7bd440d3; integrated on T8's top by the coordinator, e6992588).
  `Glue/LeftModel.lean`: `finalStillT_tab` (L1 at every SCC through the loop from the code table's invariants
  alone): `hans` = `tabAns` (the two steps L7 missed are `Compiler.allocRegs_s2`, `Comp.runLCS2_done_args`;
  `memDoneMS2_some`, `tabMem_pre`; `%must` by `sweepRunTotal_of_cls`), `hso` = `tabSof` (`run1_sure`: the first run of
  `cfgSof` leaves the sweeps' sure needs; `sofAgree_tab`, memo-keyed calls too).  `fixOK_finT : FixOK finT`
  (`FixOK`, the field's text word for word, in `Glue/Linked17.lean`), plugged into `finTabOK_of_left`; the field
  `fix` of `LinkedLeft` dropped (`Glue/Linked17Fin.lean`).  `callee_tab` loses `hL1` and asks only `RefOptFacts`,
  whose source `refOptFacts_of` needs `NaryFacts finT W` (what `hD` is built from, not what it gives): `callee`
  stays.  `doneRun_sureOf` at any environment.  Axioms [propext, Classical.choice, Quot.sound].
- MEMBER 8 CLOSED; `DirFragDone` AT 2 OF 84 (track B14, 2026-12-08, continuation of B13,
  `reports-2026-12-08/track-B14.md`; ee59895e).  The direct call and the `%7` chain at flat goals, the parked one
  included (`nextG7_dirN`, `nextG7_n7`, `nextG7_tailAnn`; `nextGC0_dirN`, `closed0_n7`, `nextGC0_tailAnn` their
  instances); `FrontsS.frontsG`, `FrontS.toSG`, `RunG7`; `parkHalf` over `p`'s kind (pure or hinted); `NextAnn.halfC`.
  Statements: `RunOKLS.toGen` takes the fronts at the goal's labels (old form `frontsG_nil`); `callLBN_run` and the
  generated `callLBN_runF` drop an unused premise (one patch to `tools/gen/loksm.py`); `runOKGen_consG0`'s `Hps` is
  `RunG7`; `entries_dirN_any`, `entries_tailCalls` at lazy goals.  `rawNaryD_dirFrag` asks `DirFragDone` (members 7,
  12; C) and `DirFragLabs` (49; C).  TESTED: member 7's nomm side at 83 of 84 with three more `NextAnn` cases, its
  block `+past` of a result with entries; at all 49 `DirFragLabs` members the jump is above every entry label.
  Axioms [propext, Classical.choice, Quot.sound].
- `DFG` THROUGH `+copy`, `+copy-all`, `+split`; A LAZY'S LABELS NEVER REPEAT (track O51g, 2026-12-08, continuation
  of O51f, `reports-2026-12-08/track-O51g.md`; 1afc9aff .. 67b7f55b).  EXECUTED (`scratch-2026-12-07/track-o51/g0.lean`):
  no fork or bond list of a node repeats a label, `first` and `second`, at 0 of 6,986 `+copy` calls (501 registered
  compiles, 396 `MeanForkCheck` witnesses); it is already a theorem (`LabUniq`, `labSteps`, given to `hcopy` /
  `hcopyAll` as `LL`).  `Ska/DFEndStep.lean`: `dfGS_copy`, `dfGS_copyAll`, `dfGS_split` (`DFG`, `DFSide`, the new
  target an entry; premise `dfG_hop`'s `hent` only); shared `dfGS_merge` (a `MergeR` walk keeps `DFG` and `DFSide`
  through `dfG_neutral`), `mr_walkLoop` (`Walk2` walks of `NodeMR` nodes are `MergeR`), `dfSide_walk`, `dfSide_hop`,
  `hopV`, `gEntry_of_jmpBelow`, `gEntry_hopPrep`.  `DFNeu.frontDef` asks `unproxy g'.cond d = d` (weaker).  Open:
  `into` (`intoLoop` writes a fresh intermediate register read later: `MergeR` too strong), `mede`, `kerf`, and
  O51f's list.  Axioms [propext, Classical.choice, Quot.sound].
- `hK`'S MONO GUARD ON ONE LEAF; `KeyUndefC` A THEOREM (track H2, 2026-12-08, continuation of H1,
  `reports-2026-12-08/track-H2.md`; 6549a4c6 .. 81dc3f1e).  `StraightA`, `ProxEnd`, `KeyUndefC`, `NskEndC`,
  `straightA_of`, `proxEndC_of` take the run `R` and the class `C` (old statements their instances at `runLCM env true
  ~`, `NoSixC`); new `TopKerfA`, `guard_finishLUR`, `straightA_keys`, `topKerfA_lcm`.  New `Glue/MonoLeavesGuard.lean`:
  `keyUndefC_plainD` (D's `kdm_topU`), `keyUndefC_lch` (U2's `cnt_luFin`), `guardMonoC_plainDM`, `nskEndC_plainD`
  (from G's `SDWEndC`), `guardH_of`, `monoEntry_of`.  `ClassLeaves15.guard` asked on `PlainDM` in place of `NoSixM`
  (narrower; the only class it is read at).  EXECUTED (`checks/Glue/MonoLeavesGuardCheck.lean`, 4.2 s; 7 direct calls,
  7,920 `enumDX` nomms, 346 keys): `SDW`, no key split, no key defined, no `~` jump argument, everywhere.  Open:
  `NskEndC` on `PlainD` (S, EXECUTED), `TopKerfA` at the hinted run (S), `ReadsIn` / `TrimBr` there (EXECUTED by H1).
  Axioms [propext, Classical.choice, Quot.sound].
- `Src` NEEDS NO NEW FORM; THE PLAIN `mid_src` FAILS ONLY IN THE JOINED SHAPE (track O50i, 2026-12-07, continuation
  of O50h, `reports-2026-12-07/track-O50i.md`; b01bf6a6 .. 423f48ce).  At `RobustKids`' meet mode (`one = true`)
  O50h's meet gap is already `Src.behind` at the join after the pass; an edge-knowledge form at a meet of two or more
  would be unsound for `+alias` (`nock-compilation.hoon` 8471-8503 refines a test side only at a block with one listed
  predecessor).  EXECUTED (`scratch-2026-12-07/track-o50i/S.lean`): 4 misses of 21,045 facts on the witnesses, 0 of
  14,956 on random maps, 0 of 10,028 on the corpus; all 4 JOINED (a relay on a test's other side killed by a COPY
  kid guarded there, then both sides joined: the fact is really lost, `+alias` too, and nothing needed it).  New
  `Ska/OptKidMidSrc.lean`: `mid_behind` (JOINED its third alternative), `mid_behind_meet`, `mid_mov`,
  `mid_meet_direct`, `joined_side`.  Open: the guard transport (the COPY guard holds again below the joined test),
  bypassed dominators, `Src.copy`, the rank induction.  Axioms [propext, Classical.choice, Quot.sound].
- W28 LINE INTEGRATED; `OS` CARRIES `OneSideIn` (track W28r, 2026-12-07, continuation of W28q,
  `reports-2026-12-07/track-W28r.md`; f869f47b .. fc668a9b).  Aim 0: merged c90b0ae2 and C9k (4458d467), no
  conflict; `kuStepsGS_DMO` at C9i's goal-aware `Ck` and C9j's `{Hr}`, `sect` at the new field; `hforkSureK`
  replaced by C9k's `forkSureO_tie`; `hcollapse`'s pre `LL`.  Aim 1: `OS` is `AllOneSide` (`OneSideIn` within each
  tree), every `OS` step re-proved; `hsplitW`, `hleapW` dropped.  `+copy`'s merge has a positional trace (`JTrace`,
  `trace_copyLazyL`): `oneSideIn_copy`; `joins_copyLazyL` asks `LabUniq` of both trees (NEEDED: duplicate sibling
  labels break the within-tree clause; the `copy` step's `LL` pre gives it); wraps and `+past-fork` positional
  (`Ins`, `WrapKeep`, `pastFork_ins`); `oneSideIn_fromL`, `mo_joinTop`.  Open: `hintoQ`, `hfromQ` (EXECUTED),
  `hforkK`, `hsectK`, the six soft steps, `MeanTieAsk`, the finish.  Axioms [propext, Classical.choice, Quot.sound].
- `OS`'s `split` AND `leap`; THE WITHIN-TREE CLAUSE EXECUTED (track W28q, 2026-12-07, continuation of W28p,
  `reports-2026-12-07/track-W28q.md`; 46992393 .. 1edd0a0b).  EXECUTED (scratch `OSRun8L.lean`, `OSRun8G.lean`): over
  the entries of all trees of the stack, before and after every sub-run, at every `+copy` / `+copy-all` and every
  `+leap` input: 0 failures at 396 x 2 witness runs and 483 compiles (even "at most one entry of any kind at a live
  key"; 320 of the 396 runs have a non-quiet entry at a live key); `hintoQ`, `hfromQ` executed by gates at every `%10`
  and every `%0` from axis 2: 0 failures.  `os_split`, `os_leap` from ONE fact of the goal's tree `OneSideIn`.
  `WTrace` (a cut of a tree) in `RunTreeFrame.lean`: `trace_walkLoop`, `trace_lazyLeap`, the old `allE_walk*` /
  `allE_lazyLeap*` its instances; `copyOneSide_cut`.  `full17_linked` byte-identical.
- `MI` / `OS`: `tail`, `hopJoin` THEOREMS; `fork`, `forkSure`, `sect` TO STATE FACTS (track W28p, 2026-12-07,
  continuation of W28o, `reports-2026-12-07/track-W28p.md`; be68f4aa .. 66c50a0a).  New `Ska/MeanRunStep.lean`:
  `mo_tail`, `mo_hopJoin` (no premise); `into` asks `hintoQ` (W28m's `IntoQuiet`), `leaf` asks `hfromQ` (one fact of
  the goal's tree each); `fork`, `forkSure`, `sect` ask only `TieKeep` of the state step (`hforkK`, `hforkSureK`,
  `hsectK`; the `NC` facts C9k adds).  FINDING: `OS` at `+fork` needs no one-sidedness (every kid entry is at a fresh
  label).  Generalized: `NotLive`, `MI.frame`, `copyOneSide_append` / `_replace`, `allE_fromL` (C10's `tw_fromL` and
  siblings its instances), `os_tail` an instance of `os_freshTop`.  `full17_linked` byte-identical.
- THE CROSS-TREE FAMILY `OS` HOLDS; `hCopy` A THEOREM (track W28o, 2026-12-07, continuation of W28n,
  `reports-2026-12-07/track-W28o.md`; a35a93bc .. bb24102b).  EXECUTED (scratch stack-aware runner): `OS` over the
  whole stack before and after every sub-run and at every `+copy` / `+copy-all`: 0 failures at 396 witness runs and
  483 compiles (208 runs fail without the root guard).  `OS` covers all trees of the stack at once (per element,
  `+sect` and `join` cannot be proved), and the product is `DMO = AndI DI (AndI MI OS)` (`MI`'s copy reads `OS`,
  `OS`'s steps read `MI`'s `LabLt`, `klt`; `keepI_then`).  New `Ska/MeanRunOS.lean`: `gFam_OS`, `os_blind`,
  `mo_same`, `os_hCopy` (W28n's `hCopy` a theorem), eleven `OS` steps; `kuStepsGS_DMO` replaces `kuStepsGS_DIMI`.
  `full17_linked` byte-identical.
- THE GENERIC PRODUCT OF TWO FAMILIES; `DI ∧ MI`; `copy` FROM ONE PREMISE (track W28n, 2026-12-07, continuation of
  W28m, `reports-2026-12-07/track-W28n.md`; to d9c327d7).  New `Ska/RunFamProd.lean`: `gFam_and` (laws by
  conjunction), `keepI_and` (a field of the product from a field of each; the second may read the first).  New
  `Ska/MeanRunProd.lean`: `gFam_DIMI`, `kuStepsGS_DIMI`; `hsplit` closed (`mi_split` at `D.rg.drop`).  New
  `Ska/MeanRunCopy.lean`: the join law, `mi_copy`, `mi_copyAll` from ONE premise `hCopy` (`CopyOneSide`); the
  merge of `+copy` once per label (`joins_copyLazyL`, `allE_joins`, `RunTreeFrame.lean`).  `SureRoot` weakened to
  "no need or root at a pure path, no looks" (a join of two bunt sides is not bunt; matches the 8192 check).
  FINDING: neither `CopyOneSide` nor `IntoQuiet` follows from `DI ∧ MI` (no clause relates two trees of one stack
  element).  Decision (coordinator): a third family `OS` (W28o, execute first).  `full17_linked` byte-identical.
- U LINE INTEGRATED; `DownPar` PLUGGED; THE RUN KIND `SixRunK` (track U4, 2026-12-08, continuation of U3,
  `reports-2026-12-07/track-U4.md`; ec378c1a .. 21937a46).  Aim 0: merged c90b0ae2 and C9k (4458d467) without
  conflicts.  FINDING: C9j/C9k's `+sect` premises read the `%6` branch's run as a `runLCS2` run (`SixHist` at
  `Hr = True`); the unary branch runs are `runLCH` lifted.  CALCULUS: `SixHist`, `SixRuns`, `KUStepsGS`,
  `kuStepsGS_of`, `DISect`, `DISectF`, `diSect_of` take a run kind `Rk : SixRunK S Map := runLCS2` (every n-ary
  statement the same term); the unary instance is `runKH`; with the cond ghost `CondCk` the old `DIRst` and `hck`
  are theorems.  `kur_ofSimS` has U3's invariants (`kurT_ofSimS` gone); `AskGrow` -> `AskGrowV`; U3's patch
  applied.  `UnaryEnd` asks per data `ArgNoKey`, `NoDefLive` (OPEN, EXECUTED), the kids and `RubLoop` (EXECUTED);
  `unaryFacts_of` asks `MidKeeps` and `UnaryDIOpen` (`DISectF CondCk runKH`: OPEN; `MonoKeep` at `DI`: EXECUTED).
  Axioms [propext, Classical.choice, Quot.sound].
- `kur_runH` OVER A FAMILY'S GOAL STACK; `DownPar` OF THE WHOLE-SUBJECT STATE FROM `DI` (track U3, 2026-12-07,
  continuation of U2, `reports-2026-12-07/track-U3.md`; 94b8ad75 .. f6f062fe, landed with U4).  `MonoKeep` EXECUTED
  (`checks/Ska/UnaryEndCheck.lean`, 346 runs); `Ska/UnaryRunDI.lean`: `kuStepsGS_DI`, `di_luFin`, `UnaryDIOpen`,
  `downPar_luFin` (`DownPar` modulo `UnaryDIOpen`: the `+sect` facts and `MonoKeep` at `DI`).
  Axioms [propext, Classical.choice, Quot.sound].
- THE SHAPE EQUATION FOR EVERY NOMM; L1 ASKS TWO PREMISES (track L7, 2026-12-07, continuation of L6,
  `reports-2026-12-07/track-L7-left.md`; d6ca655b .. 72304766).  EXECUTED first (`checks/Glue/LeftModelShapeCheck.lean`,
  2.5 s): `runLCS2` against `runShape` on 631 nomms, the same collapse at every one (48 memo-keyed calls, 25 kept
  static, 33 kept dynamic hints; neither corpus had executed these).  PROVED: `sim_run` takes the kept hints and the
  memo-keyed direct call (`memo_call`, `keyBlock_up`), so `simFrag_true` (every nomm in the fragment);
  `collapseAgree_frag`, `compRealS2_shape_frag`, `finalStillT_frag` lose `hf` / `hfr`.  L1 (`finalStillT_frag`) asks
  `hso` (M, `SofAgreeAt` at the sweeps' views; EXECUTED at both corpora's final views) and `hans` (T, both compiles
  answer; pieces exist, `needOrdAllocRegs` on the collapse and `th.args = []` lack a lemma).  `runPre_of_env`,
  `envOn_finT` shared under `doneRun_pre` / `refRun_pre` and `tabOf_fix` / `envOn_envD`.  Guards `CollapseCheck`,
  `CollapseRegCheck`: counts updated (every key now in the fragment).  Axioms [propext, Classical.choice, Quot.sound].
- RUNAGREE, SOFTANS, `RefOptFacts`: L1 IS THE ONE MODEL FACT UNDER `fix` AND `callee` (track L6, 2026-12-07,
  continuation of L5, `reports-2026-12-07/track-L6-left.md`; 0362b06f .. d6557a52).  `Glue/LeftModel.lean`:
  `runAgree_tab` (under L1 at `c`, the reference's run at `envD` and the table's at `envFinT` give the same `NextL`),
  `softAns_tab` (SOFTANS under L1: `refCol_ordT`, `doneRun_col`, `tabPes_kept`), `tabNeed_key`, `refOptFacts_of`
  (`RefOptFacts` from `hD`'s `NaryFacts finT W` at a `W` state); `callee_tab` at `jets-hot = ~` asks L1 at the keys `b`
  reaches and a `UnaryRun` state with the field's `long`, `jets`.  `EvNeed` records the join with the previous entry;
  `tabNn_ord` split out.  Two mirrors to fold (L7): `refRun_pre` / `doneRun_pre`, `envOn_envD` / `tabOf_fix`.
  `full17_linked` byte-identical.
- `DFG`: `simpleNext`, `softBond`, THE `%0` LEAF'S `+from`; SHARED `dfG_emitTop` (track O51f, 2026-12-07,
  continuation of O51e, `reports-2026-12-07/track-O51f.md`; 8d88b7e9 .. 9be477ba).  `Ska/DFEndStep.lean`:
  `dfG_emitTop` (a fresh block the new top targets; `dfG_hop` its instance), `dfSide_emitTop`, `dfG_neutral` over a
  new stack (ops put in front of blocks; `DFNeu` gets `V'`, `liveK_neu_fwd` a wider premise, old forms instances);
  `dfG_simpleNext` (premises `DFSide`, `hent`, `ElOK`, `hss` at `%done`), `dfG_softBond` (vacuous by `DFSt.ent`),
  `dfG_fromL` (premise-free).  FINDINGS (arguments, not executed): `forl` is FALSE as a stack-keeping field (the
  `%none` case of `+collapse-lazy-atom` reads the fresh `r` at the target before `+forl`'s join makes it a
  parameter): the calculus should fuse it with the `%clq` block and the test goal; `leaf` (`+bomb`, `%1` at `%pick`)
  needs a dropped-target run fact; `copy` needs a lazy's fork labels distinct (`mergeForks`).  Open: copy, copyAll,
  split, into, tail, leaf, hopJoin, forl, fork, forkSure, sect, kerf, collapse, lazyShut, mede, meanBond, rst,
  `sameS`.  Axioms [propext, Classical.choice, Quot.sound].
- `hK`'S MONO LEAVES AT `FM15` (track H1, 2026-12-07, `reports-2026-12-07/track-H1.md`; 49fc7c87 .. 3ac22d56).
  New `Glue/MonoLeaves.lean`: `classLeaves15_of_end` gives `ClassLeavesH` at `FM15` / `FN15` from `UnaryEnd
  (ClassUD (FM15 ..))` (T, the premise `hD` asks through `UnaryFacts`, at the class), the global `MidKeeps` (T,
  the O50 line), `MonoEntry` (C/M, NEW: `TrimBr`, `ReadsIn`, `NoPoison`, `CelAnn` of each whole-subject straight;
  EXECUTED `checks/Glue/MonoLeavesCheck.lean`, nothing fails), the guard (`StraightA`) and the n-ary
  `totalPlainN` (the B line).  Theorems now: `totalPlainM`, `totalPlainDM`, `hint.total`, `frag0.total`
  (`optTotal_of_inv` through `optTotal_finishLUCH` with `unaryFacts_of` at the class), `optIn`, `entry`
  (`entryOK_ofK`), the rings (`finishLUCH_noRing_of`).  `PlainCallsDM` (`Glue/Assemble15.lean`) asks a no-ring
  environment (`NoRingM`): free for the top (`inFragOnH_noRing`).  Axioms [propext, Classical.choice, Quot.sound].
- `ParkHalf` PROVED (track B13, 2026-12-07, continuation of B12, `reports-2026-12-07/track-B13.md`; 3af81893 ..
  18a83c0f).  `Glue.parkHalf`: the parts' runs read off by `consGAt_of_run` (at `Or.inr`) and the new
  `Comp.consGAt_of_ten` (the `%10` twin); `Comp.consGAt_park` builds the parked `ConsGAt true` for both;
  `closed0_n10`, `nextGC0_tenPark` through `consGAt_of_ten`; `nextGC0_nextAnn`, `doneGS_halfAnn` and
  `rawNaryD_dirFrag` lose `HP`.  `rawNaryD_dirFrag` asks `DirFragDone` (members 7, 8, 12; C) and `DirFragLabs`
  (49 members; C).  TESTED (`#eval`): member 8 enters `HalfAnn` by a new `NextAnn` case (82 of 84); its first
  missing piece is a direct call at a parked goal with an entry (`RunOKLS.toGen` asks entry-free goals); member 7
  also `+past` of a result with entries; member 12 a pure `%10` at a goal with entries.  Nothing found false.
  Axioms [propext, Classical.choice, Quot.sound].
- C9j INTEGRATED; `DISectCond` FROM NAMED RUN FACTS (track C9k, 2026-12-07, continuation of C9j,
  `reports-2026-12-07/track-C9k.md`; b4d8a894 .. 4458d467).  Aim 0: the user's head merged into C9j's branch; C9j's
  `kurs_sixNext` had asked every consumer `SixRuns` (U2's whole-subject run cannot give it): `KUStepsGS` gets a last
  parameter `Hr : Prop := False`, the `sect` field's pre is `Hr → SixHist`, `kuStepsGS_of` at `True`, `kurs_sixNext`
  takes `Hr → SixRuns` as a trailing autoParam: U2's `UnaryRun` builds with only `kgId`'s `sect` line dropped.
  `diSectCond_of`: `DISectCond` from `DISoftAt` and three named premises (`RunCondAt`, `BodyKeepAt` EXECUTED;
  `DISectCount` OPEN, the `defD` count); `downPar_finishLFCS2_treap` asks those.  `forkSureO_tie` (W28p's
  `hforkSureK`); `kur_ofSimS` at `kurT_ofSimS`'s general statement (U's copy to drop).  `DISoftAt` waits for W28's
  `RunFamProd` on the base.  `full17_linked` byte-identical.
- `+sect`'S RUN FACTS FROM THE `%6` BRANCH'S RUN (track C9j, 2026-12-07, continuation of C9i,
  `reports-2026-12-07/track-C9j.md`; 398321ec .. 4ab4306e, landed with C9k).  `rg_sixBranches` / `rg_sixFork` /
  `rg_sixSimple` also give `SixJoin` (`Ska/RawStSix.lean`); CALCULUS: the `sect` field moved to `KUStepsGS` and reads
  the branch's start, the invariant there and the branch's run (`SixHist`); `kur_pinI`, `kur_ride`, `kur_preIA`,
  `kur_resetA`; `sectFacts_of_hist` proves clauses (a), (c)-(f) of `SectFacts`; `downPar_finishLFCS2_treap` asks
  `DISoftAt` (OPEN) and `DISectCond` (clause (b); made a theorem from named run facts by C9k) in place of C9i's
  `DISectF CondCk`.  Axioms [propext, Classical.choice, Quot.sound].
- `DFG`'s HOP PREMISE EXECUTED; SEVEN TREE STEPS (track O51e, 2026-12-07, continuation of O51d,
  `reports-2026-12-07/track-O51e.md`; f214cf75 .. 0ff8b6e0).  EXECUTED (scratch `h1.lean`, `h2.lean` on O51c's runner):
  the top's target is an entry at 1348 / 1348 hops and 21298 / 21298 sub-run starts with a `%next` goal; but "every
  element's target is an entry" fails at 15936 element occurrences (the pending `+fork` element, `%pick` elements,
  kid results) and `GFam.perm` reorders the stack, so it stays the premise `hent` (asked of C9k as a pre of the
  tree-step fields).  `dfG_hop` over any new forest with the same registers per label (O51d's `hown` derived);
  `dfG_hopTag`, `dfG_lazyBound`, `dfG_pastIf`, `dfG_past` (with `DFSide`, `hent`); `dfG_pastFork`, `dfG_leap` (both
  ways, `tw_leap_back`).  `full17_linked` byte-identical.
- `DFG` THROUGH NEUTRAL STEPS, THE HOP AND THE DROP (track O51d, 2026-12-07, continuation of O51c,
  `reports-2026-12-07/track-O51d.md`; fdbf189e .. 33643061).  New `Ska/DFEndStep.lean`: `dfG_neutral` (`DFG` survives a
  neutral step from `DFNeu`, O51c's (N1)-(N5), and `DFSide`, state facts mostly from `DI` by `dfSide_of_DI`; three
  open: soft labels below `bo`, virtual block registers below `re`, `cond` originals below `re`); `liveK_neu_fwd` /
  `_back` (liveness across ops put in front, both ways), `keysTo_grow`, `SoftSese.grow`; `dfG_hop` (with an open,
  unexecuted premise: the top's target an entry no other element targets); `dfG_drop`.  FINDING: `sameS.new` is FALSE
  at `DFG` (`not_dfSt_softNew`: right after `+soft-new` alone the head equals `last`): the call path's `+soft-new`
  and `+soft-bond` must be one step (as `meanBondS`); asked of C9k with (N1)-(N5) on `NC` and the hop body
  restriction.  `full17_linked` byte-identical.
- `MidKey`'s LEVEL STEP FROM THREE STATED CASES (track O50h, 2026-12-07, continuation of O50g,
  `reports-2026-12-07/track-O50h.md`; d36544f1 .. 8428e212).  New `Ska/OptKidMidStep.lean`: `Opt.midKey_ExU_open`
  (the key step over both unions from three open cases per level: (a) the kid transport at a DIRECT / COPY kid,
  (b) at a bypassable kid, (c) `MidTestSide`); the hop blocks (`kidAt_hop_back`, `chain_kept`); every other way a
  lift's first step can fail ruled out (`kidAt_edge_back`); an unreached block has an ORPHAN above it
  (`exU_of_noKept`); `OnlyPred` and an ORPHAN carry over the pass (`mid_lastEdge`, `mid_onlyPred`, `mid_orphan`,
  `mid_kid_orphan`).  FINDING: `mid_src`'s `meet` case has a real gap (a kept predecessor's knowledge on its own
  test's edge into the join; `Src` has no form for it): `Src` is refined (O50i, executed first).
  `full17_linked` byte-identical.
- `ParkHalf`'s STRUCTURAL HALF (track B12, 2026-12-07, continuation of B11, `reports-2026-12-07/track-B12.md`;
  053e428a .. 7f1a7d98).  `ConsHow`, `consJq`, `ConsGAt` take a flag `pk` for the parked half (`[bunt ~ [g0.bo+1 hs]]`
  behind the tagged `[hop g0.bo]`); `HalfOK.er` allows the goal's sure registers at a non-goal label; every structural
  lemma at either `pk` (the cons's frame, `halvesApart_split`; shared facts in `consHow_*`); `consSemPre_of` at the
  parked half; `runOKGen_consG0` with `Hps` and B11's `consFill_park`; `consGAt_of_run` for a hinted second part;
  `lazyBound_tagCS` moved to `CompSixNxTag`.  All in place, old statements their instances.  `ParkHalf` itself: the
  assembly left (B13).  `full17_linked` byte-identical.
- `ParkHalf`'s SEMANTIC HALF (track B11, 2026-12-07, continuation of B10, `reports-2026-12-07/track-B11.md`;
  49ff2b7b .. b928708d).  Generalized in place (every caller the old instance): `cs_goal_cons` lets the split read
  a half `Hs` other than `p`'s goal (where `p`'s value does not fit it, the code crashes at the parking block after
  `q` ran, which is what `+mink` gives); `ConsSemPre` over the split's half `hs` (`sH`, `hks`, `viewP`; `agP` from
  `viewP`); `ConsFill` (the step from `q`'s jump to the split's block) taken by `semG_consG`, `semGW_consG`,
  `semCoreG_consG` (`consFill_refl` with no parking); `consFill_entA`, `consFill_park` (`EntView`, `AgreeGA.view`,
  `entA_front_view` factored out of `agreeGA_seven`).  `ParkHalf` itself still asked (its structural half).
  `full17_linked` byte-identical.
- THE TOP AT `F := finT`; `LinkedLeft` LOSES THREE MODEL FIELDS (track T8, 2026-12-07, the USER's decision ("fine i
  guess"), `reports-2026-12-07/track-T8.md`; 55784437 .. ead18d1b).  NEW TOP (`Glue/Linked17Fin.lean`, moved there
  because `Glue/LeftModel.lean` imports `Linked17`): `Glue.full17_linked {FM FN} (hD : DireParts ArP) (hO : OptRing
  ArP) (hK : ClassLeavesH CSet libP FM FN) (hL : LinkedLeft FM FN) : Ska.Full`: no `F` parameter.  `LinkedLeft`
  dropped `oneF`, `loop.envIs`, `loop.fdata` (theorems at `finT`: `finRest_finT`, `restAll_finT` from
  `oneFData_finT`, `loopEnvIs_pill`, `fdata_finT_pill`); `rest` is `RestAll (fun st _ => SofChoice st) (UnaryRun
  ArP)`, `finRest` asks `∃ sof, SofChoice st COLE sof`, `fix` at `finT`; `inFrag`, `callee` and the three contracts
  word for word.  `RestAll` takes its record as a parameter (the lemmas keep `RestAll (FinRest F) W` at any `F`).
  Axioms [propext, Classical.choice, Quot.sound].
- NEEDNEW A THEOREM; `callee` TO SOFTANS AND `RefOptFacts` (track L5, 2026-12-07, continuation of L4,
  `reports-2026-12-07/track-L5-left.md`; 2b36abd0 .. d5fbe030).  `needNew_tab` (`Glue/LeftModel.lean`): at any code
  table with `CodeClosed`, `InfoCalls`, `TrapCalls`, `FlagsLoob`, `CodeAna`, `NoAx0` of its entries, the reference's
  need at a non-pessimized bell is the table's (`refS_need`, `tabNeed_nn`, `tabEv`, `needNew_of`: `ordT` is the
  shape of the same run); no L1 needed.  `tabDone_sureOf`.  `callee_tab`: `callee` from SOFTANS (totality,
  executed; REFANS by `refS_some_of_softR`) and `RefOptFacts` (the four `NaryFacts` facts at the reference's finish;
  OPTTOT by `optTotal_refS`).  `EvNeed` generalized (configuration and entry invariant).  `full17_linked`
  byte-identical.
- `DFRunEnd`'s END FACTS FROM `DFG` ALONE (track O51c, 2026-12-07, continuation of O51b,
  `reports-2026-12-07/track-O51c.md`; c65d9edd .. 4bc1bd10).  `DFOrph` restated in an AUGMENTED raw form (a
  pseudo-definition of every proxy key after each definition of its original: `augBlob`, `keysTo`; at every
  entry, each live register's original is an orphan of no stack tree, or the register is a key also live at a
  non-entry target the entry reaches: a pending `+sect`'s join).  `liveK_aug`, `dfOrphan_aug`: `horig` and `[38]`
  GONE; `dfCoEnd_of_DFG` gives `DFCoEnd` from `DFG` at the answer and `DownRk` alone.  EXECUTED (scratch
  stack-aware runner): without the pending-join alternative the form fails at 11 of 501 and 24 of 396, with it at
  none; `DFOrph` before and after `split`, `into`, `past`, `copy`, `simpleNext`, `pastIf`, `lazyBound`, `copyAll`,
  `leap`: 0 failures (163 with the alternative removed).  The neutral steps need the `NC` facts (N1)-(N5) of its
  report 7.2 (C9k).  `full17_linked` byte-identical.
- THE `Kid*` GUARDS TRIMMED; THE WORLD FORM OF THE KEY STEP EXECUTED (track O50g, 2026-12-07, continuation of O50f,
  `reports-2026-12-07/track-O50g.md`; 8d19f401 .. 0e8d042c).  The 8 slow `Kid*` guard files 2,245 s -> 141 s (each
  alone; the slowest KidGateCheck 53 s); the full sweeps in `tools/sweeps/Kid*.lean`, re-run once, 16 of 16
  `same`; four check definitions take the list of straights (default `data`).  EXECUTED (scratch `W.lean`): the
  world form of the middle pass's key step, 0 misses (hand variants: 2,448 steps, 3,819 worlds, 5,979 after-edges,
  8 not excluded after, all with a kid at their target; corpus: 73 steps, 1,797 worlds, 5,202 edges, all
  excluded): the LIMIT not hit.  PROVED: `Opt.midKey_zero` (level 0), `Opt.midKey_union` (the key step at every
  level gives it over the union).  OPEN: the step from level k to k+1, mutual with the kid transport.
  `full17_linked` byte-identical.
- `loop.fdata` A THEOREM AT `finT`; `callee` TO THREE LEAVES (track L4, 2026-12-07, continuation of L3,
  `reports-2026-12-07/track-L4-left.md`; 4acd00aa .. eec76c9b).  VIEWS is `envFinT_gate`, PES is `tabPes_gate` (on
  `tabSt_gate` and generic final-pass frame lemmas); `doneRun_sureOf` (`+sure-of` of the `%done` run's root
  answers, from `runLCS2_ret`'s `Post`); `fdata_finT_pill`: `loop.fdata` a THEOREM wherever `FinRest` is asked.
  `callee_of` reduces `callee` to REFANS (totality), OPTTOT (the reference's straight in `OptTotal`; on that class
  `+optimize` keeps the need: `optimizeP_need`), NEEDNEW (model fact: the reference's need is the table's where the
  final pass does not pessimize); the pessimized case proved (`tabNeed_of_pes`).  `tabSrc_scc` gained two
  conjuncts.  At `finT`, three of `LinkedLeft`'s five model fields are theorems (`oneF`, `loop.envIs`,
  `loop.fdata`); dropping them needs the top specialized to `F := finT` (asked of the user).  `full17_linked`
  byte-identical.
- `LinkedLeft` WAS UNSATISFIABLE ON REAL TABLES; `fix` AND `loop.fdata` NARROWED (track L3, 2026-12-07, continuation
  of L2, `reports-2026-12-07/track-L3-left.md`; e1f95e46 .. 5eb43b27; the coordinator's call under the user's
  narrowing rule).  WITNESS (`checks/Glue/LeftModelSofCheck.lean`, 4 s): on the 73 tables of `TabModelCheck`, at
  106 of the 113 loop members with a no-key direct call, 376 witnesses where the gate's unmasked `sof` test and
  the table's masked one differ at a made-form calling a key the member does not reach (first: `dec`, member 2,
  `[%2 [0 1] [1 0] [~ w ~]]`, `&` against `|`, because `+hinted` reads the purity of `w`).  So the old `fix` with
  `sofIs` and `loop.fdata` failed on real tables: the top could not have been discharged.  RESTATED with the new
  `Comp.FinOn env env' nm b pes` (`EnvOn` with `sof` set aside, `SofOn` at the arguments the run reads, the ring
  at `b` when `pes` is set): `fix` (and `FinTabOK.fix`), and `loop.fdata` through `FDataOK` / `LoopOwn.fdata`; both
  WEAKER; no other statement of the top changed; `full17_linked` builds green.  Generalized: `finishLFCS2_congr`
  over `runLCS2_congr_sof`'s hypotheses, `EnvOn.sofSelf` over the test, `finOn_view` (`doneAgree` its instance),
  `dFix_of_fix` into `Instance17` (`dFix_DOf` its instance).  `loop.fdata` at `finT` is `fdata_finT_of` from VIEWS
  and PES.
- `DirFragDone` AT 81 OF 84 MEMBERS GIVEN ONE CLASS LEMMA `ParkHalf` (track B10, 2026-12-07, continuation of B9,
  `reports-2026-12-07/track-B10.md`; ae213a0a .. 6186cef7).  `runLC_consG_apart`, `runLC_ten_apart` no longer ask
  the hinted part to be pure (the old statements their pure instances); `pastL_pure_eq`.  `HalfAt`, `ParkHalf`
  (C, new: a cons or `%10` whose hinted part parks the other part's half is in `NextGC0`, the hinted part in
  `NextGC0`, the other of `consShape`), `NextAnn` / `nextGC0_nextAnn`, `HalfAnn` / `doneGS_halfAnn`,
  `ConsPark.nextGC0`: `DirFragDone` asked only at members 7, 8, 12.  EXECUTED (`BakeDirCheck`, "The parked half"):
  at all 15 sites the parking block follows the split's or `+into`'s block.  `full17_linked` byte-identical.
- THE CONS MACHINERY OVER THE PARTS' RUNS; MEMBER 11 (track B9, 2026-12-07, continuation of B8,
  `reports-2026-12-07/track-B9.md`; 3dabef9e .. c05315cb).  Generalized in place (old statements their instances):
  `ConsGAt` over the parts' runs (`runp`, `runq`; `runPast` = the second part then `+past` of the first,
  `runPast_pure`); `cs_goal_cons` at the parts' tones (`ConsT`, `MinkCC.bwdT`); `semCoreG_consG`, `nec_consG` ask a
  part's `MinkEq` only where the other part's need can fail; `runOKGen_consG0` reads its parts through `RunGC0`.
  New: `nextGC0_consPark` (a hinted head over a call-free tail), `ConsPark`, `doneGS_consPark` (member 11; the
  guard tested first, 1 of 84), `nextGC0_tenPark` (a `%10` with a hinted recipient and a call-free `v`).
  `DirFragDone` at 73 of 84 members; `DirFragLabs` at 35.  `full17_linked` byte-identical.
- A BROKEN BUILD ON THE USER'S BRANCH, FIXED (coordinator, 2026-12-07 late).  C9i's change to the ghost `Ck` (it sees
  the element's goal, `ckAny` takes the goal) broke U2's `Ska/UnaryRun.lean` (`ckAny _ γ`); the C9i merge pipeline's
  build failed and the coordinator read only the tail of its output, so fb46abda .. e75dae8e did not build.  Fix
  1f56aede (`ckAny _ _ γ`); `tools/coord-pipeline.sh` now prints one VERDICT and stops at a failed build.
- `loop.envIs` A THEOREM AT `finT`; `sof` COMPARED ONLY WHERE READ; `loop.fdata` FALSE AS STATED (track L2, 2026-12-07,
  continuation of L1, `reports-2026-12-07/track-L2-left.md`; 0562aeaf .. 34829225).  `runLCS2_congr_sof`
  (`Ska/CompEnvCongr.lean`): `runLCS2_congr` generalized, `sof` compared only at the arguments the soft run reads
  (`sofArgs`, `SofOn`; the old lemma its instance).  DONEAGREE is the theorem `doneAgree` (where the run reads
  `sof`, the gate's unmasked test equals the table's masked one).  `loop.envIs` is a THEOREM at `finT`
  (`loopEnvIs_pill`, from `FinRest.sofIs` and `PGood4`); `cfgAgree_rTab` cut out of `loopEnvIs_of`.  FINDING
  (between two Lean models, an argument): `loop.fdata` asks the gate's environment EQUAL to `envFinT`, false at
  `finT` (`finT_gate_need`); at any `F`, `fix` (comparing `sof` at every argument) with `sofIs` would force the
  masked test to equal the unmasked one at every made-form (`fix_gate_sof`).  Decision (coordinator, a narrowing):
  restate both fields with `sof` compared only where read (L3, witness first).  `full17_linked` byte-identical.
- THE RAW ORPHAN FORM HOLDS AT THE STACK's ENTRIES; THE END BRIDGE CORRECTED; THE FAMILY `DFG` (track O51b, 2026-12-07,
  continuation of O51, `reports-2026-12-07/track-O51b.md`; a5f110c7 .. ae15dd0d).  EXECUTED (scratch stack-aware
  runner): the RAW orphan form at the stack's entries, with every stack tree's kills, before and after every
  sub-run, at all 501 compiles and 396 witnesses (at every target it fails, 39 of 127).  The coordinator's bridge
  (a proxy key raw-live at the entry has an undefined original) is FALSE: stage [37] fails at 157 of 501 (the
  original is defined before every read of the key); [38] (no proper key of `cond` is defined in the raw blocks)
  holds (`checks/Ska/DefFirstRunBridgeCheck.lean`, 9 s).  PROVED (`Ska/DFEnd.lean`): the corrected bridge
  `dfOrphan_unproxy` (from the raw form, [38], `unp`, and ONE open premise `horig`, implied by [20], executed);
  `StackEq`, `gFam_of_stackEq` (the laws once for any family reading only `elsV` and targets; `gFam_DFSt` an
  instance); `GEntry`, `DFOrph`, the family `DFG` = `DFSt` + `DFOrph` (`gFam_DFG`, `dfG_gen0`); `liveK_ren_back`,
  `dfOrph_end`, `dfCoEnd_of_DFG`.  `full17_linked` byte-identical.
- `+sect` KEEPS `DI` FROM NAMED RUN FACTS; `DownPar` ASKS ONE PREMISE (track C9i, 2026-12-07, continuation of C9h,
  `reports-2026-12-07/track-C9i.md`; 85fddcc0 .. d3fe3d9a).  New `Ska/DownParVRunSect.lean`: `di_sect` (`+sect`
  keeps `DI` given `SectFacts` where `+sect` starts; from `di_hopJoin`, the two quiet tags, `di_sectThread`,
  `tw_sectPick`); `DISectF` replaces `DISect` in `runEndDPV_at` (`diSect_of`); `hrst`, `hck` THEOREMS at the cond
  ghost `CondCk` (`diRst_cond`, `ckAny_cond`); `runEndDPV_cond` gives `RunEndDPV` from `DISectF` alone.  Calculus:
  `Ck` sees the element's goal, the `sect` field reads the two ends from the branch goals' jumps.
  `downPar_finishLFCS2_treap` asks, for `DownPar`, ONE premise `DISectF CondCk` (it needs the branch runs'
  `Keep` / `Fr`: C9j from `runOK_runLCS2`).  `full17_linked` byte-identical.
- `LinkedLeft`'s MODEL FACTS MAPPED; `oneF` A THEOREM AT `finT` (track L1, 2026-12-07, `reports-2026-12-07/track-L1.md`;
  1b43bee3 .. 6824209b).  New `Glue/LeftModel.lean`: `oneFData_finT` (`oneF` at a state with `jets-hot = ~` and a
  closed code table, both given where it is asked); `fix_finT` (`fix` from L1 alone; L1's open part `hsh`, the
  shape assert, executed); `loopEnvIs_pill` (`loop.envIs` from one leaf DONEAGREE; L3 for the loop
  `cfgRealSS2_noRing`, `runLCS2_noRing_nex`; KIDS `kidsL_kidsOf`, executed first by the new guard
  `checks/Glue/LeftModelKidsCheck.lean` on 241 keys; the sweeps congruence by `below_of_member`).  DONEAGREE is a
  mismatch between two Lean models (the gate's `sof` on the whole table, the table's masked `sof`), not a Hoon
  one: it needs a `runLCS2` congruence at the read arguments (L2).  `loop.fdata` asks DONEAGREE and VIEWS;
  `callee` asks L1, DONEAGREE and SOFTANS (executed).  Nothing wired; `full17_linked` byte-identical.
- THE WHOLE-SUBJECT RUN IN THE CALCULUS; ITS COUNT A THEOREM (track U2, 2026-12-07, continuation of U1,
  `reports-2026-12-07/track-U2.md`; 1e1d51fe .. 8b1873b9).  New `Ska/UnaryRun.lean`, `Ska/UnaryRunSteps.lean`:
  `Raw.kur_runH`, the induction of `runLCH env snd true` with no ring over a measure family, the shared cases by
  `kur_consG` .. `kur_n12G` at the identity lift, the run's own steps through the simulation bridge
  `kurT_ofSimS` from the soft lemmas (`%2` as `callL`, `%6` under `%next`, `finM`, `+kerf`,
  `+collapse-lazy-atom`, `%mean` at a constant), `kur_callPathDM` direct.  `LUEnd.cnt` is the theorem
  `Raw.cnt_luFin` (`keyDK_runLCH`, `kur_kerfD`): `ParNodup ∧ DefOnceR` of every no-ring whole-subject straight
  with NO premise (`parNodup_defOnceR_finishLUCH`).  `LUEnd` lost `cnt`; `totParts_finishLUCH` takes `hr`
  (`unaryFacts_of` unchanged).  `full17_linked` byte-identical.
`UnaryEnd` asks: `LUEnd`'s `downPar`, `argNoKey`, `noDefLive` (OPEN, EXECUTED at 346 states), the robust kids
and `RubLoop` (EXECUTED); globally `MidKeeps` (O50g).
- WHERE THE OFF-TAIL MEMBERS PARK; A PARKED RUN STAYS IN THE NEW TOWER (track B8, 2026-12-07, continuation of B7,
  `reports-2026-12-07/track-B8.md`; 07a065cd .. ebbf9c68).  EXECUTED (`BakeDirCheck`, section `parkSites`): the 12
  off-tail members park at 22 `+past` sites (a cons's head over a hinted tail 4, a cons's tail over a hinted head
  6, a `%10`'s recipient over a hinted `v` 11, a `%10`'s `v` over a hinted recipient 1), the 72 at none.  New
  `Ska/CompGenPark.lean`: `runOKGen_park`, `nextGC0_pastL` (a run's result parked by `+past` stays in `NextGC0`:
  the fit case through the fill at the new block; where the subject does not fit, the code crashes and the run's
  `nec` says `+mink` fails too).  Blocked by `ConsGAt` and `semCoreG_consG` (shared files; generalizing them
  granted for B9).  `full17_linked` byte-identical.
- `MI`'s SPLIT AND TWO MORE FIELDS; ONE SPLIT WALK; THE COPY GATE (track W28m, 2026-12-07, continuation of W28l,
  `reports-2026-12-07/track-W28m.md`; da283a1d .. 64e78fe9).  `mi_simpleNext`, `mi_forl` (THEOREMS), `mi_split`
  (given no drop: `MI` does not carry `drop = false`, `DI` does).  The walk of `split-loop` once in
  `Ska/RunTreeFrame.lean` (`WalkKeeps`, `allE_walkLoop`, a per-entry clause that may read the final state);
  `DI`'s `tw_walkLoop`, `tw_walkForks`, `tw_walkBonds` its instances (statements unchanged).  `RawStRunCheck`:
  `runGates` with a copy gate `cp` (`runG` its no-gate instance).  EXECUTED (`MeanRunCheck.cpB`, 51 s): at a
  `%mean` key whose root is live, a `+copy` never joins two non-bunt entries (396 witness runs, 483 compiles;
  one-sided joins on 32 runs).  FINDINGS: no per-entry clause survives a join in the abstract (`CopyOneSide`
  needed); `+into-sure` adds a look to every node of the rest tree, so `MI`'s `into` is false in the abstract
  (`IntoQuiet` needed; real code never hits it).  Decision (coordinator): `MI` runs with `DI` as ONE family
  (a generic product), and the two premises are derived from it where possible (W28n).  `full17_linked`
  byte-identical.
- `DFRunEnd`'s STATE PART ON THE GOAL STACK; THE ORPHAN FORM MODULO `unproxy` IS NO RUN INVARIANT (track O51,
  2026-12-07, `reports-2026-12-07/track-O51.md`; 387cb753 .. d975a5da).  New `Ska/DFEnd.lean`: `DFSt`
  (`DFCoEnd`'s five state facts over the goal stack), its seven laws `gFam_DFSt`, `dfSt_gen0`, `dfCoEnd_of`
  (`DFCoEnd` from the orphan form plus `DFSt` at the answer's stack).  EXECUTED (`checks/Ska/DFEndCheck.lean`,
  23 s, a wrapper over `runG`): `DFSt` and the RAW orphan form hold before and after every sub-run (501
  compiles, 396 witnesses); the orphan form MODULO `unproxy` fails mid-run at 11 of 501 (a register live at a
  `%6` branch's target through a proxy that `+sect` reroutes only after both branches ran; smallest 517 nodes),
  never at the run's end.  Decision (coordinator): the raw form at the stack's entries plus one bridge to
  `unproxy` at the end (O51b).  `full17_linked` byte-identical.
- THE DIRECT CALL IN THE NEW TOWER; `DirFragLabs` PROVED AT 35 MEMBERS (track B7, 2026-12-07, continuation of B6,
  `reports-2026-12-07/track-B7.md`; b96d6d96 .. e7fa17dc).  `nextGC0_dirN`, `tagCA_dirN`, `nextGC0_dirN0` (the
  direct call `[2 p q b]` in `NextGC0` at entry-free goals, from `callLBN_runF` through `RunOKLS.toGen`),
  `nextGC0_tailAnn`; `TailCalls`, `entries_tailCalls`: `DirFragLabs` asked only outside `TailCalls` without `%6`
  (proved at 35 of the 84, asked at 49).  EXECUTED: all 102 direct calls of the members read `[0 a]`; at all 12
  off-tail members `+past` parks the other half of a cons or the recipient of a `%10` (none of the 72).
  `full17_linked` byte-identical.
- THE KIND-1 TRY STEP ON BOTH BRANCHES OF `+soft-free` (track O49k, 2026-12-07, continuation of O49j,
  `reports-2026-12-07/track-O49k.md`; f6d842e5 .. 68b58cf7).  New `Ska/DefFirstRunFlag.lean`: the flag chain
  (`softTry_live`, `softFlagLoop_live`), `softFreeF_agree`, the shared `softClaim_of`, `softInv_of_step`;
  `softInv_k1` covers both walks; `SoftK1` is "kind 1 with tries".  EXECUTED [33]-[36] (kind 0's facts: `last`
  hops to `plain`, `plain` is the re-emitted call, no later head there).  FINDING: in the 501 registered compiles
  no entry takes the flag branch, and no `%mean` entry has tries.  `DFStages.softTry` left at kinds 0 and 2.
  `full17_linked` byte-identical.
- `RunEndDPV` ASSEMBLED: ONLY `+sect` IS LEFT (track C9h, 2026-12-07, continuation of C9g,
  `reports-2026-12-07/track-C9h.md`; 7076c776 .. af416296).  New `Ska/DownParVRunAt.lean`: `runEndDPV_at` gives
  `RunEndDPV` from `kuStepsGS_of` with every step theorem and law plugged in (C10 / C10b's tree steps,
  `di_hopJoin`, C9g's three asks, `di_collapse`).  `di_collapse` (`hcollapse` at `DI`; `di_collapseHead`,
  `di_emitBomb`), after a calculus change: the `collapse` field's pre `LL nex.laz` through `collapseK`,
  `kur_n3G`, `kur_n4G`, `kur_n5G`, `kuStepsGS_of`.  `downPar_finishLFCS2_treap` NO LONGER asks `RunEndDPV`: in its
  place three open facts about `+sect` at a ghost type (`DISect Ck`, `DIRst Ck`, `hck`).  `argLt_quiet` renamed
  `ArgLt.quiet` (a clash with `SoftDonePreOf`).  `full17_linked` byte-identical.
`downPar_finishLFCS2_treap` asks: for `DownPar` only the `+sect` facts (C9i); `SoftEmitAsk` (W28m's `MeanTieAsk`
line), `ArgNoKey` (EXECUTED), and the run premises.
- `MI`'s TREE CLAUSE RESTATED; ONE LEAP WALK FOR BOTH CONSUMERS (track W28l, 2026-12-07, continuation of W28k,
  `reports-2026-12-07/track-W28l.md`; 42f4f26c .. 4af354e2).  EXECUTED (`checks/Ska/MeanRunCheck.lean`, 36 s, the
  `%6` check through `runG`'s gate): the tree clause before `+leap` at every sub-run and every `%6`, nothing fails
  (met at the gate in 256 / 304 witness runs).  FINDING: W28k's clause ("the root is a register of the entry's
  need") is not kept by a `+leap` cut (`pair (this r) (this q)` cut at axis 2 loses `r`), nor by `+split`:
  restated as `MeanSureAt` (the root at a pure path of the need with no looks: `PRoot`, `SureRoot`), stronger,
  kept by every cut, met by real code.  New `Ska/RunTreeFrame.lean`: a clause per entry (`AllE`), `+lazy-leap`,
  its loop and `+leap` walked once for any clause; `DI`'s leap lemmas and `di_leap` its instances (statements
  unchanged); `wrapEs`, `pastFork_entries` shared by `DI` and `MI`.  PROVED at `MI`: `mi_leap`, `mi_lazyBound`,
  `mi_pastIf`, `mi_past`, `mi_pastFork`.  `full17_linked` byte-identical.
- `DirFragDone` AT EVERY TAIL-ONLY MEMBER (track B6, 2026-12-07, continuation of B5, `reports-2026-12-07/track-B6.md`;
  31b0a5df .. 390c2be0).  `TailAnn.n7` asks `p` of `consShape` OR `sixCount q = 0` (still one constructor;
  `sixCount`, not `noSix`, because `noSix` does not look into a call's subject); `entries_tailAnn`,
  `entries_dirN_any` (a direct tail call has no entries at any goal), `noSix_of_sixCount`; `doneGS_tailAnn`'s new
  case through `cm2_done_n7` with `NextGC0.to7`.  `DirFragDone` proved on 72 of the 84 members (was 18); the 12
  that call off the tail are left.  `DirFragLabs` EXECUTED further: all labels distinct at 14,096 small nomms of
  the class (`BakeDirCheck`, 28 s).  `full17_linked` byte-identical.
- ONE SOFT-ASK WALK; THREE ASKS AT `DI`; `hop` AND `join` FUSED (track C9g, 2026-12-07, continuation of C9f,
  `reports-2026-12-07/track-C9g.md`; a82e2840 .. aaf8d759).  New `Ska/SoftWalkNodes.lean`: `kcsN_walkLazyS`, the
  one walk lemma (a consumer's per-node clause, an invariant that may name the walk's start; `MI` is one more
  instance).  New `Ska/DownParVRunAsk.lean`: `di_ask` (`+soft-ask` keeps `DI`), `DI.quiet`, the walk invariant
  `DIW`, the gates; `di_kerf`, `di_lazyShut`, `di_mede` (`hkerf`, `hlazyShut`, `hmede` THEOREMS), the collapse gate
  `kcsDIW_collapseGate`.  Calculus: `KUStepsG.hopJoin` replaces `join` (C10b 7.1 (b): `kuStepsGS_of`'s `hhopJoin` is
  `di_hopJoin`'s form; `hjoin` gone); the `kerf` field's pre is `LL nex.laz`; the `lazyShut` field's goal is
  `next l0 (jmp0 o)` (false at `DI` with any goal); `DI.subEl` an instance of `DI.subFresh`.
  `full17_linked` byte-identical.
`RunEndDPV` needs the bundle at `DI`.  OPEN: `hcollapse` (the `LL` pre through `kur_n3G`/`n4G`/`n5G`), `hsect`.
- THE TOP NARROWS: `hA` AND `LinkedLeft.optPill` GONE (coordinator, 2026-12-07 evening, d90baf24; the user:
  a pure narrowing needs no asking).  `full17_linked` passes `calleeNeedsAlloc_of hD spRestReach17 hL.rest`
  (T7b) where it asked `hA : CalleeNeedsAlloc (UnaryRun ArP)`, and `finTabOK_of_left` takes `hK` to give
  `FinTabOK.optPill` by `optPill_of_inFrag hK hL.inFrag` (T7; moved from `Glue/LeftMap.lean` into
  `Glue/Linked17.lean`, which now imports `Glue/OptRingUse` and `Glue/NeedsAllocOf`).  The top asks `hD`, `hO`,
  `hK`, `hL`; `LinkedLeft` has one field fewer.  Axioms unchanged: [propext, Classical.choice, Quot.sound].
- `rawNaryD_dirFrag` ON THE NEW TOWER; ONE FINISH OVER BOTH TOWERS (track B5, 2026-12-07, continuation of B4,
  `reports-2026-12-07/track-B5.md`; 3034c14a .. 5254b362).  `RunOKGD → RunOKGB` does NOT hold, even at `gen0`
  (`GrowR` is not `GrowU`).  So ONE finish over both towers: `RunOKGF d`, `finishLFC_contractGBN {d}` (the
  generated copy in `CompSixLSR.lean` dropped, `sixr.py` patched; `finishLFC_contractGB` its `d = false`
  instance); `finishTopF_genB` takes `TopSG` and distinct labels (weaker premises).  New
  `Ska/CompNaryTopDone.lean`: `RunOKGD.copyBunt`, `doneGS_tailN`; in `Glue/DirFrag.lean`: `TailAnn`,
  `doneGS_tailAnn`.  `DirFragRun` replaced by `DirFragDone` (C; proved on `TailAnn`, 18 of the 84 members;
  54 call only at the tail through a `[7 p q]` with `p` not of `consShape`, 12 off the tail) and `DirFragLabs`
  (C; the run's jump and entry labels distinct, EXECUTED 84/84).  `full17_linked` byte-identical.
- ELEVEN OF TWELVE TREE STEPS AT `DI`; `hjoin` WANTS ONE FUSED STEP (track C10b, 2026-12-07, continuation of C10,
  `reports-2026-12-07/track-C10b.md`; c956481e .. 6cf87beb).  `di_leaf` (`hleaf`: `di_bomb`, `di_simpleNext` then
  `di_fromL` on the new walk `tw_fromL`, `%don` at `%done`, `di_pickOne`).  New `Ska/DownParTreeJoin.lean`:
  `di_join` (`hjoin` given `¬ Reached s'.g.blocks y`) and `di_hopJoin` (branch 0's hop and the join as ONE step,
  as `kur_n6G` runs them: no run fact).  The calculus change (C9g): one premise of `di_hopJoin`'s form in place of
  `Kg.hop … nex0` then `Kg.join` in `kur_n6G`.  Generalized: `Walk2` / `tw_walkLoop` (one walk for `+split` and
  `+into`, six theorems replaced), `DI.nextLaw` (`di_leap`, `di_fromL` its instances), `DI.retree` over a stack
  prefix.  `full17_linked` byte-identical.
`RunEndDPV` needs the bundle at `DI`.  OPEN: `hjoin` (one fused calculus field, C9g), the soft asks, `hsect` (C9g).
- `hA : CalleeNeedsAlloc` A THEOREM FROM THE TOP's OTHER HYPOTHESES (track T7b, 2026-12-07, continuation of T7,
  `reports-2026-12-07/track-T7b.md`; d49757f2).  New `Glue/NeedsAllocOf.lean`: `calleeNeedsAlloc_of hD
  spRestReach17 hL.rest : CalleeNeedsAlloc (UnaryRun ArP)`, no premise of its own.  The need a record gives a
  read callee is fixed by the pill (`recNeed_eq`); every record shares `NM` and `CA` (`+compile-scc-in` is one
  Nock run); a member's callee need is read once (`needRead_unique`); an outside callee with an entry has the
  entry's need (`agree`), one without by the table's compile of the miss (`calleeCompiled_heights0DS`,
  `cccMiss_unique`); the record `gateRestAt_of_leaves` builds is at `envTab`, whose needs are `OrdAlloc`
  (`envTab_need_alloc`).  NOT WIRED: dropping `hA` from `full17_linked` is one line (an `example` with that
  wiring typechecks, `scratch-2026-12-07/track-t7/t7b/Rewire.lean`); asked the user.  `full17_linked`
  byte-identical.
- THE KIND-1 STEP OF `+soft-done` WITH TRIES (track O49j, 2026-12-07, continuation of O49i,
  `reports-2026-12-07/track-O49j.md`; 57868dbe .. 24802c36).  New `Ska/DefFirstRunK1.lean`: `softInv_k1` (at an
  entry `SoftK1`: kind 1, tries, `+soft-free` true before the entry, the step keeps `SoftInv`, given
  `SoftK1Facts`, EXECUTED: stage [30] of the new guard `checks/Ska/DefFirstRunK1Check.lean`, 9 s, 0 failures
  over 29 entries).  `DFStages.softTry` at `SoftK1` asks `SoftK1Facts` in place of the step.  `SoftSese.hd`
  (the head is not `last` and not in the region); `softRegion_free` at every label of the region;
  `tryLoop_live` / `tryFold_live` over a renaming `u` (FINDING: `unproxy` moves some tries' sources, in all 6
  `SoftK1` entries of the fourth set); `softMoves_noTry` became `softMoves_cut` (tries allowed).
  `full17_linked` byte-identical.
DefFirst at `finishLFCS2` still needs: `DFRunEnd` (RUN INVARIANT, EXECUTED, OPEN), `DFStages.softTry` at the
flag branch and kinds 0 and 2 (LEMMA, EXECUTED, OPEN), `SoftK1Facts` and `PesOpen` (RUN FACTS, EXECUTED, OPEN).
- `DirFragRun` FALSE AS B3 STATED IT; THE DIRECT-CALL RUN LEMMAS ASK `CalleeNec` (track B4, 2026-12-07,
  continuation of B3, `reports-2026-12-07/track-B4.md`; e4ca5669).  FINDING (hand witness, guarded in
  `BakeDirCheck`, section "DirFrag's callee"): `env.sof` is a model parameter, so `sof = false` says nothing
  about the callee; with the callee `[1 0]` at the need `[this this]` and the caller `[2 [0 3] [1 [1 0]]]`,
  on `[0 5]` the code crashes and `+mink` gives `0`.  So the direct-call run lemmas (`jmpN_run`, `callN_run`,
  `tailN_done(F)`, `callLBN_run(F)`, `lokS_directN(F)`, `jNewLS_directN`, `doneE_tailN`,
  `finishLFC_contractTailN`) ask `CalleeNec` (a callee crashes on every subject its need does not split) in
  place of `SplitsLess` (`SplitsLess.nec`: the old premise gives it; `necC_tail`, `CalleeNec.mono`);
  `loksm.py` patched, `CompNaryTopDN` regenerated; `DirCall` asks `CalleeNec` on the callee's sock (the
  class is `DirFrag lib`).  EXECUTED at the 84 members: 160 nouns the callee's need does not split, the
  callee crashes on all.  `DirFragRun` still OPEN (the two run towers: `frag0_all` gives `RunOKGD`, the
  direct-call lemmas are in `RunOKGB`).  `full17_linked` byte-identical.
- TEN TREE STEPS OF `RunEndDPV` AT `DI` (track C10, 2026-12-07, `reports-2026-12-07/track-C10.md`; to 464ffa01).
  New `Ska/DownParTree.lean`, `DownParTreeSplit`, `DownParTreeLeap`, `DownParTreeLeaf`: `di_past`, `di_copy`,
  `di_split`, `di_into`, `di_pastIf`, `di_lazyBound`, `di_copyAll`, `di_pastFork`, `di_leap`, `di_simpleNext`;
  shared: `di_nextStep` (six steps through it), `DI.retree`, the per-label relation `ESub`, `esub_node` (the
  split, into and leap walks), `di_halves`.  FINDINGS: at the old `DI`, `hsimpleNext`, `hleaf`, `hjoin` were
  false (a rider of `%done` had no root label; C9e's `ElOK` fixes it).  `hjoin` is FALSE as stated (the third
  element's riders move to `y` and `n`, nothing ties them to the riders' old target): it needs a run fact
  (C10b executes it first).  `hleaf` provable, not done.  `full17_linked` byte-identical.
`RunEndDPV` needs the bundle at `DI`.  OPEN: `hleaf`, `hjoin` (C10b), the soft asks, `hsect` (C9g).
- THE CALCULUS FOR BOTH CONSUMERS: `TieGrow` IN `NC`, `hforkSure`, THE `%mean` PROLOGUE, ONE RUNNER (track C9f,
  2026-12-07, continuation of C9e, `reports-2026-12-07/track-C9f.md`; 6a23275a .. 6427f524).  `NC` gets the field
  `tg : TieGrow m` (`TieKeep` / `TieGrow` moved to new `Ska/TieGrow.lean`; `tieGrow_ofSim` covers every loop at
  once from `FreshNJ`, `SimM`, `KC`; the nine emitters by `NC.bind'` / `NC.emit'`), so `MI`'s `mi_same` is at
  `NCR`.  `KUStepsG.forkSure` is one step over `oo; oo; +fork-sure` (`forkSureO`, premise `NoA th`):
  `di_forkSure` proved.  The `%mean` prologue (`+soft-new` then `+soft-bond`) is one step (`meanBondS`, field
  `KUStepsGS.meanBond`, premise `hmeanBond` of `kuStepsGS_of`): `di_meanBond` proved.  `RawStRunCheck.runG` is the
  one runner (a wrapper and a `%6` gate); `runW`, `SoftKeyRunCheck.runK`, `MeanRunCheck`'s copy are instances
  (guards 19 / 35 / 58 s, every value kept).  `DI`'s fields unchanged.  `full17_linked` byte-identical.
`RunEndDPV` needs the bundle at `DI`.  OPEN: the tree steps (C10), the soft asks `hcollapse`, `hmede`, `hkerf`,
`hlazyShut` (one walk lemma, C9g), the ghost `hsect`.
- `DirFrag`, THE N-ARY CLASS REAL CODE REACHES: `inFrag` AT 84 OF 87 KEYS (track B3, 2026-12-07, continuation of
  B2, `reports-2026-12-07/track-B3.md`; ba5bc880 .. 6105a839).  New `Glue/DirFrag.lean`: `Glue.DirFrag` is
  `Frag0B`'s class (`pure ∧ shapeOK`) with direct calls, read through the annotation as `Frag0`: `PureBut D`
  (`Nomm.pure` with the admitted calls as a parameter; `pureBut_none`: `Nomm.pure` its instance), `DirCall`
  (no `SplitsLess`: it fails at 35 of the 84 members, so it is a premise of the run lemmas, not of the code).
  EXECUTED (`checks/Glue/BakeDirCheck.lean`, about 25 s): `inFrag` at `bakeN SockB (FN15 ∪ DirFrag)` holds at
  84 of the 87 keys (was 7 at `FN16`; the 3 left: 2 soft calls, 1 `[7 p q]` outside `shapeOK`); 164 of the
  501 `%done` compiles are in the class.  PROVED: `rawNaryD_dirFrag` from ONE named premise `DirFragRun`
  (kind C: every `%done` run from `gen0` of an annotated member meets `RunOKGB`; 520 runs of the implied
  contract agree, 0 disagree); `qDirect_of_annot`, `PureBut.mono`, `dirFrag_of_frag0B`.  No existing file
  changed; `full17_linked` byte-identical.
- THE DIRECT-CALL CLASS REAL CODE NEEDS; REAL CODE BAKES AT 3 FINAL COMPILES (track B2, 2026-12-07,
  continuation of B1, `reports-2026-12-07/track-B2.md`; b02bd476 .. 06b34bf4).  EXECUTED
  (`checks/Glue/BakeDirCheck.lean`, 16 s): `inFrag` at `bakeN SockB (FN15 ∪ CallTreeDNB)` holds at the same 7
  of 87 keys as at `FN16`: `CallTreeDNB` matches the nomm against the bell's formula constructor by
  constructor, and the 80 formulas have `%8` (31) or `%6` (49) where nothing matches (against the nomm's own
  formula 8 of 80 fit: 49 stop at `%6`, 20 at `%10`).  So the class must take `%6`, `%10`, direct calls with
  `q = [1 fol]`, and read the formula through `+mink` (as `Frag0`).  At the reference's straights `OptIn`
  holds 87/87, the model's `+optimize` returns 87/87, the contract with the direct-call oracle agrees on 489
  runs.  The table fact `bakeNeedOrd (T.ord L h b) b.less = T.ord L h b` is FALSE at 3 real final compiles
  (`sum`, `k21`, `k39`, bell 1330062456): real code reaches `BakedLeaves` (there `OptIn` 6/6).  No lemma
  changed; `full17_linked` byte-identical.
- THE BAKE IS NOT WHAT BREAKS `inFrag`; `FN16 := bakeN SockB FN15` (track B1, 2026-12-07,
  `reports-2026-12-07/track-B1.md`; 8f136621 .. c2d481f0).  EXECUTED: the table's `ord` is a `+bake-need-ord`
  fixed point at 241/241 keys (`checks/Glue/BakeTabCheck.lean`, 7 s), so the reference bakes nothing at the
  shape it compiles, and at the 87 answering keys its straight is the empty bake's (T7's 69 were at the
  cape's need, not the compiled shape); contracts 534 runs agree, 0 disagree.  The compiler's final pass
  bakes at 3 of 501 `%done` compiles (`checks/Ska/BakeDoneCheck.lean`, 8 s; all with a direct call of a
  literal battery), and there the contract with the immediates agrees with `+mink` 60/60.  `inFrag` at the
  new pair holds at 7 of 87 keys: the other 80 fail for a DIRECT CALL.  The compiler fact the bake rests on
  (for the author when a proof rests on it): every subject a bell's straight is entered on fits its sock
  `less` (`+bake-graph`'s meet of what the sites know; a semantic invariant, comment 1696-1703).  PROVED
  (`Glue/BakeClass.lean`): `bakeGo_fix`, `finishLFC_bake_congr`, the combinator `bakeN B G` (`FN15` its
  instance at the empty bake), `classLeavesH_bakeN`, `classLeaves16_of` (asks `ClassLeaves15` and
  `BakedLeaves`, the four n-ary facts where the bake bakes).  Nothing wired; `full17_linked` byte-identical.
  Next: the n-ary class with direct calls (`CallTreeDNB`), and `BakedLeaves` away by `BakeFix` (B2).
- THE MIDDLE PASS's KEY STEP EXECUTED; ITS PATH SIDE PROVED (track O50f, 2026-12-07, continuation of O50e,
  `reports-2026-12-07/track-O50f.md`; f18ccf50 .. b0a08191).  EXECUTED (`scratch-2026-12-07/track-o50f/K2.lean`,
  over the UNION of the checker's levels, with the extra case "the target has a kid after"): hand variants
  2,448 middle steps, 3,984 after-edges whose lifts are all excluded before, 0 misses; the registered corpus
  73 middle steps, 107 edges, 0 misses; the level after never above the level before; the LIMIT not hit.
  New `Ska/OptKidMid.lean`: from the key step (`Opt.MidKey`, named) a kept path after lifts to one before
  (`mid_keptLift`); domination carries over for a non-bypassable dominator (`mid_keptDom`, `mid_dom`); a test
  side moves to its chain end or both meet there (`mid_test`); the union of the levels `ExU` is closed under
  both level rules.  `kid_contra` at any `cp` (premise `cp = true → ParNodup bl`; `kc_BD`, `kc_DJ` generalized
  from a copy to any definition, `kc_CC` new).  `KidTwinFreeCheck` green at the new `levelsK` (265 s).
  `full17_linked` byte-identical.
`ReadsLoop` still needs: `MidKeeps (RobustKids N)` for `+remove-empty-middle` (PRESERVATION THROUGH ONE PASS,
OPEN; its key step `MidKey` EXECUTED at plain levels, the world form not yet), the raw robust kids and `RubLoop`
(EXECUTED).
- THE REGION OF `+soft-emit` PROVED; `pes` NARROWED TO `PesOpen` (track O49i, 2026-12-07, continuation of O49h,
  `reports-2026-12-07/track-O49i.md`; 1543537a .. be9ba5ac).  New `Ska/DefFirstRunRegion.lean`:
  `softRegion_free` proves the region fact [27] from `softFree_sound` and `SoftGaps` (the three gaps,
  EXECUTED as [29], 0 failures at 74 entries).  `tryFold_live` over any relation with `Live`'s inversion
  (`LiveInv`); `LiveD`, `liveInv_depth` (liveness with path length).  `pesStart_of` proves six of
  `PesStart`'s ten facts (via `softDone_inv`, which returns the invariant at the end); `DFStages.pes` asks
  `PesOpen` (the need undefined, `defLt`, `LabLt`, `JmpLt`; EXECUTED [26]).  `defFirst_finishLFCS2_of` /
  `_treap` take `BakeRegs bake` (a theorem at the real `+bake-need`; no caller yet).  Guards 50 / 49 / 55 s.
  At the merge: `softConsM_reg` made an instance of `softConsM_ops` (the `NRoot` clash gone).
  `full17_linked` byte-identical.
DefFirst at `finishLFCS2` still needs: `DFRunEnd` (RUN INVARIANT, EXECUTED, OPEN), `DFStages.softTry` (LEMMA,
EXECUTED, OPEN; its region part proved), `PesOpen` at `g4` (RUN FACTS, EXECUTED, OPEN).
- THE MAP OF THE OTHER FOUR HYPOTHESES OF THE TOP; `inFrag` FALSE AT `FN15` ON REAL CODE (track T7, 2026-12-07,
  `reports-2026-12-07/track-T7.md`; 70141155 .. c047ad78).  `hO : OptRing`: used once (`softR_moves`, the
  pessimized soft forms), where `sameO_of_total` needs only `NoLti` (theorem) and `OptTotal` of those forms
  (T2's `NaryFacts` at `pes ≠ ~`); the rest (the pill's `+optimize` outside `OptTotal`) EXECUTED, no route.
  `hK : ClassLeavesH` with `LinkedLeft.inFrag`: at `FM15` / `FN15` the raw contracts and `kdm` are theorems;
  EXECUTED (`checks/Glue/InFragBakeCheck.lean`, 2.5 s): every part of `FN15` asks nothing baked, and at 69 of
  the 87 keys where the no-ring reference answers (33 of 73 one-poke tables) `bakeNeed` bakes a register
  (smallest `hm2`, nomm `[1 [1717658988 [98 [111 0]]]]`): LEDGER 9 M5, now executed.  Not a compiler bug:
  the model's n-ary class is too narrow; no class pair of the library meets `hK` and `inFrag` on real code.
  `hA : CalleeNeedsAlloc`: EXECUTED, mostly proved; new `finishLFCS2_need_alloc` (`checks/Ska/
  FinNeedAllocCheck.lean`, 1,410 straights, nothing fails).  `LinkedLeft`: `optPill` a theorem,
  `optPill_of_inFrag` (`Glue/LeftMap.lean`); `oneF`, `loop.envIs`, `loop.fdata`, `fix`, `callee` MODEL FACTS
  (executed in consequence); the three soft contracts EXECUTED (`softrun.py`).  Nothing wired;
  `full17_linked` byte-identical.
- `+soft-free`'s REGION EXECUTED; `pes` FROM THE START STATE (track O49h, 2026-12-07, continuation of O49g,
  `reports-2026-12-07/track-O49h.md`; eb340e3e .. bf1c0e69).  `DefFirstRunCheck` split: a runner and three
  guard files (`DefFirstRunFormCheck` 50 s, `DefFirstRunEndCheck` 48 s, `DefFirstRunSoftCheck` 54 s; was 130 s;
  every guard value kept).  EXECUTED [27]: at every `+soft-done` entry with tries whose `+soft-free` holds, no
  try register is live at the key before `last`, counting the blocks' ends, the later entries' virtual ops and
  `unproxy`: 0 failures at all 74 such entries (every record with tries); two mutations fail at every entry.
  So the gap between `+soft-free`'s raw-body check and the region holds on the corpus: no compiler question.
  New `Ska/DefFirstRunPes.lean`: `dfPes_of` (`DFPes` from `PesStart` at `g4`, the seven facts of the state
  where `+coerce-soft` starts, EXECUTED [26], 0 failures), `live_frame_in`; `opsRF_or_defsOf`.  `emit_put`,
  `re_keep`, `tryLoop_live`, `tryFold_live` also give `g'.cond = g.cond`.  At `pes = ~` the field asks
  `PesStart` (was `True`): facts independent of `pes`, executed there too.  `full17_linked` byte-identical.
DefFirst at `finishLFCS2` still needs: `DFRunEnd` (RUN INVARIANT, EXECUTED, OPEN), `DFStages.softTry` (LEMMA,
OPEN; its region fact EXECUTED), `PesStart` at `g4` (STATE FACTS, EXECUTED, OPEN).
- `MeanTieAsk`'s GOAL-STACK FAMILY `MI` (track W28k, 2026-12-07, continuation of W28j,
  `reports-2026-12-07/track-W28k.md`; eb1654ff .. 8d369e28).  `Ska/CompLook.lean`: `LookOK.old`, `SureOK.old`
  (`+sure-require-look` keeps the need's old registers; new fields of the spec).  New `Ska/MeanRun.lean`, the
  second consumer of the run calculus: `TieKeep`, `TieGrow` (op definitions and `cond` keys only grow),
  `MeanTie.mono`; the step lemmas for `emit`, `addOps`, `proxy`, `oo`, `insertHop`; the family `MI` with
  `MI.frame` and `gFam_MI` (the seven laws); `mi_neutral`, `mi_new`, `mi_same` (at `NCR ∧ TieGrow`);
  `mi_hop`, `mi_drop`.  The laws forced two exemptions in the tree clause: entries with a bunt sure, and
  `%mean` entries whose head is still their key.  FINDINGS for the calculus: `NCR` does not give "`OpDefd`
  only grows" (`FreshNJ` keeps an old block's parameters and end, not its body, nothing of `cond`): `NC`
  needs a `TieGrow` field; `softBond` needs the `%mean` prologue's `c.ned = subNed` (a composite field or a
  premise of `KUStepsGS.softBond`).  `full17_linked` byte-identical; `downPar_finishLFCS2_treap` unchanged.
- `htail` A THEOREM AT `DI` (track C9e, 2026-12-07, continuation of C9d, `reports-2026-12-07/track-C9e.md`;
  612c6c5a .. 638a5493).  FINDING: C9d's one-premise fix was not enough; the field was also false through the
  block's jumps (`RG` after the emit needs `JFit` of each jump: `%pick` targets, fresh `doneBlocks` / `+forl`
  labels, the kerf hop) and through the riders of a `%done` top (in no `elsV`).  `DI` gets the ADDITIVE field
  `el : ∀ e ∈ Gs, ElOK s.g e` (a `%pick` goal's jumps fit, a `%done` goal has no rider), proved by every
  construction; `DI.sub` / `DI.subEl` take one more premise.  Calculus: `KUBinI.tail` read at the counted `ri`
  with the precondition `TailJ ∧ TailR` (all 20 call sites give it); `kurs_rb` keeps its post, `forlK` posts
  `LabNil`, `kurs_callArg`, `kurs_keyBlockS`, `kurs_kerfBlockS` carry "below `re`", `needOrdAllocRegs_lt`.
  `di_tail` proved.  `full17_linked` byte-identical.
`RunEndDPV` needs the bundle at `DI`.  OPEN: the tree steps (C10), `hforkSure` (calculus), the soft asks
`hcollapse`, `hkerf`, `hlazyShut`, `hmede`, the ghost `hsect`.
- THE STRUCTURE OF `+soft-done`'s ENTRIES; ONE RECURSION OVER `+soft-cons` (track O49g, 2026-12-07,
  continuation of O49f, `reports-2026-12-07/track-O49g.md`; e60a3fd5 .. 3ccc2fb2).  New
  `Ska/SoftConsOps.lean`: `softConsM_ops`, one recursion over `+soft-cons` with no bound; `softConsM_regs` is
  its instance, statement unchanged (W28i's `softConsM_reg` becomes one at W28k's merge).  `SoftReg`,
  `SoftSese` (every path from the run's entry to an entry's `last` passes its head; every path to `plain`
  passes `last`); `SoftInv` over keyed calls with the field `sese`; the run fact `DFCoEnd.sese` (EXECUTED,
  `DefFirstRunCheck` [24], [25], inside [22]); `coerce_live` establishes it, `softInv_noTry` keeps it.
  `tryLoop_live` / `tryFold_live` generalized in place (the frame on both sides, every emitted block's
  registers and definitions).  [26] executes the seven facts `+coerce-soft` needs where it starts.  The try
  step's first blocker: `+soft-free` checks the RAW bodies only (not the blocks' ends, the other entries'
  virtual ops, `unproxy`'s renaming), to be EXECUTED first (O49h).  `full17_linked` byte-identical.
DefFirst at `finishLFCS2` still needs: `DFRunEnd` (RUN INVARIANT, EXECUTED, OPEN), `DFStages.softTry` and
`DFStages.pes` (LEMMAS, OPEN).
- THE HEAVY GUARD FILES TRIMMED (track T5, 2026-12-07, `reports-2026-12-07/track-T5.md`; cfe17323 .. 44ebdd2f).
  The user's request ("Yes do the trimming"): the worst-case `checks` build of the 25 heaviest guard files went
  from 6,255 s to 401 s (each file alone; the slowest now `DireMapCheck`, 41 s).  Each guard file keeps its hand
  witnesses and slices of every sweep (`Formalization.Sweep.stride`, new `checks/Sweep.lean`; the named cases;
  the cheap records), and the slices keep the bites (`allWS 8 8192` keeps the smallest failing sizes 159 / 441
  / 141; `CompGenFCheck`'s K1 still fails on 57 entries).  The 105 full sweeps moved to `tools/sweeps/<Name>.lean`
  (`heavy.sh 8G lake env lean --run`, `same` / `DIFF` per sweep, exit 1 on a `DIFF`), re-run once: 0
  differences.  `DoneFinCheck.entsAll` and `GoalRegCheck.fails` take a slice (default `id`, callers unchanged).
  Nothing in `lemmas/` or `core/`.  Left: the `Kid*` guards (KidParCheck 486 s .. KidSrcCheck 99 s) and
  `DefFirstRunCheck` (124 s), owned by running tracks.  `full17_linked` byte-identical.
- COPY DECISIONS IN THE LEVELS: `Src.copy` (track O50e, 2026-12-07, continuation of O50d,
  `reports-2026-12-07/track-O50e.md`; fbbf40c2 .. 9a1bc533).  The coordinator's decision after O50d
  (`MidKeeps` false as stated: `witCopyRelay`): refine, do not drop.  `Opt.Src.copy`, behind its own flag
  `cp` threaded through `KidDirect`, `KidAt`, `ExN`, `DeadN`, `KidGate`, `KidAtR` (the old forms are
  `cp = false`), asks at the join: every `~` edge excluded, SOME value edge `E0` whose source knows its
  register (added beyond O50d 7.1: without it a merged join has no image under `+remove-hops`), every kept
  value edge known.  EXECUTED FIRST, the LIMIT not hit: `witCopyRelay` and `witCopyRelayLoop` now kept by
  one middle pass; `wits10` and the twins keep their verdicts; the one-relay variants of seven witnesses
  0 LOST (55 without the refinement); O50c's search 0 LOST (`E` 2,448 maps, `M` 7,140, `R` 150,000);
  the corpus: the refined form at all 7,628 maps, all 2,184 middle steps keep it.  PROVED over the refined
  form: `kinv_src`'s copy case, the `_mono` family (`hc : cp = true → cp' = true`), `KSim.src`'s copy case:
  `kidAtR_hops`, `kidAtR_rub`, `rubKeeps_robust`, `rawLevelOneReads_of_pass`, `readsLoop_of_robust` hold at
  `cp = true`.  `RobustKids` and `RawLevelOneReads` at `cp = true` (WEAKER raw hypotheses).  The middle pass's
  key step needs one more case ("or the target has a kid after"; 4 real cases of 2,960 hand ones, 0 on the
  corpus).  `full17_linked` byte-identical.
`ReadsLoop` still needs: `MidKeeps fuel (RobustKids N)` for `+remove-empty-middle` over the refined form
(PRESERVATION THROUGH ONE PASS, EXECUTED, OPEN, O50f); the raw robust kids and `RubLoop` (EXECUTED).
- `SoftEmitAsk` FROM A RUN INVARIANT OF THE STATE (track W28j, 2026-12-07, continuation of W28i,
  `reports-2026-12-07/track-W28j.md`; b906f513).  The invariant reads only the state and only grows:
  `MeanTie` (per `%mean` entry with a `req`, the root of its need is in a need of its own `req`, not as the
  source, or an op defines it; every source is an op's destination, a key of `cond`, or a register of the
  final need) and `SrcOut` (no source of a `req` is in its own need).  EXECUTED (`checks/Ska/MeanRunCheck.lean`,
  34 s: every sub-run wrapped with a check of the state and the tree; W28i's witnesses, 396 runs, 942
  entries with a `req`, and the 483 compiles): nothing fails before or after any sub-run or where
  `+soft-done` starts; each half of the root clause alone fails.  PROVED (`Ska/MeanSafeOf.lean`):
  `meanFree_of_tie` (`MeanParFree` and `MeanReqFree` from `MeanTie`, `SrcOut` and `du_coerced`'s potential),
  `softEmitAsk_of_tie` (`SoftEmitAsk` from `MeanTieAsk`).  `downPar_finishLFCS2_treap` not rewired yet
  (`MeanTieAsk` is stronger; the switch is one line once it is proved).  NOTE: the guard holds a `sed` copy
  of `RawStRunCheck.runW` (T5's this round), to be made one runner after T5.  `full17_linked` byte-identical.
`downPar_finishLFCS2_treap` still asks: `RunEndDPV` (C-track, OPEN), `SoftEmitAsk` (OPEN; a theorem from
`MeanTieAsk`, a goal-stack run invariant, EXECUTED, W28k), `ArgNoKey` (EXECUTED), and the run premises.
- `RunSoftKeyR` A THEOREM: `+fork` KEEPS EVERY PATH; `hsoftBond`, `hhop`, `hdrop` AT `DI` (track C9d, 2026-12-07,
  continuation of C9c, `reports-2026-12-07/track-C9d.md`; 16654306 .. fa89372b).  `DI` gets the key clause
  `SoftKey` (every soft entry's head reaches its key, `RFrom`), kept by every step because every step keeps
  every path (`RPres`); for `+fork` that is `rpres_pendHop` (`+insert-hop` at a pending entry), the new
  field `FLPost.rp` and `fs_forkL`'s last conjunct, with NO run fact.  So `RunSoftKeyR` is the theorem
  `runSoftKeyR_of` and `runEndDPV_of` loses `hk`.  New `Ska/DownParVRunSoft.lean`: `di_softBond`
  (`hsoftBond` whole), `di_hop` (`hhop` whole), `di_drop` (`hdrop` whole).  EXECUTED
  (`checks/Ska/SoftKeyRunCheck.lean`, about 1 min, 483 compiles): the key clause, the weaker form, and that
  no soft head is an entry label of a tree at `%6`: nothing fails, not vacuous.  FINDING: `htail` is FALSE
  at `DI` as stated (`KUBinI.tail` takes any `sur` / `rs`); every call site passes `lazyReg r` with `r`
  from `re`, so the fix is one premise (C9e).  `full17_linked` byte-identical.
`RunEndDPV` now needs only the bundle `KUStepsGS` at `DI`.  OPEN: the tree steps `hpast`, `hcopy`, `hsplit`,
`hinto`, `hsimpleNext`, `hpastIf`, `hlazyBound`, `hcopyAll`, `hleaf`, `hpastFork`, `hleap`, `hjoin` (per-step
`DI` lemmas); `htail` and `hforkSure` (calculus changes); the soft asks `hcollapse`, `hkerf`, `hlazyShut`,
`hmede`; the ghost `hsect`.
- `+soft-done` BUT AT ITS ENTRIES WITH TRIES (track O49f, 2026-12-07, continuation of O49e,
  `reports-2026-12-07/track-O49f.md`; 559e23f3 .. d555fbe2).  `SoftInv e cs g` (`Ska/DefFirstRun.lean`) is
  the invariant of `+soft-done` in the virtual form over the calls still to do.  PROVED: the step at an entry
  without tries (`softInv_noTry`, from `softCutsM_scut`, `softMoves_noTry`, `live_sim`; `SCut` over
  predicates), the loop (`softInv_softDoneL`) and the stage (`softDone_noDefLive`); `coerce_live` /
  `dfStages_coerce` conclude `SoftInv`.  `DFStages.softDone` REMOVED, replaced by the NARROWER
  `DFStages.softTry` (the step at an entry WITH tries keeps `SoftInv`; EXECUTED, `DefFirstRunCheck` [22]:
  0 failures at 501 compiles, 68 records with tries).  Toward the tries: `softFreeF_sound`; toward `pes`:
  `coerceSoftW_nd`, `softConsM_regs`.  `defFirst_finishLFCS2_of` takes `tapS` listing exactly the entries
  (the treap form gives it: `TreapMap.mem_tap`, statement unchanged).  `full17_linked` byte-identical.
DefFirst at `finishLFCS2` still needs: `DFRunEnd` (RUN INVARIANT, EXECUTED, OPEN), `DFStages.softTry`
(LEMMA, EXECUTED, OPEN, narrower than `softDone`), `DFStages.pes` (LEMMA, OPEN).
- A FORK OF A SOFT BOND GIVES A JOIN THE NEED'S REGISTERS; `+soft-done`'s HALF OF `MeanRubOk` PROVED (track W28i,
  2026-12-07, continuation of W28h, `reports-2026-12-07/track-W28i.md`; 4290040c).  FINDING (EXECUTED,
  `checks/Ska/MeanForkCheck.lean`, 14 s): when `+sound` holds of both branches of a `%6` for a soft bond's need,
  `+fork` forks the bond and `+fork-need`'s join takes the registers of the need as parameters; after a split
  by a cons in the trap the entry keeps a `req` (180 / 108 entries, `sndS` / `sndN`).  So `MeanParFree` over
  every register of the need is FALSE as a global fact.  `MeanBad` is NARROWED to the need's root (`NRoot`)
  and the sources of `req`, all that `rub` can be (`softConsM_reg` now answers `NRoot`), never a parameter
  on the witnesses.  O30's walk GENERALIZED over a parameter clause (`ABQ C`, `abqT_of`, `SubC`;
  `ab_softDone` unchanged, its `True` instance; `abT_of` kept as a two-line instance for C9c's caller).
  New: `abReq_softStart` (`Ska/TotInvFinish.lean`), `meanParFree_softDoneL`, `meanRubOk_softDone`
  (`Ska/MeanSafeOf.lean`): `SoftEmitAsk` is now `MeanParFree` and `MeanReqFree` of the ONE state where
  `+soft-done` starts, per `%mean` entry with a `req`.  OPEN (W28j): those two as run facts.
  `full17_linked` byte-identical.
`downPar_finishLFCS2_treap` (`Ska/DownParFinOf.lean`) now asks: `RunEndDPV` (C-track dataflow, OPEN, C9d's),
`SoftEmitAsk` (C-track dataflow, OPEN, narrower: the two facts above; EXECUTED, nothing fails), `ArgNoKey`
(EXECUTED), and the run premises `RunPre`, `SoftCases`, `CovNode`, `BakeRegs`.  (`hKp` was wired away by the
coordinator, 36bafbb1.)
- `hsame` AND `hforl` THEOREMS AT `DI`; THE STACK-LEVEL FIELDS (track C9c, 2026-12-07, continuation of C9b,
  `reports-2026-12-07/track-C9c.md`; e5dec762).  FINDING: C9b's "one premise per field" works for `neutral`
  only.  `KUStepsI` takes a class `C` (default `NC`) and a flag `Sk`; the goal-stack `same` is at `NCR = NC ∧
  RGK` (every one of its 35 call sites keeps `RG` unconditionally); `+forl` is a stack-level field with the
  pre `ForlAt` (the run proves it: `collapseLazyAtomLS_forlAt`); the soft `ask` / `move` are off for the
  stack run (`Sk := False`) and the asks sit at stack-level fields (new `collapse`, `kerf`, `lazyShut`,
  `mede`, `softBond`).  `di_same`, `di_forl`.  "Head reaches key" is NOT yet in `DI` (`rg_forkL` keeps only
  blocks off the tree's entry labels, and a moved soft entry's key is a bond entry label).  Mechanical
  binder fixes in `TotInvGenRun`, `TotInvSoftReq`.  OPEN (C9d): the key clause, the soft asks, `hforkSure`,
  the tree steps, `hjoin`, `+sect`; `RunSoftKeyR` (executed).  `full17_linked` byte-identical.
- ONE RECURSION OVER `+soft-cut`; `MeanRubOk` FROM TWO GLOBAL FACTS (track W28h, 2026-12-07, continuation of W28g,
  `reports-2026-12-07/track-W28h.md`; 7f03e55d .. 4f6ce43d).  New `Ska/SoftCutTops.lean`: `softCutM_tops` /
  `softCutsM_tops` (each top is the source with the whole need, or a register the cut took with a part of the
  need): `softCutM_nd`, `softCutsM_nd`, `softCutM_reg`, `softCutsM_reg` are its instances, statements
  unchanged (C6's `softCutM_sub` can be one too).  New `Ska/MeanSafeOf.lean`: `meanRubOk_of` (`MeanRubOk`
  from `MeanSafe`: no register of the need and no `req` source is a real or virtual parameter below `out`),
  `meanSafe_of` (`MeanSafe` from `MeanParFree`, `MeanReqFree` and `out` not reaching the head).  FIRST TEST of
  the `%mean` path with an old `rub` (`checks/Ska/MeanRubCheck.lean`, 76 s: 849 formulas x 3 final needs x 2
  `+sound`s, 2,234 + 514 `%mean` calls with tries, 1,736 + 468 with an old `rub`): nothing fails.  OPEN
  (W28i): the two facts as run facts; a risk to test first (a fork of a soft bond making a need register a
  join parameter).  `full17_linked` byte-identical.
- ONE `+sure-loop` FOR ALL; `softDone` / `DFCoEnd` IN THE VIRTUAL FORM; `+soft-cut`'s FACTS (track O49e, 2026-12-07,
  continuation of O49d, `reports-2026-12-07/track-O49e.md`; 1bd396a2 .. 76f76521).  `raw_sureLoop` / `raw_sureNone`
  (at `SI`) are `raw_sureLoopP` / `raw_sureNoneP` at `Xstd` through `sureLoopG_spec` (statements unchanged; the
  generic loop moved into `RawInvKern.lean`; the third induction and four `SI` copies gone, net -239 lines).
  The virtual form (`Post`, `vOpsL`: each soft head reads its req sources, then defines its req registers,
  after its body, with no soft kills) for `DFStages.softDone`'s premise and `DFCoEnd.orphan`; `DFCoEnd.unp`
  covers the req registers; `DefFirstRunCheck` stages 19-21: 0 failures; `coerce_live`, `dfStages_coerce`
  re-proved; `AskGrow` takes the asks' sources; `liveK_sim` replaces `liveK_move`.  New
  `Ska/DefFirstRunSoft.lean`: `softCutM_scut` (O49d's three facts about `+soft-cut`).  OPEN (O49f):
  `softDone` (the induction, the tries), `pes`, `DFRunEnd`.  `full17_linked` byte-identical.
- `CoerceSoftV` A THEOREM; `hfork` FILLED; `NC` CARRIES `FreshNJ` (track C9b, 2026-12-07, continuation of C9,
  `reports-2026-12-07/track-C9b.md`; 2c680fa8 .. 6e62fde8).  `CoerceSoftV` EXECUTED first
  (`checks/Ska/CoerceSoftVCheck.lean`, 6 s; 21 / 58 / 17 entries get new req needs), then proved
  (`coerceSoftV_of`); FINDING: C9's statement is unprovable from the model (`+sure-require-look` may put a
  fresh register into a req need; the corpus never does): restated with a fresh-register disjunct,
  `DownParV.of_lt` drops those registers through `DI`'s `ArgLt`.  `runEndDPV_of` moved to
  `Ska/DownParVRunCoerce.lean`; it now asks `RunSoftKeyR` (every soft entry's head reaches its key at
  the run's end; EXECUTED at the 483 compiles) and the bundle.  `di_fork` fills `hfork` (`ArgLt` after
  `+fork` from `fs_forkL`); the calculus's `NC` carries `fnj : FreshNJ` (moved to `Ska/FreshNJ.lean`);
  `di_neutral`, `di_new`.  Shared `Ska/RunTotalSrc.lean` generalized (`kcsB_coerceLazyLS` at any invariant
  over a labelled node predicate, `kcsP_sureLoopS` asks `hask` at the node's label).  OPEN (C9c): `hsame`
  (calculus context), `hforkSure`, the tree steps, `hjoin`, `+sect`.  `full17_linked` byte-identical.
- `MidKeeps` FALSE AS STATED: A COPY DECISION IS NO EXCLUSION (track O50d, 2026-12-07, continuation of O50c,
  under the stop rule, `reports-2026-12-07/track-O50d.md`; cd85f12e, e5ecd462).  `witCopyRelay` (8 blocks,
  executed: `midCls 2 = 4`, and argued by hand against the Prop): `ExN`'s decided clause reads `Src` at
  `pz = false`, and a COPY decision (a join parameter fed known registers) is no `Src`, so the edge it
  decides is never excluded; a relay on that side is a COPY kid before `+remove-empty-middle`, the pass
  sends the test straight to the bad block, and after it nothing is excluded.  `witCopyRelayLoop`: the
  same shape as a raw straight with `TotInv`, the raw robust kids and `RubLoop`: the form holds raw,
  after `+remove-hops` and `+remove-useless-branching`, and is lost at the first middle step.  On both the
  model's `+alias` DROPS the bad block: `ReadsLoop` stands, the kid form misses a kind of decision.  The
  stop rule fired, no premise added; the user: "Proof decisions are on you"; the coordinator's decision:
  refine with `Src.copy` (O50e), and if the refined form breaks, keep `ReadsLoop` as a named premise (a
  top change, the user's).  Guards: 7 in `checks/Ska/KidMidRelayCheck.lean`; docstrings of `MidKeeps`,
  `readsLoop_of_robust`.  `full17_linked` byte-identical.
- `UnaryFacts` MAPPED AND ASSEMBLED (track U1, 2026-12-07, `reports-2026-12-07/track-U1.md`; 07062378 ..
  028a9eb5).  `finishLUCH` is `toStraightF` = `finPes _ ~`, so every END lemma of the soft finish applies as
  is and no RUN lemma (over `runLCS2`) does.  `Raw.totParts_finishLUCH` (`Ska/TotInvUnary.lean`):
  `ParNodup` (new `parNodup_of_gxd`), `DefOnceR` modulo ONE count `GXD (keyDK _) g []` (which also gives
  `DefUniq`, `KeyDefFree`); `DownPar` modulo the count, `DownPar` and `ArgNoKey` of the state (`RawSt` a
  theorem, `runLUSt`); `DefFirst` modulo `NoDefLive (unpM g) o`; `ReadsLoop` an instance of
  `readsLoop_of_robust`.  `Glue.totFacts_finishLUCH`, `Glue.UnaryEnd`, `Glue.unaryFacts_of`
  (`Glue/UnaryFactsOf.lean`): `UnaryFacts` from `UnaryEnd` (`Raw.LUEnd`'s four facts at the state `runLCH`
  plus `+kerf` hands to `+to-straight`, EXECUTED at 346 states: `checks/Ska/UnaryEndCheck.lean`, 5 s, not
  vacuous; the robust kids and `RubLoop`, executed) and the global `MidKeeps` (`NaryFacts`' premise too).
  FIRST BLOCKER: no run lemma reaches `runLCH` (`kurs_run` lacks `callL` / `callDM`, `meanH`,
  `sixNextLC`, `finM` at a measure; the calculus files: after C9b).  Not wired into `direParts_of`.
  `full17_linked` byte-identical.
- ONE `+sure-loop` LEMMA; THE TRY CHAINS' LIVENESS (track O49d, 2026-12-07, continuation of O49c,
  `reports-2026-12-07/track-O49d.md`; 22f5cc6f .. daf8411a).  `sureLoopG` (`Ska/RawInvCoerceP.lean`:
  `+sure-loop` over any state with the leaf and the move as parameters, `SureLoopOK`, `sureLoopG_spec`):
  track D's `raw_sureLoopP` / `raw_sureNoneP` and O49c's `coR_sureLoopS` / `coR_sureNoneS` are its
  instances, statements unchanged (the third copy `raw_sureLoop` in `RawInvKern.lean`: O49e).  New
  `Ska/DefFirstRunTry.lean`: `tryLoop_live`, `tryFold_live` (a register live at a try chain is tried, live
  at `fail`, or live at `o` and of no tried need); `opsRF_reads` generalizes `not_opsRF_of_reads`.
  FINDING: `+soft-emit` reads every req source at its soft head, so the `softDone` premise is too weak;
  the SOURCE-READ form holds (`DefFirstRunCheck` stages 16-18, 0 failures, 139 of 501 compiles with a
  req): `DFCoEnd.orphan` and `softDone`'s premise take it (O49e).  OPEN: `softDone`, `pes`, `DFRunEnd`.
  `full17_linked` byte-identical.
- `MidKeeps` SEARCHED, NO WITNESS; `mid_bad` (track O50c, 2026-12-07, continuation of O50b, under the
  coordinator's STOP RULE, `reports-2026-12-07/track-O50c.md`; 4eef84dc .. 4ceac301).  ONE
  `+remove-empty-middle` run directly on maps with `TotInv` and the robust form: hand witnesses with
  relays on up to two edges (5,351 maps, 472 with side merges), 250,000 random maps, 7,130 relay
  mutations of random maps meeting the premise, the corpus at every middle step (2,184 steps, 55 with a
  bad block, 13 changed, 13 kept): nothing lost; the stop rule did NOT fire.  PROVED: `Compiler.mid_bad`
  (a bad block after the pass is bad before, or a jump of it reaches a bad bypassed block: `rewriteHop`
  moves a read up).  `checks/Ska/KidMidRelayCheck.lean` (12 s: `witRelayPar`, `witReadUp`, the 112
  one-relay variants of the three twin witnesses).  OPEN (O50d): `MidKeeps` (`KSim`'s block-to-block map
  cannot describe redirected edges).  `full17_linked` byte-identical.
- `SoftEmitAsk` (a) DISCHARGED; `MeanRub`'s `rub < re` HALF (track W28g, 2026-12-07, continuation of W28f,
  `reports-2026-12-07/track-W28g.md`; b01a84d7 .. dfef0547).  `RunT` and `SixT` take `BGX` (`BG ∧ GX`) where
  a run starts (`Up.bgx`, `HF.of_bgx`, `bgx_gen0`; `bg_gen0` / `gx_gen0` moved into `RunTotalCases.lean`;
  `Glue/Answers17.lean`: `bgx_gen0` at its two call sites, mechanical); `SoftEntG` gains `kl`, `hd`, `conf`,
  `SoftEntP` gains `nb`; `SoftRegApart` over the whole `SoftLab` (the epilogue included, `meanS_ret`), so
  `softDonePre_of` discharges (a) of `SoftEmitAsk` entirely; `SoftLabN` removed.  `meanRub_of` (`softCutM_reg`,
  `softCutsM_reg`, `softConsM_reg`, `softDoneL_re`).  OPEN: `MeanRubOk` (the `OkAt` half; vacuous on the
  corpus: no `%mean` call has tries; needs a per-entry SSA field made in `meanS_ret`).  GENERALIZE debt:
  `softCutM_reg` repeats `softCutM_nd`'s recursion (`Ska/TotInvSoftDone.lean`).  `full17_linked` byte-identical.
- `RunEndDPV` FROM THE GOAL-STACK CALCULUS (track C9, 2026-12-07, `reports-2026-12-07/track-C9.md`;
  a96eb357 .. e7b49de2).  `runEndDPV_of` (new `Ska/DownParVRunEnd.lean`): `RunEndDPV` from a `KUStepsGS`
  bundle at `DI` (`Ska/DownParVRun.lean`: `DPV` at `softV` plus the stack's trees with riders) and
  `CoerceSoftV`; the 7 `GFam` laws proved (`gFam_DI`), the `DPV` part of `hfork` (`di_fork_dpv`,
  `Ska/DownParVRunFork.lean`); every other field and `CoerceSoftV` OPEN.  FINDING, fixed in the calculus:
  `+sect`'s field took the `cond` snapshots `cb` / `cw` untied to the ghosts, so no invariant reading
  `cond` could fill it: `KUStepsG` gets a relation `Ck` (default `True`) with laws `rst`, `ckAny`, `sect`
  takes `Ck γ1 cb` and `Ck γ0 cw`, both `%6` branches start through the generalized `kur_reset`, `cb` read
  by `kur_getCondEq`; `kuStepsGS_of` at any `Ck`, every old statement at `Ck = True`.
  `downPar_finishLFCS2_treap`'s `hD` is `runEndDPV_of Kd γ hco`.  `full17_linked` byte-identical.
- `hKp` A THEOREM AT THE NEED `finPes` READS; `ArgNoKey` EXECUTED WITH ITS RUN INVARIANT (track K2, 2026-12-07,
  `reports-2026-12-07/track-K2.md`; 74d41d1b, f0f794a7).  New `Ska/TotInvPesKey.lean`:
  `Raw.keyDefFree_pesSt_treap` (`+coerce-soft` keeps `KeyDefFree` at `(bake nedFinal).1` of `FinStages`, from
  `SoftCntSt` and `BakeRegs`).  FINDING: the premise as written (every need) is FALSE:
  `Raw.not_pesSt_anyNeed` (a key `k < re` of `cond` and `+coerce-soft` at `NeedOrd.this` of `Need.pair
  (Need.this k) Need.none` defines `k`; 149 of the 483 `FinState`s have such a key): restate `hK` of
  `downPar_finishLFCS2` over `FinStages` (two small edits in W28g's files, checked in a scratch copy; a
  narrowing, done when W28g lands).  `ArgNoKey` stays a premise: `checks/Ska/ArgKeyCheck.lean` (6 s)
  executes it with `ValNoKey`, `CondBelow`, `ArgLt` at the run's end and the `FinState` (0 failures); the
  cond-free `ArgDN` fails at 160 compiles; the calculus cannot carry it as is (`NC` has no `cond` clause,
  the invariant fields are at `noD`, `KUForkI.sect` / `.fork` at any snapshots).  `full17_linked`
  byte-identical.
- `HotKeeps` OUT: `DireParts.unaryKeeps` ASKED ONLY AT `hot = A 0` (track T3b, 2026-12-07,
  `reports-2026-12-07/track-T3b.md`; 7397163d, 93584dc3).  A NARROWING of the top's `hD` (the text of
  `full17_linked` unchanged): `unaryKeeps : UnaryKeeps Ar OptTotal (fun st b => UnaryRun Ar st b ∧
  st.hot = A 0) KeyScc` (was at every `UnaryRun Ar` pair).  Threaded: `DireParts.at` at `W ∧ hot = A 0`;
  `cmp_good`, `direPokeAt` from their own `hh`; `fullPokeAt` by `hg.hot` (the mid state keeps `hot`; K's
  `pokeModel_fullGood6K` instantiated at `W ∧ hot`); `fullStep9` passes `hU`; `unaryAtR_of`
  (`Glue/Assemble16.lean`) generalized to `UnaryRun ∧ (hz = true → hot = A 0)` (the old statement at
  `hz = false`), `unaryAtS_of` at `UnaryRun ∧ hot = A 0`.  `direParts_of` asks `UnaryLink`, `NaryLink`,
  `UnaryFacts`, `NaryFacts` only; `HotKeeps` and its two lemmas kept as the statement of what a `%jets`
  poke would add.  `full17_linked`'s statement word for word.
- `+compile-unary` WITH HOT JETS; `HotKeeps` IS `PGood9.hot` (track T3, 2026-12-07,
  `reports-2026-12-07/track-T3.md`; 2df63a08, df3faf59).  TEST FIRST (`tools/hoon/hotunary.hoon`): after a
  `%jets` poke the real compiler makes 2,710 whole-subject compiles at `jets-hot ≠ ~`, 627 through a hot
  ring (each differing from the `jets-hot = ~` compile and equal to a fresh compile at the state's
  `jets-hot`); `%dire` at 1,356 keys in two modes, no crash, `+optimize` returns on all 5,428 cache
  straights; `checks/Ska/HotUnaryCheck.lean` (30 s): the seven `TotInv` clauses and the `ReadsLoop` twin
  on the 946 straights of at most 10,000 characters (362 whole-subject, 584 n-ary).  The Hoon difference:
  `+callee-need` (4635) answers `need.u.j` at a hot callee; in the n-ary pass `b-sur` (3998, 4493) is
  `[%none ~]` and `+inlined` (3345) does not inline a hot callee; the existing models take it through
  their environment (`CallEnv.need`, `ShapeX.jet`, `inlinedM`'s `hot`), so no `hotP` copy.  BUT no pair
  the top reaches is such a run: `PokeReach` admits no `%jets` poke (`unaryRun_hot`, `hotKeeps_of_reach`,
  `hotKeeps_of_good9`): `HotKeeps` asks only `PGood9.hot`, which the top has only through `hD` (T3b
  narrows `DireParts.unaryKeeps` to `hot = A 0`).  `full17_linked` byte-identical.
- `SoftEmitAsk` (a) BUT THE `%mean` EPILOGUES (track W28f, 2026-12-07, continuation of W28e,
  `reports-2026-12-07/track-W28f.md`; f173928d, f8139125).  `SoftEntG.hl` stated at `c.last + 1`;
  `SoftEntG.hf : HF g (c.last+1) c.head`; `SoftHeads` / `SoftPend` carry `BG` and the per-pair
  `SoftRegApart` (no entry's region reaches another entry's head, `last` or `plain`), made at `+soft-new`
  (from `NoInto`) and `+soft-bond`, kept through `FrOff.old` (new field `FrOff.gr`); `softEnt_fin` gives
  it where `+soft-done` starts and `softDonePre_of` (now also asking `tapS`'s keys once) discharges (a)
  except at the epilogues of earlier `%mean` entries (the soft run's invariant does not know which entries
  existed before the `%mean` sub-run).  OPEN (W28g): `BG ∧ GX` where every run starts, three per-entry
  fields, the epilogue pairs; `MeanRub`.  `full17_linked` byte-identical.
- THE PER-GOAL GHOST IN THE RUN CALCULUS (track G1d, 2026-12-07, continuation of G1c,
  `reports-2026-12-07/track-G1d.md`; 0108d48f .. 830ed64a).  `kur_postI`, `kur_exI`; every stack element
  carries a ghost (`GEl S Γ`: goal, riders, ghost); `kurs_run : ∀ K nm sup R γ Gs, kurRG GenSf.g IG R γ Gs
  (runLCS2 ..)`; every sub-run is taken in a frame (`kurRG_frame`: `enter` picks its ghost at the state
  where it starts, `leave` gives the caller's back; all 28 recursive calls of `kurs_run` go through it);
  `%6`'s branch runs start from a fresh ghost (`reset`, `kur_reset`: added to G1c's design so that
  `sect` / `join`'s `γ0 γ1` are exactly `condSite_of_runs`'s `s0 s1`); `GFam` has 7 laws (`enter`,
  `leave`, `reset` new).  Every present statement is the instance at `Γ := Unit` (`kurR` at `γ = ()`; 6
  external callers pass `[] () []`).  Consumers: C9 (`RunEndDPV`), O49e (`DFRunEnd`).  `full17_linked`
  byte-identical.
- `RubLoop` WAS NOT ENOUGH; `RubSafe` RESTATED; THE ROBUST KIDS THROUGH `+remove-useless-branching` (track
  O50b, 2026-12-07, continuation of O50, `reports-2026-12-07/track-O50b.md`; 9a722206 .. 9e126b6e).
  FINDING: O50's `RawLevelOneReads` with its `RubLoop` is false again (`checks/Ska/KidUndTwinWitness.lean`,
  `witUnd`: `TotInv`, a raw level-2 kid, O50's `RubSafe` at every map; its twin test is decided at no
  level but its second side is also reached from another block; the pass merges the twins' knowledge and
  the model's `+alias` keeps the bad block).  `RubSafe` RESTATED (name kept): the pass drops no jump of a
  reachable block (EXECUTED on the corpus: it changes 151 reachable tests, all with the same target on
  both sides; fails on most hand witnesses: a premise about real code; told to the user in one line,
  with the warning that this invariant has needed one more exclusion at each round).  PROVED:
  `Compiler.rubKeeps_robust` (on a `RubSafe` map the pass is a `KSim` at `id`: `Opt.rub_ksim`,
  `Opt.kidAtR_rub`); `KSim`'s crossing clause weaker (`FinSim`: jumps and test sides kept);
  `rawLevelOneReads_of_pass` / `readsLoop_of_robust` ask only `∀ fuel N, MidKeeps _ fuel (RobustKids N)`
  (`passKeeps_robust`).  OPEN (O50c, with a stop rule): `+remove-empty-middle` (`MidKeeps`).
  `full17_linked` byte-identical.
- `DefFirst` THROUGH THE SOFT `+coerce-lazy` (track O49c, 2026-12-07, continuation of O49b,
  `reports-2026-12-07/track-O49c.md`; 8db2061b, cea3d218).  `walkL_prepI` (`Ska/RawInvFinishX.lean`) walks
  a lazy tree's entries in any state monad with the step facts as parameters: track D's
  `coerceList_prepI` / `coerceLazyL_prepI` keep their statements as its `CM` instance, the soft walk over
  `CMS` is the other.  New `Ska/DefFirstRunCoerce.lean`: `CoR` (`refl`, `trans`, `mono`, `seq`),
  `coR_sureLoopS`, `coR_coerceLazyS`, `coerceLazyLS_flat`, `coR_coerceLazyLS`, `liveK_move` (a soft key's
  kill moves to its head, its only predecessor), `coerce_live`, `dfStages_coerce`.  `DFRunEnd` is now
  `DFCoEnd` after the top run: the orphan form plus four state facts (`defLt`, `unp`, `into`, `ent`),
  EXECUTED (`DefFirstRunCheck` stages 12-15, 0 failures at the 501 compiles).  Not generalized: track
  D's `CoI` (rests on `SIP`); flagged as a possible copy: `coR_sureLoopS` after `raw_sureLoopP` (O49d
  aim 0).  OPEN: `DFStages.softDone`, `.pes` (O49d), `DFRunEnd` (after G1d).  `full17_linked`
  byte-identical.
- `kurs_run` OVER THE GOAL STACK (track G1c, 2026-12-07, continuation of G1b, `reports-2026-12-07/track-G1c.md`;
  a995e38a, ff343d34).  `fork`, `forkSure`, `sect` split off `KUStepsI` into `KUForkI` (instances
  `kuForkI_ab`, `kuForkI_req` appended to `TotInvGenRun.lean`, `TotInvSoftReq.lean`); `KUStepsG` /
  `KUStepsGS` hold the stack-keeping steps (`same` / `sameS`) and one field per step that changes the
  top (`split`, `into`, `simpleNext`, `pastIf`, `lazyBound`, `copyAll`, `leaf`, `hop`, `forkSure`, `join`,
  `kerf`, `softBond`, `mede`), the laws `leap`, `drop`, `GFam.dup0`; `sect` leaves the `%pick` goal on
  top with the fork tree as a rider, `pastFork` acts on the first rider; every case lemma proved once
  over the stack, the old run the call through `KUStepsIS.toG Ki Kf`, `gFam_const`, `[] []` (6 call
  sites fixed); `kurs_run : ∀ K nm sup R Gs, kurRG GenSf.g IG R Gs (runLCS2 ..)` given `Fg : GFam IG`,
  `Kg : KUStepsGS`; `kuStepsGS_of` (a consumer's checklist: 4 `GFam` laws, one `KUStepsIS` per stack,
  20 step premises, 2 laws).  OPEN (G1d): the per-goal ghost (design in the report, 7.2), which
  `DFRunEnd` and `+sect`'s relational post need.  `full17_linked` byte-identical.
- `RawLevelOneReads` WAS FALSE; RESTATED WITH `RubLoop`; THE ROBUST KIDS THROUGH `+remove-hops` (track O50,
  2026-12-07, `reports-2026-12-07/track-O50.md`; 837ccd66 .. d1f804f5).  FINDING: O48b's `RawLevelOneReads`
  is false in both forms (`checks/Ska/KidHopTwinWitness.lean`): `witMeetTwin` (with twins, the hypothesis
  through `kidAtR_of_deadN`) and the new `witHopTwin` (twin-free: `witMeetTwin` with each twin one hop
  down; `+remove-hops` makes it `witMeetTwin`); both have `TotInv` and the model's `+alias` keeps the bad
  block on the loop's output: a test decided toward its second side has equal sides (or gets them when
  hops merge), and `+remove-useless-branching` (`rubTwo`) hops it to its first, dead, side.  RESTATED:
  `RawLevelOneReads` also asks `RubLoop` (`RubSafe` at every map handed to that pass; EXECUTED: the 9
  hand witnesses where `aliasReads` holds, not the 2 above; vacuous on the corpus, 2,184 maps, no twin
  test).  PROVED: `KSim.src`'s `param` case (`hpar`, `Src.mov` at merged joins), `KSim.noBack`
  (`kh_ksim`), `KSim.keptLift`, `KSim.deadHop`, `KSim.kidAtR`, `Opt.kidAtR_hops` (`+remove-hops` keeps the
  robust kids), `readsKept_of_kidAtR` (`readsKept_of_kidGate` its instance), `structLoop_inv`,
  `PassKeeps` (`structLoop_kidPass`, `PassKeepsKid` instances), `rawLevelOneReads_of_pass`,
  `readsLoop_of_robust`.  EXECUTED: the robust form with twins at every pass of the corpus (7,628 maps,
  0 failures).  OPEN (O50b): `+remove-useless-branching` on a `RubSafe` map and `+remove-empty-middle`
  keep the robust kids.  `full17_linked` byte-identical.
- OLD REACH DOES NOT GROW OVER THE WHOLE `+fork`; THE GROWTH FIELD `OldF` (track W28e, 2026-12-07,
  continuation of W28d, `reports-2026-12-07/track-W28e.md`; 784c764a .. 4780d603).  `Ska/RunTotalReach.lean`:
  the mutual `sr_forkLoop` / `sr_forkForks` / `sr_forkBonds`, `sr_forkL`, `forkL_oldReach`.  The field
  `UpP.old` / `FrOff.old : OldF g g'` (from an old label whose region from `L` has no hole, the region
  stays hole-free and reaches no old label it did not), gated on the index `(∃ g0, P g0) → BG g → ..`;
  the four fork-entry lemmas run at a new index `NoF`, `forkL_ret` (statement unchanged) gets the field
  from `sr_forkL` and `oldF_of_simR`; `UpP.frOff`, `UpP.fr`, `Up.weak` take the index witness as an
  auto-parameter (no change at their ~110 call sites).  FINDING: W28d's per-step `∃ N, SimR N g g'` fails
  at `sixNextSimpleT` (`+fork-sure` lifted alone writes the kids, old labels for that step); `OldF` lets
  a write at a hole go free and composes by `trans`.  OPEN (W28f): the per-entry and per-pair
  `SoftHeads` fields, `SoftEmitAsk` (a), `MeanRub`.  `full17_linked` byte-identical.
- `DefFirst` THROUGH `+to-straight`; THE STEP FRAMES (track O49b, 2026-12-07, continuation of O49,
  `reports-2026-12-07/track-O49b.md`; 8d78d342 .. cae75d0f).  O49's `SoftK` dropped: the forms are over C8's
  `softV` (`lf_softAsk` through `softV_mem`; generalize, do not copy).  New `Ska/DefFirstRunStraight.lean`:
  `toStraightF_keep` (both paths of `+to-straight` are one renaming `G ∘ unproxy cond`, `G` injective:
  `renReg` on a run, the final map on the map path, `mapBlocks_ren` through the `EndV` combinators),
  `live_keep`, `defFirst_toStraightF`, `defFirst_finPes`; `defFirst_finishLFCS2_of` takes `RunLFSt` (a
  theorem on treaps), so `defFirst_finishLFCS2_treap` asks `DFRunEnd` and `DFStages` (`coerce`, `softDone`,
  `pes`).  `LFrame` over `JmpLt` at old labels with `bo` growing (a parameter, not a copy): `lframe_of_same`,
  `lframe_emit`, `lf_proxy`, `lframe_softBond`.  OPEN: `DFStages.coerce`, `.softDone`, `.pes` (O49c),
  `DFRunEnd` (after G1c).  `full17_linked` byte-identical.
- THE GOAL STACK WITH RIDERS; THE BINARY CASES OVER IT (track G1b, 2026-12-07, continuation of G1,
  `reports-2026-12-07/track-G1b.md`; 03083136 .. 9f92446d).  Stack elements carry RIDERS (`GEl S`: trees
  merged at the target of the run on top; chosen over ignoring pending roots, because C8's `DownParV`
  reads a pending tree's root and O49's (LCO) reads no pending tree): `kurRG π I R Gs` runs from
  `I ((goal, R) :: Gs)` to `I ((x.goal, R) :: Gs)`; `GFam` (`perm`, `swap`, `shelve`); `KUBinI` over the
  stack (`past`, `copy`, `tail`; `emit` renamed `tail`); `kum_bin` moved into `RawInvCLKURun.lean` over
  the stack, `kur_bin` its instance; `kur_tail` over the stack; every caller green at the constant
  family.  OPEN (G1c): `kurs_run` itself over the stack (split `fork` / `forkSure` / `sect` off
  `KUStepsI`), O49's per-goal ghost, `+sect`'s relational post.  `full17_linked` byte-identical.
- OLD REACH DOES NOT GROW: THE SIMULATION `SimR` (track W28d, 2026-12-07, continuation of W28c,
  `reports-2026-12-07/track-W28d.md`; 0a343f9d .. 5a61dcbe).  `Ska/RunTotalReach.lean`: `SimR N g g'`
  (each label of `g'` mapped to one of `g`: the identity on old labels off `N`, every jump of `g'`
  matched by a path of `g`), `SimR.old_reach` (a path of `g'` between two old labels is one of `g`),
  `simR_frame` (every step but `+insert-hop`), `simR_insert` (`+insert-hop` closing a fork entry's
  chain), `trans`, `congr`, `grow`, `hcl`, the fork primitives as runs, `sr_forkNeed`.  FINDING: no
  per-step field works (`+insert-hop` alone makes new reach between old labels).  OPEN (W28e): the
  whole-`+fork` theorem, the `UpP` field, `SoftEmitAsk` (a), `MeanRub`.  `full17_linked` byte-identical.
- THE `%mean` ORPHAN IS HARMLESS (track T4, 2026-12-07, TEST ONLY, `reports-2026-12-07/track-T4.md`;
  e98c19f1, 0d12e3d0).  The user asked whether O49's orphan is a bug in the `%mean` handling.  It comes
  from `+fork-need` / `+fork-sure` (6010-6028), which emit both kids' hops before either branch is
  compiled; the yes branch `[0 0]` is compiled by `+bomb` (3915, 6608), which drops its lazy need, so
  its kid's register has no definition; `+fork`'s dispatch `brz` (6164-6166) tests a proxy of the `%6`'s
  own `brn` register, so the kid is reached only with the value that crashed.  Not specific to `%mean`
  (a `ream` compile with no hint shows it).  `tools/hoon/meanorphan.py`: over 1,518 straights, 233 have
  an orphan before `+optimize` (388 hops: 275 with no static path, 113 with contradicting tests, 0
  feasible); after `+optimize` none (`+alias` folds the second test, 8812-8826).  If raw code should have
  none: pass `~` in the kid hops of a `+bomb`ed branch (4220-4227), the author's call.  No Lean file.
- `DefFirst` AT THE FINISH FROM A RUN INVARIANT AND THREE STAGES (track O49, 2026-12-07,
  `reports-2026-12-07/track-O49.md`; e7db0fa7 .. e21732bc).  TEST FIRST (`checks/Ska/DefFirstRunCheck.lean`,
  the full sweep in about 70 s): at every sub-run of `runLCS2` and every finish stage of the 501
  registered compiles, "no defined register live at the goal's target" holds but does not compose;
  track D's `LiveC` modulo `unproxy` fails at 14 / 70 / 20 / 8 records (a soft callee register read by
  the plain block, defined by `+soft-emit` at the head after the run); with the soft kills 2 `%mean`
  failures remain, ORPHANS (a register nothing defines, passed on a path an earlier test makes
  infeasible: block `7` hops to `10` with `r2`; harmless for `DefFirst`); (LCO) = with orphans allowed:
  0 failures.  `Ska/DefFirstRun.lean`: `defFirst_finishLFCS2_of` (`DefFirst c.blocks` from `DFRunEnd`
  and `DFStages`), `noDefLive_prep`, `noDefLive_addOps`, `noDefLive_unpM_addOps`,
  `needOrdAllocRegs_blocks`, the frame `LFrame`, `LF`, `LF.bind'`, `lf_softAsk`, `lf_liftS`.  OPEN:
  `DFRunEnd` (needs G1b's goal-indexed run with a ghost set), `DFStages.straight`, `.coerce`,
  `.softDone` (O49b).  `full17_linked` byte-identical.
- THE RUN CALCULUS WITH A POST-INVARIANT AND A GOAL STACK (track G1, 2026-12-07,
  `reports-2026-12-07/track-G1.md`; de9e2fee, de787687).  `kurT` / `KeepI` take a post-invariant `J`
  (default `I`); `kur_bind` composes it (13 binds name `J₁`); `kurR` is an abbrev of `kurRG π I Gs rp`
  (a run from `I (goal :: Gs)` to `I (x.goal :: Gs)`) at a constant family and `[]` (its 39 uses
  unchanged); `GFam` (`perm`), `KUStepsGS` (8 step fields over the stack), `KUStepsIS.toG`;
  `kurs_sixNextFork` runs over the stack (branch 1 over branch 0's goal, branch 0 over branch 1's
  result).  `Ska/RawInvCLKUStack.lean`: `NonEmptyG`, `kurs_sixNextFork_nonEmpty`, `kuStepsGS_of` (a
  consumer's checklist).  OPEN (G1b): `kurs_run` over the stack (about 15 case lemmas), `+sect`'s
  relational post, the pending-tree design (riders chosen).  `full17_linked` byte-identical.
- THE PARAMETER RULE: A `~` ARGUMENT AGREES WITH EVERY FACT (tracks O48 and O48b, 2026-12-07,
  `reports-2026-12-07/track-O48.md`; b38f25b5 .. 042903b2; O48 was stopped by the user and continued as
  O48b).  `+param-info` skips an edge passing `~`, so `+alias` decides a join parameter's test from the
  other edges (O44's four real straights).  EXECUTED: `checks/Ska/KidParCheck.lean` (481 s) and
  `KidParRobust.lean` (seconds): the four straights, `wits10` raw and per pass (exactly where
  `aliasReads` holds), the corpus at every pass (7,628 maps, 535 bad pairs), O44's 400 smallest, a
  fresh search with calls (20,000 formulas, 115 straights): no failure.  STATED: `Src` gets a flag
  `pz` and `Src.param`, through `KidDirect`, `KidCopy`, `Knows`, `Guard`, `KidAt`; `KidAtR` (a kid with
  the rule, or no kept path, in every world excluding the value edges of any set of join parameters,
  the robust form); `kinv_param`, `kidAtR_dropped`, `kidAtR_mono`, `kidAtR_sup`, `kidAtR_of_deadN`.
  `RawLevelOneReads`'s raw hypothesis is now `KidAtR` (weaker; name kept).  OPEN (O50): its
  preservation through the loop's passes.  `full17_linked` byte-identical.
- `hl` WHERE `+soft-done` STARTS; `downPar_finishLFCS2` WIRED ON TREAPS (track W28c, 2026-12-07,
  continuation of W28b, `reports-2026-12-07/track-W28c.md`; 69f9844e).  "Old reach is kept" is the field
  `UpP.reach` / `FrOff.reach` (`Comp.ReachK` over `Comp.RSince`: reach through blocks made since a
  bound `L`); `insertHop_ret` asks `o1` to reach `o2` through blocks made after `a` (given at its three
  sites: `forkLoop_ret` says each kid reaches the join's target); `SoftEntG.hl` made at `+soft-bond`;
  `Raw.softHl_fin`; along `+soft-done`'s loop `Raw.hl_softDoneL` (K1's `wo_softEmit`) when the earlier
  entries' labels are off the path.  `softDonePre_of` asks `SoftEmitAsk` ((a) no label the head
  reaches before `last` is an earlier entry's; (b) `MeanRub`) in place of `hl` per entry.
  `Raw.downPar_finishLFCS2_treap` (new `Ska/DownParFinOf.lean`): `SoftEntEnd`, `SoftDonePre` but
  `SoftEmitAsk`, `SoftCntSt` (`softCntSt_of`), `KeyDefFree` (`keyDefFree_finState_treap`) from
  theorems; it asks `RunEndDPV`, `SoftEmitAsk`, `ArgNoKey` (executed), `hKp` at `pes ≠ ~` only, and the
  run facts `RunPre`, `SoftCases`, `CovNode`, `BakeRegs`.  `full17_linked` byte-identical.
- THE MAP OF `hD : DireParts`; `direParts_of` (track T2, 2026-12-07, `reports-2026-12-07/track-T2.md`;
  87b6f860, 797f47f8).  The two gates' straights come from three model finishes: the whole-subject
  `finishLUCH env.noRing` (both nomm kinds, through `ringsU` / `ringsH`) and `finishLFCS2` at `pes = ~`
  and `pes = some`; the cache part of `unaryKeeps` the same (`mono` kept, new `nary` pairs `FinForm`).
  `Glue/DireMap.lean`: `optTotal_finishLUCH`, `optTotal_unaryForm`, `optTotal_finForm`,
  `direParts_of` from five named premises: `UnaryLink`, `NaryLink` (the gates' links at `jets-hot =
  ~`: theorems at the top only THROUGH `hD`, so not yet a replacement), `UnaryFacts` (five clauses of
  the whole-subject straight, executed), `NaryFacts` (`SoftCntSt`, `DefFirst`, `DownPar`, `ReadsLoop`:
  executed; at the merge, 5489393b, the pessimized `DefOnceR` left it, a theorem since K1b), `HotKeeps` (`UnaryKeeps` at `jets-hot` not `~`: NOT linked, NOT
  executed, reachable by the `%jets` poke).  `checks/Ska/DireMapCheck.lean` (80 s): the seven `TotInv`
  clauses and `ReadsLoop`'s twin on 346 whole-subject, 275 ring-model, 501 plain and 909 pessimized
  n-ary straights: nothing fails.  Section 7: the rewiring of `hD` (a class `W` of pairs with `PGood6`,
  `InlEnt`, `AgreeE`) would trade `hD` for three named premises (a decision for the user).
  `full17_linked` byte-identical.
- THE PESSIMIZED FINISH: `DefOnceR` AT EVERY `pes`; `hO` GONE (track K1b, 2026-12-07, continuation of
  K1, `reports-2026-12-07/track-K1b.md`; b0ea7d77, 309a7a22).  Test first: `checks/Ska/FinPesCheck.lean`
  (12 s) executes the facts the proof uses at the 909 pessimized finishes of `DoneFinCheck`: nothing
  fails.  `kd_coerceSoftW` / `kd_coerceSoftM` count `+coerce-soft` at every `DAx` measure (input need's
  registers to the returned need's); `gxd_finStages` (`GXD keyDK` of the residual need `(bake
  nedFinal).1` at the state handed to `finPes`); `defOnceR_finPes`, `defOnceR_finishLFCS2(_treap)` at
  every `pes`; `optTotal_finishLFCS2_treap` / `totInv_finishLFCS2_treap` lose `hO` (now: `SoftCntSt`,
  `BakeRegs` (theorem), `DefFirst`, `DownPar`, `ReadsLoop`).  `BakeRegs` stronger (bounds the
  residual need's registers; still proved for `bakeNeed`); `DAx.bakedImm` counts out to the residual
  need; `FinState`'s body is `∃` of `abbrev FinStages`; `kd_tryFold` over any list with a need.
  Design (section 7): `DFam` cannot carry the goal (a measure is an additive count, `DownParV` and
  `DefFirst` are path facts): a post-invariant `J` in `kurT` and a goal stack in `kurR` / `kurs_run`
  (`GFam`), taken up by G1.  `full17_linked` byte-identical.
- `ArgLt` WHERE `+fork` STARTS; `SoftCntSt` A THEOREM (track W28b, 2026-12-07, continuation of W28,
  `reports-2026-12-07/track-W28b.md`; 12b6276f .. 42253bce).  `Raw.argLt_forkStart` (at the state after
  the `%6`'s `+re`, from `ArgC` at a state the run grew from: `argC_gen0`; C8's premise (iv) is its
  first conjunct), `Raw.argLt_of_up`.  `Raw.softCntSt_of` (new `Ska/SoftCntStOf.lean`, under `RunPre`,
  `SoftCases`, `CovNode`): `src` is W25's `softTop_fin`; `plain` from two new fields of the soft run's
  invariant, `SoftEntP.call` (at kin 0 `plain` holds the call-op into `pro`: put by `+soft-new`, kept by
  `FrOff`; `softNew_ret` takes `hcall`) and `SoftEntG.pne` (`plain ≠ head`).  `Raw.softDonePre_of`:
  `ArgLt` and `head ≠ last` proved; left per entry where its `+soft-emit` starts: `hl` (`head` reaches
  `last`: needs "old reach is kept" through `+insert-hop`) and `MeanRub`.  `full17_linked`
  byte-identical.
- `+fork` ADDS ITS RESULT TREES' VIRTUAL PARAMETERS; `CondSite` FROM THE RUN CLAUSE (track C8, 2026-12-07,
  `reports-2026-12-07/track-C8.md`; 115c58e1 .. fba2a067).  `FS` gets `kj` (every register from `R` on
  that a jump passes is a kids' register at that jump's label); C7's mutual induction generalized (its
  post gives `KW`: the kids' registers fresh, each at one label, from `forkNeedGo_spec`); `FS.dpvW`
  (with `NoCyc`); `downParV_forkL` takes `ArgLt g.blocks g.re` (named) and gives `DPV` at any `V'`
  within `V` plus the result trees (C7's statement at `V' = V`); `fs_forkSure`,
  `downParV_forkSureW`; the goal-stack form `downParV_forkStack` (`gTree`, `stackV`).
  `condSite_of_runs` (`noReach_old`, `noReach_frame`): `CondSite` at `+sect` from two named run facts,
  `RunCond` (C4's clause, executed) and `BodyKeep` for branch 0 (EXECUTED: bit 1024 of
  `checks/Ska/DownParCondCheck.lean`, nothing fails on the 483 compiles).  OPEN: `RunEndDPV` needs the
  calculus indexed by a STACK of goals (`DI Gs s`, `kurRG` with a relational post; interface in the
  report's section 7).  `full17_linked` byte-identical.
- THE RUN CALCULUS OVER A FAMILY OF MEASURES; `KeyDefFree` AT EVERY `FinState` (track K1, 2026-12-07,
  `reports-2026-12-07/track-K1.md`; f07d1e90 .. 07a84af7).  O41 3.1's `keyDK` plan built: `kurs_run`
  takes a family `Df` with `DFam`; in `%6` the first branch and `+sect` count at the member that
  remembers the snapshot `cw` (`kur_bindRem`); the old `kurs_run` is the instance at a constant family
  (`dFam_blind`, its 5 callers fixed, no copy).  `DAx`: `same` asks `KC` (`cond` kept), a field
  `proxy`, `sectThread` (and `KUStepsS.sect`) ask `KeysIn`.  `Ska/RawInvCLKUKey.lean`: `keyDK`,
  `dAx_keyDK`, `kuSteps_keyDK`, `keyDefFree_runLCS2`; `Raw.keyDefFree_finState` (from `SoftDoneCnt`,
  `BakeRegs`) and `keyDefFree_finState_treap` (from `SoftCntSt`); `du_coerced` at every family.
  `defOnceR_finishLFCS2(_treap)` and `totInv` / `optTotal_finishLFCS2_treap` lose `hK`.
  `KeyDefFree` at the `FinState` was already EXECUTED at all 483 compiles (`DownParSoftCheck`).
  Shared `Compiler/CompRunSoftLift2.lean`: `lazyAll_of`, `forksAll_of`, `bondsAll_of` generalized to
  any `S` (statements only).  OPEN: `pes = some` (K1b); `downPar_finishLFCS2`'s `KeyDefFree` premise
  takes `keyDefFree_finState_treap hC hB` (C-track's file).  `full17_linked` byte-identical.
- `LinkedLeft` LOSES THREE TOTALITY FIELDS; `ArgLt` WHERE `+soft-done` STARTS (track W28, 2026-12-07,
  `reports-2026-12-07/track-W28.md`; 669b08e1 .. 4bc88d1b).  The user approved the rewiring
  ("sure").  (1) `DoneItems` wired up: `Compiler.memFinS2_of_items` loses `hd`,
  `Glue.doneRunTotal_of_items` loses `h`, `oneAnsT_tab` / `finRestAns` lose `hW` (T1's `DoneItemsRun`
  is `Compiler.doneItems_of_run`).  (1b) `Glue/Linked17.lean`, one green commit per field:
  `LinkedLeft.naryReturns` goes (`finTabOK_of_left` fills it by T1b's `naryReturns_of_rest hD
  spRestReach17 hFG hL.rest`); `FinRest.ans` goes (`leaves_of_rest` reads T1's `finRestAns`);
  `LoopLeft.run` (`DoneRunTotal`) goes (`nestOwn_of_m2` proves it by `doneRunTotal_of_items`).  The
  text of `full17_linked` is unchanged; `LinkedLeft` is narrower.  (2) `Comp.ArgC` (jump arguments
  and `cond` sources below `re`; `ArgLt` alone is no step invariant: `+sect`'s thread passes `cond`'s
  sources) as the field `UpP.arg`; `Raw.argLt_softDone` (`Ska/SoftDonePreOf.lean`).  OPEN (W28b):
  `EmitPre` (`hl`, `MeanRub`), `SoftCntSt`, `ArgLt` where `+fork` starts as a stated theorem.
- `DoneItems` A THEOREM OF THE `%done` RUN: `MemFinS2` ASKS NO MODEL ITEM (track W27c, 2026-12-07,
  continuation of W27b, `reports-2026-12-07/track-W27c.md`; e08a8059, a021efcc).  (b) THE SWITCH:
  `OkUp m s s'` names the lifted step and asks the body frame `FrB (E ∨ HasT s)` of the run;
  `OkUp.up` / `OkUp.grow` / `LiftRet.ok` take the step's `FB` (one more argument per site, the tactic
  `fbany`); writes at a block the arm made before go into the `ok` set by `OkUp.grow` (`+mede`,
  `+kerf`, `+lazy-shut`'s test block; `CrashRet`, `medeLoop_ret`, `kernTail_ret`, `ShutRet`,
  `kernS_ret`, `lazyShutS_ret`, `collapseGate_ret`); `frB_copyAll`, `fb_runLCHR_leaf`; W27b's `NoInto`
  disjunct not needed.  (c): `SoftEntG.lastNil` (made at `+soft-bond`, kept by `SoftEntG.up` /
  `SoftHeads.up` along `FrB`; the soft head write off every `last` by `SoftEntG.ne`, `SoftDisjM`),
  `FrB.of_off`, `frB_fin` cut out of `emptyBody_fin`; `softRest_of_run` asks nothing;
  `Compiler.doneItems_of_run` (from `RunPre`, `SoftCases`).  Not wired up: `doneRunTotal_of_items`'s
  `h`, `memFinS2_of_items`'s `hd`, T1's `DoneItemsRun` all follow from it.  `full17_linked`
  byte-identical.
- STEP (a) OF FACT (1) OF `SoftRest`: THE BODY FRAME OF EVERY STEP (track W27b, 2026-12-07,
  continuation of W27, `reports-2026-12-07/track-W27b.md`; 56f8b177, 052bc347).  Additive, no
  statement changed: `FrB` and its primitives moved into `Ska/RunTotal.lean` beside `FrOff` (names
  kept); `Comp.FB E m` (every run of `m` has the body frame off `E`) with `bindF`, `ooF`, `emitF`,
  `copyTag'`, `insertHop'`, `jabBlock'`, `foldlM'`, the tactic `fbb`, `fb_kernLoop`;
  `Ska/RunTotalBody.lean` proves `FB` of the need steps, the four lazy walks (mutual, like
  `qm_copyLazyL`) and the arms (`fb_copyL`, `fb_splitL`, `fb_intoL`, `fb_forkL`, `fb_kern`, `fb_kerf`,
  `fb_medeL`, `fb_collapseGate`, `fb_sect`, `fb_pastL`, ...).  LEFT: (b) the switch (`OkUp m s s'`
  names the lifted step, one more argument per site; started on `dozreg/formalization-ska-e-wip`,
  does not build) and (c) `last.body = []` in `SoftEntG`.  `full17_linked` byte-identical.
- `NaryReturns` A THEOREM FROM `rest` AND `hD` (track T1b, 2026-12-07, continuation of T1,
  `reports-2026-12-07/track-T1b.md`; 7581c8e9 .. 4eae5a1d).  `Glue/NaryRest.lean`:
  `naryReturns_of_rest hD hS hFr hP` (the premises of its siblings `fin_of_rest`, `agree0_of_run`),
  `mid_of_rd` (the `UnaryRun` pair of an `Rd17` pair), `key_of_refS` (the key at `refS .. b` in either
  mode), `compileScc_of_ret` (the decode); `sccRet_of_left` cut out of `sccFinal_of_m2` once
  (`Glue/SccFinalTab.lean`, statements byte-identical), both read it.  No premise of its own: its
  totality is `rest`'s (`ans`, `loop.run`).  Not rewired: replacing `LinkedLeft.naryReturns` takes
  three edits in `Glue/Linked17.lean` and only drops a field (checked on a scratch copy).  `refS_key`
  and the `key` block of `answers17` are instances of `key_of_refS` / `mid_of_rd`, not yet folded.
  `full17_linked` byte-identical.
- FACT (2) OF `SoftRest` A THEOREM: NO `last` IS THE RUN'S ENTRY (track W27, 2026-12-07,
  `reports-2026-12-07/track-W27.md`; cd8969ca, 12925072).  `Comp.Into g x` (some block below the label
  counter leads to `x`) is kept by every step: a field `into` of `UpP` and `FrOff`, the frames of
  `+insert-hop` (`into_put`: `o2` takes `a`'s end), `+sect`, `+emir`, `+copy-tag`, `+set-tag`; and
  `+soft-bond`'s tagged key leads to `last` (`SoftEntG.into`).  `softRest_of_run` drops `hX` (by
  `runLCS2_done_noInto`) and asks fact (1) alone (every `last`'s empty body at the run's end).
  `Up.step`, `Up.put`, `Up.putSince` take the step's `Into`; `sectThread_ret` gives one more conjunct.
  FINDING: fact (1) is one global switch, not file by file (`OkUp` is read by the generic texts of
  `RunTotal*` and proved for the soft run in `RunTotalSoft`), and no frame on `Up` alone does it (the
  soft head gets ops while a block leads to it).  `full17_linked` byte-identical.
- `OneAnsT` (M2.4, THE LEAF `ans`) A THEOREM FROM `DoneItemsRun`; A RING CHANGES NO NEED (track T1,
  2026-12-07, `reports-2026-12-07/track-T1.md`; 1cf39c3c .. b0addc04).  `Glue/OneAnsTab.lean`:
  `ringBlindDone` (`memDoneMS2 env = memDoneMS2 env.noRing`, from R2's `runLCS2_ssim` and
  `needOrdAllocRegs_sim`: the docstring's "no lemma says that a ring changes no need" was outdated, so
  the ring Prop is proved, not executed); `oneAnsT_tab` (at a `doneT` bell the one-bell compile is a
  one-member `envDoneS2` at the empty state, `envFinT_ring`, so `doneRun_pre`, `runLCS2_done_some`,
  `oneRun_ginv`, `memFinS2_of_items`, `finishLFCS2_need` apply without a copy); `finRestAns` (the field
  `FinRest.ans` at every `PGood6` state with `jets-hot = ~`).  ONE named premise, `DoneItemsRun`
  (W26's `SoftRest` in closed form, EXECUTED by W21 and W24); with it at the top `loop.run` could go too
  (`doneRunTotal_of_items`).  `NaryReturns` is ASSEMBLY from `LinkedLeft.rest` and `hD` (route in the
  report, written by T1b).  Not rewired: `full17_linked` byte-identical.
- `SoftDoneCnt` FROM `SoftCntSt`; `DefOnceR` AT `pes = ~` ON NAMED PREMISES (track O47, 2026-12-07,
  `reports-2026-12-07/track-O47.md`; 723da986, 6bb624e0).  `Ska/RawInvSoftEmit.lean`: `gxd_softEmit`
  on every path of `+soft-emit` (no tries, `%tail`, `%call` with `pes` and the merge, the free path,
  `flag`, `%mean`), with the kin-0 merge and `emir plain` as ONE step (`gxd_merge`, exact by
  `sar_dc_put`) and the `%mean` epilogue as another (`gxd_epil`); `gxd_softDoneL` by induction (frame:
  `wo_softEmit`, `rg_softEmit`, `SoftApart`); `tapPot_le`; `softDoneCnt_of`, `softDoneCnt_treap`
  (`tapS` nodup was already W16's `tap_keys_nodup`).  `defOnceR_finishLFCS2` takes `hT`, `hN` and `hC :
  SoftCntSt` in place of `SoftDoneCnt`; new `defOnceR_finishLFCS2_treap`.  `SoftCntSt` is a NAMED
  premise (per entry where `+soft-done` starts: `¬ NMem ned src`, and at kin 0 `plain ≠ head` with the
  plain block defining `pro`), EXECUTED in `checks/Ska/SoftCntCheck.lean` (163 entries, 161 with req,
  65 of kin 0, none fails).  OPEN: the two fields in the soft run's per-entry invariant (W-track),
  `KeyDefFree`, `DefOnceR` at `pes ≠ ~`.  `full17_linked` byte-identical.
- THE BODY FRAME `FrB`; `SoftRest` FROM TWO RUN FACTS (track W26, 2026-12-07,
  `reports-2026-12-07/track-W26.md`; 6e0748d7 .. 3963d19b).  `Ska/RunTotalBody.lean`: `FrB E g g'` (off
  `E` an untagged old block stays untagged and keeps its body), its algebra, one lemma per primitive
  (`emit`, `re`, `setTag`, `emir`, `proxy`, `addOps`, `sureRequireLook`, a walk).  `SoftEntG.ne` (head
  and `last` two labels, C6's `EmitPre.ne`, from `+soft-bond`).  `frB_coerceLazyLS` (`+coerce-lazy`
  writes only at its root and the tree's tagged entries), `emptyBody_fin`; `softRest_of_run`: `SoftRest`
  from (1) every `last`'s empty body at the run's end and (2) no `last` the run's entry (neither yet a
  theorem: wiring `FrB` into `OkUp` is about 110 sites and 25 composite `_ret` lemmas).
  `kcsB_coerceLazyLS` repeats the walk of `Raw.kcsQ_coerceLazyLS` with node labels (to be folded into
  one when the O-track generalizes `kcsQ`).  `full17_linked` byte-identical.
- `+fork` KEEPS DPV; THE FINISH TAKES `SoftEntEnd` AND `SoftDonePre` (track C7, 2026-12-07,
  `reports-2026-12-07/track-C7.md`; f33dfeb4, 550a8102).  `Ska/DownParVFork.lean`: `F1`..`F4` as facts of
  `+fork`'s loop (`fs_pendHop`: `+insert-hop` at a pending entry keeps `DPV` and `RG`;
  `fs_forkLoop` / `fs_forkForks` / `fs_forkBonds`, `fs_forkL`), `downParV_forkL` (`+fork` keeps `DPV`
  from the state it starts in: `TreeV`, `V` below `re` and empty from `bo`, `ParLt`).
  `downPar_finishLFCS2` moved to `Ska/DownParVEmit.lean` and asks `hT`, `hN` (the `tapS` facts,
  theorems on treaps), `SoftEntEnd` (theorem) and `SoftDonePre` (executed; `ArgLt` open) in place of
  `SoftDoneDP` / `SoftDoneSt`.  `RunEndDPV` not assembled: the tree part of `DPV` depends on the goal,
  so the run calculus needs a goal-indexed invariant (`I goal s` before, `I x.goal s'` after), and the
  `+fork` step must add the result trees' virtual parameters (one more loop induction, `ArgLt` as a run
  fact).  `full17_linked` byte-identical.
- `witMeetTwin` NOT REALIZED BY SEARCH; THE RAW KID FORM FALSE ON REAL CODE (track O44, 2026-12-07,
  `reports-2026-12-07/track-O44.md`; b5d75667 .. 29a037bf).  `tools/hoon/o44search.{hoon,sh,py}`:
  220,000 random formulas (plain and twin-biased grammars, depth 4 and 5) through the real compiler and
  the pill's `+optimize` under `+mule`: 1,388 raw straights with a reachable bad block, 0 crashes, 0
  kept undefined reads (no compiler finding).  `checks/Ska/KidSearchCheck.lean`: 4 real raw straights
  (`TotInv` holds) with a bad block that no kid covers at any level up to 8, in O40's form or the
  twin-free one, yet `aliasReads` holds: the bad block sits behind a `brz` on a join parameter where one
  predecessor passes `~` (`+param-info` lets `~` agree with every fact).  So the raw `KidPass` and
  `RawLevelOneReads`'s hypothesis are false on real code.  `checks/Ska/KidTwinFreeCheck.lean`: the
  twin-free kept-edge form (a decided test whose two sides are equal blobs excludes no edge) holds per
  pass exactly where `aliasReads` holds on the ten hand witnesses and on the corpus.  No theorem
  changed; `full17_linked` byte-identical.
- `ReqTop` A THEOREM; `MemFinS2` ASKS ONLY `last.body = []` (track W25, 2026-12-07,
  `reports-2026-12-07/track-W25.md`; 39f3b683, 587e7912, 28cf6fa8, d705cf47).  (a-w) is the `NOK`
  field `nt` (an entry at the target only under a root `[%none ~]`; EXECUTED first in `GoalRegCheck`,
  501 records), kept by every constructor (`NTat`, `EB`, `ntat_untag`, `fromL_ntat`, `leap_ntat`).
  `CrashRet` asks the register off the need (or the block in `Δ`), `collapse_ret` proves it by branch
  (`%this` / `%none`: `sureRequireLook_root`; an entry at `there`: fresh or `nt`; `^` / `%both`: the
  walk off `Δ ∪ {%bom}`).  `SoftHeads.top` (keys below `bo` and off `Δ`, every source off its need),
  `softAsk_ret` asks `¬ NMem ned src`; `softTop_fin` through `+coerce-lazy` (the `sure-loop` walk over
  any invariant growing with `re`, `TopAt`).  `SoftRest` is `last`'s empty body alone.
  `full17_linked` byte-identical.
- `SoftDoneDP` A THEOREM FROM NAMED PREMISES (track C6, 2026-12-07, `reports-2026-12-07/track-C6.md`;
  1145551b .. 6eb5e71b).  `Ska/DownParVEmit.lean`: `ds_softEmit` (one `+soft-emit` keeps `DS` on its
  four paths: no tries, flag, free, `%mean`), `ds_softDoneL` (the loop, carrying `RG` and `SoftEnt`),
  `softDoneDP_of` / `softDoneDP_treap` (from `SoftEntEnd`, a theorem by `softEntEnd_of` through W22's
  `softEnt_fin`, and `SoftDonePre`: `ArgLt` where `+soft-done` starts, `head ≠ last`, `hl`, `MeanRub`
  at each entry); `softCutM_sub` / `softCutsM_sub` / `softTriesP_sub` over any predicate of needs
  closed under sub-needs (`softCutsM_nd` to become its `NdLt` instance).  `checks/Ska/DownParDistCheck.lean`:
  `head ≠ last` and `ArgLt` at all 145 calls with a `req`, `rub < re` and never old at all 62 calls
  with tries (no `%mean` call has tries on the corpus: `MeanRub` vacuous there).  `full17_linked`
  byte-identical.
- THE REQ POTENTIAL IN `kurT`; `DefUniq` AT THE `FinState` FROM `SoftDoneCnt` (track O46, 2026-12-07,
  `reports-2026-12-07/track-O46.md`; 36677f54, d3d590b1).  `bakeNeed_regs` (the baked registers are a
  sublist of the need's), `BakeRegs` (a premise on `bake`, proved at the glue's instance:
  `bakeRegs_bakeNeed`), `DAx.bakedImm`, `du_bakedImm`.  Form B of the potential: `kurT` / `KeepI` /
  `KULift` / `kurR` take `X` (default none); the soft chain runs at `softX Rq` with `SoftPot Rq` in
  `KUStepsIS`; `Ska/RawInvSoftPot.lean` (`mapPot`, `reqPot`, `softPot_req`).  `du_coerced` ends at
  `GXD defD g3.g (reqPot g3.soft ++ flattenNeed nedFinal)`; `du_finState` gives `DefUniq` at the
  `FinState` from `SoftDoneCnt` (open: `+soft-done`'s count) and `BakeRegs`;
  `defOnceR_finishLFCS2` takes those in place of `hU`.  FINDING: in `+soft-emit`'s `kin = 0` branch
  the merge block (`mov merged pro`) is emitted before `emir plain` rewrites the call block that still
  defines `pro` (Hoon order, not a bug): the merge and the `emir` count as one step.  `full17_linked`
  byte-identical.
- THE GOAL FACTS OF `ReqTop` EXECUTED; `(a)` IS NO INVARIANT, `(a-w)` IS (track W24, 2026-12-07,
  `reports-2026-12-07/track-W24.md`; e3022c12 .. 32024993).  `checks/Ska/GoalRegCheck.lean` (a copy of
  `runLCS2` with a test at the start and end of every case, 501 records, nothing fails): (a) no fork or
  bond entry of a goal's lazy need at `th.there`; (b) registers distinct across the whole lazy need;
  (K) no goal target is a soft key; (F1) a run returns a new label or a target of its goal; (F2) a
  hinted run returns a new label.  (a) is broken by construction in `+past` / `+lazy-bound` (a bond
  entry at their own target, Hoon 5724 / 5777) and holds only through (F2), which is FALSE in the
  model (`n11d` with a non-dynamic tag and a safe hinted `h` returns the run of `q`; not on the corpus).
  The general invariant (a-w): an entry at `th.there` only under a root `[%none ~]` (the author told
  for information).  Proved: `Comp.sureRequireLook_root`, `SoftHeads.key_lt`, `SoftHeads.isSoft_ge`;
  `EntNI`'s (F1) out of `BG`.  `full17_linked` byte-identical.
- `+soft-emit`'S `flag` PATH KEEPS DPV (track C5, 2026-12-07, `reports-2026-12-07/track-C5.md`;
  07af7d5c .. 7cab1ba2).  `Ska/DownParVSoft.lean`: the state fact `DS` (`DPV`, no jump reaches its own
  block, labels and registers below `bo` / `re`), its steps `DS.emit` (a new block), `DS.emir` (a
  re-ended block, over C4's `downParV_agree`), `DS.emirKeep`; region lemmas `Seg` / `Conf`,
  `rfrom_oldLt` / `rfrom_lift`; `ds_monoTryLoop`, `ds_softTry`, `ds_softFlagLoop`, `ds_softFlag` (from
  `hl`, `head ≠ last` and `fail`'s region facts).  Left for `SoftDoneDP`: the tries' needs under the req
  needs, `ds_softEmit` over the four paths, the loop over `softDoneL`; premises to execute first:
  `head ≠ last`, `%mean`'s `rub` safe below `out`.  No statement changed; `full17_linked`
  byte-identical.
- `ReqCut`'S `OrdAlloc` HALF A THEOREM (track W23, 2026-12-07, `reports-2026-12-07/track-W23.md`;
  5aa693c8, 0d7dfdbf, e6600460).  `Compiler/CompRunAllReqOA.lean`: `oa_sureRequireLook`
  (`+sure-require-look` keeps `OrdAlloc`), `kcsOA_runLCS2` (the soft run keeps `SoftAll ReqOA` from a
  clean goal, 14 cases), `reqOA_fin` (the needs of `req` are `OrdAlloc` where `+soft-done` starts);
  one walk of `sure-loop` over a predicate of (source, need) (`kcsP_sureLoopS`, `kcsP_sureNoneS`,
  `kcsP_coerceLazyLS`; W21's `SoftSrc` walk is its instance).  `SoftRest` now asks `last.body = []` and
  `ReqTop` (the source is not its need's top register; EXECUTED as part of `ReqCut`, 443 / 0).
  Blocker of `ReqTop`: `+collapse-lazy-atom` passes its own register at nodes labelled `there` (a fresh
  `%bom` block in the `^` / `%both` branches; a fork or bond entry at `there` in the `%this` branch:
  sent to execution).  `memFinS2_of` keeps its statement; `full17_linked` byte-identical.
- `KUStepsI.neutral` OVER `NC`; `+coerce-lazy` AS A SOFT `kurT`; `DefUniq` UP TO `+soft-done` (track O45,
  2026-12-07, `reports-2026-12-07/track-O45.md`; f75ecdce, 3970d3f2, ae5b0eb7).  O42's switch done:
  `KUStepsI.neutral` takes `NC m`, `kurs_run` is `kurR .. D NoA` (from any goal with `GoalJ NoA goal`,
  `goalJ_done` at `%done`; its parts' `RunJ NoA` by `runJ_runLCS2`), `KUStepsI.bin` at `NoA`, the case
  lemmas take `GoalJ NoA goal` / `RunJ NoA`; `kur_bindE`.  `Ska/RawInvCLKUFin.lean`: `kurs_coerceLazyLS`
  (from `sarR` to nothing, at every `DAx` measure and `KUStepsIS`), `kurs_sureLoopS`,
  `kurs_coerceLazyS`.  `Ska/TotInvFinCoerce.lean`: `du_coerced` (after the run,
  `+need-ord-alloc-regs` and `+coerce-lazy`: `DefUniq`, definitions below `re`, `nedFinal`'s registers
  undefined).  Open for `DefOnceR` at the `FinState`: the req registers in the potential (form B:
  `GXD` over `X s ++ ri`) through `+soft-done`, and the baked immediates (`bake`'s registers among
  `nedFinal`'s).  `KeyFree` by `keyDK`: not started.  `full17_linked` byte-identical.
- DPV THROUGH `+insert-hop`; `CondSite` AND `SoftDoneDP`'S STEP FACTS EXECUTED (track C4, 2026-12-07,
  `reports-2026-12-07/track-C4.md`; d831650b, df79ead9).  `Ska/DownParVHop.lean`: `downParV_agree` (any
  step that re-ends old blocks keeps DPV), `downParV_hopSplice`, `downParV_insertHop` from the region
  facts `F1`..`F4` (audited from the Hoon, 6065 ff.; EXECUTED at every `+insert-hop`, 0 / 9 / 5 calls,
  with C2's form of the third and DPV before and after).  `checks/Ska/DownParCondCheck.lean` (a copy
  of `runW` with a hook before `sect`): `CondSite`, `SectCondOK`, and the stronger "each threaded
  definition sits in a block the branch made" at every `+sect` of the 483 registered compiles; the
  run clause behind it (`runCondB`) at every sub-run, 0 failures (for the O-track's calculus; the
  frame step through branch 0 not proved).  `checks/Ska/DownParEmitCheck.lean`: `downParV_agree`'s
  `hA` / `hB`, the changed labels among `head` / `last` / `plain` / `epil`, and the reach facts at all
  145 `+soft-done` calls with a `req`.  Open: `SoftDoneDP`, `F1`..`F4` from `+fork`'s run, `CondSite`,
  `RunEndDPV`.  No statement changed; `full17_linked` byte-identical.
- `CutOK` A THEOREM, THE SOCK AND `plain` / `out` FIELDS OF THE RUN (track W22, 2026-12-07,
  `reports-2026-12-07/track-W22.md`; 4e7ab1eb, c23d4ad7, 2674b010).  `SoftEntP.plain` at kin 0 and 2
  is a hop to `out` passing nothing (`Comp.softPlain_fin`, the form track C names for `SoftDoneDP`);
  `SoftEntP.less : c.b.less ≠ Sock.void` from a new conjunct of `SoftCases` (every callee and trap
  bell has a non-void sock), which `Glue.doneRun_pre` proves from `CodeAna`'s last conjunct at the code
  entries it already takes (`%mean` bells are in `trapBells`; the analysis model `res` not needed);
  `Comp.cutOK_of` (`softCutM_ret`, `softCutsM_ret`, `sureAt_some`, `softAxis_at`).  `SoftRest` now asks
  `last.body = []` and `Comp.ReqCut` (each requirement's source is not its need's top register, its
  need `OrdAlloc`): EXECUTED, 443 requirements where `+soft-done` starts, 0 failing
  (`checks/Ska/DoneFinCheck.lean`, `reqSummary`).  `doneRun_pre` / `doneRun_some` /
  `doneRunTotal_of_items` take `CodeAna CODE` (`nestOwn_of_m2` passes its own).  `full17_linked`
  byte-identical.
- THE NEUTRAL CLASS `NC` AND THE JUMP CLASS `Jx` (track O42, 2026-12-07,
  `reports-2026-12-07/track-O42.md`; 600fe02d).  `NC` (`npj : NPJ`: new blocks have no parameter and
  their jumps pass nothing; `NC.np`) with every neutral step of the run proved in it once (the bind /
  ite / re / pure lifts, `sureRequireLook`, `kernLoop`, `split`, `into`, `copy`, `past`, `lazyBound`,
  `simpleNext`, `bomb`, `copyAll`); the calculus takes a jump class `Jx` (`GoalJ`, `RunJ`, `pastL_jx`;
  `kurR`, `KUBinI`, `pastK`, `copyK`, `kur_tail`, `kur_bin`, `kum_bin`, `kum_fol`, the TotInvGen
  emitters take it).  `KUStepsI.neutral` still takes `NP` (the switch: five steps, a WIP).  FINDING:
  "the req registers are undefined" cannot be an `I` (a neutral `+add-ops` defines its own `ri`;
  `+soft-ask` drops the asked registers from the count); decided: keep them in the potential.
  `full17_linked` byte-identical.
- `ReadsLoop` IS FALSE UNDER `TotInv` AND THE RAW `KidPass`: `witMeetTwin` (track O43, 2026-12-07,
  `reports-2026-12-07/track-O43.md`; 37cea98f, f81a40d1, 25aadb18).  An 11-block map
  (`checks/Ska/KidMeetTwinWitness.lean`, `#guard`, seconds): its bad block is a kid only at level 2
  raw; `+remove-useless-branching` collapses a re-test into a hop to the side it had decided against,
  the meet at the join then has two kept edges, no block is a kid after any later pass, and the model's
  `+alias` keeps the bad block.  So no per-pass form that `TotInv` and the raw `KidPass` imply gives
  `ReadsLoop`: `PassKeepsKid` is false for O40's kept-edge form too, and `optTotal_of_kidPass` rests on
  a false hypothesis (marked; `full17_linked` does not read it).  Survey of the ten hand witnesses:
  every one with level-1 kids raw keeps `ReadsIn` after `+alias`; on the corpus level 1 holds raw and
  after every pass.  `Compiler.RawLevelOneReads` (OPEN): level-1 kids raw at every bad block give
  `ReadsLoop`.  Whether the generator can emit the shape is settled by execution next (O44), not asked.
- DPV: `+sect` WHOLE, `pes` A BELL, THE RENAMING FROM `KeyDefFree` (track C3, 2026-12-07,
  `reports-2026-12-07/track-C3.md`; 56bdd050, fe77c46d, 4729c430, d3cbc042, d984d871).
  `downParV_sect` (`+sect` whole keeps DPV given `SectCondOK`); `sectCondOK_of_site` (`SectCondOK`
  from `GXD defD` and `CondSite`, open: `kur_sect` holds for any `cond`, so the count cannot place a
  threaded definition); `pes` a bell PROVED (`FreshNJ`, `freshNJ_coerceSoftM`, `finPes_downPar`), so
  `downPar_finishLFCS2` covers any `pes`; `unproxyArgPar_of` (`UnproxyArgPar` from O41's `KeyDefFree`
  and `ArgNoKey`); `RunEndDPV` and `SoftDoneDP` restated where `+soft-done` starts with the soft map's
  virtual parameters (`softV`: C2's `SoftDoneDP` input was too weak).  EXECUTED
  (`checks/Ska/DownParSoftCheck.lean`): `plain` hops EXACTLY to `out` at all 68 soft calls of kind
  `%call` / `%mean` (also audited from the Hoon), `KeyDefFree` and `ArgNoKey` at all 483; `ArgDefd`
  fails (66 / 74 / 20).  `full17_linked` byte-identical.
- `NoInto` OF THE RUN'S ENTRY AND `req`'S SOURCES ARE THEOREMS (track W21, 2026-12-07,
  `reports-2026-12-07/track-W21.md`; ef82ea74, c2359f54, a4ffe277).  `Comp.runLCS2_done_noInto`
  (`Post` carries `EntNI` for the result's target in every case; `memFinS2_of` loses `hent`,
  `DoneItems` its NoInto conjunct); `Comp.softSrc_fin` (a new field `src` of `SoftHeads` / `SoftPend`
  in the run, `kcsSrc_coerceLazyLS` after it; `Ska/RunTotalSrc.lean`).  `FrOff` gains `re`;
  `CrashRet` asks its register below the counter.  `MemFinS2` asks ONE item: `SoftRest` (`last.body =
  []`, the sock, `CutOK`).  `full17_linked` byte-identical.
- `KidAt` OVER KEPT EDGES: THE PASS FORM HOLDS ON THE CORPUS AND `witCopyTwin` (track O40, 2026-12-07,
  `reports-2026-12-07/track-O40.md`; 782476e7, 329f39fe, 9975936b, 0b854320).  EXECUTED first
  (`checks/Ska/KidKeptCheck.lean`, 257 s): with exact kept-edge dominators the pass form holds after
  every pass on all 1,076 straights (7,628 maps, 535 bad-block pairs, level 1, no verdict on a block no
  kept path reaches) and on `witCopyTwin` (kid `7`, COPY); the eight witnesses as O33's.  Then the
  Prop: `Opt.KeptPath`, `Opt.KeptDom`; `KidAt`'s kid and the COPY guard dominate over the level's
  kept edges; `KidOrphan` asks `Reach`; `KSim.dom` became the field `lift` (`KSim.dom` a theorem);
  the `_mono` lemmas ask the inclusion only at reachable edges (`REdge`).  Re-proved `kid_dropped`
  (`kg_kept_drop`), `kidAt_mono`, `kidAt_dom`, `KSim.kidAt`, `KSim.levels`, `kidGate_hops`,
  `kr_twin_kid`, `kid_contra`, `copyDropped`; `readsLoop_of_kidGate` closes unchanged.
  `Opt.kidAt_sup`: a kid over the union of the levels is a kid of one level.  `PassKeepsKid` open (no
  longer refuted).  `full17_linked` byte-identical.
- THE RENAMING OF `+to-straight`; `DefOnceR` AT NO PESSIMIZATION FROM THE `FinState` (track O41,
  2026-12-07, `reports-2026-12-07/track-O41.md`; 2365b360, b6149bfe, f5f55b57, 6e8d487f).
  `Ska/TotInvUnproxy.lean`: `KeyDefFree cond bl` (no defined register is a key of `cond`),
  `unproxy_defd`, `UnproxyInj` (`unproxy` injective on the defined registers), `unproxyInj_of`.
  `Raw.toStraightF_defUniq` (`Ska/TotInvDefStraight.lean`): `+to-straight` keeps `DefUniq` on both
  paths given `UnproxyInj` (blocks related position by position, `BR V`, `defUniq_of_img`).
  `defOnceR_finPes_none`, **`defOnceR_finishLFCS2`**: `DefOnceR` of the straight at `pes = none` from
  `DefUniq` and `KeyDefFree` at the `FinState`; `keyFree_of_keyDefFree`.  NOT closed: `KeyFree` at
  `keyD` (O39's plan fails at `+sect`: `sectStep` puts at the keys of `condBetween`, a snapshot taken
  before the other branch, and `kurT` cannot see that those keys stay; the fix, worked out: a family
  `keyDK K`); `DefUniq` / `KeyDefFree` at the `FinState` (the req registers, blocked by
  `KUStepsI.neutral` like C2's `RunEndDPV`); `pes = some` (`+coerce-soft`, a fact about `bake`).
  `full17_linked` byte-identical.
- `DownPar` FROM DPV, MOST STEPS (track C2, 2026-12-07, `reports-2026-12-07/track-C2.md`; ebea919a,
  3bc54e58, 482df406, 50e2b8d9, 11f1feff, 98185ce1, 3b26527c).  DPV: no jump passes a register that a
  block reachable from its target defines or will define (a parameter, an op's destination, a
  register of the sure need of a goal-tree node entered there, or of a req need of a soft call whose
  head it is); EXECUTED, 0 failures, at every sub-run of `runLCS2` before and after (483 compiles,
  `RawStRunCheck` mode 16384) and at the six finish stages (`checks/Ska/DownParRunCheck.lean`); the
  age form is FALSE (`+sect` threads a branch register into a younger join parameter).  Settled from
  the Hoon by the coordinator, the author told for information.  `DownParV bl V` (`Ska/DownParV.lean`,
  `Opt.DownPar` its instance at no virtual parameter) and `downParV_grow`; DPV through `QM` steps,
  `+forl`, `+fork-need` (`DownParVSteps.lean`), `+sect`'s threading through `cond` given `SectCondOK`
  (`DownParVSect.lean`), the quiet finish stages; `toStraightF_downPar` (both paths of `+to-straight`,
  given `UnproxyArgPar`); `downPar_finishLFCS2` at `pes = ~` from `SoftDoneSt` (a theorem on treaps),
  `RunEndDPV`, `SoftDoneDP`, `UnproxyArgPar`.  `RunEndDPV` needs `KUStepsI.neutral` over `NPJ` (new
  blocks pass nothing) and `JmpLt` in the state clause.  `full17_linked` byte-identical.
- `SoftDisj`, THE SOFT SHAPES AND `req`'S NEEDS ARE THEOREMS; `CovNode` WIRED (track W20,
  2026-12-07, `reports-2026-12-07/track-W20.md`; 5f66c1db, e9499ebf, 9a304468, 00105515, 555bcc63,
  1b6a4189, c889e330).  `ok` is taken off a set of labels (`HasGen.ok Δ`) and passed along the frame
  (`FrOff`, `OkUp.grow`): the `%6` runs its branches off `o0`, `o1`, `tgt`, so the lift of `+sect` keeps
  `ok`.  `SoftEntG` carries the shapes of the head, `last`, the prologue and the epilogue (`UntHop`);
  `+soft-new` with `+soft-bond` as one step (`SoftPend`); `softEnt_fin` gives `SoftEntG` at every
  entry.  `SoftDisj` a theorem (`SoftHeads.disj`; the `%mean`'s hint run off the epilogue); the needs
  of `req` below `re` (`Compiler.reqNB_fin`).  `Compiler.memFinS2_of_items` (`CompCovNode.lean`) fills
  `CovNode` with `covNode_of_run`; `DoneItems` has two items: `NoInto` of the run's entry and
  `SoftRest` at every entry where `+soft-done` starts (`last.body = []`, the sock, `req`'s sources,
  `CutOK`).  Mechanical: `Glue/Answers17.lean` passes `Δ := fun _ => False`.  At the merge W20's
  `CoerceOKOf` fix gave way to O39's (one `softReqLt_up`, in `TotInvSoftDone`).  `full17_linked`
  byte-identical; axioms propext / Classical.choice / Quot.sound.
- `PassKeepsKid` IS FALSE AS STATED; THE KEY STEP OF `+remove-useless-branching` (track O38,
  2026-12-07, `reports-2026-12-07/track-O38.md`; 81857bc8, a0c3478a, a128ce5a, a9e98383).
  `Opt.kid_contra` (`Ska/OptKidContra.lean`): on an acyclic map with `AliasSSAB`, a reachable block
  that knows `s = a` and `s = b` with `a + b = 1` is dominated by a kid (dominators form a chain,
  `kc_dom_chain`; a copy block sits above every test of `s`, `kc_def_dom` / `kc_def_rank`).
  `Opt.kr_twin` / `kr_twin_kid` (`Ska/OptKidRub.lean`): a collapsed test's kept side dominates only
  itself, and the twin's kid gives a kid above the test, except when the twin is a COPY kid guarded at
  itself.  That exception is a counterexample: `witCopyTwin` (`checks/Ska/KidRubWitness.lean`, 15
  blocks, `TotInv`, the pass form holds raw) fails right after `+remove-useless-branching` (the COPY
  kid `7` dominates the bad block only over KEPT edges); `+remove-empty-middle` restores it and
  `+alias` still drops the bad blocks: the gap is in the Prop.  `optTotal_of_kidPass` rests on the
  false `PassKeepsKid` (marked; `full17_linked` does not read it).  Repair (next track, decided by the
  coordinator, executed first): `KidAt`'s `Dom` over the edges the level keeps.
- `DefUniq` AT THE END OF EVERY RUN WITH NO PREMISE; `CoerceOK` WIRED IN (track O39, 2026-12-07,
  `reports-2026-12-07/track-O39.md`; cda866ac, 20183db8, 62dd7c70, 4ff21d36, a6cbba85).  `hC` gone
  from `ab_finState`, `parNodup_finishLFCS2` (both now in `TotInvFinish.lean`),
  `totInv_finishLFCS2_treap`, `optTotal_finishLFCS2_treap`; one `softReqLt_up` (in
  `TotInvSoftDone`).  `DAx` gains `emir` (`emit` derived), `insertHop`, `sectThread`, each proved at
  `defD` (`sar_dc_put`); `kuStepsS Dx` (`KUStepsS` at every measure: `+fork`, `+fork-sure`, `+sect`);
  `SCR` over a state-clause class `SCSt` (`SarSt`, `True`), Track D's six walk counts generic in it,
  `kuSteps_defD`; **`du_runLCS2`** without premises.  `ParNodup` now asks only `KeyFree`.
  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- `CovNode` AND `CoerceOK` ARE THEOREMS (track C1, 2026-12-07, `reports-2026-12-07/track-C1.md`;
  591c12bf, cbbef00a, 74155a49, dbdef502, 3fd24c90; three new files).  `Ska/CollapseCover.lean`:
  `KLe`, the order of what a shape knows; every step of the `+shape-collapse` fold (`uniOrd`,
  `msgOrd`, `msgFix` at any fix, `sureLook`) only adds knowledge, so `+inter2-orig` knows every node
  at any fixed point (`Comp.covNode_of_collapse`; a look kept by `coerceLok` is outside the cape, so
  `ord` has a register above it; the target's normality is free at the run).
  `Compiler/CompCovNode.lean`: **`covNode_of_run`** (`CovNode` at every node of the `%done` run, no
  hypothesis) and `doneItems_of_run` (`DoneItems` from its two other items).  `Ska/CoerceOKOf.lean`:
  **`Raw.coerceOK_holds`** (`np`, `re`, `req` of `+coerce-lazy` with soft calls, over L2's
  `coerceLazyLS`) and `Raw.kc_coerceLazyLS` (`cond` kept).  The callers (`memFinS2_of`'s users,
  `totInv_finishLFCS2_treap`) still take them as premises: wired in by W20 and O39.  At the merge
  C1's copy of `Raw.softAsk_g` gave way to O37's (371d5f97).
- THE SOFT RUN'S COUNT AT EVERY MEASURE; `DefUniq` AT THE END OF EVERY RUN, GIVEN THE `defD` LEAVES
  (track O37, 2026-12-07, `reports-2026-12-07/track-O37.md`; 155c6658, ea369905, e96c98e5).
  `kurs_run` takes `Dx : DAx D`; every case of section G, call and mean, and the defining soft steps
  (`crashNeedS`, `medeLoop`, `collapseRoot`, `kernNeed`, `kernS`, `kerfS`, `lazyShut`, `softBond`,
  six-next) hold at `D`, their ops counting the need's registers; `kur_runN0` / `kur_runN1`,
  `kur_qOf`; `kus_needOrdAllocRegs` a `kurT` at `D`; `DAx.past`, `DAx.forl`, `DAx.doneBlocks`
  (`sarR_pastL_le`).  **`du_runLCS2`**: `DefUniq` at the end of every run of `runLCS2`, CONDITIONAL on
  `KUSteps defD` (`split`, `into`, `copy`, `mede`, `collapse`, `kerf` without `SarSt`) and
  `KUStepsS defD` (`fork`, `forkSure` with a `DAx` field `emir`, `sect`).  Statements generalized by
  one parameter (old = the instance at `noD`).  `full17_linked` byte-identical.
- THE PASS FORM AS A MODE OF `KidGate`; `+remove-hops` KEEPS IT (track O36, 2026-12-07,
  `reports-2026-12-07/track-O36.md`; acbf145b, 6cbe6cc9, 6498c5ec, aab6c3c0, a58c2e28).  `Src`,
  `Guard`, the kids, `ExN`, `DeadN`, `KidGate` take a mode `one : Bool`: with `true` a meet stands on
  ONE kept edge and ONE block above every `~` source knows the guard's value (`Opt.Knows`); `Opt.KidPass
  := KidGate true`, `kidGate_mono` / `kidGate_of_pass` give `KidGate false`, the form the walk reads.
  `KidAt` gains a third, weaker form `KidOrphan` (every edge into the kid excluded; `kid_dropped`
  takes it), needed when `+remove-hops` merges a COPY join whose one hop edge leaves a dead block.
  `KSim` (`Ska/OptKidSim.lean`): a pass given as a map of the reachable blocks carries `KidGate` in
  either mode, level by level; `Opt.kidGate_hops` (`Ska/OptKidHops.lean`): `+remove-hops` is a `KSim`
  at the chain head, so it keeps `KidGate` in EITHER mode (it needs neither the one-edge meet nor the
  one knower: `witMid`, `witSkip`, `witTwoSig` fail at the other two passes).  `kidLoop_of_pass`,
  `structLoop_kidPass`, `optTotal_of_kidPass` (beside `optTotal_of_kidGate`, asks the raw straight's
  `KidPass`) given the OPEN `Compiler.PassKeepsKid` (`+remove-useless-branching`,
  `+remove-empty-middle` keep `KidPass` on `TotInv`; executed on all 1,076 straights by O33's
  `corpusG 2`).  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- `+sect` FROM THE `%6`'S START; THE FRAME OF OLD BLOCKS; FOUR FIELDS OF `SoftEmitOK` FROM THE RUN
  (track W19, 2026-12-07, `reports-2026-12-07/track-W19.md`; ce3c160c, 047050e0, a1e7d3af,
  875c47c4, 7a0e893c).  `Up.putSince` (`Up.step` at `k := g0.bo`): `sectThread_ret`, `sect_ret`,
  `branchesT` take the `%6`'s start and give the growth from it; `forkLoop_ret` / `forkL_ret` make
  the join since their start.  `UpP.frm`: an untagged old block keeps `par` and `fin`, and its body
  only gains ops in front; `Up.body` says so; `Up.put` asks the frame at an untagged old label
  (vacuous at its sites).  W17's `monoTryLoop_ext` folded into `monoTryLoop_ret` (`ExtW`,
  `ret_emit`, `ret_reW`, `TopNe` moved to `RunTotalRun`).  `SoftHeads` widened to `SoftEntG`;
  `softEnt_fin` gives `SoftEmitOK`'s `drop`, `key`, `kin`, `out` where `+soft-done` starts.
  AUDITED from the code (not asked): every `+add-ops` writes a block its arm just emitted, a tagged
  lazy entry, or the soft head; after the run `+coerce-lazy`'s `sure-loop` also writes at the run's
  entry.  Left: the shapes (they need a soft-label growth fact in `Post` for `+sect`'s lift), the
  sock, `req`, `CutOK`, `SoftDisj`, and `NoInto` of the run's entry.  `full17_linked`
  byte-identical; axioms propext / Classical.choice / Quot.sound.
- THE RUN'S CALCULUS AT ANY MEASURE (track O35, 2026-12-07, `reports-2026-12-07/track-O35.md`;
  09fa341b, ead8b205, da76b61a, 39f8eec6).  `KUSteps` and `KUStepsS` take a measure `D`; the tails
  `kur_tail`, `kur_bin`, `kum_bin`, the soft run's lift, and the step helpers (`kurs_ku`, `kurs_kuF`,
  `rbs_liftS`, `kur_emit*`, `kur_simpleNextL`, `forlK`, `kur_pastFork`) hold at any `D`; `DAx` moved to
  `RawInvCLKURun.lean`; `KUStepsI.neutral` reads only the growth of `re` and `bo`.  Every caller still
  at `noD`.  Track D's `SCR` leaves use `SarSt` mostly to keep it (two exceptions: `drop = false` to
  evaluate a step, `nex.th.args = []` for `SarArgs`).  Left for `DefUniq`: the run's cases and the
  defining soft steps at a measure, `kurs_run` at `D`, `KUSteps defD`; for `DefOnceR` through the
  finish, a measure over the whole state that counts `req` (`+soft-ask` moves registers out of the
  tree undefined, `+soft-done` defines them).  `full17_linked` byte-identical; axioms propext /
  Classical.choice / Quot.sound.
- ONE COUNT CALCULUS OVER A STATE MEASURE; `DefUniq` FROM ANY RUN THAT KEEPS THE DEFINITIONS COUNT
  (track O34, 2026-12-07, `reports-2026-12-07/track-O34.md`; 36f27377, b179af52, 7cc13932, 31c0b755).
  `kurT`, `KeepI`, `kurR`, `KULift` take a measure `D` (default `noD`, so every old statement keeps
  its form): the count is `D s' y + ro.count y ≤ D s y + ri.count y + fr`, the `I` clause reads
  `GXD D` (`GXl` at `noD`); callers fixed in place in 6 files.  `kurD_ofSCR` / `scr_ofKurD`: SCR is
  `kurT` at the definitions measure `defD` (with `SarSt`), so the twins `ku_lookPath` /
  `sc_lookPath` are one calculus.  `Ska/RawInvCLKUDefs.lean`: `defD`, `du_of_gxd` (`DefUniq`, every
  definition below `re`, the goal's tree undefined: modes 512 and 1024), `du_of_kurT`, `gxd_gen0`,
  the leaves `kurD_same` / `kurD_emit` / `kurD_addOps`, and `DAx` so a leaf proved once holds at
  both measures.  No premise dropped yet: `kurs_run` at `defD` needs every defining leaf of the soft
  run over `DAx`.  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- `SoftReqEnd` A THEOREM; `kurT` OVER THE WHOLE STATE (track O32, 2026-12-07,
  `reports-2026-12-07/track-O32.md`; 509cc44f, d830c3c8, f2d6d754).  `kurT`'s invariant reads the
  state (`I : σ → Prop`); `KUStepsI` is stated over a lift, and `KUStepsIS` adds the soft map's
  writes (ask, new, move); every soft step and walk counts the asked needs in its tree registers
  (`kurs_crashNeedS`, `kurs_medeLS`, `kurs_kernS`, `kurs_collapseLazyAtomLS0`, `ku_sureRequireLook`).
  `Ska/TotInvSoftReq.lean`: `kuStepsIS_req`, `softReqEnd_of`, so `totInv_finishLFCS2_treap` /
  `optTotal_finishLFCS2_treap` lose `SoftReqEnd`.  EXECUTED (`RawStRunCheck`): mode 4096, `DefFirst`'s
  run invariant with the goal's jumps as the only entries, holds at every sub-run (257 / 171 / 55);
  mode 8192, with the lazy tree's entries as entries too, FAILS on 98 / 23 / 27 records (a lazy
  entry is reached through existing blocks: `+insert-hop` splices behind it and adds no edge into
  it).  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- `KidGate` OVER KEPT EDGES; X17'S RULE IS NOT ENOUGH FOR `+optimize`; THE PASS FORM FOUND AND
  EXECUTED (tracks O31 + O33, 2026-12-07, `reports-2026-12-07/track-O31.md`, `track-O33.md`;
  58ce2133, 33fe3bd1, 919e9368, efa0c2cf, fe0c6f25).  O31 (`checks/Ska/KidPassCheck.lean`: the
  forms after EVERY pass of every round of `structLoop`): on `witTwoSig` every `TotInv` clause and
  X17's `forkGate` / `kidGate` hold raw, a COPY join's parameter takes `~` on two edges whose
  sources are refined at two different tests, and the PILL's `+optimize` crashes
  (`tools/hoon/kiddeep.hoon`); so `X17 rule + TotInv ⇒ OptTotal` is false.  The output form must
  count kept edges (`witOne`), and the meet at joins with arguments is not a pass invariant
  (`witSkip`).  O33: "a join parameter takes `~` on at most one edge" holds for the generator's
  blocks but NOT on the straight: `+to-straight`'s `+chase` sends the hop predecessors of an empty
  `%hop ~[~] J` to `J` with `~` (5 parameters, straights 549, 954).  What holds at all 265
  parameters with a `~` edge: ONE refining side dominates every `~` source (`witTwoSig` breaks it).
  The pass form ("every bad block is dominated by a DIRECT or COPY kid of some level `k`; level `k`
  reads only the edges level `k-1` keeps; a meet stands on ONE kept edge; a COPY join's kept `~`
  sources lie under ONE block that knows the guard's value") holds after every pass on all 1,076
  straights (7,628 maps; `checks/Ska/KidSigCheck.lean`) and on the five good witnesses, and is false
  raw on `witMid`, `witSkip`, `witTwoSig`.  PROVED: `Opt.KidGate` reads only the edges `Opt.ExN`
  keeps (`ex` replaces `dead`), `exN_gone`, `deadN_dropped` from it, `kg_drop_gone`, `kg_dom_trans`,
  `src_dom`, `guard_of_knower`; `KidLoop` / `ReadsLoop` keep their statements, now weaker.  Left: the
  pass form as a Prop and its preservation through `+remove-hops`, `+remove-useless-branching`,
  `+remove-empty-middle`.  `full17_linked` byte-identical; axioms propext / Classical.choice /
  Quot.sound.
- THE AUTHOR'S `+coerce-lazy` PATCH, LINKED (track L2, 2026-12-07, `reports-2026-12-07/track-L2.md`;
  Hoon `52f25204`, pill sha256 `583bb2ed...`, then 714afe7e, c0362186, e5a46853, 9bcbc29a and the
  forward merge ff573286 onto 9ac2e813).  `sure-loop` of `+coerce-lazy` carries `up` (the nearest `%both`'s register and the
  axis below it): a part the collapse left out is read from that whole register (`kern-need` of the
  target at the axis, `soft-ask` at a soft block), and a cell need against a `%this` / `%both`
  target goes the same way; only paths that crashed before change (W14's `[2 bld [1 fol]]`).  The
  unpatched desk rebuilds the old pill byte for byte; `covrun` prints `%same` twice; the hint dumps
  regenerate byte-identical.  Model: `sureLoop` / `sureLoopS` take `up`, new `sureNone` /
  `sureNoneS`; links re-proved (`cz_loop`, `czS_loop`, `cz_down`, `cz_nut`; nouns from
  `tools/gen/coercelazy.py`, manifest row `coercelazy`).  `CovOrd fb u` generalizes the cover
  (`CovOrd false false` the old one, kept by `+coerce-soft`); `CovNode` is now `CovOrd true false`,
  WEAKER, so `coerceFin_ret`, `finishLFCS2_of` and `memFinS2_of` ask less under the same text.
  EXECUTED: the new `CovNode` at all 2250 nodes and at W14's witness (`FinCoverCheck`); NOT proved.
  In the forward merge `raw_sureLoop` / `raw_sureLoopP` take an outer need `N` and `up` (new
  `sureR_kern`, `raw_sureNone`, `sureRP_kern`, `raw_sureNoneP`, `qs_sureNoneS`; `SureR` unchanged).
  `noTry` is stricter; `SndFrameCheck`: 18 comparisons where neither side answered now give the
  same straight.  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- `+soft-done` ANSWERS FROM TWO FACTS OF THE SOFT ENTRIES (track W17, 2026-12-07,
  `reports-2026-12-07/track-W17.md`; a8824024, 248f466e, 5a5bf0a5).  EXECUTED
  (`checks/Ska/DoneFinCheck.lean`): every assert of `+soft-emit` holds at all 163 soft entries
  of the 501 `%done` runs (kin 0/1/2: 65/89/9), after the run and where `+soft-done` starts.
  PROVED (`Ska/RunTotalEmit.lean`): `softEmit_ret` (`softEmit` answers at an entry with
  `SoftEmitOK` from a `NextClosed` state, writing only fresh blocks and the entry's labels),
  `softDone_some` (the whole soft map, under `RG`, `GI 0`, `SoftMapOK`, `SoftDisj`), and
  `softDone_fin`, which gives exactly the answer premise of `memFinS2_of` at the finish state.
  Left: `SoftEmitOK` at every entry and `SoftDisj` as run facts (`Up` / `OkUp` keep no `par`,
  `body` or arguments of old blocks: an exact frame is needed), and `NoInto` of the `%done` run's
  entry (a "no new jump into an old label" frame through every case of `runLCS2`; `%7`'s second run
  can return the first run's entry).  `full17_linked` byte-identical; axioms propext /
  Classical.choice / Quot.sound.
- `ParNodup` AT `finishLFCS2` FROM THREE NARROWER PREMISES; `AB` THROUGH `+soft-done` (track O30,
  2026-12-07, `reports-2026-12-07/track-O30.md`; c9f96bae, 393d3c00, c4088342, ec0855bc,
  446ac813).  `Ska/TotInvSoftDone.lean`: the step calculus `NRK` (no parameter made, `re` grown,
  `cond` kept) over `softCutM` / `softCutsM` / `softConsM` / `reN` / `monoTryLoop` /
  `coerceSoftW` / `coerceSoftM` / `addOps`; the triple `Trip id AB KRe`; `abT_softTry` (the merge
  `out ++ [f]`), `abT_softEmit`, `ab_softDone` (`AB` through `+soft-done` from `ReqLt` of each
  entry), `ab_finState` (`AB` at the state handed to `finPes`), `parNodup_finPes`,
  `parNodup_finishLFCS2`.  `totInv_finishLFCS2_treap` / `optTotal_finishLFCS2_treap` lose `hP`
  and ask instead `CoerceOK` (for L2's `+coerce-lazy`), `SoftReqEnd` (every soft entry's `req`
  needs have distinct registers below `re`: the merge of `+soft-try` takes them as parameters) and
  `KeyFree` (no parameter is a key of `cond`, since `+to-straight` renames through `unproxy`); no
  callers.  The stale "DefFirst FALSE" header of `TotInvFinish.lean` is fixed.  EXECUTED at every
  sub-run of the 483 (`RawStRunCheck` modes 1024: `DefUniq`'s run invariant, the author's
  confirmed rule; 2048: the req fact): nothing fails.  `full17_linked` byte-identical; axioms
  propext / Classical.choice / Quot.sound.
- `%6` UNDER `%next` IN THE `CollapseAgree` FRAGMENT (track M8, 2026-12-07,
  `reports-2026-12-06/track-M8.md`; 4b6a204b, 85c0a416).  `forkL_rel` (`+fork` against
  `+laze-branch`; three mutual lemmas over non-recursive step lemmas), `six_tail` (the tail from
  `+past-fork` on, shared by `six_branch` and the simple path; the copy in `six_branch` removed),
  `six_simple`, `six_fork`, `six_next` (`sixNextLCS` at fuel 3 against `sixShape` at fuel 4, by
  induction on fuel); `simFrag` accepts `%6` under every goal.  The fragment covers all 105
  registered keys (78 before) and all 40 loop members; on the one-poke corpus 234 of 241 keys and 109
  of 113 members, the 7 keys outside each with a kept dynamic hint.  New guard: `simFrag false` holds
  exactly when `missM` shows no kept hint and no memo key, on both corpora.  `CodPure` removed from
  `CallsOK` (`MeanOK.pure` gives it at the direct call), so `finalStillT_frag` loses `FlagsLoob`.
  Still named premises of `finalStillT_frag`: `hso` (`SofAgreeAt` at the table) and `hans`.
  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- `+soft-done` KEEPS THE FINISH'S GRAPHS WHEN IT ANSWERS; `memFinS2_of` ASKS ONLY ITS ANSWER (track
  W16, 2026-12-07, `reports-2026-12-07/track-W16.md`; e5965ef2, 32332c5f).  `memFinS2_of` no longer
  asks `SoftDoneSt` (it is `Raw.softDoneSt_treap`), and in place of `SoftDoneFin` it asks only
  `∃ g3', softDone softEmit TreapMap.tap g3 = some g3'`: `Ska/RunTotalDone.lean` proves that whenever
  `+soft-done` answers it raises `re` and keeps `BG`, `GX` and `NoInto` at the entry
  (`softDoneFin_of`, `softDoneFin_fin`; `gm_softEmit`, `noInto_softEmit`, `bg_gx_of`; the body of
  `rg_softEmit` moved into `Raw.bst_softEmit`, any rank).  `DoneItems` bundles the three items
  `MemFinS2` still asks (`CovNode`, `NoInto` of the run's entry, the answer of `+soft-done`), and
  `Glue.doneRunTotal_of_items` gives `DoneRunTotal` from them (`doneRun_pre` supplies `RunPre` /
  `SoftCases`, `entInv_finalSt` `EntInv`); `DoneRunTotal` / `LoopLeft` are NOT restated, which would
  widen `full17_linked`.  Left: the answer of `+soft-done` (a soft-map run invariant beside
  `SoftHeads`: head / last / plain / epilogue shapes, `+soft-cut` on `req`, `kin`, `aux`, the
  registers of `+mono-try-call`), and `NoInto` of the run's entry (a `Post` field: a run returns a
  fresh label no block leads to, or the goal's target).  `full17_linked` byte-identical; axioms
  propext / Classical.choice / Quot.sound.
- `KidGate` AS `Src` AT LEVELS, ACCEPTED BY `+alias`; NOT A PASS INVARIANT (tracks O27 + O29,
  2026-12-06/07, `reports-2026-12-06/track-O27.md`, `track-O29.md`; a8b8dbe4, 99931da5, 8f656a9e,
  22ba78fc, f123e800).  O27: `KidGate` is FALSE after the structural loop on block maps with
  `TotInv` (`checks/Ska/KidLoopWitness.lean`: `witHop` through `+remove-hops`, `witRub` and
  `witGuard` through `+remove-useless-branching`; `+alias` still drops all three), and it is weakened
  in place (a bad block DOMINATED by a kid; `kid_dropped`).  O29: `Opt.Src` (`behind`; the copy
  through a `%mov` at a dominating block; the MEET at a join `J ≠ 0` whose non-dead edge sources all
  know the value) with `DeadN` levels, and `KidGate` asks a level; `kinv_src`, `kinv_meet`,
  `deadN_dropped`, so `+alias`'s walk accepts the form at every level, and `optTotal_of_kidGate` is
  re-proved.  `checks/Ska/KidSrcCheck.lean`: level 1 at all 55 bad blocks of the 1,076 raw straights
  and of their loop outputs; `witOpen` needs the meet; `witMid` (raw: every `TotInv` clause, the
  meet over two empty `%hop ~` sides, X17's `kidGate` false) loses the meet in
  `+remove-empty-middle`, after which `+alias` keeps the bad block.  So `KidLoop` cannot come pass by
  pass in the `Src` form; a raw hypothesis needs X17's form, and a pass invariant between the two is
  open.  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- `AB` AND `GX` THROUGH EVERY RUN OF `runLCS2`, NO HYPOTHESIS (tracks O26 + O28, 2026-12-06/07,
  `reports-2026-12-06/track-O26.md`, `track-O28.md`; da0b4418, 0db44719, 9cfb34b5, 404ba365, the
  forward merge 19109cc0, de87d49a, 943b2d7f).  O26: `kurT` is generalized over a state invariant
  `I`, and `kurs_run` is proved once at every `I` (the `KUStepsI` bundle). O28: the instance
  `kuStepsI_ab : KUStepsI S Map AB` and `ab_runLCS2` (`ParNodup ∧ ParLt` through every run from a
  `GX`, `LG` goal); `kuStepsS` with every field proved (was `kuStepsS_of hc`), so `gx_runLCS2`
  holds with no hypothesis.  The field `crash` is proved on L1's `crashNeedS` (`rbs_crashNeedS`,
  at every `I` whose `neutral` field holds).  `leap_keeps` is over any `S` (on `lazyLeap` itself),
  and `leap_count_ll` is its instance by the bridges `lregs_count` / `lkeys_iff` (O24's own `+leap`
  induction is removed).  Left in `TotInv`: `DownPar` and `DefUniq` as run facts (the `DefUniq`
  invariant is put to the author), `AB` through the finish steps, and a proof of `DefFirst`, which
  holds on the corpus since L1 (the "FALSE" header of `TotInvFinish.lean` is stale).
  `full17_linked` byte-identical; axioms propext / Classical.choice / Quot.sound.
- THE AUTHOR'S `+crash-need` / `+soft-emit` PATCH, LINKED (track L1, 2026-12-06/07,
  `reports-2026-12-06/track-L1.md`; Hoon `b5b14a3f`, pill sha256 `685a3949...`, then a6b8948c,
  22122fab, dbe380a3, fce38a63, the forward merge b60c4ae9, c523553a).  The immediate of an atom
  constant a soft call takes apart goes into the soft call's head; `+soft-emit` puts the head's body
  before its moves.  Optimized code unchanged.  Model: `softHead`, `crashNeedS`, `hopOf o body`,
  `softEmit`, `softEmitT`, `crashNeedN`, `softHeadN`; links regenerated on the new pill; hint dumps
  regenerated (the mutual dump byte for byte the old one).  `HasGen.ok` (`SoftHeads` at `GenSf`:
  every soft entry's head is a block), threaded through `RunT` / `Post` and about 25 `RunTotal*`
  lemmas; `crashNeedS_ret` proved; `SoftHeads` at all 501 `%done` runs.  `DefFirst` failures 6 -> 0
  (soft) and 1 -> 0 (mean).  W15's `monoTryLoop_into` folded into `monoTryLoop_ret`; `NoInto` moved
  to `RunTotal.lean`.  Not regenerated (guards pass, may be stale): rawinvdump, optringdump, tab,
  pess, sccloop, shape dumps.  `full17_linked` byte-identical; axioms propext / Classical.choice /
  Quot.sound.
- `+alias` DROPS THE COPY KIDS; `ReadsLoop` FROM `KidLoop` ALONE (track O25, 2026-12-06,
  `reports-2026-12-06/track-O25.md`; two commits to `34002c9e`).  `Ska/OptKidGate.lean`: `KInv`
  generalized in place (the source at `L` a step hypothesis; DIRECT the instance at `XRef`), R3
  (`kg_param_imm`, `kg_pars_imm`), the guard case (`DropI`, `kg_drop_below`: a block dropped at its
  turn drops every block it dominates), `kidCopy_dropped`; `Compiler.copyDropped` is a theorem, and
  `optTotal_of_kidGate` asks `StInv`, `TotInv` and `KidLoop` (`KidGate` at every output of the
  structural loop) only.  `KidCopy` and X17's Bool ask `J != 0` (guards unchanged).  Left: `KidLoop`
  of the compiler's output; the Bool's soundness for the Prop.  `full17_linked` untouched; axioms
  propext / Classical.choice / Quot.sound.
- `+to-straight` AT EVERY NEED; BOTH ENDS OF THE FINISH; `MemFinS2` FROM THREE MODEL ITEMS (track W15,
  2026-12-06, `reports-2026-12-06/track-W15.md`; four commits to `df7c03fc`).  `StraightTotal.lean`:
  `toStraightF_isSome` generalized in place to every need, the map path included (`RTot`, `rer_tot`,
  `rewriteBlob_tot`, `mapBlocks_isSome`).  `RunTotalSix.lean`: `NoInto`, `StraightAt`,
  `toStraightF_at`, `toStraight_of_run` over any need.  `RunTotalFin.lean`: `finPes_of` (both ends,
  replaces `finPes_some_of`), `finishLFCS2_of` without the end's answer, `SoftDoneFin`;
  `CompSccOfSoftMem.lean`: `memFinS2_of`.  `MemFinS2` asks `CovNode` (false until track L2),
  `+soft-done`'s answer (track L1), and NEW `NoInto` (no block jumps to the `%done` run's entry:
  `+to-straight` deletes that label after moving it to 0 and `+chase` `got`s every jump's block;
  EXECUTED at 501 / 501 runs, guard `entAll` in `checks/Ska/FinCoverCheck.lean`; CONFIRMED by
  the author: "it's a rooted DAG. the final block gets a reserved 0w0").  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- `leap`, AND `AB` THROUGH `+fork` / `+sect` (track O24, 2026-12-06, `reports-2026-12-06/track-O24.md`;
  two commits to `75188f62`).  `Ska/RawInvCLKUStepsS.lean`: the field `leap` (`leap_count_ll`, the
  mutual `lazyLeap_count_lu` / `leapForks_count_lu` / `leapBonds_count_lu`, `leapLoop_count_lu`);
  `kuStepsS_of` asks `crash` alone (after L1).  `Ska/TotInvGen.lean` (in place): `AB` = `ParNodup` and
  `ParLt` as one clause (`ab_iff`), `kimLz_nodup_of_gxl` gives the bound, `sectThread_parNodup :
  AB g → AB g'`; `Ska/TotInvGenRun.lean` (new): `trip_ab_of_bt`, `trip_ab_forkL`, `trip_ab_sect`.
  EXECUTED: `RawStRunCheck` modes 256 (`DownPar`) and 512 (`DefUniq`) hold before and after every
  sub-run of the 483.  Left: the `AB` induction over `runLCS2` (a state invariant in `kurT`), `crash`,
  `DownPar` / `DefUniq` as run facts, the finish steps.  `full17_linked` untouched; axioms propext /
  Classical.choice / Quot.sound.
- `+alias` DROPS THE DIRECT KIDS; `ReadsLoop` FROM `KidGate` (track O23, 2026-12-06,
  `reports-2026-12-06/track-O23.md`; three commits to `4c7d0271`).  `Ska/OptKidGate.lean` (new):
  `KidGate` as a Prop (`Dom` the path form of X17's `behind`, `TestSide`, `Behind`, `KidDirect`,
  `KidCopy`, `Guard`), the rules R1 / R2 / R4 of `+alias`, the walk invariant `KInv`, and
  `kidDirect_dropped` (the walk drops every DIRECT kid, with the renaming `old`).
  `Compiler/OptLinkTotalKid.lean` (new): `readsKept_of_kidGate`, `KidLoop`, `readsLoop_of_kidGate`;
  `optTotal_of_kidGate` in `PokeLinkOpt.lean` beside `optTotal_of_gated`.  Left: `CopyDropped` (the
  5 COPY kids, in 332 and 591), the link from X17's Bool to the Prop (`domsA` soundness), and
  `KidGate` of the compiler's output (the run side).  `full17_linked` untouched; axioms propext /
  Classical.choice / Quot.sound.
- HOW CLOSE REAL CODE COMES TO THE `CovNode` CRASH (track X18, TEST ONLY, 2026-12-06,
  `reports-2026-12-06/track-X18.md`; `9441bb22`, `tools/hoon/capmeet*.py`, `capmeet.txt`).  An
  instrumented copy of the patched library over the registered corpus (210 `%done` members), five
  `hoon.hoon` gates (1249), and the `mint` (2372), `ream` (3649), `nuck` (529) benches: `split-max`
  caps happen in real code (7 to 13 registers, always over a known skeleton; none in the registered
  corpus, whose splits are under `less` = `|`), `%both` with a `%none` part is common, and `%this`
  meets a cell often, but NEVER with a capped `%this`: at none of the 1,410 capped axes does the
  sure need or a sibling fork split the same region.  The new paths of the patched `sure-loop` (each
  a crash of the unpatched compiler) run 0 times outside W14's witness.  The author chose the fix
  in `sure-loop` (track L2).
- `GX` THROUGH EVERY RUN OF `runLCS2` (track O22, 2026-12-06, `reports-2026-12-06/track-O22.md`; three
  commits to `eb2e2fe1`).  `Ska/RawInvCLKURunCases.lean` (new): every case of `runLCS2` over any
  lift, `kurs_callLS`, `kurs_meanS`, `kurs_run`, `gx_runLCS2`.  `Ska/RawInvCLKUStepsS.lean` (new): the
  fields `fork` (`fk_loop`, `fk_forks`, `fk_bonds`, `kur_forkL`), `forkSure`, `sect`, `pastFork` of
  `KUStepsS`, and `kuStepsS_of` (asks only `crash`, after L1, and `leap`).  The step facts confirm
  the Hoon reading: `+fork` / `+fork-sure` take every register fresh, `+sect`'s tree is the two
  branch results under one fork, `+past-fork` only wraps kids.  Left: `leap`, `crash`, `AllB` with
  parameters below `re`, `DownPar`, `DefOnceR`.  `full17_linked` untouched; axioms propext /
  Classical.choice / Quot.sound.
- THE FACT OF `+fork`'S OUTPUT THAT `+alias` NEEDS: `forkGate` / `kidGate` (track X17, TEST ONLY,
  2026-12-06, `reports-2026-12-06/track-X17.md`; two commits to `5b2cc5ac`).
  `checks/Ska/KidGateCheck.lean`: the 55 blocks (20 straights) that read a register defined nowhere
  are all `+fork` kids (`+fork-need` 6019-6021) whose side of the Nock 6 is a crash (`+bomb`), entered
  only by `+fork`'s `%brz p`: DIRECT (50, `p` the conditional) or COPY (5, `p` a `+sect` join copy).
  `forkGate` (every read of a may-`~` register behind a test of ONE conditional on the side every `~`
  edge contradicts, tested registers conditionals or copies, guards chained) holds on 1,076 / 1,076
  raw straights and 483 / 483 compiles and FAILS on `witTwo` / `witMix`; `kidGate` survives the
  structural loop.  The author agreed with the rule and the guard chain.  Under `kidGate`, `+alias`
  drops the blocks by its own rules (R1 refinement, R2 meet, R3 `+param-info`, R4 fold): the plan of
  track O23.  Nothing proved; `full17_linked` untouched.
- `+coerce-soft` RETURNS; THE FINISH FROM THREE ITEMS; `CovNode` IS FALSE (A COMPILER CRASH) (track W14,
  2026-12-06, `reports-2026-12-06/track-W14.md`; four commits to `41eb41ca`).  `Ska/RunTotalFin.lean`:
  `softConsM_ret` (any sock but `%void`), `coerceSoftW_req`, `monoTryFold_ret`, `coerceSoftM_ret`,
  `bakeGo_nmem`, `bakeNeed_nb`, `finPes_some_of`, `finishLFCS2_of` (the finish from `CovNode`,
  `+soft-done`'s answer and the end's answer).  `CovNode` is FALSE in general (guard `W14`,
  `checks/Ska/FinCoverCheck.lean`): `+inter2-orig` caps one fork's MSG to `%this` (7 > `split-max`)
  but not another's cell (6), `+uni-need-ord` gives `[%both ~ Y]`, and `sure-loop` of `+coerce-lazy`
  crashes on the `%none` head (`?>  ?=(%none -.ned-target)`): the compiler crashes on the same bell
  (`track-w14/hoon/covnode3.hoon`, re-run by the coordinator).  Not reached by the corpus.  Asked of
  the author.  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- `GX`'S COUNT THROUGH THE SOFT RUN, FIRST PART (track O21, 2026-12-06, `reports-2026-12-06/track-O21.md`;
  three commits to `100060fc`).  `kurT` / `kurR` take a projection `π` (as `Trip`; `CM` is `π = id`),
  `kur_tail` / `kur_bin` a lift (`KULift`).  `Ska/RawInvCLKURunS.lean` (new): the count over `CMS`
  (`RBS`, `kuLift_liftS`, `rbs_walkLazyS`), `KUStepsS`, every soft step (`+mede`,
  `+collapse-lazy-atom`, `+kern`, `+kerf`, `+lazy-shut`, `+soft-bond`, `+need-ord-alloc-regs`), and
  `%6` on `%next` by fuel (`kurs_sixNext`: `+leap` / `copyAll`, `+kerf`, `+fork` / `+sect`,
  `+fork-sure` / `+sect`, `finS`).  `GX` CONFIRMED by the author ("the spirit of SSA"); proved from
  `re`-freshness, not assumed.  Left: the other cases of `runLCS2` and `kurs_run`, the fields of
  `KUStepsS` (`crash` after L1), `gx_runLCS2`, `ParNodup`'s `AllB`, `DownPar`, `DefOnceR`.
  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- THE FINISH: `+coerce-lazy`, `+add-ops` AT THE JUMP'S BLOCK, AND `+coerce-soft`'S WALK AT THE KEPT
  JOIN RETURN (track W13, 2026-12-06, `reports-2026-12-06/track-W13.md`; four commits to `d208cc3a`).
  `Ska/RunTotalFin.lean` (new): `CovOrd` (exactly the shapes `sure-loop` / `+coerce-soft` accept),
  `sureLoopS_ret`, `coerceLazyLS_ret`, `coerceFin_ret` (from the collapse fact `CovNode`, EXECUTED at
  2250 nodes: `checks/Ska/FinCoverCheck.lean`, asked of the author), `addOpsFin_ret`, `kept_covers`
  (the climb order `OrdLe` is FALSE: `msgOrd_falls`), `coerceSoftW_ret`, `coerceSoftW_fin` (from
  `OrdAlloc prev`, W12).  Left for `MemFinS2`: `CovNode`, `softDone softEmit` (after track L1),
  `+soft-cons` / `+mono-try-call` of `+coerce-soft`, `+to-straight` at a general need.
  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- `Gated` DOES NOT GIVE `ReadsLoop`: `GatedReadsLoop` AND `GatedWalkLive` ARE FALSE (track O20,
  2026-12-06, `reports-2026-12-06/track-O20.md`; commits `f1cfff54`, `9982a024`).  Witnesses `witTwo`,
  `witMix` (`checks/Ska/OptGatedWitness.lean`): `Gated` and the raw invariant but `ReadsIn`; the model's
  `optimizeF` and the pill's `+optimize` (`tools/hoon/gatedtwo.hoon`) crash: `+alias`'s join meets path
  conditions, so a block dead on every path is entered.  A common literal per case fails on 7 corpus
  straights.  `ReadsLoop` stays the premise of `optTotal_of_inv`; the property of emitted code that makes
  `+alias` drop such blocks is asked of the author.  Proved: `Opt.fold_fact_path` (`Ska/OptFoldPath.lean`).
  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- `TotInv` OF THE N-ARY SOFT FINISH: `Acyclic`, `NoLti`, `PassOK` THEOREMS; `ParNodup` THROUGH
  `+fork`, `+sect`, `+to-straight` (track O19, 2026-12-06, `reports-2026-12-06/track-O19.md`; six
  commits to `4e439e8c`).  `totInv_finishLFCS2_treap`, `optTotal_finishLFCS2_treap`
  (`Ska/TotInvFinish.lean`): premises `DefFirst` (the soft-emit patch, track L1), `ParNodup`, `DownPar`,
  `DefOnceR`, `ReadsLoop`.  The per-block clause through `+fork`'s recursion (`bt_forkLoop` ..
  `bt_forkL`, given distinct sure needs: `kimLz_nodup_of_gxl`), `+sect` (`sectThread_parNodup`, from
  parameters below `re`), `+to-straight` on both paths (`toStraightF_parNodup`, from the proxy fact).
  EXECUTED at every sub-run of the 483 (`RawStRunCheck` modes 64, 128) and at the finish
  (`TotInvGenCheck`): the lazy trees' registers distinct and below `re` (`GX`), parameters distinct,
  below `re`, never a proxy; asked of the author.  `full17_linked` untouched; axioms propext /
  Classical.choice / Quot.sound.
- THE `+soft-emit` HEAD READ IS DEAD IN THE CODE THAT RUNS (track X16, test only, 2026-12-06,
  `reports-2026-12-06/track-X16.md`; commit `a78b7abf`, `tools/hoon/softhead.py`).  The head's `%mov`
  of a part the callee needs whole reads the register where the bond makes an atom constant
  (`+crash-need`'s soft `%&` branch); `+alias` forwards it, so the optimized code has 0 undefined
  reads and 0 differences from `+mink`; the raw straight executes it with no product change.  11 such
  entries in 658 (scan of 215 cases), one shape.  The user's question led to the patch of
  `+crash-need` / `+soft-emit` (the immediate in the head), tested by X16 (section 8): 0 bad entries,
  the optimized straights literally identical.
- `CollapseAgree` AT `%mean` (track M7, 2026-12-06, `reports-2026-12-06/track-M7.md`; five commits to
  `c63e3933`).  `softBond_up` (the `+soft-bond` block extracted); `%mean` in `simFrag` / `sim_run`
  (`+mean-konst`, the body under `%next`, `lazyBoundS_rel`, the trap with `snd` true / false) under
  the new named hypothesis `MeanOK` of the environment (`sound`: `snd` is `soundS` where it answers;
  `pure`: the flag is `cod` where it answers), true at the table by definition (`meanOK_tab` from
  `snP_soundS`), so `finalStillT_frag` gets no premise; `MeanOK.pure` executed at every `%mean` bell
  (241/241, 105/105); `pastIfS_rel`'s `hsnd` weaker.  `%6` under `%next`: the arm pairs
  `softFork_rel` (soft blocks), `unsS_rel`, `sectS_rel`, `forkSure_rel` proved; `+fork` against
  `+laze-branch` and the assembly left.  Registered keys stay 78 of 105 (the 27 all need `%6` under
  `%next`); one-poke 223 -> 225.  `full17_linked` untouched; axioms propext / Classical.choice /
  Quot.sound.
- EVERY CALLEE NEED AT THE DONE ENVIRONMENT IS `OrdAlloc`, AND THE `%done` RUN OF A MEMBER ANSWERS
  (track W12, 2026-12-06, `reports-2026-12-06/track-W12.md`; commit `63e5d64b`).  W9's open lemma
  closed: `+bake-need-ord` builds `OrdAlloc` shapes (`ordAlloc_bakeNeedOrd`) and the kept join of two
  keeps it (`kept_alloc`); through `entKeep_of_bake` / `tabOf_need_inv` (generalized, the `Canon`
  lemmas are instances) the table's needs and every loop entry are `OrdAlloc` (`envTab_need_alloc`,
  `entInv_finalSt`), so `envDoneS2_need_alloc` covers `%mean` traps with NO change to
  `CalleeNeedsAlloc`.  `SoftCases` is per nomm (the needs of `trapBells`).  `RunPre` at
  `envDoneS2` from the existing `runPre_of_hint` / `hintOkM_of_noAx0`.  `Glue.doneRun_some`: the
  `%done` run answers; `DoneRunTotal` weaker in place (only `MemFinS2`, the finish answering, left;
  `doneRunTotal_of_old`).  `EntKeep.msg` generalized in place.  `full17_linked` untouched (byte-identical
  `#print`); axioms propext / Classical.choice / Quot.sound.
- THE AUTHOR'S GATING RULE AS A STATIC INVARIANT (`Opt.Gated`), EXECUTED, AND `ReadsLoop` FROM IT
  (track O17, 2026-12-06, `reports-2026-12-06/track-O17.md`; five commits to `910976f7`).
  `Opt.Gated` (`Ska/OptGated.lean`, decidable over O10's fold with X10's `~`-skipping rule): a
  parameter that may hold `~` carries the literals of its `~` edges (copied through join parameters),
  and every real read of it at a fold-live block contradicts each case on a register defined there
  (the nesting); `%mov` and jump arguments are moves (the interpreter carries the poison, `+read`
  crashes on it).  Executed, no failure: all 1,076 raw straights (immediates put back from the mugs:
  7 fail on the mugs), the structural loop's output on all 1,076, code emission's straight at all 483
  compiles; `Gated ⇒ ReadsKept` on 1,075 (591 not run) and the 483; O10's witnesses fail it, their
  gated versions pass.  Proved: `gated_reads`, `gatedReadsLoop_of`, `optTotal_of_gated` (from
  `StInv`, `TotInv`, `Gated`, given `GatedReadsLoop`).  Left: the model statements `GatedWalkLive`,
  `GatedLoopKeeps` (executed), and `Gated` of code emission's straight.  `full17_linked` untouched;
  axioms propext / Classical.choice / Quot.sound.
- `RunLFSt` AND `StInv` OF THE N-ARY SOFT STRAIGHT ON TREAPS WITH NO PREMISE (track O18, 2026-12-06,
  `reports-2026-12-06/track-O18.md`; commits `cc3c21e7`, `5f8b1ca4`, `fed329a9`).  Every case of
  `RawStCases` is at a general soft map (`LiftOK` keeps `sf`, sub-runs chained by `RunOK.at`), so
  `runOK_runLCS2` is at the real map `(·.soft)`.  Steps that change only `req` (`+kern`, `+kerf`,
  `+collapse-lazy-atom`, `+lazy-shut`, `+fin`, `+mede`) go through `OSt.ask`, reusing the walk
  lemmas over the new `Compiler.KeptAsk`, the parent of `KeptRun` (shared
  `CompSccLoopSoftOk.lean`, generalized in place).  Entry creation: `softBond_spec` (`+soft-bond`
  re-keys the call entry, head and last change, plain stays the call block), `o_softBond` (S2 to S5
  through `SoftI.del` / `put`) in `post_callLS` and `post_meanS`.  `softEndSt` is a theorem;
  `softDoneSt_of_end` / `softDoneSt_treap` lose that premise; `runLFSt_treap`,
  `stInv_finishLFCS2_treap` are one-line instances of the general forms.  `full17_linked`
  untouched; axioms propext / Classical.choice / Quot.sound.
- `CollapseAgree` AT THE SOFT CALL AND THE DROPPED HINTS: THE REGISTERED CORPUS 46 -> 78 OF 105 KEYS
  (track M6, 2026-12-06, `reports-2026-12-06/track-M6.md`; branch `-j`, six commits to `326a1df4`).
  Counted first (`checks/Ska/CollapseRegCheck.lean`, `missM`): the registered corpus has no kept
  hint and no memo key, every hint is `%fast`; the 27 keys still outside all have a `%6` under
  `%next` AND a `%mean`.  `sim_run` covers the hints `+run` drops with no new clause (`pair_steps`
  generalized in place).  The soft call: `SimAt` concludes `RUp` (new pairs only at blocks made
  during the run, older blocks keep their soft test), `callBlock_up` (the call block with
  `+soft-new`), `Inv.ext` / `SfRel.soft` generalized in place; the named hypothesis `NoSoftAt`
  replaced by the weaker `SofAgreeAt` (the two soft tests agree: holds at every direct call of both
  corpora).  `pastIfS_rel` (`%mean`, first step, named hypothesis `hsnd`).  `finalStillT_frag`
  widened in place; loop members 20 -> 27 of 40; one-poke corpus 87 -> 223 of 241 keys.
  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- FOUR OF THE FIVE FIELDS OF `SoftCases` ARE THEOREMS (track W11, 2026-12-06,
  `reports-2026-12-06/track-W11.md`; commits `0d870d79` .. `0e90a2cd`).  `col` (`colRet_S`), `mede`
  (`medeLS_ret`): `+mede` and `+collapse-lazy-atom` over a lift, a walk and a crash step; `six`
  (`sixT_of` at `liftS`: `%6` under `%next` over a lift, `sixNextLT`); `call` (`callLS_ret`).  `mean`
  restated WEAKER: the case returns (`meanS_ret`) given only the trap's need at a `%mean` with no
  constant, `∃ nb, env.need b = some nb ∧ OrdAlloc nb` (an environment fact; Hoon 4337-4349,
  `+callee-need` 4631).  Generalized in place: `crashNeed_ret`, `medeLoop_ret`, `medeL_ret`,
  `collapseGate_ret`, `medeN_ret`, `collapseN_ret`, `optRunT`, `branchesT`, `sixSimpleT`, `sixForkT`,
  `sixT_of`, `sixNextLC_sure`; `collapse_ret` gains `≠ none`; defs `SixSimpleT`, `SixForkT` removed.
  NOTE: `hintKeyBells` excludes `%mean` bells, so `CalleeNeedsAlloc` does not cover them.
  `LoopLeft`, `LinkedLeft`, `full17_linked` unchanged; axioms propext / Classical.choice /
  Quot.sound.
- THE SOFT CLAUSE A PARAMETER OF THE RUN INVARIANT (track O16, 2026-12-06,
  `reports-2026-12-06/track-O16.md`; commits `7d99c66f`, `626f82ad`, `a028a73e`).  `RunPre`,
  `RunPost`, `RunOK π sf`, `OSt`, `OLz`, `OPost`, `OGoal`, `SixPost` take the soft clause (`PL`: the
  `plain` / `last` of the entries; `SoftI`: `SoftMapOK` and labels below `bo`), generalized in place;
  the `CM` theorems are the instance at `softNil` with their statements (`runLUSt`,
  `stInv_finishLUCH`, `runLFSt_of_softDone`).  The frame lemmas carry it while the map changes
  across sub-runs (`OSt.trip`, `quiet`, `emit`, `bare`, `sub`, `post_copyL`, `o_twoRunCopy`,
  `rg_sixBranches` with `rg_sect`'s new `SameAt` conjunct); entry lemmas `SoftI.put` / `del` / `ask`,
  `pl_put`, `pl_del`, `softAsk_soft`.  Left: the case texts at a general map, entry creation in
  `post_callLS` / `post_meanS`, `SoftEndSt`.  `full17_linked` untouched; axioms propext /
  Classical.choice / Quot.sound.
- `runLCS2` ANSWERS FROM FIVE NAMED CASES (`SoftCases`); `Ret` / `Post` / `RunT` OVER `StateT σ Option`
  (track W10, 2026-12-06, `reports-2026-12-06/track-W10.md`; commits `194e82e1`, `03a87411`,
  `c5c64f1d`).  T's `Ret`, `Post`, `RunT` generalized in place: a class `HasGen` gives the `Gen` part
  (the identity at `Gen Map`, `.g` at `GenSf Map`), every old statement the instance `σ := Gen Map`;
  `LiftRet` (`liftRet_id`, `liftRet_liftS`).  Each case text of O13's `RawStCases` has ONE totality
  proof for both runs (`consG_ret`, `n3G_ret` .. `n12G_ret`, `n7T`); `runLCHR_ret` re-proved through
  them (`runLCHR_eq_*G` by `rfl`); `kernGate_ret` over the lift and the gate's last step; `kernS`,
  `kerfS`, `lazyShutS`, `finS` return.  New `Ska/RunTotalSoft.lean`: `runLCS2_ret` from `SoftCases env
  snd` (fields `col`, `mede`, `six`, `call`, `mean`: model facts, not proved).  `LoopLeft.run` not
  restated (`SoftCases` is over every state).  `full17_linked` untouched; axioms propext /
  Classical.choice / Quot.sound.
- `RunLFSt` FROM THE SOFT CLAUSE AT THE END OF THE RUN (track O15, 2026-12-06,
  `reports-2026-12-06/track-O15.md`; commits `7aa78c62` .. `005c76bd`).  New `Ska/RawStSoftEmit.lean`:
  `qm_softCutM`, `qm_softCutsM`, `bst_softTry`, `bst_softFlagLoop`, `bst_softFlag` (with the `BoM`
  bounds of each segment); `rg_softEmit` (one entry's `+soft-emit`, every branch, `%mean` included,
  keeps `RG` and the frame, from `RG` and `SoftEnt`); `rg_softDoneL` (the list, entries apart:
  `SoftApart`); `SoftMapOK.coerce` (`+coerce-lazy` keeps the clause, through `KeptI` /
  `kcs_coerceLazyLS` at the invariant `SoftAs`); `softDoneSt_of_end : SoftEndSt → SoftDoneSt`,
  `softDoneSt_treap` (`mem_tap`, `tap_keys_nodup` discharge the `tapS` premises on treaps).
  `BEx` takes a jump with its arity, `BSt.emitB` / `bst_monoTryLoop` return `BMove`, `monoTryStep`
  shared (O14's file, no other user).  Left: `SoftEndSt` (the soft clause right after `runLCS2`
  from `gen0`: `RunOK` with an invariant parameter).  `full17_linked` untouched; axioms propext /
  Classical.choice / Quot.sound.
- `needOrdAllocRegs` AT THE COLLAPSE'S `ord` IS A THEOREM: `run` AND `ans` NO LONGER ASK IT (track W9,
  2026-12-06, `reports-2026-12-06/track-W9.md`; commits `ed8b16a2`, `faa1c1a1`).  `OrdAlloc` is the
  one predicate for the author's two normalizations of `$need` (Hoon 2842: `[[%none ~] [%none ~]]`
  and `[%both x [%none ~] [%none ~]]`, the two `?<` of `+need-ord-alloc-regs`), moved unchanged to
  `Ska/ShapeColAlgN.lean` beside `ordNormal` (`Canon` not extended: `kept_canon` would be false,
  witness in the report).  `CleanS` is `OrdAlloc` of the shape (in place; `cln_allS2`, `cln_all6`
  re-run); `shapeColT_all` once over any predicate the collapse steps keep, `shapeColT_ordAlloc` its
  instance (`I1.AllN`, `i12_normal`, `l2i_normal` generalized over a predicate); `shapeColT_ordAlloc_s2`,
  `Compiler.allocRegs_s2`.  `MemFinS2`, `OneAnsT` WEAKER in place; `LoopLeft`, `LinkedLeft`,
  `full17_linked`: same text, weaker content; axioms propext / Classical.choice / Quot.sound.
- `optTotal_of_inv` TAKES `ReadsIn` AT THE BLOCKS THE WALK KEEPS; `TotInv` EXECUTED ON CODE
  EMISSION'S STATES: A `DefFirst` FINDING (track O12, 2026-12-06, `reports-2026-12-06/track-O12.md`;
  commits `af6327a2` .. `023c106c`).  `FirstKeep` has one `loop` field (the whole `structLoop` as
  `optimizeOnce` runs it) and `alias`; `Compiler.optTotal_of_inv` takes `ReadsLoop` (`ReadsIn` at the
  blocks the first walk of `+alias` keeps on the `structLoop` output: `ReadsKept`, `firstKeep_kept`,
  no extra hypothesis); O8's `FoldSound` form and plain `ReadsIn` are instances (`readsLoop_of_fold`,
  two `example`s); `firstKeep_fold` removed.  Executed (`checks/Ska/RawInvRegFold.lean`): on 19 of the
  20 straights with a bad read the walk drops exactly the bad blocks (591 too slow interpreted).
  New `checks/Ska/TotInvGenCheck.lean`: at the 483 compiles every per-block clause holds on all
  blocks of code emission's states; FINDING: `DefFirst` fails on the compiler's own raw straight at
  `w2`, `w3`, `m6` (soft self calls under a dynamic hint): `+soft-emit` puts `+soft-cut`'s move into
  the call's head block, before the bond block that defines the moved register (the `%imm` of
  `j.s 5`); the model's `+optimize` returns there and `ReadsIn` holds (track X16 tests run time).
  New `Ska/TotInvGen.lean`: `AllB`, `BTrip` (on O11's `Trip`), 14 `bt_*` emitter lemmas.
  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- `RunLFSt` FROM ONE PREMISE ABOUT `+soft-done` (track O14, 2026-12-06,
  `reports-2026-12-06/track-O14.md`; commits `652857f8` .. `f0fbf9f2`).  New `Ska/RawStFin.lean`:
  `qs_coerceLazyLS` (`+coerce-lazy` with soft calls makes no label), `o_coerceSoftM` (`+coerce-soft`
  adds fresh blocks only), `runLFSt_of_softDone : SoftDoneSt → RunLFSt`, `stInv_finishLFCS2`
  (`finishLFCS2_stInv` with `SoftDoneSt` its only premise).  New `Ska/RawStSoftDone.lean`:
  `rg_batch` (old blocks re-pointed into fresh ones keep `RG` with a rank built once, from a cap per
  fresh label: no single re-point keeps a rank), the batch state `BSt` along the steps (start,
  quiet, emit, emir, end), `bst_monoTryLoop`.  Left: the branches of `softEmit` and the `soft`
  clause of the `CMS` run post (per entry: `plain` and `last` hops, distinct labels; "`plain` and
  `l` are never lazy entries" from the Hoon, told to the author).  `full17_linked` untouched; axioms
  propext / Classical.choice / Quot.sound.
- `run` AND `ans` NO LONGER ASK `nex.th.args = []`; THE REST EXECUTED AT THE 501 `%done` RUNS
  (track W8, 2026-12-06, `reports-2026-12-06/track-W8.md`; commits `ed964368`, `3cb9db2e`,
  `39fdaaa7`, `0066d32c`).  New guard `checks/Ska/DoneFinCheck.lean` (38 s): at the 501 `%done`
  runs of `SureNormCheck` the run answers with no argument, `shapeColT` answers, `needOrdAllocRegs`
  answers at its `ord`, `finishLFCS2` answers at `~` and at 909 pessimized needs: NOTHING FAILS;
  every sure need and every `ord` is `OrdAlloc` (only 9 runs have a `%both` at all).  New
  `Ska/SoftRunArgs.lean`: `runLCS2_args`, `runLCS2_done_args` (from a goal with no argument the
  soft run returns a jump with none); `Ends` / `RunNoArgs` (`Ska/RunAsserts.lean`) generalized in
  place from `CM` to every `StateT σ Option` (the `ends` macro's bind step a `refine`).
  `MemFinS2`, `OneAnsT` restated WEAKER (no `args = []`).  FINDING: "a canonical `ord` suffices"
  is false: `Canon` / `ordNormal` exclude only `%pair` of two `%none`, `+need-ord-alloc-regs` also
  crashes on `%both` of two `%none`; the missing fact is `OrdAlloc` of the collapse's `ord` (a run
  invariant on the sure needs, then `+sure-of` / `+inter2-collapse` keeping it).  `LoopLeft`,
  `LinkedLeft`, `full17_linked`: same text, weaker content; axioms propext / Classical.choice /
  Quot.sound.
- THE RUN INDUCTION: EVERY CASE OF `runLCS2` AND `runLCH` MEETS THE RUN'S POST; `RunLUSt` IS A
  THEOREM (track O13, 2026-12-06, `reports-2026-12-06/track-O13.md`; commits `1084aa18`,
  `71cdabc0`, `d8f77347`, `c66100b7`, `db914970`, `552f6444`).  New `Ska/RawStCases.lean`: each case
  of `+run` written ONCE over `StateT σ Option` with a projection to `Gen` and a lift of the `CM`
  steps (`LiftOK`; the steps the two runs do differently are parameters with a spec: `ColOK`,
  `KerfOK`, `FinOK`), `runLCS2` and `runLCH` equal to these texts by `rfl`, so one case lemma serves
  both runs (`post_consG`, `post_n3G` .. `post_n12G`, `post_runLC0`, `post_runLC1`, `post_meanS`);
  **`runOK_runLCS2`** (induction on the `Nomm`).  New `Ska/RawStRunLCH.lean`: `%2` over `CM`
  (`post_callLM`: `callL`, `callDM` with the `mono` call blocks), `%mean` (`post_meanH`);
  **`runOK_runLCH`** (any `mono`), **`runLUSt`**, **`stInv_finishLUCH`** (`finishLUCH_stInv`
  without its premise).  `OSt.emitBlock` (`+emit` of any block whose jumps fit) with O11's
  `OSt.emit` its instance.  `RunLFSt` is not yet a theorem: its run part is (`runOK_runLCS2`); left
  are the post-run steps of `finishLFCS2` (`coerceLazyLS`, `softDone softEmit`, `addOps`,
  `coerceSoftM`).  `full17_linked` untouched; axioms propext / Classical.choice / Quot.sound.
- `runShape` ANSWERS AT THE SWEEP STATES: THE FIELDS `may` AND `must` OF `LoopLeft` ARE GONE (track
  W7, 2026-12-06, `reports-2026-12-06/track-W7.md`; commits `b7eb4d03`, `69d56373`, `961898bd`,
  `33de1a5c`).  `LzAll P R` (generalized in place) carries the fork-label relation `R` (the old uses
  at `NoLab`; W6's `LabOk` replaced, `lazeCopy_some` under a functional `R`); `lzAll_branch` gives
  fresh pairs, `lzAll_sect` takes `R` at the fresh pair: W6's fork-label invariant HOLDS in the
  model (Hoon: `+laze-branch` pairs (i, i+2), (i+1, i+3), `+laze-sect` (i, i+1), `+laze-copy` the
  last entry wins, the model's `lastF`).  New `Compiler/CompRunShapeTot.lean`: the existence lemmas
  `lazeFrom_ex` (axis at least 2), `lazeInto_ex` (axis not 0, `LzNZ`), `lazeLeaps_ex` (`NoAx0`),
  `lazeBranch_ex`; the `Ok` calculus; `runShape_tot` (the model's `+run-shape` answers at the class
  `RsClsF`, `CallCode`, `ShapeOKQT`, `NoAx0`, from a goal with no look at 0 whose labels pair by
  `LabRel`, ending in an extension of the labels), `runShape_done_some`.  `Glue.sweepRunTotal_of_cls`
  (`SweepRunTotal` at every loop state and every `top`, from `sweepCls_of_states`, the class part of
  `sweepStat_of_states` split out).  The fields `may` / `must` of `LoopLeft` and the premises
  `hmay` / `hmust` of `nestOwn_of_m2`, `nestOwn_tab`, `nestLoopLeaves_tab` are GONE; `LoopLeft`
  keeps `envIs`, `run`, `fdata`.  `LinkedLeft`, `full17_linked`: same text, weaker content; axioms
  propext / Classical.choice / Quot.sound.
- `RawSt` ALONG `%6` ON `%next` (WHOLE) AND `callLS`; THE ENTRIES LEMMAS; THE RUN'S COMMON FRAME
  (track O11, 2026-12-06, `reports-2026-12-06/track-O11.md`; commits `4e444a1e` .. `d20e931f`).
  `Ska/RawStSix.lean`: the frame of one case of the run (`OSt`, `OJ`, `OLz`, `OPost`; `OPost.post`
  gives `RunPost`; `OSt.sub` puts a sub-run's post in the case's frame, no `Fr.te` bookkeeping).
  New `Ska/RawStSixNext.lean`: the suffix after `+sect` (`o_sixForkTail`, `o_hopShutCopy`),
  `post_copyAll`, `post_sixForkC`, `post_sixSimpleC`, `post_sixNextLC` (the fuel loop) and their
  `CMS` forms.  New `Ska/RawStCall.lean`: `post_callLS` (all four paths), `o_twoRunCopy` (the tail
  `%cons`, `%5`, `%10`, `%12`, `%2` share), `o_callTail`, `o_simpleNextL`, `o_kerfHead`, `pastL_th`.
  New `Ska/RawStEnt.lean`: the entries lemmas of `pastL`, `lazyBound`, `intoL` / `intoLoopL`,
  `splitL`, `fromL`, `pastFork`, `lazyShut(S)`, `leap`.  `liftS_run` restates `Comp.liftS_some`
  (an import of `CollapseArms` would tie these files to `RunShape.lean`; to merge later).  LEFT:
  the other cases of `RunOK (·.g) (runLCS2 ..)` (report section 3 names the lemma per case),
  `runLCH` over `CM` with `callLM`, the post-run steps, `RunLFSt`, `RunLUSt`.  `full17_linked`
  unchanged; axioms propext / Classical.choice / Quot.sound.
- `FoldDead` IS A DEFINITION; `FoldSound` AT IT IS FALSE (findings, executed, the Hoon agrees)
  (track O10, 2026-12-06, `reports-2026-12-06/track-O10.md`; commits `36abc018`, `5c56076a`,
  `676735a2`).  New `Ska/OptFold.lean`: `Opt.FoldDead strict` (computable; the `bbTopo` order,
  predecessors through `revCfg`; ops as `+alias`: `%mov` copies the fact, `%lob` gives is-loob,
  `%imm` 0/1 its fact; the twin's op rule fails: `+remove-hops` makes a fold-dead block live,
  witness `witMov`); `checks/Ska/RawInvRegFold.lean` evaluates THAT definition and gets the twin's
  fold-dead blocks on all 1,076 (O8's results hold for it).  FINDING: X10's `+param-info` rule is
  not monotone (more facts upstream can kill the edge that passed a register, leaving `~` edges).
  `wit`: `+remove-useless-branching` makes a fold-dead block live (`FoldSound.rub` false);
  `witWalk`: `+alias` folds a `%clq` the fold leaves open and walks into a fold-dead block
  (`FoldSound.walk` false); `witRun`, `witWalk` pass the raw invariant's other 12 clauses and
  `ReadsIn` outside their fold-dead blocks, yet the model's `optimizeF` and the real `+optimize`
  crash on them (`tools/hoon/foldrub.hoon`: `%witrun %.n`, `%witwalk %.n`, `%wit %.y`).  So a static
  `Dead` on the raw blocks does not work; the parameter rule from surely kept edges fails on 332
  and 591 like `strict`.  On the author's question: on hand-written straights a parameter CAN have
  `~` on every kept edge while a dropped edge passes a register; whether the generator makes it is
  open.  DECIDED by the coordinator (O10's option 1, the author's own words "defined on the blocks
  left after folding"): `Dead` is the walk's drop set (`¬ KeptBy`) on the output of `structLoop`.
  No statement changed.
- `NeedNormal` AT THE SWEEP STATES IS A THEOREM; `may` / `must` ASK ONLY THAT `runShape` ANSWERS
  (track W6, 2026-12-06, `reports-2026-12-06/track-W6.md`; commits `1f49d2fd`, `9097835b`,
  `dbc4a20f`).  `canon_iff_ordNormal` (W1's `Canon` on `NeedOrd` is `ordNormal`); every compile of
  a real configuration at every mode gives a canonical `need-new` (`canon_compRealS2`,
  `entKeep_real`; W1's `canon_compRealS2_must` is its instance, gone); the invariant `EntKeep`
  closes every state of the `%may` / `%must` sweeps and the end of `+compile-scc-in`
  (`EntKeep.compileSccIn`, `entInv_maySt`, `entInv_mustSt`); `tabOf_need_canon`;
  `needNormal_maySt`, `needNormal_mustSt` (new `Glue/SweepNormal.lean`).  Restated WEAKER in
  place: `SweepRunTotal` loses its `mode` parameter and the `NeedNormal` disjunct (`may`, `must`:
  `runShape` answers, nothing else); `nestOwn_of_m2` takes canonical callee needs, discharged by
  `envTab_need_canon` in `nestOwn_tab`.  EXECUTED (`SureNormCheck`, `allMembersOk`): `runShape` and
  `lazeRealG` (`%must`, `%may`) answer at EVERY member of all 109 sweep states (244 pairs, not only
  where the compiles took them).  The fail points `sixShape`'s fuel (`sixDeep_noAx0`), `soundS`
  (`SfClosed`) and callees with no need (`calleeNeedTotal_tab`) are theorems at the sweep states;
  `lazeCopy_some`: `+laze-copy` answers on two `laze`s whose forks agree on their labels (`LabOk`;
  the Hoon's `?> =(o.n.e o.n.u.m)`).  LEFT: the totality induction over `runShape` (`LabOk` of its
  `laze`s; existence lemmas for `lazeFrom`, `lazeInto`, `lazeLeaps`, `lazeBranch`).
  `full17_linked`, `LinkedLeft`: same text; axioms propext / Classical.choice / Quot.sound.
- THE RUN STATEMENT OF `RawSt` (`RunPre`, `RunPost`, `RunOK`) WITH `Keep`; THE `%6` BRANCHES UP TO
  `+sect`; THE SOFT STEPS QUIET (track O9, 2026-12-06, `reports-2026-12-06/track-O9.md`; commits
  `fbb7613b` .. `5e55fb94`).  `GTrip π T A` relates a run's two ends by `Fr T ∧ Keep A` (every
  `hr_*` step keeps `Keep`); new `Ska/RawStSix.lean`: `RunPre` (the goal's entries in `[1, bo)`, a
  `%next` goal's jump passes nothing), `RunPost` (`Keep` off the goal's entries, where the result
  jumps, where its lazy entries are), `RunOK`; `rg_sixBranches` (the two branch posts as
  hypotheses, ending in `rg_sect`) with its instances `rg_sixSimple`, `rg_sixFork` (one lemma for
  `CM` and `CMS`); `post_copyL`.  `QuietOn π` generalizes `QM` to any projection (`GTrip.quiet`
  takes it; 15 callers wrap by `QuietOn.ofQM`); new `Ska/RawStSoft.lean`: `kernS`, `lazyShutS`,
  `crashNeedS`, `medeLoopS`, `collapseGateS`, `walkLazyS`, `softAsk`, `softNew`, `withSoft` quiet,
  the triples `hr_kerfS`, `hr_lazyShutS`, `hr_softBond`, `hr_medeLS`, `hr_collapseHead`,
  `hr_collapseLazyAtomLS`.  EXECUTED: `Keep` is the frame check's clauses 2, 3; mode 32 of
  `RawStRunCheck` for the new clauses: 0 failures at 483 compiles.  LEFT: the `%6` suffix after
  `+sect`, `callLS`, the entries lemmas (`pastL`, `lazyBound`, `intoL`, `fromL`, `pastFork`,
  `lazyShut`), the run induction over `runLCS2` / `runLCH`, the soft emitters of `softDone`.
  `full17_linked` unchanged.
- `may` ASKS ONLY THAT `runShape` ANSWERS; NO LOOK AT AXIS 0 AT EVERY NOMM; `ans`, `must` WEAKER
  (track W5, 2026-12-06, `reports-2026-12-06/track-W5.md`; commits `8b87774a` .. `a598544a`).
  New `Compiler/CompRunShapeKeep.lean`, `CompRunShapeNorm.lean`, `CompOneRunGInv.lean`:
  `runShape_all` (one induction over `+run-shape` for any `P` with `SureKeep env P`, arms shared
  by both halves), `runShape_nz_all` (the `laze` looks at no axis `0`: NO premise, not even
  `NoAx0`; the author confirmed the invariant 2026-12-06), `runShape_normal_all` (normal under
  `NeedNormal env`: every callee need of the environment normal), `lazeReal_some`; `oneRun_ginv`
  (`GInv` of the one-bell run at `OneStat`: the `GRes` half of `comp_run_softChain2` at the empty
  rest predicate, no `CCBelowD`), `oneRun_shapeColT`.  Restated WEAKER in place:
  `SweepRunTotal` (`may`: `runShape` answers; `must`: that and `NeedNormal` of the sweep's
  environment, or the old statement; `sweepRunTotal_of_lazeReal`), `OneAnsT` (`ans`: `∀ ord,
  shapeColT .. = some ord → ..`; `oneAnsT_of_old`).  FINDING (model, read off, not executed):
  normality of the `laze` needs a premise: `[2 [0 1] [1 f]]` with a callee need `[%pair [%none ~]
  [%none ~]]` roots the `laze` there.  The table's needs are `+bake-need` outputs, normal by W1's
  `canon_bakeNeedOrd` (`Canon` on `NeedOrd` is `ordNormal`), so this is a missing bridge, not a
  model fault.  LEFT: `NeedNormal` at the sweep states, `runShape` crash-freedom, `MemInfo.fuel`
  (about 30 files).  `full17_linked`, `LinkedLeft`: same text; axioms propext / Classical.choice
  / Quot.sound.
- `optTotal_of_inv` TAKES `ReadsIn` OUTSIDE A SET `Dead` OF BLOCKS (track O8, 2026-12-06,
  `reports-2026-12-06/track-O8.md`; commits `75cb1e1c`, `6a179d05`, `4721bb80`).  EXECUTED
  (`checks/Ska/RawInvRegFold.lean`, about 70 s): a Bool twin of `+alias`'s fold (facts `0` / `1` /
  is-loob, X10's rule for a parameter with some `~` arguments): `ReadsIn` outside the fold-dead
  blocks holds on all 1,076 raw straights and after the model's `structLoop`; the 55 fold-dead
  blocks are exactly the bad blocks of O3's 20, and stay fold-dead or vanish.  With the strict
  parameter rule (facts only when every edge passes a register) 332 and 591 fail.  Generalized
  in place (no copies): `WIn`, `readS`, `winv_kept`, `winv_walk`, `aliasRetN_of`, `alias_readsIn`,
  `structLoop_reads`, `optimizeOnce_totalN`, `optLoop_totalN`, `optimizeF_totalN`,
  `opt_gate_totalN_of`, `optTotal_of_inv` (premise: `ReadsOut` outside `Dead` and `FoldSound Dead`;
  plain `ReadsIn` is the instance at `Dead` empty, `foldSound_none`); new `ReadsInK`, `KeptBy`,
  `FirstKeep`, `Compiler/OptLinkTotalFold.lean`.  LEFT for the third premise: the definition
  `FoldDead` in `lemmas/`; `FoldSound.walk` (the walk keeps no fold-dead block; uncovered: `%mov`
  merging registers, a parameter whose kept edges all pass `~`) and `FoldSound.hops` / `.rub` /
  `.middle` (model theorems); `ReadsOut` of the raw blocks (generator fact).
- ONE TRIPLE; `RawSt` ALONG `+fork-need`, `+fork-sure`, `+fork`, `+sect` (track O7, 2026-12-06,
  `reports-2026-12-06/track-O7.md`; commits `d1461b50` .. `c43af8fd`).  Aim 0 (the user's rule:
  generalize, do not copy): `Raw.Trip` (`Ska/RawInvCAT.lean`) is the one triple, with the state
  invariant and the end relation as parameters; `HT` (jumps down, no re-pointing) and O6's
  `GTrip` are abbrevs of it, their lemmas instances; every user of `HT` builds with its statement
  unchanged (2 files, +109 / -68).  New `Ska/RawStFork.lean` (1,369 lines): `rg_forkNeed`,
  `rg_forkSure`; the mutual `rg_forkLoop` / `rg_forkForks` / `rg_forkBonds` and `rg_forkL` (the
  closed-set lemma proved once: islands `Isl`, `Isl.reach`, per fork entry); `rg_sect`,
  `rg_sectThread` (reusing `k6s_fold`, `k6s_jab`, `k6s_lensHop`).  No emitter broke the executed
  invariant.  LEFT for `RunLFSt` / `RunLUSt`: the run post must carry `Keep` (blocks off the goal
  entries unchanged; the first blocker: without it the join facts of `+fork` do not survive the
  branch runs), `sixNextSimple` / `sixNextFork`, the soft steps of `CMS`, `callLS`, the run
  induction over `runLCS2` / `runLCH`, the soft emitters of `softDone`.  No statement changed;
  `full17_linked` unchanged; axioms propext / Classical.choice / Quot.sound.
- THE SOFT RUN KEEPS EVERY SURE NEED NORMAL AT EVERY NOMM; THE COLLAPSE PART OF `run` IS A
  THEOREM (track W4, 2026-12-06, `reports-2026-12-06/track-W4.md`; commits `10770c3b`,
  `b928ddeb`, `0596006d`, `23e5dbf9`, `7fafb994`).  EXECUTED (`checks/Ska/SureNormCheck.lean`, 20
  s): at the 501 `%done` `runLCS2` runs of the registered corpus and the 109 sweep `laze`s of
  `runShape`, every sure need normal, no look at axis `0`, `i12` and `sureOfS` answer: nothing
  fails.  Generalized in place: `ClnFor run n`, `NormRun run s0 nm` take the run (the old ones
  their instances at `runLC env`, `gen0`).  New `Compiler/CompRunAllNormSoft.lean`:
  `cln_allS2`, `normRun_s2`, `l2i_allN_s2` (`runLCS2` keeps every sure need clean, every nomm,
  every `env`, `snd`, state: NO class premise); `i12_some_ginv`, `sureOf_some_ginv`,
  `shapeColT_some_s2` (the crash point of `+inter1-to-inter2` from `GInv` of the result: no sure
  need of a lazy need the run builds looks at axis `0`; `%0 0` bombs, no `%10` has axis `0`,
  `NoAx0`).  `MemFinS2` restated WEAKER in place (no longer asks that `shapeColT`, `sureOf`
  answer; `memFinS2_full` derives them), so `LoopLeft.run` (`DoneRunTotal`, text unchanged) is
  weaker; `memDoneCallS2_of_link` takes `GInv` of the result, supplied by
  `memDoneCallS2_of_softChain` (`comp_run_softChain2`).  `full17_linked`, `LinkedLeft`: same text;
  axioms propext / Classical.choice / Quot.sound.  LEFT: `ans` (`OneAnsT`) needs `GInv` of the
  one-bell run at `OneStat` (a link-side model fact; `oneRunS_of_soft` gives the run link only);
  `must` needs normality and no look at `0` for the `laze` of `runShape` (no `WalkP` for `Laze`
  yet); `MemInfo.fuel` still a field.  `cln_allS2` and `cln_all6` (plain, `SixOk`) are two
  inductions sharing every arm lemma (the plain run is the soft one only at `sof` and rings off,
  `runLCS_sim`).
- THE RUN INVARIANT OF `RawSt` EXECUTED AT EVERY SUB-RUN OF `runLCS2`; ITS FIRST EMITTER LEMMAS
  (track O6, 2026-12-06, `reports-2026-12-06/track-O6.md`; commit `ecfd4e98`).  EXECUTED
  (`checks/Ska/RawStRunCheck.lean`, 332 s): `runW`, a copy of `runLCS2` with every sub-run
  wrapped (a guard checks it computes what `runLCS2` computes; recipe to re-copy in the report,
  section 7 item 4), checks at every intermediate state of the 483 registered compiles the state
  (`RawSt`, labels and targets below `bo`), the goal's and the result's jumps, and the frame
  (parameters kept, ends kept unless a goal entry's, no block put at an empty old label, new
  jumps into old labels only to the goal's targets or old targets of its entries): 0 failures;
  the frame check fails on three hand-made states.  New `Ska/RawStRun.lean` (namespace `Raw`):
  the state invariant `RG` (gives `RawSt`; the rank existential), `JFit`, the frame `Fr T`, the
  triple `GTrip` over any `StateT σ Option` with a projection (one definition for `CM` and `CMS`),
  `rg_emit`, `rg_emir`, `rg_repoint` / `rg_insertHop` (the rank raised along reachability), and
  the emitters `oo`, `emitHop`, `splitL`, `intoL`, `copyL`, `pastL`, `pastIfL`, `lazyBound`,
  `bombL`, `simpleNextL`, `doneBlocks`, `kerf`, `lazyShut`, `medeL`, `forl`.  LEFT, in order:
  `+fork-need` / `+fork` (mutual; first blocker: the reach sets of `+fork`'s fresh chains),
  `+sect`, the soft steps, `callLS`, the run induction, the post-run steps (`softDone`'s
  emitters put blocks at labels with predecessors).  `GTrip` stands beside `RawInvCAT.HT` (which
  fixes jumps down and no re-pointing); `HT` as an instance of `GTrip` is the next track's first
  aim.  No statement changed; `full17_linked` unchanged.
- THE FUEL `cf` IS GONE: `full17_linked`, `LinkedLeft`, `tabOf`, `infoT` and every table
  definition take no fuel; the collapses run to their fixed point, as the Hoon (track W3,
  2026-12-06, `reports-2026-12-06/track-W3.md`; commits `e0694335`, `c3105215`, `0dd4d3b0`,
  `e4c08636`, `4a23dc7a`; the user's decision of 2026-12-06).  New `Ska/ShapeColTot.lean`:
  `colFuel` (`fixFuel` of the first tree, `0` where `+inter1-to-inter2` crashes), `shapeColT laz
  less := shapeCol (colFuel (i12 less (l2i laz))) laz less`, `lazeCollapseT` (the same with
  `lazeToI1`): the fuelled models AT a computed fuel, so every pill link at any fuel (`sc_gate`,
  `lco_call`) takes them unchanged.  `Compiler/CompShapeColTot.lean`: `fixLoop_det`,
  `inter2Collapse_det`, `shapeCol_det` (one answer at every fuel where the loop answers, no
  premise), `shapeColT_of` (an answer at some fuel is the one at `colFuel`, given `I1.AllN`),
  `shapeColT_some`, `lazeCollapseT_some` (they answer, given `I1.AllN` and `i12 .. isSome`).
  `CollapseAgree`: `l2i_rel` makes the two `i12` trees equal, `collapseAgree_frag` needs nothing
  new.  The table model reads the total forms (`memDoneMS2`, `ordT`, `collapseOf`, `collapseOfA`,
  16 records); `OneAnsT`, `OneCalleeS` lose their `∃ fuel`, `OneFData` its `∀ fuel`, `MemFinS2`
  its `fuel`; `DoneRunTotal` restated equivalently.  `MemInfo.fuel` is read by no model (`infoT`
  puts `0`; the field is left, 24 files build it).  `#print` of `full17_linked`, `LinkedLeft`: the
  same text modulo `cf`; `full17_top` unchanged; axioms propext / Classical.choice / Quot.sound.
  Guards built: `TabModelCheck`, `SccLoopSoftShapeCheck`, `TopAllocCheck`.  LEFT: the collapse
  part of `must`, `run`, `ans` is now two model facts, normality of the sures (`I1.AllN`; `NormRun`
  is proved for `runLC` on the `%6` class only) and the crash point of `+inter1-to-inter2`
  (`axeInLessCape` at axis 0).
- `StInv` OF EVERY STRAIGHT `+to-straight` RETURNS, FROM `RawSt` OF THE RAW BLOCKS (track O5,
  2026-12-06, `reports-2026-12-06/track-O5.md`; commits `168d4ad7`, `3f90052a`).  New
  `Ska/StInvStraight.lean` (namespace `Raw`): `RawSt bl := (∃ ρ, DownRk ρ bl) ∧ ArityOK bl ∧
  TwoNA bl`; `toStraightF_stInv : toStraightF cond blocks ned o = some c → RawSt blocks → ∃ ρ,
  StInv ρ (keys c.blocks) c.blocks`, on BOTH paths (renaming and map, any proxies, any need), no
  class premise; core `stInv_out` over `OutBlk` / `FinCh` (the folds `renameBlocks_out`,
  `mapBlocks_out` through `foldOut`).  Finish forms: `finPes_stInv`, `finishLUCH_stInv`,
  `finishLFCS2_stInv` (both `pes`), each with ONE premise, what the generator invariant owes:
  `FinPesSt`, `RunLUSt`, `RunLFSt`.  Emitter steps: `rawSt_of_fins` (`+add-ops`, `+re`, `+oo`,
  tags), `rawSt_put` (`+emit`, the `+emir`s of `+fork-need`).  EXECUTED
  (`checks/Ska/RawStGenCheck.lean`, 10 s): `RawSt` on ALL blocks of the model's generator states
  after `runLCS2` and at the state handed to `finPes`, at the 483 registered compiles (257 + 171 +
  55 `%mean`; 17,634 blocks, largest state 1,025): NOTHING FAILS; the twins fail on four
  witnesses.  LEFT for `StInv`: the run-level invariant (`RunLFSt`, `RunLUSt` as theorems), which
  needs more than `RawSt` (targets below `bo`, arity-correct goal jumps, argument-free `%pick`
  jumps); `insertHop` and `sectThread` rewrite old blocks (`GrowU` fails exactly there: generalize
  it), and the soft emitters.  `ReadsInK` (aim 2) not done: `ReadsIn` is threaded through the
  whole pass loop and the first `+alias` runs after a structural round, so the kept-blocks premise
  must be carried through that round (the new proof; the static fold-dead clause is stated in the
  report, executed by X10 in Python on 1,076).  No statement changed; `full17_linked` unchanged;
  axioms propext / Classical.choice / Quot.sound.
- `agree` (`SoftAgree`) IS A THEOREM AT EVERY `Ar`, `D`, `I`: `LinkedLeft` HAS 10 FIELDS (track V4,
  2026-12-06, `reports-2026-12-06/track-V4.md`; commits `586b617b`, `4c7aa098`).  New
  `Glue/SoftAgree.lean`: `Compiler.runLCS2_of_runLCR` (one induction over the nomm: where the ring
  reference run answers, the soft run answers THE SAME and leaves `soft.gen` empty;
  `SimS (runLCS2 ..) (runLCR ..) true`), `Comp.coerceLazyLS_sim`,
  `Compiler.finishLFCS2_of_finishLFCR` (every end `pes`; `tapS empty = []`, `rfl` for
  `TreapMap.tap`), `Glue.softAgree_all` by `sameO_refl`: the two straights are EQUAL, as X1 / X7
  executed.  The soft run does what the reference cannot in two places only, and the reference
  fails at both: a direct call with no memo key whose `sof` holds and that is not dropped, and the
  hint cases `%11`, `%12`, `%mean`; elsewhere an empty `soft.gen` makes the soft arms the plain
  ones.  Generalized in place (`Ska/SccLoopSoftEq.lean`): `SimS` gains `le : Bool := false`, every
  old statement its `false` instance (step lemmas, `kerfS_sim`, `lazyShutS_sim`, `keyBlockS_sim`,
  the three `sixNext*_sim`, `callLS_sim`; its `sof` premise `cond le True ..`, definitionally the
  old one).  `finTabOK_of_left` takes `softAgree_all` for `cache_of_rest` and `FinTabOK.agree`.
  `#print` of `full17_linked`, `full17_top` unchanged; axioms propext / Classical.choice /
  Quot.sound.  Not covered (not asked): `refR` against `softR` at a pessimized form.
- M2.1 AND THE INLINED NOMM AT THE MEMBERS ARE THEOREMS: `FinRest.answers` AND `LoopLeft.inl` ARE
  GONE (track W2, 2026-12-06, `reports-2026-12-06/track-W2.md`; commits `043ed0e5`, `2ded1075`,
  `0b03b798`).  `Glue.tabSt_some cf L b : ∃ s, tabSt cf L b = some s` (`Glue/ClassStatic.lean`:
  `ranked_real` at `tabCfg`, `compileSccIn_total`, `tabOf_run`) at EVERY `cf`, table and bell;
  `loopAnswers`; the premise `hst` gone from seven theorems (`tabNeed_inl`, `oneCls_of_states`,
  `calleeNeedTotal_tab`, `oneOut_of_m2`, `nestOwn_tab`, `nestLoopLeaves_tab`, `tableLeaves_of_m2`).
  `Glue.inlSt_some` (from `CodeClosed`, `InfoCalls`, which hold at reached states; `singleScc_of`).
  THE MAP OF THE REST (report section 3): `cf` enters the model at ONE place, `infoT cf` sets
  `MemInfo.fuel := cf`, read by `fixLoop` only (`shapeCol` / `lazeCollapse`).  `may` does not read
  `cf`: it is the crash-freedom of `runShape`, `i12`, `sureOfS` at the `%may` states (nobody has
  it).  `must`, `run`, `ans` read `cf` through `fixLoop`.  NO BOUND VALID FOR ALL INPUTS IS KNOWN:
  `fixRet_bound` is per tree (`fixFuel t = size t * wB (depth t) + 1`), unbounded over reachable
  states; EXECUTED (`scratch-2026-12-06/track-w2/Rounds.lean`, about 20,000 random trees of normal
  sures): never more than 8 rounds, growing mildly with the depth of the sures.  No field found
  false.  THE PLAN (Gaps 35 (e), not carried out): computable total forms `shapeColT`,
  `lazeCollapseT` at `fixFuel`; `memDoneMS2`, `collapseOf`, `lazeRealG`, `MemFinS2`, `ordT`,
  `OneAnsT`, `DoneRunTotal` stop reading `MemInfo.fuel`; then `cf` is dead (124 binders in 11 Glue
  files and `Instance17.lean`) and leaves `full17_linked`; 25 to 35 files.  After it the fuel part
  of `must` / `run` / `ans` is "the sures are normal".  `LinkedLeft` statement unchanged in text;
  axioms propext / Classical.choice / Quot.sound.
- `softStable` AND `softJets` ARE THEOREMS: `LinkedLeft` HAS 11 FIELDS (track V3, 2026-12-06,
  `reports-2026-12-06/track-V3.md`; commit `4a8efe53`).  Why `pes = none` was asked: only
  `Comp.ringsS` (through `softR_rings`) needed it, since it covered the default finish only; the
  pessimized finish runs `+coerce-soft`, whose `fail` block jumps to the bell's own subject version
  with the bell's own ring, a `CallRel` block, the rest plain ops.  New in `Ska/CompRingSoft.lean`:
  `coerceSoftW_sim`, `coerceSoftM_sim`, `finPes_rings`; `ringsS` generalized in place over `pes`.
  `softR_rings`, `softR_uniform` lose `D.pes = none`; `softR_moves`, `softR_jets_moves`,
  `softR_poke_moves` take `SoftAt` (the pessimized forms too: there `refS` is `softR` by its `if`).
  `finTabOK_of_left hD hO hL` builds the two `FinTabOK` fields from the two moves (`StableDR` by
  `stableDR_of_frame` at V2's frame, `PGood9` by `agree0_of_reach`, `sndFrame17`, `ringBlind_DOf`,
  the top's `hO`).  `full17_inst` no longer reads `hT.softStable` / `hT.softJets`: the two fields of
  `FinTabOK` are unread (not removed: `full17_top` unchanged).  Statements of `full17_linked`,
  `full17_top`, `full17_inst`, `FinTabOK` unchanged; axioms propext / Classical.choice / Quot.sound.
- `frame` IS A THEOREM: THE FIELD `frame` OF `LinkedLeft` IS GONE (track V2, 2026-12-06,
  `reports-2026-12-06/track-V2.md`; commits `6993e96d`, `b82bf3dc`, `a3773e57`, `4edd9b38`).
  `Glue.frameGood17 (cf) : FrameGood ArP (tabOf cf)` with no premise (new `Glue/TabFrame.lean`:
  `TabGrow` (the table facts of a poke from a `PGood5` state: `tabGrow_of_poke`), `EnvGrow`,
  `dfsF_congr`, `cfgT_frame`, `envSof_frame`, `tabCfg_frame`, `sccRun_frame`, `TabGrow.hrun` (the
  `hrun` of `tabOf_frame_of`), the frame of `ordT`, `frameTab`; `soundFar_frame` split out of
  `snP_frame`).  THE CYCLE V1 found is cut in `Glue/AgreeReach.lean`: `FrameGood` is `FramePoke`
  asked at `PGood9` states only (weaker); the ten lemmas of the reach of `agree0` take it;
  `framePoke_of_good` builds `hT.frame` at `TabReach` LAST, from the reach.  F1 second half:
  `Comp.runShape_congr` generalized IN PLACE to two environments (`ShapeOn` at a set of bells `R`:
  jet, pure, `+sound` where read, the calls of `sup`); `sixShape_env` became `sixShape_on`; the old
  statement is the instance `R := True` (`cfgT_kidsOnly`, a mechanical fix in `Glue/TabOf.lean`).
  `LinkedLeft` lost exactly `frame`; `full17_linked`, `full17_top` unchanged in text; axioms
  propext / Classical.choice / Quot.sound.  No Hoon run; no difference found.
- THE END OF THE SWEEPS IS A THEOREM: THE FIELD `ranked` OF `LoopLeft` IS GONE (track W1,
  2026-12-06, `reports-2026-12-06/track-W1.md`; commits `ae13dfed`, `3d49cfe6`).  EXECUTED FIRST:
  on the 2,487 sweep records of the 10 registered sets (and 195 more) every `map-local` entry is
  canonical (0 bad of `shape`, `np`, `prev`): the author's belief holds on the corpus; the size of
  shapes `sureSz` (`none` 0, `this` 1, a split `2 +`, `%both` `3 +`) falls at every change of
  `meetSure` on all 40,804 pairs of depth-2 shapes (a size that weighs `%both` as a split fails
  2,736).  PROVED: `Ranked` restated IN PLACE (`Ska/SccLoopTotal.lean`): fields `inv`, `pt`, `sz`,
  `inv_comp` (every `%must` need-new is in `inv`), `inv_msg`, `up` (the join lowers `pt` at a change
  of an `inv` entry), `meet_lt`; `ends`, `rk`, `H` gone.  `Ranked.ends` is a THEOREM: a
  lexicographic well-founded induction (`Prod.Lex`) on members without an entry, potentials of the
  entries, free members, sizes of `sur` at the members that are not free (`loopMu`, the step lemma
  `sweepStep_mu`; `loop_total` over any well-founded measure; the `phi` family replaced).
  `Ranked.fuel` is a choice from `ends`, so its callers are unchanged; `cyc_not_ranked` holds.  New
  `Ska/SccLoopRanked.lean`: `canon_bakeNeedOrd` (the model of `+bake-need-ord` gives a canonical
  shape at EVERY input), `meetSure_sz`, the generic `rankedKept`, and `ranked_real : Ranked
  (cfgRealSS2 r x snd order kids)` at ALL arguments, no premise.  The field `ranked` is removed
  from `LoopLeft` and `LoopOwn` (premises `hrk` gone).  `#print` of `full17_linked`, `LinkedLeft`,
  `full17_top` unchanged in text; `LoopLeft` lost `ranked`.  Axioms propext / Classical.choice /
  Quot.sound.  `checks/Compiler/AuditSccLoop.lean`: two `#print` names updated.
- `hQ` IS A THEOREM: `full17_linked` HAS FOUR HYPOTHESES BESIDE `LinkedLeft` (track V1,
  2026-12-06, `reports-2026-12-06/track-V1.md`; commits `d177857f`, `b1696cb0`).
  `Glue.sndFrame17 : SndFrame ArP inlP` with no premise (new `Glue/SndFrameOf.lean`:
  `annot_callBells`, `snP_frame`, `inlOf_callInfos`, `sndOn_poke`): `+sound` of the grown table
  is the old one at every nomm whose calls are old bells (`InvB.codeOK`, inside `I14`, closes the
  old table under the `%2` infos), and the finishers read `snd` only there: `Comp.SndOn` (two
  `+sound`s agree at every nomm whose calls are among the nomm's calls) and the congruences
  `runLCHR_congr`, `runLCS2_congr`, `sixNextLCS_congr`, `finishLUR_congr`, `finishLFCS2_congr`
  generalized in place over two `+sound`s; new `runLCH_congr`, `callLM_congr` (`finishLUCH` reads
  rings), `finishLUCH_congr` at any two environments.  `full17_linked` lost exactly `hQ`;
  `LinkedLeft`, `full17_top` unchanged; axioms propext / Classical.choice / Quot.sound.  No test
  was run: the statement compares emitted code at old keys, which Gaps 35 (f) did not compare, and
  it is now proved.  NOT DONE: the field `frame`.  Blockers (V1 section 3): (1) A CYCLE inside
  `full17_linked`: every route needs `CodeClosed`, `InfoCalls` of the old table and `PGood5`, which
  hold at reached states only through the gate built from `hT`, whose `env` reads `hL.frame`
  through `agrT_mid`; cure (V2): the reach of `agree0` takes the frame at good tables only; (2)
  `hrun` of `tabOf_frame_of`: `runShape` congruent in `pure` / `cod` of two code tables (F1, second
  half), `CfgAgree` of `tabCfg` at the two tables with the fuels (F3); (3) the frame of `ordT`.
  Track V2 runs on them.
- D1 STEP B IS MERGED (on the user's word, 2026-12-05; branch `dozreg/formalization-ska-d1b`
  `fd798427`, merge `c25bbc5a`).  `DireParts` has TWO fields left, both TOTALITY: `unaryKeeps` and
  `leaves.naryCls`.  The state-fact fields `restKeys` and `leaves.naryKeys` are gone
  (`CacheGood.sureKeys` is asked at bells only, the clause on `inl.cache` is derived); wherever a
  list of the hypotheses of `full17_top` or `full17_linked` names them, read "theorem".  The
  branch was cut before K57 to K60: one README row conflicted (both insertions kept) and one
  proof of K59 needed its pattern changed (`reachClause_of`: `DireParts.at` returns two parts,
  not three); the docstring of `full17_linked` says so.  Union: build 1890, checks 1824,
  manifest 162 rows 0 failed; statements and axioms of `full17_top` and `full17_linked`
  unchanged (`[propext, Classical.choice, Quot.sound]`).
  THE END OF THE SWEEPS (the user's question the same day; nothing started): the shape half is
  already a theorem, `kept_pot` (`Ska/ShapeColKept.lean`: every change of
  `+msg-need-ord-kept` on a canonical entry lowers a potential the cape bounds), NOT yet wired
  into `Ranked.up`.  `Ranked.ends` is still a field because of `sur`: a free compile takes it
  fresh, any other meets it (`+meet-sure`).  Plan when the totality track is opened: restate
  `up` over the potential; `+meet-sure` strictly shrinks at a change; the loop ends by a
  lexicographic well-founded induction (shape potential, members not yet compiled since the
  last shape change, size of `sur`), which needs no bound on a fresh `sur` (the Nat fuel of
  `loop_total` did).  THE AUTHOR CONFIRMED (2026-12-05, "this sounds right"; believed, not
  executed, not proved): the first entry (`need-new` out of `+bake-need-ord`) holds no
  `[[%none ~] [%none ~]]` (`kept_climbs` needs `Canon`).  Execute it on the corpus before
  proving it.
- THE WORKING TOP IS `Glue.full17_linked` (the user's decision, 2026-12-05).  The list left
  to discharge for the unconditional `Ska.Full` is ITS hypothesis list: `hD`, `hO`, `hQ`,
  `hK`, `hA` and the 14 fields of `LinkedLeft cf F FM FN` (`Glue/Linked17.lean`; kinds in
  the docstrings).  `Glue.full17_top` stays as the lemma under it (`full17_linked` is its
  instance at `T := tabOf cf` through `finTabOK_of_left`) and is no longer the statement
  whose hypotheses are counted.  No Lean file changed.
- THE PILL OF THE SHORT GENERATOR AND THE `=~` LIBRARY (coordinator, 2026-12-05,
  `tools/pillswitch-eqtilde.md`).  The author rewrote `desk/gen/steel-pill.hoon` (hoon.hoon
  slapped by the kernel, then by itself, the pill made inside the second) and chained the
  library's cores with one `=~`.  New pill sha256 cbc18347..., 794,640 bytes (old e27a301f...,
  794,644), built without a ship by the new `tools/pillarms/steelgen.sh`.  EXECUTED: the two
  pills build THE SAME CORE (`=`, mug `0x3527.8531`); only the library's AST and formula in
  the trap differ; `switch.py`: 0 arms and 0 batteries changed.  `regen.sh`: `core/Pill.lean`,
  three `Pill/Cue` files, `Pill/Nouns/P014.lean`, sha lines; no proof edited; build 1890,
  checks 1824, manifest 162 rows 0 failed.  FOUND: the Hoon compiler's output depends on the
  noun of the compiler copy that runs.  `+laze` (hoon.hoon 9694) puts a gate of the running
  compiler into the type of a core under compilation; a mold alias used in its own core
  stays a `%hold` over that type; a `%fork` is a set ordered by mug; `?=` tests in that
  order.  In the library: `hint-free` in `+know`, `hint-pure` in `+eval-finalized`
  (reproduced on a two-arm core; under a test kernel whose `+comb` emits other Nock, a
  generator with ONE build gives a library with reordered tag tests, the generator with two
  builds gives this pill byte for byte).  This is also why a pill switch can reorder the tag
  tests of arms whose source did not change (`tools/pillswitch-dab8478.md`).
- THE ASSEMBLY `full17_linked`: `Ska.Full` FROM HYPOTHESES NONE OF WHICH IS A LINK (track K60,
  2026-12-05, `reports-2026-12-05/track-K60.md`; `full17_top`, `FinTabOK`, `Top17.lean`,
  `Instance17.lean` unchanged).  New `Glue/Linked17.lean`:
  `full17_linked cf F hD hO hQ hK hA (hL : LinkedLeft cf F FM FN) : Ska.Full` :=
  `full17_top (tabOf cf) F hD hO hQ hK hA (finTabOK_of_left hD hL)`.  The fields of
  `hT : FinTabOK ..` at `T := tabOf cf` that K57 to K59 made theorems are discharged: `env`
  (`gateLeavesAll_of_rest`, `gateRestAt_of_leaves`), `fin` (`fin_of_rest`), `cache`
  (`cache_of_rest` at `J := RunOr17 ∧ TabReach`), `means` (`meanCalls_of_good`); `frame` is
  taken once (`hT.frame` and the `hFr` of `agree0`'s reach); `spRestReach17` is
  `SpRestReach ArP` with no hypothesis.  THE RECORD `LinkedLeft` (14 fields, the kind in
  each docstring): `rest` (`RestAll` at the `UnaryRun` pairs) and `finRest` (`FinRest` at
  the pairs of `fin`): choice, totality, model facts; `frame`, `fix`, `agree`, `inFrag`,
  `callee`, `softStable`, `softJets`: model facts; `naryReturns`, `optPill`: totality (the
  pill returns; what it returns is linked); `softContract`, `softPess`, `softHinted`:
  contract.  The other five pass through: `hD` (totality and state fact), `hO` (model fact
  on `OptTotal` inputs; outside it a statement about the pill alone, K56 1.2), `hQ` (model
  fact), `hK` (contract, model fact, totality), `hA` (state fact).  NOTES: `fix` and `agree`
  stand at `RunOr17` (`I17 st ∨` a `UnaryRun` state), MORE states than `FinTabOK` asks;
  whether `fix` holds at the mid state of a `%full` for the intended `F` is not examined.
  `dFix_of_fix` repeats the proof of `dFix_DOf` (`Instance17.lean` was read-only): make
  `dFix_DOf` its instance when `Instance17.lean` is next edited.  `full17_linked` is BESIDE
  the top; replacing the top by it is the user's decision.
- `agree0` IS A THEOREM AT EVERY REACHED PAIR: NO PILL-TO-MODEL PREMISE IS LEFT (track K59,
  2026-12-05, `reports-2026-12-05/track-K59.md`; `full17_top`, `Top17.lean`,
  `Instance17.lean` unchanged; no clause added to `PGood9`).  New `Glue/AgreeReach.lean`:
  the clause `AgrT cf st` (`AgreeE` of the state's cache against `envTab cf st.long`: every
  `nary.cache` entry's need is the table model's, which answers there; every `sure.cache`
  entry is the table model's sure need; the two caches have the same keys), `agrReach`
  (every reached core is a `PGood9` state with `InlEnt` and `AgrT`), `agree0_of_reach`,
  `agree0_of_run`.  The induction of `reachInl_of` is generalized in place to
  `Glue.reachClause_of` (a clause whose keepers are hypotheses on the model step;
  `reachInl_of` its instance, same statement).  Keepers: start `agreeE_empty`; `+scc-of`
  `agrT_sccs`; the table growth of a `%full` `agrT_mid` UNDER THE FRAME; the gate `agr_cmp`
  (`cmp_agree`: the gate record's field `agree` is `AgreeE` of the returned cache, so the NEW
  `sure.cache` entries need no further link); `%dire` at both flags `agr_dire`; `%fast`
  `agrT_fast`.  Premises: `hD : DireParts ArP` (the top's; totality of the optimizer on the
  returned straights and the state fact `SureBells`, K56 1.1), `hS : SpRestReach ArP` (a
  theorem at the top; `BakeLinkAt` is a theorem since track P, the docstring that says OPEN
  is stale), `hFr : FramePoke ArP (tabOf cf) (TabReach ArP)` (MODEL FACT, the one new
  premise: the field `hT.frame` at `T := tabOf cf`, used only at `need` and `sure` of the
  keys of `nary.cache`; `tabOf_frame_of` gives it only under `hrun`), and ONE shape
  `hP : RestAll cf F (UnaryRun ArP)` = `FinRest` (new: `FinLeft` without its two state facts;
  `FinLeft` extends it) plus the leaf `callees`, at every `UnaryRun` pair: `answers`, `ans`,
  `loop.{inl,run,may,must,ranked}` (totality), `oneF`, `loop.{envIs,fdata}`, `callees`
  (model facts), `sofIs` (choice).  Corollaries beside the top: `fin_of_rest`,
  `unaryWrites_of_rest`, `cache_of_rest`, `gateLeavesAll_of_rest`, `gateRest8All_of_rest`
  (the gate record the top's `hT.env` asks).  EXECUTED: the clause's key part and its need /
  sure part against the pill's cold compile by X15 (155,870 pairs); "the cold compile is the
  table model's" by `oneConjG` / `finOkG` on the registered records; no single check runs
  the composite at the same pairs.  NOTES: `fin_of_rest` asks `FinRest` at two classes of
  pairs (the pairs of `fin` and the `UnaryRun` pairs), `F` reads the state; `RestAll` drops
  the guard `X st.long` (nothing lost at `TabReach ArP`).  NOT WIRED into the top.
- `UnaryWrites` IS A THEOREM: NO LINK OF A COMPILER FUNCTION IS LEFT AS A PREMISE (track K58,
  2026-12-05, `reports-2026-12-05/track-K58.md`; `full17_top`, `Top17.lean`,
  `Instance17.lean`, `UnaryGate8.lean` unchanged).  `Glue.unaryWrites_of_left`
  (`Glue/SccFinalTab.lean`): what `+compile-unary` writes into the caches (the `mono.cache`
  it was given, every new `nary.cache` pair the soft model's form at the table) from the
  record `FinLeft` at the `UnaryRun` pairs plus the leaf `callees`; `Glue.cache_of_left` is
  `cache_of_writes` with it discharged (the field `cache` of `FinTabOK`).  Premises by kind:
  `agree0` (the one pill-to-model premise, the same statement and pairs as under `hT.env`);
  `inl0` (state fact, now a theorem); `answers`, `ans`, `loop.{inl,run,may,must,ranked}`
  (totality); `oneF`, `loop.{envIs,fdata}`, `callees`, `DFix`, `SoftAgree` (model facts);
  `hJ` (the states of `fix` / `agree`, below).  The kind went one level BELOW the gate
  records, which stand in a hypothesis of the top: `Compiler.cu_gate_dir_kind`,
  `cu_gate_hint_kind`, `Glue.unaryCache_of_parts` (the old statements are the instances at
  `Noun`).  `+compile-unary` writes no `mono.cache` entry (`unaryNest_of_leaves`).  EXECUTED:
  the gate half by `gatefields.py`, `hitfields.hoon`, `sccwrites.hoon`, `oneConjG`,
  `finOkG`; the whole run by X15's `coldsure.py` (the whole straight of every `nary.cache`
  key after every poke against a cold `+compile-scc`: equal at 155,858 of 155,870 pairs, the
  12 ring-only after a settle); `mono.cache` unchanged by reading (its only writes are
  `+compiled-mono`, `+load`, `[%jets ..]`, `%fast`).  `InlEnt` AT A REACHED STATE is a
  theorem with no new clause: `inlEnt_of_reach`, `inl0_of_top` (`reachInl_of` already carried
  it through every poke); K57's question for the author is withdrawn.  The field `means` from
  `PGood4.sites`: `meanCalls_of_good`.  NOT CLOSED: `fix` and `agree` of `FinTabOK` are asked
  at `I17` states while `cache` is asked at `UnaryRun` pairs; `finT cf` reads only `long`,
  `jets`, `hot`, so the first kind of pair transports, but the state after `+ska-poke` of a
  `%full` has the GROWN table and no `I17` state has it; the change it would take (in `fix`
  and `agree` replace `I17 st` by `I17 st ∨ ∃ b', UnaryRun ArP st b' ∧ PGood6 OptTotal st ∧
  st.hot = A 0`) is a model-fact question and is not taken.  `hT.optPill` not done.
- THE INVARIANT BEHIND `agree0`, EXECUTED (track X15, tests only, 2026-12-05,
  `reports-2026-12-05/track-X15.md`; no Lean file changed).  The statement (H): at a state
  reached by pokes, for every key `b` of `nary.cache`, the need of the entry and the entry of
  `sure.cache` at `b` equal the ones of a COLD compile of `b`'s SCC (the same `long-ska` and
  `jets-hot`, `*comp-cache`), and `nary.cache` and `sure.cache` have the same keys.  No
  earlier check stated it (`tabdump.py --hist` compares warm states that compile every key
  after every poke with one cold history; `gatefields.py` keys only; `unaryenv.hoon` direct
  callees only; `stable.hoon` never reads `sure.cache`).  New script `tools/hoon/coldsure.py`,
  tally `tools/hoon/coldsure.txt`: 77 histories, 1,316 states after real pokes (`%full`,
  `%dire` n-ary and whole-subject, `[%jets ..]`, `%fast` with and without reset), 155,870
  (state, key) pairs: need equal at all, sure entry equal at all, 0 keys in one cache only,
  0 crashes.  LIVE: with the cold side under a driver for `dec`'s ring the need differs at
  718 and the sure entry at 266 of 1,477 pairs.  The four ways an entry could depend on
  history (a loop that starts while a member has a `sure` entry; `keep` on a first compile;
  a callee's sure need read before its entry is final; an entry kept across a `+ska-poke`
  that adds code) are unreachable by reading (one write site per cache, 3558 and 3637;
  deletions closed under callers, hence under SCC membership; a crashed compile leaves no
  state; `+callee-need` compiles an outside callee to the end before `+callee-sure` reads
  it) and were built as histories, all green.  NOT REACHED: a bell that gets its ring at a
  settle and a driver in the same poke; `+load`.  FOR THE CLAUSE: (1) an SCC has entries at
  all members or at none; (2) a `%dire` poke at a hot bell compiles it (the comment at the
  hot root of `%full` says so: the program runs when the driver punts), so a reached state
  can hold `nary` / `sure` entries at a hot bell which callers never read (`+callee-need`
  takes the driver's need, `+run` reads `[%none ~]`): the clause holds there, but an
  environment that reads `sure.cache` at a hot callee is wrong there (X14's caveat is
  reachable); (3) the CODE TABLE depends on the order of the pokes (a bell made with less
  knowledge is reused by a later caller that knows more: 10 against 9 keys), so the clause
  compares at the state's own table, never between two histories.
- `hT.fin` AND `hT.cache` BESIDE THE TOP (track K57, 2026-12-05,
  `reports-2026-12-05/track-K57.md`; `full17_top`, `Top17.lean`, `Instance17.lean` unchanged).
  (1) `Glue.fin_of_m2` (new `Glue/SccFinalTab.lean`): the field `fin` of `FinTabOK` word for
  word, for any `F`, `X`, from ONE record `FinLeft` per pair.  NO LINK OF A COMPILER FUNCTION
  IS LEFT in it.  Its premises by kind: `agree0` (the leaf of `hT.env`: link premise, a state
  clause, with the author), `inl0` (`InlEnt`: state fact, a theorem at `UnaryRun` pairs only,
  not at `I17`), `oneF` = `OneFData` (model fact about `F`; NOT proved at `F := FinS2 D`, so
  not yet at the top's `F`), totality (`answers`, `ans`, `loop.{inl, run, may, must,
  ranked}`), model facts (`loop.{envIs, fdata}`).
  (2) ONE RECORD SERVES `hT.env` AND `hT.fin`: `TableLeaves`, `table_of_leaves`,
  `oneCalleeS_of_leaves`, `sccRet_of_oneCalleeS`, `tableLeaves_of_m2` are over the kind
  (`NestKind`); `sccRet_of_leaves` is cut out of `gateRestAt_of_leaves`.  The one-bell tie is
  a theorem (`kindLeafAt_tabOne`).  NOTE: `GateLeaves.table` now reads `∃ F st', TableLeaves`
  (one pair for all loops; formally stronger than per rest; `GateLeaves` is no hypothesis of
  the top and its one provider was uniform).
  (3) `Glue.cache_of_writes`: the field `cache` word for word from `UnaryWrites` (LINK, NAMED,
  NOT PROVED, NOT EXECUTED: what `+compile-unary` writes into `mono.cache` and `nary.cache`;
  its gate half is `sccRet_finW`, the mono run after the gate is open), `DFix` and
  `SoftAgree` at a predicate `J` (model facts), `hJ` (state fact).
  OBSERVATION: the field `cache` is asked at `UnaryRun` pairs, whose state is no state of
  `I17`, while `fix` and `agree` are asked at `I17`, and `F` reads the state: closing
  `hT.cache` needs `fix` / `agree` at the `UnaryRun` states (a change of `FinTabOK`) or an `F`
  that does not read `sccs.cache`.
- TESTS (track X14, 2026-12-05, `reports-2026-12-05/track-X14.md`; no proof, no model changed;
  NO DIFFERENCE between the models and the pill).
  (1) THE CELLS NO RECORD MET.  Unreachable: a `%mean` constant trap with a soft argument
  (Hoon 4603, 4348, `+sound-far` 7777).  Reached and green, sets `never` (96 sweep and 66
  `%done` records) and `hot` (24 and 14), guard `checks/Ska/SccLoopNeverCheck.lean`: `%11`
  with an atom tag that is not `hint-static`, a `%mean` whose computed trap is sound, `%6` by
  `kerf big`, a HOT JET callee.  A hot jet callee is never compiled (`+callee-need`, Hoon
  4635): one check environment had no need for it (fixed by `sccreal.py --hot`, the model
  right).  NOTE FOR THE PROOF: the `%done` `CallEnv` has no jet flag; at a hot callee the
  Hoon reads the sure need `[%none ~]` (3998), and an environment from `sure.cache` is right
  there only while the callee has no entry, which holds in every record.
  (2) The set `mean` is in the sweeps (`sccreal.py --no-keys`): 75 sweep records, green.
  (3) K54's two scratch facts are committed tallies (`tools/hoon/k54facts.py`,
  `k54facts.txt`): `b-sur` is the final `sure.cache` entry at all 214 keyless member-to-member
  calls of 14 sets (`loopscc`, `loopmem` included) and at 1,458 of 1,458 on `all`; 9 calls
  have a callee the pill never compiles (5 dropped at an atom key, 4 at a cell key), and the
  forced `(callee-need b-callee)` under `+mule` returns at 9 of 9.
  NOT DONE: a need that changes over three sweeps (the author does not rely on a bound); a
  dropped call whose callee is not trivial (a recursive callee is never pure, a small one is
  inlined away).
- THE AUDIT: WHAT IS STILL LINK-SHAPED IN THE TOP THEOREM (track K56, 2026-12-05,
  `reports-2026-12-05/track-K56.md`: section 1 has ONE ROW PER FIELD of the six hypotheses
  with its kind, (L) link / (T) totality / (M) fact of the models / (S) state invariant /
  (C) contract, and its status; section 2 the link theorem per compiler function; 1.7 where
  the table of 10.2 above is stale.  Made from statements and docstrings, no proof read.)
  THE LINK ROWS THAT ARE NOT THEOREMS: (1) `hT.cache` (`+compile-unary` keeps `CacheOKR`):
  open, nothing reduces it; it lacks "every pair a run adds to `nary.cache` is the soft
  model's form" at the NESTED compiles (pieces at `RNest`: `cCBelowD_rNest`, `finW_nest`).
  (2) `hT.fin` (`SccFinal`): a theorem from named leaves (`sccFinal_at17`, used by nothing),
  not assembled from the table's leaves (the loop's leaves a second time at `RNest`, the
  one-bell `SccGate`, `KindLeafAt`).  (3) under `hT.env`, `GateLeaves.agree0` (the state's
  cache agrees with the table before the gate): no keeper over the pokes; it would be a
  clause of the reached-state invariant and needs `hT.frame`.  EVERY OTHER GATE'S LINK IS A
  THEOREM: `+ska-poke` and the scan, `+bake-graph`, `+register-fast`, `+scc-of`, `+inlined`,
  `+compile-scc-in`, `+run` at every nomm with no `%10` at axis 0, `+run-shape`, the finish,
  `+to-straight`, `+optimize` on `OptTotal`, the `%full` and `%dire` routes, the interpreter
  and `+mock`.  NOT WIRED though proved: `hT.means` (from `PGood4.sites`), `hT.optPill` (from
  `refTotal_on`).
  ALSO IN THE TRACK: `Glue.tableLeaves_of_m2`: `TableLeaves.oneOut` and `.loop` at a `PGood6`
  state with `jets-hot = ~` from `FlagsLoob`, the gate's `sof`, `LoopAnswers` and the record
  `LoopLeft` per loop SCC (`inl`, `envIs`, `run`, `may`, `must`, `ranked`, `fdata`).  FINDING:
  the leaf `loop` is asked at `envTab` (rings, the table at every bell, the gate's `sof`),
  the table's own configuration `tabCfg` has `envSofT`: `henv` is not `tabOf_agree`, it lacks
  a congruence "a member compile does not read the rings".  THE SWEEP GATES ARE AT THE
  SWEEPS' STATES (`MaySt`, `SweepFrom`, `MustSt`; `may_roll`, `trap_loop` over `MemGateAt`):
  the leaves `sweepMay` / `sweepMust` are asked there only.  `SweepRunTotal` at EVERY state
  was most likely unprovable for `%must` (`fixLoop` on the fixed fuel `cf`).  Left: the
  predicate does not see the bell (`DoneRunTotal` unchanged).
- THE LEAVES OF THE GATE RECORD FROM NAMED TOTALITY STATEMENTS (track K55, 2026-12-05,
  `reports-2026-12-05/track-K55.md`; its 3.3 lists EVERY field of the leaf records under
  `hT.env` with its kind).  `full17_top` unchanged; the four counts stay 0 (`gate.sh k55a`).
  (1) THE LEAF `LoopOwn.doneCall` IS ASKED AT THE STATES OF THE FINAL PASS ONLY (weaker): it
  takes the premise that the state's `sure` entry of a member is the environment's, and
  `FinalSt`.  The final-pass induction is the generic `fin_fold`, whose `%done` gate was over
  every state and both `keep`: generalized in place (`Compiler.MemGateAt D`, `DoneInv .. D`, a
  trailing default premise on `fin_fold` .. `csi_gate_ranked_soft2T`); the consumer discharges
  the premise by `final_pass_sure_env` from `henv`.
  (2) `SweepStat.run` asks the callee's need as `memoNeed k (env.need c)`: nothing at a cell
  memo key.  `+run-shape` (Hoon 4486) reads no need there and neither does `runShape`; the
  sweep link never read it, so this is a weakening of a premise.
  (3) `Glue/LeavesOfM2.lean`, THEOREMS BESIDE THE TOP (nothing uses them, no leaf replaced):
  the totality statements as named Props, NOT PROVED (`LoopAnswers`, `DoneRunTotal`,
  `SweepRunTotal`, with `OneAnsT` and `Ranked` that exist), and `oneOut_of_m2`,
  `nestOwn_of_m2`, `nestOwn_tab`, `nestLoopLeaves_tab`: the leaves `oneOut`, `sweepMay`,
  `sweepMust`, `doneCall`, `ranked` from them.  The state facts and the choices of the
  configuration are PREMISES there, not discharged at `tabCfg` (`hkd`, `htie`, `hsnd` to
  prove).  Not totality and still asked: `LoopEnvIs` (`henv`), `FDataOK` (`fdata`), the ring
  item of `OneAnsT`.  NOT LOOKED AT: `GateLeaves.agree0`, `callees`.
  (4) THE DIRECTION OF THE LINKS (read, not proved): every pill link of the soft `+run`, the
  sweep and the finish is "the model answers ⟹ the pill returns the same"; `SweepLeftT` and
  `MemDoneCallS2` carry "the model answers" as conjuncts.  No converse exists for them.  So
  the totality statements are theorems of the model alone (and `Ska.Full` has `Halts`, so the
  pill's return is a conclusion, never a premise).
  WIDER THAN THE PILL NEEDS, because the leaves are: `SweepRunTotal` at every state (the
  `%may` / `%must` gates are still over every state), `DoneRunTotal` for every member at
  every final-pass state.  The need at a DROPPED call is still asked (K54's finding); the
  exact form would make it a premise of the node's record (report 4 (b)), not done.
- TESTS OF THE SWEEPS (track X13, 2026-12-05, `reports-2026-12-05/track-X13.md`; no proof, no
  model changed; NO DIFFERENCE between the model of `+run-shape` and the pill).
  (1) THE REGISTERED SWEEP GUARD: `checks/Ska/SccLoopShapeRegCheck.lean` compares `runShape`
  (the `laze`, `id-gen`, `sofs`), `lazeRealG` (`collapsed`, `sur`, `shape`) and the model's
  `member` product with the pill on 2,487 sweep records of 10 sets (2,070 of the eight sets
  of 2026-12-05, 299 of `sweep`, 118 of `later`), counts pinned per set.  Before it the sweep
  guards ran on 109 unregistered records and 5 ring records only.
  (2) TWO CHECK ENVIRONMENTS of the old guard (`Ska/SccLoopShapeCheck.lean`) are too coarse on
  the registered sets, the model right at both: `pure` read from the views only (the Hoon
  reads the code table; 458 of 2,070 records, an inlined `%mean` trap in no view), fixed in
  the new guard by `envS`; and `prodOk` puts a kept compile's entry `was` as it is, the rule
  of the FINAL pass, where a sweep puts `(meet-sure sur u.was)` (Hoon 3557): false at 6 of
  the 12 kept records of `later`, the model's `keptSur meetSure` right at all 12 (`prodOkE`).
  No record before `later` had `keep` set.
  (3) THE AUDIT OF `+run-shape` (`tools/hoon/sweepaudit.py`, `sweepaudit.txt`; dumps byte-equal
  without the prints): 10 combinations had been compiled only at an empty soft set (an
  other-cell `%11` under `%next`; the hard call to an outside callee, compiled already or when
  first reached, under `%done`, `%pick`, `%next`; the atom-keyed call to such a callee; `%6`
  by laze-leaps and by laze-branch under `%next`; `%mean` with a constant trap under
  `%done`).  All 10 built and green in the set `sweep` (`sw1` to `sw10`).
  NOT DONE: a need that changes over three or more sweeps (no input found); the set `mean`
  (its run is too large for `sccreal.py --hint-dump`); never met at either soft set and not
  built: a hot jet callee in a sweep, `%11` with an atom tag that is not `hint-static`,
  `%6 kerf big`, `%mean` with a soft constant trap or a sound computed trap.
- EACH CLASS AT EVERY REACHED PAIR FROM THE MODEL'S TOTALITY (track K54, 2026-12-05,
  `reports-2026-12-05/track-K54.md`; its section 5 is THE M2 LIST, the totality statements
  the classes and leaves read).  No class, no leaf, no invariant changed; `full17_top`
  unchanged; the four counts on `all` stay 0 (`gate.sh k54b`).
  (1) `low` at the table is a theorem (`Glue.nestLow_tab`, from `CodeClosed`, `InfoCalls`,
  `TrapCalls`, `SccsIs`, `SccsClosedM`, `HtRank`, `HtScc`); the field stays in the generic
  record.  The instances: `codeOf_inl_tab`, `rsClsF_of_from` (at the sweep's `envSw`),
  `sweepOK_of_low`.
  (2) `SofIsTest` AT A MEMBER'S KEYLESS CALL TO A MEMBER (K53's F.2) IS TRUE.  Hoon: every
  compile of a member puts its `sure.cache` entry (3558), and the final pass puts back `u.was`
  (3556), so the test (3997 to 4008) reads the entry the sweeps left.  EXECUTED FIRST: the
  sure need read = the final entry at 77 of 77 such calls on `mutsoft`, `mutual`, `zero`,
  `call` (one scratch run, not a registered evaluation) and 1,458 of 1,458 on `all`.  Proved
  on the model: `final_pass_sure`, `sofIsTest_done` (replaces `sofIsTest_done_below`),
  `sofIsTest_envOf`.
  (3) THE SUMMARY THEOREMS `Glue.memDoneStat_of_states`, `Glue.sweepStat_of_states` (with
  K53's `oneCls_of_states`): generic, NOT yet instantiated at the table's witnesses.  Left
  besides M2: `MemDoneStat` has the premise `hsure` (the state's `sure` entry of a member is
  the callers'), which holds at the states of the final pass, while `LoopOwn.doneCall` is
  quantified over every state (track K55 restricts the leaf).
  (4) FINDING, not a false conjunct: THE CLASSES ASK THE MODEL'S NEED AT CALLEES THE PILL
  NEVER COMPILES: a dropped call (the drop test, Hoon 3964, precedes `+callee-need`, 3986) and
  a cell memo key in a sweep (`SweepStat.run` has no `memoNeed` yet).  7 calls to 5 callees
  on the new sets, none on `all`.  So the loop's totality at those callees cannot come from
  the pill's run.  The twin `cov.py` read `D c` as an `nary.cache` entry and counted them
  outside; fixed (inside, with a NOT EVALUATED note).
- THE STATIC CONJUNCTS OF THE FOUR CLASSES (track K53, 2026-12-05,
  `reports-2026-12-05/track-K53.md`; its sections 3 and 6 say what is left per class).  No
  finding; the four counts stay 0 (`gate.sh k53a`); `full17_top` unchanged.
  (1) M0: the model of `+inlined` keeps `Bake.NoAx0` (`Compiler.inlSt_noAx0`, new
  `Compiler/InlNoAx0.lean`); the shape conjuncts as corollaries (`oneStat_of_noAx0`,
  `oneTabCls_of_noAx0`).
  (2) ONE CLASS, NOT TWO: `SoftCallStat`'s need is `∃ nb, memoNeed k (envb.need c) = some nb`
  (nothing at a cell memo key); hinted ⟹ soft is a theorem (`softStat_of_hinted`,
  `oneStat_of_hinted`, `oneTabCls_of_hinted`); the hinted disjunct is REMOVED from `OneStat`
  and `OneTabCls`.  Statements: `oneOut` and `own` are weaker; `TableLeaves.ans` (asked under
  `OneCls`) is asked at a class wider by a cell-keyed call to a callee with no need (no cell
  key on `all`).
  (3) M3: `Glue.oneStat_mem` (`OneStat` at a member of a swept SCC from static facts and one
  `HintAll`, `hall`); `Glue.rsClsF_of_bells` (`RsClsF` and `CallCode` from code-table facts).
  (4) M1 IS NOT A FACT OF THE COMPILER'S STATE: the table's need at `c` is read off the state
  of the loop on the SCC of `c`, so the premise belongs at the CALLEE: `Glue.tabNeed_done` (a
  one-bell callee, no premise), `Glue.tabNeed_some` (`tabSt cf L c = some s`, i.e. the model's
  loop on that SCC answers: totality, M2).  `Glue.oneCls_of_states`: `OneCls` at every key
  from the code table's invariants and "the table has a state at every key that is not
  one-bell", so `oneOut` is asked nowhere once the loop is total.
  LEFT, NOT M2: (a) `low` at the table (a field of the leaves, derivable from `calleeOf_inl`,
  `ht_reach`, `SccsIs`; not derived); (b) `SofIsTest` at a member's keyless direct call TO A
  MEMBER (the test at the loop state's view of `sure.cache` against the test at the final sure
  need: a fact of the loop model, NOT YET EXECUTED); (c) the instances at the leaves
  (`oneStat_mem`'s `hcode`, `rsClsF_of_bells` at `envSw`, `SweepStat`'s `ShapeOKQT`).
  LEFT, M2: `tabSt cf L c ≠ none` at swept SCCs, `OneAnsT`, `hrunL`, `MemFinS2`,
  `lazeReal .. isSome`.
- TESTS (track X12, 2026-12-05, `reports-2026-12-05/track-X12.md`; no proof, no model changed;
  NO FINDING: no guard failed on any new input).
  (1) THE SOFT CALL BETWEEN MEMBERS OF ONE SCC exists and the model agrees: the registered set
  `mutsoft` (`mx1` to `mx6`, 101 records; 23 member records whose soft callee is another
  member of the same SCC are pinned).  Nothing in `sof` (line 4001) excludes a member callee;
  with `dedicated-shape-pass` the sweeps run `+run-shape` and `+run` runs only in the final
  pass, where `+callee-need` reads the member's sweep shape from `map-local` and
  `+callee-sure` the sweeps' `sure.cache`.
  (2) THE AUDIT OF `+run` (`tools/hoon/softaudit.py`, `softaudit.txt`: two prints added to
  the committed runs, the dumps byte-equal without them): 20 combinations of a `+run` case and
  a goal had been compiled only at an EMPTY soft map by the committed sets (under `%done`:
  `%1`, `%4`, `%6`, `%7`, `%mean`, three hint kinds, the four direct tail-call forms; under
  `%pick`: `%1`, `%3`, `%6`, `%7`, a hard call, a hard member call; under `%next` with a
  fork: an other-cell `%11`, a soft member call).  All 20 are built, executed and green in the
  set `zero` (18 cases, 204 records); the occurrences are pinned by the committed Hoon tally.
  (3) THE FINISH: the set `finish` (48 records) has three allocating soft entries (`g1`,
  `g2`) and a `%mean` entry with a `%call` entry that both allocate (`g5`, `g6`); 12 records
  with two or more allocating entries are pinned.
  NOT DONE: the sweeps' `+run-shape` is not audited (track X13).
- THE SHAPE OF THE SOFT CLASS IS EVERY NOMM THE SCAN MAKES; WHAT THE FOUR CLASSES STILL ASK
  (track K52, 2026-12-05, `reports-2026-12-05/track-K52.md`; its section 4 is THE ROADMAP from
  the classes to no leaves, summary 4.5).  IN THE CLASS, both executed first: the dropped call
  at any `p`, `q` (`linkM_callFq`, `linkM_callTail` over a flag `dr` in place;
  `comp_run_n2_softDrop` over `p`, `q`; gone: the last conjunct of `SoftChainOk2`'s call
  clause, `hU`, `SoftCallStat`'s fourth conjunct, `OneTabCls`'s purity conjunct) and the CELL
  memo key (`softCallOk_of_stepK` at any key; `softForm` has one line for every `%2`).
  `softForm_of_scan : Bake.NoAx0 n → softForm true dn n = true`: `ScanNomm` is an `abbrev` of
  `Bake.NoAx0` (it was a second copy), `AtomKeys` is deleted; `Bake.NoAx0` is proved of the
  scan's model (`folLoop_noAx0`) and kept by the code-table invariant (`invB_noAx0`).
  A RECORD CORRECTED (no theorem was false): `SoftCallOk` fixed `b-sur` to `env.sure b` at
  every key; at a cell key the Hoon reads `(callee-sure b)` with no `+callee-need` before it
  (lines 3985, 3997) and never uses it, so the record has `∃ sur` at a key, as `CallOkTNG`.
  WHAT IS LEFT under the classes: M0 the model of `+inlined` keeps `Bake.NoAx0`; M1 the table
  model has a need at every callee below a bell it answers at (no source yet); M3 the
  assembly of `oneStat_mem` and of `RsClsF` from `CodeAna`; the hinted / soft disjunction; and
  M2, MODEL TOTALITY (`hrunL`, `MemFinS2`, `lazeReal .. isSome`, `OneAnsT`), which is not a
  pill link and is not derived anywhere.
  Counts of `cov.py` on `all`: 0, 0, 0, 0 (gates `k52a`, `k52b`).  `full17_top` unchanged.
- `SoftChainOk2` HAS A CLAUSE FOR EVERY CONSTRUCTOR; `ScanNomm` AND `softForm_of_scan` (track
  K51, 2026-12-05, `reports-2026-12-05/track-K51.md`).  IN THE CLASS, each executed first:
  `%12` (`linkM_ind`, `linkM_indKf`, `linkM_indTail`, `res_indM`, `indM` generalized in place
  over `spy : Bool`; `softChain_ind`) and `%11` with a kept atom tag `%bout` / `%xray`
  (`crxts_n11s_kept`, the M-generic `res_ckFrom` in `CompRunHintKP.lean`).  No clause of
  `SoftChainOk2` falls through to `False` any more.
  `Ska/ScanNomm.lean`: `ScanNomm` (a memo key only at `[%2 [%0 1] [%1 f]]`; `%10` at an axis
  that is not 0; every other constructor by its parts) and
  `softForm_of_scan : ∀ n dn, ScanNomm n → AtomKeys n → softForm true dn n = true`.  What
  `softForm true true` still rejects, complete: `[%10 [0 v] q]` and a memo key at another
  call (the scan cannot make them: lines 2671, 655, 3381; 2710, 3345) and a CELL key (the
  compiler can: X11's `f1`, `f2`).  NOT PROVED: `ScanNomm` of the scan's output.
  EXECUTED, NOT PROVED (scratch `track-k51/regk51.py`, `q1` to `q8`, 31 records): a keyless
  call at other `p`, `q` with a PURE callee is dropped where its product is unused, and the
  model agrees; `SoftCallStat`'s fourth conjunct still keeps it out (`comp_run_n2_softDrop`
  is at `[%0 1]`, `[%1 f]` only).  An input fact: the scan inlines every leaf formula under a
  safe formula-of-formula with no size bound (line 2570).
  Counts of `cov.py` on `all`: 0, 0, 0, 0 (unchanged).  `full17_top` unchanged.
- TESTS (track X11, 2026-12-05, `reports-2026-12-05/track-X11.md`; no proof, no model changed;
  NO DIFFERENCE between a model and the pill).
  (1) THE BUILT INPUTS OF K47 TO K50 ARE COMMITTED GUARDS: the registered set `call` (37
  cases, 425 records; `oneConjG` all true and `finOkG` 0 everywhere), with the occurrences
  pinned AT A NON-EMPTY SOFT MAP: a memo-keyed `%2` (21, and 10 as the last call under
  `%done`), the indirect `%2` (6), the direct `%2` at other `p` with `sof` `&` (4) and `|`
  (8), `%12` (25), a kept atom hint `%bout` / `%xray` (6), a dropped memo-keyed call, a CELL
  memo key.  The input of F13 (`z2`) is in as `p2`.
  (2) THE CHECK'S CODE FLAGS: `envR` took `cod` from the record's own mem / out, which do not
  hold a dropped callee, so the guard failed at a dropped memo-keyed call (smallest `d3`:
  `=+(~+(7) i.s)`); the compiler's `+hinted` (line 7848, through `+past` line 5729) reads the
  whole `code.long-ska`.  `envR` reads the code table now; every pinned count is unchanged.
  (3) FACTS OF THE SCAN, read off the Hoon and pinned on the data: `[%10 [0 v] q]` cannot
  reach `+run` (`fol-loop` line 2671 makes it `[0 0]`; the `nomm` type, line 655, says
  `p.p != 0`); a memo key is a cell only for a hand-written `%memo` hint (`~+` gives an atom,
  hoon.hoon line 8575): `~>(%memo.[1 2] ..)` goes through lines 2710 / 2713, `this` (3985) and
  `%csm` (4017 / 4018), and the model agrees.
  (4) The set `mutual` (59 records; 26 compiles of a member of a two-bell SCC, the members
  poked one by one): both guards hold.  The set `mean5` (X7's table guards on `mean` without
  `m6`, 30 keys): nothing fails.
  (5) K46's gap in the twins, on the data: `tools/hoon/trapneed.py` evaluates the trap's need
  at the pairs `cov.py` does not (6 one-bell, 13 member, 19 gate pairs of `all`): 0 fail.
  NOT EXECUTED by anyone: a soft call between members of one SCC (track X12).
- THE REGISTERED CORPUS REACHES NOTHING OUTSIDE THE FOUR CLASSES (track K50, 2026-12-05,
  `reports-2026-12-05/track-K50.md`; its section 8 is the table of what the compiler can make
  at a soft map that the class does not hold).  The static side of the `%2` clause: `softForm`
  admits `[%2 [%0 1] [%1 f]]` with an ATOM memo key and a keyless direct call at any `p`, `q`;
  `softChain_form`'s `hQ`, `softCallOk_one`, `SoftCallStat` (fourth conjunct
  `(p = n0 1 ∧ ∃ f, q = n1 f) ∨ envb.pure c = false`), the soft disjuncts of `OneStat` /
  `OneTabCls`, the twins.  EXECUTED on the way (scratch `track-k50/`, to be committed by track
  X11): a memo-keyed call of a pure callee whose product is unused IS dropped before the key
  is read and the callee is never compiled (`v5`, `v6`: `=/  x  ~+([7 8])  ..`); the model
  agrees; `comp_run_n2_softDrop` is at any key (7 corpus compiles have a pure keyed callee).
  `%12` at a non-empty soft map (`s1` to `s4`, 47 records) agrees; its Lean is left.
  KEPT OUT, not executed: a CELL memo key (`+callee-need` is not called there), a key at other
  `p`, `q` (Hoon line 2713 makes none), a pure callee at a keyless call at other `p`, `q`.
  A CHECK TOO COARSE (with track X11): the committed guard's `envR` takes the code flags from
  the record's own callees and fails on `v5`, `v6`; green with flags from the whole table.
  Counts of `cov.py` on `all`, outside, K47 → K50: `OneStat` 1 → 0 of 496, `MemDoneStat`
  4 → 0 of 554, `SweepStat` 0 of 1,768, `OneTabCls` 1 → 0 of 1,651; no inside pair fell out;
  K46's gap in the twins carries 14 member and 19 table pairs.  The counts are a sanity check:
  the class still has to become every nomm the scan can produce (`%12`, the kept `%11` atom
  tag, the cases above).  `full17_top` unchanged.
- THE SOFT CALL'S CHAIN OVER `p`, `q` AND THE MEMO KEY (track K49, 2026-12-05,
  `reports-2026-12-05/track-K49.md`; its section 3 has the static side that is left).  One
  statement over `(p, q, key)` serves the memo-keyed call and the direct call at any `p`, `q`
  at every lemma of the chain: `Compiler/CompRunStCall.lean` (`callTailM`, `linkM_callTail`),
  `comp_run_n2_softPart`, `res_callLS` at any key (`Ska/SoftRunRes.lean`), `SoftCallOk` over
  `(p, q, key)`, ONE `%2` clause of `SoftChainOk2` with its cases in the three walks.
  Removed: `comp_run_n2_softTail` (folded; `comp_run_n2_softTailR` is an instance) and
  `softChain_n2`.  EXECUTED: a memo key as the last call under `%done` at a non-empty soft map
  exists and the model agrees (`w1`, `w3`, 82 records; scratch, to be committed by track X11).
  KEPT OUT of the clause, not executed: a dropped call (pure callee) at other `p`, `q` or at a
  key; a key at other `p`, `q`.  The static side (`softForm`, `SoftCallStat`, the soft
  disjuncts, the twins) is NOT done, so the counts of `cov.py` are unchanged (1, 4, 0, 1).
- TESTS (track X10, 2026-12-05, `reports-2026-12-05/track-X10.md`; no proof, no model changed).
  (1) X9's FINDING 2 IS THE CHECK (verdict (iii)): `finOkG` ran `finishLFCS2` over the list map
  `FM` with `tapFM` (insertion order); the proved link `Compiler.finGateS2` is stated over
  `TreapMap mugF` with `TreapMap.tap` and has no hypothesis on the soft map's size or order;
  there the model gives the pill's straight (`+soft-done` walks `~(tap by soft.gen)`, Hoon
  lines 5324 to 5330: labels 3 then 27 at `z3`).  The order shows only when two soft entries
  both allocate in `+soft-emit`.  `finOkG` runs over the treaps now; the old check is kept as
  `finOkFM` and pinned non-zero exactly at the 6 two-entry records of the new registered set
  `order` (`y4`, `z3`; 18 records), which is inside the classes.
  (2) `+alias`, STRAIGHT 591: the test `brz r772` before block 1083 is decided by `r772 = 1`,
  carried by `+param-info` (line 8915: it joins only the arguments that are there) from a
  `%brn` test.  With facts kept at decided tests the static twin "`ReadsIn` at the blocks of
  the fold by earlier tests" (`tools/hoon/aliasfold.py`, also `--single`) holds on 1,076 of
  1,076 raw straights.  For a proof: the fold runs on the raw graph, `+alias` after the
  structural passes; the fold's facts must be a subset of `+alias`'s.
  (3) X7's table guards hold on the set `soft` (18 cases, 93 keys, `caseOk` 0, `runOk`);
  on `mean` not settled (the guard build ran 78 minutes on `m6` and was stopped).
- F13, REPAIRED: THE MODEL'S MEMO-KEYED CALL RAN THE PLAIN `+kerf` (found by track K47, repaired
  by track K48, 2026-12-05, `reports-2026-12-05/track-K48.md` section A).  The keyed branch of
  `callLS` (`Ska/SccLoopSoft.lean`) is now `keyBlockS b k (flattenNeed subNed) goal` =
  `liftS (simpleNextL goal)`, `kerfS`, `liftS (emit ..)`, as the Hoon (lines 4035, 4046, 4047,
  4049: every call that is not a tail call runs `+kerf`, which reads `soft.gen`; a keyed call
  is never a tail call).  EXECUTED BEFORE ANY PROOF READ IT, on the real compiler with the
  committed guards at every record (`scratch-2026-12-05/track-k48/`, runs `r1` to `r4`, 250
  records, NOT committed guards): `z2` (was false / 5) and `z1`, and five more built inputs
  with a key at a NON-EMPTY soft map (under a `%6` in an argument, beneath two soft entries,
  under a soft call that is no tail call, the product taken apart, two keys around a `%6`):
  `oneConjG` all true, `finOkG` 0 everywhere; the 257 committed records and the sets `soft`,
  `mean` green with every pinned count unchanged.  NOT EXECUTED: a key as the last call under
  `%done` at a non-empty soft map (three inputs built, none makes a soft entry).
  WHAT WAS FALSE at `z2` before the repair (hypotheses, no theorem): `hT.env` (the gate record:
  `OneCalleeS` → `OneRunS` equates the pill's run with `runLCS2`; as leaves
  `TableLeaves.oneOut`, `NestLoopLeaves`) and the `FinTabOK` fields over `softR`.  Of the six
  hypotheses of `full17_top` only `hQ`, `hA`, `hT` depend on `callLS` (`track-k48/Deps.lean`).
  Proofs repaired in place with no statement changed (`callLS_sim` by `keyBlockS_sim`: from an
  empty soft map the block is `callBlockL` at the key).  New: `Compiler/CompRunStKey.lean`
  (`keyBlockM`, `linkM_keyBlk`, `crd_blk_keyS`).  The keyed call is NOT in the class yet; the
  counts of `cov.py` are unchanged (1, 4, 0, 1).  `full17_top` unchanged.
- THE INDIRECT CALL IS IN THE SOFT CLASS; **A MODEL IS WRONG AT A MEMO-KEYED CALL UNDER A SOFT
  GOAL (REPAIRED: the item above)** (track K47, 2026-12-05, `reports-2026-12-05/track-K47.md`; its section 8 is the
  current table of `+run` cases with no clause, the cases no corpus pair reaches included).
  EXECUTED FIRST on built inputs (`scratch-2026-12-05/track-k47/regz.py`, NOT committed
  guards; the committed records hold none of the three `%2` forms at a non-empty soft map):
  the indirect call (`z3`, `z4`) and the direct call at other `p` (`z5`, `z9`) agree.
  FINDING A.3, HOON AGAINST MODEL: the Hoon runs `+kerf` (reads `soft.gen`) at every call that
  is not a tail call, keyed or not (lines 4046 to 4047); the keyed branch of the model `callLS`
  (`Ska/SccLoopSoft.lean`) is `liftS (callBlockL b (some k) ..)`, the plain `kerf`.  They
  differ when the goal's lazy need holds a fork at a soft block.  Smallest input `z2`: a keyed
  call in the subject formula of a soft call, `$(i.s ~+(.+(i.s)), ..)`, bell 2143827999: the
  soft-map conjunct of `oneConjG` false, `finOkG` 5.  No theorem proved a false thing (the
  class has no keyed call at a soft map; the hinted side is at the empty soft map, where
  `kerfS` is `kerf`), but the leaves of the gate record are stated about this model.  The
  repair and the list of leaves that were false at `z2`: track K48.
  IN THE CLASS: `[%2 p q ~]` (`Compiler/CompRunStInd.lean`: `indM` with `+kerf` a step,
  `linkM_ind`, `res_indM`, `runLCS2_ind`; `softChain_n2` opens the `%2` clauses of
  `SoftChainOk2`; `softShape_n2` is a disjunction).  A memo key always comes with
  `p = [%0 1]`, `q = [%1 f]` (Hoon line 2713).
  Counts of `cov.py` on `all`, outside, K46 → K47: `OneStat` 1 of 496, `MemDoneStat` 6 → 4 of
  554, `SweepStat` 0 of 1,768, `OneTabCls` 1 of 1,651.  `full17_top` unchanged.
- `%mean` WITH A COMPUTED TRAP IS IN THE SOFT CLASS (track K46, 2026-12-05,
  `reports-2026-12-05/track-K46.md`; its section 9 is the current table of `+run` cases with no
  clause, its section 7 an unchecked sketch of the three `%2` forms).  The push of `nex-arg` is
  a parameter of the chain (`cmTail7`, `CmRest`, `cmFrom`, `cmCase`; `CmArgOk`, `CmArgRes`);
  `Compiler/CompRunSoftMean.lean`: `runLCS2_mean` (`runLCS2 .. (Nomm.mean ..) = cmCase MS ..` at
  either `konst`).  The `%mean` clause of `SoftChainOk2` asks `SoftMeanOk` at the trap's bell
  and its case in `comp_run_softChain2` is one application of `comp_run_mean_no MS` at both
  answers of `+sound`; `softForm`'s line no longer reads `k`; the soft `M` of `OneStat` /
  `OneTabCls` is "a constant, or (`OneCallOk` and) a need at the trap's bell".  Theorems on the
  way: the soft map is unchanged across `+callee-need` (`needStep_rest`); a constant trap at
  `+sound` no cannot exist (`sfSnd_none`: `+sound-far` at `[%none ~]` is `&` for every nomm),
  so at a constant the Hoon's `+soft-new` branch is dead.  EXECUTED: by K44 (both answers of
  `+sound`).  GAP IN THE TWINS: at the pairs that came in (6 one-bell, 13 member, 19 table)
  the trap's table need is not printed by the dump, so that conjunct of the new `M` is NOT
  evaluated there (`cov.txt` section 0 says so).
  Counts of `cov.py` on `all`, outside, K44 → K46: `OneStat` 7 → 1 of 496, `MemDoneStat`
  19 → 6 of 554, `SweepStat` 0 of 1,768, `OneTabCls` 20 → 1 of 1,651; no inside pair fell out.
  Left outside: three forms of `%2` at a soft map (memo key, indirect, a direct call that is
  not `[%2 [%0 1] [%1 f]]`).  `full17_top` unchanged.
- TESTS (track X9, 2026-12-05, `reports-2026-12-05/track-X9.md`; no proof changed).
  (1) THE CASES THAT WENT INTO THE SOFT CLASS ON SCRATCH RUNS ARE COMMITTED GUARDS: the
  registered sets `soft` (K43's 14 cases and 4 built ones, 171 records: `%6` under `%next` with
  a soft call 27 records, the unsafe clue 14, the constant `%mean` 9; of the 27: simple 15,
  `+kerf` 6, fork 3, after `+leap` 3, the last three by built inputs) and `mean` (55 records);
  `oneConjG` and `finOkG` hold on all of them.  The sets are not in DEFAULT or `all`.
  (2) THE REGISTERED CHECK'S `sof` IS PER CALL (`envR`, `lemmas/Ska/SccLoopHintRegCheck.lean`):
  K44's 11 failing scratch records were the check's per-callee `sofOf`; the model's `sofTest`
  agrees with the pill at every call (a callee soft at one call and not at another is pinned
  by a guard of `mean`).
  (3) OPEN FINDING 2: at the built input `y4` (`regcorpus.py` `SOFT_FAIL`, kept out of the set;
  smallest `z3`, bell mug 1,204,765,501: `+kerf` by `+soft-fork`, two soft entries) the run
  agrees and the FINISH does not: `finOkG` 5, the bond code of the two soft entries in the other
  order.  Not settled which of: a hypothesis of the finish link fails there, the link is
  unproved at two entries, the check runs another function (track X10).
  (4) `+alias` AND THE UNDEFINED JUMP ARGUMENT: the real `+alias` (`tools/hoon/aliaskeep.hoon`)
  keeps no block that passes an undefined register on all 1,076 raw straights; of the 71 such
  blocks in the 20 straights, 70 are behind a test folded by an earlier test of the same
  register and one is not (straight 591, bell mug 983,783,360, block 1083).  The premise the
  data supports: `ReadsIn` at the blocks the walk keeps (static twin by earlier tests: 1,075 of
  1,076; plain `ReadsIn`: 1,056).
- `%mean` WITH A COMPUTED TRAP: THE HEAD, THE STEPS AND THE PUSH AT BOTH ANSWERS OF `+sound` ARE
  LINKED; NOT YET IN THE CLASS (track K45, 2026-12-05, `reports-2026-12-05/track-K45.md`; its
  section 3 has the exact statements left).  Generalized in place, the constant the instance:
  `cmEpil`, `cmProl`, `cmOps` over the pole; `cm_no`, `comp_run_mean_no` over the head (`konst`,
  `b-ned`, `CmNeed` = the Nock equation of `+callee-need` with the rest after it,
  `+need-ord-alloc-regs` of any need, `+flatten-need`); `cm_steps` at any `sub-ned`; `cm_n11`
  under any goal of `nex-arg`; `cm_n10` against any model step of the push; `cm_arg_yes`;
  `cm_arg_no` at the soft state `MS` (`Compiler/CompRunSoftKept.lean`): the pill link of
  `+sound` NO (`softNew` then `softBond`, the text of `runLCS2`).  LEFT: the push as a parameter
  of the chain (`cmTail7`, `CmRest`, `cmFrom`, `cmCase`), then the clause of `SoftChainOk2`,
  `softForm`'s line, the twins.  Nothing was executed by this track (K44 executed the case);
  the counts of `cov.py` are unchanged (7, 19, 0, 20).  `tools/gen/runhintm.py` now writes
  `def cmArg`.  `full17_top`, `SoftChainOk2`, `softForm`, `OneStat`, `OneTabCls` unchanged.
- THE CONSTANT `%mean` IS IN THE SOFT CLASS; THE COMPUTED TRAP IS EXECUTED AND LINKED IN PART; THE
  MANIFEST IS REPAIRED (track K44, 2026-12-05, `reports-2026-12-05/track-K44.md`; its section 9
  is the current table of `+run` cases with no clause, its 4.5 the ordered list of what the
  computed trap still takes).  MANIFEST: the rows `runr` and `runhintr` failed since K42 reworded
  the template `six_f_runs` (`Compiler/CompRunSixF.lean`); the generators count words of the
  template's text, docstring included, and a failing row hides the rows behind it.  Repaired by
  the docstring; five generated copies regenerated.  CONSTANT `%mean`: `softForm` has the line
  `mean p _ q _ k => kp && k.isSome && softForm kp false p && softForm kp false q`; the soft
  disjunct of `OneStat` and of `OneTabCls` asks the `meanKonst` test (it asked `True`), and
  `OneStat` asks `CodePure` at `meanBells`; `softChain_form`, `softChainOk2_of_shape` take `hM`,
  `hN`.  So the classes grew at the shape and ask more at a `%mean`; no pair that was inside
  fell out.  COMPUTED TRAP: EXECUTED FIRST on a registered scratch run
  (`scratch-2026-12-05/track-k44/regy.py`, cases `y1` to `y6`, 606 records, NOT committed
  guards): the model `runLCS2` has the case at both answers of `+sound` and agrees with the
  pill.  Linked: `cm_n10`, `cm_n7`, `cm_n5` (`Compiler/CompRunHintMeanNo.lean`) generalized in
  place over the trap's need `bned`.  NOT in the class.  OPEN (its 4.3, unconfirmed, with track
  X9): at 11 of the 606 records (a bell in the closure of `mug`, no `%mean`, `softForm` true)
  the CHECK's model run has 3 soft entries where the pill has 2; the guess is the check's
  per-callee `sof` (`SoftCheck.sofOf`) against the compiler's per-call `sof`.  The committed
  guards hold no such record; no theorem reads a per-callee `sof`.
  Counts of `cov.py` on `all`, outside, K43 → K44: `OneStat` 9 → 7 of 496, `MemDoneStat`
  24 → 19 of 554, `SweepStat` 0 of 1,768, `OneTabCls` 27 → 20 of 1,651.  `full17_top` unchanged.
- THE KEY ROWS OF `hD`: THE `inl.cache` CLAUSE IS A THEOREM; THE `sure.cache` CLAUSE HAS NO SOURCE
  IN THE PROVED LINKS (track D1, 2026-12-05, `reports-2026-12-05/track-D1.md`; rows 4, 6 of 10.2
  and note 10.4 (a) are STALE after this item).  EXECUTED on the registered corpus
  (`tools/hoon/restkeys.hoon` through `regport.py`): the two clauses of `RestKeys` at every key,
  at both gates: `regsmall` 633 pairs per gate, all forced misses; `all` 2,612 pairs unforced and
  1,255 forced (25 of 26 pokes, cut at 1,500 s): 0 failing.  MERGED (step A, `cbe009c2`): the
  clause on `inl.cache` follows from the gate record's `RK` at `inl = inlSt code` (`inlSt` answers
  only at a key of the table): `Compiler.inlKeys_of_ent`, `Compiler.inlKeys_of_rest`; the two
  key leaves (`DireParts.restKeys`, `DireLeaves.naryKeys`) ask `SureBells` only (`UnaryRestKeys6`
  gains a parameter `K`); `naryMiss_of_gate`, `unaryCacheKeeps_of_gate8`, `cmp_good`,
  `direPokeAt`, `direStep9`, `fullStep9` gain `hWI` (the class has the state clause of
  `inl.cache`).  The route is not the note's: no SCC or soft-run file is touched.  NOT
  DERIVABLE: "every key of `sure.cache` in the returned cache is a bell".  Every rest predicate
  of the gates (`RKD`, `RestOK.sure`, `NestKind.blind`) is blind to `sure.cache`, `AgreeE` speaks
  of bell keys only, and the leaves still in `hT` (`TableLeaves.oneOut`, `LoopOwn.doneCall`) are
  stated at `RKD`, so carrying `KeysR` would restate `hT`.  HELD, NOT MERGED (step B, `fd798427`
  on `dozreg/formalization-ska-d1b`): the non-bell half of `CacheGood.sureKeys` has no reader
  except its own keeper (`keysR_of_good`, no caller); B asks `sureKeys` at bells only (there it
  follows from `AgreeE`), deletes both key fields of `hD`, and proves rows 4 and 6 with no leaf
  (`Glue.unaryCacheKeeps_of_gate8`, `Glue.naryMiss_of_gate`); `PGood2` to `PGood9` get weaker by
  that half clause, so the other hypotheses are asked at more states.  It changes an invariant
  of the author's state: his word is asked (digest of 2026-12-05).
- `%6` UNDER `%next` AND THE UNSAFE CLUE ARE IN THE SOFT CLASS (tracks K42, K43, 2026-12-05,
  `reports-2026-12-05/track-K42.md`, `track-K43.md`; K43's section 8 is the current table of
  `+run` cases with no clause).  K42: THE CASE `%6` under `%next` on `M : RunSt` and at a soft
  map, with its `GRes`, each branch stated once and the soft model's text its instance
  (`linkM_sixNextSimple`, `linkM_sixKerf`, `linkM_sixLeap`, `linkM_sixNextFork`, `sixNextM`,
  `linkM_sixNext` at fuel `n + 3` with three explicit levels, `sixNextLCS_eq`, `linkS_sixNext`;
  new files `Compiler/CompRunStSixNext.lean`, `CompRunStSixFork.lean`, `CompRunStSixAll.lean`).
  The T proofs of the case are kept as twins (K42 3.4: cleanup).  K43: EXECUTED FIRST on
  registered runs made for it (scratch `track-k43/regx.py`; the committed registered guards
  held no soft call beneath a `%6` under `%next` and no such hint): 6, 13 and 9 records with the
  three cases, no difference.  THE CLAUSES: `SoftChainOk2` lost the parameter `region`
  (`comp_run_softChain2` holds at every region); its `%6` clause is `(dn = true ∨ (SoundAt q ∧
  SoundAt r)) ∧ p, q, r at dn` (`Bake.NoAx0` of the branches is a theorem of the class:
  `noAx0_softChain`, `noAx0_safe`); the dropped `%11` clue is `safeNomm h ∨ member at false`
  (`linkM_n11d_nd`, `Compiler/CompRunStHintD.lean`); a `%mean` clause for the constant trap with
  its case (`cmRest_of`, `res_cmFrom`), NOT yet in `softForm` (no static source: the soft
  disjunct of `OneStat` asks nothing of a `%mean`; K44).  `softForm` only grew (`softForm_mono`).
  Counts of `cov.py` on `all`, outside, K41 → K43: `OneStat` 12 → 9 of 496, `MemDoneStat`
  68 → 24 of 554, `SweepStat` 0 of 1,768, `OneTabCls` 34 → 27 of 1,651 (fresh gate runs, twins
  agree).  LEFT: `%mean` (18 member pairs alone, 8 one-bell; computed trap missing on both
  sides), `%2` with a memo key 3, `%2` indirect 2, a direct `%2` of another formula 1.  KNOWN
  BREAKAGE at this commit: the manifest row `runr` FAILS (`AssertionError: ('CompRunRSixF.lean',
  'runsimp', 1, 0)`): K42 rewrote the proof of `six_f_runs`, a template of `tools/gen/runr.py`,
  and did not run the manifest; the generated `CompRunRSixF.lean` is stale, the build is green.
  K44 aim 0 repairs it.  `crxts_n11d_drop` has no caller any more.
- TOTALITY OF `+optimize` WITHOUT THE BRACKET; `+alias` CRASHES ON AN UNDEFINED JUMP ARGUMENT
  (track O4, 2026-12-05, `reports-2026-12-05/track-O4.md`; rows 3, 5, 11, 22 of 10.2).
  PROVED: `optTotal_of_inv (hI : StInv ρ L s.blocks) (hJ : Opt.TotInv s.blocks) (hR : ReadsIn
  s.nargs s.blocks) : OptTotal s` (`Compiler/PokeLinkOpt.lean`), `TotInv bl := DInvR bl (fun _ =>
  True)`, `totInv_iff` (the seven clauses: `ParNodup`, `PassOK`, `Acyclic`, `DownPar`,
  `DefFirst`, `NoLti`, `DefOnceR`); `DInvR.tot` gives the old statement (it had no caller).
  GENERALIZED IN PLACE, old statements the instances at the default: `DInvT`, `DInvS`, `DInvR`
  take the clause on the trace hints as an optional last parameter `Br` (default `∃ K, TrimBr bl
  K`); `DriverHyp` takes `Kp` (default `KeepsB`), `structLoop_keeps` over `Kp` with its
  transitivity; 51 lemmas of the `+alias` theory at any `Br` (no proof read the bracket);
  `alias_fieldR`, `aliasRetN_of`, `aliasReadsN`, `readsKeep_of`, `SwitchRet` / `switchRet_of`;
  `passTotalN_of`, `opt_gate_totalN_of` at any `Br` with ONE added premise `hD` (the passes keep
  `DInvR · Br`, proved inside before by `driverHypR_of`).  Unchanged: `OptIn`,
  `optimize_keeps_optIn`, `trimKeepsBr`, `gateTotalN`, `full17_top`.  EXECUTED on the 1,076 raw
  straights (`checks/Ska/RawInvRegCheck.lean`): `StInv` 0 failing, `TotInv` 0, `ReadsInT` (jump
  arguments left out) 0; the premises of the new theorem hold on 1,056 (1,045 before), the 20
  of O3's finding 2 are out.  FINDING (F12 by the numbering of this section, a fact of the
  Hoon, no hypothesis refuted): `ReadsIn` CANNOT be weakened to allow an undefined jump
  argument.  `+alias` reads the fact of every jump argument with `+got:by` (Hoon 8513).
  Witness `undef` (4 blocks: `0: brz r0 → 1 | 2`, `1: hop [r5] → 3`, `2: imm 0 r7; hop [r7] → 3`,
  `3 (par r6): don r6`): the model returns `none` and the REAL `+optimize` crashes
  (`tools/hoon/aliasundef.hoon`, on the Hoon text of the sure worktree, under `mule`: `%undef
  %.n`, `%defd %.y`, `%fold %.y`).  The 20 real straights return because the block is behind a
  second `%brz` on a register a `%brn` already tested: `+alias` folds it to a `%hop` (Hoon 8448
  to 8461), deletes the edge, and skips the unreachable block (8418) before its target is
  walked (checked on the witness `fold`, NOT on the 20 themselves).  So totality on those 20
  needs a premise about `+alias`'s fold (candidate: `ReadsIn` at the blocks the walk KEEPS;
  `KeptOK` of `OptLinkTotalWalk.lean` is stated for kept blocks already), or `+bomb` under
  `%next` passes `~`: QUESTION FOR THE AUTHOR (digest of 2026-12-05).  NOT RUN: the model on 18
  of the 31 straights (175 to 1,315 blocks; `#eval` of index 340 stopped after 15 minutes:
  `joinInfoA` is pointwise, exponential in joins; a memoized twin of `aliasM` would be needed).
  READ ONLY: no statement asks `OptIn`, `Keeps` or `OptTotal` of a `finishLFCS2` form today; the
  candidate per-path bracket `TrimBrP` for `Keeps` on the 12 soft `%mean` straights is in the
  report, section 3.
- `%3`, `%4`, `%5` ARE IN THE SOFT CLASS AT EVERY GOAL; EVERY ARM OF `%6` UNDER `%next` IS LINKED
  AT A SOFT MAP (track K41, 2026-12-05, `reports-2026-12-05/track-K41.md`; its section 8 is the
  current table of `+run` cases with no link at a soft map, 3.6 what is left of `%6`).  `%3`
  under `%next`: `linkM_three`, `res_threeM` at every goal (`hng` became the link of the arm
  `hcla`, plus `hg`: `p` at the goal itself where `+none-equivalent` says yes).  `%5` under
  `%next`: the head on `M : RunSt` at every goal (`fiveHeadM`, `linkM_fiveHead`,
  `res_fiveHeadM`; `linkS_fiveHead`, `fiveHeadS_res` lose `hng`).  The clauses of `%3`, `%5` in
  `softForm` / `SoftChainOk2` lose `dn`: the flag is read by `%6` alone.  `ClaAt` asks its
  invariant at any `Gen` (a stronger premise of an inner lemma).  Arms of `%6` under `%next`:
  `sfk_gate` (`+soft-fork` at any answer of `soft.gen` and of `+sound`; `sfk_all` its instance),
  `cr6tk_gate` (the test of `+kerf`; `cr6tk_eq` its instance), `comp_softForkS`, `cr6tkS`.
  CORRECTION of the K39 / K40 tables: `+leap`, `+fork`, `+sect` were NOT missing at a soft map
  (`lp6_leap`, `comp_fork_all`, `comp_sect` hold at any rest); only `+soft-fork` was.  Counts of
  `cov.py` on `all`, outside: `OneStat` 12 of 496, `MemDoneStat` 68 of 554, `SweepStat` 0 of
  1,768, `OneTabCls` 34 of 1,651 (fresh gate runs; the Hoon twin and the Python twin of the
  shape agree at all 1,651 pairs; the gate run takes 85 s, `scratch-2026-12-05/track-k41/gate.sh`;
  `cov.txt` regenerated).  No count moved in this track (`%3`, `%5` under `%next` open 0 pairs
  alone).  LEFT: the CASE `%6` under `%next` itself (`sixNextLCS` on `M : RunSt`, four branches,
  its `GRes`, the clause with `SoundAt` and `Bake.NoAx0` of `q`, `r`: track K42), the unsafe
  clue, `%mean`, three forms of `%2`.
- THE RAW INVARIANT OF `optTotal_of_inv` EXECUTED ON REAL CODE: TWO CLAUSES FAIL; `hO` IS
  APPLIED AT ONE PLACE (track O3, 2026-12-05, `reports-2026-12-05/track-O3.md`; rows 8, 11, 22
  of 10.2).  THE TEST (`checks/Ska/RawInvRegCheck.lean`, 25 s): `StInv ∧ DInvR ∧ ReadsIn`, from
  which `optTotal_of_inv` gives `OptTotal`, on all 1,076 raw straights of `mono.cache` /
  `nary.cache` at the end of the registered corpus (26 whole-subject, 1,050 n-ary, 163 hinted,
  463 ringed, 174 from a compile with a soft call, 56 pessimized).  Eleven clauses hold on all
  (`StInv` rank, closed, arity, zero, `TwoNA`; `ParNodup`, `PassOK`, `DownPar`, `DefFirst`,
  `NoLti`, `DefOnceR`).  `∃ K, TrimBr` FAILS on 12, all a soft `%mean`: `+soft-emit` (Hoon 5443)
  pushes `%hmp` or `%hdp %mean r` on a run-time flag and pops `%hme` or `%hde %mean r'` on the
  same flag, so the stack at the join differs by path (smallest: index 550, bell mug
  1,049,156,652, formula `[6 [5 [1 0] 0 12] [1 0] [1 0] 8 [0 13] 9 2 10 [6 0 57] 0 2]`).
  `ReadsIn` FAILS on 20 (18 with no soft call): an op-free block, dead at run time and reachable
  in the graph, passes as a JUMP ARGUMENT a register nothing defines, in a straight with a
  labelled `%bom` (`+bomb` of `[%0 0]` under a `%next` goal, Hoon 3915; smallest: index 608, bell
  mug 942,328,105, formula `[7 [8 [9 298 0 7] 9 2 10 [6 [0 28] 0 29] 0 2] 0 2]`, `+div` with
  `+dvr` inlined: block 7 is `hop [r4] → 10`, `r4` undefined).  The pill's `+optimize` returns on
  all 1,076; the model's on the 13 failing ones of at most 130 blocks and on all 901 of at most
  60.  NO HYPOTHESIS OF `full17_top` IS REFUTED (`optInNary` speaks of `finishLFC` forms; `ReadsIn`
  is no field); what is refuted is the ROUTE: `OptIn` cannot be asked of soft forms, and
  `ReadsInNary` cannot be the way to totality for hinted n-ary forms.  THE TOTALITY FRONT (its
  section 3): `totalPlainM`, `totalPlainN`, `totalPlainDM` lack only `StInv` of the plain forms
  with calls (`OptIn`, `ReadsIn` of those classes are proved); nothing exists for hinted n-ary
  forms and the soft finish; the ONE statement (the raw invariant of every output of the
  generator, no class) needs `DInvR` without `TrimBr` and a `ReadsIn` that allows an undefined
  jump argument (track O4).  PROVED: `Comp.toStraightF_noLti` (`Ska/NoLtiStraight.lean`) with
  `finishLUCH_noLti`, `finishLFC_noLti`, `finPes_noLti`, `finishLFCS2_noLti`; `Glue.RefTotalOn`,
  `refTotal_on`.  `hO` IS APPLIED ONLY AT `Glue/Instance17.lean` 1089 (`softR_moves`): uses 1, 2,
  3 take (R).  STATEMENTS CHANGED (`hO` replaced, nothing strengthened): `unaryAtR_of`,
  `unaryAtS_of` take `Ar.optimize = optimizeP` and / or `UnaryKeeps`; `refN_refDHR`,
  `contractR_of`, `compHypOnR_of` take it and `RefTotalOn`; `refR_sameO_of_ref0`,
  `refR_jets_moves`, `stable16_of`, `refS_jets_moves`, `pokeStateS`, `pokeState17` take
  `NoLti ∧ OptTotal` of the `ref0` form; field `CompLeaves16.optRing` removed.  QUESTIONS FOR
  THE AUTHOR (asked in the digest of 2026-12-05): is "every register a reachable block reads is
  defined or an argument" meant to hold of raw code; should the proof follow the per-path
  bracket of the soft `%mean` or should `+soft-emit` change.
- `+collapse-lazy-atom` WHOLE AT A SOFT MAP; `%3`, `%4` OFF `%next`, `%4` AT EVERY GOAL (tracks
  K39, K40, 2026-12-05, `reports-2026-12-05/track-K39.md`, `track-K40.md`; K40's section 8 is the
  current table of `+run` cases with no link at a soft map).  K39: `%3`, `%4` on `M : RunSt` off
  `%next` (`Compiler/CompRunStUnary.lean`: `linkM_three`, `linkM_four`, `res_threeM`,
  `res_fourM`, `runLCS2_n3`, `runLCS2_n4`); the gate of `+collapse-lazy-atom` at any answer of
  `soft.gen` (`cla_gate_all` against `collapseGateN`; `cla_gate` its instance).  K40:
  `comp_cla_walk` (the arm over a noun-valued walk; `comp_collapse_lazy_atom_all` unchanged, an
  instance), `comp_claS`, `linkS_cla`, `claS_res`; `linkM_four`, `res_fourM` at EVERY goal (the
  hypothesis "goal not `%next`" replaced by the link of the arm, weaker); the `%4` clause of
  `softForm` / `SoftChainOk2` at either flag.  "No sure need of the goal looks at axis `0`" is in
  `GInv` already.  Counts of `cov.py` on `all`, outside, after K38 → K39 → K40: `OneStat`
  13 → 13 → 12 of 496, `MemDoneStat` 79 → 74 → 68 of 554, `SweepStat` 0, `OneTabCls` 36 of 1,651
  (not measured after K40: K41 aim 0).  `u3`, `u9` are inside.  CORRECTION of the K38 item:
  `cr5_br` is hand-written (`Compiler/CompRunCases.lean` 553), not generated; the cure of
  `cr5_brA` is its premise (`∀ laz th, gl = CGoal.next laz th → x.NoSoft`).  HOUSEKEEPING:
  `Formalization.Compiler.compK_layer1` is declared twice (`CompStraightN.lean` 337,
  `CompSixHelp.lean` 275), so no module may import both.  BUILD: an edit under `CompCla*`
  rebuilds the `%3` / `%4` towers at about 2 GB a file (`HEAVY_THREADS=2 heavy.sh 8G`).  LEFT:
  `%3`, `%5` under `%next` (recipes in K40 section 7), `%6` under `%next`, the unsafe clue,
  `%mean`, three forms of `%2` (track K41).
- THE DROP-INS FOR `hO`, NOT CALLED YET (track O2 = O1 resumed, 2026-12-05,
  `reports-2026-12-05/track-O2.md`).  `LeafStable.refR_some_of_ref0`: the transfer of `refR`
  with no optimizer fact (the two callers `softR_jets_moves`, `softR_poke_moves` of
  `Instance17.lean` use it; `refR_sameO_of_ref0` is it followed by `hO`).  New
  `Glue/OptRingUse.lean`: `sameO_of_total` (for uses 1, 2), `sameO_of_ref` (through a third
  straight), `refR_sameO_of_total` (use 3), each from `NoLti` and `OptTotal` of the reference
  side.  NOT DONE: no use calls them, because no theorem gives `NoLti c.blocks` from
  `finishLUCH .. = some c` / `finishLFC .. = some c` (the fact is of `toStraightF` alone:
  `chaseFin`, `rewriteFin` return none on `%lti`); the classes get `OptTotal` from `totalMono` /
  `totalNary` with no `StInv` beside it.  Guard: none of the 273 ringed straights of
  `checks/Ska/OptRingCheck.lean` has a `%lti` end.  The docstring of `OptRing` names
  `+remove-useless-branching`.  USE 4 can be fed by (R) from `NoLti ∧ OptTotal` of the no-ring
  soft form `softR (noRingD D) L j h b false`, or of `x` itself, at the states of
  `softR_jets_moves` / `softR_poke_moves`, for bells with `pes = none`, `refR = none`,
  `softR = some x`.  No statement changed, `full17_top` unchanged.  Track O3 continues.
- `+optimize` COMMUTES WITH RE-RINGING ON UNIFORM STRAIGHTS; `OptTotalRing` IS A THEOREM; `hO`
  STANDS BECAUSE OF ONE CONSUMER (track O1, 2026-12-05, `reports-2026-12-05/track-O1.md`; rows
  3, 5, 8 of 10.2).  PROVED: (M) `Opt.optimizeF_ringSame` (`Ska/OptRingDriver.lean`): for the
  pill's passes (`aliasM (pickR)`, `trimTraceHints`, `switchChains`), two uniform straights that
  are `RingSameN`, if the model answers on one it answers on the other, the outputs are
  `RingSameN` and both uniform; one commutation lemma per pass over a re-ringing map `MR rg`
  (hops, useless branching, empty middle, dead code, `aliasM_re`, `trimTraceHints_re`,
  `switchChains_re`).  (R) `Compiler.optTotal_ringSame`, `Glue.optTotal_ring`: `OptTotal s'` and
  `NoLti s'.blocks` give `OptTotal s`, `RingSameN (optimizeP s) (optimizeP s')` and uniformity
  of both.  `Glue.optTotalRing_holds : OptTotalRing`.  STATEMENTS CHANGED (no user):
  `OptTotalRing` gains the premise `NoLti s'.blocks` (`OptTotal` does not carry it and the pill
  link `opt_gate_alias` needs it of its input); `optTotal_ring_iff` takes it and drops the
  hypothesis.  EXECUTED FIRST: `checks/Ska/OptRingCheck.lean` (`tools/hoon/optringdump.py`), the
  model on 273 ringed straights of the registered corpus (blocks up to 1,500 bytes jammed, of
  463 ringed) against the erased twin and an all-ringed twin, and the model's output against the
  pill's: all agree; the non-uniform pair fails.  UNIFORMITY is read in one place, `rubTwo` of
  `+remove-useless-branching` (are the two target blocks equal nouns); `+alias` reads neither
  rings nor uniformity (the docstring of `OptRing` named the wrong pass).  THE FIVE USES OF `hO`:
  (1) `Assemble16.unaryAtR_of`, (2) `RefSideR.contractR_of`, (3) `LeafStable.refR_sameO_of_ref0`
  have `OptTotal` of the reference side within reach (plumbing: track O2); (5)
  `PokeOnR.cacheOKR_of_raw` has no caller; (4) `Instance17.softR_moves` (two soft forms
  `finishLFCS2` across a poke or a jets noun, each `RingSameN` to the no-ring soft form) has NO
  totality: nothing in the tree gives `OptTotal` of a soft form (`hT.optPill`, `hT.inFrag`,
  `hK.totalNary` speak of `ref0` / `finishLFC` forms).  So `hO : OptRing ArP` stays a hypothesis
  of `full17_top`.  NOTE: `OptRing` over ALL uniform pairs does not follow from (R) (pairs where
  the pill answers outside `OptTotal`, or with a `%lti` in the input) and should be replaced, at
  use 4, by (R) fed with a totality fact for soft forms; that changes a top hypothesis to one
  that is not weaker as a formula: LEFT FOR THE USER.
- THE SOFT CLASS HOLDS A CALL UNDER EVERY GOAL, `%5`, AND THE TEST OF A `%6` (track K38,
  2026-12-05, `reports-2026-12-05/track-K38.md`; its section 9 is the table of `+run` cases with
  no link at a soft map, the plan of the tracks after it).  Aim 1 was static only (the run side
  had the call under every goal since K27 / K34): `softForm` admits the call at either flag and
  the flag `true` now means "not under `%next`" (`tailNoSix` deleted); `softChain_bells` holds
  for any nomm; `SoftCallStat` asks `SofIsTest` and no value of `sof`; the soft disjunct of
  `OneTabCls` no longer asks `sof = true`, so the leaf `oneOut` is WEAKER; `SoftChainOk2`'s call
  clause is `SoftCallOk ∧ env.cod b = some (env.pure b)`.  Aim 2: `%5` once on `M : RunSt` with
  the head a parameter (`Compiler/CompRunStFive.lean`: `linkM_five`, `res_fiveM`, `runLCS2_n5`
  at every goal, `linkS_fiveHead`); `comp_run_softChain2` at `dn = true` on every goal that is
  not `%next` (hypothesis `dn = true → goal ≠ %next`, was `= %done`); `linkM_six` asks the test's
  result through `ResAt` at `%pick` goals only, the old statements are instances.  Counts of
  `cov.py` on `all`, outside, after K37 → after K38: `OneStat` 21 → 13 of 496, `MemDoneStat`
  129 → 79 of 554, `SweepStat` 0 of 1,768, `OneTabCls` 62 → 36 of 1,651.  `%5` matters almost
  only as the test of a `%6` (109 of 119).  NOT DONE, first blockers: `%5`, `%3`, `%4` under
  `%next`: `+collapse-lazy-atom` has no link at a soft block (`cla_gate` calls `comp_crash_need`
  at `KernSoft.out`); `%3`, `%4`: no `M : RunSt` text; `%6` under `%next`: `+soft-fork`, `+leap`
  have no link at a soft map.  Left by member pairs needing it (of 79): `%6` under `%next` 59,
  `%3` under `%pick` 45, `%5` under `%next` 33, the unsafe clue of a dropped cell-tag hint 28
  (the link `crxts_n11d_drop` exists, it is not a clause), `%mean` computed 14, `%4` under
  `%next` 11, `%mean` constant 8, `%3` under `%next` 7, `%2` with a memo key 3, `%2` indirect 2.
  HOUSEKEEPING: `cr5_brA` stands beside the generated `cr5_br`, which asks `x.NoSoft` at every
  goal though only `%next` reads the soft map (the cure is in the generator's source).  THE
  COUNTS ARE NOT THE GOAL (the user, 2026-12-05): the class must end as every nomm; they serve
  as inputs to execute a case on and as a check of the class condition.
- THE SOFT CLASS HAS `%6` UNDER `%done`; THE MEASURE AGAINST X8'S GROUPS (track K37, 2026-12-05,
  `reports-2026-12-05/track-K37.md`).  Proved: the pill's `%6` case of `+run` at ANY soft map,
  stated once on `M : RunSt` (`Compiler.linkM_six`, `res_sixM`, new file
  `Compiler/CompRunStSix.lean`; `sl_all`, `lazy_shut_gate`, `six_tail_gate` generalized in place
  over the answer `sf` of `soft.gen`, the old lemmas are instances); the clause of `softForm` and
  of `SoftChainOk2`.  `SoftCallStat`, `OneStat`, `MemDoneStat`, `OneTabCls` keep their text at the
  wider shape.  Counts of `cov.py` on `all`, outside: `OneStat` 21 of 496, `MemDoneStat` 129 of
  554 (was 130), `SweepStat` 0 of 1,768, `OneTabCls` 62 of 1,651.  CORRECTION of the item below:
  the clause of `%6` does NOT open "the largest group, 124 pairs"; it opens 1.  Nearly every
  outside pair needs several missing cases at once.  What-if over X8's prints
  (`scratch-2026-12-05/track-k37/whatif.py`), member pairs gained of 130: "a tail-form call in a
  part" (goal `%next`) with "a `sof |` call beside the soft call" 9; with `%6` under `%done` 11;
  with `%5` 49; with `%6` under `%next` 63.  Needed by pair, counted alone: a call in a part 123,
  `sof |` beside 115, `%5` 111, `%6` under `%done` 86, `%6` under `%next` 66, `%3` 46, an unsafe
  dropped cell hint 28, `%mean` with a computed trap 14, `%4` 11.  First blocker of the next
  clause: the flag `false` of `softForm` forbids every call (`softShape_sf` gives `sfBells n = []`)
  and `SoftCallStat` asks `SofAtTest .. true` at every call.  `gatetab.py --kept` now tests
  `meanKonst` at every `%mean` (OUT 62 on `all`, as `cov.py`).  Stale: `tools/hoon/cov.txt`,
  `gatetab.txt`; `checks/Glue/GateTabCheck.lean` has its own Bool twin of the shape, behind by the
  `%6` clause.  The classes are to end as "every nomm the compiler makes": each `+run` case
  linked once on `M : RunSt` (tracks K38 on).
- COVERAGE OF THE CLASSES OF THE GATE'S PILL LINKS (track X8, 2026-12-05, test only;
  `tools/hoon/cov.py`, `cov.txt`, `covmin.hoon`, the case `u9` of `regcorpus.py`).  Pairs the
  compiler opens, on the set `all` (jam, cue, mink, scot, ream included) / on `regsmall`,
  pairs / inside / outside: `OneStat` 496 / 475 / 21 and 36 / 34 / 2; `MemDoneStat`
  554 / 424 / 130 and 19 / 15 / 4; `SweepStat` 1,768 / 1,768 / 0 and 57 / 57 / 0; `OneTabCls`
  1,651 / 1,589 / 62 and 432 / 428 / 4.  EVERY outside pair fails at `softForm true true` in
  the soft disjunct and at `HintAll` in the hinted one, for one of two reasons: (1) a keyless
  call with `sof` `&` (15 in `OneStat`, 124 in `MemDoneStat`, 43 in `OneTabCls`); (2) a `%mean`
  with no constant, `meanKonst` fails (6, 6, 19).  REAL MULTI-MEMBER SCCs: `all` compiles 21
  (scot 2, ream 19; sizes 2 (13 of them), 3, 5, 5, 7, 9, 20, 35, 250): of 360 member `%done`
  pairs 99 are outside `MemDoneStat`, 11 of the 21 SCCs are wholly inside; all 1,186 sweep
  pairs are inside `SweepStat`; of 1,167 calls between members 226 are `sof` `&` (K36's "15 of
  15 `sof |`" holds only on `loopmem.hoon`).  CORRECTION to the item below: "0 of 432 outside
  `OneTabCls`" is wrong, 4 of 432 are (62 on `all`): `gatetab.py --kept` never tests
  `meanKonst` at a `%mean`; so the leaf `oneOut` IS reached (smallest input: `u4`, bell
  508725752).  WHAT THE CLASSES NEED: a soft-class clause for a `%mean` whose trap is computed;
  the soft class closed under `%5`, `%6` and cons, or a soft call beside a `sof` `|` call; a
  `softForm` clause for `%6` (a soft call to a member in the loop's exit branch).  NOT
  EVALUATED: the model facts (`hrunL`, `MemFinS2`, `lazeReal`, SofIsTest, `envb.cod`), the
  state facts (`InlGateSt`, `CodeAna`), the table's need at a memo-keyed callee (33 pairs) and
  at the soft callee (99); `ht c < h` only as "c is not a member".
- THE GATE LEAVES AFTER TRACK K36 (2026-12-04, night): the same 5 names (`agree0`, `callees`,
  `ans`, `oneOut`, `loop`), but THE THREE PILL LINKS OF THE LOOP ARE THEOREMS INSIDE A CLASS.
  `NestLoopLeaves.own` is asked under `memDoneCallS2_nest` (so `doneCall` is a theorem at
  members with `MemDoneStat`) and under `sweepLeftT_nest` (`sweepMay` / `sweepMust` at members
  with `SweepStat`).  `doneCall`: `OneCallOk` / `SoftCallStat` / `OneStat` are over `(h, S, st)`,
  the callee below OR A MEMBER (`softCallOk_mem`, `callOkTNG_of_read`, `memDoneCallS2_of_stat`);
  executed first (`tools/hoon/loopmem.hoon`, SCCs of 2 and 3 members): 15 of 15 direct calls
  have `sof |`, calls between members among them, no soft event.  Sweeps: `SweepStat`,
  `sweepLeftT_nest` (`+inlined` with `InlKeep` from `inlKeep_closed` on the cache of `QK`; K's
  miss leaf vacuous at `Rs := False`); named hypotheses: `RsClsF`, `CallCode` (stated on the
  model's sweep environment, not derived from the code table), per call `jet` false /
  `SfClosed` / `less ≠ void`, the callee a member or not in progress with a need,
  `lazeReal .. isSome`, `inl b` / `r.info b`.  `oneOut`: the field stays at a WIDER class
  (`OneTabCls`'s soft disjunct lost `ringOf COLE c = none` and `e.pure c = false`, read by
  nobody); the "28 of 638 outside" was counted with the shape test before K30: with
  `gatetab.py --kept` 0 of 245 (`sccreal.py --hint`) and 0 of 432 (`regsmall`) one-bell pairs are
  outside, both bells of `hs1` inside.  It cannot be deleted: `¬ OneCls` is not refutable for
  an arbitrary nomm.  LEFT ON THE PILL SIDE under the gate: COVERAGE of the classes
  (`MemDoneStat`, `SweepStat`, `OneStat`, `OneCls`) at reached pairs: no corpus count yet
  (`loopmem` is three hand-written SCCs); `RsClsF` / `CallCode` from the code table.  Model
  facts named and left: `hrunL`, `MemFinS2`, `OneStat` on `envDoneS2`, `ranked`, `fdata`, `low`,
  `henv`, `ans`, the need at a callee, the keeper of `agree0`.  `checks/Glue/GateTabCheck.lean`
  still tests the two dropped conjuncts (a narrower class: sound, not tight).
- THE GATE LEAVES AFTER TRACK I25 (2026-12-04, night): 5 stood.  `GateLeaves`: `agree0` (state
  fact against the table model, no keeper), `callees` (model fact: the table has a need at the
  callee).  `TableLeaves`: `ans` (model fact), `oneOut` (pill link, missing), `loop` =
  `NestLoopLeaves` (pill links `sweepMay`, `sweepMust`, `doneCall`; model facts `ranked`, `fdata`,
  `henv`, `low`).  `scc` is GONE: `gateRestAt_of_leaves` proves the gate's return by three cases
  (hit; one bell by `sccRet_of_oneCalleeS`; loop by `sccRet_nest` on `TableLeaves.loop` at
  `above_empty`): `SccRet` takes the rest predicate, the loop return is the R-generic
  `loopGate_ret`; the loop's pill links stand ONCE.  (`SccCase`, `sccGate_one`, `sccFinal_at17`
  still serve `SccFinal` at `RNest`; `sccRet_of_case` has no caller.)  EXECUTED AS STATED
  (`tools/hoon/loopleaf.py`, `loopscc.hoon`, `loopleaf.txt`; pairs = calls of `member`, `regsmall`
  + `loopscc`): `sweepMay` static part 19 + 33, `sweepMust` static part 38 + 54, `doneCall` (`QK`
  on the cache the `%done` run leaves) 19 + 33: 0 failing.  COVERAGE: `regsmall` has NO
  multi-member SCC (19 swept SCCs, each one bell calling itself); only `loopscc.hoon` tests a
  two-member loop (12 of 30 misses; members with a static hint, a dynamic hint, a `~|`).  The
  model-side parts (`lazeReal`, `runLCS2`, `finishLFCS2`) were not executed.
  OVER-ASKING REPAIRED: `MeanLeftT.callee` under `SweepLeftT` asked `∃ nb, env.need b = some nb`
  of EVERY `%mean` bell; at a constant trap (`+mean-konst`) the compiler reads no need and the
  bell has no `nary.cache` entry (7 bells at 5 `%done` calls of `regsmall`, 24 of `loopscc`).
  Now asked only under `meanKonstS .. = some false` (`ShapeOKQT`'s `Qm` takes the key): weaker.
  Whether the old clause was false in the table model was not executed.
  NOT PROVED, first blockers: `doneCall`: the one theorem from static per-call facts
  (`memDoneRest_of_SD`) is at `DirOk` of `runLC`, not at `runLCS2` with kept hints, and K's
  `softCallOk_one` asks a callee BELOW the bell: no case for a call of a MEMBER.  `sweepMay` /
  `sweepMust`: no theorem assembles `+inlined` with `InlKeep`, `RsClsF`, `CallCode`, per call
  `jet` false and `soft` (pill or state side) with the model side (`∃ nb, env.need c`, callee
  not in progress, `lazeReal .. isSome`, `inl b = (r.info b).nm`).
- THE GATE LEAVES AFTER TRACK I24 (2026-12-04, night): 6 stood.  `GateLeaves`: `scc`, `agree0`,
  `callees` (left: `∃ nb, (envTab ..).need b' = some nb`, a fact of the table model);
  `TableLeaves`: `ans`, `oneOut`, `loop` (`ans` / `oneOut` now also serve the gate's own one-bell
  case).  DERIVED: `inl0` (`inlEnt_of_run`, `gateRest8All_of_inl`; it WAS A CIRCLE: its keeper
  `reachInl_of` took the gate record at every `UnaryRun` pair; cut by asking the record only at
  pairs `UnaryRun ∧ InlEnt`: `direPokeAt`, `direStep9`, `fullPokeAt`, `fullStep9` take a class
  `W`, `inlEnt_mid` cut out of `inl_full_stepK`), `cls` (`cls_of_noAx0` on `invB_noAx0`), the
  conjunct `InSc` of `callees` (`keyBells_inSc`), and the whole leaf `one`
  (`sccRet_of_oneCalleeS`: on a one-bell SCC that misses, the gate returns a cache with `RK`
  that agrees with the table, from K's `OneRunS` at no bell in progress; `hfin` is a conjunct of
  `OneAnsT`, the leaf `ans`).  Executed first: `tools/hoon/hitone.hoon`, `hitone.txt`: 633 pairs
  of `regsmall` (54 misses at reached pairs, 579 forced, 201 through the loop) and the pokes of
  `hitscc.hoon`: no field false.  NOT DONE: `sweepMay`, `sweepMust`, `doneCall` under the loop
  case of `scc` (no theorem gives `SweepLeftT .. (fun _ => False)` from static facts of a
  member's nomm; `doneCall` is K35 9.2), the one-bell case of `scc` (`sccGate_one`'s `hF`,
  `hnest`, `hmono`: K35 9.3).  `scc` asks `LoopHyp` at `RNest` (kind `NestPairs`) and
  `TableLeaves.loop` gives `LoopOwn` at `RKD` of kind `Noun`: the kind as a parameter of
  `SccCase.loop` is the cheapest next step.
- THE GATE LEAVES AFTER TRACK I23 (2026-12-04, late): 9 stood, and NONE speaks of what the gate
  returns any more.  `GateLeaves`: `inl0` (state fact, keeper `reachInl_of`), `agree0` (the cache
  BEFORE the gate agrees with the table: `AgreeE (envTab ..) (cuRest (cacheNoun st.cache))`; no
  keeper yet, a fact of the table model along the pokes), `scc` (at the record's environment;
  its loop case carries the named model fact `LoopEnvIs`, in content F8), `one` (asked at a miss
  only), `cls`, `callees` (`InSc st.cache.sccs b' ∧ ∃ nb, (envTab ..).need b' = some nb`, no pill
  run; `InSc` not derived: it needs `SccsClosedM` and the calls of the entry).  `TableLeaves`:
  `ans`, `oneOut`, `loop`.  DERIVED since I22: `agree` (`sccRet_of_case`: hit from `agree0`, loop
  from `agreeIP_uni` and `LoopEnvIs`, one bell by `agreeE_putOne`), `top` (below), the first
  disjunct of `callees` (`anyCalleeH_read`).  `sccCase_run17` is at the gate's own state
  (`PGood6`, `st.hot = A 0`, the key in `sccs.cache`): both kinds of `UnaryRun` pair, no `I17`.
- F11, REPAIRED (track I23, the same day).  THE REPAIR: the field `top : TopDecSh ..` is
  `nmDec : ∃ m : FinMap Bell (Straight (TreapMap mugF)), NM = m.toNoun Straight.toNoun` in
  `UnaryGateAtStr`, `UnaryGateAtS`, `GateRest5`, `GateRest5Sw`, `GateRest8`, `GateRestH` (its
  readers all went through `nmDec_of_top`), derived by `maps_of_out` at a hit, a loop and a one
  bell compile.  No field asks `runLC` any more (the second part below).  EVERY OTHER FIELD AT A
  HIT, executed (`tools/hoon/hitfields.hoon`, `hitfields.txt`: 19 pairs of three reached states,
  13 hits, 6 of them on the two-bell SCC): `csi`, `rest`, `dec`, `nmDec`, `agree`, `callees` hold;
  `ana`, `means`, `dir`, `hint` are facts of the code table.  `topDecSh_hit_false` stays as the
  witness; `gateRest8All_false_of_hit` is deleted (`hitscc.txt` still names it).  AS FOUND:
- F11, as found (track I22, 2026-12-04, second session, while deriving the pill-link leaves;
  `tools/hoon/hitscc.hoon`, `hitscc.txt`; Lean: `Glue.topDecSh_hit_false`,
  `Glue.gateRest8All_false_of_hit`).  THE FIELD `top` (`TopDecSh`) OF THE GATE RECORD `GateRest8`,
  hence `hT.env`, IS FALSE AT A REACHED `UnaryRun` PAIR: after ONE `%full` poke of two mutually
  recursive gates (`ev` / `od` on `[5 hc]`), at the SCC member with no `mono.cache` entry (key mug
  1999707134), `+compile-scc-in` HITS (every member has an `nary.cache` entry) and returns a map
  of 2, which is neither `TopLoopSh` (needs a miss) nor `TopOneS` (one entry).  The compiler is
  right; the record lacks the hit case.  The registered corpus does not show it (0 hits of 711 at
  a gate): no case pokes a second member of a compiled SCC.  SECOND PART, READ ONLY: on a MISS
  of a multi-bell SCC with a member holding `%11`, `%12` or `%mean`, `TopLoopSh` asks the old
  model `runLC`, which is `none` there (`Ska/CompRunLC.lean` 225).  CURE (I22, not applied): `top`
  is read only by `nmDec_of_top` to decode `NM`; `maps_of_out` proves that decode from `SccOut`
  in all three cases; replace the field by `∃ m, NM = m.toNoun Straight.toNoun`.
- THE GATE LEAVES AFTER TRACK I22 (same day): 10 stand.  `GateLeaves`: `scc` (the hypothesis of
  the proved gates `sccGate_of_case`, `sccRet_of_case`: `∃ F, SccCase ..` at the state after
  `+scc-of`, `sccCase_run17`), `one` (`sccRet_one` reduces it to `hfin`, the model's finish
  answers, and `hrk`, the member's run keeps `RK`), `inl0` (state fact, keeper `reachInl_of`),
  `agree`, `top` (FALSE: F11), `cls`, `callees`; `TableLeaves`: `ans`, `oneOut`, `loop`.
  `csi`, `rest`, `dec` are DERIVED and gone (`sccOut_of_csi`, `cacheDec_of_out`, `maps_of_out`,
  `csi_hit_at`, `loopGate_out` with `IsMap` of the new caches, `rk_uni`).  For `agree` the pill
  half of the loop case is proved (`loopGate_agree`, given the model fact `henv`), not wired.
  Under `scc`: loop case `ranked`, `fdata` (model), `sweepMay`, `sweepMust`, `doneCall` (pill);
  one-bell case the conditional `SccGate` (K's `OneRunS`).  NOT CHECKED: `scc` asks `I17` of the
  state before `+scc-of`, which at the second kind of pair is a mid state of a `%full` poke.
- THE GATE LEAVES AFTER TRACK N11 (2026-12-04, second session): 10 stand (`GateLeaves`: `csi`,
  `agree`, `rest`, `dec`, `top`, `cls`, `callees`; `TableLeaves`: `ans`, `oneOut`, `loop`).
  `still` is GONE: at a `doneT` bell `tabRun` is the final pass with no sweep, and every reader
  asks `FinalStillT` only at `doneT = false`.  `loop` asks `NestLoopLeaves` at every `LoopRest`
  (`low`, `own`, `henv` and five state or definition facts the theorem could supply) and
  `table_of_leaves` proves the loop gate's conclusion by `sccLoopOut_nest`.  `ans` is NOT
  reducible to "the table has a state" (`tabOf_done`: that is vacuous at a `doneT` bell); open
  there: the compile and the finisher answer.  `henv` (checked by the coordinator against the
  statement): a fact of the MODELS (the table's `env` against the model's loop), not of the
  state; `tabOf_agree` is `henv` at the table's own ring-free configuration.  The author's
  "an entry of `nary.cache` is final" is the keeper of the pill link `agree`, not of `henv`.
  ONE LEMMA blocks both `ans` and `henv`: a ring changes no need and no sure need (`runLCS2`,
  `runShape`); executed side: `TabModelRegCheck` (X7).  THE ORDER, the user's, 2026-12-04:
  PILL LINKS FIRST (`csi`, `rest`, `dec`, `top`, then `agree`, `callees`), the model facts after.
  LAYOUT since `ba7ae234`: the 35 heavy guard and audit files no proof imports are the library
  `checks/` (not a default target; `lake build checks` at every merge).
- THE MODELS AGAINST THE COMPILER WITH RINGS (track X7, 2026-12-04, second session, test only;
  `sccreal.py --reg`, `tabdump.py --reg` through `regport.py`; `Ska/SccLoopHintRegCheck.lean`,
  `TabModelRegCheck`, `SoftAgreeRegCheck`, `CollapseRegCheck`): NO guard fails, no case dropped.
  On `regsmall` plus a sweep of every key (the cases jam, cue, scot, mink, ream are cut; the boot
  is analysed, not compiled): `finOkH` gives the compiler's straight at 257 of 257 `%done`
  compiles (with a placeholder ring 99 differ: the rings are read); the 8 conjuncts of
  `OneCalleeS` (`oneConj`) hold at all 257 (111 one-bell compiles, 48 ringed, 14 ringed with a
  kept hint; X6's 26 witnesses are 12 callees, all inside); the table model agrees at 105 keys
  of 20 cases (40 ringed); `SoftAgree` at 46 keys, 110 compiles.  NOT PORTED: `SndFrameCheck`
  (rows 9, 10: it needs consecutive tables of several pokes on one state).  For the proofs: 106
  direct calls go to a ringed callee (0 on the old corpus), so `table` must take the ring branch
  of `RinAt`; the fragment of `collapseAgree_frag` covers 51 of 105 registered keys (221 of 241
  before): hoon.hoon's arms carry kept hints.  Since this track the guards over `LS` / `FM` fold
  in the pill's order (I21's `cure.patch` applied; I20's seven control guards deleted).
- THE CLASSES, RESTATED (track N10, 2026-12-04, second session; after X5 below and X6's reruns with
  rings, `tools/hoon/regport.py`, `regport.txt`: nothing refuted).  Each change weakens a hypothesis
  of `full17_top`, whose conclusion is unchanged.  `hD.unaryKeeps`: at a key of the code table and
  the set `sccSet st.long.code b` (`UnaryKeeps` takes the sets `S`; the top's instance is `KeyScc`).
  `hT.fin`: the three fields of `SccFinal` (and `SccWrites`, `SccAt`, the fields `scc`) at a key with
  no `nary.cache` entry.  `hA`: `CalleeNeedsAlloc (UnaryRun ArP)`, the poke's own key.
  `hT.softJets`: at the jets noun after a `%fast` poke of the state.  NOT restated: `hQ` (its
  consumers need the environment of `noRingD D` at the bell, `SndFrame` takes only `inl`: it would
  have to read `DOf T`) and `hO` (the consumers have only `RingUniform` of both sides, one side a
  model form).  STILL LARGER than a poke opens: `unaryKeeps` has no `jets-hot = ~` premise; `hA`
  takes the record at every `NM CA need sure sof`.  The text of the rows of 10.2 predates this.
- THE CLASSES OF THE SIX TOP HYPOTHESES (track X5, test only; `tools/hoon/topclass.hoon`,
  `topreg.hoon`, `Glue/TopClassCheck.lean`): NO refutation found, the search was partial.
  Asked at a class larger than the pairs a poke opens: `hD.unaryKeeps` (any set `sc`; run at
  2,750 compiles, 2,305 with a wrong set: all return, the key's straight never differs),
  `hA` (a class of states; run at 761 gates of constructed states: all return), `hO` (every
  pair of straights; read only), `hT.softJets` and `hQ` (model only; not attempted).  `hT.fin`
  was not read.  The scripts of the CHECKED rows were NOT rerun on the registered corpus.
- F9, REPAIRED (found and repaired by track N7; `tools/hoon/gatesccs.py`, `gatesccs.txt`).
  THE TOP HYPOTHESIS `hG` WAS FALSE AS STATED.  State: the start core poked once with
  `[%full 0 fc]` (the first case of `plantcache.hoon`), then the cache emptied; 2 code keys,
  `jets-hot = ~`.  It satisfies `PGood6` .. `PGood9` (`good6_cacheEmpty`,
  `Glue/UnaryGate8.lean`: no clause gives a key an `sccs.cache` entry), and the gate at the
  root returns one `sccs.cache` entry where there was none, so the record's `rest` (the map is
  the state's) and `csi` cannot both hold.  After nine pokes with `sccs` / `nary` / `sure`
  emptied 7 of 12 gates change the map.  Two writers inside the gate: `+scc-of` in `+inlined`
  and in `+callee-compiled`.  At the 95 gates the pokes of four corpora (the registered one
  included) really run, the key has its entry and the map is unchanged at all 190 exits.
  Repair: `GateRest8All fl Cls W` asks the record at the pairs of `W`; the top takes
  `W := UnaryRun ArP`.  `UnaryReturnsOn` (`Glue/Answers17.lean`) had been derived from the
  false part and is now asked at `UnaryRun` too.  Every theorem that took the old `hG` was
  true and vacuous in that hypothesis.
- F8, REPAIRED IN THE STATEMENT (found by track X4, repaired by track K33; `tools/hoon/regone.py --loops`, `regone.txt`, `regloopcls.txt`).  INSIDE THE STATEMENT OF
  `hG` (and of `hA`, `hT` through it): both loop disjuncts of `CalleeHSDSw` (the field `table`
  of `GateRest8` / `GateRestH`) ask NO `call.cole` entry at every direct call of every member's
  `%done` nomm: `MemCallOk` (`Compiler/CompSccOfHeightS.lean`, in `SccLoopDataSDSw`), and
  `CallOkTN` and the old `SoftCallOk` through `MemRunS` (in `SccLoopDataDSSw`).  False at 781 of
  2,682 calls, 227 of 545 `%done` compiles, 111 of the 206 swept SCCs of `regcorpus`; smallest
  input `(add s)` (the ringed `$` of `add` calls itself).  It does NOT refute `hG` as read by
  X4 (`D` is existential and `callees` forces only one-bell misses into it; whether a key's
  miss can be a loop bell was not measured).  It makes the loop half UNPROVABLE at those SCCs,
  and since `OneCallOk` asks `D c` at every callee, only 288 of the 480 one-bell compiles and
  50 of the 206 swept SCCs stay within what the existing records can state (upper bounds).
  Cure: the ring form (`RinAt`, `CallOkTNG`) in `MemCallOk` and `MemRunS`, or the loop
  disjuncts replaced by the loop gate's records (`LoopHyp`, track I).  The audit (X4 3.2: 55
  definitions with a "no ring" clause, a verdict each) found no other such clause in the
  statement closure of the seven hypotheses.
  K33, executed first (`regone.py --members` / `--loopcls`): at the 545 `%done` compiles of
  members of the 206 swept SCCs the ring clause was the SMALLEST of three false clauses:
  `DirOk` is false at 323 compiles (a `%11` with a cell tag at 322, `%mean` at 58), a ringed
  callee is at 227, a soft call at 134; the old `SoftChainOk` shape holds at every member of 0
  SCCs; each old disjunct held at 47 of 206 SCCs (53 with the ring clause cured in place).
  So the two loop disjuncts were REPLACED: the loop half of `CalleeHDS` (and `CalleeHSDS`,
  `CalleeHSDSw`: one definition now) is `CCBelowD .. (ht b) → SccLoopGate ..`, the conclusion
  of the loop gate (`SccLoopOut`) at every `LoopRest` of `RKD .. Pf`.  The hypothesis is
  WEAKER; the old loop data still give it (`calleeHSDSw_of_data`).  Rerun: swept SCCs outside
  by their own calls 111 → 0; SCCs inside with everything below 50 → 154 of 206; one-bell
  compiles inside 288 → 394 of 480.  The conjuncts of `SccLoopOut` themselves were not
  executed by K33 (`gatefields.py` covers `csi`, `agree`, `dec`).  `SccLoopOut` at
  `RKD .. Pf` follows from `LoopSide`, `SweepLeftT`, `MemDoneCallS2` and `henv`
  (`Glue.sccLoopOut_of_soft2T`); `LoopOwn` / `LoopHyp` are still stated at `RNest`.
- COVERAGE ON REAL CODE (track X4, `regone.py`): of the 480 one-bell compiles of `regcorpus`,
  32 have no direct call (`oneRunS_of_noCall`), 426 are in the first disjunct of `OneStat`
  (190 with a ringed direct callee; every executable conjunct holds at all 1,535 calls), the
  soft class covers 0, and 22 are outside: 15 a soft call beside another direct call in one
  nomm (`jam` 5, `scot` 4, `ream` 6; made case `u7`), 4 a `%mean` with no constant (all in
  `ream`; made `u4`), 3 F7.  Of the 32 soft calls of the 18 soft one-bell compiles 7 are tail
  calls.  The count "33 of 33" (track K32) is on `sccreal.py`, which registers nothing.
  `OneStat`, `SoftChainOk2`, `LoopHyp`, `MemDoneCallS2` are in neither the statement nor the
  proof closure of `full17_top`: they stand beside `hG`, not under it.
  AFTER TRACKS K34 AND K35 (2026-12-04 evening): `regone.py` gives 461 of 480 inside, 19
  outside (the 3 of reason F7 are inside).  On the run side the soft chain takes `sof : Bool`
  and `SoftCallOk` no longer asks `env.sof .. = true` (K34: 468 of 480 by the run-side
  count); `softForm` is not yet widened on the SCC side.  Shapes (K34, `regsoft.py`): every
  direct call of the 480 compiles is `[%2 [%0 1] [%1 f] ..]`; 22 compiles have a soft event (18 a
  soft call, 4 a `%mean` with no constant); of the 32 soft calls 25 are under `%next`, 7 under
  `%done`, 5 to a ringed callee.  Left: `%4` and `%6` at a soft map, `%mean` with no constant.
- NO REWRITE OF `nary.cache` / `sure.cache` (track K35, `tools/hoon/regwrites.py`, executed
  only): on `regcorpus` 711 runs of `+compile-scc-in` (671 nested with a bell in progress),
  1,050 writes of `nary.cache` to 1,050 distinct keys; `sure.cache` 2,818 writes, 177 of
  another value, all at `%must` inside the key's own loop, 0 after that loop returned; every
  read of an outside callee is the entry at that return.  `henv` (K33 3.2) is still a named
  hypothesis: the author confirmed on 2026-12-04 that the entries are final ("yeah, it should be
  final"); `regwrites.py` is the executed side (no rewrite).  It may be built on.
- THE LOOP GATE FROM LEAVES (track K35): `LoopOwn` / `LoopHyp` are at a rest predicate (any
  bells in progress), `Glue.cCBelowD_rNest` takes `NestLoopLeaves` (`own`, `low`, `envEq`,
  `ring`, `henv`) and `NestCalleeLeaves` and nothing circular (K32's `hgate` is gone).  NOT
  connected to `TableLeaves.loop` (`Glue/GateTableLeaves.lean`); still leaves: `KindLeafAt` of
  the one-bell compiles, `ranked`, `fdata`, `doneCall`.
- THE EXECUTED GUARDS OVER LIST SETS (track I20).  A guard that evaluates a model over `LS`
  (list sets: `put` conses, `uni` appends) folds a set in the order of the model's insertions,
  the pill and the theorems (`CSet`) fold the canonical treap in pre-order (`+rep:in`).
  `+inter1-to-inter2` folds the looks with a step that does NOT commute (looks `{2, 4}`:
  `[[%both this none] none]` in the order `2, 4`, `[[this none] none]` in the order `4, 2`), so
  `colOk` over `LS` tested another function than `lazeReal`: the pair differs from the
  compiler's at 16 of 772 sweep compiles over `LS` (1 in `ring`, 15 in `meet`) and at 0 over
  `TSet` (`Compiler/CompSetTreap.lean`, the computable treap set; `ts_toList_cs`).  The model is
  the compiler's.  `runOk` / `colOk` are now guarded at `TSet`.  NOT examined: 90 other guard
  files that run models over `LS` / `FM`; a "CHECKED" of section 10.2 that rests on one of
  them is a check of the model in another fold order until that file is examined.


`hC : CompLeaves16 Ar (refS D) D FM FN I17 (Rd17 Ar)`:
- THE GUARDS IN THE PILL'S FOLD ORDER (track I21, `tools/gen/guardorder.py`, `guardorder.txt`).
  Of the 141 guard files 114 (1,046 guards) reach a fold whose step does not commute, 27 (1,074
  guards) do not.  FIVE fold sites are order-sensitive: `sureOfS` (`+inter1-to-inter2`),
  `sureRequireLook` (`+sure-require-look`: looks `{2, 4}` take one register in the pill's order
  `4, 2`, two in the order `2, 4`), `sectThread` (`+sect`: register numbers and the order of the
  join's parameters), `mapBlocks` (the map path of `+to-straight`), and the optimizer's lists
  `revCfg` / `readersOf` (consumers read as sets, not proved blind).  MEASURED ON A SCRATCH COPY,
  NOT COMMITTED: with `LS`, `FM`, `RL`, `TL` folding in the pill's order every guard of 113
  files passes (K31's `SccLoopHintCheck`, N7's `GateTabCheck` included); the only failures are
  the 7 control guards of `SccLoopShapeRingCheck.lean` that state the old order.  So NO guard
  fails in the pill's order, and the COMMITTED guards still run in the insertion order.  Cure
  not applied: `scratch-2026-12-04/track-i21/cure.patch` (9 lines in `Ska/CompCall.lean`, on
  `Compiler/CompSetTreapKeys.lean`, which is committed; check files get slower, `CompGenCheckB`
  over 15 minutes).  NOT re-evaluated: the 4 optimizer check files over `LM` (59 guards; the
  same change breaks four kernel-evaluated witnesses of `Ska/OptAliasWitness.lean`).  The
  bridge from `TSet` to the theorems' `CSet` is open (`SetHom`, `ts_hom`, `sureOfS_hom`,
  `ts_treap_cs` proved; about 30 commutation lemmas of `Ska/RunShape.lean` missing).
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
  **F3 REPAIRED but for the deferred `%mean` (I8, 2026-12-01).**  `runLCS2` (`Ska/SccLoopSoft2.lean`)
  has the hint cases of `+run` (`%11` static and dynamic, `%12`, the constant `%mean`), written by
  `tools/gen/runlch.py` from the ONE text of `runLCH` / `runLCHR` at `mono` `|` (steps of `CM` lifted,
  `+kerf` as `kerfS`), so `softR` and `refS` answer at a hinted member; `refR` stays K's hint-free ring
  model (`none` at a hint), so `refS` is `softR` there (`SoftAt` by its first disjunct).  CHECKED on
  the compiler, the whole straight: `PessData.fast.map pesOk = [0, 0]` on the nomm as dumped
  (`fast-r4-9`, `fast-r5-57`: `%fast`), `w15` of the extra cases (`~>(%xx ..)`), and the 21 `%done`
  compiles of `sccreal.py --hint` (`Ska/SccLoopHintCheck.lean`, `+sound` as `soundFar` on the dumped
  code table): `%spot` under `!:` (one loop with a soft call under 8 `%spot`s, a two-member SCC),
  `~|  %boom` (dynamic `%mean`), `~_` of a constant trap (`%hcp` / `%hce`), a scry (`%12`), one-bell SCCs with no self call (`ho1`): 20 agree.
  The one that does not is the member of `hm3`, the DEFERRED `%mean`: the model is `none`.  PROVED
  with the cases: `runLCS2_ssim` (hence `ringsS`, `softR_rings`), `kcs_runLCS2`, `runLCS2_congr` /
  `finishLFCS2_congr` (now under `EnvOn`: the purity at the traps of the constant `%mean`s),
  `dFix_DOf` (the field `FinTabOK.fix` asks `EnvOn` and that those traps are reached).  NEW LEAF
  `SoftLeaves.hinted`: the contract of the n-ary code of a hinted nomm (no class has it); `contract`
  and `pess` are asked at hint-free nomms.  NOT done: K's soft run link `CompRunAtXTS (runLCS2 ..)` at
  a hint case (K's hint links `partH_*` are against `runLCHR env snd true`: they need `mono` as a
  parameter first, then the lift into the soft shape), and the deferred `%mean` (a `SoftCall` of kind
  `%mean` with `aux`, the `%mean` branch of `+soft-emit`, `%hmp` / `%hme`).
  **THE DEFERRED `%mean` IS IN THE MODEL (I9, 2026-12-01): F3 is repaired.**  `SoftCall` has `aux`
  (`[epil body]` of a `%mean`; `SoftCall.toNoun` / `auxNoun` encode it, `comp_soft_new` is proved for
  any `aux`), `softNew` takes it, and the case `%mean` of `runLCS2` (written by `tools/gen/runlch.py`,
  `MEAN_SOFT`) is lines 4312 to 4352: the need of the trap's arm from `env.need` (`+callee-need`;
  `[%none ~]` with a constant), `+need-ord-alloc-regs`, `%hmp` / `%hme` with the registers (`%hcp` /
  `%hce` with a constant), and where `+sound` of the trap formula at that need fails `softNew` of kind
  2 with `aux` then `softBond`.  `softEmit` has the `%mean` branch (`softEmitMean`, lines 5411 to
  5431: `join`, `fail` with `%hdp %mean`, the prologue's block rewired, the flag path, the epilogue
  split by `%brz` into its own block and the `%hde %mean` one).  CHECKED on the compiler:
  `finOkH sndT = 0` at ALL 47 `%done` compiles of `sccreal.py --hint` (was `2` at index 16), with 5
  more deferred `%mean` cases (`hm4` to `hm8`); the members of `hm7` / `hm8` (the trap takes apart
  the product of a call) leave a `%mean` entry that makes a try, so the branch itself is compared
  (`meanSoft`), and `MeanTN` FAILS there (it holds at `hm3` to `hm6`).
  I10 (2026-12-01): the PILL LINK of `softEmitMean` is `tm_mean`
  (`Compiler/CompSccLoopSoftTryMean.lean`, one lemma per push of the chain `tpYY`); `ta_and`,
  `SeOk`, `seTry_gate` admit kind 2 and `MeanTN` is removed everywhere.  The text of I9:
  PROVED with the case: `runLCS2_ssim` (`softNew_mean_ssim`, `softEmitMean_sim`,
  `softEmit_sim` at any `rin` of a `%mean` entry; hence `ringsS`, `softR_rings`), `kcs_runLCS2`
  (`KeptRun.mean`), `runLCS2_congr` / `finishLFCS2_congr` (`EnvOn` has a third clause: the need at
  `Comp.trapBells`), `dFix_DOf` (`FinTabOK.fix` asks the traps reached and `EnvOn`).  NOT proved: the
  PILL LINK of `softEmitMean`.  The run invariant is now `SoftKR` OR kind 2 (`SoftOkS2`), and the
  gate `finish` (`FinGateS2`, `finGateS2`) is proved under `MeanTN`: every `%mean` entry the pass
  leaves asks only `%none` / `%this`, so `+soft-emit` returns before its `%mean` branch; `MeanTN` is
  a conjunct of `MemDoneCallS2`.
  **`GateRest8All.table` REPAIRED IN THE STATEMENT (I9).**  Settled on the compiler
  (`tools/hoon/onecall.hoon`, `onecall.txt`): the table was false also at a one-bell callee with no
  self call whose nomm holds a DIRECT CALL and no hint (4 witnesses: the miss callee `(cl n)` of the
  keys `(cn 31)`, `[4 (cn 32)]`, `[(cn 33) [0 1]]`, `[11 %bout (cn 34)]`).  The first disjunct of
  `CalleeHDS`, `CalleeHSDS`, `CalleeHSDSw` is now `OneCalleeA ∨ OneCalleeS`; `OneCalleeS`
  (`Compiler/CompSccOfSoft.lean`) is the callee at the soft final pass `finishLFCS2` (what
  `+compile-scc-in` on such an SCC is: the final pass alone) with its pill link `link` as an OPEN
  conjunct; `calleeCompiled_stepHDS` uses it, `unaryOut_of_rest`, `cuG_run`, `unaryCache_of_gate8`
  are unchanged.  The text of I8 follows.
  SAME FAMILY, NOT REPAIRED (a question of the glue track, read and tested by I8): the PLAIN n-ary
  run `runLC` (and `runLCM`, `runLCMR`) still has no hint case; the in-place change is in the soft
  run only.  `Compiler.OneCalleeA` (`CompSccOfOneAny.lean`), the only disjunct of `CalleeHSDSw` at a
  callee alone in its SCC with no self call (the other asks a non-singleton SCC or `CalleeIn CALLS n
  n`), asks `SixOk nm` (false at any hint AND at any direct call) and `CompOne` (`runLC` and
  `finishLFC` answer).  So `GateRest8All.table` (`Glue/UnaryGate8.lean`) is false at such a callee in
  `D` whose `+inlined` nomm holds a hint.  Witness on the compiler: the first compile of `ho1`
  (`sccreal.py --hint`, index 19 of `Ska/SccLoopHintCheck.lean`): one bell, no self call, no soft
  call, 15 `%spot`s; the compiler compiles it, the soft model gives its straight, `runLCHR env snd
  false` answers, `runLC` is `none`.  The text of I7 follows.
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

FINDING F3 (track I7, 2026-12-01).  Every n-ary reference is `none` at a member whose `+inlined`
nomm holds a hint, and the compiler compiles such a member.  The reason is that `refR` runs
`runLCMR env false` and `softR` runs `runLCS2`, and neither run has a hint case.

- Input: case `fast-r4-9` of `FASTCK` in `tools/hoon/sccreal.py` (`sccreal.py OUT --pess-fast`,
  then `RUNHOON_LIB=OUT/lib.hoon runhoon.sh OUT/ck.hoon 600`).  It is a gate `p` as `~/  %p` in a
  `~%  %rt  ~  ~` core, poked through a formula that holds the core's construction.  The member's
  nomm holds the `%fast` hint 10 times, because `+inlined` puts the sibling arm in.
- Lean guards: `PessData.fast.map pesOk = [2, 2]` in `Ska/SccLoopPessCheck.lean` (the model is
  `none`), and `[0, 0]` on the nomm without the hints (`dropHints`).
- Hypotheses of `full17_inst` it refutes: rows 17 and 18 together (the pill writes an entry, and
  the model at `inlP` is `none`).  By the same argument, and not run separately: row 16, and rows
  14 and 23 together.  Row 7 is suspected for the same reason, through another model (`runLC`).
- Hypotheses it empties: row 20 has a false premise at such a bell.
- Pessimization and rings are incidental.  Any hint in the nomm of an n-ary member does it.
- Repair, in progress by another agent: the hint cases of `runLCHR` added in place to `runLCS2`
  and `runLCMR env false`.  The guard to turn green is `PessData.fast.map pesOk = [0, 0]`
  without `dropHints`.

AFTER I9 (2026-12-01) NOTHING in the table is known false: F3 is repaired in the model (hints by
I8, the deferred `%mean` by I9) and `GateRest8All.table` in the statement (`OneCalleeS`).  What the
two repairs left OPEN: the pill link of `softEmitMean` (PROVED by I10: `tm_mean`; `MeanTN`, which
failed at the members of `hm7` and `hm8`, is no longer a premise of any gate) and
`OneCalleeS.link` (a theorem since I10, `calleeCompiled_oneS`, from `OneRunS`: the gate `+inlined`
and K's run link at the callee's nomm).  The older findings (the soft members, the
pessimized final pass, ring with soft call, the unsatisfiable `UnaryEnvIsR`, the leaves asked at
every `PGood6` state) are repaired in the statements.

### 10.4 What is no longer a hypothesis, and the notes kept for other tracks

Derived since G7 (2026-12-01), each a theorem inside `gap17` or `full17_inst`.
- "The root bell has a whole-subject form" (was the record `HaltLeaves16`, field `root`):
  `rootAnswers17`.
- "The compile step returns where the reference answers" (was `CompLeaves16.answers` and
  `FinTabOK.answers`): `answers17_refS`.  Both reduce through `unaryReturnsOn_run` to rows 12
  and 13, and the second also to row 20.  `sixNextReturns` and `sccOfP_total` are proved.
- "The flags of the code table are loobs" (was `hFl`): `flagsLoob_good`, from `PGood4.flags`
  and P's `flagSol_uniq`.
- The poke side is asked at `route17`.  It was `PokeParts17 ArP`, whose `spRest` is existential
  over a route.
- `softStable` where nothing pessimizes: `softR_poke_moves`, from row 10.
- The poke leaf `hSp` (rows 1 and 2; P17, 2026-12-01): `spLeavesReach17`
  (`Glue/PokeLeaf17.lean`), no hypothesis.  It is still an ARGUMENT of `full17_inst` (the file
  `Glue/Instance17.lean` was not P's to edit): `full17_inst T F spLeavesReach17` type-checks,
  and the coordinator drops `hSp` from the statement.  Two statements changed on the way:
  `JetLinkAt` is asked at the bells with a tidy code requirement (`Compiler/PokeLinkRest.lean`),
  and `RegsOK` asks non-empty lists of atoms in `root` and `batt`
  (`Compiler/PokeLinkJetsP.lean`).

Derived earlier, and still so: the route (`route17`), `PokeLeaves17`, every reached core a
`PGood9` state's (`reach9_of`), the pill's `%full` and `%fast` and `%dire` are the model's
(`pokeFull_of`, `pokeModel_of_fast`, `pokeDire_of`), `DireGood6`, `UnaryAtR` (`unaryAtS_of`),
`UnaryEnvIsR` (`unaryEnvIsR_DOf`), the leaf `scc` (`scc_DOf`, from rows 17 to 19), `DFix`
(`dFix_DOf`), `PokeStateR` (`pokeStateS`), `RingBlindD` and `StableDR` at `DOf T`, the ring
leaves (`ringLeaves`), the bake leaf (`pokeBakeOK`, `BakeDrops`), `CgHalts` (`kruskalBT`,
`regFastRet`, `idxSets`), the format leaves (`formatLeaves13`), and `CueLink`
(`Assembly.cueLink`).

(a) FOR TRACK P AND THE SCC OWNER, rows 4 and 6: what the SCC files must export.  The two
clauses of `RestKeys` are one rest predicate, `KeysR code` at the rest of the returned cache
(`restKeys_iff`).  The state's cache has it (`keysR_of_good`), and the only two writes of these
maps keep it (`keysR_put_sure`, `keysR_put_inl`).  (i) The rest predicate `R` of `QK`,
`CalleeCompiledP`, `SccLoopAt` is `RK SC0 inl` everywhere, and the member gates ask `R` to be
blind to `sure.cache` (`hRR` of `memGate_done_real`, `mem_done_step` in
`Compiler/CompSccLoopMemStep.lean`, and the same hypothesis in `CompSccLoopSweepStep`,
`CompSccLoopSoftMemDone{,2}`, `CompSccLoopStrGen`).  Weaken `hRR` to "kept by a put into
`sure.cache` at a member of `S`".  (ii) Carry `RK SC0 inl ∧ KeysR code` through
`calleeCompiled_one`, `calleeCompiled_oneK`, `calleeCompiled_scc[A]` and out of
`cu_gate_dir_sccDS`, `cu_gate_hint_sccDS`.  (iii) The field `rest` of `GateRest8` / `GateRestH`
then reads `RK .. ∧ KeysR code`.  Both rows then go by `restKeys_iff`.

(b) FOR TRACK P, row 1: the cores of `+bake-graph`, by Hoon path, read off the Nock (P14; the header of
`tools/gen/bakecut.py` has the whole map, part by part).  With `P` = `s8/bake-graph/$`: `P/^0` is `pick`
(`P/^0/$/^0` the gate of its `rep:in`), `P/^1` is `idc`, `P/^2` the worklist `|-`; `P/^2/$/^0` is the trap
of the print (`sell !>`: it quotes types, more than 10^6 cells, never run), `P/^2/$/^1` the gate `res`,
`P/^2/$/^2` the MOLD `[=nomm calls=(set bell) seek=cape]` in the bunt of the final gate's sample (built,
never slammed), `P/^2/$/^3` the gate of the final `rep:by`, `P/^2/$/^4` the gate of the `roll` over the
sites.  The gate of the `roll` over the touched callees has NO row in the arm table (the generator finds
it by shape: `bgTouchGB`), nor has the gate of the meet inside it (`bgMeetGB`).  `frozen` is `|` and the
`fold` of `+know` is `&` in this pill.  `cited.json` is rewritten by `axischeck.py` at every regen, so the
paths are cited by the generator and by `Compiler/BakeCut.lean` (`armlean.py` reads both), not by hand.
Linked: `pick`, `+norm-sock`, `+uni-sock`, `res`, the sites `roll` (`Compiler/BakeLink.lean`); since P15
the touched gate and its roll, `new-bells`, `prev`, `out.st`, `touched` (`Compiler/BakeTouch.lean`), and
`+know` case by case but for `%10` (`Compiler/BakeKnow.lean`; the model differs from the Hoon at `%10` with
axis 0, `knowGo_ten_zero`; on no nomm of the compiler, `NoAx0`).  Since P16 everything is linked: the `%10`
case (`kw_n10`), the step (`bg_step`), the loop (`bg_work`, `bg_work_ends`: an induction on the pill's
evaluation, `Hoon/TailCall.lean`), the final pass (`bg_finGate`, `bg_end`), the gate (`bg_gate`), the call
(`bakeLinkAt_of`).  New parts of the cut: `kwN10Mole`, `bgFgTurnGB`, and the molds `map` (`s15/map`), `tree`
(`s16/tree`), `pair` (`s16/pair`).  Left of row 1: `JetLinkAt` (the gate `jetted`) and `SrEndAt`.

(c) FOR TRACK H, rows 3 and 5: `OptTotalRing` is `RingUniform s → RingUniform s' → RingSameN s s'
→ OptTotal s' → OptTotal s`.  `+optimize` is proved total only on raw ring-free forms.  The
compile gives the key's straight with rings, and ties the `nary` entries it adds to the reference
only by `SameO`, which does not carry totality.  The `mono` half of `unaryKeeps` cannot be
dropped: the gate's record needs `PGood6`, which at a `UnaryRun` state comes from `reach9_of`,
which uses `unaryKeeps`.

(d) FOR TRACK P, row 15: `MeanCalls` as a clause of `PGood4` (track G7 did not edit the poke
files).  The statement is in `Glue/Instance17.lean`:
`MeanCalls T := ∀ b e, FinMap.get T b = some e → ∀ c ∈ Comp.meanBells e.nomm, FinMap.get e.calls c = some ()`.
It is the twin of `InfoCalls` (`Compiler/PokeLinkFlags.lean`) with `Comp.meanBells`
(`Ska/CompHintCls.lean`: the traps of the `%mean`s whose constant is known) in place of
`nommInfos`.  What is needed, in order:
1. Move the definition beside `InfoCalls`, and add the field `means : MeanCalls st.long.code` to
   `PGood4` (`Compiler/PokeLinkGood4.lean`) beside `info`.  `good4_empty` and `good4_long` take it
   as they take `info`.
2. The keep lemma of the walk: generalize `knowGo_infos` (`Compiler/PokeLinkKeep.lean`) so that
   its second conjunct is over `c ∈ nommInfos r.1.1 ∨ c ∈ Comp.meanBells r.1.1`.  Only the
   `%mean` case is new, and it is direct: `knowGo` (`Ska/Know.lean`, the case `Nomm.mean`)
   resolves the trap as `res b kk = some v`, writes `v` into the nomm, and pushes the site
   `(b, kk)`.  So the trap of the new nomm is `res` of a site of the list.  `know_infos` follows.
3. `bakeGraph_meanCalls : bakeGraph E n = some bg → MeanCalls bg.1`, word for word as
   `bakeGraph_infoCalls` (through `finalFold_calls`, `mapM_mem_of`, `Treap.has_silt`).
4. `meanCalls_addCode`, as `infoCalls_addCode`, and one more conjunct in the `%full` step of
   `PokeLinkGood4.lean` (the lemma that returns `InfoCalls (addCode ..) ∧ FlagSol ..`).
5. Then track G deletes the field `FinTabOK.means`: `unaryEnvIsR_DOf` reads
   `hg.good5.good4.means` at the `PGood6` state it already has.
On the compiler the clause holds because `+fol-loop` analyses the trap of a `%mean` as a direct
call (`desk/lib/nock-compilation.hoon` 2714 to 2724), and `tools/hoon/meancalls.hoon` finds no
trap missing.

## 10a. THE HYPOTHESES OF `gap16`, one open leaf each (sixteenth pass, superseded by 10)

Since G7 (2026-12-01) `gap16` takes `hA : AnswersOn Ar (refR D) (Rd14 Ar)` (it was the field
`CompLeaves16.answers`) and `hH : RootAnswersOnR Ar libP (refR D) I14` (it was the one field of the
record `HaltLeaves16`, which is gone).  The statements are unchanged.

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
eliminates `Reach`.  DONE since (track N, 2026-12-01): the lemma-side reach relations
(`ReachI`, `PokeReach`) and the poke leaves speak of the issued pokes only (`%full`, `%fast`,
the interpreter's `%dire`), and the leaves that served only the other pokes (`JetsSettle9`,
`JetsAtom9`, `NonJets9`, the `%jets` half of `PokeDireJets`) are no longer hypotheses of
`full17`.  Section 10 lists what is.
