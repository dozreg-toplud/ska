import lemmas.Compiler.CompSccLoopSoftEmitAll
import lemmas.Compiler.CompSccSixBake
import lemmas.Compiler.TreapList
import lemmas.Compiler.CompCoerceSoft
import lemmas.Compiler.CompStraightRunIn

/-! # The gate `finish` with soft calls (README Gaps 21.17)

The final pass of `+compile-scc-in` with soft calls (`finishLFCS`, `Ska/SccLoopSoftFin.lean`)
after the run and `+need-ord-alloc-regs` is `finTailS`: `+coerce-lazy` reading `soft.gen`
(`coerceLazyLS`), `+soft-done` (`softDone`), the baked immediates, `+to-straight`.

* `KCS I`: a step of `CMS` keeps the invariant `I` of the state; `KeptI I`: `I` is kept by the steps of
  `+coerce-lazy` (`liftS` of a `KC` step, `+soft-ask`), `keptI_cond` (`cond` is `c`, `CondIs`);
  `kcs_coerceLazyLS` at any `KeptI`; `kc_softEmitT`, `kc_softDone`;
* `finTailS E`, `finishLFCS_tail` (`E` the per-entry model of `+soft-emit`);
* `sd_trapP`, **`sd_treeS`**: `+soft-done` on the noun of a soft map is `softDone E TreapMap.tap`
  (both `drop` flags) where the pill's `+soft-emit` is `E` on each entry;
* **`fin_gate_ts_BS`**: track A's `fin_gate_ts_B` with soft calls: the `+coerce-lazy` link
  with soft calls is the hypothesis `hcz` (its shape is the one of the soft
  `comp_coerce_lazy_all`), `+soft-emit` is `E` on the entries after it (`hE`);
* `fin_gate_finishLFCS_B`: the same after the run of `runLCS`. -/

namespace Formalization

namespace SkaModel
namespace Comp

open Nock Lazy

set_option linter.unusedSectionVars false

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A step of `CMS` keeps the invariant `I`** of the state: from a state in `I`, every state it
returns is in `I`.  `cond` kept is `I := CondIs c` at every `c`; every soft entry meeting `P` is
`I := SoftAll P` (`CompSccLoopSoftOk.lean`). -/
structure KCS (I : GenSf Map → Prop) {α : Type} (m : CMS Map α) : Prop where
  keep : ∀ s x s', m s = some (x, s') → I s → I s'

namespace KCS

variable {I : GenSf Map → Prop}

theorem pure' {α : Type} (a : α) : KCS I (pure a : CMS Map α) := by
  constructor; intro s x s' h hI; cases h; exact hI

theorem none' {α : Type} : KCS I (fun _ => Option.none : CMS Map α) := by
  constructor; intro s x s' h; cases h

theorem get' : KCS I (get : CMS Map (GenSf Map)) := by
  constructor; intro s x s' h hI; cases h; exact hI

theorem bind' {α β : Type} {m : CMS Map α} {f : α → CMS Map β} (hm : KCS I m) (hf : ∀ a, KCS I (f a)) :
    KCS I (m >>= f) := by
  constructor
  intro s x s' h hI
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact (hf a).keep s1 x s' h2 (hm.keep s a s1 h1 hI)

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CMS Map α} (ha : KCS I a) (hb : KCS I b) :
    KCS I (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- `head:(~(got by soft.gen) o)` reads the state (track L1). -/
theorem softHead' (o : Nat) : KCS I (softHead o : CMS Map Nat) := by
  constructor
  intro s x s' h hI
  obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp h
  cases e; exact hI

theorem withSoft' {α : Type} {k : (Nat → Bool) → CMS Map α} (hk : ∀ f, KCS I (k f)) : KCS I (withSoft k) := by
  constructor
  intro s x s' h
  exact (hk s.isSoft).keep s x s' h

end KCS

/-- **An invariant that the steps of `+coerce-lazy` keep**: a `liftS` of a step of `CM` that keeps
`cond`, and `+soft-ask`. -/
structure KeptI (I : GenSf Map → Prop) : Prop where
  lift : ∀ {α : Type} {m : CM Map α}, KC m → KCS I (liftS m)
  ask : ∀ o src ned, KCS I (softAsk o src ned : CMS Map Unit)

/-- `cond` is `c`. -/
def CondIs (c : Map (Nat × List Nat)) (s : GenSf Map) : Prop := s.g.cond = c

/-- **`cond` is kept**: `CondIs c` is a `KeptI`. -/
theorem keptI_cond (c : Map (Nat × List Nat)) : KeptI (CondIs c) where
  lift := fun {_ _} hm => by
    constructor
    intro s x s' h hI
    unfold liftS at h
    obtain ⟨⟨a, g1⟩, h1, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact (hm.keep s.g a g1 h1).trans hI
  ask := fun o src ned => by
    constructor
    intro s x s' h hI
    unfold softAsk at h
    split at h
    · cases h; exact hI
    · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp h
      cases e; exact hI

theorem kcs_sureNoneS {I : GenSf Map → Prop} (hI : KeptI I) (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) :
    KCS I (sureNoneS o up tgt : CMS Map Unit) := by
  unfold sureNoneS
  refine KCS.ite' _ (KCS.pure' _) ?_
  split
  · exact hI.lift KC.crash
  · exact KCS.withSoft' fun _ => KCS.ite' _ (hI.ask _ _ _)
      (hI.lift (KC.bind' (kc_kernLoop _ _ _) fun _ => KC.addOps' _ _))

theorem kcs_sureLoopS {I : GenSf Map → Prop} (hI : KeptI I) (o : Nat) :
    ∀ (up : Option (Nat × Nat)) (ned tgt : Need), KCS I (sureLoopS o up ned tgt : CMS Map Unit)
  | up, Need.none, _ => by
    unfold sureLoopS
    exact kcs_sureNoneS hI o up _
  | _, Need.this _, _ => by
    unfold sureLoopS
    exact KCS.withSoft' fun _ => KCS.ite' _ (hI.ask _ _ _)
      (hI.lift (KC.bind' (kc_kernLoop _ _ _) fun _ => KC.addOps' _ _))
  | up, Need.pair p q, tgt => by
    unfold sureLoopS
    cases tgt
    · exact KCS.bind' (kcs_sureLoopS hI o _ p _) fun _ => kcs_sureLoopS hI o _ q _
    · exact kcs_sureNoneS hI o up _
    · exact kcs_sureNoneS hI o up _
    · exact KCS.pure' _
  | _, Need.both _ h t, tgt => by
    unfold sureLoopS
    cases tgt
    · exact KCS.bind' (kcs_sureLoopS hI o _ h _) fun _ => kcs_sureLoopS hI o _ t _
    · exact KCS.ite' _ (hI.lift KC.crash) (KCS.bind' (hI.lift (KC.addOps' _ _)) fun _ =>
        KCS.bind' (kcs_sureLoopS hI o _ h _) fun _ => kcs_sureLoopS hI o _ t _)
    · exact KCS.ite' _ (hI.lift KC.crash) (hI.lift (KC.addOps' _ _))
    · exact KCS.pure' _

theorem kcs_coerceLazyS {I : GenSf Map → Prop} (hI : KeptI I) (ned : Need) (o : Nat) (laz : Sure S)
    (less : Cape) : KCS I (coerceLazyS ned o laz less : CMS Map Unit) := by
  unfold coerceLazyS
  exact KCS.bind' (hI.lift (KC.lift' _)) fun _ =>
    KCS.bind' (hI.lift (kc_sureRequireLook _)) fun _ => kcs_sureLoopS hI _ _ _ _

mutual
theorem kcs_coerceLazyLS {I : GenSf Map → Prop} (hI : KeptI I) (ned : Need) (less : Cape) :
    ∀ (o : Nat) (l : Lazy S), KCS I (coerceLazyLS ned less o l : CMS Map Unit)
  | o, mk s f b => by
    unfold coerceLazyLS
    exact KCS.bind' (kcs_coerceLazyS hI _ _ _ _) fun _ => KCS.ite' _ (KCS.pure' _)
      (KCS.bind' (kcs_coerceBondsS hI ned less b) fun _ => kcs_coerceForksS hI ned less f)

theorem kcs_coerceBondsS {I : GenSf Map → Prop} (hI : KeptI I) (ned : Need) (less : Cape) :
    ∀ (l : List (Nat × Lazy S)), KCS I (coerceBondsS ned less l : CMS Map Unit)
  | [] => by unfold coerceBondsS; exact KCS.pure' _
  | (o, l) :: rest => by
    unfold coerceBondsS
    exact KCS.bind' (kcs_coerceLazyLS hI ned less o l) fun _ => kcs_coerceBondsS hI ned less rest

theorem kcs_coerceForksS {I : GenSf Map → Prop} (hI : KeptI I) (ned : Need) (less : Cape) :
    ∀ (l : List (ForkE S)), KCS I (coerceForksS ned less l : CMS Map Unit)
  | [] => by unfold coerceForksS; exact KCS.pure' _
  | ((oy, y), (on, n)) :: rest => by
    unfold coerceForksS
    exact KCS.bind' (kcs_coerceLazyLS hI ned less oy y) fun _ =>
      KCS.bind' (kcs_coerceLazyLS hI ned less on n) fun _ => kcs_coerceForksS hI ned less rest
end

/-- `+soft-emit` without tries keeps `cond`. -/
theorem kc_softEmitT (s : SoftCall) : KC (softEmitT s : CM Map Unit) := by
  constructor
  intro g u g' h
  unfold softEmitT at h
  by_cases hr : s.req = []
  · simp only [hr, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; rfl
  · simp only [hr, if_false] at h
    obtain ⟨⟨oc, tc⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    by_cases ht : softTries tc ≠ []
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht] at h
      obtain ⟨hed, -, h⟩ := Option.bind_eq_some_iff.mp h
      by_cases hp : hed.par = []
      · rw [if_pos hp] at h
        split at h
        · split at h
          · exact (KC.emir' _ _).keep g u g' h
          · cases h
        · cases h
      · rw [if_neg hp] at h; cases h

theorem kc_softDoneL (E : Nat → SoftCall → CM Map Unit) (hE : ∀ o s, KC (E o s)) :
    ∀ (l : List (Nat × SoftCall)), KC (softDoneL E l : CM Map Unit)
  | [] => by unfold softDoneL; exact KC.pure' _
  | (o, s) :: rest => by
    unfold softDoneL
    exact KC.bind' (hE o s) fun _ => kc_softDoneL E hE rest

theorem kc_softDone (E : Nat → SoftCall → CM Map Unit) (hE : ∀ o s, KC (E o s))
    (tapS : Map SoftCall → List (Nat × SoftCall)) (st : GenSf Map) (g' : Gen Map)
    (h : softDone E tapS st = some g') : g'.cond = st.g.cond := by
  unfold softDone at h
  split at h
  · cases h; rfl
  · obtain ⟨⟨u, g1⟩, h1, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact (kc_softDoneL E hE _).keep st.g u g1 h1

end Comp
end SkaModel

namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## The model -/

/-- The part of `finishLFCS` / `finishLFCS2` after `+need-ord-alloc-regs`: `+coerce-lazy` with soft
calls, `+soft-done` with the per-entry model `E`, the baked immediates at `o`, then the end of
`finish` at `pes` (`finPes`: `+to-straight` at `~`, the default; `+coerce-soft` in the door of
the bell, whose ring is `ring b`, at a pessimized need). -/
noncomputable def finTailS (E : Nat → SoftCall → CM (TreapMap mugF) Unit)
    (tapS : TreapMap mugF SoftCall → List (Nat × SoftCall)) (nedF : Need) (less : Cape)
    (o : Nat) (laz : Lazy CSet) (bake : Need → Need × List (Nat × Noun)) (st : GenSf (TreapMap mugF))
    (ring : Bell → Option Noun := fun _ => Option.none) (pes : Option (Bell × NeedOrd) := Option.none) :
    Option (Straight (TreapMap mugF)) :=
  let bak := bake nedF
  (coerceLazyLS nedF less o laz st).bind fun (_, g3) =>
    (softDone E tapS g3).bind fun g3' =>
    (addOps o (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
      finPes ring pes bak.1 o g4

/-- **`finishLFCS` is the run with soft calls, the check of `args`, `+need-ord-alloc-regs`,
then `finTailS`.** -/
theorem finishLFCS_tail (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (tapS : TreapMap mugF SoftCall → List (Nat × SoftCall)) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) :
    finishLFCS (S := CSet) (Map := TreapMap mugF) env snd tapS nm ord less bake
      = (runLCS env snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
          if nex.th.args ≠ [] then Option.none else
          (needOrdAllocRegs ord g1.g).bind fun (nedF, g2) =>
            finTailS (fun _ => softEmitT) tapS nedF less nex.th.there nex.laz bake ⟨g2, g1.soft⟩ := rfl

/-! ## `+soft-done` on a soft map -/

/-- The noun of an entry `[o s]` of `soft.gen`. -/
abbrev sfPairN (p : Nat × SoftCall) : Noun := C (A p.1) (Compiler.SoftCall.toNoun p.2)

/-- **The trap of `+soft-done`** over a list of entries: `softDoneL E`, given that the pill's
`+soft-emit` is `E` on each entry (`hE`). -/
theorem sd_trapP (E : Nat → SoftCall → CM (TreapMap mugF) Unit) (x : GenRest) (ctx : Noun)
    (l0 : List (Nat × SoftCall))
    (hE : ∀ (g : Gen (TreapMap mugF)) p, p ∈ l0 → nock (compCore g x ctx) (seCall (sfPairN p))
      = (E p.1 p.2 g).map fun q => genNoun q.2 x) :
    ∀ (l : List (Nat × SoftCall)), (∀ p ∈ l, p ∈ l0) → ∀ (g : Gen (TreapMap mugF)),
    nock (C sdTrap (C (listN (l.map sfPairN)) (C comp.door (C (genNoun g x) ctx)))) sdTrap
      = (softDoneL E l g).map fun q => genNoun q.2 x
  | [], _, g => by
    generalize comp.door = Dr
    simp [sdTrap, nock_exec, listN, softDoneL, pure, StateT.pure]
  | p :: l, hl, g => by
    have h1 := hE g p (hl p (List.mem_cons_self ..))
    have ih := fun g' => sd_trapP E x ctx l0 hE l (fun e' h' => hl e' (List.mem_cons_of_mem _ h')) g'
    simp only [seCall, compCore] at h1
    generalize comp.door = Dr at h1 ih
    conv => { lhs; arg 2; unfold sdTrap }
    simp [nock_exec] at h1
    simp only [listN] at ih
    have h2 : ∀ a b : Noun, slot? 2 (Noun.cell a b) = some a := fun a b => by
      have : slot? 2 (C a b) = some a := by simp [nock_exec]
      exact this
    simp [nock_exec, listN, h1]
    obtain ⟨o, s⟩ := p
    cases hF : E o s g with
    | none => simp [hF, softDoneL, bind, StateT.bind]
    | some q =>
      obtain ⟨u, g'⟩ := q
      simp [hF, softDoneL, bind, StateT.bind, h2, ih]

/-- **`+soft-done` on the noun of a soft map**: `softDone E` over `~(tap by soft.gen)`
(`TreapMap.tap`), on both `drop` flags, given that the pill's `+soft-emit` is `E` on each entry
(`hE`: `se_emit` for `fun _ => softEmitT` at requirements `%none` / `%this`, `seTry_gate` for
`softEmit`). -/
theorem sd_treeS (E : Nat → SoftCall → CM (TreapMap mugF) Unit) (ctx : Noun) (hc : CompIn ctx)
    (st : GenSf (TreapMap mugF)) (x : GenRest) (hx : x.soft = softMapNoun st.soft)
    (hE : ∀ (g : Gen (TreapMap mugF)) p, p ∈ TreapMap.tap st.soft → nock (compCore g x ctx) (seCall (sfPairN p))
        = (E p.1 p.2 g).map fun q => genNoun q.2 x) :
    nock (compCore st.g x ctx) sdArm = (softDone E TreapMap.tap st).map (genNoun · x) := by
  cases hdr : st.g.drop
  · have hD := comp_drop_at
    have htr := sd_trapP E x ctx (TreapMap.tap st.soft) hE (TreapMap.tap st.soft) (fun _ h => h)
    have hT : Tree x.soft := by
      rw [hx, softMapNoun, hoonMap_toNoun]; exact Tree.of_isMap (st.soft.2 Compiler.SoftCall.toNoun)
    have hL : tapList x.soft = (TreapMap.tap st.soft).map sfPairN := by
      rw [hx, softMapNoun, hoonMap_toNoun]
      exact TreapMap.tapList_toNoun Compiler.SoftCall.toNoun st.soft
    have htap := tapF_list hT []
    simp only [List.append_nil, hL] at htap
    have htap' : tapF x.soft (A 0) = some (listN ((TreapMap.tap st.soft).map sfPairN)) := htap
    unfold softDone
    rw [hdr]
    simp only [Bool.false_eq_true, if_false, Option.map_map]
    rw [sdArm_eq]
    obtain ⟨c, s, sofs⟩ := x
    simp only at hT htap htap' htr ⊢
    simp only [compCore, genNoun] at htr ⊢
    generalize comp.door = Dr at hD htr
    simp [nock_exec, hdr, cgModeNoun, hD, dropArm, comp_h110, eqCode_atom, hc, by_arm, by.arm_at,
      by.tap.arm_at, tap_arm, tap_loop]
    rw [htap']
    have := htr st.g
    simp only [Option.bind_some]
    simp only [cgModeNoun, hdr, Bool.false_eq_true, ↓reduceIte] at this
    rw [this]
    cases softDoneL E (TreapMap.tap st.soft) st.g <;> rfl
  · rw [sd_drop ctx st.g x hdr]
    simp [softDone, hdr]

/-! ## The gate `finish` -/

/-- **The gate `finish` with soft calls, on `~` and on a pessimized need** (`fin_gate_ts_B` with
`soft.gen`): given the `+coerce-lazy` link with soft calls (`hcz`), the pill's `+soft-emit` as `E` on
every entry of the soft map after it (`hE`) and `Q` kept by `softDone E` (`hQE`), the gate on the
sample `pessimized` (`~`, or `[~ np]`) returns `finTailS E TreapMap.tap .. ring pes`.  On `~`
`+to-straight` is `tsAny_holds` (track I10: no premise that the registers of the baked need are a
run; `Q`, `hT`, `hQ`, `hQE` are no longer read); on `[~ np]` the bell
is the door's (`slot? 223 ctx`), its entry in `call.cole` is `ring b` (`ColeIs`, a ring noun),
`+coerce-soft` is `cos_gate` and `+to-straight` of the coerced subject (not a run of registers:
the map branch with the state of `rer`) is `tsAny_holds` (`CompStraightRunIn.lean`). -/
theorem fin_gate_ts_BS (E : Nat → SoftCall → CM (TreapMap mugF) Unit)
    (Q : TreapMap mugF (Nat × List Nat) → Prop) (hT : TsOn Q) {ctx : Noun}
    (h7 : slot? 7 ctx = some compK) (c2 c6 c14 NEWN SUR REST G0 : Noun)
    (less : Cape) (hcomp : slot? 6 REST = some (C comp.door (C G0 ctx))) (hdone : slot? 14 REST = some (A 0))
    (hless : slot? 496 REST = some less.toNoun) (hl2 : slot? 0x3ffffff REST = some layer2)
    (g : Gen (TreapMap mugF)) (x : GenRest) (sf : TreapMap mugF SoftCall) (hx : x.soft = softMapNoun sf)
    (hQ : Q g.cond) (nedF : Need) (know : Sock)
    (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd))
    (hps : ∀ b np, pes = some (b, np) →
      slot? 223 ctx = some b.toNoun ∧ ColeIs ctx b (ring b) ∧ RinOk (ring b))
    (o : Nat) (laz : Lazy CSet)
    (hcz : nock (C czBody (C (C nedF.toNoun (C (A o) (C laz.toNoun less.toNoun))) (compCore g x ctx))) czBody
      = (coerceLazyLS nedF less o laz ⟨g, sf⟩).map fun p => genNoun p.2.g { x with soft := softMapNoun p.2.soft })
    (hE : ∀ u st, coerceLazyLS nedF less o laz ⟨g, sf⟩ = some (u, st) →
      ∀ (g' : Gen (TreapMap mugF)) (x' : GenRest) p, p ∈ TreapMap.tap st.soft →
        nock (compCore g' x' ctx) (seCall (sfPairN p)) = (E p.1 p.2 g').map fun q => genNoun q.2 x')
    (hQE : ∀ st g3, softDone E TreapMap.tap st = some g3 → Q st.g.cond → Q g3.cond) :
    nock (C finBody (C (unitNoun NeedOrd.toNoun (pes.map Prod.snd)) (finCtx c2 c6 c14 NEWN laz.toNoun nedF.toNoun
        (bakeNeed nedF know).1.toNoun (immNoun (bakeNeed nedF know).2) o SUR (genNoun g x) REST))) finBody
      = (finTailS E TreapMap.tap nedF less o laz (fun n => bakeNeed n know) ⟨g, sf⟩ ring pes).map
          Straight.toNoun := by
  have hc := (comp_ctx_pill ctx h7).1
  have hczat := comp_cz_at
  have hsdat := sd_at
  have haoat := comp_add_ops_at
  have htsat := comp_ts_at
  unfold finTailS
  dsimp only
  generalize bakeNeed nedF know = bak
  obtain ⟨nedB, imm⟩ := bak
  simp only
  generalize hPS : unitNoun NeedOrd.toNoun (pes.map Prod.snd) = PS
  cases e1 : coerceLazyLS nedF less o laz ⟨g, sf⟩ with
  | none =>
    rw [e1] at hcz
    simp only [compCore] at hcz
    conv => { lhs; arg 2; unfold finBody }
    simp only [finCtx]
    generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcomp
    simp [nock_exec, hcomp, hdone, hless, hczat, comp_cz_arm, hcz]
  | some r1 =>
    obtain ⟨u1, st3⟩ := r1
    rw [e1] at hcz
    simp only [Option.bind_some]
    have kc3 : st3.g.cond = g.cond := (kcs_coerceLazyLS (keptI_cond g.cond) nedF less o laz).keep ⟨g, sf⟩ u1 st3 e1 rfl
    have hsd := sd_treeS E ctx hc st3 { x with soft := softMapNoun st3.soft } rfl
      (fun g' p hp => hE u1 st3 e1 g' _ p hp)
    cases e15 : softDone E TreapMap.tap st3 with
    | none =>
      rw [e15] at hsd
      simp only [compCore, Option.map_some, Option.map_none] at hcz hsd
      conv => { lhs; arg 2; unfold finBody }
      simp only [finCtx, Option.bind_some, Option.bind_none]
      generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcomp hsd
      generalize sdArm = SD at hsdat hsd
      simp [nock_exec, hcomp, hdone, hless, hl2, hczat, comp_cz_arm, hcz, hsdat, hsd, e15]
    | some g3 =>
      rw [e15] at hsd
      simp only [Option.bind_some]
      have kc35 := hQE st3 g3 e15
      have hao := comp_add_ops { x with soft := softMapNoun st3.soft } hc g3 o (imm.map fun (r, v) => Pole.imm v r)
      cases e2 : addOps o (imm.map fun (r, v) => Pole.imm v r) g3 with
      | none =>
        rw [e2] at hao
        simp only [compCore, Option.map_some] at hcz hsd hao
        conv => { lhs; arg 2; unfold finBody }
        simp only [finCtx, Option.bind_some]
        generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcomp hsd hao
        generalize sdArm = SD at hsdat hsd
        simp [nock_exec, hcomp, hdone, hless, hl2, hczat, comp_cz_arm, hcz, hsdat, hsd, haoat, comp_add_ops_arm,
          turn.arm_at, turn_arm, fin_turn_imm, hao, e2]
      | some r2 =>
        obtain ⟨u2, g4⟩ := r2
        rw [e2] at hao
        have kc4 := (KC.addOps' o (imm.map fun (r, v) => Pole.imm v r)).keep g3 u2 g4 e2
        cases pes with
        | none =>
          have ePS : PS = A 0 := hPS.symm
          subst ePS
          have hts := tsAny_holds ctx h7 g4 { x with soft := softMapNoun st3.soft } o nedB
          simp only [compCore, Option.map_some, tsSampleN] at hcz hsd hao hts
          conv => { lhs; arg 2; unfold finBody }
          simp only [finCtx, Option.bind_some, finPes_none]
          generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcomp hsd hao hts
          generalize sdArm = SD at hsdat hsd
          simp [nock_exec, hcomp, hdone, hless, hl2, hczat, comp_cz_arm, hcz, hsdat, hsd, haoat, comp_add_ops_arm,
            turn.arm_at, turn_arm, fin_turn_imm, hao, htsat, comp_ts_arm, hts, e2]
          all_goals exact hts
        | some bp =>
          obtain ⟨b, np⟩ := bp
          have ePS : PS = C (A 0) np.toNoun := hPS.symm
          subst ePS
          obtain ⟨hb, hco, hri⟩ := hps b np rfl
          have h1 : slot? 7 ctx = slot? 1 compK := h7
          have hl255 : slot? 255 ctx = some lib := by
            have h5 := slot_spine (by omega) (by omega) h1 5
            simp only [show 2 ^ 5 * (7 + 1) - 1 = 255 from rfl, show 2 ^ 5 * (1 + 1) - 1 = 63 from rfl] at h5
            rw [h5]
            exact compK_lib
          have hcsat := cos_at
          have hcs := cos_gate { x with soft := softMapNoun st3.soft } hc hl255 b (ring b) hb hco hri np nedB o g4
          cases e3 : coerceSoftM b (ring b) np nedB o g4 with
          | none =>
            rw [e3] at hcs
            simp only [compCore, Option.map_some, Option.map_none, tsSampleN] at hcz hsd hao hcs
            conv => { lhs; arg 2; unfold finBody }
            simp only [finCtx, Option.bind_some, finPes, e3, Option.bind_none, Option.map_none]
            generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcsat hcomp hsd hao hcs
            generalize sdArm = SD at hsdat hsd
            simp [nock_exec, hcomp, hdone, hless, hl2, hczat, comp_cz_arm, hcz, hsdat, hsd, haoat, comp_add_ops_arm,
              turn.arm_at, turn_arm, fin_turn_imm, hao, hcsat, cos_arm, hcs, e2]
          | some r3 =>
            obtain ⟨⟨nd, first⟩, g5⟩ := r3
            rw [e3] at hcs
            have hts := tsAny_holds ctx h7 g5 { x with soft := softMapNoun st3.soft } first nd
            simp only [compCore, Option.map_some, tsSampleN] at hcz hsd hao hcs hts
            conv => { lhs; arg 2; unfold finBody }
            simp only [finCtx, Option.bind_some, finPes, e3]
            generalize comp.door = Dr at hcz hczat hsdat haoat htsat hcsat hcomp hsd hao hcs hts
            generalize sdArm = SD at hsdat hsd
            simp [nock_exec, hcomp, hdone, hless, hl2, hczat, comp_cz_arm, hcz, hsdat, hsd, haoat, comp_add_ops_arm,
              turn.arm_at, turn_arm, fin_turn_imm, hao, hcsat, cos_arm, hcs, htsat, comp_ts_arm, hts, e2]
            all_goals exact hts

/-- **The gate `finish` returns the noun of `finishLFCS`** (`fin_gate_finishLF_six_B` with soft
calls): given the run with soft calls of the final pass (`runLCS` from `gen0`), the shape `ord`
that `+need-ord-alloc-regs` allocates, the `+coerce-lazy` link with soft calls (`hcz`) and
requirements `%none` / `%this` after it (`hreq`). -/
theorem fin_gate_finishLFCS_B (Q : TreapMap mugF (Nat × List Nat) → Prop) (hT : TsOn Q) {ctx : Noun}
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (h7 : slot? 7 ctx = some compK) (c2 c6 c14 NEWN SUR REST G0 : Noun)
    (less : Cape) (hcomp : slot? 6 REST = some (C comp.door (C G0 ctx))) (hdone : slot? 14 REST = some (A 0))
    (hless : slot? 496 REST = some less.toNoun) (hl2 : slot? 0x3ffffff REST = some layer2)
    (x : GenRest) (nm : Nomm) (ord : NeedOrd) (nex : NextL CSet) (g1 : GenSf (TreapMap mugF))
    (g2 : Gen (TreapMap mugF)) (nedF : Need) (know : Sock) (hx : x.soft = softMapNoun g1.soft)
    (hrunL : runLCS env snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (hargs : nex.th.args = [])
    (hQ : Q g1.g.cond)
    (hnoar : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (hrun : isRun (flattenNeed (bakeNeed nedF know).1) ((flattenNeed (bakeNeed nedF know).1).headD 0) 0 = true)
    (hcz : nock (C czBody (C (C nedF.toNoun (C (A nex.th.there) (C nex.laz.toNoun less.toNoun)))
        (compCore g2 x ctx))) czBody
      = (coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩).map fun p =>
          genNoun p.2.g { x with soft := softMapNoun p.2.soft })
    (hreq : ∀ u st, coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, st) →
      ∀ p ∈ TreapMap.tap st.soft, ReqTN p.2.req) :
    nock (C finBody (C (A 0) (finCtx c2 c6 c14 NEWN nex.laz.toNoun nedF.toNoun (bakeNeed nedF know).1.toNoun
        (immNoun (bakeNeed nedF know).2) nex.th.there SUR (genNoun g2 x) REST))) finBody
      = (finishLFCS (S := CSet) (Map := TreapMap mugF) env snd TreapMap.tap nm ord less
          (fun n => bakeNeed n know)).map Straight.toNoun := by
  have kc2 := (kc_needOrdAllocRegs (Map := TreapMap mugF) ord).keep g1.g nedF g2 hnoar
  rw [finishLFCS_tail, hrunL]
  simp only [Option.bind_some, hargs, ne_eq, not_true_eq_false, if_false, hnoar]
  exact fin_gate_ts_BS (fun _ => softEmitT) Q hT h7 c2 c6 c14 NEWN SUR REST G0 less hcomp hdone hless hl2 g2 x
    g1.soft hx (by rw [kc2]; exact hQ) nedF know (fun _ => Option.none) Option.none
    (fun _ _ h => nomatch h) nex.th.there nex.laz hcz
    (fun u st h g' x' p hp => se_emit ctx h7 g' x' p.1 p.2 (hreq u st h p hp))
    (fun st g3 h hq => by rw [kc_softDone _ (fun _ s => kc_softEmitT s) _ _ _ h]; exact hq)

end Compiler
end Formalization
