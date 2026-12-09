import lemmas.Ska.RunTotalRun
import lemmas.Ska.RunShapeTotal
import lemmas.Ska.RawStCases

/-!
# The run returns: every case of `runLCHR` but `%6` under `%next` (track T, README Gaps 34)

* `CallPre`, **`RunPre env snd mono sup nm`**: what the run reads of the nomm and the
  environment, node by node: a `%10` axis is not `0`; a direct callee has a code entry (`+hinted`
  reads its `pure`), its need by the memo key is there and `+need-ord-alloc-regs` accepts it
  (`OrdAlloc`), and at `mono` `|` the call is not soft; a `%mean` with no constant is compiled at
  `mono` `&` only, and one with a constant has `snd p [%none ~]`.  `hinted_some`.
* `monoBlocksR_ret`, `callDMR_ret`, `callLR_ret`, **`callLMR_ret`**: the case `%2` returns, from
  the totality of the runs of its parts.
* `sixTailT`: the end of every `%6` (`+past-fork`, the test under `%pick`, `+copy`).
* `SixT env snd mono`: the case `%6` under `%next` (the arms `+leap`, `+fork`, `+sect`,
  `+insert-hop`: proved in `RunTotalLeap.lean` and `RunTotalSix.lean`, `sixT`) returns and keeps
  the invariant, from the totality of the runs of its parts.
* **`runLCHR_ret`**: under `SixT`, every run of `runLCHR env snd mono sup nm` on a nomm with
  `RunPre`, from a state in `%run` mode and a good goal, returns a `Post` (`RunT`).  Every case
  is proved: the cons (under `%done`, `%pick`, `%next`), `%0`, `%1`, `%2`, `%3`, `%4`, `%5`, `%6`
  under `%done` and `%pick` (the fork's pair is given to the NEW yes label), `%7`, `%10`, the
  hints `%11` static and dynamic, kept or not, `%mean`, `%12`.
* **`runLCHR_kerfPre`**: so the top run on `%done` from `gen0` returns a result with `KerfPre`.
* The case `%6` under `%next` by its phases: `LeapOK` (phase L: `+leap` returns well-formed needs,
  and a second leap finds nothing), `SixSimpleT` (phase S), `SixForkT` (phase F), and **`sixT_of`**:
  `SixT` from the three (phase K, `+kerf` then phase S at one register, and the fuel `3` are
  proved here: `sixNextLC_sure`, `copyAll_ret`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## What the run reads of the nomm and the environment -/

/-- **What a direct call reads**: the callee's code entry, its need by the memo key, accepted by
`+need-ord-alloc-regs`, and at `mono` `|` a call that is not soft. -/
def CallPre (env : CallEnv) (mono : Bool) (sup : Option Nomm) (p q : Nomm) (b : Bell) (key : Option Noun) : Prop :=
  (env.cod b).isSome = true ∧ ∃ nb, memoNeed key (env.need b) = some nb ∧ OrdAlloc nb ∧
    (mono = false → (key.isNone && env.sof (made p sup) p q b nb) = false)

/-- **What the run reads of the nomm**, node by node, each at the `sup` its run gets. -/
def RunPre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) : Option Nomm → Nomm → Prop
  | sup, Nomm.cons p q => RunPre env snd mono sup p ∧ RunPre env snd mono sup q
  | _, Nomm.n0 _ => True
  | _, Nomm.n1 _ => True
  | sup, Nomm.n2 p q info => (∀ b key, info = some (b, key) → CallPre env mono sup p q b key) ∧
      RunPre env snd mono sup p ∧ RunPre env snd mono sup q
  | sup, Nomm.n3 p => RunPre env snd mono sup p
  | sup, Nomm.n4 p => RunPre env snd mono sup p
  | sup, Nomm.n5 p q => RunPre env snd mono sup p ∧ RunPre env snd mono sup q
  | sup, Nomm.n6 p q r => RunPre env snd mono sup p ∧ RunPre env snd mono sup q ∧ RunPre env snd mono sup r
  | sup, Nomm.n7 p q => RunPre env snd mono sup p ∧ RunPre env snd mono (some p) q
  | sup, Nomm.n10 a v q => a ≠ 0 ∧ RunPre env snd mono sup v ∧ RunPre env snd mono sup q
  | sup, Nomm.n11s _ q _ => RunPre env snd mono sup q
  | sup, Nomm.n11d _ h q _ => RunPre env snd mono sup h ∧ RunPre env snd mono sup q
  | sup, Nomm.n12 p q => RunPre env snd mono sup p ∧ RunPre env snd mono sup q
  | sup, Nomm.mean p b q _ k =>
      ((meanKonst env b k = Option.none → mono = true) ∧
        ((meanKonst env b k).isSome = true → snd p NeedOrd.none = true)) ∧
      RunPre env snd mono sup p ∧ RunPre env snd mono sup q

/-- Every direct callee on the walk of `+hinted` has a code entry. -/
theorem pureKnown_of_runPre {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mono : Bool} :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd mono sup nm → PureKnown env.cod nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq sup h.2⟩
  | n0 _ => intro _ _; trivial
  | n1 _ => intro _ _; trivial
  | n2 p q info ihp ihq =>
    intro sup h
    rw [RunPre] at h
    cases info with
    | none => trivial
    | some bk =>
      obtain ⟨b, key⟩ := bk
      refine ⟨fun e => ?_, ihp sup h.2.1, ihq sup h.2.2⟩
      have := (h.1 b key rfl).1
      rw [e] at this
      cases this
  | n3 p ihp => intro sup h; rw [RunPre] at h; exact ihp sup h
  | n4 p ihp => intro sup h; rw [RunPre] at h; exact ihp sup h
  | n5 p q ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq sup h.2⟩
  | n6 p q r ihp ihq ihr => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq sup h.2.1, ihr sup h.2.2⟩
  | n7 p q ihp ihq => intro sup h; rw [RunPre] at h; exact ⟨ihp sup h.1, ihq (some p) h.2⟩
  | n10 a v q ihv ihq => intro sup h; rw [RunPre] at h; exact ⟨ihv sup h.2.1, ihq sup h.2.2⟩
  | n11s tag q body ihq => intro sup h; rw [RunPre] at h; exact ihq sup h
  | n11d tag hh q body ihh ihq => intro sup h; rw [RunPre] at h; exact ⟨ihh sup h.1, ihq sup h.2⟩
  | n12 p q ihp ihq => intro _ _; trivial
  | mean p b q body k ihp ihq => intro _ _; trivial

/-- **`+hinted` returns** on a nomm with `RunPre` (`hinted_total`, `RunShapeTotal.lean`). -/
theorem hinted_some {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mono : Bool} (nm : Nomm) (sup : Option Nomm)
    (h : RunPre env snd mono sup nm) : (hinted env.cod nm).isSome = true := by
  have := hinted_total env.cod nm (pureKnown_of_runPre nm sup h)
  cases e : hinted env.cod nm with
  | none => exact absurd e this
  | some x => rfl

/-! ## The monad's own steps (track W10)

The case texts of `Ska/RawStCases.lean` (`Raw.consG`, ...) are written once over a lift `lf` of
`CM` and take the steps that differ between `CM` and `CMS` as parameters: `+collapse-lazy-atom`
(`col`), `+kerf` (`kf`), the tail of `%6` (`fin`).  Their specs at the invariant: -/

section Own
variable {σ : Type} [HasGen σ Map]

/-- **`+collapse-lazy-atom` at the invariant**, in the monad: some answer unless the need is
none-equivalent, and its block is there. -/
def ColRet (col : NextL S → StateT σ Option (Option (Nat × Nat))) : Prop :=
  ∀ {Δ : Nat → Prop} (π : Nat → Nat) (nex : NextL S) (g : σ), (HasGen.gen g).drop = false → NOK π (HasGen.gen g) nex →
    HasGen.ok Δ g →
    Ret (col nex) g fun a g' => Up (HasGen.gen g) (HasGen.gen g') ∧ (HasGen.gen g').drop = false ∧
      (∀ r o, a = some (r, o) → HasB (HasGen.gen g') o) ∧ (noneEquivalentL nex.laz = false → a ≠ Option.none) ∧
      HasGen.ok Δ g'

/-- **`+kerf` at the invariant**, in the monad. -/
def KerfRet (kf : NextL S → StateT σ Option (Nat × Nat)) : Prop :=
  ∀ {Δ : Nat → Prop} (π : Nat → Nat) (nex : NextL S) (g : σ), (HasGen.gen g).drop = false → NOK π (HasGen.gen g) nex →
    HasGen.ok Δ g →
    Ret (kf nex) g fun p g' => Up (HasGen.gen g) (HasGen.gen g') ∧ (HasGen.gen g').drop = false ∧
      HasB (HasGen.gen g') p.1 ∧ p.2 < (HasGen.gen g').re ∧ HasGen.ok Δ g'

/-- **The tail of `%6` at the invariant**, in the monad: from the test's good `next` and a good
need, a good `next`. -/
def FinRet (fin : NextL S → Lazy S → StateT σ Option (NextL S)) : Prop :=
  ∀ {Δ : Nat → Prop} (π : Nat → Nat) (nexC : NextL S) (lz : Lazy S) (g : σ), (HasGen.gen g).drop = false →
    NOK π (HasGen.gen g) nexC → LOK π (HasGen.gen g) lz → HasGen.ok Δ g →
    Ret (fin nexC lz) g fun nex g' => Up (HasGen.gen g) (HasGen.gen g') ∧ (HasGen.gen g').drop = false ∧
      NOK π (HasGen.gen g') nex ∧ HasGen.ok Δ g' ∧ NewE (HasGen.gen g) nex.th.there (HasGen.gen g')

end Own

theorem colRet_M : ColRet (σ := Gen Map) (collapseLazyAtomL (S := S) (Map := Map)) := by
  rw [collapseLazyAtomL_eqT]
  exact fun π nex g hd hn hok => collapseN_ret liftRet_id walkRet_lazy crashNeed_ret hd hn hok

theorem kerfRet_M : KerfRet (σ := Gen Map) (kerf (S := S) (Map := Map)) := fun π nex g hd hn _ =>
  (kerfN_ret hd hn).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, trivial⟩

theorem finRet_M : FinRet (σ := Gen Map) (Raw.finM (S := S) (Map := Map)) := by
  intro Δ π nexC lz g d7 nC Lz7 _
  unfold Raw.finM
  split
  · exact (copyN_ret d7 nC Lz7).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2⟩
  · refine Ret.bind (emit_ret _ d7 (blkN_hop nC.args nC.th)) fun o g8 h8 => ?_
    obtain ⟨rfl, u8, b8, r8, -⟩ := h8
    have d8 := u8.drop.trans d7
    refine Ret.bind (lazyShut_ret d8 b8 (Lz7.up u8)) fun lz' g9 h9 => ?_
    obtain ⟨u9, d9, l9⟩ := h9
    exact (copyN_ret (a := ⟨nexC.laz, jmp0 g.bo⟩) d9 ⟨rfl, u9.blocks _ b8, (nC.laz.up u8).up u9, ntat_eb (eb_lwf nC.laz) (Nat.le_refl _)⟩ l9).mono
      fun nex g' h => ⟨(u8.trans u9).trans h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.pre (u8.trans u9)⟩

/-! ## The case `%2` -/

section Call
variable {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm} {π : Nat → Nat}
  {g : Gen Map} {region : List Nat} {T : Nat → Prop}

/-- The run of the formula's formula, or nothing where it is safe (track W11: over any state
with a `Gen` part). -/
theorem optRunT {σ : Type} [HasGen σ Map] {rq : CGoalL S → List Nat → StateT σ Option (NextL S)} {g : σ}
    (hq : RunT rq) (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) {th : Jmp}
    (hn : NOK π (HasGen.gen g) (⟨ofSure Sure.bunt, th⟩ : NextL S)) (hok : HasGen.ok Δ g) :
    Ret (if safeFolFol q then pure (⟨ofSure Sure.bunt, th⟩ : NextL S)
      else rq (CGoalL.next (ofSure Sure.bunt) th) region : StateT σ Option (NextL S)) g
      (Post Δ π (· = th.there) g) := by
  split
  · exact Ret.pure (Post.of_up ⟨Up.refl _, hd, hn, hok, EntNI.same rfl fun _ => rfl⟩)
  · exact hq π _ region g hd hf hx hn hok

/-- **The indirect call returns** (`%2` with no bell), over a lift and a `+kerf` that return
(track W11: `callLR` of `CM`, `callLS` of `CMS`). -/
theorem callNoneT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl : LiftRet lf)
    {kf : NextL S → StateT σ Option (Nat × Nat)} (hk : KerfRet kf) {cod : Bell → Option Bool}
    {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) (hq : RunT rq)
    (hh : (hinted cod p).isSome = true) {goal : CGoalL S} {g : σ} (hd : (HasGen.gen g).drop = false)
    (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) (hg : GOK π (HasGen.gen g) goal) (hok : HasGen.ok Δ g) :
    Ret (do
      let nex ← lf (simpleNextL goal)
      let (out, pro) ← kf nex
      let rSub ← lf re
      let rFol ← lf re
      let o ← lf (emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩)
      let nexFol ← rq (CGoalL.next (ofSure (lazyReg rFol)) (jmp0 o)) region
      let nexFol ← lf (pastL cod nexFol p region)
      let nexSub ← rp (CGoalL.next (ofSure (lazyReg rSub)) nexFol.th) region
      lf (copyL nexSub nexFol.laz) : StateT σ Option (NextL S)) g (Post Δ π T g) := by
  refine Ret.bind (hl (simpleNextL_ret hd hg)) fun nex g1 h1 => ?_
  obtain ⟨⟨u1, d1, n1, -⟩, t1⟩ := h1
  have k1 := OkUp.up t1 hok u1.frOff (by fbany)
  refine Ret.bind (hk π nex g1 d1 n1 k1) fun x g2 h2 => ?_
  obtain ⟨out, pro⟩ := x
  obtain ⟨u2, d2, b2, -, k2⟩ := h2
  refine Ret.bind (hl (ret_re' (HasGen.gen g2))) fun rSub g3 h3 => ?_
  obtain ⟨⟨rfl, u3, r3, d3⟩, t3⟩ := h3
  have k3 := OkUp.up t3 k2 u3.frOff (by fbany)
  refine Ret.bind (hl (ret_re' (HasGen.gen g3))) fun rFol g4 h4 => ?_
  obtain ⟨⟨rfl, u4, r4, d4⟩, t4⟩ := h4
  have k4 := OkUp.up t4 k3 u4.frOff (by fbany)
  have dd4 : (HasGen.gen g4).drop = false := d4.trans (d3.trans d2)
  refine Ret.bind (hl (emit_ret _ dd4 (blkN_hop rfl ((u3.trans u4).blocks _ b2)))) fun o g5 h5 => ?_
  obtain ⟨⟨rfl, u5, b5, r5, -⟩, t5⟩ := h5
  have k5 := OkUp.up t5 k4 u5.frOff (by fbany)
  have d5 := u5.drop.trans dd4
  have f5 := ((((u1.trans u2).trans u3).trans u4).trans u5).below hf
  have x5 := ((((u1.trans u2).trans u3).trans u4).trans u5).bgx hx
  exact (tailT hl (rp := rp) (Lp := ofSure (lazyReg (HasGen.gen g2).re)) hp hh d5 f5 x5
    (hq π (CGoalL.next (ofSure (lazyReg (HasGen.gen g3).re)) (jmp0 (HasGen.gen g4).bo)) region g5 d5 f5 x5
      (show NOK π (HasGen.gen g5) ⟨_, _⟩ from ⟨rfl, b5, lok_ofSure (sok_reg (by omega)), ntat_ofSure _ _⟩) k5)
    (lok_ofSure (sok_reg (by omega))) (fun _ _ => ntat_ofSure _ _)).mono
    fun nex g' h => Post.trans0 (UpW.of_up ((((u1.trans u2).trans u3).trans u4).trans u5) π) h

/-- The end of a call block has no jump. -/
theorem blkN_jumpOpR {g : Gen Map} {par : List Nat} {body : List Pole} (b : Bell) (rin : Option Noun)
    (pes : Option Nat) (subV : List Nat) : BlkN g ⟨par, body, jumpOpR b rin pes subV⟩ := by
  cases rin <;> cases pes <;> exact blkN_nil rfl rfl

/-- **The call blocks with `mono` `&` return**: the pessimistic register is below the counter and
the block `+mono-try-call` returns is there. -/
theorem monoBlocksR_ret (b : Bell) (rin key : Option Noun) {subNed : Need} {goal : CGoalL S} (hd : g.drop = false)
    (hg : GOK π g goal) (hn : NB g.re subNed) :
    Ret (monoBlocksR b rin key subNed goal : CM Map (Nat × Nat)) g fun x g' =>
      Up g g' ∧ g'.drop = false ∧ x.1 < g'.re ∧ HasB g' x.2 := by
  unfold monoBlocksR
  split
  · refine Ret.bind (ret_re' g) fun subPes g1 h1 => ?_
    obtain ⟨rfl, u1, r1, d1⟩ := h1
    have dd1 : g1.drop = false := d1.trans hd
    refine Ret.bind (emit_ret _ dd1 (blkN_jumpOpR _ _ _ _)) fun opt g2 h2 => ?_
    obtain ⟨rfl, u2, b2, r2, -⟩ := h2
    refine Ret.bind (emit_ret _ (u2.drop.trans dd1) (blkN_jumpOpR _ _ _ _)) fun pes g3 h3 => ?_
    obtain ⟨rfl, u3, b3, r3, -⟩ := h3
    unfold monoTryCall
    refine Ret.bind ((monoTryLoop_ret g2.bo (W := fun _ => False) subNed g.re g1.bo g3
      (fun x hx => by have := hn x hx; omega) (topNe_of_not_mem fun hm => Nat.lt_irrefl _ (hn _ hm))).mono
      fun _ _ h => h.2 (u3.drop.trans (u2.drop.trans dd1)) (u3.blocks _ b2) b3) fun o g4 h4 => ?_
    exact Ret.pure ⟨((u1.trans u2).trans u3).trans h4.1, h4.2.1, by have := h4.1.re; omega, h4.2.2.1⟩
  · refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
    obtain ⟨u1, d1, n1, -⟩ := h1
    refine Ret.bind (kerfN_ret d1 n1) fun x g2 h2 => ?_
    obtain ⟨out, pro⟩ := x
    obtain ⟨u2, d2, b2⟩ := h2
    refine Ret.bind (ret_re' g2) fun merged g3 h3 => ?_
    obtain ⟨rfl, u3, r3, d3⟩ := h3
    refine Ret.bind (ret_re' g3) fun subPes g4 h4 => ?_
    obtain ⟨rfl, u4, r4, d4⟩ := h4
    have dd4 : g4.drop = false := d4.trans (d3.trans d2)
    refine Ret.bind (emit_ret _ dd4 (blkN_hop rfl ((u3.trans u4).blocks _ b2.1))) fun merge g5 h5 => ?_
    obtain ⟨rfl, u5, b5, r5, bo5, -, e5, -⟩ := h5
    have dd5 := u5.drop.trans dd4
    refine Ret.bind ((ret_re' g5).spec fun _ _ e => re_blocks e) fun proOpt g6 h6 => ?_
    obtain ⟨⟨rfl, u6, r6, d6⟩, bl6⟩ := h6
    refine Ret.bind ((ret_re' g6).spec fun _ _ e => re_blocks e) fun proPes g7 h7 => ?_
    obtain ⟨⟨rfl, u7, r7, d7⟩, bl7⟩ := h7
    have dd7 : g7.drop = false := d7.trans (d6.trans dd5)
    rw [← bl6, ← bl7] at e5
    refine Ret.bind (emit_ret _ dd7 (blkN_hopP e5 (List.cons_ne_nil _ _) fun x hx => by
      simp only [List.mem_singleton, Option.some.injEq] at hx; omega)) fun opt g8 h8 => ?_
    obtain ⟨rfl, u8, b8, r8, -, -, -, ne8⟩ := h8
    have e8 := e5
    rw [← ne8 g4.bo (by have := u6.bo; have := u7.bo; omega)] at e8
    refine Ret.bind (emit_ret _ (u8.drop.trans dd7) (blkN_hopP e8 (List.cons_ne_nil _ _) fun x hx => by
      simp only [List.mem_singleton, Option.some.injEq] at hx; omega)) fun pes g9 h9 => ?_
    obtain ⟨rfl, u9, b9, r9, -⟩ := h9
    have le2 : g.re ≤ g2.re := Nat.le_trans u1.re u2.re
    unfold monoTryCall
    refine Ret.bind ((monoTryLoop_ret g8.bo (W := fun _ => False) subNed g3.re g7.bo g9
      (fun x hx => by have := hn x hx; omega) (topNe_of_not_mem fun hm => by have := hn _ hm; omega)).mono
      fun _ _ h => h.2 (u9.drop.trans (u8.drop.trans dd7)) (u9.blocks _ b8) b9) fun o g10 h10 => ?_
    exact Ret.pure ⟨((((((((u1.trans u2).trans u3).trans u4).trans u5).trans u6).trans u7).trans u8).trans u9).trans
      h10.1, h10.2.1, by have := h10.1.re; omega, h10.2.2.1⟩

/-- **The direct call with `mono` `&` returns.** -/
theorem callDMR_ret (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true) {b : Bell}
    {key : Option Noun} (hnb : ∃ nb, memoNeed key (env.need b) = some nb ∧ OrdAlloc nb) {goal : CGoalL S}
    (hd : g.drop = false) (hf : Below g) (hx : BGX g) (hg : GOK π g goal) :
    Ret (callDMR env rp rq p q b key goal region : CM Map (NextL S)) g (Post Δ π T g) := by
  obtain ⟨nb, enb, anb⟩ := hnb
  have main : Ret (match memoNeed key (env.need b) with
      | some bNed => do
        let subNed ← needOrdAllocRegs bNed
        let (subPes, callBlock) ← monoBlocksR b (env.ring b) key subNed goal
        let nexArg : NextL S := ⟨ofSure (lazyReg subPes), jmp0 callBlock⟩
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
        let nexFol ← pastL env.cod nexFol p region
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyL nexSub nexFol.laz
      | Option.none => fun _ => Option.none : CM Map (NextL S)) g (Post Δ π T g) := by
    rw [enb]
    refine Ret.bind (needOrdAllocRegs_ret nb g anb) fun subNed g1 h1 => ?_
    obtain ⟨o1, n1, -⟩ := h1
    have d1 := o1.up.drop.trans hd
    refine Ret.bind (monoBlocksR_ret b (env.ring b) key d1 (hg.upw (UpW.of_up o1.up π)) n1) fun x g2 h2 => ?_
    obtain ⟨subPes, callBlock⟩ := x
    obtain ⟨u2, d2, r2, b2⟩ := h2
    have f2 := (o1.up.trans u2).below hf
    have x2 := (o1.up.trans u2).bgx hx
    exact (tailT liftRet_id (rp := rp) (Lp := ofSure (lazyReg subPes)) hp hh d2 f2 x2
      (optRunT hq d2 f2 x2 ⟨rfl, b2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩ trivial) (lok_ofSure (sok_reg r2)) (fun _ _ => ntat_ofSure _ _)).mono
      fun nex g' h => Post.trans0 (UpW.of_up (o1.up.trans u2) π) h
  unfold callDMR
  cases goal with
  | next laz th =>
    by_cases hdr : (env.pure b && noneEquivalentL laz) = true
    · simp only [hdr, ↓reduceIte]
      exact tailT liftRet_id (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd hf hx
        (optRunT hq hd hf hx ⟨hg.args, hg.th, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩ trivial) (lok_ofSure (sok_bunt _)) (fun _ _ => ntat_ofSure _ _)
    · simp only [hdr, ↓reduceIte]
      exact main
  | pick z o => exact main
  | done => exact main

/-- **The case `%2` with `mono` `|` returns**: the indirect call, and the direct call that is
not soft. -/
theorem callLR_ret (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true)
    {info : Option (Bell × Option Noun)} {sup : Option Nomm}
    (hnb : ∀ b key, info = some (b, key) → ∃ nb, memoNeed key (env.need b) = some nb ∧ OrdAlloc nb ∧
      (key.isNone && env.sof (made p sup) p q b nb) = false) {goal : CGoalL S}
    (hd : g.drop = false) (hf : Below g) (hx : BGX g) (hg : GOK π g goal) :
    Ret (callLR env rp rq p q info sup goal region : CM Map (NextL S)) g (Post Δ π T g) := by
  unfold callLR
  cases info with
  | none => exact callNoneT liftRet_id kerfRet_M hp hq hh hd hf hx hg trivial
  | some bk =>
    obtain ⟨b, key⟩ := bk
    obtain ⟨nb, enb, anb, hsof⟩ := hnb b key rfl
    have main : Ret (match memoNeed key (env.need b) with
        | some bNed =>
          if key.isNone && env.sof (made p sup) p q b bNed then fun _ => Option.none else do
          let subNed ← needOrdAllocRegs bNed
          let subV := flattenNeed subNed
          let callBlock ← (match (generalizing := false) key, goal with
            | Option.none, CGoalL.done => emit ⟨[], [], jumpOpR b (env.ring b) Option.none subV⟩
            | _, g => do
                let nex ← simpleNextL g
                let (out, pro) ← kerf nex
                emit ⟨[], [callOpR b (env.ring b) key Option.none subV pro], Termin.hop (jmp0 out)⟩ : CM Map Nat)
          let nexArg : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
          let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
            else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CM Map (NextL S))
          let nexFol ← pastL env.cod nexFol p region
          let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
          copyL nexSub nexFol.laz
        | Option.none => fun _ => Option.none : CM Map (NextL S)) g (Post Δ π T g) := by
      rw [enb]
      simp only [hsof, Bool.false_eq_true, ↓reduceIte]
      refine Ret.bind (needOrdAllocRegs_ret nb g anb) fun subNed g1 h1 => ?_
      obtain ⟨o1, n1, -⟩ := h1
      have d1 := o1.up.drop.trans hd
      refine Ret.bind (Q := fun cb g2 => Up g1 g2 ∧ g2.drop = false ∧ HasB g2 cb) ?cb fun callBlock g2 h2 => ?cont2
      case cb =>
        split
        · refine (emit_ret _ d1 (blkN_jumpOpR _ _ _ _)).mono fun o g2 h => ?_
          obtain ⟨rfl, u, b', -⟩ := h
          exact ⟨u, u.drop.trans d1, b'⟩
        · refine Ret.bind (simpleNextL_ret d1 (hg.upw (UpW.of_up o1.up π))) fun nex g2 h2 => ?_
          obtain ⟨u2, d2, n2, -⟩ := h2
          refine Ret.bind (kerfN_ret d2 n2) fun x g3 h3 => ?_
          obtain ⟨out, pro⟩ := x
          obtain ⟨u3, d3, b3⟩ := h3
          refine (emit_ret _ d3 (blkN_hop rfl b3.1)).mono fun o g4 h => ?_
          obtain ⟨rfl, u, b', -⟩ := h
          exact ⟨(u2.trans u3).trans u, u.drop.trans d3, b'⟩
      obtain ⟨u2, d2, b2⟩ := h2
      have f2 := (o1.up.trans u2).below hf
      have x2 := (o1.up.trans u2).bgx hx
      exact (tailT liftRet_id (rp := rp) (Lp := ofSure ⟨subNed, HoonSet.empty⟩) hp hh d2 f2 x2
        (optRunT hq d2 f2 x2 ⟨rfl, b2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩ trivial)
        (lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), n1.mono u2.re⟩) (fun _ _ => ntat_ofSure _ _)).mono
        fun nex g' h => Post.trans0 (UpW.of_up (o1.up.trans u2) π) h
    dsimp only
    split
    · rename_i th heq
      have hth : th.args = [] ∧ HasB g th.there := by
        cases goal with
        | next laz th' =>
          simp only at heq
          split at heq
          · cases heq; exact ⟨hg.args, hg.th⟩
          · cases heq
        | pick z o => cases heq
        | done => cases heq
      exact tailT liftRet_id (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd hf hx
        (optRunT hq hd hf hx ⟨hth.1, hth.2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩ trivial) (lok_ofSure (sok_bunt _)) (fun _ _ => ntat_ofSure _ _)
    · exact main

/-- **The case `%2` returns**, from the totality of the runs of its parts. -/
theorem callLMR_ret {mono : Bool} (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true)
    {info : Option (Bell × Option Noun)} {sup : Option Nomm}
    (hc : ∀ b key, info = some (b, key) → CallPre env mono sup p q b key) {goal : CGoalL S}
    (hd : g.drop = false) (hf : Below g) (hx : BGX g) (hg : GOK π g goal) :
    Ret (callLMR env mono rp rq p q info sup goal region : CM Map (NextL S)) g (Post Δ π T g) := by
  unfold callLMR
  cases mono with
  | true =>
    cases info with
    | none => exact callLR_ret hp hq hh (fun b key e => by cases e) hd hf hx hg
    | some bk =>
      obtain ⟨b, key⟩ := bk
      obtain ⟨-, nb, enb, anb, -⟩ := hc b key rfl
      exact callDMR_ret hp hq hh ⟨nb, enb, anb⟩ hd hf hx hg
  | false =>
    exact callLR_ret hp hq hh (fun b key e => by
      obtain ⟨-, nb, enb, anb, hs⟩ := hc b key e
      exact ⟨nb, enb, anb, hs rfl⟩) hd hf hx hg

end Call

/-! ## The run -/

/-- `+past-fork` returns where `+hinted` does. -/
theorem pastFork_isSome {cod : Bell → Option Bool} {nom : Nomm} (hh : (hinted cod nom).isSome = true) (laz : Lazy S) :
    ∃ l', pastFork cod laz nom = some l' := by
  unfold pastFork
  split
  · rename_i h; rw [h] at hh; cases hh
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem liftO_ret {α : Type} {x : Option α} {a : α} (e : x = some a) (g : Gen Map) :
    Ret (liftO x : CM Map α) g fun y g' => y = a ∧ g' = g := ⟨a, g, by rw [e]; rfl, rfl, rfl⟩

/-- **The end of every `%6`**: `+past-fork` over the fork of the two branches' needs at the labels
`yes` and `nuh`, the run of the test into them (`%pick`), the monad's tail `fin` (`+copy`, after
`+lazy-shut` when the fork is big: `FinRet`; `Raw.finM` for `CM`, `Raw.finS` for `CMS`). -/
theorem sixTailT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hl : LiftRet lf)
    {fin : NextL S → Lazy S → StateT σ Option (NextL S)} (hfin : FinRet fin) {cod : Bell → Option Bool}
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} {p : Nomm} (hp : RunT rp)
    (hh : (hinted cod p).isSome = true) {π : Nat → Nat} {g : σ} {region : List Nat} {yes nuh : Nat}
    {l0 l1 : Lazy S} (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) (labY : Lab (HasGen.gen g) yes)
    (labN : Lab (HasGen.gen g) nuh) (hπ : nuh = π yes) (L0 : LOK π (HasGen.gen g) l0) (L1 : LOK π (HasGen.gen g) l1)
    (hok : HasGen.ok Δ g) {T : Nat → Prop} :
    Ret (do
      let lazy ← lf (liftO (pastFork cod (mk Sure.bunt [((yes, l0), (nuh, l1))] []) p))
      let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
      fin nexCond lazy : StateT σ Option (NextL S)) g (Post Δ π T g) := by
  have LL : LOK π (HasGen.gen g) (mk Sure.bunt [((yes, l0), (nuh, l1))] []) := by
    show LWf _ _ _ _
    rw [lwf_mk, FWf, FWf, BWf]
    exact ⟨sok_bunt _, ⟨⟨labY, labN, hπ⟩, L0, L1, trivial⟩, trivial⟩
  obtain ⟨lz, elz⟩ := pastFork_isSome hh (mk Sure.bunt [((yes, l0), (nuh, l1))] [])
  refine Ret.bind (hl (liftO_ret elz (HasGen.gen g))) fun lazy g' e => ?_
  obtain ⟨⟨rfl, e2⟩, t0⟩ := e
  have w0 : UpW (HasGen.gen g) π (HasGen.gen g') π := by rw [e2]; exact UpW.refl _ _
  have Lz : LOK π (HasGen.gen g') lazy := by rw [e2]; exact pastFork_wf LL elz
  have k' : HasGen.ok Δ g' := OkUp.up t0 hok (FrOff.of_eq e2) (by fbany)
  refine Ret.bind (hp π (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region g' (by rw [e2]; exact hd) (by rw [e2]; exact hf)
    (by rw [e2]; exact hx) (by rw [e2]; exact ⟨⟨rfl, labY.1⟩, ⟨rfl, labN.1⟩⟩) k') fun nexC g7 h7 => ?_
  obtain ⟨π4, w7, d7, nC, k7, -⟩ := h7
  exact (hfin π4 nexC lazy g7 d7 nC (Lz.upw w7) k7).mono fun nex g'' h =>
    ⟨π4, (w0.trans w7).trans (UpW.of_up h.1 π4), h.2.1, h.2.2.1, h.2.2.2.1, (h.2.2.2.2.pre (w0.trans w7).1).ent⟩

/-- **The case `%6` under `%next` returns and keeps the invariant**, from the totality of the
runs of its parts (proved in `RunTotalSix.lean`, `sixT`: the arms `+leap`, `+fork`, `+sect`,
`+insert-hop`, `+copy-tag`; README Gaps 34). -/
def SixT (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (mono : Bool) : Prop :=
  ∀ (sup : Option Nomm) (p q r : Nomm), RunPre env snd mono sup (Nomm.n6 p q r) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup p) → RunT (runLCHR (S := S) (Map := Map) env snd mono sup q) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup r) →
    ∀ {Δ : Nat → Prop} (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : Gen Map), g.drop = false →
      Below g → BGX g → NOK π g ⟨laz, th⟩ →
      Ret (sixNextLC env.cod (runLCHR env snd mono sup p) (runLCHR env snd mono sup q) (runLCHR env snd mono sup r)
        p q r 3 laz th region) g (Post Δ π (GoalT (CGoalL.next laz th)) g)

/-! ## The cases over a lift (track W10)

ONE lemma per case text of `Ska/RawStCases.lean`, for both runs: `runLCHR` is the text at the
identity (`liftRet_id`, `colRet_M`, `kerfRet_M`, `finRet_M`), `runLCS2` at `liftS`
(`RunTotalSoft.lean`).  Each is `RunT` of the text from `RunT` of its parts. -/

section Lift
open HasGen
variable {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}

/-- **The case `%cons`.** -/
theorem consG_ret (hl : LiftRet lf) {cod : Bell → Option Bool} {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)}
    {p q : Nomm} (hp : RunT rp) (hq : RunT rq) (hhp : (hinted cod p).isSome = true)
    (hhq : (hinted cod q).isSome = true) : RunT (Raw.consG lf cod rp rq p q) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.consG
  refine Ret.bind (Q := fun goal' g1 => Up (gen g) (gen g1) ∧ (gen g1).drop = false ∧ GOK π (gen g1) goal' ∧
    goal' ≠ CGoalL.done ∧ HasGen.ok Δ g1) ?c1 fun goal' g1 h1 => ?c2
  case c1 =>
    cases goal with
    | done =>
      refine Ret.bind (hl (ret_re' (gen g))) fun r g1 e => ?_
      obtain ⟨⟨rfl, u0, r1, d0⟩, t0⟩ := e
      have k0 := OkUp.up t0 hok u0.frOff (by fbany)
      refine Ret.bind (hl (emit_ret _ (d0.trans hd) (by blk))) fun o g2 h2 => ?_
      obtain ⟨⟨rfl, u2, b2, r2, -⟩, t2⟩ := h2
      exact Ret.pure ⟨u0.trans u2, u2.drop.trans (d0.trans hd),
        (show NOK π (gen g2) ⟨_, _⟩ from ⟨rfl, b2, lok_ofSure (sok_reg (by omega)), ntat_ofSure _ _⟩), (fun h => by cases h),
        OkUp.up t2 k0 u2.frOff (by fbany)⟩
    | pick z o => exact Ret.pure ⟨Up.refl _, hd, hg, (fun h => by cases h), hok⟩
    | next laz th => exact Ret.pure ⟨Up.refl _, hd, hg, (fun h => by cases h), hok⟩
  obtain ⟨u1, d1, hg1, hne, k1⟩ := h1
  cases goal' with
  | done => exact absurd rfl hne
  | pick z o =>
    refine Ret.bind (hl (emit_ret _ d1 (by blk))) fun o' g2 h2 => ?_
    obtain ⟨⟨rfl, u2, b2, r2, -⟩, t2⟩ := h2
    have d2 := u2.drop.trans d1
    have f2 := (u1.trans u2).below hf
    have x2 := (u1.trans u2).bgx hx
    exact (tailT hl (rp := rp) (Lp := ofSure Sure.bunt) hp hhp d2 f2 x2
      (hq π (CGoalL.next (ofSure Sure.bunt) (jmp0 (gen g1).bo)) region g2 d2 f2 x2
        (show NOK π (gen g2) ⟨_, _⟩ from ⟨rfl, b2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩) (OkUp.up t2 k1 u2.frOff (by fbany)))
      (lok_ofSure (sok_bunt _)) (fun _ _ => ntat_ofSure _ _)).mono fun nex g' h => Post.trans0 (UpW.of_up (u1.trans u2) π) h
  | next laz th =>
    have hn1 : NOK π (gen g1) ⟨laz, th⟩ := hg1
    refine Ret.bind (hl (splitN_ret (nex := ⟨laz, th⟩) d1 hn1)) fun x g2 h2 => ?_
    obtain ⟨hed, tel, o⟩ := x
    obtain ⟨⟨u2, d2, lh, lt, bo, eh, et, eo⟩, t2⟩ := h2
    have k2 := OkUp.up t2 k1 u2.frOff (fb_splitL fun e he => Or.inr ((lok_nodes hn1.laz).2 e he).2)
    refine Ret.bind (hl (pastL_ret (nex := ⟨hed, jmp0 o⟩) d2 ⟨rfl, bo, lh, ntat_eb eh (Nat.le_of_eq eo.symm)⟩ hhq))
      fun nexh g3 h3 => ?_
    obtain ⟨⟨u3, d3, n3, o3⟩, t3⟩ := h3
    have f3 := ((u1.trans u2).trans u3).below hf
    have x3 := ((u1.trans u2).trans u3).bgx hx
    -- (a-w): the tail's entries are below the split block, the head's target is that block or new
    have nt3 : NTat tel nexh.th.there :=
      ntat_eb et (o3.elim (fun h => Nat.le_of_eq (h.trans eo).symm) fun h => Nat.le_trans u2.bo h)
    exact (tailT hl (rp := rp) (Lp := nexh.laz) hp hhp d3 f3 x3
      (hq π (CGoalL.next tel nexh.th) region g3 d3 f3 x3
        (show NOK π (gen g3) ⟨_, _⟩ from ⟨n3.args, n3.th, lt.up u3, nt3⟩) (OkUp.up t3 k2 u3.frOff (by fbany)))
      n3.laz (fun x hx => by rw [show x = _ from hx]; exact n3.nt)).mono fun nex g' h => Post.trans0 (UpW.of_up ((u1.trans u2).trans u3) π) h

/-- **The case `%3`.** -/
theorem n3G_ret (hl : LiftRet lf) {col : NextL S → StateT σ Option (Option (Nat × Nat))} (hc : ColRet col)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) : RunT (Raw.n3G lf col rp) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n3G
  cases goal with
  | next laz th =>
    have hn : NOK π (gen g) ⟨laz, th⟩ := hg
    by_cases hne : noneEquivalentL laz = true
    · simp only [hne, ↓reduceIte]; exact hp π _ region g hd hf hx hg hok
    · simp only [hne, ↓reduceIte]
      refine Ret.bind (hc π ⟨laz, th⟩ g hd hn hok) fun a g1 h1 => ?_
      obtain ⟨u1, d1, hc1, ha, k1⟩ := h1
      cases a with
      | none => exact absurd rfl (ha (by simpa using hne))
      | some x =>
        obtain ⟨r, o⟩ := x
        refine Ret.bind (hl (forl_ret r o d1 (hc1 r o rfl))) fun zo g2 h2 => ?_
        obtain ⟨z, o'⟩ := zo
        obtain ⟨⟨u2, d2, bz, bo'⟩, t2⟩ := h2
        have k2 := OkUp.up t2 k1 u2.frOff (by fbany)
        refine Ret.bind (hl (ret_re' (gen g2))) fun r' g3 h3 => ?_
        obtain ⟨⟨rfl, u3, r3, dd3⟩, t3⟩ := h3
        exact (emitRunT hl hp (dd3.trans d2) (((u1.trans u2).trans u3).below hf) (((u1.trans u2).trans u3).bgx hx) (by omega) _
          (blkN_two rfl rfl rfl (u3.blocks _ bz) rfl (u3.blocks _ bo')) (OkUp.up t3 k2 u3.frOff (by fbany))).mono
          fun nex g' h => Post.trans0 (UpW.of_up ((u1.trans u2).trans u3) π) h
  | pick z o =>
    refine Ret.bind (hl (ret_re' (gen g))) fun r g1 h1 => ?_
    obtain ⟨⟨rfl, u1, r1, d1⟩, t1⟩ := h1
    exact (emitRunT hl hp (d1.trans hd) (u1.below hf) (u1.bgx hx) (by omega) _
      (blkN_two rfl rfl hg.1.1 (u1.blocks _ hg.1.2) hg.2.1 (u1.blocks _ hg.2.2)) (OkUp.up t1 hok u1.frOff (by fbany))).mono
      fun nex g' h => Post.trans0 (UpW.of_up u1 π) h
  | done =>
    refine Ret.bind (hl (doneBlocks_ret hd)) fun x g1 h1 => ?_
    obtain ⟨o0, o1⟩ := x
    obtain ⟨⟨u1, d1, b0, b1'⟩, t1⟩ := h1
    have k1 := OkUp.up t1 hok u1.frOff (by fbany)
    refine Ret.bind (hl (ret_re' (gen g1))) fun r g2 h2 => ?_
    obtain ⟨⟨rfl, u2, r2, d2⟩, t2⟩ := h2
    exact (emitRunT hl hp (d2.trans d1) ((u1.trans u2).below hf) ((u1.trans u2).bgx hx) (by omega) _
      (blkN_two rfl rfl rfl (u2.blocks _ b0) rfl (u2.blocks _ b1')) (OkUp.up t2 k1 u2.frOff (by fbany))).mono
      fun nex g' h => Post.trans0 (UpW.of_up (u1.trans u2) π) h

/-- **The case `%4`.** -/
theorem n4G_ret (hl : LiftRet lf) {col : NextL S → StateT σ Option (Option (Nat × Nat))} (hc : ColRet col)
    {rp : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) : RunT (Raw.n4G lf col rp) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n4G
  cases goal with
  | done =>
    refine Ret.bind (hl (ret_re' (gen g))) fun pro g1 h1 => ?_
    obtain ⟨⟨rfl, u1, r1, d1⟩, t1⟩ := h1
    have k1 := OkUp.up t1 hok u1.frOff (by fbany)
    refine Ret.bind (hl (ret_re' (gen g1))) fun arg g2 h2 => ?_
    obtain ⟨⟨rfl, u2, r2, d2⟩, t2⟩ := h2
    exact (emitRunT hl hp (d2.trans (d1.trans hd)) ((u1.trans u2).below hf) ((u1.trans u2).bgx hx) (by omega) _ (by blk)
      (OkUp.up t2 k1 u2.frOff (by fbany))).mono
      fun nex g' h => Post.trans0 (UpW.of_up (u1.trans u2) π) h
  | pick z o =>
    refine Ret.bind (hl (ret_re' (gen g))) fun pro g1 h1 => ?_
    obtain ⟨⟨rfl, u1, r1, d1⟩, t1⟩ := h1
    have k1 := OkUp.up t1 hok u1.frOff (by fbany)
    refine Ret.bind (hl (ret_re' (gen g1))) fun arg g2 h2 => ?_
    obtain ⟨⟨rfl, u2, r2, d2⟩, t2⟩ := h2
    exact (emitRunT hl hp (d2.trans (d1.trans hd)) ((u1.trans u2).below hf) ((u1.trans u2).bgx hx) (by omega) _
      (blkN_two rfl rfl hg.1.1 ((u1.trans u2).blocks _ hg.1.2) hg.2.1 ((u1.trans u2).blocks _ hg.2.2))
      (OkUp.up t2 k1 u2.frOff (by fbany))).mono
      fun nex g' h => Post.trans0 (UpW.of_up (u1.trans u2) π) h
  | next laz th =>
    have hn : NOK π (gen g) ⟨laz, th⟩ := hg
    refine Ret.bind (hc π ⟨laz, th⟩ g hd hn hok) fun a g1 h1 => ?_
    obtain ⟨u1, d1, hc1, -, k1⟩ := h1
    refine Ret.bind (Q := fun x g2 => Up (gen g1) (gen g2) ∧ (gen g2).drop = false ∧ HasB (gen g2) x.2 ∧
      HasGen.ok Δ g2) ?m4 fun x g2 h2 => ?k4
    case m4 =>
      cases a with
      | some x => exact Ret.pure ⟨Up.refl _, d1, hc1 x.1 x.2 rfl, k1⟩
      | none =>
        refine Ret.bind (hl (ret_re' (gen g1))) fun r g2 h2 => ?_
        obtain ⟨⟨rfl, u2, r2, d2⟩, t2⟩ := h2
        rw [if_pos hn.args]
        exact Ret.pure ⟨u2, d2.trans d1, u2.blocks _ (u1.blocks _ hn.th), OkUp.up t2 k1 u2.frOff (by fbany)⟩
    obtain ⟨pro, th'⟩ := x
    obtain ⟨u2, d2, bth, k2⟩ := h2
    refine Ret.bind (hl (ret_re' (gen g2))) fun arg g3 h3 => ?_
    obtain ⟨⟨rfl, u3, r3, d3⟩, t3⟩ := h3
    exact (emitRunT hl hp (d3.trans d2) (((u1.trans u2).trans u3).below hf) (((u1.trans u2).trans u3).bgx hx) (by omega) _
      (blkN_hop rfl (u3.blocks _ bth)) (OkUp.up t3 k2 u3.frOff (by fbany))).mono
      fun nex g' h => Post.trans0 (UpW.of_up ((u1.trans u2).trans u3) π) h

/-- **The case `%5`.** -/
theorem n5G_ret (hl : LiftRet lf) {cod : Bell → Option Bool} {col : NextL S → StateT σ Option (Option (Nat × Nat))}
    (hc : ColRet col) {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} {p : Nomm} (hp : RunT rp)
    (hq : RunT rq) (hhp : (hinted cod p).isSome = true) : RunT (Raw.n5G lf cod col rp rq p) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n5G
  refine Ret.bind (hl (ret_re' (gen g))) fun rp' g1 h1 => ?_
  obtain ⟨⟨rfl, u1, r1, d1⟩, t1⟩ := h1
  have k1 := OkUp.up t1 hok u1.frOff (by fbany)
  refine Ret.bind (hl (ret_re' (gen g1))) fun rq' g2 h2 => ?_
  obtain ⟨⟨rfl, u2, r2, d2⟩, t2⟩ := h2
  have k2 := OkUp.up t2 k1 u2.frOff (by fbany)
  have dd2 : (gen g2).drop = false := d2.trans (d1.trans hd)
  have u02 : Up (gen g) (gen g2) := u1.trans u2
  refine Ret.bind (Q := fun o g3 => Up (gen g2) (gen g3) ∧ (gen g3).drop = false ∧ HasB (gen g3) o ∧
    HasGen.ok Δ g3) ?m5 fun o g3 h3 => ?k5
  case m5 =>
    cases goal with
    | pick z o =>
      refine (hl (emit_ret _ dd2 (blkN_two rfl rfl hg.1.1 (u02.blocks _ hg.1.2) hg.2.1 (u02.blocks _ hg.2.2)))).mono
        fun o g3 h => ?_
      obtain ⟨⟨rfl, u, b', -⟩, t⟩ := h
      exact ⟨u, u.drop.trans dd2, b', OkUp.up t k2 u.frOff (by fbany)⟩
    | done =>
      refine Ret.bind (hl (doneBlocks_ret dd2)) fun x g3 h3 => ?_
      obtain ⟨o0, o1⟩ := x
      obtain ⟨h3, t3⟩ := h3
      refine (hl (emit_ret _ h3.2.1 (blkN_two rfl rfl rfl h3.2.2.1 rfl h3.2.2.2))).mono fun o g4 h => ?_
      obtain ⟨⟨rfl, u, b', -⟩, t⟩ := h
      exact ⟨h3.1.trans u, u.drop.trans h3.2.1, b', OkUp.up t (OkUp.up t3 k2 h3.1.frOff (by fbany)) u.frOff (by fbany)⟩
    | next laz th =>
      have hn : NOK π (gen g2) ⟨laz, th⟩ := NOK.up (nex := ⟨laz, th⟩) hg u02
      refine Ret.bind (hc π ⟨laz, th⟩ g2 dd2 hn k2) fun a g3 h3 => ?_
      obtain ⟨u3, d3, hc3, -, k3⟩ := h3
      cases a with
      | none =>
        simp only
        rw [if_pos hn.args]
        refine (hl (emit_ret _ d3 (blkN_hop (th := jmp0 th.there) rfl (u3.blocks _ hn.th)))).mono fun o g4 h => ?_
        obtain ⟨⟨rfl, u, b', -⟩, t⟩ := h
        exact ⟨u3.trans u, u.drop.trans d3, b', OkUp.up t k3 u.frOff (by fbany)⟩
      | some x =>
        obtain ⟨r, o⟩ := x
        refine Ret.bind (hl (forl_ret r o d3 (hc3 r o rfl))) fun zo g4 h4 => ?_
        obtain ⟨z, o'⟩ := zo
        obtain ⟨h4, t4⟩ := h4
        refine (hl (emit_ret _ h4.2.1 (blkN_two rfl rfl rfl h4.2.2.1 rfl h4.2.2.2))).mono fun o g5 h => ?_
        obtain ⟨⟨rfl, u, b', -⟩, t⟩ := h
        exact ⟨(u3.trans h4.1).trans u, u.drop.trans h4.2.1, b', OkUp.up t (OkUp.up t4 k3 h4.1.frOff (by fbany)) u.frOff (by fbany)⟩
  obtain ⟨u3, d3, b3, k3⟩ := h3
  have l3 := u3.re
  have f3 := (u02.trans u3).below hf
  have x3 := (u02.trans u3).bgx hx
  exact (tailT hl (rp := rp) (Lp := ofSure (lazyReg (gen g).re)) hp hhp d3 f3 x3
    (hq π (CGoalL.next (ofSure (lazyReg (gen g1).re)) (jmp0 o)) region g3 d3 f3 x3
      (show NOK π (gen g3) ⟨_, _⟩ from ⟨rfl, b3, lok_ofSure (sok_reg (by omega)), ntat_ofSure _ _⟩) k3)
    (lok_ofSure (sok_reg (by omega))) (fun _ _ => ntat_ofSure _ _)).mono fun nex g' h => Post.trans0 (UpW.of_up (u02.trans u3) π) h

/-- **The case `%6` under `%done` / `%pick`** (the text does not look at the goal; `%next` is
`SixT`): the fork's pair is given to the NEW yes label. -/
theorem n6G_ret (hl : LiftRet lf) {fin : NextL S → Lazy S → StateT σ Option (NextL S)} (hfin : FinRet fin)
    {cod : Bell → Option Bool} {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} {p : Nomm}
    (hp : RunT rp) (hq : RunT rq) (hr : RunT rr) (hhp : (hinted cod p).isSome = true) :
    RunT (Raw.n6G lf cod fin rp rq rr p) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n6G
  refine Ret.bind (hr π goal region g hd hf hx hg hok) fun nex1 g1 h1 => ?_
  obtain ⟨π1, w1, d1, n1, k1, -⟩ := h1
  refine Ret.bind (hq π1 goal region g1 d1 (w1.1.below hf) (w1.1.bgx hx) (hg.upw w1) k1) fun nex0 g2 h2 => ?_
  obtain ⟨π2, w2, d2, n0, k2, -⟩ := h2
  have n1' := n1.upw w2
  refine Ret.bind (hl (emit_ret _ d2 (blkN_hop n0.args n0.th))) fun yes g3 h3 => ?_
  obtain ⟨⟨rfl, u3, b3, r3, bo3, t3, e3, -⟩, s3⟩ := h3
  -- the two blocks are tagged after they are made: `ok` off them (track W20)
  have k3 := s3.grow k2 u3.frOff (by fbany)
  have d3 := u3.drop.trans d2
  refine Ret.bind (hl (emit_ret _ d3 (blkN_hop n1'.args (u3.blocks _ n1'.th)))) fun nuh g4 h4 => ?_
  obtain ⟨⟨rfl, u4, b4, r4, bo4, t4, e4, ne4⟩, s4⟩ := h4
  have k4 : ok (AddL Δ (gen g2).bo (gen g4).bo) g4 := ok_addL_trans u3.bo (s4.grow k3 u4.frOff (by fbany))
  have d4 := u4.drop.trans d3
  refine Ret.bind (hl ((setTag_ret (gen g2).bo region (gen g4)).spec fun _ _ e =>
    setTag_frOff (E := fun x => (gen g2).bo ≤ x ∧ x < (gen g4).bo) e ⟨Nat.le_refl _, by omega⟩)) fun _ g5 h5 => ?_
  obtain ⟨⟨⟨u5', r5, bo5, t5, e5, -⟩, F5⟩, s5⟩ := h5
  have k5 : ok (AddL Δ (gen g2).bo (gen g4).bo) g5 := ok_mono (s5 k4 (fun _ h => Or.inr h) F5
    fun x e => FB.setTag' _ (Or.inl ⟨Nat.le_refl _, by omega⟩) _ x _ e) fun _ h => Or.inl h
  have u25 : Up (gen g2) (gen g5) := u5' (gen g2) (u3.trans u4) (Nat.le_refl _) (by omega)
  have d5 := u25.drop.trans d2
  refine Ret.bind (hl ((setTag_ret (gen g3).bo region (gen g5)).spec fun _ _ e =>
    setTag_frOff (E := fun x => (gen g2).bo ≤ x ∧ x < (gen g4).bo) e ⟨by omega, by omega⟩)) fun _ g6 h6' => ?_
  obtain ⟨⟨⟨u6', r6, bo6, t6, e6, m6⟩, F6⟩, s6⟩ := h6'
  have k6 : ok Δ g6 := ok_mono (s6 k5 (fun _ h => Or.inr h) F6
    fun x e => FB.setTag' _ (Or.inl ⟨by omega, by omega⟩) _ x _ e) fun _ h => Or.inl (Or.inl h)
  have u26 : Up (gen g2) (gen g6) := u6' (gen g2) u25 (by omega) (by omega)
  have d6 := u26.drop.trans d2
  rw [if_neg (not_not_intro n0.args), if_neg (not_not_intro n1.args)]
  obtain ⟨π3, hy3, hlt3⟩ : ∃ π3 : Nat → Nat, π3 (gen g2).bo = (gen g3).bo ∧ ∀ o, o < (gen g2).bo → π3 o = π2 o :=
    ⟨fun k => if k = (gen g2).bo then (gen g3).bo else π2 k, by simp, fun o ho => by simp [Nat.ne_of_lt ho]⟩
  have w26 : UpW (gen g2) π2 (gen g6) π3 := ⟨u26, hlt3⟩
  have tY : HasT (gen g6) (gen g2).bo := m6 _ (t5 d4)
  have eY : HoonMap.get (gen g6).blocks (gen g2).bo = some ⟨[], [], Termin.hop nex0.th⟩ := by
    rw [e6, e5, ne4 _ (by omega)]; exact e3
  have labY : Lab (gen g6) (gen g2).bo := ⟨by unfold HasB; rw [eY]; rfl, tY, by omega, ⟨_, eY, rfl, _, rfl⟩⟩
  have labN : Lab (gen g6) (gen g3).bo :=
    lab_new (g := gen g3) (g1 := gen g4) (g2 := gen g6) e4 bo4 (by rw [e6, e5]) (by omega) (t6 d5)
  exact (sixTailT hl hfin hp hhp d6 ((w1.1.trans (w2.1.trans u26)).below hf) ((w1.1.trans (w2.1.trans u26)).bgx hx) labY labN hy3.symm (n0.laz.upw w26)
    (n1'.laz.upw w26) k6).mono fun nex g' h => Post.trans0 ((w1.trans w2).trans w26) h

/-- **The case `%7`** (no step of its own). -/
theorem n7T {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) (hq : RunT rq) :
    RunT (fun goal region => rq goal region >>= fun nex => rp nex.goal region) := by
  intro Δ π goal region g hd hf hx hg hok
  refine Ret.bind (hq π goal region g hd hf hx hg hok) fun nex g1 h1 => ?_
  obtain ⟨π1, w1, d1, n1, k1, e1⟩ := h1
  exact (hp π1 nex.goal region g1 d1 (w1.1.below hf) (w1.1.bgx hx) n1 k1).mono fun nex' g' h =>
    Post.trans w1 (fun y hy => by cases hy; exact e1) h

/-- **The case `%10`.** -/
theorem n10G_ret (hl : LiftRet lf) {cod : Bell → Option Bool} {rv rq : CGoalL S → List Nat → StateT σ Option (NextL S)}
    {a : Nat} {v q : Nomm} (ha : a ≠ 0) (hv : RunT rv) (hq : RunT rq) (hhv : (hinted cod v).isSome = true)
    (hhq : (hinted cod q).isSome = true) : RunT (Raw.n10G lf cod rv rq a v q) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n10G
  refine Ret.bind (hl (simpleNextL_ret hd hg)) fun next g1 h1 => ?_
  obtain ⟨⟨u1, d1, n1, -⟩, t1⟩ := h1
  have k1 := OkUp.up t1 hok u1.frOff (by fbany)
  refine Ret.bind (hl (intoN_ret ha d1 n1)) fun x g2 h2 => ?_
  obtain ⟨don, rec, o⟩ := x
  obtain ⟨⟨u2, d2, ld, lr, bo, ed, er, eo⟩, t2⟩ := h2
  have k2 := OkUp.up t2 k1 u2.frOff (fb_intoL fun e he => Or.inr ((lok_nodes n1.laz).2 e he).2)
  refine Ret.bind (hl (pastL_ret (nex := ⟨rec, jmp0 o⟩) d2 ⟨rfl, bo, lr, ntat_eb er (Nat.le_of_eq eo.symm)⟩ hhv))
    fun nexR g3 h3 => ?_
  obtain ⟨⟨u3, d3, n3, o3⟩, t3⟩ := h3
  have f3 := ((u1.trans u2).trans u3).below hf
  have x3 := ((u1.trans u2).trans u3).bgx hx
  -- (a-w): the done need's entries are below the `+into` block, the target is that block or new
  have nt3 : NTat don nexR.th.there :=
    ntat_eb ed (o3.elim (fun h => Nat.le_of_eq (h.trans eo).symm) fun h => Nat.le_trans u2.bo h)
  exact (tailT hl (rp := rq) (Lp := nexR.laz) hq hhq d3 f3 x3
    (hv π (CGoalL.next don nexR.th) region g3 d3 f3 x3
      (show NOK π (gen g3) ⟨_, _⟩ from ⟨n3.args, n3.th, ld.up u3, nt3⟩) (OkUp.up t3 k2 u3.frOff (by fbany)))
    n3.laz (fun x hx => by rw [show x = _ from hx]; exact n3.nt)).mono fun nex g' h => Post.trans0 (UpW.of_up ((u1.trans u2).trans u3) π) h

/-- **The case `%11` static.** -/
theorem n11sG_ret (hl : LiftRet lf) {snd : Nomm → NeedOrd → Bool} {rq : CGoalL S → List Nat → StateT σ Option (NextL S)}
    {tag : Nat} {q : Nomm} {body : Noun} (hq : RunT rq) : RunT (Raw.n11sG lf snd rq tag q body) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n11sG
  split
  · exact hq π goal region g hd hf hx hg hok
  · refine Ret.bind (hl (simpleNextL_ret hd hg)) fun nex g1 h1 => ?_
    obtain ⟨⟨u1, d1, n1, -⟩, t1⟩ := h1
    have k1 := OkUp.up t1 hok u1.frOff (by fbany)
    refine Ret.bind (hl (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1)) fun nex' g2 h2 => ?_
    obtain ⟨⟨u2, d2, n2⟩, t2⟩ := h2
    refine (hintFrameT hl (rq := rq) hq d2 ((u1.trans u2).below hf) ((u1.trans u2).bgx hx) n2 _ _
      (fun π' g' nexFol prol w d' n' rt b' k' => ?_) (OkUp.up t2 k1 u2.frOff (by fbany))).mono
      fun nex g' h => Post.trans0 (UpW.of_up (u1.trans u2) π) h
    exact Ret.pure (Post.of_up ⟨Up.refl _, d', ⟨rfl, b', n'.laz, ntat_none rt _⟩, ok_mono k' fun _ => Or.inl,
      EntNI.same rfl fun _ => rfl⟩)

/-- **The case `%11` dynamic.** -/
theorem n11dG_ret (hl : LiftRet lf) {cod : Bell → Option Bool} {snd : Nomm → NeedOrd → Bool}
    {rh rq : CGoalL S → List Nat → StateT σ Option (NextL S)} {tag : Nat} {h q : Nomm} {body : Noun}
    (hh : RunT rh) (hq : RunT rq) (hhh : (hinted cod h).isSome = true) :
    RunT (Raw.n11dG lf cod snd rh rq tag h q body) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n11dG
  split
  · refine Ret.bind (hq π goal region g hd hf hx hg hok) fun nexFol g1 h1 => ?_
    obtain ⟨π1, w1, d1, n1, k1, e1⟩ := h1
    split
    · exact Ret.pure ⟨π1, w1, d1, n1, k1, e1⟩
    · refine Ret.bind (hl (pastL_ret d1 n1 hhh)) fun nexFol' g2 h2 => ?_
      obtain ⟨⟨u2, d2, n2, -⟩, t2⟩ := h2
      exact (runCopyT hl (Lp := ofSure Sure.bunt) (th := nexFol'.th) hh d2 ((w1.1.trans u2).below hf) ((w1.1.trans u2).bgx hx)
        ⟨n2.args, n2.th, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩ n2.laz (OkUp.up t2 k1 u2.frOff (by fbany))).mono
        fun nex g' h => Post.trans0 (w1.trans (UpW.of_up u2 π1)) h
  · refine Ret.bind (hl (simpleNextL_ret hd hg)) fun nex g1 h1 => ?_
    obtain ⟨⟨u1, d1, n1, -⟩, t1⟩ := h1
    have k1 := OkUp.up t1 hok u1.frOff (by fbany)
    refine Ret.bind (hl (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1)) fun nex' g2 h2 => ?_
    obtain ⟨⟨u2, d2, n2⟩, t2⟩ := h2
    have k2 := OkUp.up t2 k1 u2.frOff (by fbany)
    refine Ret.bind (hl (ret_re' (gen g2))) fun toke g3 h3 => ?_
    obtain ⟨⟨rfl, u3, r3, d3⟩, t3⟩ := h3
    have f3 := ((u1.trans u2).trans u3).below hf
    have x3 := ((u1.trans u2).trans u3).bgx hx
    refine (hintFrameT hl (rq := rq) hq (d3.trans d2) f3 x3 (n2.up u3) _ _
      (fun π' g' nexFol prol w d' n' rt b' k' => ?_) (OkUp.up t3 k2 u3.frOff (by fbany))).mono
      fun nex g' h => Post.trans0 (UpW.of_up ((u1.trans u2).trans u3) π) h
    exact runCopyT hl (Lp := ofSure (lazyReg (gen g2).re)) (th := jmp0 prol) hh d' (w.1.below f3) (w.1.bgx x3)
      ⟨rfl, b', lok_ofSure (sok_reg (by have := w.1.re; omega)), ntat_ofSure _ _⟩ n'.laz (ok_mono k' fun _ => Or.inl)

/-- **The case `%12`.** -/
theorem n12G_ret (hl : LiftRet lf) {cod : Bell → Option Bool} {kf : NextL S → StateT σ Option (Nat × Nat)}
    (hk : KerfRet kf) {rp rq : CGoalL S → List Nat → StateT σ Option (NextL S)} {p : Nomm} (hp : RunT rp)
    (hq : RunT rq) (hhp : (hinted cod p).isSome = true) : RunT (Raw.n12G lf cod kf rp rq p) := by
  intro Δ π goal region g hd hf hx hg hok
  unfold Raw.n12G
  refine Ret.bind (hl (simpleNextL_ret hd hg)) fun nex g1 h1 => ?_
  obtain ⟨⟨u1, d1, n1, -⟩, t1⟩ := h1
  have k1 := OkUp.up t1 hok u1.frOff (by fbany)
  refine Ret.bind (hk π nex g1 d1 n1 k1) fun x g2 h2 => ?_
  obtain ⟨out, pro⟩ := x
  obtain ⟨u2, d2, b2, -, k2⟩ := h2
  refine Ret.bind (hl (ret_re' (gen g2))) fun rPath g3 h3 => ?_
  obtain ⟨⟨rfl, u3, r3, d3⟩, t3⟩ := h3
  have k3 := OkUp.up t3 k2 u3.frOff (by fbany)
  refine Ret.bind (hl (ret_re' (gen g3))) fun rRef g4 h4 => ?_
  obtain ⟨⟨rfl, u4, r4, d4⟩, t4⟩ := h4
  have k4 := OkUp.up t4 k3 u4.frOff (by fbany)
  have dd4 : (gen g4).drop = false := d4.trans (d3.trans d2)
  refine Ret.bind (hl (emit_ret _ dd4 (blkN_hop rfl ((u3.trans u4).blocks _ b2)))) fun o g5 h5 => ?_
  obtain ⟨⟨rfl, u5, b5, r5, -⟩, t5⟩ := h5
  have d5 := u5.drop.trans dd4
  have f5 := ((((u1.trans u2).trans u3).trans u4).trans u5).below hf
  have x5 := ((((u1.trans u2).trans u3).trans u4).trans u5).bgx hx
  exact (tailT hl (rp := rp) (Lp := ofSure (lazyReg (gen g3).re)) hp hhp d5 f5 x5
    (hq π (CGoalL.next (ofSure (lazyReg (gen g2).re)) (jmp0 (gen g4).bo)) region g5 d5 f5 x5
      (show NOK π (gen g5) ⟨_, _⟩ from ⟨rfl, b5, lok_ofSure (sok_reg (by omega)), ntat_ofSure _ _⟩) (OkUp.up t5 k4 u5.frOff (by fbany)))
    (lok_ofSure (sok_reg (by omega))) (fun _ _ => ntat_ofSure _ _)).mono
    fun nex g' h => Post.trans0 (UpW.of_up ((((u1.trans u2).trans u3).trans u4).trans u5) π) h

end Lift

#check @consG_ret
#check @n3G_ret
#check @n4G_ret
#check @n5G_ret
#check @n6G_ret
#check @n7T
#check @n10G_ret
#check @n11sG_ret
#check @n11dG_ret
#check @n12G_ret
#check @sixTailT
#check @colRet_M
#check @finRet_M

/-! ## `runLCHR` is the texts at the identity (`rfl`, as `Raw.runLCH_eq_consG`, ...) -/

section EqsR
variable (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) (sup : Option Nomm) (region : List Nat)

theorem runLCHR_eq_consG (p q : Nomm) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.cons p q) goal region =
      Raw.consG (fun m => m) env.cod (runLCHR env snd mono sup p) (runLCHR env snd mono sup q) p q goal region := rfl

theorem runLCHR_eq_n3G (p : Nomm) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n3 p) goal region =
      Raw.n3G (fun m => m) collapseLazyAtomL (runLCHR env snd mono sup p) goal region := by
  cases goal <;> rfl

theorem runLCHR_eq_n4G (p : Nomm) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n4 p) goal region =
      Raw.n4G (fun m => m) collapseLazyAtomL (runLCHR env snd mono sup p) goal region := by
  cases goal <;> rfl

theorem runLCHR_eq_n5G (p q : Nomm) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n5 p q) goal region =
      Raw.n5G (fun m => m) env.cod collapseLazyAtomL (runLCHR env snd mono sup p) (runLCHR env snd mono sup q) p goal
        region := rfl

theorem runLCHR_eq_n6G (p q r : Nomm) (goal : CGoalL S) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n6 p q r) goal region =
      Raw.n6G (fun m => m) env.cod Raw.finM (runLCHR env snd mono sup p) (runLCHR env snd mono sup q)
        (runLCHR env snd mono sup r) p goal region := by
  cases goal with
  | next laz th => exact absurd rfl (hg laz th)
  | pick z o => rfl
  | done => rfl

theorem runLCHR_eq_n10G (a : Nat) (v q : Nomm) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n10 a v q) goal region =
      Raw.n10G (fun m => m) env.cod (runLCHR env snd mono sup v) (runLCHR env snd mono sup q) a v q goal region := rfl

theorem runLCHR_eq_n11sG (tag : Nat) (q : Nomm) (body : Noun) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n11s tag q body) goal region =
      Raw.n11sG (fun m => m) snd (runLCHR env snd mono sup q) tag q body goal region := rfl

theorem runLCHR_eq_n11dG (tag : Nat) (h q : Nomm) (body : Noun) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n11d tag h q body) goal region =
      Raw.n11dG (fun m => m) env.cod snd (runLCHR env snd mono sup h) (runLCHR env snd mono sup q) tag h q body goal
        region := rfl

theorem runLCHR_eq_n12G (p q : Nomm) (goal : CGoalL S) :
    runLCHR (Map := Map) env snd mono sup (Nomm.n12 p q) goal region =
      Raw.n12G (fun m => m) env.cod kerf (runLCHR env snd mono sup p) (runLCHR env snd mono sup q) p goal region := rfl

end EqsR

/-- **`+mede` returns a fresh label** (track W21): the block it emits, then only ops in front of
bodies. -/
theorem medeL_newE {th : Jmp} {som : Noun} {laz : Lazy S} {g g' : Gen Map} {o : Nat} (hd : g.drop = false)
    (hb : BlkN g ⟨[], [], Termin.hop th⟩) (e : (medeL th som laz : CM Map Nat) g = some (o, g')) : NewE g o g' := by
  unfold medeL at e
  obtain ⟨o1, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, -, -, -, -, -, b1, n1⟩ := (emit_ret _ hd hb).at e1
  obtain ⟨t, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e2 : some (g1, g1) = some (t, g2)))
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact newE_emitted hb b1 n1
  · obtain ⟨u, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact (newE_emitted hb b1 n1).quiet ((qm_walkLazy (fun o s => QM.bind' (qm_sureRequireLook s)
      fun ned => qm_medeLoop o som ned) _ _).q _ _ _ e3)

/-- **The run returns and keeps the invariant**, at every `env`, `snd`, `mono`, `sup`, on a nomm
with `RunPre`, given the case `%6` under `%next` (`SixT`): from a state in `%run` mode and a good
goal, a `Post`. -/
theorem runLCHR_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) (h6 : SixT S Map env snd mono) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd mono sup nm →
      RunT (runLCHR (S := S) (Map := Map) env snd mono sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_consG]
    exact consG_ret liftRet_id (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1) (hinted_some q sup hpre.2)
      π goal region g hd hf hx hg hok
  | n0 ax =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    unfold runLCHR runLCHG runLCX
    by_cases h0 : ax = 0
    · rw [if_pos h0]
      refine (bombL_ret _ hd fun x e => ?_).mono fun nex g' h => Post.of_up ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.ent⟩
      cases goal with
      | next laz th => cases e; exact (show NOK π g ⟨laz, th⟩ from hg).th
      | pick z o => cases e
      | done => cases e
    · rw [if_neg h0]
      refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1, e1⟩ := h1
      by_cases h1' : ax = 1
      · rw [if_pos h1']
        exact Ret.pure (Post.of_up ⟨u1, d1, n1, trivial, e1⟩)
      · rw [if_neg h1']
        obtain ⟨l', e, w⟩ := fromL_wf (axe := ax) (by omega) nex.laz n1.laz
        simp only [e]
        exact Ret.pure (Post.of_up ⟨u1, d1, ⟨n1.args, n1.th, w, fromL_ntat (by omega) n1.laz e n1.nt⟩, trivial, e1⟩)
  | n1 k =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    unfold runLCHR runLCHG runLCX
    cases goal with
    | done =>
      refine Ret.bind (ret_re' g) fun r g1 e => ?_
      obtain ⟨rfl, u0, r1, d0⟩ := e
      have hb : BlkN g1 ⟨[], [Pole.imm k g.re], Termin.don g.re⟩ := by blk
      refine Ret.bind (emit_ret _ (d0.trans hd) hb) fun o g2 h2 => ?_
      obtain ⟨rfl, u2, b2, r2, -, -, e2, n2⟩ := h2
      exact Ret.pure (Post.of_up ⟨u0.trans u2, u2.drop.trans (d0.trans hd), ⟨rfl, b2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩, trivial,
        ((newE_emitted hb e2 n2).pre u0).ent⟩)
    | pick z o =>
      simp only
      split
      · exact Ret.pure (Post.of_up ⟨Up.refl g, hd, ⟨hg.1.1, hg.1.2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩, trivial,
          EntNI.same rfl fun _ => Or.inl rfl⟩)
      · split
        · exact Ret.pure (Post.of_up ⟨Up.refl g, hd, ⟨hg.2.1, hg.2.2, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩, trivial,
            EntNI.same rfl fun _ => Or.inr rfl⟩)
        · exact (bombL_ret _ hd (fun _ e => by cases e)).mono fun nex g' h =>
            Post.of_up ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.ent⟩
    | next laz th =>
      have hn : NOK π g ⟨laz, th⟩ := hg
      have hm := medeN_ret liftRet_id walkRet_lazy crashNeed_ret (nex := ⟨laz, th⟩) k hd hn (hasGen_ok Δ g)
      rw [← medeL_eqT] at hm
      refine Ret.bind (hm.spec fun o g1 e => medeL_newE hd (blkN_hop hn.args hn.th) e) fun o g1 h1 => ?_
      exact Ret.pure (Post.of_up ⟨h1.1.1, h1.1.2.1, ⟨rfl, h1.1.2.2.1, lok_ofSure (sok_bunt _), ntat_ofSure _ _⟩, trivial, h1.2.ent⟩)
  | n2 p q info ihp ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    unfold runLCHR runLCHG runLCX
    exact callLMR_ret (ihp sup hpre.2.1) (ihq sup hpre.2.2) (hinted_some p sup hpre.2.1) hpre.1 hd hf hx hg
  | n3 p ihp =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_n3G]
    exact n3G_ret liftRet_id colRet_M (ihp sup hpre) π goal region g hd hf hx hg hok
  | n4 p ihp =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_n4G]
    exact n4G_ret liftRet_id colRet_M (ihp sup hpre) π goal region g hd hf hx hg hok
  | n5 p q ihp ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_n5G]
    exact n5G_ret liftRet_id colRet_M (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      π goal region g hd hf hx hg hok
  | n6 p q r ihp ihq ihr =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    have hpre' := hpre
    rw [RunPre] at hpre
    have hp : RunT _ := ihp sup hpre.1
    have hq : RunT _ := ihq sup hpre.2.1
    have hr : RunT _ := ihr sup hpre.2.2
    have hhp := hinted_some p sup hpre.1
    cases goal with
    | next laz th => exact h6 sup p q r hpre' hp hq hr π _ _ region g hd hf hx hg
    | pick z o =>
      rw [runLCHR_eq_n6G _ _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_id finRet_M hp hq hr hhp π _ region g hd hf hx hg hok
    | done =>
      rw [runLCHR_eq_n6G _ _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_id finRet_M hp hq hr hhp π _ region g hd hf hx hg hok
  | n7 p q ihp ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    exact n7T (ihp sup hpre.1) (ihq (some p) hpre.2) π goal region g hd hf hx hg hok
  | n10 a v q ihv ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_n10G]
    exact n10G_ret liftRet_id hpre.1 (ihv sup hpre.2.1) (ihq sup hpre.2.2) (hinted_some v sup hpre.2.1)
      (hinted_some q sup hpre.2.2) π goal region g hd hf hx hg hok
  | n11s tag q body ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_n11sG]
    exact n11sG_ret liftRet_id (ihq sup hpre) π goal region g hd hf hx hg hok
  | n11d tag h q body ihh ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_n11dG]
    exact n11dG_ret liftRet_id (ihh sup hpre.1) (ihq sup hpre.2) (hinted_some h sup hpre.1) π goal region g hd hf hx hg hok
  | n12 p q ihp ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    rw [runLCHR_eq_n12G]
    exact n12G_ret liftRet_id kerfRet_M (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      π goal region g hd hf hx hg hok
  | mean p b q body k ihp ihq =>
    intro sup hpre Δ π goal region g hd hf hx hg hok
    rw [RunPre] at hpre
    have hp : RunT _ := ihp sup hpre.2.1
    have hq : RunT _ := ihq sup hpre.2.2
    unfold runLCHR runLCHG runLCX
    split
    · rename_i hk
      rw [if_pos (hpre.1.1 hk)]
      refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1, -⟩ := h1
      refine Ret.bind (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1) fun nex' g2 h2 => ?_
      obtain ⟨u2, d2, n2⟩ := h2
      refine Ret.bind (ret_re' g2) fun toke g3 h3 => ?_
      obtain ⟨rfl, u3, r3, d3⟩ := h3
      have f3 := ((u1.trans u2).trans u3).below hf
      have x3 := ((u1.trans u2).trans u3).bgx hx
      refine (hintFrameT liftRet_id (rq := runLCHR env snd mono sup q) hq (d3.trans d2) f3 x3 (n2.up u3) _ _
        (fun π' g' nexFol prol w d' n' rt b' _ => ?_) trivial).mono
        fun nex g' h => Post.trans0 (UpW.of_up ((u1.trans u2).trans u3) π) h
      exact runCopyT liftRet_id (Lp := ofSure (lazyReg g2.re)) (th := jmp0 prol) hp d' (w.1.below f3) (w.1.bgx x3)
        ⟨rfl, b', lok_ofSure (sok_reg (by have := w.1.re; simp only [hasGen_gen] at this ⊢; omega)), ntat_ofSure _ _⟩ n'.laz trivial
    · rename_i n hk
      refine Ret.bind (needOrdAllocRegs_ret NeedOrd.none g trivial) fun subNed g0 h0 => ?_
      obtain ⟨o0, nb0, -⟩ := h0
      have d0 := o0.up.drop.trans hd
      refine Ret.bind (simpleNextL_ret d0 (hg.upw (UpW.of_up o0.up π))) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1, -⟩ := h1
      refine Ret.bind (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1) fun nex' g2 h2 => ?_
      obtain ⟨u2, d2, n2⟩ := h2
      have f2 := ((o0.up.trans u1).trans u2).below hf
      have x2 := ((o0.up.trans u1).trans u2).bgx hx
      refine (hintFrameT liftRet_id (rq := runLCHR env snd mono sup q) hq d2 f2 x2 n2 _ _
        (fun π' g' nexFol prol w d' n' rt b' _ => ?_) trivial).mono
        fun nex g' h => Post.trans0 (UpW.of_up ((o0.up.trans u1).trans u2) π) h
      have hs : snd p NeedOrd.none = true := hpre.1.2 (by rw [hk]; rfl)
      simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact runCopyT liftRet_id (Lp := ofSure ⟨subNed, HoonSet.empty⟩) (th := jmp0 prol) hp d' (w.1.below f2) (w.1.bgx x2)
        ⟨rfl, b', lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y),
          nb0.mono (by have := w.1.re; have := u1.re; have := u2.re; simp only [hasGen_gen] at *; omega)⟩, ntat_ofSure _ _⟩ n'.laz trivial

/-- The empty state is in `%run` mode. -/
theorem gen0_drop : (gen0 : Gen Map).drop = false := rfl

/-- The empty state has no block and no tag. -/
theorem gen0_below : Below (gen0 : Gen Map) := fun o h => by
  unfold HasT HasB at h
  simp [gen0, HoonMap.get_empty] at h

theorem bg_gen0 : BG (gen0 : Gen Map) :=
  ⟨by simp [gen0], fun o b e => by simp [gen0, HoonMap.get_empty] at e⟩

theorem gx_gen0 : GX (gen0 : Gen Map) :=
  ⟨fun o o1 lo => by simp [gen0] at lo; omega,
    fun x => Acc.intro x fun y hy => by
      obtain ⟨j, ej, -⟩ := hy
      simp [gen0, HoonMap.get_empty] at ej⟩

/-- The empty state has the complete block graph (track W28g: where the top run starts). -/
theorem bgx_gen0 : BGX (gen0 : Gen Map) := ⟨bg_gen0, gx_gen0⟩

/-- **The top run returns a result that `+kerf` takes** (`KerfPre`): the run on `%done` from the
empty state, on a nomm with `RunPre`, given the case `%6` under `%next`. -/
theorem runLCHR_kerfPre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) (h6 : SixT S Map env snd mono)
    {nm : Nomm} (hpre : RunPre env snd mono Option.none nm) :
    ∃ (nex : NextL S) (g1 : Gen Map),
      runLCHR env snd mono Option.none nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) ∧ KerfPre g1 nex := by
  obtain ⟨nex, g1, e, π', -, d, n, -⟩ :=
    runLCHR_ret env snd mono h6 nm Option.none hpre (Δ := fun _ => False) (fun o => o) CGoalL.done [] gen0 gen0_drop
      gen0_below bgx_gen0 trivial trivial
  exact ⟨nex, g1, e, d, (lok_nodes n.laz).1, (lok_nodes n.laz).2, n.args, n.th⟩

/-! ## The case `%6` under `%next`, by its phases -/

/-- `+copy` of each need of a list, at the invariant: the `next` itself, or a fresh label (track
W21). -/
theorem copyAll_ret : ∀ (bys : List (Lazy S)) {π : Nat → Nat} {g : Gen Map} {nex : NextL S}, g.drop = false →
    NOK π g nex → (∀ b ∈ bys, LOK π g b) →
    Ret (copyAll nex bys : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex' ∧
      ((nex' = nex ∧ g' = g) ∨ NewE g nex'.th.there g')
  | [], π, g, nex, hd, hn, _ => by unfold copyAll; exact Ret.pure ⟨Up.refl g, hd, hn, Or.inl ⟨rfl, rfl⟩⟩
  | b :: rest, π, g, nex, hd, hn, hb => by
    unfold copyAll
    refine Ret.bind (copyN_ret hd hn (hb b List.mem_cons_self)) fun nex1 g1 h1 => ?_
    refine (copyAll_ret rest h1.2.1 h1.2.2.1 (fun b' hb' => (hb b' (List.mem_cons_of_mem _ hb')).up h1.1)).mono
      fun nex' g' h => ⟨h1.1.trans h.1, h.2.1, h.2.2.1, Or.inr ?_⟩
    rcases h.2.2.2 with ⟨rfl, rfl⟩ | h'
    · exact h1.2.2.2
    · exact h'.pre h1.1

/-- (track W27c) **`copyAll` writes no untagged old block** where it starts from a good need and
good needs to copy (`copyAll_ret`): each `+copy` writes at its fresh block and at the entries of the
need it copies into, tagged (`LOK`).  The body frame of the step for `OkUp` at the run (no `FB`:
the entries of the needs between are known along the run only). -/
theorem frB_copyAll : ∀ (bys : List (Lazy S)) {π : Nat → Nat} {g : Gen Map} {nex nex' : NextL S} {g' : Gen Map},
    (copyAll nex bys : CM Map (NextL S)) g = some (nex', g') → g.drop = false → NOK π g nex →
    (∀ b ∈ bys, LOK π g b) → FrB (fun _ => False) g g'
  | [], π, g, nex, nex', g', e, _, _, _ => by
    unfold copyAll at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact FrB.refl _ _
  | b :: rest, π, g, nex, nex', g', e, hd, hn, hb => by
    unfold copyAll at e
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e
    have h1 := (copyN_ret hd hn (hb b List.mem_cons_self)).at e1
    have f1 : FrB (fun _ => False) g g1 := FrB.tagged
      ((fb_copyL (E := fun x => False ∨ HasT g x) fun e he => Or.inr ((lok_nodes hn.laz).2 e he).2) g nex1 g1 e1)
    exact f1.trans (frB_copyAll rest e2 h1.2.1 h1.2.2.1 fun b' hb' => (hb b' (List.mem_cons_of_mem _ hb')).up h1.1)
      fun _ h _ => h

/-- **Phase L**: `+leap` returns on a well-formed need, what it returns is well-formed (the rest
and each part's need), and a second `+leap` of the rest finds nothing (`leap_twice`: the fuel). -/
def LeapOK (S : Type) [HoonSet S] (q r : Nomm) : Prop :=
  ∀ (k : Nat) (Pl : Nat → Prop) (π : Nat → Nat) (laz : Lazy S), LWf (SOK k) Pl π laz →
    ∃ res, leap laz q r = some res ∧ ∀ rest bys, res = some (rest, bys) →
      LWf (SOK k) Pl π rest ∧ (∀ b ∈ bys, LWf (SOK k) Pl π b) ∧ leap rest q r = some Option.none

/-! ## `%6` under `%next` over a lift (track W11)

The three texts of `%6` under `%next` (`sixNextForkC`, `sixNextSimpleC`, `sixNextLC` of `CM`;
`sixNextForkCS`, `sixNextSimpleCS`, `sixNextLCS` of `CMS`) are one text each over a lift `lf`, the
reader of the soft test `ws` (`fun k => k noSoft`; `withSoft`), the unsound test of `+soft-fork`
`uns`, `+kerf` `kf`, `+lazy-shut` `shut` and the tail `fin` (`Raw.finM`; `Raw.finS`).  Phases S
and F and the fuel are proved once over them (`sixSimpleT`, `sixForkT`, `sixT_of`,
`RunTotalSix.lean`). -/

section SixText
variable {σ : Type}

/-- Phase F over a lift and `+lazy-shut`. -/
def sixNextForkT (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (shut : Nat → Lazy S → StateT σ Option (Lazy S))
    (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)) (p : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) : StateT σ Option (NextL S) := do
  let rCond ← lf re
  let (g0, g1) ← lf (forkL ⟨laz, th⟩ rCond)
  let rid ← lf idM
  let rb := rid :: region
  let condBefore ← lf getCond
  let nex1 ← rr (CGoalL.next g1.laz g1.th) rb
  let condBetween ← lf getCond
  let nex0 ← rq (CGoalL.next g0.laz g0.th) rb
  let (lazy, yes, nuh) ← lf (sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween)
  let lazy ← lf (liftO (pastFork cod lazy p))
  let o ← lf (emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩)
  let lazy ← shut o lazy
  let nexCond ← rp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  lf (copyL nexCond lazy)

/-- Phase S over a lift and the tail of `%6`. -/
def sixNextSimpleT (lf : ∀ {α : Type}, CM Map α → StateT σ Option α) (fin : NextL S → Lazy S → StateT σ Option (NextL S))
    (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)) (p : Nomm)
    (laz : Lazy S) (th : Jmp) (region : List Nat) : StateT σ Option (NextL S) := do
  let o0 ← lf oo
  let o1 ← lf oo
  let (s0, s1) ← lf (forkSure laz.sure th.there o0 o1)
  let rid ← lf idM
  let rb := rid :: region
  let condBefore ← lf getCond
  let nex1 ← rr (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← lf getCond
  let nex0 ← rq (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  let (lazy, yes, nuh) ← lf (sect nex0 nex1 o0 o1 rb condBefore condBetween)
  let lazy ← lf (liftO (pastFork cod lazy p))
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  fin nexCond lazy

/-- `%6` under `%next` (phases L, K, S, F with fuel). -/
def sixNextLT (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (ws : ((Nat → Bool) → StateT σ Option (NextL S)) → StateT σ Option (NextL S)) (uns : Need → Bool)
    (kf : NextL S → StateT σ Option (Nat × Nat)) (shut : Nat → Lazy S → StateT σ Option (Lazy S))
    (fin : NextL S → Lazy S → StateT σ Option (NextL S)) (cod : Bell → Option Bool)
    (rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)) (p q r : Nomm) :
    Nat → Lazy S → Jmp → List Nat → StateT σ Option (NextL S)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixNextLT lf ws uns kf shut fin cod rp rq rr p q r fuel rest th region
      lf (copyAll nex bys)
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        ws fun sf =>
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) || softFork sf uns laz then do
          let (out, pro) ← kf ⟨laz, th⟩
          sixNextLT lf ws uns kf shut fin cod rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)
            region
        else sixNextForkT lf shut cod rp rq rr p laz th region
      else sixNextSimpleT lf fin cod rp rq rr p laz th region

/-- **A reader of the soft test that returns** where every branch does. -/
def WsRet (ws : ((Nat → Bool) → StateT σ Option (NextL S)) → StateT σ Option (NextL S)) : Prop :=
  ∀ (k : (Nat → Bool) → StateT σ Option (NextL S)) (s : σ) (Q : NextL S → σ → Prop), (∀ sf, Ret (k sf) s Q) →
    Ret (ws k) s Q

/-- **`+lazy-shut` at the invariant**, in the monad (track W27c: its block is in `Δ`; `+kern` writes
into it). -/
def ShutRet [HasGen σ Map] (shut : Nat → Lazy S → StateT σ Option (Lazy S)) : Prop :=
  ∀ {Δ : Nat → Prop} (π : Nat → Nat) (o : Nat) (laz : Lazy S) (g : σ), (HasGen.gen g).drop = false → HasB (HasGen.gen g) o →
    LOK π (HasGen.gen g) laz → HasGen.ok Δ g → Δ o → Ret (shut o laz) g fun l g' => Up (HasGen.gen g) (HasGen.gen g') ∧
      (HasGen.gen g').drop = false ∧ LOK π (HasGen.gen g') l ∧ HasGen.ok Δ g'

/-- On a fork-free goal the case takes phase S (the `sixNextL_ofSure` of `sixNextLT`). -/
theorem sixNextLC_sure (lf : ∀ {α : Type}, CM Map α → StateT σ Option α)
    (ws : ((Nat → Bool) → StateT σ Option (NextL S)) → StateT σ Option (NextL S)) (uns : Need → Bool)
    (kf : NextL S → StateT σ Option (Nat × Nat)) (shut : Nat → Lazy S → StateT σ Option (Lazy S))
    (fin : NextL S → Lazy S → StateT σ Option (NextL S)) (cod : Bell → Option Bool)
    (rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)) (p q r : Nomm)
    (fuel : Nat) (s : Sure S) (th : Jmp) (region : List Nat) :
    sixNextLT lf ws uns kf shut fin cod rp rq rr p q r (fuel + 1) (ofSure s) th region =
      sixNextSimpleT lf fin cod rp rq rr p (ofSure s) th region := by
  have hl : leap (ofSure s) q r = some Option.none := by simp [leap, ofSure]
  have hs : HoonSet.small (HoonSet.empty : S) = true :=
    (HoonSet.small_iff _).mpr (fun x hx => absurd hx (HoonSet.mem_empty x))
  have hn : noneEquivalentL (mk (Sure.bunt : Sure S) (ofSure s).fork (ofSure s).bond) = true := by
    simp [noneEquivalentL, ofSure, Sure.bunt, noneForks, noneBonds, hs]
  simp only [sixNextLT, hl, hn, Bool.not_true, Bool.false_eq_true, if_false]

end SixText

/-- `sixNextLC` is the text at `CM`. -/
theorem sixNextLC_eqT (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p q r : Nomm) :
    ∀ (n : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
    sixNextLC cod rp rq rr p q r n laz th region =
      sixNextLT (fun m => m) (fun k => k noSoft) (fun _ => false) kerf lazyShut Raw.finM cod rp rq rr p q r n laz th region := by
  intro n
  induction n with
  | zero => intro laz th region; rfl
  | succ n ih =>
    intro laz th region
    simp only [sixNextLC, sixNextLT, ih]
    rfl

theorem wsRet_M : WsRet (σ := Gen Map) (S := S) (fun k => k noSoft) := fun k s Q h => h noSoft

end Comp
end SkaModel
end Formalization
