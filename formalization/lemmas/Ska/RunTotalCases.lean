import lemmas.Ska.RunTotalRun
import lemmas.Ska.RunShapeTotal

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

/-! ## The case `%2` -/

section Call
variable {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm} {π : Nat → Nat}
  {g : Gen Map} {region : List Nat}

/-- The run of the formula's formula, or nothing where it is safe. -/
theorem optRunT (hq : RunT rq) (hd : g.drop = false) (hf : Below g) {th : Jmp} (hn : NOK π g (⟨ofSure Sure.bunt, th⟩ : NextL S)) :
    Ret (if safeFolFol q then pure (⟨ofSure Sure.bunt, th⟩ : NextL S)
      else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM Map (NextL S)) g (Post π g) := by
  split
  · exact Ret.pure (Post.of_up ⟨Up.refl g, hd, hn⟩)
  · exact hq π _ region g hd hf hn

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
    refine Ret.bind (monoTryLoop_ret g2.bo subNed g.re g1.bo g3 (u3.drop.trans (u2.drop.trans dd1)) (u3.blocks _ b2) b3
      (fun hm => Nat.lt_irrefl _ (hn _ hm)) (fun x hx => by have := hn x hx; omega)) fun o g4 h4 => ?_
    exact Ret.pure ⟨((u1.trans u2).trans u3).trans h4.1, h4.2.1, by have := h4.1.re; omega, h4.2.2⟩
  · refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
    obtain ⟨u1, d1, n1⟩ := h1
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
    refine Ret.bind (emit_ret _ dd7 (blkN_hopP e5 (List.cons_ne_nil _ _))) fun opt g8 h8 => ?_
    obtain ⟨rfl, u8, b8, r8, -, -, -, ne8⟩ := h8
    have e8 := e5
    rw [← ne8 g4.bo (by have := u6.bo; have := u7.bo; omega)] at e8
    refine Ret.bind (emit_ret _ (u8.drop.trans dd7) (blkN_hopP e8 (List.cons_ne_nil _ _))) fun pes g9 h9 => ?_
    obtain ⟨rfl, u9, b9, r9, -⟩ := h9
    have le2 : g.re ≤ g2.re := Nat.le_trans u1.re u2.re
    unfold monoTryCall
    refine Ret.bind (monoTryLoop_ret g8.bo subNed g3.re g7.bo g9 (u9.drop.trans (u8.drop.trans dd7)) (u9.blocks _ b8) b9
      (fun hm => by have := hn _ hm; omega) (fun x hx => by have := hn x hx; omega)) fun o g10 h10 => ?_
    exact Ret.pure ⟨((((((((u1.trans u2).trans u3).trans u4).trans u5).trans u6).trans u7).trans u8).trans u9).trans
      h10.1, h10.2.1, by have := h10.1.re; omega, h10.2.2⟩

/-- **The direct call with `mono` `&` returns.** -/
theorem callDMR_ret (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true) {b : Bell}
    {key : Option Noun} (hnb : ∃ nb, memoNeed key (env.need b) = some nb ∧ OrdAlloc nb) {goal : CGoalL S}
    (hd : g.drop = false) (hf : Below g) (hg : GOK π g goal) :
    Ret (callDMR env rp rq p q b key goal region : CM Map (NextL S)) g (Post π g) := by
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
      | Option.none => fun _ => Option.none : CM Map (NextL S)) g (Post π g) := by
    rw [enb]
    refine Ret.bind (needOrdAllocRegs_ret nb g anb) fun subNed g1 h1 => ?_
    obtain ⟨o1, n1, -⟩ := h1
    have d1 := o1.up.drop.trans hd
    refine Ret.bind (monoBlocksR_ret b (env.ring b) key d1 (hg.upw (UpW.of_up o1.up π)) n1) fun x g2 h2 => ?_
    obtain ⟨subPes, callBlock⟩ := x
    obtain ⟨u2, d2, r2, b2⟩ := h2
    have f2 := (o1.up.trans u2).below hf
    exact (tailT (rp := rp) (Lp := ofSure (lazyReg subPes)) hp hh d2 f2
      (optRunT hq d2 f2 ⟨rfl, b2, lok_ofSure (sok_bunt _)⟩) (lok_ofSure (sok_reg r2))).mono
      fun nex g' h => Post.trans (UpW.of_up (o1.up.trans u2) π) h
  unfold callDMR
  cases goal with
  | next laz th =>
    by_cases hdr : (env.pure b && noneEquivalentL laz) = true
    · simp only [hdr, ↓reduceIte]
      exact tailT (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd hf
        (optRunT hq hd hf ⟨hg.args, hg.th, lok_ofSure (sok_bunt _)⟩) (lok_ofSure (sok_bunt _))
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
    (hd : g.drop = false) (hf : Below g) (hg : GOK π g goal) :
    Ret (callLR env rp rq p q info sup goal region : CM Map (NextL S)) g (Post π g) := by
  unfold callLR
  cases info with
  | none =>
    refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
    obtain ⟨u1, d1, n1⟩ := h1
    refine Ret.bind (kerfN_ret d1 n1) fun x g2 h2 => ?_
    obtain ⟨out, pro⟩ := x
    obtain ⟨u2, d2, b2⟩ := h2
    refine Ret.bind (ret_re' g2) fun rSub g3 h3 => ?_
    obtain ⟨rfl, u3, r3, d3⟩ := h3
    refine Ret.bind (ret_re' g3) fun rFol g4 h4 => ?_
    obtain ⟨rfl, u4, r4, d4⟩ := h4
    have dd4 : g4.drop = false := d4.trans (d3.trans d2)
    refine Ret.bind (emit_ret _ dd4 (blkN_hop rfl ((u3.trans u4).blocks _ b2.1))) fun o g5 h5 => ?_
    obtain ⟨rfl, u5, b5, r5, -⟩ := h5
    have d5 := u5.drop.trans dd4
    have f5 := ((((u1.trans u2).trans u3).trans u4).trans u5).below hf
    exact (tailT (rp := rp) (Lp := ofSure (lazyReg g2.re)) hp hh d5 f5
      (hq π (CGoalL.next (ofSure (lazyReg g3.re)) (jmp0 g4.bo)) region g5 d5 f5
        (show NOK π g5 ⟨_, _⟩ from ⟨rfl, b5, lok_ofSure (sok_reg (by omega))⟩))
      (lok_ofSure (sok_reg (by omega)))).mono
      fun nex g' h => Post.trans (UpW.of_up ((((u1.trans u2).trans u3).trans u4).trans u5) π) h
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
        | Option.none => fun _ => Option.none : CM Map (NextL S)) g (Post π g) := by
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
          obtain ⟨u2, d2, n2⟩ := h2
          refine Ret.bind (kerfN_ret d2 n2) fun x g3 h3 => ?_
          obtain ⟨out, pro⟩ := x
          obtain ⟨u3, d3, b3⟩ := h3
          refine (emit_ret _ d3 (blkN_hop rfl b3.1)).mono fun o g4 h => ?_
          obtain ⟨rfl, u, b', -⟩ := h
          exact ⟨(u2.trans u3).trans u, u.drop.trans d3, b'⟩
      obtain ⟨u2, d2, b2⟩ := h2
      have f2 := (o1.up.trans u2).below hf
      exact (tailT (rp := rp) (Lp := ofSure ⟨subNed, HoonSet.empty⟩) hp hh d2 f2
        (optRunT hq d2 f2 ⟨rfl, b2, lok_ofSure (sok_bunt _)⟩)
        (lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), n1.mono u2.re⟩)).mono
        fun nex g' h => Post.trans (UpW.of_up (o1.up.trans u2) π) h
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
      exact tailT (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd hf
        (optRunT hq hd hf ⟨hth.1, hth.2, lok_ofSure (sok_bunt _)⟩) (lok_ofSure (sok_bunt _))
    · exact main

/-- **The case `%2` returns**, from the totality of the runs of its parts. -/
theorem callLMR_ret {mono : Bool} (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true)
    {info : Option (Bell × Option Noun)} {sup : Option Nomm}
    (hc : ∀ b key, info = some (b, key) → CallPre env mono sup p q b key) {goal : CGoalL S}
    (hd : g.drop = false) (hf : Below g) (hg : GOK π g goal) :
    Ret (callLMR env mono rp rq p q info sup goal region : CM Map (NextL S)) g (Post π g) := by
  unfold callLMR
  cases mono with
  | true =>
    cases info with
    | none => exact callLR_ret hp hq hh (fun b key e => by cases e) hd hf hg
    | some bk =>
      obtain ⟨b, key⟩ := bk
      obtain ⟨-, nb, enb, anb, -⟩ := hc b key rfl
      exact callDMR_ret hp hq hh ⟨nb, enb, anb⟩ hd hf hg
  | false =>
    exact callLR_ret hp hq hh (fun b key e => by
      obtain ⟨-, nb, enb, anb, hs⟩ := hc b key e
      exact ⟨nb, enb, anb, hs rfl⟩) hd hf hg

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
`yes` and `nuh`, the run of the test into them (`%pick`), `+copy` (after `+lazy-shut` when the fork
is big). -/
theorem sixTailT {cod : Bell → Option Bool} {rp : CGoalL S → List Nat → CM Map (NextL S)} {p : Nomm} (hp : RunT rp)
    (hh : (hinted cod p).isSome = true) {π : Nat → Nat} {g : Gen Map} {region : List Nat} {yes nuh : Nat}
    {l0 l1 : Lazy S} (hd : g.drop = false) (hf : Below g) (labY : Lab g yes) (labN : Lab g nuh) (hπ : nuh = π yes)
    (L0 : LOK π g l0) (L1 : LOK π g l1) :
    Ret (do
      let lazy ← liftO (pastFork cod (mk Sure.bunt [((yes, l0), (nuh, l1))] []) p)
      let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
      if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
        let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
        let lazy ← lazyShut o lazy
        copyL ⟨nexCond.laz, jmp0 o⟩ lazy : CM Map (NextL S)) g (Post π g) := by
  have LL : LOK π g (mk Sure.bunt [((yes, l0), (nuh, l1))] []) := by
    show LWf _ _ _ _
    rw [lwf_mk, FWf, FWf, BWf]
    exact ⟨sok_bunt _, ⟨⟨labY, labN, hπ⟩, L0, L1, trivial⟩, trivial⟩
  obtain ⟨lz, elz⟩ := pastFork_isSome hh (mk Sure.bunt [((yes, l0), (nuh, l1))] [])
  refine Ret.bind (liftO_ret elz g) fun lazy g' e => ?_
  rw [e.1, e.2]
  have Lz : LOK π g lz := pastFork_wf LL elz
  refine Ret.bind (hp π (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region g hd hf ⟨⟨rfl, labY.1⟩, ⟨rfl, labN.1⟩⟩)
    fun nexC g7 h7 => ?_
  obtain ⟨π4, w7, d7, nC⟩ := h7
  have Lz7 := Lz.upw w7
  split
  · exact (copyN_ret d7 nC Lz7).mono fun nex g' h => ⟨π4, w7.trans (UpW.of_up h.1 π4), h.2.1, h.2.2⟩
  · refine Ret.bind (emit_ret _ d7 (blkN_hop nC.args nC.th)) fun o g8 h8 => ?_
    obtain ⟨rfl, u8, b8, r8, -⟩ := h8
    have d8 := u8.drop.trans d7
    refine Ret.bind (lazyShut_ret d8 b8 (Lz7.up u8)) fun lz' g9 h9 => ?_
    obtain ⟨u9, d9, l9⟩ := h9
    exact (copyN_ret (a := ⟨nexC.laz, jmp0 g7.bo⟩) d9 ⟨rfl, u9.blocks _ b8, (nC.laz.up u8).up u9⟩ l9).mono
      fun nex g' h => ⟨π4, w7.trans (UpW.of_up ((u8.trans u9).trans h.1) π4), h.2.1, h.2.2⟩

/-- **The case `%6` under `%next` returns and keeps the invariant**, from the totality of the
runs of its parts (proved in `RunTotalSix.lean`, `sixT`: the arms `+leap`, `+fork`, `+sect`,
`+insert-hop`, `+copy-tag`; README Gaps 34). -/
def SixT (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (mono : Bool) : Prop :=
  ∀ (sup : Option Nomm) (p q r : Nomm), RunPre env snd mono sup (Nomm.n6 p q r) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup p) → RunT (runLCHR (S := S) (Map := Map) env snd mono sup q) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup r) →
    ∀ (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : Gen Map), g.drop = false →
      Below g → NOK π g ⟨laz, th⟩ →
      Ret (sixNextLC env.cod (runLCHR env snd mono sup p) (runLCHR env snd mono sup q) (runLCHR env snd mono sup r)
        p q r 3 laz th region) g (Post π g)

/-- **The run returns and keeps the invariant**, at every `env`, `snd`, `mono`, `sup`, on a nomm
with `RunPre`, given the case `%6` under `%next` (`SixT`): from a state in `%run` mode and a good
goal, a `Post`. -/
theorem runLCHR_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) (h6 : SixT S Map env snd mono) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd mono sup nm →
      RunT (runLCHR (S := S) (Map := Map) env snd mono sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hp := ihp sup hpre.1
    have hq := ihq sup hpre.2
    have hhp := hinted_some p sup hpre.1
    have hhq := hinted_some q sup hpre.2
    unfold runLCHR
    refine Ret.bind (Q := fun goal' g1 => Up g g1 ∧ g1.drop = false ∧ GOK π g1 goal' ∧ goal' ≠ CGoalL.done)
      ?c1 fun goal' g1 h1 => ?c2
    case c1 =>
      cases goal with
      | done =>
        refine Ret.bind (ret_re' g) fun r g1 e => ?_
        obtain ⟨rfl, u0, r1, d0⟩ := e
        refine Ret.bind (emit_ret _ (d0.trans hd) (by blk)) fun o g2 h2 => ?_
        obtain ⟨rfl, u2, b2, r2, -⟩ := h2
        exact Ret.pure ⟨u0.trans u2, u2.drop.trans (d0.trans hd),
          (show NOK π g2 ⟨_, _⟩ from ⟨rfl, b2, lok_ofSure (sok_reg (by omega))⟩), fun h => by cases h⟩
      | pick z o => exact Ret.pure ⟨Up.refl g, hd, hg, fun h => by cases h⟩
      | next laz th => exact Ret.pure ⟨Up.refl g, hd, hg, fun h => by cases h⟩
    obtain ⟨u1, d1, hg1, hne⟩ := h1
    cases goal' with
    | done => exact absurd rfl hne
    | pick z o =>
      refine Ret.bind (emit_ret _ d1 (by blk)) fun o' g2 h2 => ?_
      obtain ⟨rfl, u2, b2, r2, -⟩ := h2
      have d2 := u2.drop.trans d1
      have f2 := (u1.trans u2).below hf
      exact (tailT (rp := runLCHR env snd mono sup p) (Lp := ofSure Sure.bunt) hp hhp d2 f2
        (hq π (CGoalL.next (ofSure Sure.bunt) (jmp0 g1.bo)) region g2 d2 f2
          (show NOK π g2 ⟨_, _⟩ from ⟨rfl, b2, lok_ofSure (sok_bunt _)⟩))
        (lok_ofSure (sok_bunt _))).mono fun nex g' h => Post.trans (UpW.of_up (u1.trans u2) π) h
    | next laz th =>
      have hn1 : NOK π g1 ⟨laz, th⟩ := hg1
      refine Ret.bind (splitN_ret (nex := ⟨laz, th⟩) d1 hn1) fun x g2 h2 => ?_
      obtain ⟨hed, tel, o⟩ := x
      obtain ⟨u2, d2, lh, lt, bo⟩ := h2
      refine Ret.bind (pastL_ret (nex := ⟨hed, jmp0 o⟩) d2 ⟨rfl, bo, lh⟩ hhq) fun nexh g3 h3 => ?_
      obtain ⟨u3, d3, n3⟩ := h3
      have f3 := ((u1.trans u2).trans u3).below hf
      exact (tailT (rp := runLCHR env snd mono sup p) (Lp := nexh.laz) hp hhp d3 f3
        (hq π (CGoalL.next tel nexh.th) region g3 d3 f3 (show NOK π g3 ⟨_, _⟩ from ⟨n3.args, n3.th, lt.up u3⟩))
        n3.laz).mono fun nex g' h => Post.trans (UpW.of_up ((u1.trans u2).trans u3) π) h
  | n0 ax =>
    intro sup hpre π goal region g hd hf hg
    unfold runLCHR
    by_cases h0 : ax = 0
    · rw [if_pos h0]
      refine (bombL_ret _ hd fun x e => ?_).mono fun nex g' h => Post.of_up h
      cases goal with
      | next laz th => cases e; exact (show NOK π g ⟨laz, th⟩ from hg).th
      | pick z o => cases e
      | done => cases e
    · rw [if_neg h0]
      refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1⟩ := h1
      by_cases h1' : ax = 1
      · rw [if_pos h1']
        exact Ret.pure (Post.of_up ⟨u1, d1, n1⟩)
      · rw [if_neg h1']
        obtain ⟨l', e, w⟩ := fromL_wf (axe := ax) (by omega) nex.laz n1.laz
        simp only [e]
        exact Ret.pure (Post.of_up ⟨u1, d1, n1.args, n1.th, w⟩)
  | n1 k =>
    intro sup hpre π goal region g hd hf hg
    unfold runLCHR
    cases goal with
    | done =>
      refine Ret.bind (ret_re' g) fun r g1 e => ?_
      obtain ⟨rfl, u0, r1, d0⟩ := e
      refine Ret.bind (emit_ret _ (d0.trans hd) (by blk)) fun o g2 h2 => ?_
      obtain ⟨rfl, u2, b2, r2, -⟩ := h2
      exact Ret.pure (Post.of_up ⟨u0.trans u2, u2.drop.trans (d0.trans hd), rfl, b2, lok_ofSure (sok_bunt _)⟩)
    | pick z o =>
      simp only
      split
      · exact Ret.pure (Post.of_up ⟨Up.refl g, hd, hg.1.1, hg.1.2, lok_ofSure (sok_bunt _)⟩)
      · split
        · exact Ret.pure (Post.of_up ⟨Up.refl g, hd, hg.2.1, hg.2.2, lok_ofSure (sok_bunt _)⟩)
        · exact (bombL_ret _ hd (fun _ e => by cases e)).mono fun nex g' h => Post.of_up h
    | next laz th =>
      have hn : NOK π g ⟨laz, th⟩ := hg
      refine Ret.bind (medeN_ret (nex := ⟨laz, th⟩) k hd hn) fun o g1 h1 => ?_
      exact Ret.pure (Post.of_up ⟨h1.1, h1.2.1, rfl, h1.2.2, lok_ofSure (sok_bunt _)⟩)
  | n2 p q info ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    unfold runLCHR
    exact callLMR_ret (ihp sup hpre.2.1) (ihq sup hpre.2.2) (hinted_some p sup hpre.2.1) hpre.1 hd hf hg
  | n3 p ihp =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hp := ihp sup hpre
    unfold runLCHR
    cases goal with
    | next laz th =>
      have hn : NOK π g ⟨laz, th⟩ := hg
      by_cases hne : noneEquivalentL laz = true
      · simp only [hne, ↓reduceIte]; exact hp π _ region g hd hf hg
      · simp only [hne, ↓reduceIte]
        refine Ret.bind ((collapseN_ret (nex := ⟨laz, th⟩) hd hn).spec fun x g' e =>
          collapse_ne_none (nex := ⟨laz, th⟩) (by simpa using hne) g x g' e) fun a g1 h1 => ?_
        obtain ⟨⟨u1, d1, hc1⟩, ha⟩ := h1
        cases a with
        | none => exact absurd rfl ha
        | some x =>
          obtain ⟨r, o⟩ := x
          refine Ret.bind (forl_ret r o d1 (hc1 r o rfl)) fun zo g2 h2 => ?_
          obtain ⟨z, o'⟩ := zo
          obtain ⟨u2, d2, bz, bo'⟩ := h2
          refine Ret.bind (ret_re' g2) fun r' g3 h3 => ?_
          obtain ⟨rfl, u3, r3, dd3⟩ := h3
          exact (emitRunT hp (dd3.trans d2) (((u1.trans u2).trans u3).below hf) (by omega) _
            (blkN_two rfl rfl rfl (u3.blocks _ bz) rfl (u3.blocks _ bo'))).mono
            fun nex g' h => Post.trans (UpW.of_up ((u1.trans u2).trans u3) π) h
    | pick z o =>
      refine Ret.bind (ret_re' g) fun r g1 h1 => ?_
      obtain ⟨rfl, u1, r1, d1⟩ := h1
      exact (emitRunT hp (d1.trans hd) (u1.below hf) (by omega) _
        (blkN_two rfl rfl hg.1.1 (u1.blocks _ hg.1.2) hg.2.1 (u1.blocks _ hg.2.2))).mono
        fun nex g' h => Post.trans (UpW.of_up u1 π) h
    | done =>
      refine Ret.bind (doneBlocks_ret hd) fun x g1 h1 => ?_
      obtain ⟨o0, o1⟩ := x
      obtain ⟨u1, d1, b0, b1'⟩ := h1
      refine Ret.bind (ret_re' g1) fun r g2 h2 => ?_
      obtain ⟨rfl, u2, r2, d2⟩ := h2
      exact (emitRunT hp (d2.trans d1) ((u1.trans u2).below hf) (by omega) _
        (blkN_two rfl rfl rfl (u2.blocks _ b0) rfl (u2.blocks _ b1'))).mono
        fun nex g' h => Post.trans (UpW.of_up (u1.trans u2) π) h
  | n4 p ihp =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hp := ihp sup hpre
    unfold runLCHR
    cases goal with
    | done =>
      refine Ret.bind (ret_re' g) fun pro g1 h1 => ?_
      obtain ⟨rfl, u1, r1, d1⟩ := h1
      refine Ret.bind (ret_re' g1) fun arg g2 h2 => ?_
      obtain ⟨rfl, u2, r2, d2⟩ := h2
      exact (emitRunT hp (d2.trans (d1.trans hd)) ((u1.trans u2).below hf) (by omega) _ (by blk)).mono
        fun nex g' h => Post.trans (UpW.of_up (u1.trans u2) π) h
    | pick z o =>
      refine Ret.bind (ret_re' g) fun pro g1 h1 => ?_
      obtain ⟨rfl, u1, r1, d1⟩ := h1
      refine Ret.bind (ret_re' g1) fun arg g2 h2 => ?_
      obtain ⟨rfl, u2, r2, d2⟩ := h2
      exact (emitRunT hp (d2.trans (d1.trans hd)) ((u1.trans u2).below hf) (by omega) _
        (blkN_two rfl rfl hg.1.1 ((u1.trans u2).blocks _ hg.1.2) hg.2.1 ((u1.trans u2).blocks _ hg.2.2))).mono
        fun nex g' h => Post.trans (UpW.of_up (u1.trans u2) π) h
    | next laz th =>
      have hn : NOK π g ⟨laz, th⟩ := hg
      refine Ret.bind (collapseN_ret (nex := ⟨laz, th⟩) hd hn) fun a g1 h1 => ?_
      obtain ⟨u1, d1, hc1⟩ := h1
      refine Ret.bind (Q := fun x g2 => Up g1 g2 ∧ g2.drop = false ∧ HasB g2 x.2) ?m4 fun x g2 h2 => ?k4
      case m4 =>
        cases a with
        | some x => exact Ret.pure ⟨Up.refl g1, d1, hc1 x.1 x.2 rfl⟩
        | none =>
          refine Ret.bind (ret_re' g1) fun r g2 h2 => ?_
          obtain ⟨rfl, u2, r2, d2⟩ := h2
          rw [if_pos hn.args]
          exact Ret.pure ⟨u2, d2.trans d1, u2.blocks _ (u1.blocks _ hn.th)⟩
      obtain ⟨pro, th'⟩ := x
      obtain ⟨u2, d2, bth⟩ := h2
      refine Ret.bind (ret_re' g2) fun arg g3 h3 => ?_
      obtain ⟨rfl, u3, r3, d3⟩ := h3
      exact (emitRunT hp (d3.trans d2) (((u1.trans u2).trans u3).below hf) (by omega) _
        (blkN_hop rfl (u3.blocks _ bth))).mono
        fun nex g' h => Post.trans (UpW.of_up ((u1.trans u2).trans u3) π) h
  | n5 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hp := ihp sup hpre.1
    have hq := ihq sup hpre.2
    have hhp := hinted_some p sup hpre.1
    unfold runLCHR
    refine Ret.bind (ret_re' g) fun rp g1 h1 => ?_
    obtain ⟨rfl, u1, r1, d1⟩ := h1
    refine Ret.bind (ret_re' g1) fun rq g2 h2 => ?_
    obtain ⟨rfl, u2, r2, d2⟩ := h2
    have dd2 : g2.drop = false := d2.trans (d1.trans hd)
    have u02 : Up g g2 := u1.trans u2
    refine Ret.bind (Q := fun o g3 => Up g2 g3 ∧ g3.drop = false ∧ HasB g3 o) ?m5 fun o g3 h3 => ?k5
    case m5 =>
      cases goal with
      | pick z o =>
        refine (emit_ret _ dd2 (blkN_two rfl rfl hg.1.1 (u02.blocks _ hg.1.2) hg.2.1 (u02.blocks _ hg.2.2))).mono
          fun o g3 h => ?_
        obtain ⟨rfl, u, b', -⟩ := h
        exact ⟨u, u.drop.trans dd2, b'⟩
      | done =>
        refine Ret.bind (doneBlocks_ret dd2) fun x g3 h3 => ?_
        obtain ⟨o0, o1⟩ := x
        refine (emit_ret _ h3.2.1 (blkN_two rfl rfl rfl h3.2.2.1 rfl h3.2.2.2)).mono fun o g4 h => ?_
        obtain ⟨rfl, u, b', -⟩ := h
        exact ⟨h3.1.trans u, u.drop.trans h3.2.1, b'⟩
      | next laz th =>
        have hn : NOK π g2 ⟨laz, th⟩ := NOK.up (nex := ⟨laz, th⟩) hg u02
        refine Ret.bind (collapseN_ret (nex := ⟨laz, th⟩) dd2 hn) fun a g3 h3 => ?_
        obtain ⟨u3, d3, hc3⟩ := h3
        cases a with
        | none =>
          simp only
          rw [if_pos hn.args]
          refine (emit_ret _ d3 (blkN_hop (th := jmp0 th.there) rfl (u3.blocks _ hn.th))).mono fun o g4 h => ?_
          obtain ⟨rfl, u, b', -⟩ := h
          exact ⟨u3.trans u, u.drop.trans d3, b'⟩
        | some x =>
          obtain ⟨r, o⟩ := x
          refine Ret.bind (forl_ret r o d3 (hc3 r o rfl)) fun zo g4 h4 => ?_
          obtain ⟨z, o'⟩ := zo
          refine (emit_ret _ h4.2.1 (blkN_two rfl rfl rfl h4.2.2.1 rfl h4.2.2.2)).mono fun o g5 h => ?_
          obtain ⟨rfl, u, b', -⟩ := h
          exact ⟨(u3.trans h4.1).trans u, u.drop.trans h4.2.1, b'⟩
    obtain ⟨u3, d3, b3⟩ := h3
    have l3 := u3.re
    have f3 := (u02.trans u3).below hf
    exact (tailT (rp := runLCHR env snd mono sup p) (Lp := ofSure (lazyReg g.re)) hp hhp d3 f3
      (hq π (CGoalL.next (ofSure (lazyReg g1.re)) (jmp0 o)) region g3 d3 f3
        (show NOK π g3 ⟨_, _⟩ from ⟨rfl, b3, lok_ofSure (sok_reg (by omega))⟩))
      (lok_ofSure (sok_reg (by omega)))).mono fun nex g' h => Post.trans (UpW.of_up (u02.trans u3) π) h
  | n6 p q r ihp ihq ihr =>
    intro sup hpre π goal region g hd hf hg
    have hpre' := hpre
    rw [RunPre] at hpre
    have hp := ihp sup hpre.1
    have hq := ihq sup hpre.2.1
    have hr := ihr sup hpre.2.2
    have hhp := hinted_some p sup hpre.1
    unfold runLCHR
    split
    · exact h6 sup p q r hpre' hp hq hr π _ _ region g hd hf hg
    · refine Ret.bind (hr π goal region g hd hf hg) fun nex1 g1 h1 => ?_
      obtain ⟨π1, w1, d1, n1⟩ := h1
      refine Ret.bind (hq π1 goal region g1 d1 (w1.1.below hf) (hg.upw w1)) fun nex0 g2 h2 => ?_
      obtain ⟨π2, w2, d2, n0⟩ := h2
      have n1' := n1.upw w2
      refine Ret.bind (emit_ret _ d2 (blkN_hop n0.args n0.th)) fun yes g3 h3 => ?_
      obtain ⟨rfl, u3, b3, r3, bo3, t3, e3, -⟩ := h3
      have d3 := u3.drop.trans d2
      refine Ret.bind (emit_ret _ d3 (blkN_hop n1'.args (u3.blocks _ n1'.th))) fun nuh g4 h4 => ?_
      obtain ⟨rfl, u4, b4, r4, bo4, t4, e4, ne4⟩ := h4
      have d4 := u4.drop.trans d3
      refine Ret.bind (setTag_ret g2.bo region g4) fun _ g5 h5 => ?_
      obtain ⟨u5', r5, bo5, t5, e5, -⟩ := h5
      have u25 : Up g2 g5 := u5' g2 (u3.trans u4) (Nat.le_refl _) (by omega)
      have d5 := u25.drop.trans d2
      refine Ret.bind (setTag_ret g3.bo region g5) fun _ g6 h6' => ?_
      obtain ⟨u6', r6, bo6, t6, e6, m6⟩ := h6'
      have u26 : Up g2 g6 := u6' g2 u25 (by omega) (by omega)
      have d6 := u26.drop.trans d2
      rw [if_neg (not_not_intro n0.args), if_neg (not_not_intro n1.args)]
      obtain ⟨π3, hy3, hlt3⟩ : ∃ π3 : Nat → Nat, π3 g2.bo = g3.bo ∧ ∀ o, o < g2.bo → π3 o = π2 o :=
        ⟨fun k => if k = g2.bo then g3.bo else π2 k, by simp, fun o ho => by simp [Nat.ne_of_lt ho]⟩
      have w26 : UpW g2 π2 g6 π3 := ⟨u26, hlt3⟩
      have tY : HasT g6 g2.bo := m6 _ (t5 d4)
      have eY : HoonMap.get g6.blocks g2.bo = some ⟨[], [], Termin.hop nex0.th⟩ := by
        rw [e6, e5, ne4 _ (by omega)]; exact e3
      have labY : Lab g6 g2.bo := ⟨by unfold HasB; rw [eY]; rfl, tY, by omega, ⟨_, eY, rfl, _, rfl⟩⟩
      have labN : Lab g6 g3.bo := lab_new (g := g3) (g1 := g4) (g2 := g6) e4 bo4 (by rw [e6, e5]) (by omega) (t6 d5)
      exact (sixTailT hp hhp d6 ((w1.1.trans (w2.1.trans u26)).below hf) labY labN hy3.symm (n0.laz.upw w26)
        (n1'.laz.upw w26)).mono fun nex g' h => Post.trans ((w1.trans w2).trans w26) h
  | n7 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    unfold runLCHR
    refine Ret.bind (ihq (some p) hpre.2 π goal region g hd hf hg) fun nex g1 h1 => ?_
    obtain ⟨π1, w1, d1, n1⟩ := h1
    exact (ihp sup hpre.1 π1 nex.goal region g1 d1 (w1.1.below hf) n1).mono fun nex' g' h => Post.trans w1 h
  | n10 a v q ihv ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hv := ihv sup hpre.2.1
    have hq := ihq sup hpre.2.2
    unfold runLCHR
    refine Ret.bind (simpleNextL_ret hd hg) fun next g1 h1 => ?_
    obtain ⟨u1, d1, n1⟩ := h1
    refine Ret.bind (intoN_ret hpre.1 d1 n1) fun x g2 h2 => ?_
    obtain ⟨don, rec, o⟩ := x
    obtain ⟨u2, d2, ld, lr, bo⟩ := h2
    refine Ret.bind (pastL_ret (nex := ⟨rec, jmp0 o⟩) d2 ⟨rfl, bo, lr⟩ (hinted_some v sup hpre.2.1))
      fun nexR g3 h3 => ?_
    obtain ⟨u3, d3, n3⟩ := h3
    have f3 := ((u1.trans u2).trans u3).below hf
    exact (tailT (rp := runLCHR env snd mono sup q) (Lp := nexR.laz) hq (hinted_some q sup hpre.2.2) d3 f3
      (hv π (CGoalL.next don nexR.th) region g3 d3 f3 (show NOK π g3 ⟨_, _⟩ from ⟨n3.args, n3.th, ld.up u3⟩))
      n3.laz).mono fun nex g' h => Post.trans (UpW.of_up ((u1.trans u2).trans u3) π) h
  | n11s tag q body ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hq := ihq sup hpre
    unfold runLCHR
    split
    · exact hq π goal region g hd hf hg
    · refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1⟩ := h1
      refine Ret.bind (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1) fun nex' g2 h2 => ?_
      obtain ⟨u2, d2, n2⟩ := h2
      refine (hintFrameT (rq := runLCHR env snd mono sup q) hq d2 ((u1.trans u2).below hf) n2 _ _
        (fun π' g' nexFol prol w d' n' b' => ?_)).mono
        fun nex g' h => Post.trans (UpW.of_up (u1.trans u2) π) h
      exact Ret.pure (Post.of_up ⟨Up.refl g', d', rfl, b', n'.laz⟩)
  | n11d tag h q body ihh ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hh := ihh sup hpre.1
    have hq := ihq sup hpre.2
    unfold runLCHR
    split
    · refine Ret.bind (hq π goal region g hd hf hg) fun nexFol g1 h1 => ?_
      obtain ⟨π1, w1, d1, n1⟩ := h1
      split
      · exact Ret.pure ⟨π1, w1, d1, n1⟩
      · refine Ret.bind (pastL_ret d1 n1 (hinted_some h sup hpre.1)) fun nexFol' g2 h2 => ?_
        obtain ⟨u2, d2, n2⟩ := h2
        exact (runCopyT (Lp := ofSure Sure.bunt) (th := nexFol'.th) hh d2 ((w1.1.trans u2).below hf)
          ⟨n2.args, n2.th, lok_ofSure (sok_bunt _)⟩ n2.laz).mono
          fun nex g' h => Post.trans (w1.trans (UpW.of_up u2 π1)) h
    · refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1⟩ := h1
      refine Ret.bind (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1) fun nex' g2 h2 => ?_
      obtain ⟨u2, d2, n2⟩ := h2
      refine Ret.bind (ret_re' g2) fun toke g3 h3 => ?_
      obtain ⟨rfl, u3, r3, d3⟩ := h3
      have f3 := ((u1.trans u2).trans u3).below hf
      refine (hintFrameT (rq := runLCHR env snd mono sup q) hq (d3.trans d2) f3 (n2.up u3) _ _
        (fun π' g' nexFol prol w d' n' b' => ?_)).mono
        fun nex g' h => Post.trans (UpW.of_up ((u1.trans u2).trans u3) π) h
      exact runCopyT (Lp := ofSure (lazyReg g2.re)) (th := jmp0 prol) hh d' (w.1.below f3)
        ⟨rfl, b', lok_ofSure (sok_reg (by have := w.1.re; omega))⟩ n'.laz
  | n12 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hp := ihp sup hpre.1
    have hq := ihq sup hpre.2
    unfold runLCHR
    refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
    obtain ⟨u1, d1, n1⟩ := h1
    refine Ret.bind (kerfN_ret d1 n1) fun x g2 h2 => ?_
    obtain ⟨out, pro⟩ := x
    obtain ⟨u2, d2, b2⟩ := h2
    refine Ret.bind (ret_re' g2) fun rPath g3 h3 => ?_
    obtain ⟨rfl, u3, r3, d3⟩ := h3
    refine Ret.bind (ret_re' g3) fun rRef g4 h4 => ?_
    obtain ⟨rfl, u4, r4, d4⟩ := h4
    have dd4 : g4.drop = false := d4.trans (d3.trans d2)
    refine Ret.bind (emit_ret _ dd4 (blkN_hop rfl ((u3.trans u4).blocks _ b2.1))) fun o g5 h5 => ?_
    obtain ⟨rfl, u5, b5, r5, -⟩ := h5
    have d5 := u5.drop.trans dd4
    have f5 := ((((u1.trans u2).trans u3).trans u4).trans u5).below hf
    exact (tailT (rp := runLCHR env snd mono sup p) (Lp := ofSure (lazyReg g3.re)) hp (hinted_some p sup hpre.1) d5 f5
      (hq π (CGoalL.next (ofSure (lazyReg g2.re)) (jmp0 g4.bo)) region g5 d5 f5
        (show NOK π g5 ⟨_, _⟩ from ⟨rfl, b5, lok_ofSure (sok_reg (by omega))⟩))
      (lok_ofSure (sok_reg (by omega)))).mono
      fun nex g' h => Post.trans (UpW.of_up ((((u1.trans u2).trans u3).trans u4).trans u5) π) h
  | mean p b q body k ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    have hp := ihp sup hpre.2.1
    have hq := ihq sup hpre.2.2
    unfold runLCHR
    split
    · rename_i hk
      rw [if_pos (hpre.1.1 hk)]
      refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1⟩ := h1
      refine Ret.bind (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1) fun nex' g2 h2 => ?_
      obtain ⟨u2, d2, n2⟩ := h2
      refine Ret.bind (ret_re' g2) fun toke g3 h3 => ?_
      obtain ⟨rfl, u3, r3, d3⟩ := h3
      have f3 := ((u1.trans u2).trans u3).below hf
      refine (hintFrameT (rq := runLCHR env snd mono sup q) hq (d3.trans d2) f3 (n2.up u3) _ _
        (fun π' g' nexFol prol w d' n' b' => ?_)).mono
        fun nex g' h => Post.trans (UpW.of_up ((u1.trans u2).trans u3) π) h
      exact runCopyT (Lp := ofSure (lazyReg g2.re)) (th := jmp0 prol) hp d' (w.1.below f3)
        ⟨rfl, b', lok_ofSure (sok_reg (by have := w.1.re; omega))⟩ n'.laz
    · rename_i n hk
      refine Ret.bind (needOrdAllocRegs_ret NeedOrd.none g trivial) fun subNed g0 h0 => ?_
      obtain ⟨o0, nb0, -⟩ := h0
      have d0 := o0.up.drop.trans hd
      refine Ret.bind (simpleNextL_ret d0 (hg.upw (UpW.of_up o0.up π))) fun nex g1 h1 => ?_
      obtain ⟨u1, d1, n1⟩ := h1
      refine Ret.bind (pastIfL_ret (snd := snd) (nom := q) (region := region) d1 n1) fun nex' g2 h2 => ?_
      obtain ⟨u2, d2, n2⟩ := h2
      have f2 := ((o0.up.trans u1).trans u2).below hf
      refine (hintFrameT (rq := runLCHR env snd mono sup q) hq d2 f2 n2 _ _
        (fun π' g' nexFol prol w d' n' b' => ?_)).mono
        fun nex g' h => Post.trans (UpW.of_up ((o0.up.trans u1).trans u2) π) h
      have hs : snd p NeedOrd.none = true := hpre.1.2 (by rw [hk]; rfl)
      simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact runCopyT (Lp := ofSure ⟨subNed, HoonSet.empty⟩) (th := jmp0 prol) hp d' (w.1.below f2)
        ⟨rfl, b', lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y),
          nb0.mono (by have := w.1.re; have := u1.re; have := u2.re; omega)⟩⟩ n'.laz

/-- The empty state is in `%run` mode. -/
theorem gen0_drop : (gen0 : Gen Map).drop = false := rfl

/-- The empty state has no block and no tag. -/
theorem gen0_below : Below (gen0 : Gen Map) := fun o h => by
  unfold HasT HasB at h
  simp [gen0, HoonMap.get_empty] at h

/-- **The top run returns a result that `+kerf` takes** (`KerfPre`): the run on `%done` from the
empty state, on a nomm with `RunPre`, given the case `%6` under `%next`. -/
theorem runLCHR_kerfPre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) (h6 : SixT S Map env snd mono)
    {nm : Nomm} (hpre : RunPre env snd mono Option.none nm) :
    ∃ (nex : NextL S) (g1 : Gen Map),
      runLCHR env snd mono Option.none nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) ∧ KerfPre g1 nex := by
  obtain ⟨nex, g1, e, π', -, d, n⟩ :=
    runLCHR_ret env snd mono h6 nm Option.none hpre (fun o => o) CGoalL.done [] gen0 gen0_drop gen0_below trivial
  exact ⟨nex, g1, e, d, (lok_nodes n.laz).1, (lok_nodes n.laz).2, n.args, n.th⟩

/-! ## The case `%6` under `%next`, by its phases -/

/-- `+copy` of each need of a list, at the invariant. -/
theorem copyAll_ret : ∀ (bys : List (Lazy S)) {π : Nat → Nat} {g : Gen Map} {nex : NextL S}, g.drop = false →
    NOK π g nex → (∀ b ∈ bys, LOK π g b) →
    Ret (copyAll nex bys : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex'
  | [], π, g, nex, hd, hn, _ => by unfold copyAll; exact Ret.pure ⟨Up.refl g, hd, hn⟩
  | b :: rest, π, g, nex, hd, hn, hb => by
    unfold copyAll
    refine Ret.bind (copyN_ret hd hn (hb b List.mem_cons_self)) fun nex1 g1 h1 => ?_
    exact (copyAll_ret rest h1.2.1 h1.2.2 (fun b' hb' => (hb b' (List.mem_cons_of_mem _ hb')).up h1.1)).mono
      fun nex' g' h => ⟨h1.1.trans h.1, h.2.1, h.2.2⟩

/-- **Phase L**: `+leap` returns on a well-formed need, what it returns is well-formed (the rest
and each part's need), and a second `+leap` of the rest finds nothing (`leap_twice`: the fuel). -/
def LeapOK (S : Type) [HoonSet S] (q r : Nomm) : Prop :=
  ∀ (k : Nat) (Pl : Nat → Prop) (π : Nat → Nat) (laz : Lazy S), LWf (SOK k) Pl π laz →
    ∃ res, leap laz q r = some res ∧ ∀ rest bys, res = some (rest, bys) →
      LWf (SOK k) Pl π rest ∧ (∀ b ∈ bys, LWf (SOK k) Pl π b) ∧ leap rest q r = some Option.none

/-- **Phase S** (the goal's forks and bonds ask nothing): `+fork-sure`, the branches, `+sect`, the
test under `%pick`. -/
def SixSimpleT (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (mono : Bool) : Prop :=
  ∀ (sup : Option Nomm) (p q r : Nomm), RunPre env snd mono sup (Nomm.n6 p q r) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup p) → RunT (runLCHR (S := S) (Map := Map) env snd mono sup q) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup r) →
    ∀ (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : Gen Map), g.drop = false →
      Below g → NOK π g ⟨laz, th⟩ → noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true →
      Ret (sixNextSimpleC env.cod (runLCHR env snd mono sup p) (runLCHR env snd mono sup q)
        (runLCHR env snd mono sup r) p laz th region) g (Post π g)

/-- **Phase F** (a fork or bond of the goal asks something, and `+kerf` is not taken): `+fork`,
the branches, `+sect`, the test into the branch block. -/
def SixForkT (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (mono : Bool) : Prop :=
  ∀ (sup : Option Nomm) (p q r : Nomm), RunPre env snd mono sup (Nomm.n6 p q r) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup p) → RunT (runLCHR (S := S) (Map := Map) env snd mono sup q) →
    RunT (runLCHR (S := S) (Map := Map) env snd mono sup r) →
    ∀ (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : Gen Map), g.drop = false →
      Below g → NOK π g ⟨laz, th⟩ → noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = false →
      Ret (sixNextForkC env.cod (runLCHR env snd mono sup p) (runLCHR env snd mono sup q)
        (runLCHR env snd mono sup r) p laz th region) g (Post π g)

/-- On a fork-free goal the case takes phase S (the `sixNextL_ofSure` of `sixNextLC`). -/
theorem sixNextLC_sure (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)) (p q r : Nomm)
    (fuel : Nat) (s : Sure S) (th : Jmp) (region : List Nat) :
    sixNextLC cod rp rq rr p q r (fuel + 1) (ofSure s) th region =
      sixNextSimpleC cod rp rq rr p (ofSure s) th region := by
  have hl : leap (ofSure s) q r = some Option.none := by simp [leap, ofSure]
  have hs : HoonSet.small (HoonSet.empty : S) = true :=
    (HoonSet.small_iff _).mpr (fun x hx => absurd hx (HoonSet.mem_empty x))
  have hn : noneEquivalentL (mk (Sure.bunt : Sure S) (ofSure s).fork (ofSure s).bond) = true := by
    simp [noneEquivalentL, ofSure, Sure.bunt, noneForks, noneBonds, hs]
  simp only [sixNextLC, hl, hn, Bool.not_true, Bool.false_eq_true, if_false]

/-- **The case `%6` under `%next` from its three phases**: phase K is proved (`+kerf`, then
phase S at one register), the fuel `3` is enough by `LeapOK`. -/
theorem sixT_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mono : Bool}
    (hl : ∀ sup p q r, RunPre env snd mono sup (Nomm.n6 p q r) → LeapOK S q r)
    (hs : SixSimpleT S Map env snd mono) (hF : SixForkT S Map env snd mono) : SixT S Map env snd mono := by
  intro sup p q r hpre hp hq hr
  have base : ∀ (k : Nat) (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : Gen Map),
      g.drop = false → Below g → NOK π g ⟨laz, th⟩ → leap laz q r = some Option.none →
      Ret (sixNextLC env.cod (runLCHR env snd mono sup p) (runLCHR env snd mono sup q) (runLCHR env snd mono sup r)
        p q r (k + 2) laz th region) g (Post π g) := by
    intro k π laz th region g hd hf hn hleap
    unfold sixNextLC
    simp only [hleap]
    split
    · rename_i c1
      have c1' : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = false := by simpa using c1
      split
      · refine Ret.bind (kerfN_ret (nex := ⟨laz, th⟩) hd hn) fun x g1 h1 => ?_
        obtain ⟨out, pro⟩ := x
        obtain ⟨u1, d1, b1, lt1⟩ := h1
        rw [sixNextLC_sure]
        have hs' : HoonSet.small (HoonSet.empty : S) = true :=
          (HoonSet.small_iff _).mpr (fun x hx => absurd hx (HoonSet.mem_empty x))
        exact (hs sup p q r hpre hp hq hr π _ (jmp0 out) region g1 d1 (u1.below hf)
          ⟨rfl, b1, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this lt1⟩⟩
          (by simp [noneEquivalentL, ofSure, Sure.bunt, noneForks, noneBonds, hs'])).mono
          fun nex g' h => Post.trans (UpW.of_up u1 π) h
      · exact hF sup p q r hpre hp hq hr π laz th region g hd hf hn c1'
    · rename_i c1
      exact hs sup p q r hpre hp hq hr π laz th region g hd hf hn (by simpa using c1)
  intro π laz th region g hd hf hn
  obtain ⟨res, el, hres⟩ := hl sup p q r hpre g.re (Lab g) π laz hn.laz
  cases res with
  | none => exact base 1 π laz th region g hd hf hn el
  | some x =>
    obtain ⟨rest, bys⟩ := x
    obtain ⟨wr, wb, e2⟩ := hres rest bys rfl
    unfold sixNextLC
    simp only [el]
    refine Ret.bind (base 0 π rest th region g hd hf ⟨hn.args, hn.th, wr⟩ e2) fun nex g1 h1 => ?_
    obtain ⟨π1, w1, d1, n1⟩ := h1
    exact (copyAll_ret bys d1 n1 (fun b hb => LOK.upw (wb b hb) w1)).mono
      fun nex' g' h => ⟨π1, w1.trans (UpW.of_up h.1 π1), h.2.1, h.2.2⟩

end Comp
end SkaModel
end Formalization
