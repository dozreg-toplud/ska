import lemmas.Ska.RunTotalRun

/-!
# The run returns: every case of `runLCHR` but `%6` under `%next` (track T, README Gaps 34)

* `CallPre`, **`RunPre env snd mono sup nm`**: what the run reads of the nomm and the
  environment, node by node: a `%10` axis is not `0`; a direct callee has a code entry (`+hinted`
  reads its `pure`), its need by the memo key is there and `+need-ord-alloc-regs` accepts it
  (`OrdAlloc`), and at `mono` `|` the call is not soft; a `%mean` with no constant is compiled at
  `mono` `&` only, and one with a constant has `snd p [%none ~]`.  `hinted_some`.
* `monoBlocksR_ret`, `callDMR_ret`, `callLR_ret`, **`callLMR_ret`**: the case `%2` returns, from
  the totality of the runs of its parts.
* `SixT env snd mono`: the case `%6` under `%next` (the arms `+leap`, `+fork`, `+sect`,
  `+insert-hop`: NOT proved here) returns and keeps the invariant, from the totality of the runs
  of its parts.
* **`runLCHR_ret`**: under `SixT`, every run of `runLCHR env snd mono sup nm` on a nomm with
  `RunPre`, from a state in `%run` mode and a good goal, returns a `Post` (`RunT`).  Every case
  is proved: the cons (under `%done`, `%pick`, `%next`), `%0`, `%1`, `%2`, `%3`, `%4`, `%5`, `%6`
  under `%done` and `%pick` (the fork's pair is given to the NEW yes label), `%7`, `%10`, the
  hints `%11` static and dynamic, kept or not, `%mean`, `%12`.
* **`runLCHR_kerfPre`**: so the top run on `%done` from `gen0` returns a result with `KerfPre`.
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

theorem orB_some {a b : Option Bool} (ha : a.isSome = true) (hb : b.isSome = true) : (orB a b).isSome = true := by
  cases a with
  | none => cases ha
  | some x => cases x <;> simp [orB, hb]

/-- **`+hinted` returns** on a nomm with `RunPre` (every direct callee has a code entry). -/
theorem hinted_some {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mono : Bool} :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd mono sup nm → (hinted env.cod nm).isSome = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq => intro sup h; rw [RunPre] at h; unfold hinted; exact orB_some (ihp sup h.1) (ihq sup h.2)
  | n0 _ => intro _ _; rfl
  | n1 _ => intro _ _; rfl
  | n2 p q info ihp ihq =>
    intro sup h
    rw [RunPre] at h
    unfold hinted
    cases info with
    | none => rfl
    | some bk =>
      obtain ⟨b, key⟩ := bk
      refine orB_some ?_ (orB_some (ihp sup h.2.1) (ihq sup h.2.2))
      have := (h.1 b key rfl).1
      cases e : env.cod b with
      | none => rw [e] at this; cases this
      | some x => rfl
  | n3 p ihp => intro sup h; rw [RunPre] at h; unfold hinted; exact ihp sup h
  | n4 p ihp => intro sup h; rw [RunPre] at h; unfold hinted; exact ihp sup h
  | n5 p q ihp ihq => intro sup h; rw [RunPre] at h; unfold hinted; exact orB_some (ihp sup h.1) (ihq sup h.2)
  | n6 p q r ihp ihq ihr =>
    intro sup h; rw [RunPre] at h; unfold hinted
    exact orB_some (ihp sup h.1) (orB_some (ihq sup h.2.1) (ihr sup h.2.2))
  | n7 p q ihp ihq =>
    intro sup h; rw [RunPre] at h; unfold hinted; exact orB_some (ihp sup h.1) (ihq (some p) h.2)
  | n10 a v q ihv ihq =>
    intro sup h; rw [RunPre] at h; unfold hinted; exact orB_some (ihv sup h.2.1) (ihq sup h.2.2)
  | n11s tag q body ihq => intro sup h; rw [RunPre] at h; unfold hinted; exact orB_some rfl (ihq sup h)
  | n11d tag hh q body ihh ihq =>
    intro sup h; rw [RunPre] at h; unfold hinted; exact orB_some rfl (orB_some (ihh sup h.1) (ihq sup h.2))
  | n12 p q ihp ihq => intro _ _; rfl
  | mean p b q body k ihp ihq => intro _ _; rfl

/-! ## The case `%2` -/

section Call
variable {env : CallEnv} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p q : Nomm} {π : Nat → Nat}
  {g : Gen Map} {region : List Nat}

/-- The run of the formula's formula, or nothing where it is safe. -/
theorem optRunT (hq : RunT rq) (hd : g.drop = false) {th : Jmp} (hn : NOK π g (⟨ofSure Sure.bunt, th⟩ : NextL S)) :
    Ret (if safeFolFol q then pure (⟨ofSure Sure.bunt, th⟩ : NextL S)
      else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM Map (NextL S)) g (Post π g) := by
  split
  · exact Ret.pure (Post.of_up ⟨Up.refl g, hd, hn⟩)
  · exact hq π _ region g hd hn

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
    refine Ret.bind (emit_ret _ dd1) fun opt g2 h2 => ?_
    obtain ⟨rfl, u2, b2, r2, -⟩ := h2
    refine Ret.bind (emit_ret _ (u2.drop.trans dd1)) fun pes g3 h3 => ?_
    obtain ⟨rfl, u3, b3, r3, -⟩ := h3
    unfold monoTryCall
    refine Ret.bind (monoTryLoop_ret g2.bo subNed g.re g1.bo g3 (u3.drop.trans (u2.drop.trans dd1)) (u3.blocks _ b2)
      (fun hm => Nat.lt_irrefl _ (hn _ hm)) (fun x hx => by have := hn x hx; omega)) fun o g4 h4 => ?_
    exact Ret.pure ⟨((u1.trans u2).trans u3).trans h4.1, h4.2.1, by have := h4.1.re; omega, h4.2.2⟩
  · refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
    obtain ⟨u1, d1, n1⟩ := h1
    refine Ret.bind (kerfN_ret d1 n1.laz) fun x g2 h2 => ?_
    obtain ⟨out, pro⟩ := x
    obtain ⟨u2, d2, b2⟩ := h2
    refine Ret.bind (ret_re' g2) fun merged g3 h3 => ?_
    obtain ⟨rfl, u3, r3, d3⟩ := h3
    refine Ret.bind (ret_re' g3) fun subPes g4 h4 => ?_
    obtain ⟨rfl, u4, r4, d4⟩ := h4
    have dd4 : g4.drop = false := d4.trans (d3.trans d2)
    refine Ret.bind (emit_ret _ dd4) fun merge g5 h5 => ?_
    obtain ⟨rfl, u5, b5, r5, -⟩ := h5
    have dd5 := u5.drop.trans dd4
    refine Ret.bind (ret_re' g5) fun proOpt g6 h6 => ?_
    obtain ⟨rfl, u6, r6, d6⟩ := h6
    refine Ret.bind (ret_re' g6) fun proPes g7 h7 => ?_
    obtain ⟨rfl, u7, r7, d7⟩ := h7
    have dd7 : g7.drop = false := d7.trans (d6.trans dd5)
    refine Ret.bind (emit_ret _ dd7) fun opt g8 h8 => ?_
    obtain ⟨rfl, u8, b8, r8, -⟩ := h8
    refine Ret.bind (emit_ret _ (u8.drop.trans dd7)) fun pes g9 h9 => ?_
    obtain ⟨rfl, u9, b9, r9, -⟩ := h9
    have le2 : g.re ≤ g2.re := Nat.le_trans u1.re u2.re
    unfold monoTryCall
    refine Ret.bind (monoTryLoop_ret g8.bo subNed g3.re g7.bo g9 (u9.drop.trans (u8.drop.trans dd7)) (u9.blocks _ b8)
      (fun hm => by have := hn _ hm; omega) (fun x hx => by have := hn x hx; omega)) fun o g10 h10 => ?_
    exact Ret.pure ⟨((((((((u1.trans u2).trans u3).trans u4).trans u5).trans u6).trans u7).trans u8).trans u9).trans
      h10.1, h10.2.1, by have := h10.1.re; omega, h10.2.2⟩

/-- **The direct call with `mono` `&` returns.** -/
theorem callDMR_ret (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true) {b : Bell}
    {key : Option Noun} (hnb : ∃ nb, memoNeed key (env.need b) = some nb ∧ OrdAlloc nb) {goal : CGoalL S}
    (hd : g.drop = false) (hg : GOK π g goal) :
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
    exact (tailT (rp := rp) (Lp := ofSure (lazyReg subPes)) hp hh d2
      (optRunT hq d2 ⟨rfl, b2, lok_ofSure (sok_bunt _)⟩) (lok_ofSure (sok_reg r2))).mono
      fun nex g' h => Post.trans (UpW.of_up (o1.up.trans u2) π) h
  unfold callDMR
  cases goal with
  | next laz th =>
    by_cases hdr : (env.pure b && noneEquivalentL laz) = true
    · simp only [hdr, ↓reduceIte]
      exact tailT (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd
        (optRunT hq hd ⟨hg.args, hg.th, lok_ofSure (sok_bunt _)⟩) (lok_ofSure (sok_bunt _))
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
    (hd : g.drop = false) (hg : GOK π g goal) :
    Ret (callLR env rp rq p q info sup goal region : CM Map (NextL S)) g (Post π g) := by
  unfold callLR
  cases info with
  | none =>
    refine Ret.bind (simpleNextL_ret hd hg) fun nex g1 h1 => ?_
    obtain ⟨u1, d1, n1⟩ := h1
    refine Ret.bind (kerfN_ret d1 n1.laz) fun x g2 h2 => ?_
    obtain ⟨out, pro⟩ := x
    obtain ⟨u2, d2, b2⟩ := h2
    refine Ret.bind (ret_re' g2) fun rSub g3 h3 => ?_
    obtain ⟨rfl, u3, r3, d3⟩ := h3
    refine Ret.bind (ret_re' g3) fun rFol g4 h4 => ?_
    obtain ⟨rfl, u4, r4, d4⟩ := h4
    have dd4 : g4.drop = false := d4.trans (d3.trans d2)
    refine Ret.bind (emit_ret _ dd4) fun o g5 h5 => ?_
    obtain ⟨rfl, u5, b5, r5, -⟩ := h5
    have d5 := u5.drop.trans dd4
    exact (tailT (rp := rp) (Lp := ofSure (lazyReg g2.re)) hp hh d5
      (hq π (CGoalL.next (ofSure (lazyReg g3.re)) (jmp0 g4.bo)) region g5 d5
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
        · refine (emit_ret _ d1).mono fun o g2 h => ?_
          obtain ⟨rfl, u, b', -⟩ := h
          exact ⟨u, u.drop.trans d1, b'⟩
        · refine Ret.bind (simpleNextL_ret d1 (hg.upw (UpW.of_up o1.up π))) fun nex g2 h2 => ?_
          obtain ⟨u2, d2, n2⟩ := h2
          refine Ret.bind (kerfN_ret d2 n2.laz) fun x g3 h3 => ?_
          obtain ⟨out, pro⟩ := x
          obtain ⟨u3, d3, b3⟩ := h3
          refine (emit_ret _ d3).mono fun o g4 h => ?_
          obtain ⟨rfl, u, b', -⟩ := h
          exact ⟨(u2.trans u3).trans u, u.drop.trans d3, b'⟩
      obtain ⟨u2, d2, b2⟩ := h2
      exact (tailT (rp := rp) (Lp := ofSure ⟨subNed, HoonSet.empty⟩) hp hh d2
        (optRunT hq d2 ⟨rfl, b2, lok_ofSure (sok_bunt _)⟩)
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
      exact tailT (rp := rp) (Lp := ofSure Sure.bunt) hp hh hd
        (optRunT hq hd ⟨hth.1, hth.2, lok_ofSure (sok_bunt _)⟩) (lok_ofSure (sok_bunt _))
    · exact main

/-- **The case `%2` returns**, from the totality of the runs of its parts. -/
theorem callLMR_ret {mono : Bool} (hp : RunT rp) (hq : RunT rq) (hh : (hinted env.cod p).isSome = true)
    {info : Option (Bell × Option Noun)} {sup : Option Nomm}
    (hc : ∀ b key, info = some (b, key) → CallPre env mono sup p q b key) {goal : CGoalL S}
    (hd : g.drop = false) (hg : GOK π g goal) :
    Ret (callLMR env mono rp rq p q info sup goal region : CM Map (NextL S)) g (Post π g) := by
  unfold callLMR
  cases mono with
  | true =>
    cases info with
    | none => exact callLR_ret hp hq hh (fun b key e => by cases e) hd hg
    | some bk =>
      obtain ⟨b, key⟩ := bk
      obtain ⟨-, nb, enb, anb, -⟩ := hc b key rfl
      exact callDMR_ret hp hq hh ⟨nb, enb, anb⟩ hd hg
  | false =>
    exact callLR_ret hp hq hh (fun b key e => by
      obtain ⟨-, nb, enb, anb, hs⟩ := hc b key e
      exact ⟨nb, enb, anb, hs rfl⟩) hd hg

end Call

end Comp
end SkaModel
end Formalization
