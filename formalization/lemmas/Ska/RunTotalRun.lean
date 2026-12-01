import lemmas.Ska.RunTotalTree

/-!
# The run returns: the invariant of `(goal, gen)` and the cases of `+run` (track T, README Gaps 34)

Steps 1 to 4 of `MonoRunTotal` put together: ONE invariant of the goal and the state, kept by
every case of `runLCHR env snd mono sup` (the hint-free run and the n-ary run are its instances),
under which the case returns.

* `Lab g o`: block `o` is there, has a tag, and is below the label counter.  `LOK π g l`: the
  lazy need `l` is `LWf` with sure needs that look at no axis `0` and have their registers below
  the counter, labels with `Lab`, and fork pairs by `π`.
* `UpW g π g' π'`: the state grew and `π` is kept below the old label counter (a later run may
  give a pair to a NEW yes label only).  `LOK.upw`: a need that was good stays good, so the need a
  case keeps aside across a sub-run (the tail's, a parked one) is still good after it.
* `NOK π g nex`, `GOK π g goal`: the jump passes no argument (step 1), its block is there, the
  need is `LOK`.  `Post`: what a run returns.  **`RunT R`**: from a state in `%run` mode and a
  goal with `GOK`, every run of `R` returns a `Post`.
* The arms at the invariant: `copyN_ret`, `splitN_ret`, `intoN_ret`, `pastL_ret`, `pastIfL_ret`,
  `lazyBound_ret`, `simpleNextL_ret`, `bombL_ret`, `kerfN_ret`, `medeN_ret`, `collapseN_ret`,
  `lazyShut_ret`, `pastFork_wf`, and **`tailT`** (the shape most cases end in: the run of the
  second part, `+past`, the run of the first part into it, `+copy`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The invariant -/

/-- **A label of a lazy need**: its block is there, has a tag, and is below the label counter. -/
def Lab (g : Gen Map) (o : Nat) : Prop := HasB g o ∧ HasT g o ∧ o < g.bo

theorem Lab.up {g g' : Gen Map} {o : Nat} (h : Lab g o) (u : Up g g') : Lab g' o :=
  ⟨u.blocks _ h.1, u.tags _ h.2.1, Nat.lt_of_lt_of_le h.2.2 u.bo⟩

/-- **A good lazy need at a state**, with the fork pairs `π`. -/
def LOK (π : Nat → Nat) (g : Gen Map) (l : Lazy S) : Prop := LWf (SOK g.re) (Lab g) π l

/-- **The state grew, and the pairs below the old label counter are kept.** -/
def UpW (g : Gen Map) (π : Nat → Nat) (g' : Gen Map) (π' : Nat → Nat) : Prop :=
  Up g g' ∧ ∀ o, o < g.bo → π' o = π o

theorem UpW.refl (g : Gen Map) (π : Nat → Nat) : UpW g π g π := ⟨Up.refl g, fun _ _ => rfl⟩

theorem UpW.of_up {g g' : Gen Map} (u : Up g g') (π : Nat → Nat) : UpW g π g' π := ⟨u, fun _ _ => rfl⟩

theorem UpW.trans {a b c : Gen Map} {π1 π2 π3 : Nat → Nat} (h1 : UpW a π1 b π2) (h2 : UpW b π2 c π3) :
    UpW a π1 c π3 :=
  ⟨h1.1.trans h2.1, fun o ho => (h2.2 o (Nat.lt_of_lt_of_le ho h1.1.bo)).trans (h1.2 o ho)⟩

theorem LOK.upw {π π' : Nat → Nat} {g g' : Gen Map} {l : Lazy S} (h : LOK π g l) (w : UpW g π g' π') :
    LOK π' g' l :=
  LWf.mono (fun s hs => hs.mono w.1.re) (fun o ho => ho.up w.1) (fun o ho => w.2 o ho.2.2) l h

theorem LOK.up {π : Nat → Nat} {g g' : Gen Map} {l : Lazy S} (h : LOK π g l) (u : Up g g') : LOK π g' l :=
  h.upw (UpW.of_up u π)

theorem lok_ofSure {π : Nat → Nat} {g : Gen Map} {s : Sure S} (h : SOK g.re s) : LOK π g (ofSure s) :=
  lwf_ofSure h

/-- What the walks read of a good need. -/
theorem lok_nodes {π : Nat → Nat} {g : Gen Map} {l : Lazy S} (h : LOK π g l) :
    Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < g.re) 0 l ∧ ∀ e ∈ entries l, HasB g e.1 ∧ HasT g e.1 := by
  obtain ⟨h1, h2⟩ := lwf_nodes l h
  exact ⟨⟨h1, fun e he => (h2 e he).2⟩, fun e he => ⟨(h2 e he).1.1, (h2 e he).1.2.1⟩⟩

/-- **A good `next`**: the jump passes no argument, its block is there, the need is good. -/
structure NOK (π : Nat → Nat) (g : Gen Map) (nex : NextL S) : Prop where
  args : nex.th.args = []
  th : HasB g nex.th.there
  laz : LOK π g nex.laz

theorem NOK.upw {π π' : Nat → Nat} {g g' : Gen Map} {nex : NextL S} (h : NOK π g nex) (w : UpW g π g' π') :
    NOK π' g' nex := ⟨h.args, w.1.blocks _ h.th, h.laz.upw w⟩

theorem NOK.up {π : Nat → Nat} {g g' : Gen Map} {nex : NextL S} (h : NOK π g nex) (u : Up g g') : NOK π g' nex :=
  h.upw (UpW.of_up u π)

/-- **A good goal.** -/
def GOK (π : Nat → Nat) (g : Gen Map) : CGoalL S → Prop
  | CGoalL.next laz th => NOK π g ⟨laz, th⟩
  | CGoalL.pick z o => (z.args = [] ∧ HasB g z.there) ∧ (o.args = [] ∧ HasB g o.there)
  | CGoalL.done => True

theorem GOK.upw {π π' : Nat → Nat} {g g' : Gen Map} {goal : CGoalL S} (h : GOK π g goal) (w : UpW g π g' π') :
    GOK π' g' goal := by
  cases goal with
  | next laz th => exact NOK.upw (nex := ⟨laz, th⟩) h w
  | pick z o => exact ⟨⟨h.1.1, w.1.blocks _ h.1.2⟩, ⟨h.2.1, w.1.blocks _ h.2.2⟩⟩
  | done => trivial

/-- **What a run returns**: a later world, in `%run` mode, and a good `next`. -/
def Post (π : Nat → Nat) (g : Gen Map) (nex : NextL S) (g' : Gen Map) : Prop :=
  ∃ π', UpW g π g' π' ∧ g'.drop = false ∧ NOK π' g' nex

theorem Post.of_up {π : Nat → Nat} {g g' : Gen Map} {nex : NextL S}
    (h : Up g g' ∧ g'.drop = false ∧ NOK π g' nex) : Post π g nex g' := ⟨π, UpW.of_up h.1 π, h.2.1, h.2.2⟩

theorem Post.trans {π π1 : Nat → Nat} {g g1 g' : Gen Map} {nex : NextL S} (w : UpW g π g1 π1)
    (h : Post π1 g1 nex g') : Post π g nex g' := by
  obtain ⟨π', w', d, n⟩ := h
  exact ⟨π', w.trans w', d, n⟩

/-- **Every run of `R` returns**, from a state in `%run` mode and a good goal, with a `Post`. -/
def RunT (R : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ (π : Nat → Nat) (goal : CGoalL S) (region : List Nat) (g : Gen Map), g.drop = false → GOK π g goal →
    Ret (R goal region) g (Post π g)

/-! ## The arms at the invariant -/

section Arms
variable {π : Nat → Nat} {g : Gen Map}

/-- `+set-tag` returns; in `%run` mode the block has its tag. -/
theorem setTag_ret (o : Nat) (region : List Nat) (g : Gen Map) :
    Ret (setTag o region : CM Map Unit) g fun _ g' =>
      Up g g' ∧ g'.re = g.re ∧ g'.bo = g.bo ∧ (g.drop = false → HasT g' o) := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [setTag, hd], Up.refl g, rfl, rfl, fun h => by rw [hd] at h; cases h⟩
  · refine ⟨(), { g with tags := HoonMap.put g.tags o region }, by simp [setTag, hd],
      ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun o' h => ?_⟩, rfl, rfl, fun _ => ?_⟩
    · unfold HasT at h ⊢
      simp only [HoonMap.get_put]
      split
      · rfl
      · exact h
    · unfold HasT
      simp only [HoonMap.get_put, if_true, Option.isSome_some]

/-- **`+copy` at the invariant.** -/
theorem copyN_ret {a : NextL S} {b : Lazy S} (hd : g.drop = false) (ha : LOK π g a.laz) (hb : LOK π g b) :
    Ret (copyL a b : CM Map (NextL S)) g fun nex g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex := by
  refine (copyL_ret (Pl := Lab g) hd (fun _ h => h.1) ha hb).mono fun nex g' h => ?_
  obtain ⟨u, w, e, b'⟩ := h
  exact ⟨u, u.drop.trans hd, by rw [e]; rfl, by rw [e]; exact b',
    LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w⟩

/-- **`+split` at the invariant.** -/
theorem splitN_ret {nex : NextL S} (hd : g.drop = false) (hn : LOK π g nex.laz) :
    Ret (splitL nex : CM Map (Lazy S × Lazy S × Nat)) g fun p g' =>
      Up g g' ∧ g'.drop = false ∧ LOK π g' p.1 ∧ LOK π g' p.2.1 ∧ HasB g' p.2.2 := by
  refine (splitL_ret (Pl := Lab g) hd (fun _ h => h.1) hn).mono fun p g' h => ?_
  obtain ⟨u, w1, w2, e, b'⟩ := h
  exact ⟨u, u.drop.trans hd, LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w1,
    LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w2, by rw [e]; exact b'⟩

/-- **`+into` at the invariant**, at an axis that is not `0`. -/
theorem intoN_ret {axe : Nat} (ha : axe ≠ 0) {nex : NextL S} (hd : g.drop = false) (hn : LOK π g nex.laz) :
    Ret (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) g fun p g' =>
      Up g g' ∧ g'.drop = false ∧ LOK π g' p.1 ∧ LOK π g' p.2.1 ∧ HasB g' p.2.2 := by
  refine (intoL_ret (Pl := Lab g) ha hd (fun _ h => h.1) hn).mono fun p g' h => ?_
  obtain ⟨u, w1, w2, e, b'⟩ := h
  exact ⟨u, u.drop.trans hd, LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w1,
    LWf.mono (fun _ h => h) (fun o ho => ho.up u) (fun _ _ => rfl) _ w2, by rw [e]; exact b'⟩

/-- A block under a fresh label, then its tag: the label is a `Lab`. -/
theorem emitTag_ret (b : Blob) (region : List Nat) (hd : g.drop = false) :
    Ret (emit b >>= fun o => setTag o region >>= fun _ => (pure o : CM Map Nat)) g fun o g' =>
      o = g.bo ∧ Up g g' ∧ g'.drop = false ∧ Lab g' g.bo := by
  refine Ret.bind (emit_ret b hd) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, bo1, -⟩ := h1
  refine Ret.bind (setTag_ret g.bo region g1) fun _ g2 h2 => ?_
  obtain ⟨u2, r2, bo2, t2⟩ := h2
  exact Ret.pure ⟨rfl, u1.trans u2, u2.drop.trans (u1.drop.trans hd),
    u2.blocks _ b1, t2 (u1.drop.trans hd), by omega⟩

/-- **`+past` at the invariant**, where `+hinted` returns on the formula: the `next` itself, or
its need parked in a bond behind a new tagged block. -/
theorem pastL_ret {cod : Bell → Option Bool} {nex : NextL S} {nom : Nomm} {region : List Nat} (hd : g.drop = false)
    (hn : NOK π g nex) (hh : (hinted cod nom).isSome = true) :
    Ret (pastL cod nex nom region : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex' := by
  unfold pastL
  split
  · exact Ret.pure ⟨Up.refl g, hd, hn⟩
  · split
    · rename_i h; rw [h] at hh; cases hh
    · exact Ret.pure ⟨Up.refl g, hd, hn⟩
    · refine Ret.bind (emit_ret _ hd) fun o g1 h1 => ?_
      obtain ⟨rfl, u1, b1, r1, bo1, -⟩ := h1
      refine Ret.bind (setTag_ret g.bo region g1) fun _ g2 h2 => ?_
      obtain ⟨u2, r2, bo2, t2⟩ := h2
      have u : Up g g2 := u1.trans u2
      have lab : Lab g2 g.bo := ⟨u2.blocks _ b1, t2 (u1.drop.trans hd), by omega⟩
      have hl := (lwf_iff _).mp (hn.laz.up u)
      refine Ret.pure ⟨u, u.drop.trans hd, rfl, u2.blocks _ b1, ?_⟩
      show LWf _ _ _ _
      rw [lwf_mk, BWf, lwf_mk]
      exact ⟨sok_bunt _, by rw [FWf]; trivial, lab, ⟨hl.1, hl.2.1, by rw [BWf]; trivial⟩, hl.2.2⟩

/-- **`+past-if` at the invariant.** -/
theorem pastIfL_ret {snd : Nomm → NeedOrd → Bool} {nex : NextL S} {nom : Nomm} {region : List Nat}
    (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (pastIfL snd nex nom region : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex' := by
  unfold pastIfL
  split
  · exact Ret.pure ⟨Up.refl g, hd, hn⟩
  · refine Ret.bind (emit_ret _ hd) fun o g1 h1 => ?_
    obtain ⟨rfl, u1, b1, r1, bo1, -⟩ := h1
    refine Ret.bind (setTag_ret g.bo region g1) fun _ g2 h2 => ?_
    obtain ⟨u2, r2, bo2, t2⟩ := h2
    have u : Up g g2 := u1.trans u2
    have lab : Lab g2 g.bo := ⟨u2.blocks _ b1, t2 (u1.drop.trans hd), by omega⟩
    have hl := (lwf_iff _).mp (hn.laz.up u)
    refine Ret.pure ⟨u, u.drop.trans hd, rfl, u2.blocks _ b1, ?_⟩
    show LWf _ _ _ _
    rw [lwf_mk, BWf, lwf_mk]
    exact ⟨sok_bunt _, hl.2.1, lab, ⟨hl.1, by rw [FWf]; trivial, by rw [BWf]; trivial⟩, hl.2.2⟩

/-- **`+lazy-bound` at the invariant** (its assert is step 1). -/
theorem lazyBound_ret {nex : NextL S} {region : List Nat} (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (lazyBound nex region : CM Map (NextL S)) g fun nex' g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex' := by
  unfold lazyBound
  refine Ret.bind (emit_ret _ hd) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, bo1, -⟩ := h1
  refine Ret.bind (setTag_ret g.bo region g1) fun _ g2 h2 => ?_
  obtain ⟨u2, r2, bo2, t2⟩ := h2
  have u : Up g g2 := u1.trans u2
  have lab : Lab g2 g.bo := ⟨u2.blocks _ b1, t2 (u1.drop.trans hd), by omega⟩
  rw [if_pos hn.args]
  refine Ret.pure ⟨u, u.drop.trans hd, rfl, u2.blocks _ b1, ?_⟩
  show LWf _ _ _ _
  rw [lwf_mk, BWf, BWf]
  exact ⟨sok_bunt _, by rw [FWf]; trivial, lab, hn.laz.up u, trivial⟩

/-- **`+simple-next` at the invariant.** -/
theorem simpleNextL_ret {goal : CGoalL S} (hd : g.drop = false) (hg : GOK π g goal) :
    Ret (simpleNextL goal : CM Map (NextL S)) g fun nex g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex := by
  cases goal with
  | next laz th => exact Ret.pure ⟨Up.refl g, hd, hg⟩
  | done =>
    unfold simpleNextL
    refine Ret.bind (ret_re g) fun r g1 e => ?_
    obtain ⟨rfl, hg1⟩ := e
    have u0 : Up g g1 := by rw [hg1]; exact (OnlyRe.succ g).up
    have r1 : g1.re = g.re + 1 := by rw [hg1]
    refine Ret.bind (emit_ret _ (u0.drop.trans hd)) fun o g2 h2 => ?_
    obtain ⟨rfl, u2, b2, r2, -⟩ := h2
    exact Ret.pure ⟨u0.trans u2, u2.drop.trans (u0.drop.trans hd), rfl, b2, lok_ofSure (sok_reg (by omega))⟩
  | pick z o =>
    unfold simpleNextL
    refine Ret.bind (ret_re g) fun r g1 e => ?_
    obtain ⟨rfl, hg1⟩ := e
    have u0 : Up g g1 := by rw [hg1]; exact (OnlyRe.succ g).up
    have r1 : g1.re = g.re + 1 := by rw [hg1]
    refine Ret.bind (emit_ret _ (u0.drop.trans hd)) fun o g2 h2 => ?_
    obtain ⟨rfl, u2, b2, r2, -⟩ := h2
    exact Ret.pure ⟨u0.trans u2, u2.drop.trans (u0.drop.trans hd), rfl, b2, lok_ofSure (sok_reg (by omega))⟩

/-- **`+bomb` at the invariant.** -/
theorem bombL_ret (miss : Option Nat) (hd : g.drop = false) :
    Ret (bombL miss : CM Map (NextL S)) g fun nex g' => Up g g' ∧ g'.drop = false ∧ NOK π g' nex := by
  unfold bombL
  refine Ret.bind (emit_ret _ hd) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, -⟩ := h1
  exact Ret.pure ⟨u1, u1.drop.trans hd, rfl, b1, lok_ofSure (sok_bunt _)⟩

/-- **`+kerf` at the invariant**: a block that is there and a register. -/
theorem kerfN_ret {nex : NextL S} (hd : g.drop = false) (hn : LOK π g nex.laz) :
    Ret (kerf nex : CM Map (Nat × Nat)) g fun p g' => Up g g' ∧ g'.drop = false ∧ HasB g' p.1 := by
  refine (kerf_ret hd (lok_nodes hn).1 (lok_nodes hn).2).mono fun p g' h => ?_
  obtain ⟨rfl, d, u, b⟩ := h
  exact ⟨u, d, b⟩

/-- **`+mede` at the invariant.** -/
theorem medeN_ret (th : Jmp) (som : Noun) {laz : Lazy S} (hd : g.drop = false) (hn : LOK π g laz) :
    Ret (medeL th som laz : CM Map Nat) g fun o g' => Up g g' ∧ g'.drop = false ∧ HasB g' o := by
  refine (medeL_ret th som hd (nodes_mono (fun _ _ h => h.1) (lok_nodes hn).1)
    (fun e he => ((lok_nodes hn).2 e he).1)).mono fun o g' h => ?_
  obtain ⟨rfl, d, u, b⟩ := h
  exact ⟨u, d, b⟩

/-- **`+collapse-lazy-atom` at the invariant.** -/
theorem collapseN_ret {nex : NextL S} (hd : g.drop = false) (hn : NOK π g nex) :
    Ret (collapseLazyAtomL nex : CM Map (Option (Nat × Nat))) g fun _ g' => Up g g' ∧ g'.drop = false := by
  refine (collapse_ret hd hn.args (nodes_mono (fun _ _ h => h.1) (lok_nodes hn.laz).1) hn.th
    (lok_nodes hn.laz).2).mono fun _ g' h => ⟨h.2, h.1⟩

/-- **`+lazy-shut` at the invariant**: the need itself, or one register after `+kern`. -/
theorem lazyShut_ret {o : Nat} {laz : Lazy S} (hd : g.drop = false) (hb : HasB g o) (hn : LOK π g laz) :
    Ret (lazyShut o laz : CM Map (Lazy S)) g fun l g' => Up g g' ∧ g'.drop = false ∧ LOK π g' l := by
  unfold lazyShut
  split
  · exact Ret.pure ⟨Up.refl g, hd, hn⟩
  · obtain ⟨n1, n2⟩ := lok_nodes hn
    refine Ret.bind (kern_ret (o := o) hd ⟨⟨n1.1.1, n1.1.2, hb, fun h => absurd rfl h⟩,
      fun e he => ⟨(n1.2 e he).1, (n1.2 e he).2, (n2 e he).1, fun _ => (n2 e he).2⟩⟩) fun r g' h => ?_
    obtain ⟨rfl, d, lt, u⟩ := h
    exact Ret.pure ⟨u, d, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this lt⟩⟩

/-- **`+past-fork` keeps a good need** (each branch's need bound at the branch's own label). -/
theorem pastFork_wf {cod : Bell → Option Bool} {laz l' : Lazy S} {nom : Nomm} (hn : LOK π g laz)
    (h : pastFork cod laz nom = some l') : LOK π g l' := by
  unfold pastFork at h
  split at h
  · cases h
  · cases h; exact hn
  · cases h
    have hl := (lwf_iff _).mp hn
    show LWf _ _ _ _
    rw [lwf_mk, fwf_iff]
    refine ⟨hl.1, fun e he => ?_, hl.2.2⟩
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    have f0 := (fwf_iff _).mp hl.2.1 e0 he0
    refine ⟨f0.1, ?_, ?_⟩
    · rw [lwf_mk, BWf, BWf]; exact ⟨sok_bunt _, by rw [FWf]; trivial, f0.1.1, f0.2.1, trivial⟩
    · rw [lwf_mk, BWf, BWf]; exact ⟨sok_bunt _, by rw [FWf]; trivial, f0.1.2.1, f0.2.2, trivial⟩

end Arms

/-! ## The tail of a case with two parts -/

/-- **The shape most cases end in**: the run of the second part under `%next Lq thq`, `+past`
over the first part, the run of the first part under `%next Lp` into it, `+copy`. -/
def tailL (cod : Bell → Option Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p : Nomm)
    (region : List Nat) (Lq : Lazy S) (thq : Jmp) (Lp : Lazy S) : CM Map (NextL S) := do
  let nexB ← rq (CGoalL.next Lq thq) region
  let nexB ← pastL cod nexB p region
  let nexA ← rp (CGoalL.next Lp nexB.th) region
  copyL nexA nexB.laz

/-- **The tail returns**, from the totality of its two runs: the need of the first part, kept
aside across the second run, is still good (`LOK.upw`), and so is the second's across the
first. -/
theorem tailT {cod : Bell → Option Bool} {rp rq : CGoalL S → List Nat → CM Map (NextL S)} {p : Nomm}
    (hp : RunT rp) (hq : RunT rq) (hh : (hinted cod p).isSome = true) {π : Nat → Nat} {g : Gen Map}
    {region : List Nat} {Lq Lp : Lazy S} {thq : Jmp} (hd : g.drop = false) (nq : NOK π g ⟨Lq, thq⟩)
    (np : LOK π g Lp) : Ret (tailL cod rp rq p region Lq thq Lp) g (Post π g) := by
  unfold tailL
  refine Ret.bind (hq π (CGoalL.next Lq thq) region g hd nq) fun nexB g1 h1 => ?_
  obtain ⟨π1, w1, d1, n1⟩ := h1
  refine Ret.bind (pastL_ret d1 n1 hh) fun nexB' g2 h2 => ?_
  obtain ⟨u2, d2, n2⟩ := h2
  have w2 : UpW g π g2 π1 := w1.trans (UpW.of_up u2 π1)
  refine Ret.bind (hp π1 (CGoalL.next Lp nexB'.th) region g2 d2 ⟨n2.args, n2.th, np.upw w2⟩) fun nexA g3 h3 => ?_
  obtain ⟨π2, w3, d3, n3⟩ := h3
  refine (copyN_ret d3 n3.laz (n2.laz.upw w3)).mono fun nex g4 h4 => ?_
  exact ⟨π2, (w2.trans w3).trans (UpW.of_up h4.1 π2), h4.2.1, h4.2.2⟩

end Comp
end SkaModel
end Formalization
