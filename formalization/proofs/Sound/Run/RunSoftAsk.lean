import proofs.Sound.Run.RunSoftHyb

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The invariant `AllOK` behind one `softAsk`


`+soft-ask` (`softAsk` of `CollapseSpecSoft.lean`) is the one writer of `soft.gen` behind
`+soft-bond`: it puts a request `(src, ned, node, pre)` in front of the recorded requests of one open call and
writes nothing else.  Its callers are the gates of `+run` at a soft entry (`kernGateS` and its like), `softRecord`
and the two sites of `+coerce-lazy` (`sureNoneS`, `sureLoopS`).

1. `Reach.frame`, `Before.frame`: `Reach`, `Before` of a state that differs in the recorded requests only.
2. `asked s o c q`: the state with the request `q` recorded at the open call `o`; `asked_stOK`: it keeps `StOK`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The cuts read `cond.gen` at the sources only -/

/-- The step neither reads nor writes `cond.gen`. -/
def CBlind {α : Type} (m : CM TM α) : Prop :=
  ∀ (g : Gen TM) (a : α) (g' : Gen TM) (c : TM (Nat × List Nat)), m g = some (a, g') →
    m { g with cond := c } = some (a, { g' with cond := c })

theorem CBlind.pure {α : Type} (a : α) : CBlind (Pure.pure a : CM TM α) := fun g a' g' c h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; rfl

theorem CBlind.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : CBlind m) (hf : ∀ a, CBlind (f a)) :
    CBlind (m >>= f) := fun g b g' c h => by
  obtain ⟨a, g1, h1, h2⟩ := bindC_some h
  show (m { g with cond := c }).bind (fun p => f p.1 p.2) = _
  rw [hm g a g1 c h1]
  exact hf a g1 b g' c h2

theorem CBlind.crash {α : Type} : CBlind (crashM : CM TM α) := fun g a g' c h => by cases h

theorem CBlind.re : CBlind (re : CM TM Nat) := fun g a g' c h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
  cases h'; rfl

/-- One step of the walk over the text. -/
macro "cblind_step" : tactic => `(tactic| first
  | exact CBlind.pure _ | exact CBlind.crash | exact CBlind.re
  | assumption | refine CBlind.bind ?_ (fun _ => ?_) | split)

/-! ## 2. The label sets of a state that differs in the recorded requests -/

/-- `Reach` of a state whose blocks are old blocks with the same terminator and whose open calls are old ones
with the same `out` and kind. -/
theorem Reach.frame {s s' : GenSf TM}
    (hg : ∀ x b', HoonMap.get (unpM s'.g) x = some b' → ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin)
    (hs : ∀ x c', HoonMap.get s'.soft x = some c' →
      ∃ c, HoonMap.get s.soft x = some c ∧ c'.out = c.out ∧ c'.kin = c.kin)
    {a x : Nat} (h : Reach s' a x) : Reach s a x := by
  induction h with
  | refl => exact Reach.refl
  | jmp _ hb hj ih =>
    obtain ⟨b, hb0, e⟩ := hg _ _ hb
    exact Reach.jmp ih hb0 (by rw [← e]; exact hj)
  | soft _ hc hk ih =>
    obtain ⟨c, hc0, e1, e2⟩ := hs _ _ hc
    rw [e1]
    exact Reach.soft ih hc0 (by rw [← e2]; exact hk)

/-- `Before` of a state whose blocks are old blocks with the same terminator and whose open calls are old ones
with the same `out` and kind. -/
theorem Before.frame {s s' : GenSf TM}
    (hg : ∀ x b', HoonMap.get (unpM s'.g) x = some b' → ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin)
    (hs : ∀ x c', HoonMap.get s'.soft x = some c' →
      ∃ c, HoonMap.get s.soft x = some c ∧ c'.out = c.out ∧ c'.kin = c.kin)
    {o t x : Nat} (h : Before s' o t x) : Before s o t x := by
  induction h with
  | refl => exact Before.refl
  | jmp hx hb hj _ ih =>
    obtain ⟨b, hb0, e⟩ := hg _ _ hb
    exact Before.jmp hx hb0 (by rw [← e]; exact hj) ih
  | soft hx hc hk _ ih =>
    obtain ⟨c, hc0, e1, e2⟩ := hs _ _ hc
    rw [e1] at ih
    exact Before.soft hx hc0 (by rw [← e2]; exact hk) ih

/-! ## 3. The step per `softAsk` call -/

/-- The state behind an ask: the call `c` at `o` has the request `q` in front of its recorded requests. -/
def asked (s : GenSf TM) (o : Nat) (c : SoftCall) (q : Nat × Need × Nat × Nat) : GenSf TM :=
  ⟨s.g, HoonMap.put s.soft o { c with req := q :: c.req }, s.sofp⟩

section ask

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {c : SoftCall} {q : Nat × Need × Nat × Nat}

theorem asked_soft (s : GenSf TM) (o : Nat) (c : SoftCall) (q : Nat × Need × Nat × Nat) (x : Nat) :
    HoonMap.get (asked s o c q).soft x = if x = o then some { c with req := q :: c.req } else HoonMap.get s.soft x :=
  HoonMap.get_put _ _ _ _

/-- An open call behind the ask is the asked call with its new request or an old call as it was. -/
theorem asked_old (hc : HoonMap.get s.soft o = some c) {x : Nat} {e : SoftCall}
    (h : HoonMap.get (asked s o c q).soft x = some e) :
    (x = o ∧ e = { c with req := q :: c.req }) ∨ (x ≠ o ∧ HoonMap.get s.soft x = some e) := by
  rw [asked_soft] at h
  by_cases hx : x = o
  · rw [ite_eq_left hx] at h; cases h; exact Or.inl ⟨hx, rfl⟩
  · rw [ite_eq_right hx] at h; exact Or.inr ⟨hx, h⟩

theorem asked_none (hc : HoonMap.get s.soft o = some c) {x : Nat} (h : HoonMap.get s.soft x = none) :
    HoonMap.get (asked s o c q).soft x = none := by
  rw [asked_soft, ite_eq_right (fun hx => by rw [hx, hc] at h; cases h)]; exact h

theorem asked_some (hc : HoonMap.get s.soft o = some c) {x : Nat} {e : SoftCall}
    (h : HoonMap.get (asked s o c q).soft x = some e) :
    ∃ e0, HoonMap.get s.soft x = some e0 ∧ e.out = e0.out ∧ e.kin = e0.kin ∧ e.head = e0.head ∧
      e.last = e0.last ∧ e.plain = e0.plain ∧ e.ned = e0.ned ∧ e.sur = e0.sur ∧ e.b = e0.b ∧ e.pros = e0.pros ∧
      ownL x e = ownL x e0 := by
  rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
  · exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨e, h', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What (SHAPE) reads of a call is the same behind an ask. -/
theorem asked_shape (hc : HoonMap.get s.soft o = some c) {x : Nat} {e : SoftCall}
    (h : HoonMap.get (asked s o c q).soft x = some e) :
    ∃ e0, HoonMap.get s.soft x = some e0 ∧ e.head = e0.head ∧ e.last = e0.last ∧ e.plain = e0.plain ∧
      e.ned = e0.ned ∧ e.sur = e0.sur ∧ e.b = e0.b ∧ e.kin = e0.kin ∧ e.key = e0.key ∧ e.rin = e0.rin ∧
      e.pros = e0.pros ∧ e.out = e0.out ∧ e.aux = e0.aux := by
  rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
  · exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨e, h', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem asked_reach (hc : HoonMap.get s.soft o = some c) {a x : Nat} (h : Reach (asked s o c q) a x) :
    Reach s a x :=
  Reach.frame (s := s) (s' := asked s o c q) (fun _ b' hb' => ⟨b', hb', rfl⟩) (fun _ _ h' => by
    obtain ⟨e0, h0, e1, e2, _⟩ := asked_some hc h'
    exact ⟨e0, h0, e1, e2⟩) h

/-- `StOK` behind an ask of a register and a need below `re-gen`. -/
theorem asked_stOK (hok : StOK s) (hc : HoonMap.get s.soft o = some c) (hq1 : q.1 < s.g.re)
    (hq2 : ∀ r ∈ flattenNeed q.2.1, r < s.g.re) : StOK (asked s o c q) := by
  have hsome := fun x e (h : HoonMap.get (asked s o c q).soft x = some e) => asked_some (q := q) hc h
  refine ⟨hok.nodrop, hok.lab, ?_, hok.defs, hok.cond, hok.uses, ?_, hok.tagl, ?_, ?_, hok.zero⟩
  · obtain ⟨rank, h1, h2⟩ := hok.acyc
    refine ⟨rank, h1, fun x e h hk => ?_⟩
    obtain ⟨e0, h0, e1, e2, _⟩ := hsome x e h
    rw [e1]; exact h2 x e0 h0 (by rw [← e2]; exact hk)
  · intro l p hl
    have := hok.sofp l p hl
    show (HoonMap.get (asked s o c q).soft p.o).isSome = true
    rw [asked_soft]
    split
    · rfl
    · exact this
  · refine hok.dom.mono (Nat.le_refl _) (fun x b' hb' => Or.inl ⟨b', hb', rfl, id⟩)
      (fun x e h => ?_) (fun x hx => asked_none hc hx) (fun l sp hl => ⟨l, sp, hl, rfl⟩) hok.dom.nodes
      (hok.dom.shape.soft rfl (fun x e h => ?_))
    · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, _, e11, e12⟩ := asked_shape hc h
      obtain ⟨_, h0', e1, e2, e3, e4, e5, _⟩ := hsome x e h
      rw [h0] at h0'; cases h0'
      exact ⟨e0, h0, e3, e1, e2, e5, e4, e12⟩
    · exact asked_shape hc h
  · refine ⟨fun x e h => ?_, fun x e h hk => ?_, fun x e h => ?_, fun x e h hk => ?_, fun x e h y hy => ?_, hok.soft.lab,
      fun x e h hk2 ep body ha => ?_⟩
    rotate_right
    · rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
      · exact hok.soft.epi _ c hc hk2 ep body ha
      · exact hok.soft.epi x e h' hk2 ep body ha
    · obtain ⟨e0, h0, _⟩ := hsome x e h
      exact hok.soft.key x e0 h0
    · obtain ⟨e0, h0, e1, e2, _⟩ := hsome x e h
      rw [e1]; exact hok.soft.out x e0 h0 (by rw [← e2]; exact hk)
    · obtain ⟨e0, h0, _, e2, _, _, _, e6, _, _, e9, _⟩ := hsome x e h
      rw [e6, e2, e9]; exact hok.soft.regs x e0 h0
    · rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
      · exact hok.soft.pros _ c hc hk
      · exact hok.soft.pros x e h' hk
    · rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨_, h'⟩
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact ⟨hq1, hq2⟩
        · exact hok.soft.req _ c hc y hy'
      · exact hok.soft.req x e h' y hy

end ask

end Formalization.SkaModel.RunSpec
