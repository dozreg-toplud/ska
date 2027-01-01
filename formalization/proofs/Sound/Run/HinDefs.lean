import proofs.Sound.Run.HinPrim
import proofs.Model.Ska.CompRingRunH

/-! # Every definition under the soft walk: its frame

One lemma `fr_foo : Hk.ok1 G foo` per definition in the closure of `runLCS2` that is a step of `CM` / `CMS` or takes
or hands back ops, in the order of dependency (the order of `proofs/Sound/Run/NoSubDefs.lean`).  `hk_def foo` is the
generic tactic on the text of a definition that is not recursive, `hk_rec foo` the same under the induction of the
definition.  The proofs that are not one of these two lines say why. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {G : GP} {h : List Hin}


/-! ## The steps that write at labels they did not make: `+fork-need`, `+insert-hop`

`emir` at a label that `+oo` gave, and `+insert-hop`, have no frame of their own.  Here are the states behind
`+fork-need` and behind the blocks of `+meet-lax`, read off the text, and the frames of the two places that use
them: the fork of `%6` (`fr_fork`, `vl_fork`) and `+meet-lax` (`meetLax_pre`). -/

theorem bind_some' {σ α β : Type} {x : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (e : (x >>= f) s = some r) : ∃ a s1, x s = some (a, s1) ∧ f a s1 = some r := by
  have e' : (x s).bind (fun p => f p.1 p.2) = some r := e
  cases hx : x s with
  | none => rw [hx] at e'; exact nomatch e'
  | some p => rw [hx] at e'; exact ⟨p.1, p.2, rfl, e'⟩

/-- A step of `CM` that leaves the blocks, `bo-gen` and the mode as they were. -/
def SameB {α : Type} (m : CM Map α) : Prop :=
  ∀ g a g', m g = some (a, g') → g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop

theorem SameB.pure {α : Type} (a : α) : SameB (Pure.pure a : CM Map α) := fun g b g' e => by
  have e' : some (a, g) = some (b, g') := e
  cases e'; exact ⟨rfl, rfl, rfl⟩

theorem SameB.bind {α β : Type} {f : CM Map α} {k : α → CM Map β} (hf : SameB f) (hk : ∀ a, SameB (k a)) :
    SameB (f >>= k) := fun g b g' e => by
  obtain ⟨a, g1, e1, e2⟩ := bind_some' e
  obtain ⟨h1, h2, h3⟩ := hf g a g1 e1
  obtain ⟨k1, k2, k3⟩ := hk a g1 b g' e2
  exact ⟨k1.trans h1, k2.trans h2, k3.trans h3⟩

theorem sameB_re : SameB (re : CM Map Nat) := fun g a g' e => by cases e; exact ⟨rfl, rfl, rfl⟩

theorem sameB_forkNeedGo : ∀ ned : Need, SameB (forkNeedGo ned : CM Map (Need × Need))
  | Need.none => by unfold forkNeedGo; exact SameB.pure _
  | Need.this _ => by
    unfold forkNeedGo
    exact SameB.bind sameB_re (fun _ => SameB.bind sameB_re (fun _ => SameB.pure _))
  | Need.pair p q => by
    unfold forkNeedGo
    exact SameB.bind (sameB_forkNeedGo p) (fun x => by
      obtain ⟨_, _⟩ := x
      exact SameB.bind (sameB_forkNeedGo q) (fun y => by obtain ⟨_, _⟩ := y; exact SameB.pure _))
  | Need.both _ a t => by
    unfold forkNeedGo
    exact SameB.bind sameB_re (fun _ => SameB.bind sameB_re (fun _ =>
      SameB.bind (sameB_forkNeedGo a) (fun x => by
        obtain ⟨_, _⟩ := x
        exact SameB.bind (sameB_forkNeedGo t) (fun y => by obtain ⟨_, _⟩ := y; exact SameB.pure _))))
  | Need.lax _ _ a t => by
    unfold forkNeedGo
    exact SameB.bind sameB_re (fun _ => SameB.bind sameB_re (fun _ => SameB.bind sameB_re (fun _ =>
      SameB.bind sameB_re (fun _ => SameB.bind (sameB_forkNeedGo a) (fun x => by
        obtain ⟨_, _⟩ := x
        exact SameB.bind (sameB_forkNeedGo t) (fun y => by obtain ⟨_, _⟩ := y; exact SameB.pure _))))))

theorem sameB_copyTag (frm : Nat) (tos : List Nat) : SameB (copyTag frm tos : CM Map Unit) := fun s a s' e => by
  unfold copyTag at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl⟩
  · cases hg : HoonMap.get s.tags frm with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, rfl, rfl⟩

theorem sameB_proxy (r o : Nat) : SameB (proxy r o : CM Map Nat) := fun s a s' e => by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl⟩
  · cases hg : HoonMap.get s.tags o with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, rfl, rfl⟩

/-- `+emir` in a state that emits code. -/
theorem emir_spec {o : Nat} {b : Blob} {g g' : Gen Map} (e : emir o b g = some ((), g')) (hd : g.drop = false) :
    g'.blocks = HoonMap.put g.blocks o b ∧ g'.bo = g.bo ∧ g'.drop = false := by
  have e' : some ((), (if g.drop then g else { g with blocks := HoonMap.put g.blocks o b } : Gen Map)) =
      some ((), g') := e
  simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and] at e'
  subst e'
  exact ⟨rfl, rfl, rfl⟩

/-- **The state behind `+fork-need`**, in a state that emits code: the join at `bo-gen`, and the two blocks that
hop to it at the labels given. -/
theorem forkNeed_spec {t : Need} {oin o0 o1 : Nat} {g g' : Gen Map} {x : Need × Need}
    (e : forkNeed t oin o0 o1 g = some (x, g')) (hd : g.drop = false) :
    g'.bo = g.bo + 1 ∧ g'.drop = false ∧ ∃ a0 a1, g'.blocks =
      HoonMap.put (HoonMap.put (HoonMap.put g.blocks g.bo ⟨flattenNeed t, [], Termin.hop (jmp0 oin)⟩)
        o0 ⟨[], [], Termin.hop ⟨a0, g.bo⟩⟩) o1 ⟨[], [], Termin.hop ⟨a1, g.bo⟩⟩ := by
  unfold forkNeed at e
  obtain ⟨⟨n0, n1⟩, g1, e1, e⟩ := bind_some' e
  obtain ⟨s1, s2, s3⟩ := sameB_forkNeedGo t g _ g1 e1
  dsimp only at e
  obtain ⟨barg, g2, e2, e⟩ := bind_some' e
  obtain ⟨m1, m2, m3, m4⟩ := emit_spec e2
  have hd1 : g1.drop = false := s3.trans hd
  simp only [hd1, Bool.false_eq_true, ↓reduceIte] at m4
  obtain ⟨_, g3, e3, e⟩ := bind_some' e
  obtain ⟨p1, p2, p3⟩ := emir_spec e3 (m3.trans hd1)
  obtain ⟨_, g4, e4, e⟩ := bind_some' e
  obtain ⟨q1, q2, q3⟩ := emir_spec e4 p3
  have e' : some ((n0, n1), g4) = some (x, g') := e
  cases e'
  refine ⟨by rw [q2, p2, m2, s2], q3, (flattenNeed n0).map some, (flattenNeed n1).map some, ?_⟩
  rw [q1, p1, m4, s1, m1, s2]

/-- **The state behind `+insert-hop`**, in a state that emits code. -/
theorem insertHop_spec {a o1 o2 : Nat} {g g' : Gen Map} (e : insertHop a o1 o2 g = some ((), g'))
    (hd : g.drop = false) :
    ∃ b, HoonMap.get g.blocks a = some b ∧ g'.bo = g.bo ∧ g'.drop = false ∧
      g'.blocks = HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
        { b with body := [], fin := Termin.hop ⟨[], o1⟩ } := by
  unfold insertHop at e
  rw [ite_eq_right (by rw [hd]; simp)] at e
  cases hb : HoonMap.get g.blocks a with
  | none => rw [hb] at e; exact nomatch e
  | some b =>
    rw [hb] at e
    dsimp only [Option.bind] at e
    split at e
    · split at e
      · exact nomatch e
      · cases e; exact ⟨b, rfl, rfl, hd, rfl⟩
    · exact nomatch e

theorem midG_hop (par : List Nat) (j : Jmp) (st : List Hin) : MidG G ⟨par, [], Termin.hop j⟩ st ↔ G j.there st :=
  (MidG.quiet (fun _ hp => by cases hp)).trans (ok2_hop j)

theorem midG_brz (par : List Nat) (r : Nat) (z o : Jmp) (st : List Hin) :
    MidG G ⟨par, [], Termin.brz r z o⟩ st ↔ (G z.there st ∧ G o.there st) :=
  (MidG.quiet (fun _ hp => by cases hp)).trans (ok2_brz r z o)

/-- **The fork of `%6`**: two labels from `+oo` and `+fork-sure` at them.  The state behind has the labels from
its `bo-gen` up free, its old blocks as they were, and the two labels safe where the target of the fork is. -/
theorem fork_core {sur : Sure S} {t o0 o1 : Nat} {x : Sure S × Sure S} {g g1 g2 g3 : Gen Map}
    (e0 : oo g = some (o0, g1)) (e1 : oo g1 = some (o1, g2)) (e2 : forkSure sur t o0 o1 g2 = some (x, g3))
    (w : Fresh g) :
    Fresh g3 ∧ ∀ G : GP, Emb G g3 → Emb G g ∧ ∀ st, G t st → G o0 st ∧ G o1 st := by
  cases e0
  cases e1
  unfold forkSure at e2
  obtain ⟨⟨n0, n1⟩, g4, e3, e2⟩ := bind_some' e2
  have e' : some ((⟨n0, sur.lok⟩, ⟨n1, sur.lok⟩), g4) = some (x, g3) := e2
  cases e'
  obtain ⟨hbo, hdr, a0, a1, hbl⟩ := forkNeed_spec e3 w.1
  have hbo' : g3.bo = g.bo + 3 := hbo
  have hbl' : g3.blocks = HoonMap.put (HoonMap.put (HoonMap.put g.blocks (g.bo + 1 + 1)
      ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 t)⟩) g.bo ⟨[], [], Termin.hop ⟨a0, g.bo + 1 + 1⟩⟩)
      (g.bo + 1) ⟨[], [], Termin.hop ⟨a1, g.bo + 1 + 1⟩⟩ := hbl
  refine ⟨⟨hdr, fun o ho => ?_⟩, fun G hi => ⟨fun o b hg => ?_, fun st ht => ?_⟩⟩
  · rw [hbl', HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
      HoonMap.get_put, ite_eq_right (by omega)]
    exact w.2 o (by omega)
  · have hlt := w.lt hg
    refine hi o b ?_
    rw [hbl', HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
      HoonMap.get_put, ite_eq_right (by omega)]
    exact hg
  · have hj : G (g.bo + 1 + 1) st := by
      rw [hi (g.bo + 1 + 1) ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 t)⟩ (by
        rw [hbl', HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
          HoonMap.get_put, ite_eq_left rfl]) st, midG_hop]
      exact ht
    constructor
    · rw [hi g.bo ⟨[], [], Termin.hop ⟨a0, g.bo + 1 + 1⟩⟩ (by
        rw [hbl', HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_left rfl]) st, midG_hop]
      exact hj
    · rw [hi (g.bo + 1) ⟨[], [], Termin.hop ⟨a1, g.bo + 1 + 1⟩⟩ (by
        rw [hbl', HoonMap.get_put, ite_eq_left rfl]) st, midG_hop]
      exact hj

theorem fr_fork {β : Type} [Hk β] (sur : Sure S) (t : Nat) {k : Nat → Nat → Sure S × Sure S → CM Map β}
    (hk : ∀ o0 o1 x, Fr G Fresh (Emb G) (k o0 o1 x)) :
    Fr G Fresh (Emb G) (oo >>= fun o0 => oo >>= fun o1 => forkSure sur t o0 o1 >>= fun x => k o0 o1 x) :=
  ⟨fun g b g' e => by
    obtain ⟨o0, g1, e0, e⟩ := bind_some' e
    obtain ⟨o1, g2, e1, e⟩ := bind_some' e
    obtain ⟨x, g3, e2, e⟩ := bind_some' e
    have hk' := (hk o0 o1 x).keep g3 b g' e
    refine ⟨hk'.1, fun w => hk'.2.1 (fork_core e0 e1 e2 w).1, fun w hi => ?_⟩
    obtain ⟨w3, hc⟩ := fork_core e0 e1 e2 w
    exact (hc G (hk'.2.2 w3 hi)).1⟩

theorem vl_fork {β : Type} [Hk β] {R : β → Prop} (sur : Sure S) (t : Nat)
    {k : Nat → Nat → Sure S × Sure S → CM Map β} (ht : G t h)
    (hk1 : ∀ o0 o1 x, Fr G Fresh (Emb G) (k o0 o1 x))
    (hk : ∀ o0 o1 x, G o0 h → G o1 h → Val G h Fresh (Emb G) (k o0 o1 x) R) :
    Val G h Fresh (Emb G) (oo >>= fun o0 => oo >>= fun o1 => forkSure sur t o0 o1 >>= fun x => k o0 o1 x) R :=
  ⟨fun g b g' e w hi => by
    obtain ⟨o0, g1, e0, e⟩ := bind_some' e
    obtain ⟨o1, g2, e1, e⟩ := bind_some' e
    obtain ⟨x, g3, e2, e⟩ := bind_some' e
    obtain ⟨w3, hc⟩ := fork_core e0 e1 e2 w
    obtain ⟨-, hgo⟩ := hc G ((hk1 o0 o1 x).keep g3 b g' e |>.2.2 w3 hi)
    exact (hk o0 o1 x (hgo h ht).1 (hgo h ht).2).keep g3 b g' e w3 hi⟩

theorem liftS_some' {α : Type} {m : CM Map α} {s s' : GenSf Map} {a : α} (e : liftS m s = some (a, s')) :
    ∃ g', m s.g = some (a, g') ∧ s' = { s with g := g' } := by
  unfold liftS at e
  cases hm : m s.g with
  | none => rw [hm] at e; exact nomatch e
  | some p => rw [hm] at e; cases e; exact ⟨p.2, rfl, rfl⟩

theorem frS_fork {β : Type} [Hk β] (sur : Sure S) (t : Nat) {k : Nat → Nat → Sure S × Sure S → CMS Map β}
    (hk : ∀ o0 o1 x, Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (k o0 o1 x)) :
    Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (liftS oo >>= fun o0 => liftS oo >>= fun o1 => liftS (forkSure sur t o0 o1) >>= fun x => k o0 o1 x) :=
  ⟨fun s b s' e => by
    obtain ⟨o0, s1, e0, e⟩ := bind_some' e
    obtain ⟨g1, f0, rfl⟩ := liftS_some' e0
    obtain ⟨o1, s2, e1, e⟩ := bind_some' e
    obtain ⟨g2, f1, rfl⟩ := liftS_some' e1
    obtain ⟨x, s3, e2, e⟩ := bind_some' e
    obtain ⟨g3, f2, rfl⟩ := liftS_some' e2
    have hk' := (hk o0 o1 x).keep _ b s' e
    refine ⟨hk'.1, fun w => hk'.2.1 (fork_core f0 f1 f2 w).1, fun w hi => ?_⟩
    obtain ⟨w3, hc⟩ := fork_core f0 f1 f2 w
    exact (hc G (hk'.2.2 w3 hi)).1⟩

theorem vlS_fork {β : Type} [Hk β] {R : β → Prop} (sur : Sure S) (t : Nat)
    {k : Nat → Nat → Sure S × Sure S → CMS Map β} (ht : G t h)
    (hk1 : ∀ o0 o1 x, Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (k o0 o1 x))
    (hk : ∀ o0 o1 x, G o0 h → G o1 h →
      Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (k o0 o1 x) R) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (liftS oo >>= fun o0 => liftS oo >>= fun o1 => liftS (forkSure sur t o0 o1) >>= fun x => k o0 o1 x) R :=
  ⟨fun s b s' e w hi => by
    obtain ⟨o0, s1, e0, e⟩ := bind_some' e
    obtain ⟨g1, f0, rfl⟩ := liftS_some' e0
    obtain ⟨o1, s2, e1, e⟩ := bind_some' e
    obtain ⟨g2, f1, rfl⟩ := liftS_some' e1
    obtain ⟨x, s3, e2, e⟩ := bind_some' e
    obtain ⟨g3, f2, rfl⟩ := liftS_some' e2
    obtain ⟨w3, hc⟩ := fork_core f0 f1 f2 w
    obtain ⟨-, hgo⟩ := hc G ((hk1 o0 o1 x).keep _ b s' e |>.2.2 w3 hi)
    exact (hk o0 o1 x (hgo h ht).1 (hgo h ht).2).keep _ b s' e w3 hi⟩

/-- **The blocks of `+meet-lax`**: the run is its first eight steps, which put five blocks in front of what the
block `o` held, and the two arms.  The state behind the eight steps has the labels from its `bo-gen` up free, and
its tie to `G` gives the tie of the state before: `o` hops to the test, the test goes to the two arms, both hop
to the join, the join hops to a block with the body and the terminator that `o` had. -/
theorem meetLax_pre {o g r : Nat} {a tt t : Need} {s s' : Gen Map}
    (e : meetLax o g r a tt t s = some ((), s')) (w : Fresh s) :
    ∃ (s8 s9 : Gen Map) (o0 o1 : Nat) (t0 t1 : Need), Fresh s8 ∧ (∀ G : GP, Emb G s8 → Emb G s) ∧
      meet o0 (Need.this r) t0 s8 = some ((), s9) ∧ meet o1 (Need.pair a tt) t1 s9 = some ((), s') := by
  rw [meetLax] at e
  obtain ⟨o0, g1, e1, e⟩ := bind_some' e
  cases e1
  obtain ⟨o1, g2, e2, e⟩ := bind_some' e
  cases e2
  obtain ⟨oin, g3, e3, e⟩ := bind_some' e
  cases e3
  obtain ⟨_, g4, e4, e⟩ := bind_some' e
  obtain ⟨c1, c2, c3⟩ := sameB_copyTag _ _ _ _ _ e4
  obtain ⟨⟨t0, t1⟩, g5, e5, e⟩ := bind_some' e
  obtain ⟨f1, f2, a0, a1, f3⟩ := forkNeed_spec e5 (c3.trans w.1)
  dsimp only at e
  obtain ⟨p, g6, e6, e⟩ := bind_some' e
  obtain ⟨p1, p2, p3⟩ := sameB_proxy _ _ _ _ _ e6
  obtain ⟨oif, g7, e7, e⟩ := bind_some' e
  obtain ⟨i1, i2, i3, i4⟩ := emit_spec e7
  have hd6 : g6.drop = false := p3.trans f2
  simp only [hd6, Bool.false_eq_true, ↓reduceIte] at i4
  obtain ⟨_, g8, e8, e⟩ := bind_some' e
  obtain ⟨b, hb, j1, j2, j3⟩ := insertHop_spec e8 (i3.trans hd6)
  obtain ⟨_, g9, e9, e⟩ := bind_some' e
  refine ⟨g8, g9, _, _, t0, t1, ?_, ?_, e9, e⟩
  all_goals
    have hbo4 : g4.bo = s.bo + 3 := c2
    have hbo5 : g5.bo = s.bo + 4 := by rw [f1, hbo4]
    have hbo6 : g6.bo = s.bo + 4 := p2.trans hbo5
    have hbo8 : g8.bo = s.bo + 5 := by rw [j1, i2, hbo6]
    have hB7 : g7.blocks = HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put s.blocks (s.bo + 3)
        ⟨flattenNeed t, [], Termin.hop (jmp0 (s.bo + 1 + 1))⟩) s.bo ⟨[], [], Termin.hop ⟨a0, s.bo + 3⟩⟩)
        (s.bo + 1) ⟨[], [], Termin.hop ⟨a1, s.bo + 3⟩⟩) (s.bo + 4)
        ⟨[], [], Termin.brz p (jmp0 s.bo) (jmp0 (s.bo + 1))⟩ := by
      rw [i4, p1, f3, c1, hbo6, hbo4]
    have hB8 : g8.blocks = HoonMap.put (HoonMap.put g7.blocks (s.bo + 1 + 1) ⟨[], b.body, b.fin⟩) o
        { b with body := [], fin := Termin.hop ⟨[], s.bo + 4⟩ } := by
      rw [j3, i1, hbo6]
    -- the block that `o` held: a block of the state before, or one of the four new blocks
    have hob : o < s.bo + 5 := by
      apply Nat.lt_of_not_le
      intro hle
      rw [hB7, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
        HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
        w.2 o (by omega)] at hb
      cases hb
  · refine ⟨j2, fun x hx => ?_⟩
    rw [hbo8] at hx
    rw [hB8, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), hB7,
      HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
      HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)]
    exact w.2 x (by omega)
  · intro G hi o' b' hg' st
    have hlt := w.lt hg'
    by_cases ho : o' = o
    · subst ho
      have hbb : b = b' := by
        rw [hB7, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
          HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), hg'] at hb
        exact (Option.some.inj hb).symm
      subst hbb
      have k1 := hi o' { b with body := [], fin := Termin.hop ⟨[], s.bo + 4⟩ } (by
        rw [hB8, HoonMap.get_put, ite_eq_left rfl]) st
      have k2 := hi (s.bo + 4) ⟨[], [], Termin.brz p (jmp0 s.bo) (jmp0 (s.bo + 1))⟩ (by
        rw [hB8, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), hB7,
          HoonMap.get_put, ite_eq_left rfl]) st
      have k3 := hi s.bo ⟨[], [], Termin.hop ⟨a0, s.bo + 3⟩⟩ (by
        rw [hB8, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), hB7,
          HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
          HoonMap.get_put, ite_eq_left rfl]) st
      have k4 := hi (s.bo + 1) ⟨[], [], Termin.hop ⟨a1, s.bo + 3⟩⟩ (by
        rw [hB8, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), hB7,
          HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_left rfl]) st
      have k5 := hi (s.bo + 3) ⟨flattenNeed t, [], Termin.hop (jmp0 (s.bo + 1 + 1))⟩ (by
        rw [hB8, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega), hB7,
          HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
          HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_left rfl]) st
      have k6 := hi (s.bo + 1 + 1) ⟨[], b.body, b.fin⟩ (by
        rw [hB8, HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_left rfl]) st
      rw [midG_hop] at k1 k3 k4 k5
      rw [midG_brz] at k2
      dsimp only [jmp0] at k1 k2 k3 k4 k5
      rw [k1, k2, k3, k4, k5, and_self]
      exact k6
    · refine hi o' b' ?_ st
      rw [hB8, HoonMap.get_put, ite_eq_right ho, HoonMap.get_put, ite_eq_right (by omega), hB7,
        HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega),
        HoonMap.get_put, ite_eq_right (by omega), HoonMap.get_put, ite_eq_right (by omega)]
      exact hg'

/-- The frame of `+meet-lax` from the frames of its two arms. -/
theorem fr_meetLax_of (o g r : Nat) (a tt t : Need)
    (h0 : ∀ o0 t0, Fr G Fresh (Emb G) (meet o0 (Need.this r) t0 : CM Map Unit))
    (h1 : ∀ o1 t1, Fr G Fresh (Emb G) (meet o1 (Need.pair a tt) t1 : CM Map Unit)) :
    Fr G Fresh (Emb G) (meetLax o g r a tt t : CM Map Unit) := ⟨fun s x s' e => by
  refine ⟨trivial, fun w => ?_, fun w hi => ?_⟩
  · obtain ⟨s8, s9, o0, o1, t0, t1, w8, -, e9, e10⟩ := meetLax_pre e w
    exact (h1 o1 t1).keep s9 _ s' e10 |>.2.1 ((h0 o0 t0).keep s8 _ s9 e9 |>.2.1 w8)
  · obtain ⟨s8, s9, o0, o1, t0, t1, w8, hE, e9, e10⟩ := meetLax_pre e w
    have k0 := (h0 o0 t0).keep s8 _ s9 e9
    have k1 := (h1 o1 t1).keep s9 _ s' e10
    exact hE G (k0.2.2 w8 (k1.2.2 (k0.2.1 w8) hi))⟩

/-- `+spin-split` with a gate that has a frame. -/
theorem fr_spinSplit {σ α β γ : Type} [Hk β] [Hk γ] {W I : σ → Prop} {f : α → StateT σ Option (β × γ)}
    (hf : ∀ a, Fr G W I (f a)) {l : List α} : Fr G W I (Lazy.spinSplit f l) := by
  induction l with
  | nil => unfold Lazy.spinSplit; hk_run
  | cons a rest ih => unfold Lazy.spinSplit; hk_run

theorem fr_copyNeed : Hk.ok1 G (@Comp.copyNeed Map) := by hk_rec Comp.copyNeed

theorem fr_mergeEnt : Hk.ok1 G (@Comp.Lazy.mergeEnt S _ Map _) := by hk_def Comp.Lazy.mergeEnt

theorem fr_mergeEnts : Hk.ok1 G (@Comp.Lazy.mergeEnts S _ Map _) := by hk_rec Comp.Lazy.mergeEnts

theorem fr_copyLazyL : Hk.ok1 G (@Comp.Lazy.copyLazyL S _ Map _) := by hk_def Comp.Lazy.copyLazyL

theorem fr_must : Hk.ok1 G (@Comp.must Map) := by hk_def Comp.must

theorem fr_mustAt : Hk.ok1 G (@Comp.mustAt Map _) := by hk_def Comp.mustAt

theorem fr_intoLoop : Hk.ok1 G (@Comp.intoLoop Map _) := by hk_rec Comp.intoLoop

theorem fr_intoNeed : Hk.ok1 G (@Comp.intoNeed Map _) := by hk_def Comp.intoNeed

/-- A raw step: the looks are parted purely, the need by `intoNeed`. -/
theorem fr_intoSure : Hk.ok1 G (@Comp.intoSure S _ Map _) := fun axe _ sur _ o _ => ⟨fun g a g' e => by
  unfold intoSure at e
  cases h1 : intoLok axe sur.lok with
  | none => rw [h1] at e; exact nomatch e
  | some p =>
    obtain ⟨ld, lr⟩ := p
    rw [h1] at e
    dsimp only [Option.bind] at e
    cases h2 : intoNeed axe sur.ned o g with
    | none => rw [h2] at e; exact nomatch e
    | some q =>
      obtain ⟨⟨nd, nr⟩, g1⟩ := q
      rw [h2] at e; cases e
      exact ⟨HkT1.t1 _ _, ((fr_intoNeed axe trivial sur.ned trivial o trivial).keep g _ _ h2).2⟩⟩

theorem fr_intoEnt : Hk.ok1 G (@Comp.Lazy.intoEnt S _ Map _) := by hk_def Comp.Lazy.intoEnt

theorem fr_intoLoopL : Hk.ok1 G (@Comp.Lazy.intoLoopL S _ Map _) := by hk_def Comp.Lazy.intoLoopL

theorem fr_splitNeed : Hk.ok1 G (@Comp.splitNeed Map _) := by hk_def Comp.splitNeed

/-- A raw step: the looks are split purely, the need by `splitNeed`. -/
theorem fr_splitSure : Hk.ok1 G (@Comp.splitSure S _ Map _) := fun sur _ o _ => ⟨fun g a g' e => by
  unfold splitSure at e
  cases h1 : splitLok sur.lok with
  | none => rw [h1] at e; exact nomatch e
  | some p =>
    obtain ⟨lh, lt⟩ := p
    rw [h1] at e
    dsimp only [Option.bind] at e
    cases h2 : splitNeed sur.ned o g with
    | none => rw [h2] at e; exact nomatch e
    | some q =>
      obtain ⟨⟨nh, nt⟩, g1⟩ := q
      rw [h2] at e; cases e
      exact ⟨HkT1.t1 _ _, ((fr_splitNeed sur.ned trivial o trivial).keep g _ _ h2).2⟩⟩

theorem fr_splitEnt : Hk.ok1 G (@Comp.Lazy.splitEnt S _ Map _) := by hk_def Comp.Lazy.splitEnt

theorem fr_splitLoop : Hk.ok1 G (@Comp.Lazy.splitLoop S _ Map _) := by hk_def Comp.Lazy.splitLoop

theorem fr_walkEnts : Hk.ok1 G (@Comp.Lazy.walkEnts S Map) := by hk_rec Comp.Lazy.walkEnts

theorem fr_walkLazy : Hk.ok1 G (@Comp.Lazy.walkLazy S Map) := by hk_def Comp.Lazy.walkLazy

theorem fr_bombL : Hk.ok1 G (@Comp.bombL S _ Map _) := by hk_def Comp.bombL

theorem fr_simpleNextL : Hk.ok1 G (@Comp.simpleNextL S _ Map _) := by hk_def Comp.simpleNextL

theorem fr_lookPath : Hk.ok1 G (@Comp.lookPath Map) := by hk_rec Comp.lookPath

theorem fr_sureRequireLook : Hk.ok1 G (@Comp.sureRequireLook S _ Map) := by hk_def Comp.sureRequireLook

theorem fr_kernBoth : Hk.ok1 G (@Comp.kernBoth Map) := by hk_def Comp.kernBoth

theorem fr_kernLoop : Hk.ok1 G (@Comp.kernLoop Map) := by hk_rec Comp.kernLoop

theorem fr_kernNeed : Hk.ok1 G (@Comp.kernNeed Map) := by hk_def Comp.kernNeed

theorem fr_kernGate : Hk.ok1 G (@Comp.kernGate S _ Map _) := by hk_def Comp.kernGate

theorem fr_kern : Hk.ok1 G (@Comp.kern S _ Map _) := by hk_def Comp.kern

theorem fr_kerf : Hk.ok1 G (@Comp.kerf S _ Map _) := by hk_def Comp.kerf

theorem fr_callBlockL : Hk.ok1 G (@Comp.callBlockL S _ Map _) := by hk_def Comp.callBlockL

theorem fr_copyL : Hk.ok1 G (@Comp.copyL S _ Map _) := by hk_def Comp.copyL

theorem fr_pastL : Hk.ok1 G (@Comp.pastL S _ Map _) := by hk_def Comp.pastL

theorem fr_needOrdAllocRegs : Hk.ok1 G (@Comp.needOrdAllocRegs Map) := by hk_rec Comp.needOrdAllocRegs

theorem fr_callPathL : Hk.ok1 G (@Comp.callPathL S _ Map _) := by hk_def Comp.callPathL

theorem fr_callL : Hk.ok1 G (@Comp.callL S _ Map _) := by hk_def Comp.callL

/-- The walk of the text; the raw step in it moves an entry of `soft` and leaves the `Gen` part. -/
theorem fr_softBond : Hk.ok1 G (@Comp.softBond S _ Map _) := by
  hk_def Comp.softBond

theorem fr_softLookA : Hk.ok1 G (@Comp.softLookA S _ Map) := by hk_def Comp.softLookA

theorem fr_kernGateS : Hk.ok1 G (@Comp.kernGateS S _ Map _) := by hk_def Comp.kernGateS

theorem fr_walkEntsS : Hk.ok1 G (@Comp.walkEntsS S Map) := by hk_rec Comp.walkEntsS

theorem fr_walkLazyS : Hk.ok1 G (@Comp.walkLazyS S Map) := by hk_def Comp.walkLazyS

theorem fr_kernS : Hk.ok1 G (@Comp.kernS S _ Map _) := by hk_def Comp.kernS

theorem fr_kerfS : Hk.ok1 G (@Comp.kerfS S _ Map _) := by hk_def Comp.kerfS

theorem fr_mergeEntS : Hk.ok1 G (@Comp.mergeEntS S _ Map _) := by hk_def Comp.mergeEntS

theorem fr_mergeEntsS : Hk.ok1 G (@Comp.mergeEntsS S _ Map _) := by hk_rec Comp.mergeEntsS

theorem fr_copyLazyLS : Hk.ok1 G (@Comp.copyLazyLS S _ Map _) := by hk_def Comp.copyLazyLS

theorem fr_copyLS : Hk.ok1 G (@Comp.copyLS S _ Map _) := by hk_def Comp.copyLS

/-! ## Products in parts (`proofs/Model/Ska/CompRets.lean`) -/

theorem fr_retsNeed : Hk.ok1 G (@Comp.retsNeed Map) := by hk_rec Comp.retsNeed

theorem fr_regsN : Hk.ok1 G (@Comp.regsN Map) := by hk_rec Comp.regsN

theorem fr_retsRegs : Hk.ok1 G (@Comp.retsRegs Map) := by hk_def Comp.retsRegs

/-- The ops of `rtls` are `%rtl`. -/
theorem fr_rtlsFrom (i : Nat) (l : List Nat) : Hk.ok1 G (Comp.rtlsFrom i l) := by
  induction l generalizing i with
  | nil => intro x hx; cases hx
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact rfl
    · exact ih _ x h

theorem fr_rtls (l : List Nat) : Hk.ok1 G (Comp.rtls l) := fr_rtlsFrom 1 l

theorem fr_doneNext : Hk.ok1 G (@Comp.doneNext S _ Map _) := by hk_def Comp.doneNext

theorem fr_simpleNextM : Hk.ok1 G (@Comp.simpleNextM S _ Map _) := by hk_def Comp.simpleNextM

theorem fr_lest : Hk.ok1 G (@Comp.lest Map) := by hk_def Comp.lest

theorem fr_wholeOf : Hk.ok1 G (@Comp.wholeOf Map) := by hk_rec Comp.wholeOf

theorem fr_conv : Hk.ok1 G (@Comp.conv Map) := by hk_rec Comp.conv

theorem fr_keyBlockS : Hk.ok1 G (@Comp.keyBlockS S _ Map _) := by hk_def Comp.keyBlockS

theorem fr_crashNeed : Hk.ok1 G (@Comp.crashNeed Map _) := by hk_def Comp.crashNeed

theorem fr_collapseGate : Hk.ok1 G (@Comp.collapseGate S _ Map _) := by hk_def Comp.collapseGate

theorem fr_crashNeedS : Hk.ok1 G (@Comp.crashNeedS Map _) := by hk_def Comp.crashNeedS

theorem fr_collapseGateS : Hk.ok1 G (@Comp.collapseGateS S _ Map _) := by hk_def Comp.collapseGateS

theorem fr_collapseHead : Hk.ok1 G (@Comp.collapseHead Map _) := by hk_def Comp.collapseHead

theorem fr_collapseLazyAtomL : Hk.ok1 G (@Comp.collapseLazyAtomL S _ Map _) := by hk_def Comp.collapseLazyAtomL

theorem fr_collapseLazyAtomLS : Hk.ok1 G (@Comp.collapseLazyAtomLS S _ Map _) := by hk_def Comp.collapseLazyAtomLS

theorem fr_doneBlocks : Hk.ok1 G (@Comp.doneBlocks Map _) := by hk_def Comp.doneBlocks

theorem fr_forkNeedGo : Hk.ok1 G (@Comp.forkNeedGo Map) := by hk_rec Comp.forkNeedGo

theorem fr_forl : Hk.ok1 G (@Comp.forl Map _) := by hk_def Comp.forl

theorem fr_softMake : Hk.ok1 G (@Comp.softMake S _ Map _) := by hk_def Comp.softMake

theorem fr_softIntoLoop : Hk.ok1 G (@Comp.softIntoLoop S _ Map _) := by hk_rec Comp.softIntoLoop

theorem fr_softInto : Hk.ok1 G (@Comp.softInto S _ Map _) := by hk_def Comp.softInto

theorem fr_intoEntS : Hk.ok1 G (@Comp.intoEntS S _ Map _) := by hk_def Comp.intoEntS

theorem fr_intoL : Hk.ok1 G (@Comp.intoL S _ Map _) := by hk_def Comp.intoL

theorem fr_intoLoopLS : Hk.ok1 G (@Comp.intoLoopLS S _ Map _) := by hk_def Comp.intoLoopLS

theorem fr_intoLS : Hk.ok1 G (@Comp.intoLS S _ Map _) := by hk_def Comp.intoLS

theorem fr_lazyBound : Hk.ok1 G (@Comp.lazyBound S _ Map _) := by hk_def Comp.lazyBound

theorem fr_softOkEnt : Hk.ok1 G (@Comp.softOkEnt S _ Map _) := by hk_def Comp.softOkEnt

theorem fr_lazySoftOk : Hk.ok1 G (@Comp.lazySoftOk S _ Map _) := by hk_rec Comp.lazySoftOk

theorem fr_meetMoves : Hk.ok1 G (@Comp.meetMoves Map _) := by hk_rec Comp.meetMoves

/-- `+meet`, `+whole-into`, `+meet-lax`: one recursion of three functions, by its measure. -/
theorem fr_meet_aux (n : Nat) :
    (∀ o l t, 3 * l.lsize + 2 ≤ n → Fr G Fresh (Emb G) (meet o l t : CM Map Unit)) ∧
    (∀ o l d, 3 * l.lsize + 1 ≤ n → Fr G Fresh (Emb G) (wholeInto o l d : CM Map Unit)) ∧
    (∀ o g r a tt t, 3 * (Need.lax g r a tt).lsize ≤ n →
      Fr G Fresh (Emb G) (meetLax o g r a tt t : CM Map Unit)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hM : ∀ o l t, 3 * l.lsize + 2 < n → Fr G Fresh (Emb G) (meet o l t : CM Map Unit) :=
      fun o l t hn => (ih _ hn).1 o l t (Nat.le_refl _)
    have hW : ∀ o l d, 3 * l.lsize + 1 < n → Fr G Fresh (Emb G) (wholeInto o l d : CM Map Unit) :=
      fun o l d hn => (ih _ hn).2.1 o l d (Nat.le_refl _)
    have hL : ∀ o g r a tt t, 3 * (Need.lax g r a tt).lsize < n →
        Fr G Fresh (Emb G) (meetLax o g r a tt t : CM Map Unit) :=
      fun o g r a tt t hn => (ih _ hn).2.2 o g r a tt t (Nat.le_refl _)
    clear ih
    refine ⟨fun o l t hn => ?_, fun o l d hn => ?_, fun o g r a tt t hn => ?_⟩
    · unfold meet; hk_run
      all_goals (simp only [Need.lsize] at *; omega)
    · unfold wholeInto; hk_run
      all_goals (simp only [Need.lsize] at *; omega)
    · exact fr_meetLax_of o g r a tt t (fun o0 t0 => hM o0 _ t0 (by simp only [Need.lsize] at *; omega))
        (fun o1 t1 => hM o1 _ t1 (by simp only [Need.lsize] at *; omega))

theorem fr_meet : Hk.ok1 G (@Comp.meet Map _) := fun o _ l _ t _ => (fr_meet_aux _).1 o l t (Nat.le_refl _)

theorem fr_lerfGate : Hk.ok1 G (@Comp.lerfGate S _ Map _) := by hk_def Comp.lerfGate

theorem fr_lerf : Hk.ok1 G (@Comp.lerf S _ Map _) := by hk_def Comp.lerf

theorem fr_lerfGateS : Hk.ok1 G (@Comp.lerfGateS S _ Map _) := by hk_def Comp.lerfGateS

theorem fr_lerfS : Hk.ok1 G (@Comp.lerfS S _ Map _) := by hk_def Comp.lerfS

theorem fr_medeLoop : Hk.ok1 G (@Comp.medeLoop Map _) := by hk_rec Comp.medeLoop

theorem fr_medeGate : Hk.ok1 G (@Comp.medeGate S _ Map _) := by hk_def Comp.medeGate

theorem fr_medeLoopS : Hk.ok1 G (@Comp.medeLoopS Map _) := by hk_rec Comp.medeLoopS

theorem fr_medeGateS : Hk.ok1 G (@Comp.medeGateS S _ Map _) := by hk_def Comp.medeGateS

theorem fr_medeL : Hk.ok1 G (@Comp.medeL S _ Map _) := by hk_def Comp.medeL

theorem fr_medeLS : Hk.ok1 G (@Comp.medeLS S _ Map _) := by hk_def Comp.medeLS

theorem fr_pastIfL : Hk.ok1 G (@Comp.pastIfL S _ Map _) := by hk_def Comp.pastIfL

/-- A raw step: three blocks are read, then the `rep`s and the three `jab`s run.  A `jab` changes the parameters
of the join or the arguments of a hop: the body, the targets and the kind of the terminator stay. -/
theorem fr_sectThread [HoonMapKeys Map] : Hk.ok1 G (@Comp.sectThread Map _ _) :=
  fun rid _ o0end _ o1end _ condBefore _ condBetween _ => Fr.of_point fun g => by
    unfold sectThread
    dsimp only
    cases h0 : HoonMap.get g.blocks o0end with
    | none => exact ⟨fun _ => Option.none, Fr.none, rfl⟩
    | some b0 =>
      cases h1 : HoonMap.get g.blocks o1end with
      | none => exact ⟨fun _ => Option.none, Fr.none, rfl⟩
      | some b1 =>
        dsimp only [Option.bind]
        split
        · split
          · exact ⟨fun _ => Option.none, Fr.none, rfl⟩
          · cases h2 : HoonMap.get g.blocks _ with
            | none => exact ⟨fun _ => Option.none, Fr.none, rfl⟩
            | some bt =>
              dsimp only [Option.bind]
              refine ⟨_, ?_, rfl⟩
              hk_run
              all_goals first
                | exact lensHop_skel _ _ _ (by assumption)
                | (have e := ‹some _ = some _›; cases e; exact ⟨rfl, rfl, rfl⟩)
        · exact ⟨fun _ => Option.none, Fr.none, rfl⟩

theorem fr_sect [HoonMapKeys Map] : Hk.ok1 G (@Comp.sect S _ Map _ _) := by hk_def Comp.sect

theorem fr_sixNextSimpleC [HoonMapKeys Map] : Hk.ok1 G (@Comp.sixNextSimpleC S _ Map _ _) := by
  intro rp hrp rq hrq rr hrr laz _ th _ region _
  unfold Comp.sixNextSimpleC
  refine fr_fork _ _ ?_
  intro o0 o1 x
  hk_run

theorem fr_sixNextLC [HoonMapKeys Map] : Hk.ok1 G (@Comp.sixNextLC S _ Map _ _) := by hk_def Comp.sixNextLC

theorem fr_splitL : Hk.ok1 G (@Comp.splitL S _ Map _) := by hk_def Comp.splitL

set_option maxHeartbeats 3200000 in
/-- The walk with no soft calls (the soft walk runs it at `%1` only), by the induction on the formula.  The
hint cases read the first argument, so it is taken apart there. -/
theorem fr_runLCX [HoonMapKeys Map] : Hk.ok1 G (@Comp.runLCX S _ Map _ _) := by
  intro env _ call hcall hint _ nm _
  induction nm generalizing hint <;> intro goal _ region _ <;>
    first
    | (simp only [runLCX]; hk_run)
    | (rcases hint with _ | ⟨snd, mono⟩ <;> simp only [runLCX] <;> hk_run)

theorem fr_runLCG [HoonMapKeys Map] : Hk.ok1 G (@Comp.runLCG S _ Map _ _) := by hk_def Comp.runLCG

theorem fr_runLC [HoonMapKeys Map] : Hk.ok1 G (@Comp.runLC S _ Map _ _) := by hk_def Comp.runLC

theorem fr_softFromEnt : Hk.ok1 G (@Comp.softFromEnt S _ Map _) := by hk_def Comp.softFromEnt

theorem fr_softFromEnts : Hk.ok1 G (@Comp.softFromEnts S _ Map _) := by hk_rec Comp.softFromEnts

/-- A raw step: the state is read, then `softFromEnts` runs. -/
theorem fr_softFrom : Hk.ok1 G (@Comp.softFrom S _ Map _) := fun axe _ laz _ => ⟨fun s a s' e => by
  unfold softFrom at e
  split at e
  · cases e; exact ⟨HkT1.t1 _ _, id, fun _ hi => hi⟩
  · split at e
    · cases e; exact ⟨HkT1.t1 _ _, id, fun _ hi => hi⟩
    · exact ⟨HkT1.t1 _ _, ((Fr.map (fr_softFromEnts axe trivial laz.ents (HkT1.t1 _ _))
        (fun _ _ => (HkT1.t1 G _ : Hk.ok1 G _))).keep s a s' e).2⟩⟩

theorem fr_sixNextSimpleCS [HoonMapKeys Map] : Hk.ok1 G (@Comp.sixNextSimpleCS S _ Map _ _) := by
  intro rp hrp rq hrq rr hrr laz _ th _ region _
  unfold Comp.sixNextSimpleCS
  refine frS_fork _ _ ?_
  intro o0 o1 x
  hk_run

theorem fr_sixNextLCS [HoonMapKeys Map] : Hk.ok1 G (@Comp.sixNextLCS S _ Map _ _) := by hk_def Comp.sixNextLCS

theorem fr_softSplit : Hk.ok1 G (@Comp.softSplit S _ Map _) := by hk_def Comp.softSplit

theorem fr_splitEntS : Hk.ok1 G (@Comp.splitEntS S _ Map _) := by hk_def Comp.splitEntS

theorem fr_splitLoopS : Hk.ok1 G (@Comp.splitLoopS S _ Map _) := by hk_def Comp.splitLoopS

theorem fr_splitLS : Hk.ok1 G (@Comp.splitLS S _ Map _) := by hk_def Comp.splitLS

theorem fr_spread : Hk.ok1 G (@Comp.spread S _ Map _) := by hk_rec Comp.spread

theorem fr_spreadS : Hk.ok1 G (@Comp.spreadS S _ Map _) := by hk_rec Comp.spreadS

/-- The walk of the text; the call op is the argument at a register, the ops behind it are `rtls`. -/
theorem fr_recvBlock : Hk.ok1 G (@Comp.recvBlock S _ Map _) := by
  intro mine _ ret _ op hop goal _
  unfold Comp.recvBlock
  hk_run

/-- The walk of the text; the call op is the argument at a register, the ops behind it are `rtls`. -/
theorem fr_recvBlockS : Hk.ok1 G (@Comp.recvBlockS S _ Map _) := by
  intro mine _ ret _ op hop goal _
  unfold Comp.recvBlockS
  hk_run

theorem fr_callLS : Hk.ok1 G (@Comp.callLS S _ Map _) := by hk_def Comp.callLS


/-! ## `mono` `&` -/

theorem fr_callLR : Hk.ok1 G (@Comp.callLR S _ Map _) := by hk_def Comp.callLR

theorem fr_monoTryLoop : Hk.ok1 G (@Comp.monoTryLoop Map _) := by hk_rec Comp.monoTryLoop

theorem fr_monoTryCall : Hk.ok1 G (@Comp.monoTryCall Map _) := by hk_def Comp.monoTryCall

theorem fr_monoBlocksR : Hk.ok1 G (@Comp.monoBlocksR S _ Map _) := by hk_def Comp.monoBlocksR

theorem fr_callDMR : Hk.ok1 G (@Comp.callDMR S _ Map _) := by hk_def Comp.callDMR

theorem fr_callLMR : Hk.ok1 G (@Comp.callLMR S _ Map _) := by hk_def Comp.callLMR

theorem fr_runLCHG [HoonMapKeys Map] : Hk.ok1 G (@Comp.runLCHG S _ Map _ _) := by hk_def Comp.runLCHG

theorem fr_runLCHR [HoonMapKeys Map] : Hk.ok1 G (@Comp.runLCHR S _ Map _ _) := by hk_def Comp.runLCHR

/-- The soft walk, by the induction on the formula. -/
theorem fr_runLCS2 [HoonMapKeys Map] : Hk.ok1 G (@Comp.runLCS2 S _ Map _ _) := by
  intro env _ snd _ nm _
  induction nm <;> intro goal _ region _ <;> simp only [runLCS2] <;> hk_run

end Formalization.SkaModel.HK
