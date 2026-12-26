import proofs.Sound.Run.RunStep
import proofs.Sound.Run.RunMerge

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The moves of `+meet-moves`

`+meet-moves` meets a need `t` of a noun from a need `l` of it that was met before, by moves and
immediates alone, where `+movable` says that it can: a register from a register, a `%lax` part whole from a
register (`+lax-whole`), a `%lax` part in parts from a pair (`+lax-parts`), a `%lax` part from a `%lax` part (the
flag and the register are moved, whatever they hold, and so are the parts).

* `MovesDo l t K`: the ops `K` are moves from registers of `l` and immediates into registers of `t`, every
  register of `t` is a destination, and on a store where `l` holds a noun they leave `t` holding it.
* `movesDo_parts`: the ops of two halves.
* `MovesOut`, `meetMoves_sem`: **what `+meet-moves` gives**: only `re-gen` and the proxies grow, each new proxy
  reads a register of `l` with the tag of the block, and the ops, read through the proxies, are `MovesDo`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

theorem Defd.put {xs : List Nat} {m : Regs} (h : Defd xs m) (d : Nat) (u : Noun) :
    Defd xs (HoonMap.put m d (some u)) := by
  intro x hx
  rw [HoonMap.get_put]
  by_cases e : x = d
  · rw [ite_eq_left e]; exact ⟨u, rfl⟩
  · rw [ite_eq_right e]; exact h x hx

/-- The ops `K` are moves from registers of `l` and immediates into registers of `t`, every register of `t` is a
destination, and on a store where `l` holds a noun they leave `t` holding it. -/
def MovesDo (l t : Need) (K : List Pole) : Prop :=
  (∀ p ∈ K, LopIn (flattenNeed l) (flattenNeed t) p) ∧
  (∀ x ∈ flattenNeed t, x ∈ K.filterMap Opt.aliasDst) ∧
  ∀ v m, Holds l v m → ∃ m3, lopS K m = some m3 ∧ Holds t v m3

theorem filterMap_dst_append (K1 K2 : List Pole) :
    (K1 ++ K2).filterMap Opt.aliasDst = K1.filterMap Opt.aliasDst ++ K2.filterMap Opt.aliasDst :=
  List.filterMap_append ..

/-- What moves and immediates leave outside their destinations. -/
theorem lopS_frame {S D : List Nat} {K : List Pole} {m a : Regs} (hd : Defd S m) (hl : ∀ p ∈ K, LopIn S D p)
    (h : lopS K m = some a) :
    (∀ x, (∃ u, HoonMap.get m x = some (some u)) → ∃ u, HoonMap.get a x = some (some u)) ∧
    (∀ x ∈ K.filterMap Opt.aliasDst, ∃ u, HoonMap.get a x = some (some u)) ∧
    ∀ x, x ∉ D → HoonMap.get a x = HoonMap.get m x := by
  obtain ⟨a', ea, k1, k2, k3⟩ := lopS_defd K m hd hl
  rw [h] at ea
  cases ea
  exact ⟨k1, k2, fun x hx => k3 x (fun hin => hx (lop_dst hl x hin))⟩

/-- **The ops of two halves**, on a store where the two needs met before hold two nouns: the two needs to meet
hold them after, and nothing else changes. -/
theorem movesDo_parts {lp lq tp tq : Need} {Ka Kb : List Pole} (ha : MovesDo lp tp Ka) (hb : MovesDo lq tq Kb)
    (d1 : ∀ x ∈ flattenNeed lq, x ∉ flattenNeed tp) (d2 : ∀ x ∈ flattenNeed tp, x ∉ flattenNeed tq)
    (va vb : Noun) (m : Regs) (h1 : Holds lp va m) (h2 : Holds lq vb m) :
    ∃ m3, lopS (Ka ++ Kb) m = some m3 ∧ Holds tp va m3 ∧ Holds tq vb m3 ∧
      (∀ x, (∃ u, HoonMap.get m x = some (some u)) → ∃ u, HoonMap.get m3 x = some (some u)) ∧
      ∀ x, x ∉ flattenNeed tp → x ∉ flattenNeed tq → HoonMap.get m3 x = HoonMap.get m x := by
  obtain ⟨m1, e1, hh1⟩ := ha.2.2 va m h1
  obtain ⟨ka1, _, ka3⟩ := lopS_frame (Holds.defd lp va m h1) ha.1 e1
  have h2' : Holds lq vb m1 := Holds.congr lq vb m m1 (fun x hx => ka3 x (d1 x hx)) h2
  obtain ⟨m3, e3, hh3⟩ := hb.2.2 vb m1 h2'
  obtain ⟨kb1, _, kb3⟩ := lopS_frame (Holds.defd lq vb m1 h2') hb.1 e3
  refine ⟨m3, by rw [lopS_append, e1]; exact e3, Holds.congr tp va m1 m3 (fun x hx => kb3 x (d2 x hx)) hh1, hh3,
    fun x hx => kb1 x (ka1 x hx), fun x hx hx' => by rw [kb3 x hx', ka3 x hx]⟩

/-- The ops of two halves are moves and immediates, and reach every register of the two needs. -/
theorem movesDo_lop {S D : List Nat} {lp lq tp tq : Need} {Ka Kb : List Pole} (ha : MovesDo lp tp Ka)
    (hb : MovesDo lq tq Kb) (hS1 : ∀ y ∈ flattenNeed lp, y ∈ S) (hS2 : ∀ y ∈ flattenNeed lq, y ∈ S)
    (hD1 : ∀ y ∈ flattenNeed tp, y ∈ D) (hD2 : ∀ y ∈ flattenNeed tq, y ∈ D) :
    (∀ p ∈ Ka ++ Kb, LopIn S D p) ∧
    ∀ x, x ∈ flattenNeed tp ∨ x ∈ flattenNeed tq → x ∈ (Ka ++ Kb).filterMap Opt.aliasDst := by
  refine ⟨lop_app (fun p hp => (ha.1 p hp).mono hS1 hD1) (fun p hp => (hb.1 p hp).mono hS2 hD2), fun x hx => ?_⟩
  rw [filterMap_dst_append]
  rcases hx with hx | hx
  · exact List.mem_append_left _ (ha.2.1 x hx)
  · exact List.mem_append_right _ (hb.2.1 x hx)

/-- **What `+meet-moves` gives**, from the state `g` to `g'` with the ops `K`. -/
structure MovesOut (g g' : Gen TM) (o : Nat) (l t : Need) (K : List Pole) : Prop where
  rest : g' = { g with re := g'.re, cond := g'.cond }
  re_le : g.re ≤ g'.re
  cond_old : ∀ k, k < g.re → HoonMap.get g'.cond k = HoonMap.get g.cond k
  /-- a new proxy reads a register of `l`, with the tag of the block -/
  cond_new : ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨
    (g.re ≤ k ∧ k < g'.re ∧ e.1 ∈ flattenNeed l ∧ HoonMap.get g.tags o = some e.2)
  kregs : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g'.re
  /-- read through a renaming that keeps the registers of `t` and reads each new proxy as its register -/
  sem : ∀ u : Nat → Nat, (∀ x ∈ flattenNeed t, u x = x) →
    (∀ k e, g.re ≤ k → HoonMap.get g'.cond k = some e → u k = e.1) → MovesDo l t (K.map (renPole u))

theorem noneC_some {α : Type} {r : α × Gen TM} {g : Gen TM} (h : (fun _ => Option.none : CM TM α) g = some r) :
    False := by
  cases h

/-- `+lax-whole` read through a renaming that keeps the registers of the part. -/
theorem map_laxWhole (u : Nat → Nat) (s g r : Nat) (h t : Need)
    (hu : ∀ x ∈ g :: r :: (flattenNeed h ++ flattenNeed t), u x = x) :
    (laxWholeOps s g r h t).map (renPole u) = laxWholeOps (u s) g r h t := by
  unfold laxWholeOps
  simp only [List.map_cons, List.map_map, renPole]
  rw [hu g (by simp), hu r (by simp)]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  show Pole.imm (A 0) (u x) = Pole.imm (A 0) x
  rw [hu x (by simp only [List.mem_cons]; exact Or.inr (Or.inr hx))]

/-- **`+meet-moves`**, in a state that emits code, for needs whose registers are in the state,
apart, those of `t` none twice. -/
theorem meetMoves_sem (o : Nat) : ∀ (l t : Need) (g g' : Gen TM) (K : List Pole),
    meetMoves o l t g = some (K, g') → g.drop = false →
    (∀ k e, HoonMap.get g.cond k = some e → k < g.re) →
    (∀ x ∈ flattenNeed l, x < g.re) → (∀ x ∈ flattenNeed t, x < g.re) → (flattenNeed t).Nodup →
    (∀ x ∈ flattenNeed l, x ∉ flattenNeed t) → MovesOut g g' o l t K := by
  intro l
  induction l with
  | none =>
    intro t g g' K h hd hck hl ht hnd hdis
    cases t with
    | none =>
      simp only [meetMoves] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => Or.inl h, fun p hp => (by cases hp),
        fun u _ _ => ⟨fun p hp => (by cases hp), fun x hx => (by cases hx), fun v m _ => ⟨m, rfl, trivial⟩⟩⟩
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | lax _ _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
  | this rl =>
    intro t g g' K h hd hck hl ht hnd hdis
    cases t with
    | none =>
      simp only [meetMoves] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => Or.inl h, fun p hp => (by cases hp),
        fun u _ _ => ⟨fun p hp => (by cases hp), fun x hx => (by cases hx), fun v m _ => ⟨m, rfl, trivial⟩⟩⟩
    | this rt =>
      simp only [meetMoves] at h
      obtain ⟨s, g1, hp, h⟩ := bindC_some h
      obtain ⟨tag, htag, rfl, rfl⟩ := proxy_inv hp hd
      obtain ⟨rfl, rfl⟩ := pureC_some h
      refine ⟨rfl, Nat.le_succ _, ?_, ?_, ?_, ?_⟩
      · intro k hk
        show HoonMap.get (HoonMap.put g.cond g.re (rl, tag)) k = _
        rw [HoonMap.get_put, ite_eq_right (by omega)]
      · intro k e hk
        have hk' : HoonMap.get (HoonMap.put g.cond g.re (rl, tag)) k = some e := hk
        rw [HoonMap.get_put] at hk'
        by_cases hkk : k = g.re
        · rw [ite_eq_left hkk] at hk'
          cases hk'
          exact Or.inr ⟨by omega, by show k < g.re + 1; omega, by simp [flattenNeed], htag⟩
        · rw [ite_eq_right hkk] at hk'
          exact Or.inl hk'
      · intro p hp x hx
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        show x < g.re + 1
        rcases hx with rfl | rfl
        · omega
        · have := ht x (by simp [flattenNeed]); omega
      · intro u hu hpx
        have e1 : u g.re = rl := hpx g.re (rl, tag) (Nat.le_refl _) (by
          show HoonMap.get (HoonMap.put g.cond g.re (rl, tag)) g.re = _
          rw [HoonMap.get_put, ite_eq_left rfl])
        have e2 : u rt = rt := hu rt (by simp [flattenNeed])
        have eK : [Pole.mov g.re rt].map (renPole u) = [Pole.mov rl rt] := by
          simp only [List.map_cons, List.map_nil, renPole, e1, e2]
        rw [eK]
        refine ⟨lop_one ⟨by simp [flattenNeed], by simp [flattenNeed]⟩, fun x hx => ?_, fun v m hh => ?_⟩
        · simpa [flattenNeed, Opt.aliasDst] using hx
        · have hv := Holds.this_iff.1 hh
          exact ⟨HoonMap.put m rt (some v), by simp only [lopS, read_of_get hv, Option.bind_some],
            Holds.this_iff.2 (by rw [HoonMap.get_put, ite_eq_left rfl])⟩
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | lax gt r th tt =>
      simp only [meetMoves] at h
      obtain ⟨s, g1, hp, h⟩ := bindC_some h
      obtain ⟨tag, htag, rfl, rfl⟩ := proxy_inv hp hd
      obtain ⟨rfl, rfl⟩ := pureC_some h
      have hnd' : (gt :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
      refine ⟨rfl, Nat.le_succ _, ?_, ?_, ?_, ?_⟩
      · intro k hk
        show HoonMap.get (HoonMap.put g.cond g.re (rl, tag)) k = _
        rw [HoonMap.get_put, ite_eq_right (by omega)]
      · intro k e hk
        have hk' : HoonMap.get (HoonMap.put g.cond g.re (rl, tag)) k = some e := hk
        rw [HoonMap.get_put] at hk'
        by_cases hkk : k = g.re
        · rw [ite_eq_left hkk] at hk'
          cases hk'
          exact Or.inr ⟨by omega, by show k < g.re + 1; omega, by simp [flattenNeed], htag⟩
        · rw [ite_eq_right hkk] at hk'
          exact Or.inl hk'
      · intro p hp x hx
        show x < g.re + 1
        rcases regs_laxWhole g.re gt r th tt p hp x hx with rfl | hx'
        · omega
        · have := ht x hx'; omega
      · intro u hu hpx
        have e1 : u g.re = rl := hpx g.re (rl, tag) (Nat.le_refl _) (by
          show HoonMap.get (HoonMap.put g.cond g.re (rl, tag)) g.re = _
          rw [HoonMap.get_put, ite_eq_left rfl])
        rw [map_laxWhole u g.re gt r th tt (fun x hx => hu x hx), e1]
        refine ⟨lop_laxWhole (by simp [flattenNeed]) (fun y hy => hy), fun x hx => ?_, fun v m hh => ?_⟩
        · rw [dst_laxWhole]
          have hx' : x ∈ gt :: r :: (flattenNeed th ++ flattenNeed tt) := hx
          simp only [List.mem_cons] at hx' ⊢
          rcases hx' with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · have hv := Holds.this_iff.1 hh
          exact ⟨_, lopS_laxWhole rl gt r th tt m v (read_of_get hv)
            (fun e => (List.nodup_cons.1 hnd').1 (by simp [e])), holds_whole _ gt r th tt v m hnd'⟩
  | pair lp lq ihp ihq =>
    intro t g g' K h hd hck hl ht hnd hdis
    have two : ∀ (tp tq : Need) (a b : List Pole) (g1 : Gen TM), meetMoves o lp tp g = some (a, g1) →
        meetMoves o lq tq g1 = some (b, g') → (∀ x ∈ flattenNeed tp ++ flattenNeed tq, x < g.re) →
        (flattenNeed tp ++ flattenNeed tq).Nodup →
        (∀ x ∈ flattenNeed lp ++ flattenNeed lq, x ∉ flattenNeed tp ++ flattenNeed tq) →
        g' = { g with re := g'.re, cond := g'.cond } ∧ g.re ≤ g'.re ∧
        (∀ k, k < g.re → HoonMap.get g'.cond k = HoonMap.get g.cond k) ∧
        (∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨
          (g.re ≤ k ∧ k < g'.re ∧ e.1 ∈ flattenNeed lp ++ flattenNeed lq ∧ HoonMap.get g.tags o = some e.2)) ∧
        (∀ p ∈ a ++ b, ∀ x ∈ Opt.poleRegs p, x < g'.re) ∧
        ∀ u : Nat → Nat, (∀ x ∈ flattenNeed tp ++ flattenNeed tq, u x = x) →
          (∀ k e, g.re ≤ k → HoonMap.get g'.cond k = some e → u k = e.1) →
          MovesDo lp tp (a.map (renPole u)) ∧ MovesDo lq tq (b.map (renPole u)) := by
      intro tp tq a b g1 h1 h2 ht' hnd' hdis'
      have hl' : ∀ x ∈ flattenNeed lp ++ flattenNeed lq, x < g.re := hl
      have A := ihp tp g g1 a h1 hd hck (fun x hx => hl' x (List.mem_append_left _ hx))
        (fun x hx => ht' x (List.mem_append_left _ hx)) (List.nodup_append.1 hnd').1
        (fun x hx hx' => hdis' x (List.mem_append_left _ hx) (List.mem_append_left _ hx'))
      have hd1 : g1.drop = false := by rw [A.rest]; exact hd
      have hck1 : ∀ k e, HoonMap.get g1.cond k = some e → k < g1.re := by
        intro k e hk
        rcases A.cond_new k e hk with h' | h'
        · exact Nat.lt_of_lt_of_le (hck k e h') A.re_le
        · exact h'.2.1
      have B := ihq tq g1 g' b h2 hd1 hck1
        (fun x hx => Nat.lt_of_lt_of_le (hl' x (List.mem_append_right _ hx)) A.re_le)
        (fun x hx => Nat.lt_of_lt_of_le (ht' x (List.mem_append_right _ hx)) A.re_le) (List.nodup_append.1 hnd').2.1
        (fun x hx hx' => hdis' x (List.mem_append_right _ hx) (List.mem_append_right _ hx'))
      have ht1 : g1.tags = g.tags := by rw [A.rest]
      refine ⟨by rw [B.rest, A.rest], Nat.le_trans A.re_le B.re_le, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [B.cond_old k (Nat.lt_of_lt_of_le hk A.re_le), A.cond_old k hk]
      · intro k e hk
        rcases B.cond_new k e hk with h' | ⟨c1, c2, c3, c4⟩
        · rcases A.cond_new k e h' with h'' | ⟨c1, c2, c3, c4⟩
          · exact Or.inl h''
          · exact Or.inr ⟨c1, Nat.lt_of_lt_of_le c2 B.re_le, List.mem_append_left _ c3, c4⟩
        · exact Or.inr ⟨Nat.le_trans A.re_le c1, c2, List.mem_append_right _ c3, by rw [← ht1]; exact c4⟩
      · intro p hp x hx
        rcases List.mem_append.1 hp with hp | hp
        · exact Nat.lt_of_lt_of_le (A.kregs p hp x hx) B.re_le
        · exact B.kregs p hp x hx
      · intro u hu hpx
        refine ⟨A.sem u (fun x hx => hu x (List.mem_append_left _ hx)) (fun k e hk he => ?_),
          B.sem u (fun x hx => hu x (List.mem_append_right _ hx))
            (fun k e hk he => hpx k e (Nat.le_trans A.re_le hk) he)⟩
        refine hpx k e hk ?_
        rw [B.cond_old k (hck1 k e he)]; exact he
    cases t with
    | none =>
      simp only [meetMoves] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => Or.inl h, fun p hp => (by cases hp),
        fun u _ _ => ⟨fun p hp => (by cases hp), fun x hx => (by cases hx), fun v m _ => ⟨m, rfl, trivial⟩⟩⟩
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | pair tp tq =>
      simp only [meetMoves] at h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := two tp tq a b g1 h1 h2 ht hnd hdis
      refine ⟨c1, c2, c3, c4, c5, fun u hu hpx => ?_⟩
      obtain ⟨sa, sb⟩ := c6 u hu hpx
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hdj := (List.nodup_append.1 hnd').2.2
      rw [List.map_append]
      obtain ⟨la, lb⟩ := movesDo_lop (S := flattenNeed (Need.pair lp lq)) (D := flattenNeed (Need.pair tp tq)) sa sb
        (fun y hy => List.mem_append_left _ hy) (fun y hy => List.mem_append_right _ hy)
        (fun y hy => List.mem_append_left _ hy) (fun y hy => List.mem_append_right _ hy)
      refine ⟨la, fun x hx => lb x (List.mem_append.1 hx), fun v m hh => ?_⟩
      obtain ⟨va, vb, rfl, hha, hhb⟩ := Holds.pair_inv hh
      obtain ⟨m3, e3, k1, k2, _, _⟩ := movesDo_parts sa sb
        (fun x hx hx' => hdis x (List.mem_append_right _ hx) (List.mem_append_left _ hx'))
        (fun x hx hx' => hdj x hx x hx' rfl) va vb m hha hhb
      exact ⟨m3, e3, k1, k2⟩
    | lax gt r th tt =>
      simp only [meetMoves] at h
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      have hnd' : (gt :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
      have hg := (List.nodup_cons.1 hnd').1
      have hr := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1
      have hnd2 := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
      have hin : ∀ x ∈ flattenNeed th ++ flattenNeed tt, x ∈ flattenNeed (Need.lax gt r th tt) := fun x hx => by
        simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx)
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := two th tt a b g1 h1 h2 (fun x hx => ht x (hin x hx)) hnd2
        (fun x hx hx' => hdis x hx (hin x hx'))
      refine ⟨c1, c2, c3, c4, ?_, fun u hu hpx => ?_⟩
      · intro p hp x hx
        simp only [laxPartsOps, List.cons_append, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · simp only [Opt.poleRegs, List.mem_singleton] at hx
          subst hx
          have := ht x (by simp [flattenNeed]); omega
        · simp only [Opt.poleRegs, List.mem_singleton] at hx
          subst hx
          have := ht x (by simp [flattenNeed]); omega
        · exact c5 p hp x hx
      · obtain ⟨sa, sb⟩ := c6 u (fun x hx => hu x (hin x hx)) hpx
        have hdj := (List.nodup_append.1 hnd2).2.2
        have eK : (laxPartsOps gt r ++ (a ++ b)).map (renPole u) =
            Pole.imm (A 1) gt :: Pole.imm (A 0) r :: (a.map (renPole u) ++ b.map (renPole u)) := by
          simp only [laxPartsOps, List.cons_append, List.nil_append, List.map_cons, List.map_append, renPole]
          rw [hu gt (by simp [flattenNeed]), hu r (by simp [flattenNeed])]
        rw [eK]
        obtain ⟨la, lb⟩ := movesDo_lop (S := flattenNeed (Need.pair lp lq)) (D := flattenNeed (Need.lax gt r th tt))
          sa sb (fun y hy => List.mem_append_left _ hy) (fun y hy => List.mem_append_right _ hy)
          (fun y hy => hin y (List.mem_append_left _ hy)) (fun y hy => hin y (List.mem_append_right _ hy))
        refine ⟨?_, ?_, fun v m hh => ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · show gt ∈ flattenNeed (Need.lax gt r th tt); simp [flattenNeed]
          · show r ∈ flattenNeed (Need.lax gt r th tt); simp [flattenNeed]
          · exact la p hp
        · intro x hx
          have hx' : x ∈ gt :: r :: (flattenNeed th ++ flattenNeed tt) := hx
          simp only [List.filterMap_cons, Opt.aliasDst, List.mem_cons] at hx' ⊢
          rcases hx' with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (lb x (List.mem_append.1 h)))
        · obtain ⟨va, vb, rfl, hha, hhb⟩ := Holds.pair_inv hh
          have hgl : ∀ x ∈ flattenNeed lp ++ flattenNeed lq, x ≠ gt ∧ x ≠ r := fun x hx =>
            ⟨fun e => hdis x hx (by rw [e]; simp [flattenNeed]), fun e => hdis x hx (by rw [e]; simp [flattenNeed])⟩
          have hha0 : Holds lp va (HoonMap.put (HoonMap.put m gt (some (A 1))) r (some (A 0))) :=
            (hha.put (fun hx => (hgl gt (List.mem_append_left _ hx)).1 rfl) _).put
              (fun hx => (hgl r (List.mem_append_left _ hx)).2 rfl) _
          have hhb0 : Holds lq vb (HoonMap.put (HoonMap.put m gt (some (A 1))) r (some (A 0))) :=
            (hhb.put (fun hx => (hgl gt (List.mem_append_right _ hx)).1 rfl) _).put
              (fun hx => (hgl r (List.mem_append_right _ hx)).2 rfl) _
          obtain ⟨m3, e3, k1, k2, k3, k4⟩ := movesDo_parts sa sb
            (fun x hx hx' => hdis x (List.mem_append_right _ hx) (hin x (List.mem_append_left _ hx')))
            (fun x hx hx' => hdj x hx x hx' rfl) va vb _ hha0 hhb0
          have hgt : gt ∉ flattenNeed th ++ flattenNeed tt := fun hx => hg (by simp [hx])
          have eg : HoonMap.get m3 gt = some (some (A 1)) := by
            rw [k4 gt (fun hx => hgt (List.mem_append_left _ hx)) (fun hx => hgt (List.mem_append_right _ hx)),
              HoonMap.get_put, ite_eq_right (fun e => hg (by simp [e])), HoonMap.get_put, ite_eq_left rfl]
          have er : HoonMap.get m3 r = some (some (A 0)) := by
            rw [k4 r (fun hx => hr (List.mem_append_left _ hx)) (fun hx => hr (List.mem_append_right _ hx)),
              HoonMap.get_put, ite_eq_left rfl]
          refine ⟨m3, by simp only [lopS]; exact e3, Holds.lax_iff.2 ⟨?_, Or.inr ⟨eg, va, vb, rfl, k1, k2⟩⟩⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨_, eg⟩
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨_, er⟩
            · rcases List.mem_append.1 hx with hx | hx
              · exact Holds.defd th va m3 k1 x hx
              · exact Holds.defd tt vb m3 k2 x hx
  | both _ _ _ _ _ =>
    intro t g g' K h hd hck hl ht hnd hdis
    cases t with
    | none =>
      simp only [meetMoves] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => Or.inl h, fun p hp => (by cases hp),
        fun u _ _ => ⟨fun p hp => (by cases hp), fun x hx => (by cases hx), fun v m _ => ⟨m, rfl, trivial⟩⟩⟩
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | lax _ _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
  | lax gl rl lh lt ihh iht =>
    intro t g g' K h hd hck hl ht hnd hdis
    cases t with
    | none =>
      simp only [meetMoves] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => Or.inl h, fun p hp => (by cases hp),
        fun u _ _ => ⟨fun p hp => (by cases hp), fun x hx => (by cases hx), fun v m _ => ⟨m, rfl, trivial⟩⟩⟩
    | this _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | pair _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | both _ _ _ => simp only [meetMoves] at h; first | cases h | exact (noneC_some h).elim
    | lax gt r th tt =>
      simp only [meetMoves] at h
      obtain ⟨pg, ga, hpa, h⟩ := bindC_some h
      obtain ⟨tag, htag, rfl, rfl⟩ := proxy_inv hpa hd
      obtain ⟨ps, gb, hpb, h⟩ := bindC_some h
      obtain ⟨tag', htag', rfl, rfl⟩ := proxy_inv hpb hd
      have etag : tag = tag' := by
        have e : HoonMap.get g.tags o = some tag' := htag'
        rw [htag] at e; exact Option.some.inj e
      subst etag
      obtain ⟨a, g1, h1, h⟩ := bindC_some h
      obtain ⟨b, g2, h2, h⟩ := bindC_some h
      obtain ⟨rfl, hgg⟩ := pureC_some h
      have hgg' := hgg.symm
      subst hgg'
      have hnd' : (gt :: r :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
      have hg := (List.nodup_cons.1 hnd').1
      have hr := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1
      have hnd2 := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
      have hdj := (List.nodup_append.1 hnd2).2.2
      have hin : ∀ x ∈ flattenNeed th ++ flattenNeed tt, x ∈ flattenNeed (Need.lax gt r th tt) := fun x hx => by
        simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx)
      have hinl : ∀ x ∈ flattenNeed lh ++ flattenNeed lt, x ∈ flattenNeed (Need.lax gl rl lh lt) := fun x hx => by
        simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx)
      -- the state after the two proxies
      obtain ⟨gp, hgp⟩ : ∃ gp : Gen TM, gp =
          { g with re := g.re + 1 + 1, cond := HoonMap.put (HoonMap.put g.cond g.re (gl, tag)) (g.re + 1) (rl, tag) } :=
        ⟨_, rfl⟩
      have h1' : meetMoves o lh th gp = some (a, g1) := by rw [hgp]; exact h1
      have hdp : gp.drop = false := by rw [hgp]; exact hd
      have hrep : gp.re = g.re + 2 := by rw [hgp]
      have hgetp : ∀ k, HoonMap.get gp.cond k =
          if k = g.re + 1 then some (rl, tag) else if k = g.re then some (gl, tag) else HoonMap.get g.cond k := by
        intro k
        rw [hgp]
        show HoonMap.get (HoonMap.put (HoonMap.put g.cond g.re (gl, tag)) (g.re + 1) (rl, tag)) k = _
        rw [HoonMap.get_put, HoonMap.get_put]
      have hckp : ∀ k e, HoonMap.get gp.cond k = some e → k < gp.re := by
        intro k e hk
        rw [hgetp] at hk
        rw [hrep]
        split at hk
        · omega
        · split at hk
          · omega
          · have := hck k e hk; omega
      have A := ihh th gp g1 a h1' hdp hckp
        (fun x hx => by rw [hrep]; have := hl x (hinl x (List.mem_append_left _ hx)); omega)
        (fun x hx => by rw [hrep]; have := ht x (hin x (List.mem_append_left _ hx)); omega)
        (List.nodup_append.1 hnd2).1
        (fun x hx hx' => hdis x (hinl x (List.mem_append_left _ hx)) (hin x (List.mem_append_left _ hx')))
      have hd1 : g1.drop = false := by rw [A.rest]; exact hdp
      have hck1 : ∀ k e, HoonMap.get g1.cond k = some e → k < g1.re := by
        intro k e hk
        rcases A.cond_new k e hk with h' | h'
        · exact Nat.lt_of_lt_of_le (hckp k e h') A.re_le
        · exact h'.2.1
      have B := iht tt g1 g' b h2 hd1 hck1
        (fun x hx => by
          have := hl x (hinl x (List.mem_append_right _ hx)); have := A.re_le; rw [hrep] at this; omega)
        (fun x hx => by
          have := ht x (hin x (List.mem_append_right _ hx)); have := A.re_le; rw [hrep] at this; omega)
        (List.nodup_append.1 hnd2).2.1
        (fun x hx hx' => hdis x (hinl x (List.mem_append_right _ hx)) (hin x (List.mem_append_right _ hx')))
      have hre1 : g.re + 2 ≤ g1.re := by rw [← hrep]; exact A.re_le
      have hre2 : g1.re ≤ g'.re := B.re_le
      have ht1 : g1.tags = g.tags := by rw [A.rest, hgp]
      have hcold : ∀ k, k < g.re + 2 → HoonMap.get g'.cond k = HoonMap.get gp.cond k := by
        intro k hk
        rw [B.cond_old k (by omega), A.cond_old k (by rw [hrep]; exact hk)]
      refine ⟨by rw [B.rest, A.rest, hgp], by omega, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [hcold k (by omega), hgetp, ite_eq_right (by omega), ite_eq_right (by omega)]
      · intro k e hk
        have key : HoonMap.get gp.cond k = some e ∨
            (g.re + 2 ≤ k ∧ k < g'.re ∧ e.1 ∈ flattenNeed lh ++ flattenNeed lt ∧ HoonMap.get g.tags o = some e.2) := by
          rcases B.cond_new k e hk with h' | ⟨c1, c2, c3, c4⟩
          · rcases A.cond_new k e h' with h'' | ⟨c1, c2, c3, c4⟩
            · exact Or.inl h''
            · exact Or.inr ⟨by rw [← hrep]; exact c1, by omega, List.mem_append_left _ c3, by
                have : gp.tags = g.tags := by rw [hgp]
                rw [← this]; exact c4⟩
          · exact Or.inr ⟨by omega, c2, List.mem_append_right _ c3, by rw [← ht1]; exact c4⟩
        rcases key with h' | ⟨c1, c2, c3, c4⟩
        · rw [hgetp] at h'
          split at h'
          · cases h'
            exact Or.inr ⟨by omega, by omega, by simp [flattenNeed], htag⟩
          · split at h'
            · cases h'
              exact Or.inr ⟨by omega, by omega, by simp [flattenNeed], htag⟩
            · exact Or.inl h'
        · exact Or.inr ⟨by omega, c2, hinl _ c3, c4⟩
      · intro p hp x hx
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · omega
          · have := ht x (by simp [flattenNeed]); omega
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · omega
          · have := ht x (by simp [flattenNeed]); omega
        · rcases List.mem_append.1 hp with hp | hp
          · exact Nat.lt_of_lt_of_le (A.kregs p hp x hx) hre2
          · exact B.kregs p hp x hx
      · intro u hu hpx
        have e1 : u g.re = gl := hpx g.re (gl, tag) (Nat.le_refl _) (by
          rw [hcold g.re (by omega), hgetp, ite_eq_right (by omega), ite_eq_left rfl])
        have e2 : u (g.re + 1) = rl := hpx (g.re + 1) (rl, tag) (by omega) (by
          rw [hcold (g.re + 1) (by omega), hgetp, ite_eq_left rfl])
        have sa := A.sem u (fun x hx => hu x (hin x (List.mem_append_left _ hx))) (fun k e hk he => by
          refine hpx k e (by rw [hrep] at hk; omega) ?_
          rw [B.cond_old k (hck1 k e he)]; exact he)
        have sb := B.sem u (fun x hx => hu x (hin x (List.mem_append_right _ hx)))
          (fun k e hk he => hpx k e (by omega) he)
        have eK : (Pole.mov g.re gt :: Pole.mov (g.re + 1) r :: (a ++ b)).map (renPole u) =
            Pole.mov gl gt :: Pole.mov rl r :: (a.map (renPole u) ++ b.map (renPole u)) := by
          simp only [List.map_cons, List.map_append, renPole, e1, e2]
          rw [hu gt (by simp [flattenNeed]), hu r (by simp [flattenNeed])]
        rw [eK]
        obtain ⟨la, lb⟩ := movesDo_lop (S := flattenNeed (Need.lax gl rl lh lt))
          (D := flattenNeed (Need.lax gt r th tt)) sa sb
          (fun y hy => hinl y (List.mem_append_left _ hy)) (fun y hy => hinl y (List.mem_append_right _ hy))
          (fun y hy => hin y (List.mem_append_left _ hy)) (fun y hy => hin y (List.mem_append_right _ hy))
        refine ⟨?_, ?_, fun v m hh => ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact ⟨by simp [flattenNeed], by simp [flattenNeed]⟩
          · exact ⟨by simp [flattenNeed], by simp [flattenNeed]⟩
          · exact la p hp
        · intro x hx
          have hx' : x ∈ gt :: r :: (flattenNeed th ++ flattenNeed tt) := hx
          simp only [List.filterMap_cons, Opt.aliasDst, List.mem_cons] at hx' ⊢
          rcases hx' with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (lb x (List.mem_append.1 h)))
        · obtain ⟨hdf, hcase⟩ := Holds.lax_iff.1 hh
          obtain ⟨fv, hfv⟩ := hdf gl (by simp)
          obtain ⟨rv, hrv⟩ := hdf rl (by simp)
          have hgl : ∀ x ∈ flattenNeed (Need.lax gl rl lh lt), x ≠ gt ∧ x ≠ r := fun x hx =>
            ⟨fun e => hdis x hx (by rw [e]; simp [flattenNeed]), fun e => hdis x hx (by rw [e]; simp [flattenNeed])⟩
          obtain ⟨m0, hm0⟩ : ∃ m0 : Regs, m0 = HoonMap.put (HoonMap.put m gt (some fv)) r (some rv) := ⟨_, rfl⟩
          have hrl' : read rl (HoonMap.put m gt (some fv)) = some rv := by
            rw [read_put_ne _ _ _ _ (hgl rl (by simp [flattenNeed])).1]; exact read_of_get hrv
          have elop : lopS (Pole.mov gl gt :: Pole.mov rl r :: (a.map (renPole u) ++ b.map (renPole u))) m =
              lopS (a.map (renPole u) ++ b.map (renPole u)) m0 := by
            simp only [lopS, read_of_get hfv, Option.bind_some, hrl', hm0]
          have hdf0 : Defd (flattenNeed (Need.lax gl rl lh lt)) m0 := by
            rw [hm0]; exact (Defd.put (Defd.put hdf _ _) _ _)
          obtain ⟨m3, e3, k1, k2, k3⟩ := lopS_defd _ m0 hdf0 la
          have k3' : ∀ x, x ∉ flattenNeed th ++ flattenNeed tt → HoonMap.get m3 x = HoonMap.get m0 x := by
            intro x hx
            refine k3 x (fun hin' => ?_)
            rw [filterMap_dst_append] at hin'
            rcases List.mem_append.1 hin' with h' | h'
            · exact hx (List.mem_append_left _ (lop_dst sa.1 x h'))
            · exact hx (List.mem_append_right _ (lop_dst sb.1 x h'))
          have hgt : gt ∉ flattenNeed th ++ flattenNeed tt := fun hx => hg (by simp [hx])
          have eg : HoonMap.get m3 gt = some (some fv) := by
            rw [k3' gt hgt, hm0, HoonMap.get_put, ite_eq_right (fun e => hg (by simp [e])), HoonMap.get_put, ite_eq_left rfl]
          have er : HoonMap.get m3 r = some (some rv) := by
            rw [k3' r hr, hm0, HoonMap.get_put, ite_eq_left rfl]
          have hdf3 : Defd (gt :: r :: (flattenNeed th ++ flattenNeed tt)) m3 := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨_, eg⟩
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact ⟨_, er⟩
              · exact k2 x (lb x (List.mem_append.1 hx))
          refine ⟨m3, by rw [elop]; exact e3, Holds.lax_iff.2 ⟨hdf3, ?_⟩⟩
          rcases hcase with ⟨c0, cv⟩ | ⟨c1, va, vb, rfl, hha, hhb⟩
          · rw [hfv] at c0
            rw [hrv] at cv
            simp only [Option.some.injEq] at c0 cv
            subst c0; subst cv
            exact Or.inl ⟨eg, er⟩
          · rw [hfv] at c1
            simp only [Option.some.injEq] at c1
            subst c1
            have hha0 : Holds lh va m0 := by
              rw [hm0]
              exact (hha.put (fun hx => (hgl gt (hinl gt (List.mem_append_left _ hx))).1 rfl) _).put
                (fun hx => (hgl r (hinl r (List.mem_append_left _ hx))).2 rfl) _
            have hhb0 : Holds lt vb m0 := by
              rw [hm0]
              exact (hhb.put (fun hx => (hgl gt (hinl gt (List.mem_append_right _ hx))).1 rfl) _).put
                (fun hx => (hgl r (hinl r (List.mem_append_right _ hx))).2 rfl) _
            obtain ⟨m3', e3', j1, j2, _, _⟩ := movesDo_parts sa sb
              (fun x hx hx' => hdis x (hinl x (List.mem_append_right _ hx)) (hin x (List.mem_append_left _ hx')))
              (fun x hx hx' => hdj x hx x hx' rfl) va vb m0 hha0 hhb0
            rw [e3] at e3'
            cases e3'
            exact Or.inr ⟨eg, va, vb, rfl, j1, j2⟩

end Formalization.SkaModel.RunSpec
