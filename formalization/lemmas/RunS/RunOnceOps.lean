import lemmas.RunS.RunBlkCelOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The ops in front of blocks define each register once: `FrontO` (track W, run two, 2026-12-23)

The walks over requests (`Wk` of `RunMede.lean`, `WkS` of `RunSoftWalk.lean`, `WkM` of `RunMedeWalk.lean`) hand
their ops to the sites as `∃ K`.  Their clause (ONCE) says that the destinations of the ops `K x` are distinct
inside a block and across blocks (`OnceK`).  It is proved here from the model functions alone, as (CEL) was in
`RunBlkCelOps.lean`:

* `FrontO D g g'`: every block of `g` is in `g'` with ops in front of its body, whose destinations are distinct
  inside a block and across blocks and meet `D`; `frontO_addOps`, `FrontO.trans` (for `D`s that exclude each
  other), `FrontO.seq`;
* `FrontO.once`: with `Prep K g g'` the ops in front are `K x`, so (ONCE) of `K`;
* the destinations of the ops of `+sure-require-look` are distinct registers of the need that the need returned
  does not hold (`sureRequireLook_once`); those of the loop of `+mede` and of `+kern-need` are distinct registers
  of the need or new ones (`medeLoop_once`, `kernNeed_once`).

Freshness is not in the clause: a consumer has it from the clause (DEFS) of the walk. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Destinations of lists of ops -/

theorem nodup_one (x : Nat) : [x].Nodup := List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩

theorem opDsts_append (a b : List Pole) : opDsts (a ++ b) = opDsts a ++ opDsts b :=
  List.filterMap_append ..

theorem opDsts_imms (f : Nat → Noun) : ∀ l : List Nat, opDsts (l.map fun x => Pole.imm (f x) x) = l
  | [] => rfl
  | x :: l => by
    show x :: opDsts (l.map fun x => Pole.imm (f x) x) = x :: l
    rw [opDsts_imms f l]

/-- An op with no destination in front of immediates: the ops of `+crash-need`. -/
theorem opDsts_crash {p0 : Pole} (h0 : Opt.aliasDst p0 = none) (f : Nat → Noun) (l : List Nat) :
    opDsts (p0 :: l.map fun x => Pole.imm (f x) x) = l := by
  simp only [opDsts, List.filterMap_cons, h0]
  exact opDsts_imms f l

theorem opDsts_laxWhole (w g r : Nat) (h t : Need) :
    opDsts (laxWholeOps w g r h t) = r :: g :: (flattenNeed h ++ flattenNeed t) :=
  congrArg (fun l => r :: g :: l) (opDsts_imms (fun _ => A 0) (flattenNeed h ++ flattenNeed t))

/-- The destinations of `+lax-whole` are the registers of the `%lax` need. -/
theorem laxDst_flat {g r : Nat} {h t : Need} {x : Nat} (hx : x ∈ r :: g :: (flattenNeed h ++ flattenNeed t)) :
    x ∈ flattenNeed (Need.lax g r h t) := by
  simp only [flattenNeed, List.mem_cons] at hx ⊢
  exact hx.elim (fun a => Or.inr (Or.inl a)) (fun h' => h'.elim Or.inl (fun a => Or.inr (Or.inr a)))

theorem nodup_laxDst {g r : Nat} {h t : Need} (hn : (flattenNeed (Need.lax g r h t)).Nodup) :
    (r :: g :: (flattenNeed h ++ flattenNeed t)).Nodup := by
  simp only [flattenNeed, List.nodup_cons, List.mem_cons, not_or] at hn ⊢
  exact ⟨⟨fun e => hn.1.1 e.symm, hn.2.1⟩, hn.1.2, hn.2.2⟩

/-! ## 2. The clause (ONCE) and the frame `FrontO` -/

/-- **The clause (ONCE)** of the walks: the destinations of the ops `K x` are distinct inside a block, and
across the blocks of `g`.  Asked only where the state has a block, as (CEL). -/
abbrev OnceK (g : Gen TM) (K : Nat → List Pole) : Prop :=
  (∀ x, (HoonMap.get g.blocks x).isSome = true → (opDsts (K x)).Nodup) ∧
    ∀ x y r, (HoonMap.get g.blocks x).isSome = true → (HoonMap.get g.blocks y).isSome = true →
      r ∈ opDsts (K x) → r ∈ opDsts (K y) → x = y

theorem OnceK.nil (g : Gen TM) : OnceK g (fun _ => []) :=
  ⟨fun _ _ => List.nodup_nil, fun _ _ _ _ _ h _ => (List.not_mem_nil h).elim⟩

/-- Ops at one block only. -/
theorem OnceK.single {g : Gen TM} {K : Nat → List Pole} {o : Nat} (hnil : ∀ x, x ≠ o → K x = [])
    (h : (HoonMap.get g.blocks o).isSome = true → (opDsts (K o)).Nodup) : OnceK g K := by
  refine ⟨fun x hx => ?_, fun x y r _ _ hx hy => ?_⟩
  · by_cases e : x = o
    · subst e; exact h hx
    · rw [hnil x e]; exact List.nodup_nil
  · have key : ∀ z, r ∈ opDsts (K z) → z = o := fun z hz => Classical.byContradiction fun e => by
      rw [hnil z e] at hz; exact List.not_mem_nil hz
    rw [key x hx, key y hy]

/-- The blocks of the first state are blocks of the second. -/
theorem Prep.isSome {K : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g') {x : Nat}
    (hx : (HoonMap.get g.blocks x).isSome = true) : (HoonMap.get g'.blocks x).isSome = true := by
  rw [h.blocks x]
  cases hb : HoonMap.get g.blocks x with
  | none => rw [hb] at hx; cases hx
  | some b => rfl

/-- Two walks one after the other, when no destination of the second is one of the first. -/
theorem OnceK.append {g g1 : Gen TM} {K1 K2 : Nat → List Pole} (h1 : OnceK g K1) (h2 : OnceK g1 K2)
    (hb : ∀ x, (HoonMap.get g.blocks x).isSome = true → (HoonMap.get g1.blocks x).isSome = true)
    (hd : ∀ x y r, r ∈ opDsts (K2 x) → r ∈ opDsts (K1 y) → False) : OnceK g (fun x => K2 x ++ K1 x) := by
  refine ⟨fun x hx => ?_, fun x y r hx hy h1' h2' => ?_⟩
  · show (opDsts (K2 x ++ K1 x)).Nodup
    rw [opDsts_append, List.nodup_append]
    exact ⟨h2.1 x (hb x hx), h1.1 x hx, fun a ha b hb' e => hd x x a ha (by rw [e]; exact hb')⟩
  · have h1'' : r ∈ opDsts (K2 x ++ K1 x) := h1'
    have h2'' : r ∈ opDsts (K2 y ++ K1 y) := h2'
    rw [opDsts_append, List.mem_append] at h1'' h2''
    rcases h1'' with a | a <;> rcases h2'' with b | b
    · exact h2.2 x y r (hb x hx) (hb y hy) a b
    · exact (hd x y r a b).elim
    · exact (hd y x r b a).elim
    · exact h1.2 x y r hx hy a b

/-- **Ops only in front of the old blocks, each destination once, all of them in `D`.**  The ops are given as a
function of the label, empty where it does not matter, so no guard is needed. -/
def FrontO (D : Nat → Prop) (g g' : Gen TM) : Prop :=
  ∃ K : Nat → List Pole,
    (∀ x, HoonMap.get g'.blocks x = (HoonMap.get g.blocks x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩) ∧
    (∀ x, (opDsts (K x)).Nodup) ∧
    (∀ x y r, r ∈ opDsts (K x) → r ∈ opDsts (K y) → x = y) ∧
    ∀ x, ∀ d ∈ opDsts (K x), D d

theorem FrontO.ofBlocks {D : Nat → Prop} {g g' : Gen TM} (e : g'.blocks = g.blocks) : FrontO D g g' :=
  ⟨fun _ => [], fun x => by rw [e]; cases HoonMap.get g.blocks x <;> rfl, fun _ => List.nodup_nil,
    fun _ _ _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim⟩

theorem FrontO.refl (D : Nat → Prop) (g : Gen TM) : FrontO D g g := FrontO.ofBlocks rfl

/-- `FrontO` reads the blocks of the two states only. -/
theorem FrontO.congr {D : Nat → Prop} {g g' a b : Gen TM} (h : FrontO D g g') (e1 : a.blocks = g.blocks)
    (e2 : b.blocks = g'.blocks) : FrontO D a b := by
  obtain ⟨K, hb, h1, h2, h3⟩ := h
  exact ⟨K, fun x => by rw [e1, e2]; exact hb x, h1, h2, h3⟩

theorem FrontO.mono {D D' : Nat → Prop} {g g' : Gen TM} (h : FrontO D g g') (hD : ∀ d, D d → D' d) :
    FrontO D' g g' := by
  obtain ⟨K, hb, h1, h2, h3⟩ := h
  exact ⟨K, hb, h1, h2, fun x d hd => hD d (h3 x d hd)⟩

theorem FrontO.trans {D1 D2 : Nat → Prop} {g g1 g2 : Gen TM} (h1 : FrontO D1 g g1) (h2 : FrontO D2 g1 g2)
    (hd : ∀ d, D1 d → D2 d → False) : FrontO (fun d => D1 d ∨ D2 d) g g2 := by
  obtain ⟨K1, b1, n1, c1, d1⟩ := h1
  obtain ⟨K2, b2, n2, c2, d2⟩ := h2
  refine ⟨fun x => K2 x ++ K1 x, fun x => ?_, fun x => ?_, fun x y r hx hy => ?_, fun x d hx => ?_⟩
  · rw [b2, b1]
    cases HoonMap.get g.blocks x with
    | none => rfl
    | some b => simp only [Option.map_some, List.append_assoc]
  · show (opDsts (K2 x ++ K1 x)).Nodup
    rw [opDsts_append, List.nodup_append]
    exact ⟨n2 x, n1 x, fun a ha b hb e => hd a (d1 x a (by rw [e]; exact hb)) (d2 x a ha)⟩
  · have hx' : r ∈ opDsts (K2 x ++ K1 x) := hx
    have hy' : r ∈ opDsts (K2 y ++ K1 y) := hy
    rw [opDsts_append, List.mem_append] at hx' hy'
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    · exact c2 x y r hx' hy'
    · exact (hd r (d1 y r hy') (d2 x r hx')).elim
    · exact (hd r (d1 x r hx') (d2 y r hy')).elim
    · exact c1 x y r hx' hy'
  · have hx' : d ∈ opDsts (K2 x ++ K1 x) := hx
    rw [opDsts_append, List.mem_append] at hx'
    exact hx'.elim (fun h => Or.inr (d2 x d h)) (fun h => Or.inl (d1 x d h))

/-- Two steps one after the other, each into registers of a list or new ones. -/
theorem FrontO.seq {l1 l2 : List Nat} {g g1 g2 : Gen TM}
    (h1 : FrontO (fun d => d ∈ l1 ∨ (g.re ≤ d ∧ d < g1.re)) g g1)
    (h2 : FrontO (fun d => d ∈ l2 ∨ (g1.re ≤ d ∧ d < g2.re)) g1 g2)
    (hd : ∀ x ∈ l1, x ∉ l2) (hl1 : ∀ x ∈ l1, x < g1.re) (hl2 : ∀ x ∈ l2, x < g.re)
    (le1 : g.re ≤ g1.re) (le2 : g1.re ≤ g2.re) :
    FrontO (fun d => d ∈ l1 ++ l2 ∨ (g.re ≤ d ∧ d < g2.re)) g g2 := by
  refine (h1.trans h2 (fun d a b => ?_)).mono (fun d h => ?_)
  · rcases a with a | a <;> rcases b with b | b
    · exact hd d a b
    · have := hl1 d a; omega
    · have := hl2 d b; omega
    · omega
  · rcases h with h | h <;> rcases h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr ⟨h.1, by omega⟩
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr ⟨by omega, h.2⟩

/-- `+add-ops` leaves `re-gen`. -/
theorem addOps_reO {o : Nat} {K : List Pole} {g g' : Gen TM} (h : addOps o K g = some ((), g')) :
    g'.re = g.re := by
  have h' : (if g.drop = true then some ((), g) else
      (HoonMap.get g.blocks o).map fun b =>
        ((), ({ g with blocks := HoonMap.put g.blocks o { b with body := K ++ b.body } } : Gen TM))) =
      some ((), g') := h
  split at h'
  · cases h'; rfl
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h'; cases h'
    | some b0 =>
      rw [hb] at h'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h'
      subst h'
      rfl

/-- `+add-ops` of ops with distinct destinations. -/
theorem frontO_addOps {D : Nat → Prop} {o : Nat} {K : List Pole} {g g' : Gen TM}
    (h : addOps o K g = some ((), g')) (hn : (opDsts K).Nodup) (hD : ∀ d ∈ opDsts K, D d) : FrontO D g g' := by
  have h' : (if g.drop = true then some ((), g) else
      (HoonMap.get g.blocks o).map fun b =>
        ((), ({ g with blocks := HoonMap.put g.blocks o { b with body := K ++ b.body } } : Gen TM))) =
      some ((), g') := h
  split at h'
  · cases h'; exact FrontO.refl D g
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h'; cases h'
    | some b0 =>
      rw [hb] at h'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h'
      subst h'
      have key : ∀ (z r : Nat), r ∈ opDsts (if z = o then K else []) → z = o ∧ r ∈ opDsts K := by
        intro z r hz
        by_cases e : z = o
        · rw [if_pos e] at hz; exact ⟨e, hz⟩
        · rw [if_neg e] at hz; exact (List.not_mem_nil hz).elim
      refine ⟨fun x => if x = o then K else [], fun x => ?_, fun x => ?_, fun x y r hx hy => ?_,
        fun x d hx => hD d (key x d hx).2⟩
      · show HoonMap.get (HoonMap.put g.blocks o { b0 with body := K ++ b0.body }) x = _
        simp only [HoonMap.get_put]
        by_cases hxo : x = o
        · subst hxo; simp [hb]
        · simp only [hxo, if_false]
          cases HoonMap.get g.blocks x <;> rfl
      · show (opDsts (if x = o then K else [])).Nodup
        by_cases e : x = o
        · rw [if_pos e]; exact hn
        · rw [if_neg e]; exact List.nodup_nil
      · rw [(key x r hx).1, (key y r hy).1]

/-- `+add-ops` of ops into registers of `l`. -/
theorem frontO_addOps_in {l : List Nat} {o : Nat} {K : List Pole} {g g' : Gen TM}
    (h : addOps o K g = some ((), g')) (hn : (opDsts K).Nodup) (hD : ∀ d ∈ opDsts K, d ∈ l) :
    FrontO (fun d => d ∈ l ∨ (g.re ≤ d ∧ d < g'.re)) g g' :=
  frontO_addOps h hn (fun d hd => Or.inl (hD d hd))

/-- **The ops of a `Prep` between states with `FrontO`**: (ONCE), and their destinations are in `D`. -/
theorem FrontO.once {D : Nat → Prop} {K : Nat → List Pole} {g g' g'' : Gen TM} (hf : FrontO D g g'')
    (hp : Prep K g g') (e : g'.blocks = g''.blocks) :
    OnceK g K ∧ ∀ x, (HoonMap.get g.blocks x).isSome = true → ∀ d ∈ opDsts (K x), D d := by
  obtain ⟨K', hb, n, c, d⟩ := hf
  have key : ∀ x, (HoonMap.get g.blocks x).isSome = true → K x = K' x := by
    intro x hx
    cases hbx : HoonMap.get g.blocks x with
    | none => rw [hbx] at hx; cases hx
    | some b =>
      have h1 := hp.blocks x
      rw [e, hb x, hbx] at h1
      simp only [Option.map_some] at h1
      have h2 : K' x ++ b.body = K x ++ b.body := congrArg Blob.body (Option.some.inj h1)
      exact (List.append_cancel_right h2).symm
  refine ⟨⟨fun x hx => by rw [key x hx]; exact n x, fun x y r hx hy h1 h2 => ?_⟩, fun x hx dd hd => ?_⟩
  · rw [key x hx] at h1; rw [key y hy] at h2; exact c x y r h1 h2
  · rw [key x hx] at hd; exact d x dd hd

/-! ## 3. The ops of `+sure-require-look` -/

/-- What the specs of the looks say of the registers of the need returned. -/
theorem perm_out {n n' X F : List Nat} {a b : Nat} (hp : (n' ++ X).Perm (n ++ F)) (hnd : n.Nodup)
    (hlt : ∀ x ∈ n, x < a) (hF : F.Nodup) (hFr : ∀ x ∈ F, a ≤ x ∧ x < b) :
    n'.Nodup ∧ ∀ y ∈ n', y ∈ n ∨ (a ≤ y ∧ y < b) := by
  have h1 : (n ++ F).Nodup := List.nodup_append.2 ⟨hnd, hF, fun x hx y hy e => by
    have := hlt x hx; have := (hFr y hy).1; omega⟩
  have h2 : (n' ++ X).Nodup := hp.nodup_iff.2 h1
  refine ⟨(List.nodup_append.1 h2).1, fun y hy => ?_⟩
  rcases List.mem_append.1 (hp.mem_iff.1 (List.mem_append_left _ hy)) with h | h
  · exact Or.inl h
  · exact Or.inr (hFr y h)

theorem lookPath_out {axe : Nat} (hax : 1 ≤ axe) {n : Need} {lop : List Pole} {g g' : Gen TM} {n' : Need}
    {lop' : List Pole} (h : lookPath n axe lop g = some ((n', lop'), g')) (hnd : (flattenNeed n).Nodup)
    (hlt : ∀ x ∈ flattenNeed n, x < g.re) :
    g.re ≤ g'.re ∧ n' ≠ Need.none ∧ (flattenNeed n').Nodup ∧
      ∀ y ∈ flattenNeed n', y ∈ flattenNeed n ∨ (g.re ≤ y ∧ y < g'.re) := by
  obtain ⟨_, hre, hne, K, X, F, _, _, hperm, hF, hFr, _, _⟩ := lookPath_sem axe hax n lop g g' n' lop' h hnd hlt
  exact ⟨hre, hne, perm_out hperm hnd hlt hF hFr⟩

theorem lookFold_out {l : List Nat} {n : Need} {lop : List Pole} {g g' : Gen TM} {n' : Need}
    {lop' : List Pole} (h : lookFold l (n, lop) g = some ((n', lop'), g')) (hnd : (flattenNeed n).Nodup)
    (hlt : ∀ x ∈ flattenNeed n, x < g.re) :
    g.re ≤ g'.re ∧ (flattenNeed n').Nodup ∧
      ∀ y ∈ flattenNeed n', y ∈ flattenNeed n ∨ (g.re ≤ y ∧ y < g'.re) := by
  obtain ⟨_, hre, K, X, F, _, _, hperm, hF, hFr, _, _⟩ := lookFold_sem l n lop g g' n' lop' h hnd hlt
  exact ⟨hre, perm_out hperm hnd hlt hF hFr⟩

/-- **The ops of one looked-at axis**: their destinations are distinct, registers of the need (those of the
`%lax` parts that the look went into) or new, and no register of the need returned. -/
theorem lookPath_once : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    (flattenNeed n).Nodup → (∀ x ∈ flattenNeed n, x < g.re) →
    ∃ K, lop' = K ++ lop ∧ (opDsts K).Nodup ∧
      ∀ x ∈ opDsts K, (x ∈ flattenNeed n ∨ (g.re ≤ x ∧ x < g'.re)) ∧ x ∉ flattenNeed n'
  | axe, hax, n, lop, g, g', n', lop', h, hnd, hlt => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      have nilK : ∀ P : Nat → Prop, ∃ K : List Pole, lop = K ++ lop ∧ (opDsts K).Nodup ∧ ∀ x ∈ opDsts K, P x :=
        fun P => ⟨[], rfl, List.nodup_nil, fun x hx => (List.not_mem_nil hx).elim⟩
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact nilK _
      | this r => cases h; exact nilK _
      | pair p q => cases h; exact nilK _
      | both r p q => cases h; exact nilK _
      | lax g0 r p q => cases h; exact nilK _
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop'), g') := h
        have hnd1 : (flattenNeed (Need.this g.re)).Nodup := by simp [flattenNeed]
        have hlt1 : ∀ x ∈ flattenNeed (Need.this g.re), x < ({ g with re := g.re + 1 } : Gen TM).re := by
          intro x hx
          simp only [flattenNeed, List.mem_singleton] at hx
          subst hx; exact Nat.lt_succ_self _
        obtain ⟨K1, hK1, n1, d1⟩ := lookPath_once axe hax (Need.this g.re) _ _ g' n' lop' h' hnd1 hlt1
        obtain ⟨hre, _, _, hout⟩ := lookPath_out hax h' hnd1 hlt1
        have hre' : g.re + 1 ≤ g'.re := hre
        have hK1ge : ∀ x ∈ opDsts K1, g.re ≤ x ∧ x < g'.re := by
          intro x hx
          rcases (d1 x hx).1 with h0 | h0
          · simp only [flattenNeed, List.mem_singleton] at h0
            omega
          · have : g.re + 1 ≤ x := h0.1
            exact ⟨by omega, h0.2⟩
        have hn'ge : ∀ y ∈ flattenNeed n', g.re ≤ y := by
          intro y hy
          rcases hout y hy with h0 | h0
          · simp only [flattenNeed, List.mem_singleton] at h0
            omega
          · have : g.re + 1 ≤ y := h0.1
            omega
        refine ⟨K1 ++ laxWholeOps g.re g0 r hh t, by rw [hK1, List.append_assoc], ?_, fun x hx => ?_⟩
        · rw [opDsts_append, opDsts_laxWhole, List.nodup_append]
          refine ⟨n1, nodup_laxDst hnd, fun a ha b hb e => ?_⟩
          have := (hK1ge a ha).1
          have := hlt b (laxDst_flat hb)
          omega
        · rw [opDsts_append, opDsts_laxWhole] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact ⟨Or.inr (hK1ge x hx), (d1 x hx).2⟩
          · refine ⟨Or.inl (laxDst_flat hx), fun hm => ?_⟩
            have := hn'ge x hm
            have := hlt x (laxDst_flat hx)
            omega
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        have hflat := split3_flat n hnl
        rw [hflat] at hnd
        have hlt' : ∀ x ∈ optL (split3 n).1 ++ (flattenNeed (split3 n).2.1 ++ flattenNeed (split3 n).2.2),
            x < g.re := by
          rw [← hflat]; exact hlt
        obtain ⟨_, hnd2, hd1⟩ := List.nodup_append.1 hnd
        obtain ⟨hndp, hndq, hdpq⟩ := List.nodup_append.1 hnd2
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hltp : ∀ y ∈ flattenNeed (split3 n).2.1, y < g.re := fun y hy => hlt' y (by simp [hy])
          obtain ⟨K, e, nK, dK⟩ := lookPath_once (mas axe) hm _ lop g g1 x lop1 hx hndp hltp
          obtain ⟨_, hne, _, _⟩ := lookPath_out hm hx hndp hltp
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          rw [hcons, wrapN_flat, hflat]
          refine ⟨K, e, nK, fun y hy => ⟨?_, fun hmem => ?_⟩⟩
          · exact (dK y hy).1.imp (fun h0 => List.mem_append_right _ (List.mem_append_left _ h0)) id
          · rcases List.mem_append.1 hmem with hmem | hmem
            · rcases (dK y hy).1 with h0 | h0
              · exact hd1 y hmem y (List.mem_append_left _ h0) rfl
              · have := hlt' y (List.mem_append_left _ hmem); omega
            · rcases List.mem_append.1 hmem with hmem | hmem
              · exact (dK y hy).2 hmem
              · rcases (dK y hy).1 with h0 | h0
                · exact hdpq y h0 y hmem rfl
                · have := hlt' y (List.mem_append_right _ (List.mem_append_right _ hmem)); omega
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hltq : ∀ y ∈ flattenNeed (split3 n).2.2, y < g.re := fun y hy => hlt' y (by simp [hy])
          obtain ⟨K, e, nK, dK⟩ := lookPath_once (mas axe) hm _ lop g g1 x lop1 hx hndq hltq
          obtain ⟨_, hne, _, _⟩ := lookPath_out hm hx hndq hltq
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          rw [hcons, wrapN_flat, hflat]
          refine ⟨K, e, nK, fun y hy => ⟨?_, fun hmem => ?_⟩⟩
          · exact (dK y hy).1.imp (fun h0 => List.mem_append_right _ (List.mem_append_right _ h0)) id
          · rcases List.mem_append.1 hmem with hmem | hmem
            · rcases (dK y hy).1 with h0 | h0
              · exact hd1 y hmem y (List.mem_append_right _ h0) rfl
              · have := hlt' y (List.mem_append_left _ hmem); omega
            · rcases List.mem_append.1 hmem with hmem | hmem
              · rcases (dK y hy).1 with h0 | h0
                · exact hdpq y hmem y h0 rfl
                · have := hlt' y (List.mem_append_right _ (List.mem_append_left _ hmem)); omega
              · exact (dK y hy).2 hmem
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

theorem lookFold_once : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') →
    (flattenNeed n).Nodup → (∀ x ∈ flattenNeed n, x < g.re) →
    ∃ K, lop' = K ++ lop ∧ (opDsts K).Nodup ∧
      ∀ x ∈ opDsts K, (x ∈ flattenNeed n ∨ (g.re ≤ x ∧ x < g'.re)) ∧ x ∉ flattenNeed n'
  | [], n, lop, g, g', n', lop', h, _, _ => by
    cases h
    exact ⟨[], rfl, List.nodup_nil, fun x hx => (List.not_mem_nil hx).elim⟩
  | a :: l, n, lop, g, g', n', lop', h, hnd, hlt => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : (∃ K, lop1 = K ++ lop ∧ (opDsts K).Nodup ∧
        ∀ x ∈ opDsts K, (x ∈ flattenNeed n ∨ (g.re ≤ x ∧ x < g1.re)) ∧ x ∉ flattenNeed n1) ∧
        g.re ≤ g1.re ∧ (flattenNeed n1).Nodup ∧
        ∀ y ∈ flattenNeed n1, y ∈ flattenNeed n ∨ (g.re ≤ y ∧ y < g1.re) := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨⟨[], rfl, List.nodup_nil, fun x hx => (List.not_mem_nil hx).elim⟩, Nat.le_refl _, hnd,
          fun y hy => Or.inl hy⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          obtain ⟨hre, _, hn1, ho⟩ := lookPath_out (by omega) hs hnd hlt
          exact ⟨lookPath_once a (by omega) n lop g g1 n1 lop1 hs hnd hlt, hre, hn1, ho⟩
    obtain ⟨⟨K1, e1, nd1, d1⟩, hre1, hn1, ho1⟩ := step
    have hlt1 : ∀ x ∈ flattenNeed n1, x < g1.re := by
      intro x hx
      rcases ho1 x hx with h0 | h0
      · have := hlt x h0; omega
      · exact h0.2
    obtain ⟨K2, e2, nd2, d2⟩ := lookFold_once l n1 lop1 g1 g' n' lop' h hn1 hlt1
    obtain ⟨hre2, _, ho2⟩ := lookFold_out h hn1 hlt1
    have hK1lt : ∀ x ∈ opDsts K1, x < g1.re := by
      intro x hx
      rcases (d1 x hx).1 with h0 | h0
      · have := hlt x h0; omega
      · exact h0.2
    refine ⟨K2 ++ K1, by rw [e2, e1, List.append_assoc], ?_, fun x hx => ?_⟩
    · rw [opDsts_append, List.nodup_append]
      refine ⟨nd2, nd1, fun x hx y hy e => ?_⟩
      subst e
      rcases (d2 x hx).1 with h0 | h0
      · exact (d1 x hy).2 h0
      · have := hK1lt x hy; omega
    · rw [opDsts_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · refine ⟨?_, (d2 x hx).2⟩
        rcases (d2 x hx).1 with h0 | h0
        · exact (ho1 x h0).imp id (fun h' => ⟨h'.1, by omega⟩)
        · exact Or.inr ⟨by omega, h0.2⟩
      · refine ⟨(d1 x hx).1.imp id (fun h' => ⟨h'.1, by omega⟩), fun hm => ?_⟩
        rcases ho2 x hm with h0 | h0
        · exact (d1 x hx).2 h0
        · have := hK1lt x hx; omega

/-- **The ops of `+sure-require-look`**: their destinations are distinct, registers of the sure part's need or
new, and no register of the need returned. -/
theorem sureRequireLook_once {sur : Sure LS} {g g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((ned', lop), g')) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    (opDsts lop).Nodup ∧
      ∀ x ∈ opDsts lop, (x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g'.re)) ∧ x ∉ flattenNeed ned' := by
  rw [sureRequireLook_eq] at h
  obtain ⟨K, hK, n, d⟩ := lookFold_once _ _ _ g g' ned' lop h hnd hlt
  rw [List.append_nil] at hK
  subst hK
  exact ⟨n, d⟩

/-- **The ops of the looks in front of a block, then a step into registers of the need returned or newer
ones.**  The shape of the gates of `+mede`, `+kern` and `+collapse-lazy-atom`. -/
theorem frontO_look {sur : Sure LS} {g g1 ga gb g' : Gen TM} {ned' : Need} {lop : List Pole} {o : Nat}
    (h1 : sureRequireLook sur g = some ((ned', lop), g1)) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) (ha : addOps o lop g1 = some ((), ga))
    (eb : gb.blocks = ga.blocks) (hre : ga.re ≤ gb.re) (hre' : gb.re ≤ g'.re)
    (h2 : FrontO (fun d => d ∈ flattenNeed ned' ∨ (gb.re ≤ d ∧ d < g'.re)) gb g') :
    FrontO (fun d => d ∈ flattenNeed sur.ned ∨ (g.re ≤ d ∧ d < g'.re)) g g' := by
  obtain ⟨nl, dl⟩ := sureRequireLook_once h1 hnd hlt
  obtain ⟨hg1, hre1, hnd', hreg', _⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd hlt
  have hb1 : g1.blocks = g.blocks := by rw [hg1]
  have e1 : ga.re = g1.re := addOps_reO ha
  have F1 : FrontO (fun d => (d ∈ flattenNeed sur.ned ∨ (g.re ≤ d ∧ d < g1.re)) ∧ d ∉ flattenNeed ned') g gb :=
    (frontO_addOps ha nl dl).congr hb1.symm eb
  refine (F1.trans h2 (fun d a b => ?_)).mono (fun d h => ?_)
  · rcases b with b | b
    · exact a.2 b
    · rcases a.1 with a | a
      · have := hlt d a; omega
      · omega
  · rcases h with h | h
    · exact h.1.imp id (fun h' => ⟨h'.1, by omega⟩)
    · rcases h with h | h
      · exact (hreg' d h).imp id (fun h' => ⟨h'.1, by omega⟩)
      · exact Or.inr ⟨by omega, h.2⟩

/-! ## 4. The loop of `+mede` at a block -/

theorem crashNeed_once {o n : Nat} {ned : Need} {g g' : Gen TM}
    (h : crashNeed o (Sum.inl n) ned g = some ((), g')) (hnd : (flattenNeed ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed ned, x < g.re) :
    FrontO (fun d => d ∈ flattenNeed ned ∨ (g.re ≤ d ∧ d < g'.re)) g g' ∧ g.re ≤ g'.re := by
  have h' : (re >>= fun r => addOps o (Pole.imm (A n) r :: Pole.cel r ::
      (flattenNeed ned).map fun x => Pole.imm (A 0) x)) g = some ((), g') := h
  obtain ⟨r, g1, h1, h2⟩ := bindC_some h'
  have e1 : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := h1
  cases e1
  have hre : g'.re = g.re + 1 := addOps_reO h2
  have hds : opDsts (Pole.imm (A n) g.re :: Pole.cel g.re :: (flattenNeed ned).map fun x => Pole.imm (A 0) x) =
      g.re :: flattenNeed ned := congrArg (fun l => g.re :: l) (opDsts_imms (fun _ => A 0) (flattenNeed ned))
  refine ⟨(frontO_addOps (D := fun d => d ∈ flattenNeed ned ∨ (g.re ≤ d ∧ d < g'.re)) h2 ?_ ?_).congr rfl rfl,
    by omega⟩
  · rw [hds]
    exact List.nodup_cons.2 ⟨fun hm => Nat.lt_irrefl _ (hlt _ hm), hnd⟩
  · intro d hd
    rw [hds] at hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Or.inr ⟨Nat.le_refl _, by omega⟩
    · exact Or.inl hd

/-- **The loop of `+mede` at a block**: the destinations of its ops are distinct, registers of the need or new
ones. -/
theorem medeLoop_once (o : Nat) : ∀ (som : Noun) (ned : Need) (g g' : Gen TM),
    medeLoop o som ned g = some ((), g') → (flattenNeed ned).Nodup → (∀ x ∈ flattenNeed ned, x < g.re) →
    FrontO (fun d => d ∈ flattenNeed ned ∨ (g.re ≤ d ∧ d < g'.re)) g g' ∧ g.re ≤ g'.re
  | som, Need.none, g, g', h, _, _ => by
    simp only [medeLoop] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨FrontO.refl _ g, Nat.le_refl _⟩
  | som, Need.this r, g, g', h, _, _ => by
    simp only [medeLoop] at h
    exact ⟨frontO_addOps_in h (nodup_one r) (fun d hd => hd), Nat.le_of_eq (addOps_reO h).symm⟩
  | som, Need.lax gg r hh t, g, g', h, hnd, _ => by
    simp only [medeLoop] at h
    have hds : opDsts (Pole.imm som r :: (laxWholeOps r gg r hh t).tail) =
        r :: gg :: (flattenNeed hh ++ flattenNeed t) :=
      congrArg (fun l => r :: gg :: l) (opDsts_imms (fun _ => A 0) (flattenNeed hh ++ flattenNeed t))
    exact ⟨frontO_addOps_in h (by rw [hds]; exact nodup_laxDst hnd) (fun d hd => by
      rw [hds] at hd; exact laxDst_flat hd), Nat.le_of_eq (addOps_reO h).symm⟩
  | Noun.atom n, Need.pair p q, g, g', h, hnd, hlt => by
    simp only [medeLoop] at h
    exact crashNeed_once h hnd hlt
  | Noun.cell a b, Need.pair p q, g, g', h, hnd, hlt => by
    simp only [medeLoop] at h
    obtain ⟨u, g1, h1, h2⟩ := bindC_some h
    simp only [flattenNeed] at hnd hlt ⊢
    obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd
    obtain ⟨F1, le1⟩ := medeLoop_once o a p g g1 h1 np (fun x hx => hlt x (List.mem_append_left _ hx))
    obtain ⟨F2, le2⟩ := medeLoop_once o b q g1 g' h2 nq (fun x hx => by
      have := hlt x (List.mem_append_right _ hx); omega)
    exact ⟨F1.seq F2 (fun x hx hy => dpq x hx x hy rfl)
      (fun x hx => by have := hlt x (List.mem_append_left _ hx); omega)
      (fun x hx => hlt x (List.mem_append_right _ hx)) le1 le2, by omega⟩
  | Noun.atom n, Need.both r hh t, g, g', h, hnd, hlt => by
    simp only [medeLoop] at h
    exact crashNeed_once h hnd hlt
  | Noun.cell a b, Need.both r hh t, g, g', h, hnd, hlt => by
    simp only [medeLoop] at h
    obtain ⟨u, g0, h0, h⟩ := bindC_some h
    obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
    simp only [flattenNeed, List.nodup_cons, List.mem_append, not_or] at hnd
    simp only [flattenNeed, List.mem_cons] at hlt
    obtain ⟨⟨hrh, hrt⟩, hnd2⟩ := hnd
    obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd2
    have e0 : g0.re = g.re := addOps_reO h0
    have F0 : FrontO (fun d => d ∈ [r] ∨ (g.re ≤ d ∧ d < g0.re)) g g0 :=
      frontO_addOps_in h0 (nodup_one r) (fun d hd => hd)
    obtain ⟨F1, le1⟩ := medeLoop_once o a hh g0 g1 h1 np (fun x hx => by
      have := hlt x (Or.inr (List.mem_append_left _ hx)); omega)
    obtain ⟨F2, le2⟩ := medeLoop_once o b t g1 g' h2 nq (fun x hx => by
      have := hlt x (Or.inr (List.mem_append_right _ hx)); omega)
    have F01 := F0.seq F1 (fun x hx hy => by rw [List.mem_singleton.1 hx] at hy; exact hrh hy)
      (fun x hx => by rw [List.mem_singleton.1 hx]; have := hlt r (Or.inl rfl); omega)
      (fun x hx => hlt x (Or.inr (List.mem_append_left _ hx))) (by omega) le1
    have F012 := F01.seq F2 (fun x hx hy => by
        rcases List.mem_append.1 hx with hx | hx
        · rw [List.mem_singleton.1 hx] at hy; exact hrt hy
        · exact dpq x hx x hy rfl)
      (fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · rw [List.mem_singleton.1 hx]; have := hlt r (Or.inl rfl); omega
        · have := hlt x (Or.inr (List.mem_append_left _ hx)); omega)
      (fun x hx => hlt x (Or.inr (List.mem_append_right _ hx))) (by omega) le2
    exact ⟨F012.mono (fun d hd => hd.imp (fun h' => by
      simp only [flattenNeed, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h' ⊢
      rcases h' with (h' | h') | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')) id), by omega⟩

/-! ## 5. `+kern-need` -/

/-- (ONCE) of `+kern-need`: the ops that it adds are in front, and their destinations are distinct, registers
of the need or new ones. -/
def KernOnce (ned : Need) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole), k r ops g = some (ops', g') →
    (∀ x ∈ flattenNeed ned, x < g.re) →
    ∃ K, ops' = K ++ ops ∧ (opDsts K).Nodup ∧ g.re ≤ g'.re ∧
      ∀ x ∈ opDsts K, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re)

theorem kernBoth_once {h t : Need} {kh kt : Nat → List Pole → CM TM (List Pole)}
    (hh : KernOnce h kh) (ht : KernOnce t kt) (r d : Nat) (ops : List Pole) (g g' : Gen TM)
    (ops' : List Pole) (hk : kernBoth r d kh kt ops g = some (ops', g')) (hd : d < g.re)
    (hdh : d ∉ flattenNeed h ++ flattenNeed t) (hht : ∀ x ∈ flattenNeed h, x ∉ flattenNeed t)
    (hreg : ∀ x ∈ flattenNeed h ++ flattenNeed t, x < g.re) :
    ∃ K, ops' = K ++ ops ∧ (opDsts K).Nodup ∧ g.re ≤ g'.re ∧
      ∀ x ∈ opDsts K, x = d ∨ x ∈ flattenNeed h ++ flattenNeed t ∨ (g.re ≤ x ∧ x < g'.re) := by
  unfold kernBoth at hk
  obtain ⟨rt, g1, e1', hk⟩ := bindC_some hk
  have e1'' : some (g.re, { g with re := g.re + 1 }) = some (rt, g1) := e1'
  cases e1''
  obtain ⟨ops1, g2, h1, hk⟩ := bindC_some hk
  obtain ⟨Kt, e1, n1, le1, d1⟩ := ht g.re ops _ g2 ops1 h1
    (fun x hx => Nat.lt_succ_of_lt (hreg x (List.mem_append_right _ hx)))
  obtain ⟨rh, g3, e3, hk⟩ := bindC_some hk
  have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (rh, g3) := e3
  cases e3'
  obtain ⟨ops2, g4, h2, hk⟩ := bindC_some hk
  have le1' : g.re + 1 ≤ g2.re := le1
  obtain ⟨Kh, e2, n2, le2, d2⟩ := hh g2.re _ _ g4 ops2 h2
    (fun x hx => by have := hreg x (List.mem_append_left _ hx); show x < g2.re + 1; omega)
  have le2' : g2.re + 1 ≤ g4.re := le2
  by_cases hrd : r = d
  · rw [if_pos hrd] at hk; simp [crashM] at hk
  · rw [if_neg hrd] at hk
    have hk' : some ((_ : List Pole), g4) = some (ops', g') := hk
    cases hk'
    obtain ⟨Ka, ea, na, da⟩ : ∃ Ka, (if ops1 ≠ ops then Pole.tal d g.re :: ops1 else ops1) = Ka ++ ops ∧
        (opDsts Ka).Nodup ∧ ∀ x ∈ opDsts Ka, x ∈ flattenNeed t ∨ (g.re ≤ x ∧ x < g2.re) := by
      split
      · refine ⟨Pole.tal d g.re :: Kt, by rw [e1]; rfl, ?_, fun x hx => ?_⟩
        · show (g.re :: opDsts Kt).Nodup
          refine List.nodup_cons.2 ⟨fun hm => ?_, n1⟩
          rcases d1 _ hm with h' | h'
          · have := hreg _ (List.mem_append_right _ h'); omega
          · have : g.re + 1 ≤ g.re := h'.1; omega
        · have hx' : x ∈ g.re :: opDsts Kt := hx
          rcases List.mem_cons.1 hx' with hx' | hx'
          · exact Or.inr ⟨by omega, by omega⟩
          · rcases d1 x hx' with h' | h'
            · exact Or.inl h'
            · have : g.re + 1 ≤ x := h'.1
              exact Or.inr ⟨by omega, h'.2⟩
      · exact ⟨Kt, e1, n1, fun x hx => (d1 x hx).imp id (fun h' => by
          have : g.re + 1 ≤ x := h'.1
          exact ⟨by omega, h'.2⟩)⟩
    rw [ea] at e2
    obtain ⟨Kb, eb, nb, db⟩ : ∃ Kb,
        (if ops2 ≠ Ka ++ ops then Pole.hed d g2.re :: ops2 else ops2) = Kb ++ (Ka ++ ops) ∧
        (opDsts Kb).Nodup ∧ ∀ x ∈ opDsts Kb, x ∈ flattenNeed h ∨ (g2.re ≤ x ∧ x < g'.re) := by
      split
      · refine ⟨Pole.hed d g2.re :: Kh, by rw [e2]; rfl, ?_, fun x hx => ?_⟩
        · show (g2.re :: opDsts Kh).Nodup
          refine List.nodup_cons.2 ⟨fun hm => ?_, n2⟩
          rcases d2 _ hm with h' | h'
          · have := hreg _ (List.mem_append_left _ h'); omega
          · have : g2.re + 1 ≤ g2.re := h'.1; omega
        · have hx' : x ∈ g2.re :: opDsts Kh := hx
          rcases List.mem_cons.1 hx' with hx' | hx'
          · exact Or.inr ⟨by omega, by omega⟩
          · rcases d2 x hx' with h' | h'
            · exact Or.inl h'
            · have : g2.re + 1 ≤ x := h'.1
              exact Or.inr ⟨by omega, h'.2⟩
      · exact ⟨Kh, e2, n2, fun x hx => (d2 x hx).imp id (fun h' => by
          have : g2.re + 1 ≤ x := h'.1
          exact ⟨by omega, h'.2⟩)⟩
    refine ⟨Pole.mov r d :: Pole.cel d :: (Kb ++ Ka), by rw [ea, eb]; simp, ?_, by omega, ?_⟩
    · show (d :: opDsts (Kb ++ Ka)).Nodup
      rw [opDsts_append]
      refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_append.2 ⟨nb, na, fun x hx y hy e => ?_⟩⟩
      · rcases List.mem_append.1 hm with hm | hm
        · rcases db d hm with h' | h'
          · exact hdh (List.mem_append_left _ h')
          · omega
        · rcases da d hm with h' | h'
          · exact hdh (List.mem_append_right _ h')
          · omega
      · subst e
        rcases db x hx with h1' | h1' <;> rcases da x hy with h2' | h2'
        · exact hht x h1' h2'
        · have := hreg x (List.mem_append_left _ h1'); omega
        · have := hreg x (List.mem_append_right _ h2'); omega
        · omega
    · intro x hx
      have hx' : x ∈ d :: opDsts (Kb ++ Ka) := hx
      rw [opDsts_append] at hx'
      rcases List.mem_cons.1 hx' with hx' | hx'
      · exact Or.inl hx'
      · rcases List.mem_append.1 hx' with hx' | hx'
        · rcases db x hx' with h' | h'
          · exact Or.inr (Or.inl (List.mem_append_left _ h'))
          · exact Or.inr (Or.inr ⟨by omega, h'.2⟩)
        · rcases da x hx' with h' | h'
          · exact Or.inr (Or.inl (List.mem_append_right _ h'))
          · exact Or.inr (Or.inr ⟨h'.1, by omega⟩)

/-- **(ONCE) of the loop of `+kern-need`**, for a need whose registers are apart. -/
theorem kernLoop_once : ∀ (ned : Need), (flattenNeed ned).Nodup → KernOnce ned (fun r ops => kernLoop r ned ops)
  | Need.none, _ => by
    intro r ops g g' ops' h _
    simp only [kernLoop] at h
    cases h
    exact ⟨[], rfl, List.nodup_nil, Nat.le_refl _, fun x hx => (List.not_mem_nil hx).elim⟩
  | Need.this d, _ => by
    intro r ops g g' ops' h _
    simp only [kernLoop] at h
    split at h
    · cases h
    · cases h
      exact ⟨[Pole.mov r d], rfl, nodup_one d, Nat.le_refl _, fun x hx => Or.inl hx⟩
  | Need.pair p q, hn => by
    intro r ops g g' ops' h hreg
    simp only [kernLoop, bind, StateT.bind, re] at h
    simp only [flattenNeed] at hn hreg
    obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hn
    obtain ⟨K, e, c, le, d⟩ := kernBoth_once (kernLoop_once p np) (kernLoop_once q nq) r g.re ops _ g' ops' h
      (Nat.lt_succ_self _) (fun hx => Nat.lt_irrefl _ (hreg _ hx)) (fun x hx hy => dpq x hx x hy rfl)
      (fun x hx => Nat.lt_succ_of_lt (hreg x hx))
    have le' : g.re + 1 ≤ g'.re := le
    refine ⟨K, e, c, by omega, fun x hx => ?_⟩
    rcases d x hx with hx | hx | hx
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl hx
    · have : g.re + 1 ≤ x := hx.1
      exact Or.inr ⟨by omega, hx.2⟩
  | Need.both d hh t, hn => by
    intro r ops g g' ops' h hreg
    simp only [kernLoop] at h
    simp only [flattenNeed, List.nodup_cons] at hn
    obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hn.2
    obtain ⟨K, e, c, le, dd⟩ := kernBoth_once (kernLoop_once hh np) (kernLoop_once t nq) r d ops g g' ops' h
      (hreg d (by simp [flattenNeed])) hn.1 (fun x hx hy => dpq x hx x hy rfl)
      (fun x hx => hreg x (by simp only [flattenNeed, List.mem_cons]; exact Or.inr hx))
    refine ⟨K, e, c, le, fun x hx => ?_⟩
    rcases dd x hx with hx | hx | hx
    · exact Or.inl (by simp [flattenNeed, hx])
    · exact Or.inl (by simp only [flattenNeed, List.mem_cons]; exact Or.inr hx)
    · exact Or.inr hx
  | Need.lax gg d hh t, hn => by
    intro r ops g g' ops' h _
    simp only [kernLoop] at h
    split at h
    · cases h
    · cases h
      exact ⟨laxWholeOps r gg d hh t, rfl, by rw [opDsts_laxWhole]; exact nodup_laxDst hn, Nat.le_refl _,
        fun x hx => by rw [opDsts_laxWhole] at hx; exact Or.inl (laxDst_flat hx)⟩

/-- **The ops of `+kern-need`**: their destinations are distinct, registers of the need or new ones. -/
theorem kernNeed_once {r : Nat} {ned : Need} {g g' : Gen TM} {ops : List Pole}
    (h : kernNeed r ned g = some (ops, g')) (hn : (flattenNeed ned).Nodup) (hreg : ∀ x ∈ flattenNeed ned, x < g.re) :
    (opDsts ops).Nodup ∧ g.re ≤ g'.re ∧ ∀ x ∈ opDsts ops, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re) := by
  obtain ⟨K, e, c, le, d⟩ := kernLoop_once ned hn r [] g g' ops h hreg
  rw [List.append_nil] at e
  subst e
  exact ⟨c, le, d⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.FrontO.once
#print axioms Formalization.SkaModel.RunSpec.frontO_look
#print axioms Formalization.SkaModel.RunSpec.medeLoop_once
#print axioms Formalization.SkaModel.RunSpec.kernNeed_once
