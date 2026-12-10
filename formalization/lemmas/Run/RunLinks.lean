import lemmas.Run.RunFork

/-! # The links of `+fork`, all of them, on the code (track RN1, 2026-12-11)

`+fork` (Hoon line 6087) makes one link (`lemmas/Run/RunFork.lean`) for every fork and bond entry of the goal's
need, at any depth.  The blocks of the entries are NOT distinct: `+past-fork` parks the need of a fork side in a
bond at the same block, so two links can be at one block.  The second one moves the hop that the first one left
there, and the blocks run as a chain (the link made last runs first):

    ob -> oi1' -> k' -> barg' -> oi2' = [hop oi1] -> k -> barg -> oi2 = the old body of ob

So the links are a LIST in the order `+fork` makes them, and the code after is a fold over it.

1. `LinkD`, `applyLink`, `applyLinks`: the code after the links.
2. What a link keeps: no register `rc` defined (`Keeps`), a rank that falls along the jumps, labels not yet used.
3. `runFrom_links`: **all the links, on the code**: the run of the linked code under the request of each copy at
   its kid is the run of the code before under the requests of each copy and each need at the block of the entry,
   on one store, for either value of the register branched on.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The code after the links -/

/-- One link of `+fork`: the lazy block `ob` of an entry whose sure part is `[ned lok]`, the kids `k0` and `k1`
with the copies `n0` and `n1` of the need, the join `barg`, the block `oi1` that branches on `p`, and `oi2`, which
gets the old body of `ob`. -/
structure LinkD where
  ob : Nat
  k0 : Nat
  k1 : Nat
  oi1 : Nat
  barg : Nat
  oi2 : Nat
  p : Nat
  ned : Need
  n0 : Need
  n1 : Need
  lok : LS

/-- The five labels a link makes. -/
def LinkD.news (d : LinkD) : List Nat := [d.barg, d.k0, d.k1, d.oi1, d.oi2]

/-- The kid that is taken when the register branched on holds `c`, and its copy of the need. -/
def LinkD.kid (c : Noun) (d : LinkD) : Nat := if c = A 0 then d.k0 else d.k1
def LinkD.cop (c : Noun) (d : LinkD) : Need := if c = A 0 then d.n0 else d.n1

/-- The code after one link: the join, the two kids, the branch, the old body of `ob` at `oi2`, and at `ob` a hop
to the branch. -/
def applyLink (bl : TM Blob) (d : LinkD) : TM Blob :=
  match HoonMap.get bl d.ob with
  | none => bl
  | some b =>
    HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put bl
      d.barg ⟨flattenNeed d.ned, [], Termin.hop ⟨[], d.oi2⟩⟩)
      d.k0 ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩)
      d.k1 ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩)
      d.oi1 ⟨[], [], Termin.brz d.p ⟨[], d.k0⟩ ⟨[], d.k1⟩⟩)
      d.oi2 ⟨[], b.body, b.fin⟩)
      d.ob ⟨[], [], Termin.hop ⟨[], d.oi1⟩⟩

/-- The code after the links, in the order they are made. -/
def applyLinks (bl : TM Blob) (L : List LinkD) : TM Blob := L.foldl applyLink bl

theorem applyLinks_cons (bl : TM Blob) (d : LinkD) (L : List LinkD) :
    applyLinks bl (d :: L) = applyLinks (applyLink bl d) L := rfl

theorem applyLinks_append (bl : TM Blob) (L1 L2 : List LinkD) :
    applyLinks bl (L1 ++ L2) = applyLinks (applyLinks bl L1) L2 := List.foldl_append ..

/-- The labels of a link are apart: `ob` is below `B`, the five new labels are not, and they differ. -/
structure LinkD.Lab (B : Nat) (d : LinkD) : Prop where
  ob : d.ob < B
  ge : ∀ x ∈ d.news, B ≤ x
  nd : d.news.Nodup

theorem LinkD.Lab.ne {B : Nat} {d : LinkD} (h : d.Lab B) :
    d.barg ≠ d.k0 ∧ d.barg ≠ d.k1 ∧ d.barg ≠ d.oi1 ∧ d.barg ≠ d.oi2 ∧ d.k0 ≠ d.k1 ∧ d.k0 ≠ d.oi1 ∧ d.k0 ≠ d.oi2 ∧
      d.k1 ≠ d.oi1 ∧ d.k1 ≠ d.oi2 ∧ d.oi1 ≠ d.oi2 ∧
      d.ob ≠ d.barg ∧ d.ob ≠ d.k0 ∧ d.ob ≠ d.k1 ∧ d.ob ≠ d.oi1 ∧ d.ob ≠ d.oi2 := by
  have hn := h.nd
  simp only [LinkD.news, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have g := h.ge
  simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g
  have := h.ob
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, _⟩ := hn
  refine ⟨a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The blocks of the code after a link. -/
theorem get_applyLink {bl : TM Blob} {d : LinkD} {b : Blob} (hb : HoonMap.get bl d.ob = some b) (x : Nat) :
    HoonMap.get (applyLink bl d) x =
      if x = d.ob then some ⟨[], [], Termin.hop ⟨[], d.oi1⟩⟩
      else if x = d.oi2 then some ⟨[], b.body, b.fin⟩
      else if x = d.oi1 then some ⟨[], [], Termin.brz d.p ⟨[], d.k0⟩ ⟨[], d.k1⟩⟩
      else if x = d.k1 then some ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩
      else if x = d.k0 then some ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩
      else if x = d.barg then some ⟨flattenNeed d.ned, [], Termin.hop ⟨[], d.oi2⟩⟩
      else HoonMap.get bl x := by
  unfold applyLink
  rw [hb]
  simp only [HoonMap.get_put]

/-- A block of the code after a link is a block of the code before at a label that the link does not touch, or
one of the six. -/
theorem applyLink_cases {B : Nat} {bl : TM Blob} {d : LinkD} {b : Blob} (hb : HoonMap.get bl d.ob = some b)
    (hl : d.Lab B) {x : Nat} {bx : Blob} (h : HoonMap.get (applyLink bl d) x = some bx) :
    (x ∉ d.news ∧ x ≠ d.ob ∧ HoonMap.get bl x = some bx) ∨
    (x = d.ob ∧ bx = ⟨[], [], Termin.hop ⟨[], d.oi1⟩⟩) ∨
    (x = d.oi2 ∧ bx = ⟨[], b.body, b.fin⟩) ∨
    (x = d.oi1 ∧ bx = ⟨[], [], Termin.brz d.p ⟨[], d.k0⟩ ⟨[], d.k1⟩⟩) ∨
    (x = d.k1 ∧ bx = ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩) ∨
    (x = d.k0 ∧ bx = ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩) ∨
    (x = d.barg ∧ bx = ⟨flattenNeed d.ned, [], Termin.hop ⟨[], d.oi2⟩⟩) := by
  rw [get_applyLink hb] at h
  by_cases h1 : x = d.ob
  · rw [if_pos h1] at h; cases h; exact Or.inr (Or.inl ⟨h1, rfl⟩)
  rw [if_neg h1] at h
  by_cases h2 : x = d.oi2
  · rw [if_pos h2] at h; cases h; exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
  rw [if_neg h2] at h
  by_cases h3 : x = d.oi1
  · rw [if_pos h3] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))
  rw [if_neg h3] at h
  by_cases h4 : x = d.k1
  · rw [if_pos h4] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))
  rw [if_neg h4] at h
  by_cases h5 : x = d.k0
  · rw [if_pos h5] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩)))))
  rw [if_neg h5] at h
  by_cases h6 : x = d.barg
  · rw [if_pos h6] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h6, rfl⟩)))))
  rw [if_neg h6] at h
  exact Or.inl ⟨by simp [LinkD.news, h2, h3, h4, h5, h6], h1, h⟩

/-- A put at a label that a link does not touch goes through it. -/
theorem applyLink_put {k : Nat} {v : Blob} {bl : TM Blob} {d : LinkD} (hk : k ≠ d.ob) (hn : k ∉ d.news) :
    applyLink (HoonMap.put bl k v) d = HoonMap.put (applyLink bl d) k v := by
  simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  have e : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  apply TreapMap.ext
  intro x
  rw [e, e]
  unfold applyLink
  rw [HoonMap.get_put, if_neg (Ne.symm hk)]
  cases hb : HoonMap.get bl d.ob with
  | none => rfl
  | some b =>
    simp only [HoonMap.get_put]
    by_cases hxk : x = k
    · subst hxk
      simp [hk, n1, n2, n3, n4, n5]
    · simp [hxk]

/-- A put at a label that the links do not touch goes through them. -/
theorem applyLinks_put (k : Nat) (v : Blob) : ∀ (L : List LinkD) (bl : TM Blob),
    (∀ d ∈ L, k ≠ d.ob ∧ k ∉ d.news) →
    applyLinks (HoonMap.put bl k v) L = HoonMap.put (applyLinks bl L) k v
  | [], _, _ => rfl
  | d :: L, bl, h => by
    rw [applyLinks_cons, applyLinks_cons, applyLink_put (h d (by simp)).1 (h d (by simp)).2]
    exact applyLinks_put k v L _ (fun d' hd' => h d' (by simp [hd']))

/-! ## 2. What a link keeps -/

/-- The jumps of the code go down a rank. -/
def Ranked (bl : TM Blob) (rank : Nat → Nat) : Prop :=
  ∀ o b, HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o

/-- The label `x` is not used: no block is at it and no block jumps to it. -/
def Fresh (bl : TM Blob) (x : Nat) : Prop :=
  HoonMap.get bl x = none ∧ ∀ o b, HoonMap.get bl o = some b → x ∉ finTargets b.fin

/-- Every link, in turn, finds at `ob` a block without parameters, and its five labels not used. -/
def Valid : TM Blob → List LinkD → Prop
  | _, [] => True
  | bl, d :: L => (∃ body fin, HoonMap.get bl d.ob = some ⟨[], body, fin⟩) ∧ (∀ x ∈ d.news, Fresh bl x) ∧
      Valid (applyLink bl d) L

theorem Valid.append : ∀ {L1 : List LinkD} {bl : TM Blob} {L2 : List LinkD}, Valid bl L1 →
    Valid (applyLinks bl L1) L2 → Valid bl (L1 ++ L2)
  | [], _, _, _, h => h
  | _ :: _, _, _, h1, h2 => ⟨h1.1, h1.2.1, Valid.append h1.2.2 h2⟩

/-- A link keeps the blocks that are there. -/
theorem isSome_applyLink {bl : TM Blob} {d : LinkD} {x : Nat} (h : (HoonMap.get bl x).isSome = true) :
    (HoonMap.get (applyLink bl d) x).isSome = true := by
  unfold applyLink
  cases hb : HoonMap.get bl d.ob with
  | none => exact h
  | some b =>
    simp only [HoonMap.get_put]
    repeat' split
    all_goals first | rfl | exact h

/-- A rank for the code after a link: the five new blocks between `ob` and what `ob` jumped to. -/
theorem ranked_applyLink {B : Nat} {bl : TM Blob} {d : LinkD} {b : Blob} {rank : Nat → Nat} (hr : Ranked bl rank)
    (hb : HoonMap.get bl d.ob = some b) (hl : d.Lab B) (hf : ∀ x ∈ d.news, Fresh bl x) :
    ∃ rank', Ranked (applyLink bl d) rank' := by
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, e1, e2, e3, e4, e5⟩ := hl.ne
  let r := rank d.ob
  let rk : Nat → Nat := fun x =>
    if x = d.oi1 then 6 * r + 4 else if x = d.k0 then 6 * r + 3 else if x = d.k1 then 6 * r + 3
    else if x = d.barg then 6 * r + 2 else if x = d.oi2 then 6 * r + 1 else 6 * rank x + 5
  have rk_old : ∀ x, x ∉ d.news → rk x = 6 * rank x + 5 := by
    intro x hx
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [rk, if_neg hx.1, if_neg hx.2.1, if_neg hx.2.2.1, if_neg hx.2.2.2.1, if_neg hx.2.2.2.2]
  have rk_oi1 : rk d.oi1 = 6 * r + 4 := by simp only [rk, if_true]
  have rk_k0 : rk d.k0 = 6 * r + 3 := by simp only [rk, if_neg b2, if_true]
  have rk_k1 : rk d.k1 = 6 * r + 3 := by simp only [rk, if_neg c1, if_neg (Ne.symm b1), if_true]
  have rk_barg : rk d.barg = 6 * r + 2 := by simp only [rk, if_neg a3, if_neg a1, if_neg a2, if_true]
  have rk_oi2 : rk d.oi2 = 6 * r + 1 := by
    simp only [rk, if_neg (Ne.symm d1), if_neg (Ne.symm b3), if_neg (Ne.symm c2), if_neg (Ne.symm a4), if_true]
  have rk_ob : rk d.ob = 6 * r + 5 := rk_old _ (by simp [LinkD.news, e1, e2, e3, e4, e5])
  have told : ∀ o bo, HoonMap.get bl o = some bo → ∀ t ∈ finTargets bo.fin, rk t = 6 * rank t + 5 :=
    fun o bo ho t ht => rk_old t (fun hn => (hf t hn).2 o bo ho ht)
  refine ⟨rk, ?_⟩
  intro x bx hx t ht
  rcases applyLink_cases hb hl hx with ⟨h1, _, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · rw [rk_old x h1, told x bx h3 t ht]
    have := hr x bx h3 t ht
    omega
  · simp only [finTargets, List.mem_singleton] at ht
    subst ht
    rw [rk_ob, rk_oi1]; omega
  · rw [rk_oi2, told _ b hb t ht]
    have : rank t < r := hr _ b hb t ht
    omega
  · simp only [finTargets, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · rw [rk_k0, rk_oi1]; omega
    · rw [rk_k1, rk_oi1]; omega
  · simp only [finTargets, List.mem_singleton] at ht
    subst ht
    rw [rk_barg, rk_k1]; omega
  · simp only [finTargets, List.mem_singleton] at ht
    subst ht
    rw [rk_barg, rk_k0]; omega
  · simp only [finTargets, List.mem_singleton] at ht
    subst ht
    rw [rk_oi2, rk_barg]; omega

/-- A label not used before a link, and not one of its six, is not used after it. -/
theorem fresh_applyLink {B : Nat} {bl : TM Blob} {d : LinkD} {b : Blob} (hb : HoonMap.get bl d.ob = some b)
    (hl : d.Lab B) {x : Nat} (hx : Fresh bl x) (hn : x ∉ d.news) (ho : x ≠ d.ob) : Fresh (applyLink bl d) x := by
  have hn' := hn
  simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn'
  refine ⟨?_, ?_⟩
  · rw [get_applyLink hb, if_neg ho, if_neg n5, if_neg n4, if_neg n3, if_neg n2, if_neg n1]
    exact hx.1
  · intro o bo hbo ht
    rcases applyLink_cases hb hl hbo with ⟨_, _, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx.2 o bo h3 ht
    · simp only [finTargets, List.mem_singleton] at ht; exact n4 ht
    · exact hx.2 _ b hb ht
    · simp only [finTargets, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with h | h
      · exact n2 h
      · exact n3 h
    · simp only [finTargets, List.mem_singleton] at ht; exact n1 ht
    · simp only [finTargets, List.mem_singleton] at ht; exact n1 ht
    · simp only [finTargets, List.mem_singleton] at ht; exact n5 ht

/-- No block of the code after a link defines `rc`, when none did and `rc` is no register of the entry's need. -/
theorem keeps_applyLink {B rc : Nat} {bl : TM Blob} {d : LinkD} {b : Blob} (hb : HoonMap.get bl d.ob = some b)
    (hl : d.Lab B) (hk : ∀ o bo, HoonMap.get bl o = some bo → Keeps rc bo) (hrc : rc ∉ flattenNeed d.ned) :
    ∀ o bo, HoonMap.get (applyLink bl d) o = some bo → Keeps rc bo := by
  intro o bo hbo
  have hkb := hk _ b hb
  rcases applyLink_cases hb hl hbo with ⟨_, _, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hk o bo h3
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, hkb.2⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨hrc, by simp⟩

/-! ## 3. All the links, on the code -/

/-- The requests on the side of the code before: for each link the copy and the need, at the block of the
entry. -/
def todoReqs (c v : Noun) (L : List LinkD) : List Req :=
  L.flatMap fun d => [⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩, ⟨d.ob, ⟨d.ned, d.lok⟩, v⟩]

/-- The requests on the side of the linked code: for each link the copy, at the kid that is taken. -/
def doneReqs (c v : Noun) (L : List LinkD) : List Req := L.map fun d => ⟨d.kid c, ⟨d.cop c, d.lok⟩, v⟩

theorem todoReqs_cons (c v : Noun) (d : LinkD) (L : List LinkD) :
    todoReqs c v (d :: L) = ⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩ :: ⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ :: todoReqs c v L := rfl

theorem todoReqs_o {c v : Noun} {L : List LinkD} {q : Req} (h : q ∈ todoReqs c v L) : ∃ d ∈ L, q.o = d.ob := by
  simp only [todoReqs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨d, hd, rfl | rfl⟩ := h <;> exact ⟨d, hd, rfl⟩

theorem todoReqs_regs {c v : Noun} {L : List LinkD} {q : Req} (h : q ∈ todoReqs c v L) :
    ∀ r ∈ flattenNeed q.sur.ned, r ∈ regsOf (todoReqs c v L) := fun r hr => by
  simp only [regsOf, List.mem_flatMap]
  exact ⟨q, h, hr⟩

theorem kid_mem_news (c : Noun) (d : LinkD) : d.kid c ∈ d.news := by
  unfold LinkD.kid LinkD.news
  split <;> simp

/-- **All the links of `+fork`, on the code.**  The code `bl` and the links `L` in the order they are made, each
of which finds its block `ob` without parameters and its five labels not used (`Valid`), with `ob` below `B` and
the five labels not (`Lab`); the jumps of `bl` go down a rank and no block of `bl` defines `rc`, which every link
branches on.  The registers of the copies taken and of the needs are apart and `rc` is none of them.  The other
requests `Z` are at labels below `B` or at blocks of `bl`.  Then from a label below `B` or of a block of `bl`, on
a store where `rc` holds `c`: the run of `bl` under `Z`, the copies and the needs at the blocks of the entries is
the run of the linked code under `Z` and the copies at the kids taken. -/
theorem runFrom_links {rc B : Nat} {O : Oracle σ} {scry : Noun} (v c : Noun) :
    ∀ (L : List LinkD) (bl : TM Blob) (Z : List Req), Valid bl L → (∃ rank, Ranked bl rank) →
    (∀ o b, HoonMap.get bl o = some b → Keeps rc b) → (∀ d ∈ L, d.Lab B ∧ d.p = rc ∧ Shape (d.cop c) d.ned) →
    (∀ q ∈ Z, (q.o < B ∨ (HoonMap.get bl q.o).isSome = true) ∧ rc ∉ flattenNeed q.sur.ned) →
    (regsOf (todoReqs c v L)).Nodup → rc ∉ regsOf (todoReqs c v L) →
    ∀ (j : Jmp) (st : σ) (m : Regs) (tr : Trace), (j.there < B ∨ (HoonMap.get bl j.there).isSome = true) →
      HoonMap.get m rc = some (some c) →
      runFrom O bl (Z ++ todoReqs c v L) scry st m tr j =
        runFrom O (applyLinks bl L) (Z ++ doneReqs c v L) scry st m tr j
  | [], bl, Z, _, _, _, _, _, _, _, j, st, m, tr, _, _ => rfl
  | d :: L, bl, Z, hV, ⟨rank, hrank⟩, hK, hL, hZ, hnd, hrc, j, st, m, tr, hj, hm => by
    obtain ⟨⟨body, fin, hob⟩, hF, hV'⟩ := hV
    obtain ⟨hl, hp, hs⟩ := hL d (by simp)
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, e1, e2, e3, e4, e5⟩ := hl.ne
    have hnot : ∀ y, (y < B ∨ (HoonMap.get bl y).isSome = true) → y ∉ d.news := by
      intro y hy hn
      rcases hy with hy | hy
      · have := hl.ge y hn; omega
      · rw [(hF y hn).1] at hy; cases hy
    have hge := hl.ge
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hge
    obtain ⟨g1, g2, g3, g4, g5⟩ := hge
    -- the registers
    rw [todoReqs_cons] at hnd hrc
    have hnd' : (flattenNeed (d.cop c) ++ (flattenNeed d.ned ++ regsOf (todoReqs c v L))).Nodup := by
      simpa [regsOf] using hnd
    have hrc' : rc ∉ flattenNeed (d.cop c) ∧ rc ∉ flattenNeed d.ned ∧ rc ∉ regsOf (todoReqs c v L) := by
      simpa [regsOf, not_or] using hrc
    obtain ⟨hnd0, hndr, hap0⟩ := List.nodup_append.1 hnd'
    obtain ⟨_, hndL, hap1⟩ := List.nodup_append.1 hndr
    -- the kid taken
    have hkid : d.kid c = d.k0 ∨ d.kid c = d.k1 := by unfold LinkD.kid; split <;> simp
    have hkn : d.kid c ≠ d.ob ∧ d.kid c ≠ d.oi1 ∧ d.kid c ≠ d.oi2 ∧ d.kid c ≠ d.barg ∧ B ≤ d.kid c := by
      rcases hkid with h | h <;> rw [h] <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | exact Ne.symm ‹_› | assumption
    have hgk : HoonMap.get (applyLink bl d) (d.kid c) =
        some ⟨[], [], Termin.hop ⟨(flattenNeed (d.cop c)).map some, d.barg⟩⟩ := by
      rw [get_applyLink hob]
      unfold LinkD.kid LinkD.cop
      by_cases hc : c = A 0
      · simp only [if_pos hc]
        rw [if_neg (Ne.symm e2), if_neg b3, if_neg b2, if_neg b1]
        exact if_pos trivial
      · simp only [if_neg hc]
        rw [if_neg (Ne.symm e3), if_neg c2, if_neg c1]
        exact if_pos trivial
    -- the requests
    let dn : Req := ⟨d.kid c, ⟨d.cop c, d.lok⟩, v⟩
    let cp : Req := ⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩
    let nd : Req := ⟨d.ob, ⟨d.ned, d.lok⟩, v⟩
    have hZo : ∀ x ∈ d.news, Z.filter (·.o == x) = [] := fun x hx =>
      filter_o_nil (fun q hq e => hnot q.o (hZ q hq).1 (by rw [e]; exact hx))
    have hTo : ∀ x, B ≤ x → (todoReqs c v L).filter (·.o == x) = [] := fun x hx =>
      filter_o_nil (fun q hq e => by
        obtain ⟨d', hd', e'⟩ := todoReqs_o hq
        have := (hL d' (by simp [hd'])).1.ob
        omega)
    have hnew : ∀ x ∈ d.news, x ≠ d.kid c →
        ((Z ++ [dn]) ++ todoReqs c v L).filter (·.o == x) = [] := by
      intro x hx hxk
      have hx' := hl.ge x hx
      rw [List.filter_append, List.filter_append, hZo x hx, hTo x hx', filter_cons_ne (q := dn) (Ne.symm hxk)]
      rfl
    have step := runFrom_link (O := O) (scry := scry) (rc := rc) (fun x => x ∉ d.news) rank
      (bl := bl) (bl' := applyLink bl d) (rq := Z ++ todoReqs c v (d :: L)) (rq' := (Z ++ [dn]) ++ todoReqs c v L)
      d.ob d.oi1 d.k0 d.k1 (d.kid c) d.barg d.oi2 body fin (d.cop c) d.ned d.lok v c
      (Z.filter (·.o == d.ob) ++ (todoReqs c v L).filter (·.o == d.ob)) hob
      (by rw [get_applyLink hob, if_pos rfl])
      (by rw [get_applyLink hob, if_neg (Ne.symm e4), if_neg d1, if_pos rfl, hp])
      rfl hgk
      (by rw [get_applyLink hob, if_neg (Ne.symm e1), if_neg a4, if_neg a3, if_neg a2, if_neg a1, if_pos rfl])
      (by rw [get_applyLink hob, if_neg (Ne.symm e5), if_pos rfl])
      (fun x hC hx => by
        have hC' := hC
        simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or] at hC'
        rw [get_applyLink hob, if_neg hx, if_neg hC'.2.2.2.2, if_neg hC'.2.2.2.1, if_neg hC'.2.2.1,
          if_neg hC'.2.1, if_neg hC'.1])
      (fun x b _ hb => ⟨hK x b hb, fun t ht =>
        ⟨fun hn => (hF t hn).2 x b hb ht, hrank x b hb t ht⟩⟩)
      (fun x hC hx m' => by
        have hxk : dn.o ≠ x := fun e => hC (by rw [← e]; exact kid_mem_news c d)
        rw [todoReqs_cons, List.filter_append, List.filter_append, List.filter_append,
          filter_cons_ne (q := dn) hxk, filter_cons_ne (q := cp) (Ne.symm hx),
          filter_cons_ne (q := nd) (Ne.symm hx)]
        simp)
      (hnew d.oi1 (by simp [LinkD.news]) (Ne.symm hkn.2.1))
      (hnew d.barg (by simp [LinkD.news]) (Ne.symm hkn.2.2.2.1))
      (hnew d.oi2 (by simp [LinkD.news]) (Ne.symm hkn.2.2.1))
      (by
        rw [List.filter_append, List.filter_append, hZo _ (kid_mem_news c d), hTo _ hkn.2.2.2.2,
          filter_cons_eq dn]
        rfl)
      (by
        rw [List.filter_append, List.filter_append, filter_cons_ne (q := dn) hkn.1]
        simp)
      (fun m' => by
        rw [todoReqs_cons, List.filter_append, filter_cons_eq cp, filter_cons_eq (q := nd)]
        show fills m' (Z.filter (·.o == d.ob) ++ ([cp, nd] ++ (todoReqs c v L).filter (·.o == d.ob))) = _
        rw [fills_append, fills_append (l := Z.filter (·.o == d.ob) ++ _), fills_append]
        simp only [Option.bind_assoc]
        congr 1; funext m1
        rw [← fills_append]
        refine fills_swap _ _ m1 (fun q hq e he r hr hr' => ?_)
        have hrL : r ∈ regsOf (todoReqs c v L) := todoReqs_regs (List.mem_filter.1 he).1 r hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hap0 r hr r (List.mem_append_right _ hrL) rfl
        · exact hap1 r hr r hrL rfl)
      hs hnd0 (fun x hx hx' => hap0 x hx x (List.mem_append_left _ hx') rfl) hrc'.1 hrc'.2.1
      (fun q hq _ => by
        rcases List.mem_append.1 hq with hq | hq
        · rcases List.mem_append.1 hq with hq | hq
          · exact (hZ q hq).2
          · simp only [List.mem_singleton] at hq; subst hq; exact hrc'.1
        · exact fun hr => hrc'.2.2 (todoReqs_regs hq rc hr))
      (rank j.there + 1) j st m tr (Nat.lt_succ_self _) (hnot _ hj) hm
    rw [step, applyLinks_cons]
    have hup : ∀ y, (y < B ∨ (HoonMap.get bl y).isSome = true) →
        (y < B ∨ (HoonMap.get (applyLink bl d) y).isSome = true) := fun y hy =>
      hy.imp id isSome_applyLink
    have ih := runFrom_links (rc := rc) (B := B) (O := O) (scry := scry) v c L (applyLink bl d) (Z ++ [dn]) hV'
      (ranked_applyLink hrank hob hl hF) (keeps_applyLink hob hl hK hrc'.2.1)
      (fun d' hd' => hL d' (by simp [hd']))
      (fun q hq => by
        rcases List.mem_append.1 hq with hq | hq
        · exact ⟨hup _ (hZ q hq).1, (hZ q hq).2⟩
        · simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨Or.inr (by show (HoonMap.get (applyLink bl d) (d.kid c)).isSome = true; rw [hgk]; rfl), hrc'.1⟩)
      hndL hrc'.2.2 j st m tr (hup _ hj) hm
    rw [ih]
    show _ = runFrom O _ (Z ++ (dn :: doneReqs c v L)) scry st m tr j
    rw [List.append_assoc]
    rfl

end Formalization.SkaModel.RunSpec
