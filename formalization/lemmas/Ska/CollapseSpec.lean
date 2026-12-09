import lemmas.Ska.CompWalkU

/-!
# The spec of `+collapse-lazy-atom` (track M33)

`collapseLazyAtomL` (`CompLazyRun.lean`; line 5914 of `desk/lib/nock-compilation.hoon`) stated once,
generic in `Map` and `S`, with no premise and no family.

* `collapse_spec`: the guard on the arguments; the case `+none-equivalent` (nothing changes);
  otherwise the exact call of `+sure-require-look` on the sure need, the head `ColHead` (the
  register `r`, the block `there` and the `[%bom ~]` block, for each of the four shapes of what
  `+sure-require-look` made), and, unless dropping, the walk of the gate over the visits of
  `+walk-lazy` (`visits`, a permutation of the root and the entries: `visits_perm`) with its end
  state in closed form, `ColWalk`.
* `ColWalk r there g g' vs`: one record `ColV` per visit, in the walk's order.  A record says which
  registers `+sure-require-look` took (`[lo, mid)`) and the need it made (`ned`, the exact call);
  where the ops read the atom (`src`: `r` at `there`, else the fresh proxy `mid`, whose `cond`
  entry is `(r, tag)` with the tag of the block); and the ops, `colOps r src ned`: nothing for
  `%none` and `%this r`, a `%mov` for `%this r'`, the `%cel` and the zero fill of `+crash-need`
  otherwise.  Every block of the end state is the block of the start with the ops of its visits in
  front (`colOpsAt`, the later visits first; a block that gets ops exists).  `cond` changed only at
  the proxies, the registers grew by the chained ranges of the records (`ColChain`), and `bo`,
  `id`, `drop` and `tags` are kept.

The laws below the spec (`ColWalk.rng`, `.cond_lt`, `.proxyFor`, `.other`, `.at_one`,
`ColVOK.sureOK`, `.src_cases`, `colOps_regs`, `ColHead.*`) are what the consumers read.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The order of `+walk-lazy` -/

mutual
/-- The blocks `+walk-lazy` calls its gate at, with the sure need it gives the gate, in order. -/
def visits : Nat → Lazy S → List (Nat × Sure S)
  | o, mk s fk bd => (o, s) :: (visitsF fk ++ visitsB bd)

/-- The visits of the forks. -/
def visitsF : List (ForkE S) → List (Nat × Sure S)
  | [] => []
  | ((oy, y), (on, n)) :: rest => visits oy y ++ visits on n ++ visitsF rest

/-- The visits of the bonds. -/
def visitsB : List (Nat × Lazy S) → List (Nat × Sure S)
  | [] => []
  | (o, l) :: rest => visits o l ++ visitsB rest
end

/-- The gate at each visit, in order. -/
def walkSeq (f : Nat → Sure S → CM Map Unit) : List (Nat × Sure S) → CM Map Unit
  | [] => pure ()
  | (o, s) :: rest => do
    f o s
    walkSeq f rest

theorem walkSeq_append (f : Nat → Sure S → CM Map Unit) : ∀ (a b : List (Nat × Sure S)),
    (walkSeq f (a ++ b) : CM Map Unit) = (do walkSeq f a; walkSeq f b)
  | [], b => by simp [walkSeq]
  | (o, s) :: rest, b => by
    simp only [List.cons_append, walkSeq, bind_assoc]
    rw [walkSeq_append f rest b]

mutual
/-- **`+walk-lazy` is its gate at each visit, in order.** -/
theorem walkLazy_seq (f : Nat → Sure S → CM Map Unit) : ∀ (o : Nat) (l : Lazy S),
    (walkLazy f o l : CM Map Unit) = walkSeq f (visits o l)
  | o, mk s fk bd => by
    unfold walkLazy
    simp only [visits, walkSeq]
    congr 1
    funext u
    split
    · rename_i hfb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      simp [visitsF, visitsB, walkSeq]
    · rw [walkForks_seq f fk, walkBonds_seq f bd, walkSeq_append]

theorem walkForks_seq (f : Nat → Sure S → CM Map Unit) : ∀ (fk : List (ForkE S)),
    (walkForks f fk : CM Map Unit) = walkSeq f (visitsF fk)
  | [] => by simp [walkForks, visitsF, walkSeq]
  | ((oy, y), (on, n)) :: rest => by
    unfold walkForks
    rw [walkLazy_seq f oy y, walkLazy_seq f on n, walkForks_seq f rest]
    simp only [visitsF, walkSeq_append, bind_assoc]

theorem walkBonds_seq (f : Nat → Sure S → CM Map Unit) : ∀ (bd : List (Nat × Lazy S)),
    (walkBonds f bd : CM Map Unit) = walkSeq f (visitsB bd)
  | [] => by simp [walkBonds, visitsB, walkSeq]
  | (o, l) :: rest => by
    unfold walkBonds
    rw [walkLazy_seq f o l, walkBonds_seq f rest]
    simp only [visitsB, walkSeq_append]
end

mutual
/-- The visits are the root and the entries, in another order. -/
theorem visits_perm : ∀ (o : Nat) (l : Lazy S),
    (visits o l).Perm ((o, l.sure) :: (entries l).map fun e => (e.1, e.2.sure))
  | o, mk s fk bd => by
    simp only [visits, entries, sure_mk, List.map_append]
    exact (((visitsF_perm fk).append (visitsB_perm bd)).trans List.perm_append_comm).cons _

theorem visitsF_perm : ∀ (fk : List (ForkE S)),
    (visitsF fk).Perm ((forkEntries fk).map fun e => (e.1, e.2.sure))
  | [] => by simp [visitsF, forkEntries]
  | ((oy, y), (on, n)) :: rest => by
    simp only [visitsF, forkEntries, List.map_append, List.map_cons]
    exact ((visits_perm oy y).append (visits_perm on n)).append (visitsF_perm rest)

theorem visitsB_perm : ∀ (bd : List (Nat × Lazy S)),
    (visitsB bd).Perm ((bondEntries bd).map fun e => (e.1, e.2.sure))
  | [] => by simp [visitsB, bondEntries]
  | (o, l) :: rest => by
    simp only [visitsB, bondEntries, List.map_append, List.map_cons]
    exact (visits_perm o l).append (visitsB_perm rest)
end

theorem mem_visits {o : Nat} {l : Lazy S} {v : Nat × Sure S} :
    v ∈ visits o l ↔ v = (o, l.sure) ∨ ∃ e ∈ entries l, (e.1, e.2.sure) = v := by
  rw [(visits_perm o l).mem_iff, List.mem_cons, List.mem_map]

/-- The entries read the forks and the bonds only. -/
theorem entries_reSure (s : Sure S) (laz : Lazy S) : entries (mk s laz.fork laz.bond) = entries laz := by
  cases laz; rfl

/-! ## The gate -/

/-- Whether the gate puts ops, for the need `ned` that `+sure-require-look` made: not for
`%none`, nor for `%this r` (the atom is in `r` already). -/
def colPut (r : Nat) : Need → Bool
  | Need.none => false
  | Need.this r' => r != r'
  | _ => true

/-- The ops the gate puts, reading the atom from `src`: a `%mov` into the register of a `%this`
need, else `+crash-need` on a register: the `%cel` and a zero into each register of the need but
`src`. -/
def colOps (r src : Nat) (ned : Need) : List Pole :=
  if colPut r ned then
    match ned with
    | Need.this r' => [Pole.mov src r']
    | _ => Pole.cel src :: ((flattenNeed ned).filter (· != src)).map fun x => Pole.imm (A 0) x
  else []

theorem colOps_nil {r src : Nat} {ned : Need} (h : colPut r ned = false) : colOps r src ned = [] := by
  simp [colOps, h]

/-- **The gate, with its cases folded**: `+sure-require-look`, then, when it puts ops, the source
(`r` at `o`, a proxy elsewhere) and `+add-ops` of `colOps`. -/
theorem collapseGate_eq (r o oL : Nat) (s : Sure S) :
    (collapseGate r o oL s : CM Map Unit) = (do
      let ned ← sureRequireLook s
      if colPut r ned then do
        let src ← (if oL = o then pure r else proxy r oL : CM Map Nat)
        addOps oL (colOps r src ned)
      else pure ()) := by
  unfold collapseGate
  congr 1
  funext ned
  cases ned with
  | none => rfl
  | this r' => by_cases e : r = r' <;> simp [colPut, colOps, e]
  | pair p q => simp [colPut, colOps, crashNeed]
  | both x p q => simp [colPut, colOps, crashNeed]

/-- `+proxy` when not dropping, exactly. -/
theorem proxy_some {r o p : Nat} {g g' : Gen Map} (hd : g.drop = false) (h : proxy r o g = some (p, g')) :
    ∃ tag, HoonMap.get g.tags o = some tag ∧ p = g.re ∧
      g' = { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } := by
  unfold proxy at h
  dsimp only at h
  rw [if_neg (by simp [hd])] at h
  obtain ⟨tag, ht, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  exact ⟨tag, ht, he.1.symm, he.2.symm⟩

/-! ## The records of the walk -/

/-- One call of the gate: at block `o` with the sure need `s`, `+sure-require-look` took the
registers `[lo, mid)` and made `ned`; the ops `colOps r src ned` read the atom from `src`, and
the registers of the call end at `hi`. -/
structure ColV (S : Type) where
  o : Nat
  s : Sure S
  lo : Nat
  mid : Nat
  ned : Need
  src : Nat
  hi : Nat

/-- **One call of the gate, exactly**, against the walk's start `g` (its tags and blocks) and its
end `g'` (its `cond`): the call of `+sure-require-look`, and either no proxy (`src = r`; ops only
at `there`) or a proxy `mid` for `r` with the block's tag; a block that gets ops exists. -/
structure ColVOK (r there : Nat) (g g' : Gen Map) (v : ColV S) : Prop where
  look : ∃ G : Gen Map, G.re = v.lo ∧ sureRequireLook v.s G = some (v.ned, { G with re := v.mid })
  src : (v.src = r ∧ v.hi = v.mid ∧ (colPut r v.ned = true → v.o = there)) ∨
    (v.o ≠ there ∧ colPut r v.ned = true ∧ v.src = v.mid ∧ v.hi = v.mid + 1 ∧
      ∃ tag, HoonMap.get g.tags v.o = some tag ∧ HoonMap.get g'.cond v.mid = some (r, tag))
  blk : colPut r v.ned = true → (HoonMap.get g.blocks v.o).isSome

/-- The ops the visits put at block `k`, the later visits first. -/
def colOpsAt (r k : Nat) : List (ColV S) → List Pole
  | [] => []
  | v :: vs => colOpsAt r k vs ++ (if v.o = k then colOps r v.src v.ned else [])

/-- The registers of the calls follow one another from `a` to `b`. -/
def ColChain : Nat → Nat → List (ColV S) → Prop
  | a, b, [] => a = b
  | a, b, v :: vs => v.lo = a ∧ ColChain v.hi b vs

/-- Ops in front of the body of a block. -/
def preOps (A : List Pole) (b : Blob) : Blob := { b with body := A ++ b.body }

/-- **The walk of the gate in closed form** from `g` to `g'`, one record per visit. -/
structure ColWalk (r there : Nat) (g g' : Gen Map) (vs : List (ColV S)) : Prop where
  drop : g'.drop = g.drop
  bo : g'.bo = g.bo
  id : g'.id = g.id
  tags : g'.tags = g.tags
  chain : ColChain g.re g'.re vs
  vis : ∀ v ∈ vs, ColVOK r there g g' v
  blocks : ∀ k, HoonMap.get g'.blocks k = (HoonMap.get g.blocks k).map (preOps (colOpsAt r k vs))
  cond : ∀ k, HoonMap.get g'.cond k = HoonMap.get g.cond k ∨
    ∃ v ∈ vs, v.o ≠ there ∧ colPut r v.ned = true ∧ k = v.mid

/-! ## Composing the records -/

theorem map_preOps_nil (x : Option Blob) : x.map (preOps []) = x := by cases x <;> rfl

theorem colOpsAt_append (r k : Nat) : ∀ (a b : List (ColV S)), colOpsAt r k (a ++ b) = colOpsAt r k b ++ colOpsAt r k a
  | [], b => by simp [colOpsAt]
  | v :: a, b => by simp only [List.cons_append, colOpsAt, colOpsAt_append r k a b, List.append_assoc]

theorem ColChain.append : ∀ {a b c : Nat} {vs1 vs2 : List (ColV S)}, ColChain a b vs1 → ColChain b c vs2 →
    ColChain a c (vs1 ++ vs2)
  | a, b, c, [], vs2, h1, h2 => by
    have e : a = b := h1
    subst e; exact h2
  | a, b, c, v :: vs1, vs2, h1, h2 => ⟨h1.1, ColChain.append h1.2 h2⟩

theorem ColChain.rng : ∀ {a b : Nat} {vs : List (ColV S)}, ColChain a b vs → (∀ v ∈ vs, v.lo ≤ v.hi) →
    a ≤ b ∧ ∀ v ∈ vs, a ≤ v.lo ∧ v.hi ≤ b
  | a, b, [], h, _ => ⟨Nat.le_of_eq h, fun _ hv => absurd hv List.not_mem_nil⟩
  | a, b, v :: vs, h, hl => by
    obtain ⟨h1, h2⟩ := ColChain.rng h.2 (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    have e := h.1
    have := hl v List.mem_cons_self
    refine ⟨by omega, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · have := h2 w hw; omega

/-- The ranges of the calls are apart, in the walk's order. -/
theorem ColChain.apart : ∀ {a b : Nat} {vs : List (ColV S)}, ColChain a b vs → (∀ v ∈ vs, v.lo ≤ v.hi) →
    vs.Pairwise fun v w => v.hi ≤ w.lo
  | _, _, [], _, _ => List.Pairwise.nil
  | _, _, v :: vs, h, hl => by
    refine List.Pairwise.cons (fun w hw => ((ColChain.rng h.2 fun u hu => hl u (List.mem_cons_of_mem _ hu)).2 w hw).1)
      (ColChain.apart h.2 fun u hu => hl u (List.mem_cons_of_mem _ hu))

section
variable {r there : Nat} {g g' : Gen Map} {v : ColV S}

theorem ColVOK.lo_mid (V : ColVOK r there g g' v) : v.lo ≤ v.mid := by
  obtain ⟨G, hG, hl⟩ := V.look
  have := (sureRequireLook_spec hl).le
  simp only at this
  omega

theorem ColVOK.mid_hi (V : ColVOK r there g g' v) : v.mid ≤ v.hi := by
  rcases V.src with ⟨-, e, -⟩ | ⟨-, -, -, e, -⟩ <;> omega

/-- `ColVOK` against a later end whose `cond` agrees below the end of the call. -/
theorem ColVOK.mono {g2 : Gen Map} (V : ColVOK r there g g' v)
    (hc : ∀ k, k < v.hi → HoonMap.get g2.cond k = HoonMap.get g'.cond k) : ColVOK r there g g2 v := by
  refine ⟨V.look, ?_, V.blk⟩
  rcases V.src with h | ⟨h1, h2, h3, h4, tag, h5, h6⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4, tag, h5, by rw [hc _ (by omega)]; exact h6⟩

/-- `ColVOK` against an earlier start with the same tags and the same blocks up to ops. -/
theorem ColVOK.back {g0 : Gen Map} (V : ColVOK r there g g' v) (ht : g.tags = g0.tags)
    (hb : ∀ k, (HoonMap.get g.blocks k).isSome → (HoonMap.get g0.blocks k).isSome) : ColVOK r there g0 g' v := by
  refine ⟨V.look, ?_, fun hp => hb _ (V.blk hp)⟩
  rcases V.src with h | ⟨h1, h2, h3, h4, tag, h5, h6⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4, tag, by rw [← ht]; exact h5, h6⟩
end

section
variable {r there : Nat} {g g' : Gen Map} {vs : List (ColV S)}

/-- **The registers**: `re` grew, and each call's range lies between, in order. -/
theorem ColWalk.rng (W : ColWalk r there g g' vs) :
    g.re ≤ g'.re ∧ ∀ v ∈ vs, g.re ≤ v.lo ∧ v.lo ≤ v.mid ∧ v.mid ≤ v.hi ∧ v.hi ≤ g'.re := by
  have hl : ∀ v ∈ vs, v.lo ≤ v.hi := fun v hv =>
    Nat.le_trans (W.vis v hv).lo_mid (W.vis v hv).mid_hi
  obtain ⟨h1, h2⟩ := W.chain.rng hl
  exact ⟨h1, fun v hv => ⟨(h2 v hv).1, (W.vis v hv).lo_mid, (W.vis v hv).mid_hi, (h2 v hv).2⟩⟩

theorem ColWalk.le (W : ColWalk r there g g' vs) : g.re ≤ g'.re := W.rng.1

/-- Below the start's registers `cond` is kept. -/
theorem ColWalk.cond_lt (W : ColWalk r there g g' vs) {k : Nat} (hk : k < g.re) :
    HoonMap.get g'.cond k = HoonMap.get g.cond k := by
  rcases W.cond k with e | ⟨v, hv, -, -, rfl⟩
  · exact e
  · have := (W.rng.2 v hv); omega

theorem ColWalk.nil (r there : Nat) (g : Gen Map) : ColWalk (S := S) r there g g [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ => (map_preOps_nil _).symm,
    fun _ => Or.inl rfl⟩

theorem ColWalk.trans {g2 : Gen Map} {vs2 : List (ColV S)} (a : ColWalk r there g g' vs)
    (b : ColWalk r there g' g2 vs2) : ColWalk r there g g2 (vs ++ vs2) where
  drop := b.drop.trans a.drop
  bo := b.bo.trans a.bo
  id := b.id.trans a.id
  tags := b.tags.trans a.tags
  chain := a.chain.append b.chain
  vis := fun v hv => by
    rcases List.mem_append.mp hv with hv | hv
    · exact (a.vis v hv).mono fun k hk => b.cond_lt (Nat.lt_of_lt_of_le hk (a.rng.2 v hv).2.2.2)
    · refine (b.vis v hv).back a.tags fun k hk => ?_
      rw [a.blocks k, Option.isSome_map] at hk
      exact hk
  blocks := fun k => by
    rw [b.blocks k, a.blocks k, Option.map_map, colOpsAt_append]
    congr 1
    funext x
    simp [preOps, List.append_assoc]
  cond := fun k => by
    rcases b.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · rcases a.cond k with e' | ⟨v, hv, h1, h2, rfl⟩
      · exact Or.inl (e.trans e')
      · exact Or.inr ⟨v, List.mem_append_left _ hv, h1, h2, rfl⟩
    · exact Or.inr ⟨v, List.mem_append_right _ hv, h1, h2, rfl⟩
end

/-! ## The walk -/

/-- **One call of the gate**, as a record. -/
theorem collapseGate_rec {r there o : Nat} {s : Sure S} {g g' : Gen Map}
    (h : collapseGate r there o s g = some ((), g')) (hd : g.drop = false) :
    ∃ v : ColV S, v.o = o ∧ v.s = s ∧ ColWalk r there g g' [v] := by
  rw [collapseGate_eq] at h
  obtain ⟨ned, g1, h1, h⟩ := bind_some h
  obtain ⟨k, rfl⟩ := (sureRequireLook_spec h1).gen
  have look : ∃ G : Gen Map, G.re = g.re ∧ sureRequireLook s G = some (ned, { G with re := k }) := ⟨g, rfl, h1⟩
  by_cases hp : colPut r ned = true
  · rw [if_pos hp] at h
    obtain ⟨src, g2, h2, h3⟩ := bind_some h
    by_cases ho : o = there
    · rw [if_pos ho] at h2
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨b, hb, rfl⟩ := addOps_spec h3 hd
      refine ⟨⟨o, s, g.re, k, ned, r, k⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun v hv => ?_,
        fun k' => ?_, fun _ => Or.inl rfl⟩
      · rw [List.mem_singleton] at hv
        subst hv
        exact ⟨look, Or.inl ⟨rfl, rfl, fun _ => ho⟩, fun _ => by simp [hb]⟩
      · simp only [colOpsAt, List.nil_append, HoonMap.get_put]
        by_cases e : k' = o
        · subst e; simp [hb, preOps]
        · simp [e, Ne.symm e, map_preOps_nil]
    · rw [if_neg ho] at h2
      obtain ⟨tag, htag, hsk, rfl⟩ := proxy_some (g := ({ g with re := k } : Gen Map)) hd h2
      have hsk' : src = k := hsk
      subst hsk'
      obtain ⟨b, hb, rfl⟩ := addOps_spec h3 hd
      refine ⟨⟨o, s, g.re, src, ned, src, src + 1⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun v hv => ?_,
        fun k' => ?_, fun k' => ?_⟩
      · rw [List.mem_singleton] at hv
        subst hv
        exact ⟨look, Or.inr ⟨ho, hp, rfl, rfl, tag, htag, by simp [HoonMap.get_put]⟩, fun _ => by simp [hb]⟩
      · simp only [colOpsAt, List.nil_append, HoonMap.get_put]
        by_cases e : k' = o
        · subst e; simp [hb, preOps]
        · simp [e, Ne.symm e, map_preOps_nil]
      · by_cases e : k' = src
        · exact Or.inr ⟨_, List.mem_singleton_self _, ho, hp, e⟩
        · exact Or.inl (by simp [HoonMap.get_put, e])
  · rw [if_neg hp] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hp' : colPut r ned = false := by simpa using hp
    refine ⟨⟨o, s, g.re, k, ned, r, k⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun v hv => ?_,
      fun k' => ?_, fun _ => Or.inl rfl⟩
    · rw [List.mem_singleton] at hv
      subst hv
      exact ⟨look, Or.inl ⟨rfl, rfl, fun e => absurd e (by simp [hp'])⟩, fun e => absurd e (by simp [hp'])⟩
    · simp only [colOpsAt, List.nil_append, colOps_nil hp', ite_self, map_preOps_nil]

/-- **The walk of the gate over a list of visits**, as records. -/
theorem colSeq_spec {r there : Nat} : ∀ (es : List (Nat × Sure S)) (g g' : Gen Map),
    walkSeq (collapseGate r there) es g = some ((), g') → g.drop = false →
    ∃ vs : List (ColV S), vs.map (fun v => (v.o, v.s)) = es ∧ ColWalk r there g g' vs
  | [], g, g', h, _ => by
    simp only [walkSeq, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨[], rfl, ColWalk.nil r there g⟩
  | (o, s) :: rest, g, g', h, hd => by
    simp only [walkSeq] at h
    obtain ⟨u, g1, h1, h2⟩ := bind_some h
    cases u
    obtain ⟨v, rfl, rfl, W1⟩ := collapseGate_rec h1 hd
    obtain ⟨vs, hvs, W2⟩ := colSeq_spec rest g1 g' h2 (W1.drop.trans hd)
    exact ⟨v :: vs, by simp [hvs], W1.trans W2⟩

/-! ## `+collapse-lazy-atom` -/

/-- **The head of `+collapse-lazy-atom`** (lines 5921 to 5941): from the state `g1` after
`+sure-require-look` made `nedS` of the sure need, the register `r`, the block `there` (the goal's
`t`, or a new block `[%bom ~]`) and the state `gH`. -/
def ColHead (g1 : Gen Map) (t : Nat) : Need → Nat → Nat → Gen Map → Prop
  | Need.this d, r, there, gH => r = d ∧ there = t ∧ gH = g1
  | Need.none, r, there, gH => r = g1.re ∧ there = t ∧ gH = { g1 with re := g1.re + 1 }
  | Need.pair _ _, r, there, gH => r = g1.re ∧ there = g1.bo ∧
      gH = ({ g1 with re := g1.re + 1 } : Gen Map).emitted ⟨[], [], Termin.bom Option.none⟩
  | Need.both x _ _, r, there, gH => r = x ∧ there = g1.bo ∧ gH = g1.emitted ⟨[], [], Termin.bom Option.none⟩

/-- **The spec of `+collapse-lazy-atom`.** -/
theorem collapse_spec {laz : Lazy S} {th : Jmp} {g g' : Gen Map} {a : Option (Nat × Nat)}
    (h : collapseLazyAtomL ⟨laz, th⟩ g = some (a, g')) :
    th.args = [] ∧ ((noneEquivalentL laz = true ∧ a = Option.none ∧ g' = g) ∨
      (noneEquivalentL laz = false ∧ ∃ nedS k r there gH, a = some (r, there) ∧
        sureRequireLook laz.sure g = some (nedS, { g with re := k }) ∧
        ColHead { g with re := k } th.there nedS r there gH ∧
        (gH.drop = true → g' = gH) ∧
        (gH.drop = false → ∃ vs : List (ColV S),
          vs.map (fun v => (v.o, v.s)) = visits there (mk ⟨Need.this r, laz.sure.lok⟩ laz.fork laz.bond) ∧
          ColWalk r there gH g' vs))) := by
  unfold collapseLazyAtomL at h
  dsimp only at h
  by_cases ea : th.args ≠ []
  · rw [if_pos ea] at h; cases h
  rw [if_neg ea] at h
  refine ⟨by simpa using ea, ?_⟩
  by_cases ne : noneEquivalentL laz = true
  · rw [if_pos ne] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨ne, h.1.symm, h.2.symm⟩
  rw [if_neg ne] at h
  obtain ⟨nedS, g1, h1, h⟩ := bind_some h
  obtain ⟨k, rfl⟩ := (sureRequireLook_spec h1).gen
  obtain ⟨⟨r, there⟩, gH, hH, h⟩ := bind_some h
  have HH : ColHead { g with re := k } th.there nedS r there gH := by
    cases nedS with
    | this d =>
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hH
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hH; exact ⟨rfl, rfl, rfl⟩
    | none =>
      simp only [bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq, Prod.mk.injEq] at hH
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hH; exact ⟨rfl, rfl, rfl⟩
    | pair p q =>
      simp only [bind_apply, re_apply, emit_apply, Option.bind_some, pure_apply, Option.some.injEq,
        Prod.mk.injEq] at hH
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hH; exact ⟨rfl, rfl, rfl⟩
    | both x p q =>
      simp only [bind_apply, emit_apply, Option.bind_some, pure_apply, Option.some.injEq, Prod.mk.injEq] at hH
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hH; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨gG, gG', hg, h⟩ := bind_some h
  rw [get_apply] at hg
  simp only [Option.some.injEq, Prod.mk.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  by_cases hd : gH.drop = true
  · rw [if_pos hd] at h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨by simpa using ne, nedS, k, r, there, gH, rfl, h1, HH, fun _ => rfl,
      fun e => absurd hd (by simp [e])⟩
  rw [if_neg hd] at h
  obtain ⟨u, gW, hw, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [walkLazy_seq] at hw
  cases u
  exact Or.inr ⟨by simpa using ne, nedS, k, r, there, gH, rfl, h1, HH, fun e => absurd e hd,
    fun hd' => colSeq_spec _ _ _ hw hd'⟩

/-! ## Laws -/

theorem colOps_this {r src r' : Nat} (h : r ≠ r') : colOps r src (Need.this r') = [Pole.mov src r'] := by
  simp [colOps, colPut, h]

theorem colOps_pair (r src : Nat) (p q : Need) :
    colOps r src (Need.pair p q) =
      Pole.cel src :: ((flattenNeed (Need.pair p q)).filter (· != src)).map fun x => Pole.imm (A 0) x := rfl

theorem colOps_both (r src x : Nat) (p q : Need) :
    colOps r src (Need.both x p q) =
      Pole.cel src :: ((flattenNeed (Need.both x p q)).filter (· != src)).map fun x => Pole.imm (A 0) x := rfl

/-- Nothing put: the need is `%none` or `%this r`. -/
theorem colPut_false {r : Nat} {ned : Need} (h : colPut r ned = false) : ned = Need.none ∨ ned = Need.this r := by
  cases ned with
  | none => exact Or.inl rfl
  | this r' => simp [colPut] at h; exact Or.inr (by rw [h])
  | pair p q => simp [colPut] at h
  | both x p q => simp [colPut] at h

theorem colOpsAt_nil {r k : Nat} : ∀ {vs : List (ColV S)}, (∀ v ∈ vs, v.o = k → colPut r v.ned = false) →
    colOpsAt r k vs = []
  | [], _ => rfl
  | v :: vs, h => by
    simp only [colOpsAt, colOpsAt_nil (fun w hw => h w (List.mem_cons_of_mem _ hw)), List.nil_append]
    split
    · exact colOps_nil (h v List.mem_cons_self ‹_›)
    · rfl

/-- With the blocks of the visits apart, a visit's block gets its ops only. -/
theorem colOpsAt_nodup {r : Nat} : ∀ {vs : List (ColV S)}, (vs.map ColV.o).Nodup → ∀ v ∈ vs,
    colOpsAt r v.o vs = colOps r v.src v.ned
  | [], _, v, hv => absurd hv List.not_mem_nil
  | w :: ws, hn, v, hv => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    simp only [colOpsAt]
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [colOpsAt_nil (fun u hu e => absurd e (hn.1 u hu)), if_pos rfl, List.nil_append]
    · rw [colOpsAt_nodup hn.2 v hv, if_neg (fun e => hn.1 v hv e.symm), List.append_nil]

theorem colOpsAt_mem {r k : Nat} {p : Pole} : ∀ {vs : List (ColV S)}, p ∈ colOpsAt r k vs →
    ∃ v ∈ vs, v.o = k ∧ p ∈ colOps r v.src v.ned
  | [], h => absurd h List.not_mem_nil
  | v :: vs, h => by
    simp only [colOpsAt, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w, hw, h1, h2⟩ := colOpsAt_mem h
      exact ⟨w, List.mem_cons_of_mem _ hw, h1, h2⟩
    · split at h
      · exact ⟨v, List.mem_cons_self, ‹_›, h⟩
      · exact absurd h List.not_mem_nil

/-- A fork-free need has one visit, its root. -/
theorem visits_ofSure (o : Nat) (s : Sure S) : visits o (mk s [] []) = [(o, s)] := by
  simp [visits, visitsF, visitsB]

section
variable {r there : Nat} {g g' : Gen Map} {v : ColV S}

/-- A call away from `there` that puts ops made a proxy. -/
theorem ColVOK.proxied (V : ColVOK r there g g' v) (h1 : v.o ≠ there) (h2 : colPut r v.ned = true) :
    v.src = v.mid ∧ v.hi = v.mid + 1 ∧
      ∃ tag, HoonMap.get g.tags v.o = some tag ∧ HoonMap.get g'.cond v.mid = some (r, tag) := by
  rcases V.src with ⟨-, -, h3⟩ | ⟨-, -, h3, h4, h5⟩
  · exact absurd (h3 h2) h1
  · exact ⟨h3, h4, h5⟩

/-- `+sure-require-look` of the call, as `SureOK` from any state with the call's first register. -/
theorem ColVOK.sureOK (V : ColVOK r there g g' v) (G : Gen Map) (hG : G.re = v.lo) :
    SureOK v.s.ned (HoonSet.toList v.s.lok) G { G with re := v.mid } v.ned := by
  obtain ⟨G0, h0, hl⟩ := V.look
  have L := sureRequireLook_spec hl
  exact ⟨⟨v.mid, rfl⟩, by simp only; have := L.le; simp only at this; omega, L.holds, L.fits,
    fun x hx => by have := L.mem x hx; simp only [h0] at this; rw [hG]; exact this,
    fun d hd => L.dist d (by rw [h0, ← hG]; exact hd), L.same, L.big, L.keep, L.old⟩
end

section
variable {r there : Nat} {g g' : Gen Map} {vs : List (ColV S)}

/-- **`cond` grew only by proxies for `r`.** -/
theorem ColWalk.proxyFor (W : ColWalk r there g g' vs) : ProxyFor r g g' := by
  refine ⟨⟨W.le, fun k => ?_⟩, fun k hk => ?_⟩
  · rcases W.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · exact Or.inl e
    · have := W.rng.2 v hv
      have := ((W.vis v hv).proxied h1 h2).2.1
      exact Or.inr ⟨by omega, by omega⟩
  · rcases W.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · exact absurd e hk
    · obtain ⟨-, -, tag, -, h6⟩ := (W.vis v hv).proxied h1 h2
      exact ⟨tag, h6⟩

/-- The source of a call that puts ops is `r`, or a proxy of `r` in the end's `cond`. -/
theorem ColWalk.src (W : ColWalk r there g g' vs) {v : ColV S} (hv : v ∈ vs) (hp : colPut r v.ned = true) :
    v.src = r ∨ (g.re ≤ v.src ∧ v.src < g'.re ∧ unproxy g'.cond v.src = r) := by
  rcases (W.vis v hv).src with ⟨e, -, -⟩ | ⟨h1, -, -, -, -⟩
  · exact Or.inl e
  · obtain ⟨e1, e2, tag, -, h6⟩ := (W.vis v hv).proxied h1 hp
    have := W.rng.2 v hv
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [e1]; simp [unproxy, h6]

theorem ColWalk.at_ (W : ColWalk r there g g' vs) {k : Nat} {b : Blob} (hb : HoonMap.get g.blocks k = some b) :
    HoonMap.get g'.blocks k = some (preOps (colOpsAt r k vs) b) := by
  rw [W.blocks k, hb]; rfl

/-- A block no call puts ops at is kept. -/
theorem ColWalk.other (W : ColWalk r there g g' vs) {k : Nat} (hk : ∀ v ∈ vs, v.o = k → colPut r v.ned = false) :
    HoonMap.get g'.blocks k = HoonMap.get g.blocks k := by
  rw [W.blocks k, colOpsAt_nil hk, map_preOps_nil]

/-- A block of the end is a block of the start with ops in front. -/
theorem ColWalk.back (W : ColWalk r there g g' vs) {k : Nat} {b' : Blob} (hb : HoonMap.get g'.blocks k = some b') :
    ∃ b, HoonMap.get g.blocks k = some b ∧ b' = preOps (colOpsAt r k vs) b := by
  rw [W.blocks k] at hb
  obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨b, h1, h2.symm⟩

/-- **The walk grows the state, quietly**: ops in front keep parameters and terminators, and
`bo` is kept. -/
theorem ColWalk.quiet (W : ColWalk r there g g' vs) : Quiet g g' := by
  refine ⟨⟨Nat.le_of_eq W.bo.symm, W.drop, fun k b _ hb => ⟨_, W.at_ hb, rfl, rfl⟩, fun k b' hb' => ?_⟩, W.bo⟩
  obtain ⟨b, hb, rfl⟩ := W.back hb'
  exact Or.inl ⟨b, hb, rfl, rfl⟩

theorem ColWalk.grow (W : ColWalk r there g g' vs) : Grow g g' := W.quiet.1
end

/-- **The records of the walk of `collapse_spec`**: the root's at `there` with `%this r`, then one
per entry (their blocks a permutation of the entries'). -/
theorem colRecs {r there : Nat} {lok : S} {laz : Lazy S} {vs : List (ColV S)}
    (h : vs.map (fun v => (v.o, v.s)) = visits there (mk ⟨Need.this r, lok⟩ laz.fork laz.bond)) :
    ∃ v0 vs', vs = v0 :: vs' ∧ v0.o = there ∧ v0.s = ⟨Need.this r, lok⟩ ∧
      (vs'.map ColV.o).Perm ((entries laz).map Prod.fst) ∧
      (∀ e ∈ entries laz, ∃ w ∈ vs', w.o = e.1 ∧ w.s = e.2.sure) ∧
      (∀ w ∈ vs', ∃ e ∈ entries laz, w.o = e.1 ∧ w.s = e.2.sure) := by
  have P := visits_perm there (mk ⟨Need.this r, lok⟩ laz.fork laz.bond)
  rw [entries_reSure] at P
  rw [← h] at P
  cases vs with
  | nil => simp [visits] at h
  | cons v0 vs' =>
    simp only [visits, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    simp only [List.map_cons, sure_mk] at P
    rw [h1, h2] at P
    have P' := P.cons_inv
    refine ⟨v0, vs', rfl, h1, h2, ?_, fun e he => ?_, fun w hw => ?_⟩
    · have := P'.map Prod.fst
      simpa [List.map_map, Function.comp_def] using this
    · obtain ⟨w, hw, hw'⟩ := List.mem_map.mp (P'.mem_iff.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
      simp only [Prod.mk.injEq] at hw'
      exact ⟨w, hw, hw'.1, hw'.2⟩
    · obtain ⟨e, he, he'⟩ := List.mem_map.mp (P'.mem_iff.mp (List.mem_map.mpr ⟨w, hw, rfl⟩))
      simp only [Prod.mk.injEq] at he'
      exact ⟨e, he, he'.1.symm, he'.2.symm⟩

end Comp
end SkaModel
end Formalization
