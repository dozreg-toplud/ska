import lemmas.Ska.CompLazyAgree
import lemmas.Ska.CollapseSpecSoft

/-!
# The spec of `+collapse-lazy-atom` (tracks M33, M47)

`collapseLazyAtomLS` (`CollapseSpecSoft.lean`; line 5914 of `desk/lib/nock-compilation.hoon`), the
run on the soft state, stated once, generic in `Map` and `S`, with no premise and no family:
`collapseLS_spec`.  `collapse_spec`, the spec of the plain `collapseLazyAtomL` (`CompLazyRun.lean`),
is its case at the empty soft map, through the lift `collapseLazyAtomLS_lifts` (track M47).

* `collapseLS_spec`: the guard on the arguments; the case `+none-equivalent` (nothing changes);
  otherwise the exact call of `+sure-require-look` on the sure need, the head `ColHead` (the
  register `r`, the block `there` and the `[%bom ~]` block, for each of the four shapes of what
  `+sure-require-look` made), and, unless dropping, the walk of the gate over the visits of
  `+walk-lazy` (`visits`, a permutation of the root and the entries: `visits_perm`) with its end
  state in closed form, `ColWalkS`.
* `ColWalkS r there s s' vs`: one record `ColV` per visit, in the walk's order.  A record says which
  registers `+sure-require-look` took (`[lo, mid)`) and the need it made (`ned`, the exact call);
  where the ops read the atom (`src`: `r` at `there`, else the fresh proxy `mid`, whose `cond`
  entry is `(r, tag)` with the tag of the block); and the ops, `colOps r src ned`: nothing for
  `%none` and `%this r`, a `%mov` for `%this r'`, the `%cel` and the zero fill of `+crash-need`
  otherwise.  A call with a cell need at a soft block asks instead (`colAsk`): its pair
  `[src ned]` goes in front of `req` of the soft entry (`colReq`).  Every block of the end state is
  the block of the start with the ops of the visits there that do not ask in front (`colOpsAt`,
  the later visits first).  `cond` changed only at the proxies, the registers grew by the chained
  ranges of the records (`ColChain`), and `bo`, `id`, `drop` and `tags` are kept.
* `ColWalk r there g g' vs`: the same on `Gen`, where no call asks: the walk of `collapse_spec`.

The laws below the spec (`ColWalk.rng`, `.cond_lt`, `.cond_look`, `.other`, `.at_`, `.back`,
`ColChain.apart`, `ColVOK.sureOK`, `.proxied`, `colOpsAt_of_mem`, `colOpsAt_nil`, `.nodup`, `.mem`) are what
the consumers read.  The file sits below `CompDown`, which reads it (`collapse_down`, `ColWalk.quiet`,
`ColWalk.grow`, track M39); the laws that need `entries`, `ProxyFor` or `unproxy` (`visits_perm`,
`mem_visits`, `colRecs`, `ColWalk.proxyFor`, `ColWalk.src`) are in `CollapseSpecU.lean`.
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

/-- A cell need: the case of `+crash-need`. -/
def cellN : Need → Bool
  | Need.pair _ _ => true
  | Need.both _ _ _ => true
  | _ => false

/-- A call of the soft gate that asks instead of putting ops: a cell need at a soft block. -/
def colAsk (sk : Nat → Bool) (o : Nat) (ned : Need) : Bool := sk o && cellN ned

theorem colAsk_put {sk : Nat → Bool} {r o : Nat} {ned : Need} (h : colAsk sk o ned = true) : colPut r ned = true := by
  cases ned <;> simp_all [colAsk, cellN, colPut]

/-- **The soft gate, with its cases folded**: `+sure-require-look`, then, when it puts ops, the
source (`r` at `o`, a proxy elsewhere) and `+soft-ask` where the call asks, else `+add-ops` of
`colOps`. -/
theorem collapseGateS_eq (r there o : Nat) (sur : Sure S) :
    (collapseGateS r there o sur : CMS Map Unit) = (do
      let ned ← liftS (sureRequireLook sur)
      if colPut r ned then do
        let src ← liftS (if o = there then pure r else proxy r o : CM Map Nat)
        withSoft fun sf => if colAsk sf o ned then softAsk o src ned else liftS (addOps o (colOps r src ned))
      else pure ()) := by
  unfold collapseGateS
  congr 1
  funext ned
  cases ned with
  | none => rfl
  | this r' =>
    by_cases e : r = r'
    · simp [colPut, e]
    · simp only [colPut, colOps, colAsk, cellN, e, bne_iff_ne, ne_eq, not_false_eq_true, if_true, if_false,
        Bool.and_false, Bool.false_eq_true]
      funext s
      show ((_ : CM Map Unit) s.g).map _ = _
      simp only [bind, StateT.bind, liftS, withSoft]
      cases (if o = there then pure r else proxy r o : CM Map Nat) s.g <;> rfl
  | pair p q => simp [colPut, colOps, colAsk, cellN, crashNeedS, crashNeed]
  | both x p q => simp [colPut, colOps, colAsk, cellN, crashNeedS, crashNeed]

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

/-- **One call of the gate, exactly**, against the walk's start `g` (its tags) and its end `g'` (its
`cond`): the call of `+sure-require-look`, and either no proxy (`src = r`; ops only at `there`) or a
proxy `mid` for `r` with the block's tag. -/
structure ColVOK (r there : Nat) (g g' : Gen Map) (v : ColV S) : Prop where
  look : ∃ G : Gen Map, G.re = v.lo ∧ sureRequireLook v.s G = some (v.ned, { G with re := v.mid })
  src : (v.src = r ∧ v.hi = v.mid ∧ (colPut r v.ned = true → v.o = there)) ∨
    (v.o ≠ there ∧ colPut r v.ned = true ∧ v.src = v.mid ∧ v.hi = v.mid + 1 ∧
      ∃ tag, HoonMap.get g.tags v.o = some tag ∧ HoonMap.get g'.cond v.mid = some (r, tag))

/-- The ops the visits put at block `k`, the later visits first. -/
def colOpsAt (r k : Nat) : List (ColV S) → List Pole
  | [] => []
  | v :: vs => colOpsAt r k vs ++ (if v.o = k then colOps r v.src v.ned else [])

/-- The pairs the asking calls at block `k` put in front of `req`, the later calls first. -/
def colReq (sk : Nat → Bool) (k : Nat) : List (ColV S) → List (Nat × Need)
  | [] => []
  | v :: vs => colReq sk k vs ++ (if v.o = k ∧ colAsk sk v.o v.ned = true then [(v.src, v.ned)] else [])

/-- The registers of the calls follow one another from `a` to `b`. -/
def ColChain : Nat → Nat → List (ColV S) → Prop
  | a, b, [] => a = b
  | a, b, v :: vs => v.lo = a ∧ ColChain v.hi b vs

/-- Ops in front of the body of a block. -/
def preOps (A : List Pole) (b : Blob) : Blob := { b with body := A ++ b.body }

/-- **The walk of the soft gate in closed form** from `s` to `s'`, one record per visit: the ops of
the calls that do not ask, and `req` of each soft entry grown by the pairs of the calls that ask
there. -/
structure ColWalkS (r there : Nat) (s s' : GenSf Map) (vs : List (ColV S)) : Prop where
  drop : s'.g.drop = s.g.drop
  bo : s'.g.bo = s.g.bo
  id : s'.g.id = s.g.id
  tags : s'.g.tags = s.g.tags
  chain : ColChain s.g.re s'.g.re vs
  vis : ∀ v ∈ vs, ColVOK r there s.g s'.g v
  blocks : ∀ k, HoonMap.get s'.g.blocks k =
    (HoonMap.get s.g.blocks k).map (preOps (colOpsAt r k (vs.filter fun v => !colAsk s.isSoft v.o v.ned)))
  cond : ∀ k, HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k ∨
    ∃ v ∈ vs, v.o ≠ there ∧ colPut r v.ned = true ∧ k = v.mid
  soft : ∀ k, HoonMap.get s'.soft k =
    (HoonMap.get s.soft k).map fun c => { c with req := colReq s.isSoft k vs ++ c.req }

/-- **The walk of the gate in closed form** from `g` to `g'` where no call asks: `ColWalkS` on `Gen`. -/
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

theorem colReq_append (sk : Nat → Bool) (k : Nat) : ∀ (a b : List (ColV S)),
    colReq sk k (a ++ b) = colReq sk k b ++ colReq sk k a
  | [], b => by simp [colReq]
  | v :: a, b => by simp only [List.cons_append, colReq, colReq_append sk k a b, List.append_assoc]

/-- A pair a walk asked at `k` is a call's at `k` that asks. -/
theorem colReq_mem {sk : Nat → Bool} {k : Nat} {p : Nat × Need} : ∀ {vs : List (ColV S)}, p ∈ colReq sk k vs →
    ∃ v ∈ vs, v.o = k ∧ colAsk sk v.o v.ned = true ∧ p = (v.src, v.ned)
  | [], h => absurd h List.not_mem_nil
  | v :: vs, h => by
    simp only [colReq, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w, hw, h1⟩ := colReq_mem h
      exact ⟨w, List.mem_cons_of_mem _ hw, h1⟩
    · split at h
      · rename_i hc; exact ⟨v, List.mem_cons_self, hc.1, hc.2, List.mem_singleton.mp h⟩
      · exact absurd h List.not_mem_nil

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

/-- Two calls of a chain are one, or their ranges are apart. -/
theorem ColChain.apart : ∀ {a b : Nat} {vs : List (ColV S)}, ColChain a b vs → (∀ v ∈ vs, v.lo ≤ v.hi) →
    ∀ v ∈ vs, ∀ w ∈ vs, v = w ∨ v.hi ≤ w.lo ∨ w.hi ≤ v.lo
  | _, _, [], _, _, v, hv, _, _ => absurd hv List.not_mem_nil
  | _, _, u :: vs, h, hl, v, hv, w, hw => by
    have hl' : ∀ x ∈ vs, x.lo ≤ x.hi := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have R := (ColChain.rng h.2 hl').2
    rcases List.mem_cons.mp hv with rfl | hv' <;> rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (R w hw').1)
    · exact Or.inr (Or.inr (R v hv').1)
    · exact ColChain.apart h.2 hl' v hv' w hw'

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
  refine ⟨V.look, ?_⟩
  rcases V.src with h | ⟨h1, h2, h3, h4, tag, h5, h6⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4, tag, h5, by rw [hc _ (by omega)]; exact h6⟩

/-- `ColVOK` against an earlier start with the same tags. -/
theorem ColVOK.back {g0 : Gen Map} (V : ColVOK r there g g' v) (ht : g.tags = g0.tags) : ColVOK r there g0 g' v := by
  refine ⟨V.look, ?_⟩
  rcases V.src with h | ⟨h1, h2, h3, h4, tag, h5, h6⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4, tag, by rw [← ht]; exact h5, h6⟩
end

/-- The registers of a chain of calls: each call's range lies between its ends, in order. -/
theorem ColChain.vrng {r there a b : Nat} {g g' : Gen Map} {vs : List (ColV S)} (hc : ColChain a b vs)
    (hv : ∀ v ∈ vs, ColVOK r there g g' v) :
    a ≤ b ∧ ∀ v ∈ vs, a ≤ v.lo ∧ v.lo ≤ v.mid ∧ v.mid ≤ v.hi ∧ v.hi ≤ b := by
  obtain ⟨h1, h2⟩ := hc.rng fun v h => Nat.le_trans (hv v h).lo_mid (hv v h).mid_hi
  exact ⟨h1, fun v h => ⟨(h2 v h).1, (hv v h).lo_mid, (hv v h).mid_hi, (h2 v h).2⟩⟩

section
variable {r there : Nat} {g g' : Gen Map} {vs : List (ColV S)}

/-- **The registers**: `re` grew, and each call's range lies between, in order. -/
theorem ColWalk.rng (W : ColWalk r there g g' vs) :
    g.re ≤ g'.re ∧ ∀ v ∈ vs, g.re ≤ v.lo ∧ v.lo ≤ v.mid ∧ v.mid ≤ v.hi ∧ v.hi ≤ g'.re := W.chain.vrng W.vis

theorem ColWalk.le (W : ColWalk r there g g' vs) : g.re ≤ g'.re := W.rng.1

/-- Below the start's registers `cond` is kept. -/
theorem ColWalk.cond_lt (W : ColWalk r there g g' vs) {k : Nat} (hk : k < g.re) :
    HoonMap.get g'.cond k = HoonMap.get g.cond k := by
  rcases W.cond k with e | ⟨v, hv, -, -, rfl⟩
  · exact e
  · have := (W.rng.2 v hv); omega
end

section
variable {r there : Nat} {s s' : GenSf Map} {vs : List (ColV S)}

theorem ColWalkS.isSoft (W : ColWalkS r there s s' vs) : s'.isSoft = s.isSoft := by
  funext k; simp only [GenSf.isSoft, W.soft k, Option.isSome_map]

theorem ColWalkS.cond_lt (W : ColWalkS r there s s' vs) {k : Nat} (hk : k < s.g.re) :
    HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k := by
  rcases W.cond k with e | ⟨v, hv, -, -, rfl⟩
  · exact e
  · have := (W.chain.vrng W.vis).2 v hv; omega

theorem ColWalkS.trans {s2 : GenSf Map} {vs2 : List (ColV S)} (a : ColWalkS r there s s' vs)
    (b : ColWalkS r there s' s2 vs2) : ColWalkS r there s s2 (vs ++ vs2) where
  drop := b.drop.trans a.drop
  bo := b.bo.trans a.bo
  id := b.id.trans a.id
  tags := b.tags.trans a.tags
  chain := a.chain.append b.chain
  vis := fun v hv => by
    rcases List.mem_append.mp hv with hv | hv
    · exact (a.vis v hv).mono fun k hk =>
        b.cond_lt (Nat.lt_of_lt_of_le hk ((a.chain.vrng a.vis).2 v hv).2.2.2)
    · exact (b.vis v hv).back a.tags
  blocks := fun k => by
    rw [b.blocks k, a.blocks k, Option.map_map, a.isSoft, List.filter_append, colOpsAt_append]
    congr 1; funext x; simp [preOps, List.append_assoc]
  cond := fun k => by
    rcases b.cond k with e | ⟨v, hv, h1, h2, rfl⟩
    · rcases a.cond k with e' | ⟨v, hv, h1, h2, rfl⟩
      · exact Or.inl (e.trans e')
      · exact Or.inr ⟨v, List.mem_append_left _ hv, h1, h2, rfl⟩
    · exact Or.inr ⟨v, List.mem_append_right _ hv, h1, h2, rfl⟩
  soft := fun k => by
    rw [b.soft k, a.soft k, Option.map_map, a.isSoft, colReq_append]
    congr 1; funext c; simp [List.append_assoc]
end

/-! ## The walk -/

/-- **One call of the soft gate**, as a record. -/
theorem collapseGateS_rec {r there o : Nat} {sur : Sure S} {s s' : GenSf Map}
    (h : collapseGateS r there o sur s = some ((), s')) (hd : s.g.drop = false) :
    ∃ v : ColV S, v.o = o ∧ v.s = sur ∧ ColWalkS r there s s' [v] := by
  rw [collapseGateS_eq] at h
  obtain ⟨ned, s1, h1, h⟩ := Raw.stateT_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  obtain ⟨k, rfl⟩ := (sureRequireLook_spec h1').gen
  have look : ∃ G : Gen Map, G.re = s.g.re ∧ sureRequireLook sur G = some (ned, { G with re := k }) :=
    ⟨s.g, rfl, h1'⟩
  -- the record, from what the call did to `Gen` and to the soft map
  have one : ∀ (src hi : Nat) (g2 : Gen Map) (sf : Map SoftCall),
      ((src = r ∧ hi = k ∧ (colPut r ned = true → o = there)) ∨ (o ≠ there ∧ colPut r ned = true ∧ src = k ∧
        hi = k + 1 ∧ ∃ tag, HoonMap.get s.g.tags o = some tag ∧ HoonMap.get g2.cond k = some (r, tag))) →
      g2.re = hi → (∀ x, HoonMap.get g2.cond x = HoonMap.get s.g.cond x ∨ (o ≠ there ∧ colPut r ned = true ∧ x = k)) →
      g2.drop = s.g.drop → g2.bo = s.g.bo → g2.id = s.g.id → g2.tags = s.g.tags →
      (∀ x, HoonMap.get g2.blocks x = (HoonMap.get s.g.blocks x).map
        (preOps (if o = x ∧ colAsk s.isSoft o ned = false then colOps r src ned else []))) →
      (∀ x, HoonMap.get sf x = (HoonMap.get s.soft x).map
        fun c => { c with req := (if o = x ∧ colAsk s.isSoft o ned = true then [(src, ned)] else []) ++ c.req }) →
      ∃ v : ColV S, v.o = o ∧ v.s = sur ∧ ColWalkS r there s ⟨g2, sf⟩ [v] := by
    intro src hi g2 sf hS hre hc hd2 hbo hid ht hb hsf
    refine ⟨⟨o, sur, s.g.re, k, ned, src, hi⟩, rfl, rfl, ⟨hd2, hbo, hid, ht, ⟨rfl, hre.symm⟩,
      fun v hv => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
    · rw [List.mem_singleton] at hv; subst hv; exact ⟨look, hS⟩
    · rw [hb x]
      by_cases ex : o = x
      · subst ex; cases ea : colAsk s.isSoft o ned <;> simp [colOpsAt, ea]
      · cases ea : colAsk s.isSoft o ned <;> simp [colOpsAt, ea, ex, map_preOps_nil]
    · rcases hc x with e | ⟨c1, c2, ck⟩
      · exact Or.inl e
      · exact Or.inr ⟨_, List.mem_singleton_self _, c1, c2, ck⟩
    · rw [hsf x]
      by_cases ex : o = x
      · subst ex; cases ea : colAsk s.isSoft o ned <;> simp [colReq, ea]
      · simp [colReq, ex]
  by_cases hp : colPut r ned = false
  · rw [if_neg (by simp [hp])] at h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have ha : colAsk s.isSoft o ned = false := by
      cases e : colAsk s.isSoft o ned; · rfl
      exact absurd (colAsk_put (r := r) e) (by simp [hp])
    exact one r k _ s.soft (Or.inl ⟨rfl, rfl, fun e => absurd e (by simp [hp])⟩) rfl (fun _ => Or.inl rfl) rfl rfl
      rfl rfl (fun x => by simp [colOps_nil hp, map_preOps_nil]) (fun x => by simp [ha])
  replace hp : colPut r ned = true := by simpa using hp
  rw [if_pos hp] at h
  obtain ⟨src, s2, h2, h3⟩ := Raw.stateT_bind_some h
  obtain ⟨g2, h2', rfl⟩ := liftS_some h2
  -- the source: `r` at `there`, a fresh proxy elsewhere
  obtain ⟨hi, hS, hre, hc, hb2, hd2, hbo, hid, ht⟩ : ∃ hi,
      ((src = r ∧ hi = k ∧ (colPut r ned = true → o = there)) ∨ (o ≠ there ∧ colPut r ned = true ∧ src = k ∧
        hi = k + 1 ∧ ∃ tag, HoonMap.get s.g.tags o = some tag ∧ HoonMap.get g2.cond k = some (r, tag))) ∧
      g2.re = hi ∧ (∀ x, HoonMap.get g2.cond x = HoonMap.get s.g.cond x ∨ (o ≠ there ∧ colPut r ned = true ∧ x = k)) ∧
      g2.blocks = s.g.blocks ∧ g2.drop = s.g.drop ∧ g2.bo = s.g.bo ∧ g2.id = s.g.id ∧ g2.tags = s.g.tags := by
    by_cases ho : o = there
    · rw [if_pos ho] at h2'
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      exact ⟨k, Or.inl ⟨rfl, rfl, fun _ => ho⟩, rfl, fun _ => Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg ho] at h2'
      obtain ⟨tag, htag, hsk, rfl⟩ := proxy_some (g := ({ s.g with re := k } : Gen Map)) hd h2'
      refine ⟨k + 1, Or.inr ⟨ho, hp, hsk, rfl, tag, htag, by simp [HoonMap.get_put]⟩, rfl, fun x => ?_,
        rfl, rfl, rfl, rfl, rfl⟩
      by_cases e : x = k
      · exact Or.inr ⟨ho, hp, e⟩
      · exact Or.inl (by simp [HoonMap.get_put, e])
  have hd2' : g2.drop = false := hd2.trans hd
  simp only [withSoft] at h3
  by_cases ha : colAsk s.isSoft o ned = true
  · -- the call asks: `[src ned]` in front of `req` of the entry at `o`
    rw [if_pos (show colAsk (GenSf.isSoft ⟨g2, s.soft⟩) o ned = true from ha)] at h3
    simp only [softAsk, hd2', Bool.false_eq_true, if_false] at h3
    obtain ⟨c, hc0, he⟩ := Option.map_eq_some_iff.mp h3
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    exact one src hi g2 _ hS hre hc hd2 hbo hid ht (fun x => by simp [hb2, ha, map_preOps_nil]) (fun x => by
      rw [HoonMap.get_put]
      by_cases ex : x = o
      · subst ex; simp [hc0, ha]
      · simp [ex, Ne.symm ex])
  · -- the call puts its ops in front of the block at `o`
    rw [if_neg (show ¬ colAsk (GenSf.isSoft ⟨g2, s.soft⟩) o ned = true from ha)] at h3
    obtain ⟨g3, h3', rfl⟩ := liftS_some h3
    obtain ⟨b, hb, rfl⟩ := addOps_spec h3' hd2'
    have ha' : colAsk s.isSoft o ned = false := by simpa using ha
    exact one src hi _ s.soft hS hre hc hd2 hbo hid ht
      (fun x => by
        rw [HoonMap.get_put, hb2]
        by_cases ex : x = o
        · subst ex; rw [← hb2]; simp [hb, ha', preOps]
        · simp [ex, Ne.symm ex, ha', map_preOps_nil])
      (fun x => by simp [ha'])

mutual
/-- **The walk of the soft gate** from a state not dropping, as records in the order of `visits`. -/
theorem colWalkLS {r there : Nat} : ∀ (o : Nat) (l : Lazy S) (s s' : GenSf Map),
    walkLazyS (collapseGateS r there) o l s = some ((), s') → s.g.drop = false →
    ∃ vs : List (ColV S), vs.map (fun v => (v.o, v.s)) = visits o l ∧ ColWalkS r there s s' vs
  | o, mk sur fk bd, s, s', h, hd => by
    unfold walkLazyS at h
    obtain ⟨u, s1, h1, hr⟩ := Raw.stateT_bind_some h
    obtain ⟨v, rfl, rfl, W1⟩ := collapseGateS_rec h1 hd
    by_cases hfb : (fk.isEmpty && bd.isEmpty) = true
    · rw [if_pos hfb] at hr
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb
      obtain ⟨rfl, rfl⟩ := hfb
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      exact ⟨[v], by simp [visits, visitsF, visitsB], W1⟩
    · rw [if_neg hfb] at hr
      obtain ⟨u2, s2, h2, h3⟩ := Raw.stateT_bind_some hr
      obtain ⟨vs2, e2, W2⟩ := colWalkFS fk s1 s2 h2 (W1.drop.trans hd)
      obtain ⟨vs3, e3, W3⟩ := colWalkBS bd s2 s' h3 (W2.drop.trans (W1.drop.trans hd))
      exact ⟨v :: (vs2 ++ vs3), by simp [visits, e2, e3], W1.trans (W2.trans W3)⟩

theorem colWalkFS {r there : Nat} : ∀ (fk : List (ForkE S)) (s s' : GenSf Map),
    walkForksS (collapseGateS r there) fk s = some ((), s') → s.g.drop = false →
    ∃ vs : List (ColV S), vs.map (fun v => (v.o, v.s)) = visitsF fk ∧ ColWalkS r there s s' vs
  | [], s, s', h, _ => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ => (map_preOps_nil _).symm,
      fun _ => Or.inl rfl, fun k => by cases HoonMap.get s.soft k <;> rfl⟩⟩
  | ((oy, y), (on, n)) :: rest, s, s', h, hd => by
    unfold walkForksS at h
    obtain ⟨u1, s1, h1, h⟩ := Raw.stateT_bind_some h
    obtain ⟨u2, s2, h2, h3⟩ := Raw.stateT_bind_some h
    obtain ⟨vs1, e1, W1⟩ := colWalkLS oy y s s1 h1 hd
    obtain ⟨vs2, e2, W2⟩ := colWalkLS on n s1 s2 h2 (W1.drop.trans hd)
    obtain ⟨vs3, e3, W3⟩ := colWalkFS rest s2 s' h3 (W2.drop.trans (W1.drop.trans hd))
    exact ⟨vs1 ++ vs2 ++ vs3, by simp [visitsF, e1, e2, e3], (W1.trans W2).trans W3⟩

theorem colWalkBS {r there : Nat} : ∀ (bd : List (Nat × Lazy S)) (s s' : GenSf Map),
    walkBondsS (collapseGateS r there) bd s = some ((), s') → s.g.drop = false →
    ∃ vs : List (ColV S), vs.map (fun v => (v.o, v.s)) = visitsB bd ∧ ColWalkS r there s s' vs
  | [], s, s', h, _ => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ => (map_preOps_nil _).symm,
      fun _ => Or.inl rfl, fun k => by cases HoonMap.get s.soft k <;> rfl⟩⟩
  | (o, l) :: rest, s, s', h, hd => by
    unfold walkBondsS at h
    obtain ⟨u1, s1, h1, h2⟩ := Raw.stateT_bind_some h
    obtain ⟨vs1, e1, W1⟩ := colWalkLS o l s s1 h1 hd
    obtain ⟨vs2, e2, W2⟩ := colWalkBS rest s1 s' h2 (W1.drop.trans hd)
    exact ⟨vs1 ++ vs2, by simp [visitsB, e1, e2], W1.trans W2⟩
end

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

/-- `collapseHead` is `ColHead`. -/
theorem colHead_of {ned : Need} {t r there : Nat} {g gH : Gen Map}
    (h : collapseHead ned t g = some ((r, there), gH)) : ColHead g t ned r there gH := by
  cases ned <;> simp only [collapseHead, bind_apply, re_apply, emit_apply, Option.bind_some, pure_apply,
    Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h <;> exact ⟨rfl, rfl, rfl⟩

/-- **The head's register and block**: the register is one of the need's or fresh; the block is the target
(`%this`, `%none`) or a fresh bomb block at `bo` (`%pair`, `%both`); else only `re` grows. -/
theorem ColHead.spec {g1 : Gen Map} {t : Nat} {ned : Need} {r there : Nat} {gH : Gen Map}
    (h : ColHead g1 t ned r there gH) (hd : g1.drop = false) :
    (NMem ned r ∨ (g1.re ≤ r ∧ r < gH.re)) ∧ g1.re ≤ gH.re ∧ ((there = t ∧ ∃ k1, gH = { g1 with re := k1 }) ∨ (there = g1.bo ∧
      ∃ k1, gH = { g1 with re := k1, bo := g1.bo + 1, blocks := HoonMap.put g1.blocks g1.bo ⟨[], [], Termin.bom Option.none⟩ })) := by
  cases ned with
  | none => obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, Nat.le_succ _, Or.inl ⟨rfl, _, rfl⟩⟩
  | this d => obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨Or.inl rfl, Nat.le_refl _, Or.inl ⟨rfl, _, rfl⟩⟩
  | pair p q =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, Nat.le_succ _, Or.inr ⟨rfl, g1.re + 1, by simp [Gen.emitted, hd]⟩⟩
  | both x p q => obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨Or.inl (Or.inl rfl), Nat.le_refl _, Or.inr ⟨rfl, g1.re, by simp [Gen.emitted, hd]⟩⟩

/-- **The spec of `+collapse-lazy-atom`** on the soft state. -/
theorem collapseLS_spec {nex : NextL S} {s s' : GenSf Map} {a : Option (Nat × Nat)}
    (h : collapseLazyAtomLS nex s = some (a, s')) :
    nex.th.args = [] ∧ ((noneEquivalentL nex.laz = true ∧ a = Option.none ∧ s' = s) ∨
      (noneEquivalentL nex.laz = false ∧ ∃ nedS k r there gH, a = some (r, there) ∧
        sureRequireLook nex.laz.sure s.g = some (nedS, { s.g with re := k }) ∧
        ColHead { s.g with re := k } nex.th.there nedS r there gH ∧
        (gH.drop = true → s' = ⟨gH, s.soft⟩) ∧
        (gH.drop = false → ∃ vs : List (ColV S),
          vs.map (fun v => (v.o, v.s)) = visits there (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond) ∧
          ColWalkS r there ⟨gH, s.soft⟩ s' vs))) := by
  unfold collapseLazyAtomLS at h
  by_cases ea : nex.th.args ≠ []
  · rw [if_pos ea] at h; cases h
  rw [if_neg ea] at h
  refine ⟨by simpa using ea, ?_⟩
  by_cases ne : noneEquivalentL nex.laz = true
  · rw [if_pos ne] at h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨ne, h.1.symm, h.2.symm⟩
  rw [if_neg ne] at h
  obtain ⟨nedS, s1, h1, h⟩ := Raw.stateT_bind_some h
  obtain ⟨g1, h1', rfl⟩ := liftS_some h1
  obtain ⟨k, rfl⟩ := (sureRequireLook_spec h1').gen
  obtain ⟨⟨r, there⟩, s2, hH, h⟩ := Raw.stateT_bind_some h
  obtain ⟨gH, hH', rfl⟩ := liftS_some hH
  obtain ⟨sG, sG', hg, h⟩ := Raw.stateT_bind_some h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  refine Or.inr ⟨by simpa using ne, nedS, k, r, there, gH, ?_, h1', colHead_of hH', fun hd => ?_, fun hd => ?_⟩
  · split at h
    · exact (Prod.mk.inj (Option.some.inj h)).1.symm
    · obtain ⟨u, sW, -, h⟩ := Raw.stateT_bind_some h
      exact (Prod.mk.inj (Option.some.inj h)).1.symm
  · rw [if_pos hd] at h; exact (Prod.mk.inj (Option.some.inj h)).2.symm
  · rw [if_neg (by simp [hd])] at h
    obtain ⟨u, sW, hw, h⟩ := Raw.stateT_bind_some h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact colWalkLS _ _ _ _ hw hd

/-- **The spec of the plain `+collapse-lazy-atom`**: `collapseLS_spec` at the empty soft map, where no
call asks. -/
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
  have hs : collapseLazyAtomLS (Map := Map) ⟨laz, th⟩ ⟨g, HoonMap.empty⟩ = some (a, ⟨g', HoonMap.empty⟩) := by
    rw [collapseLazyAtomLS_lifts HoonMap.empty ⟨laz, th⟩
      (fun r o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g, h]; rfl
  obtain ⟨ea, ⟨ne, ha, e⟩ | ⟨ne, nedS, k, r, there, gH, ha, h1, HH, hD, hW⟩⟩ := collapseLS_spec hs
  · exact ⟨ea, Or.inl ⟨ne, ha, congrArg GenSf.g e⟩⟩
  refine ⟨ea, Or.inr ⟨ne, nedS, k, r, there, gH, ha, h1, HH, fun d => congrArg GenSf.g (hD d), fun d => ?_⟩⟩
  obtain ⟨vs, hv, W⟩ := hW d
  have e : (⟨gH, HoonMap.empty⟩ : GenSf Map).isSoft = fun _ => false := funext fun o => by
    simp [GenSf.isSoft, HoonMap.get_empty]
  exact ⟨vs, hv, ⟨W.drop, W.bo, W.id, W.tags, W.chain, W.vis, fun k => by
    rw [W.blocks k, List.filter_eq_self.mpr fun v _ => by simp [e, colAsk]],
    W.cond⟩⟩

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

/-- A call's ops are among the ops at its block. -/
theorem colOpsAt_of_mem {r : Nat} {p : Pole} : ∀ {vs : List (ColV S)} {v : ColV S}, v ∈ vs →
    p ∈ colOps r v.src v.ned → p ∈ colOpsAt r v.o vs
  | w :: vs, v, hv, hp => by
    simp only [colOpsAt, List.mem_append]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inr (by rw [if_pos rfl]; exact hp)
    · exact Or.inl (colOpsAt_of_mem hv hp)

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

/-- `cond` is kept at the registers a call's `+sure-require-look` took. -/
theorem ColWalk.cond_look (W : ColWalk r there g g' vs) {v : ColV S} (hv : v ∈ vs) {y : Nat} (h1 : v.lo ≤ y)
    (h2 : y < v.mid) : HoonMap.get g'.cond y = HoonMap.get g.cond y := by
  rcases W.cond y with e | ⟨w, hw, h3, h4, rfl⟩
  · exact e
  have := ((W.vis w hw).proxied h3 h4).2.1
  have := W.rng.2 w hw
  have := W.rng.2 v hv
  rcases W.chain.apart (fun u hu => Nat.le_trans (W.rng.2 u hu).2.1 (W.rng.2 u hu).2.2.1) v hv w hw
    with rfl | h | h <;> omega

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

end

end Comp
end SkaModel
end Formalization
