import lemmas.Ska.CompNest

/-!
# One functional spec of `+sect` (track M26)

`+sect` (`sect`, `Ska/CompLazyRun.lean`) is the control-flow split of a `%6`: it emits the two blocks where the
branches begin, and (unless dropping) its threading (`sectThread`) passes the `cond` definitions read past the join
through the join block (the common hop target of the two branch ends, made by `+fork-need`) as new parameters.
It is specified here ONCE, generic in `Map` and `S`, with no family and no premise:

* **`sect_specF`**: the result `(mk bunt [((bo, nex0.laz), (bo + 1, nex1.laz))] [], bo, bo + 1)`, the two jumps
  without arguments, and the state: at `drop` the counters' step only (`sixGenL`); otherwise the two blocks
  `hop nex0.th`, `hop nex1.th` at `bo`, `bo + 1`, tagged with the region `rb` (`sixGenL`, `sixGenL_get`), then the
  threading.
* **`sectThread_spec`**, **`SectThr`**: what the threading reads (the two ends `o0`, `o1` ending in hops `t0`, `t1`
  to one join `t0.there`, the join's block) and what it does, exactly:
  * the list `ths` of the new parameters `(tn, df, yes)` (newest first): `tn` fresh, exactly
    `g.re + ths.length - 1, ..., g.re` (`tns`), `re` up by `ths.length`; the definitions `df` distinct (`dfs`), each
    from a proxy a branch made and reads outside the region (`src`, `SectSrc`), with the branch exact (`yes`);
  * every block as before but the join's parameters `thTns ths ++ par` and the ends' hops to the join with the
    arguments `thX true ths ++ t0.args`, `thX false ths ++ t1.args` (`blocks`, `sectEdit`: exact at every label,
    whatever the aliasing of the three labels);
  * `cond` re-points exactly the threaded proxies (`SectSel`: made by a branch, region without `rid`) to the
    parameter of their definition (`cond`, `done`);
  * `bo`, `id`, `drop`, `tags` kept; and the state as `+re`s, puts on `cond` at threaded keys and three puts of
    blocks that keep the bodies (`chain`), for invariants closed under those steps.
* The vocabulary `SectTh`, `thTns`, `thX`, `SectSel`, `SectSrc` (moved here from `Glue/EntryPoisThread.lean`),
  `get_foldl_del`, `keys_difM_self` (moved here from `Ska/CompSixNextCond.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `~(dif by a) b` -/

theorem get_foldl_del {ν : Type} : ∀ (l : List Nat) (a : Map ν) (k : Nat),
    HoonMap.get (l.foldl HoonMap.del a) k = if k ∈ l then Option.none else HoonMap.get a k
  | [], a, k => by simp
  | x :: l, a, k => by
    rw [List.foldl_cons, get_foldl_del l, HoonMap.get_del]
    by_cases h1 : k ∈ l <;> by_cases h2 : k = x <;> simp [h1, h2]

/-- **`~(dif by c) c` has no keys.** -/
theorem keys_difM_self {ν : Type} (m : Map ν) : HoonMapKeys.keys (difM m m) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  rw [HoonMapKeys.mem_keys, difM, get_foldl_del] at hk
  split at hk
  · simp at hk
  · rename_i h; exact h ((HoonMapKeys.mem_keys m k).mpr hk)

/-- A key of `~(dif by a) b` is a key of `a`, with its value, and no key of `b`. -/
theorem difM_some {ν : Type} {a b : Map ν} {k : Nat} {v : ν} (h : HoonMap.get (difM a b) k = some v) :
    HoonMap.get a k = some v ∧ HoonMap.get b k = Option.none := by
  unfold difM at h
  rw [get_foldl_del] at h
  split at h
  · cases h
  · rename_i hk
    refine ⟨h, ?_⟩
    cases e : HoonMap.get b k with
    | none => rfl
    | some w => exact absurd ((HoonMapKeys.mem_keys b k).mpr (by rw [e]; rfl)) hk

/-- The made maps of the two branches (`made-0`: `cond` minus `cW`, `made-1`: `cW` minus `cB`) have no key in
common. -/
theorem made_uniq {c cB cW : Map (Nat × List Nat)} {y y' : Bool} {k : Nat} {v v' : Nat × List Nat}
    (h : HoonMap.get (bif y then difM c cW else difM cW cB) k = some v)
    (h' : HoonMap.get (bif y' then difM c cW else difM cW cB) k = some v') : y = y' ∧ v = v' := by
  cases y <;> cases y' <;> simp only [cond_true, cond_false] at h h'
  · rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  · have a := (difM_some h).1; rw [(difM_some h').2] at a; cases a
  · have a := (difM_some h').1; rw [(difM_some h).2] at a; cases a
  · rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩

/-! ## The vocabulary -/

/-- One new parameter of the join: `(tn, df, yes)`, the definition `df` it carries from the end of the
branch `yes` (the other end passes `~`). -/
abbrev SectTh := Nat × Nat × Bool

/-- The join's new parameters. -/
def thTns (ths : List SectTh) : List Nat := ths.map (·.1)

/-- The new arguments of the end of the branch `b` (`true`: the yes end): the definition where the parameter
carries one from this end, `~` where from the other. -/
def thX (b : Bool) (ths : List SectTh) : List (Option Nat) :=
  ths.map fun t => if t.2.2 = b then some t.2.1 else Option.none

/-- **The proxies `+sect` threads**: made by a branch (the yes branch: `c` minus `cW`; the no branch: `cW` minus
`cB`), with a region that does not hold `rid`. -/
def SectSel (c : Map (Nat × List Nat)) (rid : Nat) (cB cW : Map (Nat × List Nat)) (k df : Nat) (tag : List Nat) :
    Prop :=
  (HoonMap.get (difM c cW) k = some (df, tag) ∨ HoonMap.get (difM cW cB) k = some (df, tag)) ∧
    tag.any (· == rid) = false

/-- The definition `df` comes from a threaded proxy of the branch `y`. -/
def SectSrc (c : Map (Nat × List Nat)) (rid : Nat) (cB cW : Map (Nat × List Nat)) (y : Bool) (df : Nat) : Prop :=
  ∃ k tag, HoonMap.get (bif y then difM c cW else difM cW cB) k = some (df, tag) ∧ tag.any (· == rid) = false

theorem sectSel_iff {c cB cW : Map (Nat × List Nat)} {rid k df : Nat} {tag : List Nat} :
    SectSel c rid cB cW k df tag ↔
      ∃ y, HoonMap.get (bif y then difM c cW else difM cW cB) k = some (df, tag) ∧ tag.any (· == rid) = false := by
  constructor
  · rintro ⟨e | e, r⟩
    · exact ⟨true, e, r⟩
    · exact ⟨false, e, r⟩
  · rintro ⟨y, e, r⟩
    cases y
    · exact ⟨Or.inr e, r⟩
    · exact ⟨Or.inl e, r⟩

theorem sectSel_of_src {c : Map (Nat × List Nat)} {rid : Nat} {cB cW : Map (Nat × List Nat)} {y : Bool} {df : Nat}
    (h : SectSrc c rid cB cW y df) : ∃ k tag, SectSel c rid cB cW k df tag := by
  obtain ⟨k, tag, e, hr⟩ := h
  exact ⟨k, tag, sectSel_iff.2 ⟨y, e, hr⟩⟩

/-- With `cond` unchanged by the branches, nothing is threaded. -/
theorem not_sectSel_self {c : Map (Nat × List Nat)} {rid k df : Nat} {tag : List Nat} :
    ¬ SectSel c rid c c k df tag := fun s => by
  rcases s.1 with e | e <;> cases (difM_some e).1.symm.trans (difM_some e).2

/-- The edit of the block at `k` by the threading: the join `jn` gets the parameters `T` in front, the ends
`o0`, `o1` hop by `j0`, `j1` (the no end's last, as the code writes it). -/
def sectEdit (jn o0 o1 : Nat) (T : List Nat) (j0 j1 : Jmp) (k : Nat) (b : Blob) : Blob :=
  ⟨(if k = jn then T else []) ++ b.par, b.body,
    if k = o1 then Termin.hop j1 else if k = o0 then Termin.hop j0 else b.fin⟩

/-- Puts in order. -/
def putAll {ν : Type} (m : Map ν) (L : List (Nat × ν)) : Map ν := L.foldl (fun m p => HoonMap.put m p.1 p.2) m

theorem putAll_snoc {ν : Type} (m : Map ν) (L : List (Nat × ν)) (p : Nat × ν) :
    putAll m (L ++ [p]) = HoonMap.put (putAll m L) p.1 p.2 := by
  simp [putAll, List.foldl_append]

theorem get_putAll {ν : Type} : ∀ (L : List (Nat × ν)) (m : Map ν) (k : Nat),
    HoonMap.get (putAll m L) k = HoonMap.get m k ∨ ∃ p ∈ L, p.1 = k ∧ HoonMap.get (putAll m L) k = some p.2
  | [], m, k => Or.inl rfl
  | p :: L, m, k => by
    have e : putAll m (p :: L) = putAll (HoonMap.put m p.1 p.2) L := rfl
    rw [e]
    rcases get_putAll L (HoonMap.put m p.1 p.2) k with h | ⟨q, hq, h1, h2⟩
    · by_cases hk : k = p.1
      · exact Or.inr ⟨p, List.mem_cons_self, hk.symm, by rw [h, HoonMap.get_put, if_pos hk]⟩
      · exact Or.inl (by rw [h, HoonMap.get_put, if_neg hk])
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

/-! ## The spec of the threading -/

/-- **What `+sect`'s threading did**, from `g` to `g'`, exactly.  It reads the ends `o0`, `o1` (blocks `b0`, `b1`
ending in the hops `t0`, `t1` to one join `t0.there`) and the join's block `bt`; `ths` are the new parameters
(newest first). -/
structure SectThr (g g' : Gen Map) (rid o0 o1 : Nat) (cB cW : Map (Nat × List Nat)) (b0 b1 bt : Blob)
    (t0 t1 : Jmp) (ths : List SectTh) : Prop where
  hb0 : HoonMap.get g.blocks o0 = some b0
  hf0 : b0.fin = Termin.hop t0
  hb1 : HoonMap.get g.blocks o1 = some b1
  hf1 : b1.fin = Termin.hop t1
  there : t1.there = t0.there
  hbt : HoonMap.get g.blocks t0.there = some bt
  /-- Every block, exactly. -/
  blocks : ∀ k, HoonMap.get g'.blocks k = (HoonMap.get g.blocks k).map
    (sectEdit t0.there o0 o1 (thTns ths) ⟨thX true ths ++ t0.args, t0.there⟩ ⟨thX false ths ++ t1.args, t0.there⟩ k)
  re : g'.re = g.re + ths.length
  /-- The new parameters are the fresh registers, newest first. -/
  tns : thTns ths = (List.range ths.length).reverse.map (g.re + ·)
  dfs : (ths.map (·.2.1)).Nodup
  src : ∀ t ∈ ths, SectSrc g.cond rid cB cW t.2.2 t.2.1
  yes : ∀ t ∈ ths, SectSrc g.cond rid cB cW true t.2.1 → t.2.2 = true
  /-- `cond` re-points only threaded proxies, to their parameters ... -/
  cond : ∀ k, HoonMap.get g'.cond k = HoonMap.get g.cond k ∨
    ∃ tag, ∃ t ∈ ths, SectSel g.cond rid cB cW k t.2.1 tag ∧ HoonMap.get g'.cond k = some (t.1, tag)
  /-- ... and every one of them. -/
  done : ∀ k df tag, SectSel g.cond rid cB cW k df tag →
    ∃ t ∈ ths, t.2.1 = df ∧ HoonMap.get g'.cond k = some (t.1, tag)
  bo : g'.bo = g.bo
  id : g'.id = g.id
  drop : g'.drop = g.drop
  tags : g'.tags = g.tags
  /-- The state as steps: `+re`s, puts on `cond` at threaded keys, the three puts of blocks exactly (the join
  with the new parameters, then each end with its new hop; an end that is the join keeps them). -/
  chain : ∃ (Lc : List (Nat × (Nat × List Nat))) (c c0 c1 : Blob),
    g' = { g with
      re := g.re + ths.length
      cond := putAll g.cond Lc
      blocks := HoonMap.put (HoonMap.put (HoonMap.put g.blocks t0.there c) o0 c0) o1 c1 } ∧
    (∀ p ∈ Lc, ∃ df tag, SectSel g.cond rid cB cW p.1 df tag) ∧
    c = ⟨thTns ths ++ bt.par, bt.body, bt.fin⟩ ∧
    c0 = ⟨(if o0 = t0.there then thTns ths else []) ++ b0.par, b0.body,
      Termin.hop ⟨thX true ths ++ t0.args, t0.there⟩⟩ ∧
    c1 = ⟨(if o1 = t0.there then thTns ths else []) ++ b1.par, b1.body,
      Termin.hop ⟨thX false ths ++ t1.args, t0.there⟩⟩

/-! ## The `rep`s -/

/-- The invariant of the two `rep`s of `sectStep` from the state `g0`: the accumulator holds `ths` (newest first)
and the join's parameters `par0`, the ends' arguments `a0`, `a1`; the state is `g0` with `re` up by `ths.length`
and the puts `Lc` on `cond`, each a threaded proxy re-pointed to its parameter; every made key of `Done` (of the
branch `y`) that is threaded is re-pointed. -/
structure SectRep (g0 : Gen Map) (rid : Nat) (cB cW : Map (Nat × List Nat)) (par0 : List Nat)
    (a0 a1 : List (Option Nat)) (Done : Bool → Nat → Prop) (acc : SectAcc Map) (g : Gen Map)
    (ths : List SectTh) (Lc : List (Nat × (Nat × List Nat))) : Prop where
  eq : g = { g0 with re := g0.re + ths.length, cond := putAll g0.cond Lc }
  par : acc.2.2.2 = thTns ths ++ par0
  x0 : acc.2.1 = thX true ths ++ a0
  x1 : acc.2.2.1 = thX false ths ++ a1
  tns : thTns ths = (List.range ths.length).reverse.map (g0.re + ·)
  map : ∀ df tn, HoonMap.get acc.1 df = some tn ↔ ∃ y, (tn, df, y) ∈ ths
  dfs : (ths.map (·.2.1)).Nodup
  src : ∀ t ∈ ths, SectSrc g0.cond rid cB cW t.2.2 t.2.1
  yes : ∀ t ∈ ths, SectSrc g0.cond rid cB cW true t.2.1 → t.2.2 = true
  lc : ∀ p ∈ Lc, ∃ t ∈ ths, SectSel g0.cond rid cB cW p.1 t.2.1 p.2.2 ∧ p.2.1 = t.1
  done : ∀ y k df tag, Done y k → HoonMap.get (bif y then difM g0.cond cW else difM cW cB) k = some (df, tag) →
    tag.any (· == rid) = false → ∃ t ∈ ths, t.2.1 = df ∧ HoonMap.get (putAll g0.cond Lc) k = some (t.1, tag)

/-- A re-pointing at the key `k` made by the branch `yes`, to the parameter `tn` of the definition `df`. -/
theorem sectRep_put {g0 : Gen Map} {rid : Nat} {cB cW : Map (Nat × List Nat)} {Done : Bool → Nat → Prop}
    {ths : List SectTh} {Lc : List (Nat × (Nat × List Nat))} {yes : Bool} {k df tn : Nat} {tag : List Nat}
    (hk : HoonMap.get (bif yes then difM g0.cond cW else difM cW cB) k = some (df, tag))
    (hrid : tag.any (· == rid) = false) {ths' : List SectTh} (hsub : ∀ t ∈ ths, t ∈ ths') {y0 : Bool}
    (ht : (tn, df, y0) ∈ ths')
    (hlc : ∀ p ∈ Lc, ∃ t ∈ ths, SectSel g0.cond rid cB cW p.1 t.2.1 p.2.2 ∧ p.2.1 = t.1)
    (hdone : ∀ y k df tag, Done y k → HoonMap.get (bif y then difM g0.cond cW else difM cW cB) k = some (df, tag) →
      tag.any (· == rid) = false → ∃ t ∈ ths, t.2.1 = df ∧ HoonMap.get (putAll g0.cond Lc) k = some (t.1, tag)) :
    (∀ p ∈ Lc ++ [(k, (tn, tag))], ∃ t ∈ ths', SectSel g0.cond rid cB cW p.1 t.2.1 p.2.2 ∧ p.2.1 = t.1) ∧
    ∀ y k' df' tag', (Done y k' ∨ (y = yes ∧ k' = k)) →
      HoonMap.get (bif y then difM g0.cond cW else difM cW cB) k' = some (df', tag') →
      tag'.any (· == rid) = false →
      ∃ t ∈ ths', t.2.1 = df' ∧ HoonMap.get (putAll g0.cond (Lc ++ [(k, (tn, tag))])) k' = some (t.1, tag') := by
  refine ⟨fun p hp => ?_, fun y k' df' tag' hd e r => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht', s, e⟩ := hlc p hp
      exact ⟨t, hsub t ht', s, e⟩
    · rw [List.mem_singleton] at hp
      subst hp
      exact ⟨(tn, df, y0), ht, sectSel_iff.mpr ⟨yes, hk, hrid⟩, rfl⟩
  · rw [putAll_snoc, HoonMap.get_put]
    split
    · rename_i hkk
      subst hkk
      obtain ⟨-, e'⟩ := made_uniq hk e
      cases e'
      exact ⟨(tn, df, y0), ht, rfl, rfl⟩
    · rename_i hkk
      have hd' : Done y k' := hd.elim id fun h => absurd h.2 hkk
      obtain ⟨t, ht', e1, e2⟩ := hdone y k' df' tag' hd' e r
      exact ⟨t, hsub t ht', e1, e2⟩

/-- **One step of a `rep` of `+sect`** over the proxies the branch `yes` made. -/
theorem sectRep_step {g0 : Gen Map} {rid : Nat} {cB cW : Map (Nat × List Nat)} {par0 : List Nat}
    {a0 a1 : List (Option Nat)} {Done : Bool → Nat → Prop} {acc acc' : SectAcc Map} {g g' : Gen Map}
    {ths : List SectTh} {Lc : List (Nat × (Nat × List Nat))} {yes : Bool} {k : Nat}
    (hI : SectRep g0 rid cB cW par0 a0 a1 Done acc g ths Lc)
    (hy : yes = false → ∀ df, SectSrc g0.cond rid cB cW true df → ∃ t ∈ ths, t.2.1 = df)
    (h : sectStep rid yes (bif yes then difM g0.cond cW else difM cW cB) acc k g = some (acc', g')) :
    ∃ ths' Lc', SectRep g0 rid cB cW par0 a0 a1 (fun y k' => Done y k' ∨ (y = yes ∧ k' = k)) acc' g' ths' Lc' ∧
      ∀ t ∈ ths, t ∈ ths' := by
  -- a step that re-points nothing: no threaded key `k` of the branch `yes`
  have skip : (∀ df tag, HoonMap.get (bif yes then difM g0.cond cW else difM cW cB) k = some (df, tag) →
      tag.any (· == rid) = false → False) →
      SectRep g0 rid cB cW par0 a0 a1 (fun y k' => Done y k' ∨ (y = yes ∧ k' = k)) acc g ths Lc :=
    fun hn => { hI with
      done := fun y k' df tag hd e r => hd.elim (fun hd => hI.done y k' df tag hd e r) fun ⟨h1, h2⟩ => by
        subst h1 h2; exact (hn df tag e r).elim }
  have e0 := hI.eq
  unfold sectStep at h
  split at h
  · rename_i hk
    cases h
    exact ⟨ths, Lc, skip (fun df tag e _ => by rw [hk] at e; cases e), fun t ht => ht⟩
  · rename_i df tag hk
    split at h
    · rename_i hrid
      cases h
      refine ⟨ths, Lc, skip fun df' tag' e r => ?_, fun t ht => ht⟩
      rw [hk] at e
      cases e
      rw [r] at hrid
      exact absurd hrid (by decide)
    · rename_i hrid
      have hrid' : tag.any (· == rid) = false := Bool.eq_false_iff.mpr hrid
      split at h
      · -- the definition has its parameter already
        rename_i tn htn
        cases h
        obtain ⟨y0, hy0⟩ := (hI.map df tn).mp htn
        obtain ⟨P1, P2⟩ := sectRep_put hk hrid' (fun t ht => ht) hy0 hI.lc hI.done
        refine ⟨ths, Lc ++ [(k, (tn, tag))], { hI with eq := ?_, lc := P1, done := P2 }, fun t ht => ht⟩
        subst e0
        rw [putAll_snoc]
      · -- a new parameter `re`
        rename_i hn
        cases h
        have hnd : df ∉ ths.map (·.2.1) := fun hm => by
          obtain ⟨u, hu, e⟩ := List.mem_map.mp hm
          have := (hI.map df u.1).mpr ⟨u.2.2, by rw [← e]; exact hu⟩
          rw [hn] at this; cases this
        have hmem : (g.re, df, yes) ∈ (g.re, df, yes) :: ths := List.mem_cons_self
        have hsub : ∀ t ∈ ths, t ∈ (g.re, df, yes) :: ths := fun t ht => List.mem_cons_of_mem _ ht
        obtain ⟨P1, P2⟩ := sectRep_put hk hrid' hsub hmem hI.lc hI.done
        have hre : g.re = g0.re + ths.length := by rw [e0]
        refine ⟨(g.re, df, yes) :: ths, Lc ++ [(k, (g.re, tag))], ?_, hsub⟩
        have Eq : { { g with re := g.re + 1 } with cond := HoonMap.put g.cond k (g.re, tag) } =
            { g0 with
              re := g0.re + ((g.re, df, yes) :: ths).length
              cond := putAll g0.cond (Lc ++ [(k, (g.re, tag))]) } := by
          rw [putAll_snoc]
          subst e0
          simp only [List.length_cons, Nat.add_assoc]
        have Tns : thTns ((g.re, df, yes) :: ths) =
            (List.range ((g.re, df, yes) :: ths).length).reverse.map (g0.re + ·) := by
          show g.re :: thTns ths = _
          rw [hI.tns, hre, List.length_cons, List.range_succ, List.reverse_append]
          rfl
        have Map' : ∀ df' tn, HoonMap.get (HoonMap.put acc.1 df g.re) df' = some tn ↔
            ∃ y, (tn, df', y) ∈ (g.re, df, yes) :: ths := by
          intro df' tn
          simp only [HoonMap.get_put, List.mem_cons, Prod.mk.injEq]
          split
          · rename_i e; subst e
            constructor
            · intro e; cases e; exact ⟨_, Or.inl ⟨rfl, rfl, rfl⟩⟩
            · rintro ⟨y, ⟨rfl, -, -⟩ | hy'⟩
              · rfl
              · exact absurd (List.mem_map.mpr ⟨_, hy', rfl⟩) hnd
          · rename_i hne
            rw [hI.map df' tn]
            constructor
            · rintro ⟨y, hy'⟩; exact ⟨y, Or.inr hy'⟩
            · rintro ⟨y, ⟨-, rfl, -⟩ | hy'⟩
              · exact absurd rfl hne
              · exact ⟨y, hy'⟩
        have Dfs : (((g.re, df, yes) :: ths).map (·.2.1)).Nodup := List.nodup_cons.mpr ⟨hnd, hI.dfs⟩
        have Src : ∀ t ∈ (g.re, df, yes) :: ths, SectSrc g0.cond rid cB cW t.2.2 t.2.1 := fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨k, tag, hk, hrid'⟩
          · exact hI.src t ht
        have Yes : ∀ t ∈ (g.re, df, yes) :: ths, SectSrc g0.cond rid cB cW true t.2.1 → t.2.2 = true :=
          fun t ht hs => by
            rcases List.mem_cons.mp ht with rfl | ht
            · cases yes
              · obtain ⟨u, hu, e⟩ := hy rfl _ hs
                exact absurd (List.mem_map.mpr ⟨u, hu, e⟩) hnd
              · rfl
            · exact hI.yes t ht hs
        cases yes
        all_goals exact {
          eq := Eq
          par := by simp [hI.par, thTns]
          x0 := by simp [hI.x0, thX]
          x1 := by simp [hI.x1, thX]
          tns := Tns
          map := Map'
          dfs := Dfs
          src := Src
          yes := Yes
          lc := P1
          done := P2 }

/-- **A `rep` of `+sect`** over the keys `ks`. -/
theorem sectRep_fold {g0 : Gen Map} {rid : Nat} {cB cW : Map (Nat × List Nat)} {par0 : List Nat}
    {a0 a1 : List (Option Nat)} {yes : Bool} :
    ∀ (ks : List Nat) {Done : Bool → Nat → Prop} {acc acc' : SectAcc Map} {g g' : Gen Map} {ths : List SectTh}
      {Lc : List (Nat × (Nat × List Nat))},
    SectRep g0 rid cB cW par0 a0 a1 Done acc g ths Lc →
    (yes = false → ∀ df, SectSrc g0.cond rid cB cW true df → ∃ t ∈ ths, t.2.1 = df) →
    (ks.foldlM (sectStep rid yes (bif yes then difM g0.cond cW else difM cW cB)) acc : CM Map (SectAcc Map)) g =
      some (acc', g') →
    ∃ ths' Lc', SectRep g0 rid cB cW par0 a0 a1 (fun y k => Done y k ∨ (y = yes ∧ k ∈ ks)) acc' g' ths' Lc' ∧
      ∀ t ∈ ths, t ∈ ths'
  | [], Done, acc, acc', g, g', ths, Lc, hI, hy, h => by
    simp only [List.foldlM_nil, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ths, Lc, { hI with
      done := fun y k df tag hd => hI.done y k df tag (hd.elim id fun h => absurd h.2 List.not_mem_nil) },
      fun t ht => ht⟩
  | k :: ks, Done, acc, acc', g, g', ths, Lc, hI, hy, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨a1', g1, e1, e2⟩ := bind_some h
    obtain ⟨ths1, Lc1, h1, s1⟩ := sectRep_step hI hy e1
    obtain ⟨ths2, Lc2, h2, s2⟩ := sectRep_fold ks h1
      (fun hyf df hs => by obtain ⟨t, ht, e⟩ := hy hyf df hs; exact ⟨t, s1 t ht, e⟩) e2
    refine ⟨ths2, Lc2, { h2 with done := fun y k' df tag hd => h2.done y k' df tag (by
      rcases hd with hd | ⟨rfl, hk⟩
      · exact Or.inl (Or.inl hd)
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, hk⟩) }, fun t ht => s2 t (s1 t ht)⟩

/-! ## The threading -/

theorem jabBlock_eq {o : Nat} {f : Blob → Option Blob} {g g' : Gen Map} {u : Unit}
    (h : (jabBlock o f : CM Map Unit) g = some (u, g')) :
    ∃ b b', HoonMap.get g.blocks o = some b ∧ f b = some b' ∧ g' = { g with blocks := HoonMap.put g.blocks o b' } := by
  unfold jabBlock at h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', hb', h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨b, b', hb, hb', rfl⟩

theorem lensHop_eq {args : List (Option Nat)} {b b' : Blob} (h : lensHop args b = some b') :
    ∃ t, b.fin = Termin.hop t ∧ b' = ⟨b.par, b.body, Termin.hop ⟨args, t.there⟩⟩ := by
  unfold lensHop at h
  split at h
  · rename_i t ht
    cases h
    exact ⟨t, ht, rfl⟩
  · cases h

/-- **The spec of `+sect`'s threading.** -/
theorem sectThread_spec {rid o0 o1 : Nat} {cB cW : Map (Nat × List Nat)} {g g' : Gen Map} {u : Unit}
    (h : sectThread rid o0 o1 cB cW g = some (u, g')) :
    ∃ b0 b1 bt t0 t1 ths, SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths := by
  unfold sectThread at h
  obtain ⟨b0, hb0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b1, hb1, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  rotate_left
  · cases h
  rename_i t0 t1 hf0 hf1
  split at h
  · cases h
  rename_i hne
  have htt : t1.there = t0.there := (Classical.not_not.mp hne).symm
  obtain ⟨bt, hbt, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨acc1, g1, e1, h⟩ := bind_some h
  obtain ⟨acc2, g2, e2, h⟩ := bind_some h
  have I0 : SectRep g rid cB cW bt.par t0.args t1.args (fun _ _ => False)
      ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc Map) g [] [] :=
    { eq := rfl, par := rfl, x0 := rfl, x1 := rfl, tns := rfl, map := fun df tn => by simp [HoonMap.get_empty],
      dfs := List.nodup_nil, src := fun _ h => absurd h List.not_mem_nil,
      yes := fun _ h => absurd h List.not_mem_nil, lc := fun _ h => absurd h List.not_mem_nil,
      done := fun _ _ _ _ h => h.elim }
  obtain ⟨ths1, Lc1, I1, -⟩ := sectRep_fold (yes := true) _ I0 (fun h => by cases h) e1
  obtain ⟨ths, Lc, I2, -⟩ := sectRep_fold (yes := false) _ I1 (fun _ df hs => by
    obtain ⟨k, tag, e, r⟩ := hs
    obtain ⟨t, ht, e', -⟩ := I1.done true k df tag
      (Or.inr ⟨rfl, (HoonMapKeys.mem_keys _ k).mpr (by simp only [cond_true] at e; rw [e]; rfl)⟩) e r
    exact ⟨t, ht, e'⟩) e2
  have E2 := I2.eq
  subst E2
  obtain ⟨⟨⟩, g3, e3, h⟩ := bind_some h
  obtain ⟨⟨⟩, g4, e4, e5⟩ := bind_some h
  obtain ⟨c', c, hc', hc, rfl⟩ := jabBlock_eq e3
  simp only [hbt, Option.some.injEq] at hc' hc
  subst hc' hc
  obtain ⟨d0, c0, hd0, hc0, rfl⟩ := jabBlock_eq e4
  obtain ⟨d1, c1, hd1, hc1, rfl⟩ := jabBlock_eq e5
  obtain ⟨s0, hs0, rfl⟩ := lensHop_eq hc0
  obtain ⟨s1, hs1, rfl⟩ := lensHop_eq hc1
  rw [I2.par] at hd0 hd1 ⊢
  rw [I2.x0] at hd1 ⊢
  rw [I2.x1]
  dsimp only at hd0 hd1 ⊢
  -- the two reads after the first puts
  have D0 : d0.par = (if o0 = t0.there then thTns ths else []) ++ b0.par ∧ d0.body = b0.body ∧
      s0.there = t0.there := by
    rw [HoonMap.get_put] at hd0
    split at hd0
    · rename_i e
      rw [← e, hb0] at hbt
      cases hbt
      cases hd0
      rw [hf0] at hs0
      cases hs0
      exact ⟨by rw [if_pos e], rfl, rfl⟩
    · rename_i e
      rw [hb0] at hd0
      cases hd0
      rw [hf0] at hs0
      cases hs0
      exact ⟨by rw [if_neg e]; rfl, rfl, rfl⟩
  have D1 : d1.par = (if o1 = t0.there then thTns ths else []) ++ b1.par ∧ d1.body = b1.body ∧
      s1.there = t0.there := by
    rw [HoonMap.get_put, HoonMap.get_put] at hd1
    split at hd1
    · rename_i e
      subst e
      rw [hb0] at hb1
      cases hb1
      cases hd1
      simp only [Termin.hop.injEq] at hs1
      subst hs1
      exact ⟨D0.1, D0.2.1, D0.2.2⟩
    · split at hd1
      · rename_i e1 e
        rw [← e, hb1] at hbt
        cases hbt
        cases hd1
        rw [hf1] at hs1
        cases hs1
        exact ⟨by rw [if_pos e], rfl, htt⟩
      · rename_i e1 e
        rw [hb1] at hd1
        cases hd1
        rw [hf1] at hs1
        cases hs1
        exact ⟨by rw [if_neg e]; rfl, rfl, htt⟩
  refine ⟨b0, b1, bt, t0, t1, ths, {
    hb0 := hb0, hf0 := hf0, hb1 := hb1, hf1 := hf1, there := htt, hbt := hbt
    blocks := fun k => ?_
    re := rfl, tns := I2.tns, dfs := I2.dfs, src := I2.src, yes := I2.yes
    cond := fun k => ?_
    done := fun k df tag hs => ?_
    bo := rfl, id := rfl, drop := rfl, tags := rfl
    chain := ⟨Lc, _, _, _, rfl, fun p hp => ?_, rfl, by rw [D0.1, D0.2.1, D0.2.2], by rw [D1.1, D1.2.1, D1.2.2]⟩ }⟩
  · simp only [HoonMap.get_put]
    split
    · rename_i e1
      subst e1
      rw [hb1]
      simp only [Option.map_some, sectEdit, if_true, Option.some.injEq]
      rw [D1.1, D1.2.1, D1.2.2]
    · rename_i n1
      split
      · rename_i e0
        subst e0
        rw [hb0]
        simp only [Option.map_some, sectEdit, if_neg n1, if_true, Option.some.injEq]
        rw [D0.1, D0.2.1, D0.2.2]
      · rename_i n0
        split
        · rename_i et
          subst et
          rw [hbt]
          simp only [Option.map_some, sectEdit, if_neg n1, if_neg n0, if_true]
        · rename_i nt
          cases HoonMap.get g.blocks k with
          | none => rfl
          | some b => simp only [Option.map_some, sectEdit, if_neg n1, if_neg n0, if_neg nt, List.nil_append]
  · dsimp only
    rcases get_putAll Lc g.cond k with e | ⟨p, hp, hk, e⟩
    · exact Or.inl e
    · obtain ⟨t, ht, s, ep⟩ := I2.lc p hp
      rw [hk] at s
      refine Or.inr ⟨p.2.2, t, ht, s, ?_⟩
      rw [e, ← ep]
  · obtain ⟨y, e, r⟩ := sectSel_iff.mp hs
    have hd : (False ∨ (y = true ∧ k ∈ HoonMapKeys.keys (difM g.cond cW))) ∨
        (y = false ∧ k ∈ HoonMapKeys.keys (difM cW cB)) := by
      cases y
      · exact Or.inr ⟨rfl, (HoonMapKeys.mem_keys _ k).mpr (by simp only [cond_false] at e; rw [e]; rfl)⟩
      · exact Or.inl (Or.inr ⟨rfl, (HoonMapKeys.mem_keys _ k).mpr (by simp only [cond_true] at e; rw [e]; rfl)⟩)
    exact I2.done y k df tag hd e r
  · obtain ⟨t, -, s, -⟩ := I2.lc p hp
    exact ⟨_, _, s⟩

/-! ## The threading returns -/

theorem sectFold_some (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) : ∀ (ks : List Nat) (acc : SectAcc Map)
    (g : Gen Map), ∃ acc' g', (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') ∧
      g'.blocks = g.blocks
  | [], acc, g => ⟨acc, g, rfl, rfl⟩
  | k :: ks, acc, g => by
    obtain ⟨a1, g1, e1, b1⟩ : ∃ a1 g1, sectStep rid yes made acc k g = some (a1, g1) ∧ g1.blocks = g.blocks := by
      unfold sectStep
      split
      · exact ⟨_, _, rfl, rfl⟩
      · split
        · exact ⟨_, _, rfl, rfl⟩
        · split <;> exact ⟨_, _, rfl, rfl⟩
    obtain ⟨a2, g2, e2, b2⟩ := sectFold_some rid yes made ks a1 g1
    exact ⟨a2, g2, by rw [List.foldlM_cons, bind_apply, e1]; exact e2, b2.trans b1⟩

theorem jabBlock_of {o : Nat} {f : Blob → Option Blob} {g : Gen Map} {b b' : Blob}
    (e : HoonMap.get g.blocks o = some b) (ef : f b = some b') :
    (jabBlock o f : CM Map Unit) g = some ((), { g with blocks := HoonMap.put g.blocks o b' }) := by
  simp [jabBlock, e, ef]

/-- **`+sect`'s threading returns** when both ends hop to one join that has a block, and its spec holds at
those reads. -/
theorem sectThread_total {rid o0 o1 : Nat} {cB cW : Map (Nat × List Nat)} {g : Gen Map} {b0 b1 bt : Blob}
    {t0 t1 : Jmp} (hb0 : HoonMap.get g.blocks o0 = some b0) (hf0 : b0.fin = Termin.hop t0)
    (hb1 : HoonMap.get g.blocks o1 = some b1) (hf1 : b1.fin = Termin.hop t1) (there : t1.there = t0.there)
    (hbt : HoonMap.get g.blocks t0.there = some bt) :
    ∃ g' ths, sectThread rid o0 o1 cB cW g = some ((), g') ∧ SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths := by
  obtain ⟨a1, g1, e1, k1⟩ := sectFold_some rid true (difM g.cond cW) (HoonMapKeys.keys (difM g.cond cW))
    ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc Map) g
  obtain ⟨a2, g2, e2, k2⟩ := sectFold_some rid false (difM cW cB) (HoonMapKeys.keys (difM cW cB)) a1 g1
  -- a put keeps a hopping block at `o` when what it puts at `o` hops
  have hop : ∀ {m : Map Blob} {k o : Nat} {c : Blob}, (∃ b s, HoonMap.get m o = some b ∧ b.fin = Termin.hop s) →
      (k = o → ∃ s, c.fin = Termin.hop s) → ∃ b s, HoonMap.get (HoonMap.put m k c) o = some b ∧ b.fin = Termin.hop s :=
    fun {m k o c} h hc => by
      rw [HoonMap.get_put]
      split
      · rename_i e; obtain ⟨s, hs⟩ := hc e.symm; exact ⟨c, s, rfl, hs⟩
      · exact h
  have J1 := jabBlock_of (f := fun b => some { b with par := a2.2.2.2 }) (show HoonMap.get g2.blocks t0.there = _ by
    rw [k2, k1]; exact hbt) rfl
  obtain ⟨d0, s0, hd0, hs0⟩ := hop (m := g2.blocks) (k := t0.there) (o := o0)
    (c := { bt with par := a2.2.2.2 }) ⟨b0, t0, by rw [k2, k1]; exact hb0, hf0⟩
    fun e => ⟨t0, by rw [e, hb0] at hbt; cases hbt; exact hf0⟩
  have J2 := jabBlock_of (g := { g2 with blocks := HoonMap.put g2.blocks t0.there { bt with par := a2.2.2.2 } })
    (f := lensHop a2.2.1) (b' := { d0 with fin := Termin.hop { s0 with args := a2.2.1 } }) hd0
    (by unfold lensHop; rw [hs0])
  obtain ⟨d1, s1, hd1, hs1⟩ := hop (o := o1) (k := o0) (c := { d0 with fin := Termin.hop { s0 with args := a2.2.1 } })
    (hop (m := g2.blocks) (k := t0.there) (o := o1) (c := { bt with par := a2.2.2.2 })
      ⟨b1, t1, by rw [k2, k1]; exact hb1, hf1⟩
      fun e => ⟨t1, by rw [e, hb1] at hbt; cases hbt; exact hf1⟩) fun _ => ⟨_, rfl⟩
  have J3 := jabBlock_of (g := { { g2 with blocks := HoonMap.put g2.blocks t0.there { bt with par := a2.2.2.2 } } with
      blocks := HoonMap.put (HoonMap.put g2.blocks t0.there { bt with par := a2.2.2.2 }) o0
        { d0 with fin := Termin.hop { s0 with args := a2.2.1 } } })
    (f := lensHop a2.2.2.1) (b' := { d1 with fin := Termin.hop { s1 with args := a2.2.2.1 } }) hd1
    (by unfold lensHop; rw [hs1])
  obtain ⟨g', E⟩ : ∃ g', sectThread rid o0 o1 cB cW g = some ((), g') := ⟨_, by
    unfold sectThread
    simp only [hb0, hb1, Option.bind_some, hf0, hf1, there, ne_eq, not_true_eq_false, if_false, hbt]
    rw [bind_apply, e1, Option.bind_some, bind_apply, e2, Option.bind_some, bind_apply, J1, Option.bind_some,
      bind_apply, J2, Option.bind_some, J3]⟩
  obtain ⟨b0', b1', bt', t0', t1', ths, d⟩ := sectThread_spec E
  obtain rfl : b0' = b0 := Option.some.inj (d.hb0.symm.trans hb0)
  obtain rfl : t0' = t0 := Termin.hop.inj (d.hf0.symm.trans hf0)
  obtain rfl : b1' = b1 := Option.some.inj (d.hb1.symm.trans hb1)
  obtain rfl : t1' = t1 := Termin.hop.inj (d.hf1.symm.trans hf1)
  obtain rfl : bt' = bt := Option.some.inj (d.hbt.symm.trans hbt)
  exact ⟨_, ths, E, d⟩

/-! ## `+sect` -/

theorem sixGenL_get {g : Gen Map} (th0 th1 : Jmp) (rb : List Nat) (hd : g.drop = false) (k : Nat) :
    HoonMap.get (sixGenL g th0 th1 rb).blocks k =
      if k = g.bo + 1 then some ⟨[], [], Termin.hop th1⟩ else if k = g.bo then some ⟨[], [], Termin.hop th0⟩
      else HoonMap.get g.blocks k := by
  simp [sixGenL, Gen.emitted, hd, HoonMap.get_put]

theorem sixGenL_tags {g : Gen Map} (th0 th1 : Jmp) (rb : List Nat) (hd : g.drop = false) :
    (sixGenL g th0 th1 rb).tags = HoonMap.put (HoonMap.put g.tags g.bo rb) (g.bo + 1) rb := by
  simp [sixGenL, Gen.tagged, Gen.emitted, hd]

@[simp] theorem sixGenL_id (g : Gen Map) th0 th1 rb : (sixGenL g th0 th1 rb).id = g.id := by
  simp [sixGenL, Gen.tagged, Gen.emitted]; split <;> rfl

theorem sixGenL_dropT {g : Gen Map} (th0 th1 : Jmp) (rb : List Nat) (hd : g.drop = true) :
    sixGenL g th0 th1 rb = { g with bo := g.bo + 2 } := by
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  simp only at hd
  subst hd
  rfl

/-- **The spec of `+sect`**: two hops at `bo`, `bo + 1` tagged `rb`, then (unless `drop`) the threading, whose
spec is `sectThread_spec`. -/
theorem sect_specF {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cB cW : Map (Nat × List Nat)}
    {g g' : Gen Map} {x : Lazy S × Nat × Nat} (h : sect nex0 nex1 o0 o1 rb cB cW g = some (x, g')) :
    ∃ rid rest, rb = rid :: rest ∧
      x = (mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [], g.bo, g.bo + 1) ∧
      nex0.th.args = [] ∧ nex1.th.args = [] ∧
      (g.drop = true → g' = sixGenL g nex0.th nex1.th rb) ∧
      (g.drop = false → sectThread rid o0 o1 cB cW (sixGenL g nex0.th nex1.th rb) = some ((), g')) := by
  unfold sect at h
  split at h
  · cases h
  · rename_i rid rest
    obtain ⟨o0b, g1, h1, h⟩ := bind_some h
    obtain ⟨o1b, g2, h2, h⟩ := bind_some h
    obtain ⟨_, g3, h3, h⟩ := bind_some h
    obtain ⟨_, g4, h4, h⟩ := bind_some h
    obtain ⟨g5, g5', h5, h⟩ := bind_some h
    simp only [get] at h5
    obtain ⟨rfl, rfl⟩ := h5
    rw [emit_apply] at h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    rw [setTag_apply] at h3 h4
    simp only [Option.some.injEq, Prod.mk.injEq] at h3 h4
    obtain ⟨_, rfl⟩ := h3
    obtain ⟨_, rfl⟩ := h4
    have e4 : (((g.emitted ⟨[], [], Termin.hop nex0.th⟩).emitted ⟨[], [], Termin.hop nex1.th⟩).tagged
        g.bo (rid :: rest)).tagged (g.emitted ⟨[], [], Termin.hop nex0.th⟩).bo (rid :: rest) =
        sixGenL g nex0.th nex1.th (rid :: rest) := rfl
    rw [e4] at h
    dsimp only at h
    have fin : ∀ {g6 : Gen Map},
        (if nex0.th.args ≠ [] then fun _ => Option.none else if nex1.th.args ≠ [] then fun _ => Option.none else
          pure (mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [], g.bo, g.bo + 1) :
          CM Map (Lazy S × Nat × Nat)) g6 = some (x, g') →
        nex0.th.args = [] ∧ nex1.th.args = [] ∧ g' = g6 ∧
          x = (mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [], g.bo, g.bo + 1) := by
      intro g6 h
      by_cases a0 : nex0.th.args = []
      · by_cases a1 : nex1.th.args = []
        · rw [if_neg (by simpa using a0), if_neg (by simpa using a1)] at h
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨a0, a1, h.2.symm, h.1.symm⟩
        · rw [if_neg (by simpa using a0), if_pos a1] at h; cases h
      · rw [if_pos a0] at h; cases h
    cases hd : g.drop
    · rw [if_neg (by simp [hd])] at h
      obtain ⟨u, g6, h6, h⟩ := bind_some h
      obtain ⟨a0, a1, rfl, rfl⟩ := fin h
      exact ⟨rid, rest, rfl, rfl, a0, a1, (fun e => by cases e), fun _ => h6⟩
    · rw [if_pos (by simp [hd])] at h
      obtain ⟨a0, a1, rfl, rfl⟩ := fin h
      exact ⟨rid, rest, rfl, rfl, a0, a1, fun _ => rfl, (fun e => by cases e)⟩

/-- `+sect` puts two blocks. -/
theorem sect_bo {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cB cW : Map (Nat × List Nat)}
    {g g' : Gen Map} {x : Lazy S × Nat × Nat} (h : sect nex0 nex1 o0 o1 rb cB cW g = some (x, g')) :
    g'.bo = g.bo + 2 := by
  obtain ⟨rid, rest, rfl, -, -, -, hT, hF⟩ := sect_specF h
  cases hd : g.drop
  · obtain ⟨_, _, _, _, _, _, d⟩ := sectThread_spec (hF hd)
    rw [d.bo, sixGenL_bo]
  · rw [hT hd, sixGenL_bo]

/-! ## Consequences -/

section
variable {g g' : Gen Map} {rid o0 o1 : Nat} {cB cW : Map (Nat × List Nat)} {b0 b1 bt : Blob} {t0 t1 : Jmp}
  {ths : List SectTh}

theorem SectThr.tn_rng (d : SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths) {t : SectTh} (ht : t ∈ ths) :
    g.re ≤ t.1 ∧ t.1 < g'.re := by
  have hm : t.1 ∈ thTns ths := List.mem_map_of_mem ht
  rw [d.tns] at hm
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
  rw [List.mem_reverse, List.mem_range] at hi
  rw [d.re, ← e]
  omega

theorem SectThr.tns_nodup (d : SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths) : (thTns ths).Nodup := by
  rw [d.tns, List.nodup_iff_pairwise_ne]
  have h0 : List.Pairwise (fun a b : Nat => a ≠ b) (List.range ths.length).reverse :=
    List.pairwise_reverse.mpr ((List.nodup_iff_pairwise_ne.mp List.nodup_range).imp fun h e => h e.symm)
  exact h0.map _ fun a b h e => h (by omega)

theorem thX_length (b : Bool) (ths : List SectTh) : (thX b ths).length = (thTns ths).length := by
  simp [thTns, thX]

/-- A label other than the join and the two ends keeps its block. -/
theorem SectThr.get_other (d : SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths) {k : Nat} (hj : k ≠ t0.there)
    (h0 : k ≠ o0) (h1 : k ≠ o1) : HoonMap.get g'.blocks k = HoonMap.get g.blocks k := by
  rw [d.blocks]
  cases HoonMap.get g.blocks k with
  | none => rfl
  | some b => simp only [Option.map_some, sectEdit, if_neg hj, if_neg h0, if_neg h1, List.nil_append]

theorem mem_thX {y : Bool} {ths : List SectTh} {r : Nat} (h : some r ∈ thX y ths) :
    ∃ t ∈ ths, t.2.1 = r ∧ t.2.2 = y := by
  obtain ⟨t, ht, e⟩ := List.mem_map.1 h
  by_cases ey : t.2.2 = y
  · rw [if_pos ey] at e; cases e; exact ⟨t, ht, rfl, ey⟩
  · rw [if_neg ey] at e; cases e

theorem SectThr.fwd (d : SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths) {k : Nat} {b : Blob}
    (hb : HoonMap.get g.blocks k = some b) : ∃ b', HoonMap.get g'.blocks k = some b' :=
  ⟨_, by rw [d.blocks, hb]; rfl⟩

theorem SectThr.bwd (d : SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths) {k : Nat} {b' : Blob}
    (hb' : HoonMap.get g'.blocks k = some b') : ∃ b, HoonMap.get g.blocks k = some b := by
  rw [d.blocks] at hb'
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 hb'
  exact ⟨b, hb⟩

/-- **A block after the threading**: the body kept, the new parameters in front at the join, and the jump
kept or (at an end) the old hop to the join with new arguments in front. -/
theorem SectThr.fin (d : SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths) {k : Nat} {b b' : Blob}
    (hb : HoonMap.get g.blocks k = some b) (hb' : HoonMap.get g'.blocks k = some b') :
    b'.body = b.body ∧ b'.par = (if k = t0.there then thTns ths else []) ++ b.par ∧
      ((k ≠ o0 ∧ k ≠ o1 ∧ b'.fin = b.fin) ∨ ∃ y t, (k = o0 ∨ k = o1) ∧ b.fin = Termin.hop t ∧
        t.there = t0.there ∧ b'.fin = Termin.hop ⟨thX y ths ++ t.args, t0.there⟩) := by
  rw [d.blocks, hb, Option.map_some, Option.some.injEq] at hb'
  subst hb'
  refine ⟨rfl, rfl, ?_⟩
  simp only [sectEdit]
  by_cases e1 : k = o1
  · rw [if_pos e1]
    subst e1
    cases hb.symm.trans d.hb1
    exact Or.inr ⟨false, t1, Or.inr rfl, d.hf1, d.there, rfl⟩
  · rw [if_neg e1]
    by_cases e0 : k = o0
    · rw [if_pos e0]
      subst e0
      cases hb.symm.trans d.hb0
      exact Or.inr ⟨true, t0, Or.inl rfl, d.hf0, rfl, rfl⟩
    · rw [if_neg e0]
      exact Or.inl ⟨e0, e1, rfl⟩

/-- **Nothing to thread**: `re`, `cond` and every block as they were. -/
theorem SectThr.nil (d : SectThr g g' rid o0 o1 cB cW b0 b1 bt t0 t1 ths)
    (h : ∀ k df tag, ¬ SectSel g.cond rid cB cW k df tag) :
    ths = [] ∧ g'.re = g.re ∧ g'.cond = g.cond ∧ ∀ k, HoonMap.get g'.blocks k = HoonMap.get g.blocks k := by
  have e : ths = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => by
    obtain ⟨k, tag, s⟩ := sectSel_of_src (d.src t ht); exact h _ _ _ s
  subst e
  obtain ⟨Lc, c, c0, c1, eg, hL, -⟩ := d.chain
  have eL : Lc = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
    obtain ⟨df, tag, s⟩ := hL p hp; exact h _ _ _ s
  subst eL
  refine ⟨rfl, d.re, by rw [eg]; rfl, fun k => ?_⟩
  rw [d.blocks]
  cases hb : HoonMap.get g.blocks k with
  | none => rfl
  | some b =>
    rcases b with ⟨p, bd, f⟩
    simp only [Option.map_some, sectEdit, thTns, thX, List.map_nil, ite_self, List.nil_append]
    split
    · rename_i e
      subst e
      cases hb.symm.trans d.hb1
      have := d.hf1
      simp only at this
      rw [this, ← d.there]
    · split
      · rename_i _ e
        subst e
        cases hb.symm.trans d.hb0
        have := d.hf0
        simp only at this
        rw [this]
      · rfl

end

end Comp
end SkaModel
end Formalization
