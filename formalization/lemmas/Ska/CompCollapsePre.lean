import lemmas.Ska.CompCollapseGate
import lemmas.Ska.CompBelowRun

/-!
# The first half of `+collapse-lazy-atom` in `[4 p]`, for every shape of the need

README Gaps 12.2, the collapse case.  The `%4` case of `run` under a goal
`%next laz th` first runs `+collapse-lazy-atom` and then, when that returns
`~`, takes a fresh register (`collPick`).  `collapsePre_spec` describes the two
together for every shape that `+sure-require-look` gives the sure need:

* `this d` (the need is `this d` with looks at axis `1` only): `r = d`,
  `there = th.there`, nothing at `th.there`;
* `none` (the need is `none` with looks at axis `1` only, and some fork or
  bond asks something): a fresh `r`, `there = th.there`, nothing at
  `th.there`;
* `pair` (the need takes the noun apart): a fresh `r` and a new block
  `[%bom ~]` at `there`;
* `both r'`: `r = r'` and a new block `[%bom ~]` at `there`;
* and the need equivalent to `none` (`+collapse-lazy-atom` returns `~`): a
  fresh `r`, `there = th.there`, and no op anywhere.

In the first two and the last, every atom fits the goal's sure need and `r`
holding it holds that need (`CollPre.shape`, first branch).  In `pair` and
`both` no atom fits it, and the ops the walk puts in front of the `[%bom ~]`
block do what `CollP r` says, so the block crashes whatever they do.  Checked
against the raw blocks of `tools/hoon/proxy-dump.hoon` (2026-11-24): for
`[7 [4 [0 3]] [0 2]]` the `%inc` hops to a block `[%bom ~]`; for
`[7 [4 [0 3]] [1 5]]` it writes a fresh register; for
`[7 [4 [0 3]] [6 [5 [0 1] [1 6]] [0 1] [0 2]]]` the lazy block of the branch
`[0 2]` gets `[%cel v3] [%imm 0 v1]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- Looks at axis `1` only hold of every noun. -/
theorem looks_one {lok : S} (hl : ∀ x ∈ HoonSet.toList lok, x = 1) (n : Noun) : Looks lok n :=
  fun x hx => by rw [hl x hx]; simp

/-- A need that `+sure-require-look` turns into one that an atom fits had
looks at axis `1` only. -/
theorem sureOK_small {sur : Sure S} {g0 g1 : Gen Map} {ned' : Need}
    (L : SureOK sur.ned (HoonSet.toList sur.lok) g0 g1 ned') (hf : Fits ned' (A 0)) :
    ∀ x ∈ HoonSet.toList sur.lok, x = 1 := by
  intro x hx
  have f := ((L.fits (A 0)).mp hf).2 x hx
  by_cases h2 : 2 ≤ x
  · rcases L.big ⟨x, hx, h2⟩ with ⟨p, q, e⟩ | ⟨y, p, q, e⟩ <;> (subst e; exact hf.elim)
  · have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl
    · simp [slot?_zero] at f
    · rfl

/-- A need that `+sure-require-look` turns into a pair or a `both` fits no
atom. -/
theorem sureOK_noFit {sur : Sure S} {g0 g1 : Gen Map} {ned' : Need}
    (L : SureOK sur.ned (HoonSet.toList sur.lok) g0 g1 ned') (hf : ∀ v, ¬ Fits ned' (A v)) :
    ∀ v, ¬ FitsS sur (A v) := fun v f => hf v ((L.fits (A v)).mpr f)

/-! ## Needs equivalent to `none` -/

mutual
theorem noneEq_entries : ∀ (l : Lazy S), noneEquivalentL l = true → ∀ e ∈ entries l, noneEquivalentL e.2 = true
  | mk s fk bd, h, e, he => by
    simp only [noneEquivalentL, Bool.and_eq_true] at h
    simp only [entries, List.mem_append] at he
    rcases he with he | he
    · exact noneEq_bonds bd h.2 e he
    · exact noneEq_forks fk h.1.2 e he

theorem noneEq_bonds : ∀ (bd : List (Nat × Lazy S)), noneBonds bd = true →
    ∀ e ∈ bondEntries bd, noneEquivalentL e.2 = true
  | [], _, e, he => by simp [bondEntries] at he
  | (o, l) :: rest, h, e, he => by
    simp only [noneBonds, Bool.and_eq_true] at h
    simp only [bondEntries, List.mem_append, List.mem_cons] at he
    rcases he with (rfl | he) | he
    · exact h.1
    · exact noneEq_entries l h.1 e he
    · exact noneEq_bonds rest h.2 e he

theorem noneEq_forks : ∀ (fk : List (ForkE S)), noneForks fk = true →
    ∀ e ∈ forkEntries fk, noneEquivalentL e.2 = true
  | [], _, e, he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: rest, h, e, he => by
    simp only [noneForks, Bool.and_eq_true] at h
    simp only [forkEntries, List.mem_append, List.mem_cons] at he
    rcases he with ((rfl | he) | (rfl | he)) | he
    · exact h.1.1
    · exact noneEq_entries y h.1.1 e he
    · exact h.1.2
    · exact noneEq_entries n h.1.2 e he
    · exact noneEq_forks rest h.2 e he
end

theorem noneEq_sure {l : Lazy S} (h : noneEquivalentL l = true) :
    l.sure.ned = Need.none ∧ ∀ x ∈ HoonSet.toList l.sure.lok, x = 1 := by
  rcases l with ⟨s, fk, bd⟩
  simp only [noneEquivalentL, Bool.and_eq_true, decide_eq_true_eq, HoonSet.small_iff] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

/-- No op at a block whose need is equivalent to `none`. -/
theorem collP_noneEq {r : Nat} {cond : Map (Nat × List Nat)} {lo hi o : Nat} {l : Lazy S}
    (h : noneEquivalentL l = true) : CollP (Map := Map) r cond lo hi o l.sure [] := by
  obtain ⟨hs, hl⟩ := noneEq_sure h
  intro u _ _ _ lib σ O c gul st t R v _
  have fit : FitsS l.sure (A v) := ⟨by rw [hs]; trivial, looks_one hl _⟩
  exact ⟨fun _ => ⟨R, Runs.nil R, ⟨by rw [hs]; trivial, looks_one hl _⟩, fun _ _ => rfl⟩,
    fun nf => absurd fit nf⟩

/-! ## The walk, read off the spec (`CollapseSpec.lean`) -/

/-- The walk of the gate grows the state: ops in front keep parameters and terminators. -/
theorem ColWalk.grow {r there : Nat} {g g' : Gen Map} {vs : List (ColV S)} (W : ColWalk r there g g' vs) :
    Grow g g' := by
  refine ⟨Nat.le_of_eq W.bo.symm, W.drop, fun k b _ hb => ⟨_, W.at_ hb, rfl, rfl⟩, fun k b' hb' => ?_⟩
  obtain ⟨b, hb, rfl⟩ := W.back hb'
  exact Or.inl ⟨b, hb, rfl, rfl⟩

/-- **The entries of the walk of `+collapse-lazy-atom`**, from its records (`colRecs`): a block
that is no entry's is the head's, unless the root put ops there, and every entry gets the ops of
its one record, which do what `CollP r` says. -/
theorem colWalk_entries {laz : Lazy S} {r there : Nat} {g0 gH g2 : Gen Map} {v0 : ColV S} {vs : List (ColV S)}
    (W : ColWalk r there gH g2 (v0 :: vs)) (hperm : (vs.map ColV.o).Perm ((entries laz).map Prod.fst))
    (hall : ∀ e ∈ entries laz, ∃ w ∈ vs, w.o = e.1 ∧ w.s = e.2.sure)
    (hback : ∀ w ∈ vs, ∃ e ∈ entries laz, w.o = e.1 ∧ w.s = e.2.sure) (hn : ((entries laz).map Prod.fst).Nodup)
    (h0 : ∀ e ∈ entries laz, v0.o = e.1 → colPut r v0.ned = false)
    (hb : ∀ e ∈ entries laz, HoonMap.get gH.blocks e.1 = HoonMap.get g0.blocks e.1) (hre : g0.re ≤ gH.re) :
    (∀ o, o ∉ (entries laz).map Prod.fst → (v0.o = o → colPut r v0.ned = false) →
      HoonMap.get g2.blocks o = HoonMap.get gH.blocks o) ∧
    ∀ e ∈ entries laz, ∃ A : List Pole, (∀ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩ →
      HoonMap.get g2.blocks e.1 = some ⟨[], A ++ B, fin⟩) ∧ CollP (S := S) r g2.cond g0.re g2.re e.1 e.2.sure A := by
  refine ⟨fun o hno ho => W.other fun v hv e => ?_, fun e he => ?_⟩
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact ho e
    · obtain ⟨e', he', h1, -⟩ := hback v hv
      exact absurd (List.mem_map.mpr ⟨e', he', by rw [← h1, e]⟩) hno
  · obtain ⟨w, hw, h1, h2⟩ := hall e he
    have e1 : colOpsAt r e.1 vs = colOps r w.src w.ned := by
      rw [← h1]; exact colOpsAt_nodup (hperm.nodup_iff.mpr hn) w hw
    have hA : colOpsAt r e.1 (v0 :: vs) = colOps r w.src w.ned := by
      by_cases e0 : v0.o = e.1
      · simp only [colOpsAt, e1, e0, if_true, colOps_nil (h0 e he e0), List.append_nil]
      · simp only [colOpsAt, e1, e0, if_false, List.append_nil]
    refine ⟨colOps r w.src w.ned, fun B fin hB => ?_, ?_⟩
    · rw [W.at_ (by rw [hb e he]; exact hB), hA]; rfl
    · have P := W.collP (List.mem_cons_of_mem _ hw)
      rw [h1, h2] at P
      exact collP_mono r _ _ _ _ _ _ _ _ _ P (fun _ _ => rfl) hre (Nat.le_refl _)

/-! ## The first half of the `%4` case -/

/-- The choice of the register and the label after `+collapse-lazy-atom` in
the `%4` case of `run`. -/
def collPick (th : Jmp) : Option (Nat × Nat) → CM Map (Nat × Nat)
  | some x => pure x
  | Option.none => do
    let r ← re
    if th.args = [] then pure (r, th.there) else fun _ => Option.none

/-- **What the first half of the `%4` case does** under `%next laz th`: the
register `r` the increment writes, the label `there` it hops to, the ops at
the goal's entries (`CollP r` at the end's `cond`), `cond` grown by proxies
for `r` only, and either every atom fits the sure need and `r` holding it
holds the need, with `there = th.there` and no new block, or no atom fits it
and `there` is a new block `[%bom ~]` with the gate's ops in front. -/
structure CollPre (laz : Lazy S) (th : Jmp) (g0 g2 : Gen Map) (r there : Nat) : Prop where
  args : th.args = []
  drop : g2.drop = g0.drop
  le : g0.re ≤ g2.re
  bo1 : g0.bo ≤ g2.bo
  grow : Grow g0 g2
  keeps : Keeps g0 g2
  pfor : ProxyFor r g0 g2
  rlt : r < g2.re
  rkey : HoonMap.get g2.cond r = Option.none
  rreg : NMem laz.sure.ned r ∨ g0.re ≤ r
  other : ∀ o, o < g0.bo → o ∉ (entries laz).map Prod.fst → HoonMap.get g2.blocks o = HoonMap.get g0.blocks o
  at_ : ∀ e ∈ entries laz, ∃ A : List Pole, (∀ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩ →
    HoonMap.get g2.blocks e.1 = some ⟨[], A ++ B, fin⟩) ∧ CollP (S := S) r g2.cond g0.re g2.re e.1 e.2.sure A
  shape : (there = th.there ∧ g2.bo = g0.bo ∧ (∀ v, FitsS laz.sure (A v)) ∧
      ∀ (R : Map (Option Noun)) v, SkaModel.read r R = some (A v) → HoldsS laz.sure R (A v)) ∨
    (there = g0.bo ∧ g2.bo = g0.bo + 1 ∧ (∀ v, ¬ FitsS laz.sure (A v)) ∧
      ∃ F, HoonMap.get g2.blocks g0.bo = some ⟨[], F, Termin.bom Option.none⟩ ∧
        CollP (S := S) r g2.cond g0.re g2.re g0.bo ⟨Need.this r, laz.sure.lok⟩ F)

section Keys
variable [HoonMapKeys Map]

/-- The fit shapes: the walk starts at `th.there`, where the root puts nothing. -/
theorem collPre_fit {laz : Lazy S} {th : Jmp} {g0 g2 : Gen Map} {r K : Nat} {vs : List (ColV S)}
    (ea : th.args = []) (hK : g0.re ≤ K) (hr : r < K)
    (hrk : HoonMap.get g0.cond r = Option.none) (hrr : NMem laz.sure.ned r ∨ g0.re ≤ r)
    (hl : ∀ x ∈ HoonSet.toList laz.sure.lok, x = 1) (hfits : ∀ v, Fits laz.sure.ned (A v))
    (hfit : ∀ (R : Map (Option Noun)) v, SkaModel.read r R = some (A v) → HoldsN laz.sure.ned R (A v))
    (hn : ((entries laz).map Prod.fst).Nodup) (hen : ∀ e ∈ entries laz, NB g0.re e.2.sure.ned)
    (hvs : vs.map (fun v => (v.o, v.s)) = visits th.there (mk ⟨Need.this r, laz.sure.lok⟩ laz.fork laz.bond))
    (W : ColWalk r th.there { g0 with re := K } g2 vs) : CollPre laz th g0 g2 r th.there := by
  obtain ⟨v0, vs, rfl, ho, hs, hperm, hall, hback⟩ := colRecs hvs
  have h0 : colPut r v0.ned = false := by
    have L := (W.vis v0 List.mem_cons_self).sureOK ({ g0 with re := v0.lo } : Gen Map) rfl
    rw [hs] at L
    rw [L.same hl]; simp [colPut]
  have hs' : ∀ v ∈ v0 :: vs, NB K v.s.ned := fun v hv y hy => by
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [hs] at hy; cases hy; exact hr
    · obtain ⟨e, he, -, h2⟩ := hback v hv
      rw [h2] at hy; exact Nat.lt_of_lt_of_le (hen e he y hy) hK
  obtain ⟨E1, E2⟩ := colWalk_entries (g0 := g0) W hperm hall hback hn (fun _ _ _ => h0) (fun _ _ => rfl) hK
  exact ⟨ea, W.drop, Nat.le_trans hK W.le, Nat.le_of_eq W.bo.symm, (grow_reg g0 K).trans W.grow,
    (keeps_reg g0 K hK).trans (W.keeps hr hs'),
    (ProxyFor.of_eq (g := g0) (g' := { g0 with re := K }) hK rfl).trans W.proxyFor,
    Nat.lt_of_lt_of_le hr W.le, by rw [W.cond_lt hr]; exact hrk, hrr, fun o _ hno => E1 o hno fun _ => h0, E2,
    Or.inl ⟨rfl, W.bo, fun v => ⟨hfits v, looks_one hl _⟩, fun R v hR => ⟨hfit R v hR, looks_one hl _⟩⟩⟩

/-- The crash shapes: the walk starts at a new block `[%bom ~]`. -/
theorem collPre_bom {laz : Lazy S} {th : Jmp} {g0 g2 : Gen Map} {r K : Nat} {vs : List (ColV S)}
    (ea : th.args = []) (d0 : g0.drop = false) (hK : g0.re ≤ K) (hr : r < K)
    (hrk : HoonMap.get g0.cond r = Option.none) (hrr : NMem laz.sure.ned r ∨ g0.re ≤ r)
    (hnf : ∀ v, ¬ FitsS laz.sure (A v)) (hn : ((entries laz).map Prod.fst).Nodup)
    (hlab : ∀ e ∈ entries laz, e.1 < g0.bo) (hen : ∀ e ∈ entries laz, NB g0.re e.2.sure.ned)
    (hvs : vs.map (fun v => (v.o, v.s)) = visits g0.bo (mk ⟨Need.this r, laz.sure.lok⟩ laz.fork laz.bond))
    (W : ColWalk r g0.bo (({ g0 with re := K } : Gen Map).emitted ⟨[], [], Termin.bom Option.none⟩) g2 vs) :
    CollPre laz th g0 g2 r g0.bo := by
  obtain ⟨v0, vs, rfl, ho, hs, hperm, hall, hback⟩ := colRecs hvs
  have bM := emitted_get ({ g0 with re := K } : Gen Map) ⟨[], [], Termin.bom Option.none⟩ d0
  have oM : ∀ o, o < g0.bo → HoonMap.get (({ g0 with re := K } : Gen Map).emitted
      ⟨[], [], Termin.bom Option.none⟩).blocks o = HoonMap.get g0.blocks o := fun o ho' => by
    simp [Gen.emitted, d0, HoonMap.get_put, Nat.ne_of_lt ho']
  have hs' : ∀ v ∈ v0 :: vs, NB K v.s.ned := fun v hv y hy => by
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [hs] at hy; cases hy; exact hr
    · obtain ⟨e, he, -, h2⟩ := hback v hv
      rw [h2] at hy; exact Nat.lt_of_lt_of_le (hen e he y hy) hK
  have hne : ∀ e ∈ entries laz, v0.o ≠ e.1 := fun e he e0 => by have := hlab e he; omega
  obtain ⟨E1, E2⟩ := colWalk_entries W hperm hall hback hn (fun e he e0 => absurd e0 (hne e he))
    (fun e he => oM _ (hlab e he)) hK
  have KM := (keeps_reg g0 K hK).trans (keeps_emit (g := { g0 with re := K }) d0
    (blobIn_fin (f := Termin.bom Option.none) trivial) (emit_apply _ _)).1
  have hF : colOpsAt r g0.bo (v0 :: vs) = colOps r v0.src v0.ned := by
    rw [colOpsAt, colOpsAt_nil fun w hw e => ?_, List.nil_append, if_pos ho]
    obtain ⟨e', he', h1, -⟩ := hback w hw
    have := hlab e' he'; omega
  have P := W.collP List.mem_cons_self
  rw [ho, hs] at P
  refine ⟨ea, W.drop, Nat.le_trans hK W.le, by rw [W.bo]; exact Nat.le_succ _,
    ((grow_reg g0 K).trans (grow_emit (jumpsBelow_nil rfl _))).trans W.grow, KM.trans (W.keeps hr hs'),
    (ProxyFor.of_eq (g := g0) (g' := ({ g0 with re := K } : Gen Map).emitted ⟨[], [], Termin.bom Option.none⟩)
      hK rfl).trans W.proxyFor, Nat.lt_of_lt_of_le hr W.le, by rw [W.cond_lt hr]; exact hrk, hrr,
    fun o ho' hno => (E1 o hno fun e => absurd (ho ▸ e) (Nat.ne_of_gt ho')).trans (oM o ho'), E2,
    Or.inr ⟨rfl, W.bo, hnf, colOps r v0.src v0.ned, by rw [W.at_ bM, hF]; simp [preOps],
      collP_mono r _ _ _ _ _ _ _ _ _ P (fun _ _ => rfl) hK (Nat.le_refl _)⟩⟩

/-- **The first half of the `%4` case for every shape of the sure need.** -/
theorem collapsePre_spec {laz : Lazy S} {th : Jmp} {g0 gA g2 : Gen Map} {a : Option (Nat × Nat)} {r there : Nat}
    (hc : collapseLazyAtomL ⟨laz, th⟩ g0 = some (a, gA)) (hm : collPick th a gA = some ((r, there), g2))
    (d0 : g0.drop = false) (hcb : CondBelow g0)
    (hnr : ∀ x, NMem laz.sure.ned x → x < g0.re)
    (hnc : ∀ x, NMem laz.sure.ned x → HoonMap.get g0.cond x = Option.none)
    (hn : ((entries laz).map Prod.fst).Nodup)
    (hlab : ∀ e ∈ entries laz, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩)
    (hen : ∀ e ∈ entries laz, NB g0.re e.2.sure.ned) :
    CollPre laz th g0 g2 r there := by
  have fresh : ∀ x, g0.re ≤ x → HoonMap.get g0.cond x = Option.none := fun x hx => by
    cases e : HoonMap.get g0.cond x with
    | none => rfl
    | some _ => have := hcb x (by simp [e]); omega
  have hlab' : ∀ e ∈ entries laz, e.1 < g0.bo := fun e he => (hlab e he).1
  obtain ⟨ea, ⟨ne, rfl, hg⟩ | ⟨-, nedS, k, r', there', gH, rfl, h1, HH, -, hW⟩⟩ := collapse_spec hc
  · -- the need is equivalent to `none`: a fresh register, nothing put
    subst gA
    simp only [collPick, bind_apply, re_apply, Option.bind_some, ea, if_true, pure_apply, Option.some.injEq,
      Prod.mk.injEq] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
    obtain ⟨hs, hl⟩ := noneEq_sure ne
    exact ⟨ea, rfl, Nat.le_succ _, Nat.le_refl _, grow_re g0, keeps_reg g0 _ (Nat.le_succ _),
      ProxyFor.of_eq (Nat.le_succ _) rfl, Nat.lt_succ_self _, fresh _ (Nat.le_refl _), Or.inr (Nat.le_refl _),
      fun _ _ _ => rfl, fun e he => ⟨[], fun B fin hb => by simpa using hb, collP_noneEq (noneEq_entries laz ne e he)⟩,
      Or.inl ⟨rfl, rfl, fun v => ⟨by rw [hs]; trivial, looks_one hl _⟩,
        fun R v _ => ⟨by rw [hs]; trivial, looks_one hl _⟩⟩⟩
  simp only [collPick, pure_apply, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨⟨e1, e2⟩, rfl⟩ := hm
  subst r' there'
  have L := sureRequireLook_spec h1
  have L1 : g0.re ≤ k := L.le
  cases nedS with
  | this d =>
    -- the need was `this d` with looks at axis `1` only
    obtain ⟨hd, rfl, rfl⟩ := HH
    subst d
    have hl := sureOK_small L trivial
    have hs : Need.this r = laz.sure.ned := L.same hl
    have hm' : NMem laz.sure.ned r := by rw [← hs]; rfl
    obtain ⟨vs, hvs, W⟩ := hW d0
    exact collPre_fit ea L1 (by have := hnr r hm'; omega) (hnc r hm') (Or.inl hm') hl
      (fun v => by rw [← hs]; trivial) (fun R v hR => by rw [← hs]; exact hR) hn hen hvs W
  | none =>
    -- the need was `none` with looks at axis `1` only: a fresh register
    obtain ⟨rfl, rfl, rfl⟩ := HH
    have hl := sureOK_small L trivial
    have hs : Need.none = laz.sure.ned := L.same hl
    obtain ⟨vs, hvs, W⟩ := hW d0
    exact collPre_fit ea (Nat.le_succ_of_le L1) (Nat.lt_succ_self _) (fresh _ L1) (Or.inr L1) hl
      (fun v => by rw [← hs]; trivial) (fun R v _ => by rw [← hs]; trivial) hn hen hvs W
  | pair p q =>
    -- a fresh register and a new block `[%bom ~]`
    obtain ⟨rfl, rfl, rfl⟩ := HH
    obtain ⟨vs, hvs, W⟩ := hW d0
    exact collPre_bom ea d0 (Nat.le_succ_of_le L1) (Nat.lt_succ_self _) (fresh _ L1) (Or.inr L1)
      (sureOK_noFit L fun v f => f) hn hlab' hen hvs W
  | both x p q =>
    -- `x` and a new block `[%bom ~]`
    obtain ⟨hx, rfl, rfl⟩ := HH
    subst x
    have hx := L.mem r (Or.inl rfl)
    obtain ⟨vs, hvs, W⟩ := hW d0
    exact collPre_bom ea d0 L1
      (hx.elim (fun hx => by have := hnr r hx; omega) (fun hx => hx.2))
      (hx.elim (fun hx => hnc r hx) (fun hx => fresh r hx.1))
      (hx.elim (fun hx => Or.inl hx) (fun hx => Or.inr hx.1))
      (sureOK_noFit L fun v f => f) hn hlab' hen hvs W

end Keys

end Comp
end SkaModel
end Formalization
