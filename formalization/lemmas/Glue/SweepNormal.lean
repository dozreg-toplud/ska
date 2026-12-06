import lemmas.Glue.ClassStatic
import lemmas.Compiler.CompRunShapeNorm
import lemmas.Ska.SccLoopRanked

/-! # `NeedNormal` at the states of the sweeps (track W6, 2026-12-06)

Track W5 restated `SweepRunTotal` (M2.3, `Glue/LeavesOfM2.lean`) with, on `%must`, `NeedNormal` of
the sweep's environment as a disjunct: the laze of `+run-shape` is normal where the callee needs of
its environment are (`runShape_normal_all`), and the collapse answers on a normal laze.  Here that
premise is a THEOREM at every state the leaves ask it at:

* `canon_iff_ordNormal`: W1's `Canon` of shapes (no `[[%none ~] [%none ~]]` inside) IS
  `ordNormal = true`.
* `Canon` is an `EntKeep` invariant of every real configuration (`entKeep_real`,
  `Ska/SccLoopRanked.lean`): every compile, at every mode, gives `+bake-need-ord` of something or
  `[%none ~]` (on `%done` the shape of `+bake-need` is `+bake-need-ord` of the shape:
  `bakeGo_ord`), and `+msg-need-ord-kept` keeps it (`kept_canon`).
* So every entry of `map-local` at every state of the `%may` sweep (`entInv_maySt`), of the `%must`
  sweeps (`entInv_mustSt`), and at the end of `+compile-scc-in` (`EntKeep.compileSccIn`) is
  canonical, from no entry.
* The table's needs are such ends (`tabOf_need_canon`): the `nary.cache` need of a bell is the entry
  of `map-local` the loop on its SCC ends with.
* `needNormal_envSw`: the sweep's environment reads the table outside the SCC and `map-local` /
  `top` inside it; `needNormal_maySt` and `needNormal_mustSt` at the two sweeps. -/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **`Canon` of a shape is `ordNormal`.** -/
theorem canon_iff_ordNormal : ∀ n : NeedOrd, Comp.Canon n ↔ Comp.ordNormal n = true
  | NeedOrd.none => by simp [Comp.Canon, Comp.ordNormal]
  | NeedOrd.this => by simp [Comp.Canon, Comp.ordNormal]
  | NeedOrd.pair p q => by
    have hp := canon_iff_ordNormal p
    have hq := canon_iff_ordNormal q
    cases p <;> cases q <;> simp_all [Comp.Canon, Comp.ordNormal]
  | NeedOrd.both h t => by
    have hh := canon_iff_ordNormal h
    have ht := canon_iff_ordNormal t
    simp_all [Comp.Canon, Comp.ordNormal]

/-! ## `EntInv` at the states of the sweeps -/

variable {N : Type} [DecidableEq N]

/-- At every state of the `%may` sweep. -/
theorem entInv_maySt {c : Cfg Noun N} {inv : Noun → N → Prop} (h : EntKeep c inv) {st0 s : St Noun N}
    (h0 : EntInv inv st0) (hm : MaySt c st0 s) : EntInv inv s := by
  obtain ⟨pre, post, -, rfl⟩ := hm
  exact h.foldl_member _ _ _ pre h0

/-- At every state a sweep of the loop starts from. -/
theorem entInv_sweepFrom {c : Cfg Noun N} {inv : Noun → N → Prop} (h : EntKeep c inv) (top : Noun → N)
    {st s : St Noun N} (hf : SweepFrom c top st s) : EntInv inv st → EntInv inv s := by
  induction hf with
  | here => exact id
  | next _ he _ ih => intro h0; subst he; exact ih (h.foldl_sweepStep top c.order h0)

/-- At every state of the `%must` sweeps (from no entry: `loopStart` empties `map-local`). -/
theorem entInv_mustSt {c : Cfg Noun N} {inv : Noun → N → Prop} (h : EntKeep c inv) {st0 s : St Noun N}
    (hm : MustSt c st0 s) : EntInv inv s := by
  obtain ⟨st', hf, pre, post, -, rfl⟩ := hm
  exact h.foldl_sweepStep _ pre (entInv_sweepFrom h _ hf (fun _ _ hp => by simp [loopStart] at hp))

/-- `top` of the `%must` sweeps (the needs of the `%may` sweep, `none` elsewhere) has `inv`. -/
theorem topOf_inv {c : Cfg Noun N} {inv : Noun → N → Prop} (h : EntKeep c inv) (hn : ∀ k, inv k c.none)
    {st0 : St Noun N} (h0 : EntInv inv st0) (k : Noun) : inv k (topOf c (maySweep c st0) k) := by
  unfold topOf
  cases e : (maySweep c st0).ml k with
  | none => exact hn k
  | some p => exact h.foldl_member _ _ _ c.order h0 k p e

/-! ## The table's needs -/

/-- **Every need of the table has every `EntKeep` invariant of the real configurations**: the end
of the loop on the bell's SCC, from no entry (track W12: over the invariant; W6 had `Canon`). -/
theorem tabOf_need_inv {P : NeedOrd → Prop}
    (hP : ∀ r snd order kids, EntKeep (cfgRealS2 r snd order kids) (fun _ p => P p))
    (L : LongB FinMap) (hh : Noun) (c : Bell) (n : NeedOrd) (hn : tabOf.need L hh c = some n) : P n := by
  obtain ⟨st, hst, hml⟩ := Option.bind_eq_some_iff.1 hn
  have hk : EntKeep (tabCfg L c (envBelow (tabSrc L) c (tabRun (tabSrc L) (rkT L c)))) (fun _ p => P p) :=
    hP _ _ _ _
  exact hk.compileSccIn _ _ (fun _ _ hp => by simp [St.empty] at hp) hst _ _ hml

/-- **Every need of the table is canonical** (`entKeep_real`). -/
theorem tabOf_need_canon (L : LongB FinMap) (hh : Noun) (c : Bell) (n : NeedOrd)
    (hn : tabOf.need L hh c = some n) : Comp.Canon n :=
  tabOf_need_inv entKeep_real L hh c n hn

/-- The callee needs of the gate's environment `envTab` are canonical. -/
theorem envTab_need_canon (L : LongB FinMap) (COLE hh : Noun) (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) :
    ∀ c n, (envTab L COLE hh sof).need c = some n → Comp.Canon n :=
  tabOf_need_canon L hh

/-- **Every callee need of the gate's environment `envTab` is accepted by `+need-ord-alloc-regs`**
(track W12: the author's normal form `OrdAlloc`, `entKeep_alloc`): the table's needs are ends of
loops, whose entries are `+bake-need-ord` outputs and kept joins of two such. -/
theorem envTab_need_alloc (L : LongB FinMap) (COLE hh : Noun) (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) :
    ∀ c n, (envTab L COLE hh sof).need c = some n → Comp.OrdAlloc n :=
  tabOf_need_inv entKeep_alloc L hh

/-! ## The `%done` environment at the states of the final pass (track W12) -/

/-- **`EntInv` at every state of the final pass** (`FinalSt`: a prefix of the final pass after the
sweeps, which start with no entry). -/
theorem entInv_finalSt {c : Cfg Noun NeedOrd} {inv : Noun → NeedOrd → Prop} (h : EntKeep c inv)
    {st0 s : St Noun NeedOrd} (hm : FinalSt c st0 s) : EntInv inv s := by
  obtain ⟨fuel, sw, pre, post, hsw, -, rfl⟩ := hm
  unfold sweepsOf at hsw
  exact h.foldl_member _ _ _ pre (h.loop _ fuel (fun _ _ hp => by simp at hp) hsw)

/-- **Every callee need of the `%done` environment `envDoneS2` is accepted by
`+need-ord-alloc-regs`** where the outside environment's are and the entries of `map-local` are:
the entry (or `[%none ~]`) at a member (`envDoneS2_mem`), the outside need elsewhere. -/
theorem envDoneS2_need_alloc {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} {s : St Noun NeedOrd} (henv : ∀ c n, r.env.need c = some n → Comp.OrdAlloc n)
    (hs : EntInv (fun _ p => Comp.OrdAlloc p) s) :
    ∀ c n, (envDoneS2 r snd order kids s).need c = some n → Comp.OrdAlloc n := by
  intro c n h
  by_cases hc : c.toNoun ∈ r.scc
  · rw [(envDoneS2_mem hc).1] at h
    cases h
    cases e : s.ml c.toNoun with
    | none => exact Comp.ordAlloc_none
    | some p => exact hs _ p e
  · have e : (envDoneS2 r snd order kids s).need c = r.env.need c := by simp [envDoneS2, envView, hc]
    rw [e] at h
    exact henv c n h

/-! ## `NeedNormal` of the sweep's environment -/

/-- **The sweep's environment has normal callee needs** where the outside environment, the entries
of `map-local` and `top` are canonical. -/
theorem needNormal_envSw {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun}
    {top : Noun → NeedOrd} {s : St Noun NeedOrd}
    (henv : ∀ c n, r.env.need c = some n → Comp.Canon n) (hs : EntInv (fun _ p => Comp.Canon p) s)
    (ht : ∀ k, Comp.Canon (top k)) : NeedNormal (shapeEnvOf xs (envSw r xs order kids top s)) := by
  intro c n h
  apply (canon_iff_ordNormal n).1
  simp only [shapeEnvOf, envSw, envView] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    unfold viewN
    cases e : s.ml c.toNoun with
    | none => exact ht _
    | some p => exact hs _ p e
  · exact henv c n h

/-- **`NeedNormal` at every state of the `%may` sweep.** -/
theorem needNormal_maySt {r : RealCfg} {xs : ShapeX} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} (henv : ∀ c n, r.env.need c = some n → Comp.Canon n) {s : St Noun NeedOrd}
    (hm : MaySt (cfgRealSS2 r xs snd order kids) St.empty s) :
    NeedNormal (shapeEnvOf xs (envSw r xs order kids (fun _ => NeedOrd.none) s)) :=
  needNormal_envSw henv (entInv_maySt (entKeep_real _ snd order kids) (fun _ _ hp => by simp [St.empty] at hp) hm)
    (fun _ => trivial)

/-- **`NeedNormal` at every state of the `%must` sweeps.** -/
theorem needNormal_mustSt {r : RealCfg} {xs : ShapeX} {snd : Nomm → NeedOrd → Bool} {order : List Noun}
    {kids : Noun → List Noun} (henv : ∀ c n, r.env.need c = some n → Comp.Canon n) {s : St Noun NeedOrd}
    (hm : MustSt (cfgRealSS2 r xs snd order kids) St.empty s) :
    NeedNormal (shapeEnvOf xs (envSw r xs order kids
      (topOf (cfgRealSS2 r xs snd order kids) (maySweep (cfgRealSS2 r xs snd order kids) St.empty)) s)) :=
  needNormal_envSw henv (entInv_mustSt (entKeep_real _ snd order kids) hm)
    (topOf_inv (entKeep_real _ snd order kids) (fun _ => trivial) (fun _ _ hp => by simp [St.empty] at hp))

#check @canon_iff_ordNormal
#check @entInv_maySt
#check @entInv_mustSt
#check @topOf_inv
#check @tabOf_need_canon
#check @envTab_need_canon
#check @tabOf_need_inv
#check @envTab_need_alloc
#check @entInv_finalSt
#check @envDoneS2_need_alloc
#check @needNormal_envSw
#check @needNormal_maySt
#check @needNormal_mustSt

end Glue
end SkaModel
end Formalization
