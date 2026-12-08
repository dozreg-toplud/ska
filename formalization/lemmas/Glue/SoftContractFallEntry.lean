import lemmas.Glue.SoftContractFallRun
import lemmas.Ska.DefFirstRunStraight
import lemmas.Ska.CompUnproxyTop

/-! # F1, step (d): entering what `+to-straight` makes on the map path (track S8)

`toStraightF_entryU` (`Ska/CompUnproxyEntry.lean`) enters a straight whose inputs are a run of
registers (the renaming path).  The entry need `+coerce-soft` returns has fresh registers beside the
code's (`coerceSoftW`), so its inputs are in general not a run and `+to-straight` takes the map path:
`+rewrite-input` numbers the inputs `0, 1, ..` in order (`rewriteInputGo_num`), and the map path is a
renaming by its final map `G`, which names the inputs so (`mapBlocks_ren`).

* `regsAt`, `holds_of_splitAt`: registers that hold the arguments `split` takes out of a subject at the
  need's own registers hold the subject as the need asks (`holds_of_split` is the instance at a run).
* **`toStraightF_entryMap`**: `toStraightF_entryU` on the map path, for distinct inputs that are not
  proxies.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp Raw SccLoop

section
variable {Map : Type → Type} [HoonMap Map]

theorem nodup_flatten : ∀ (ned : Need), NDist ned → (flattenNeed ned).Nodup
  | Need.none, _ => List.nodup_nil
  | Need.this _, _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | Need.pair p q, ⟨dp, dq, d⟩ => List.nodup_append.mpr ⟨nodup_flatten p dp, nodup_flatten q dq,
      fun a ha b hb e => by subst e; exact d a ((mem_flatten p a).mp ha) ((mem_flatten q a).mp hb)⟩
  | Need.both r p q, ⟨dp, dq, d, dr1, dr2⟩ => by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨nodup_flatten p dp, nodup_flatten q dq,
      fun a ha b hb e => by subst e; exact d a ((mem_flatten p a).mp ha) ((mem_flatten q a).mp hb)⟩⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact dr1 ((mem_flatten p r).mp hm)
    · exact dr2 ((mem_flatten q r).mp hm)

/-- The registers `rs` holding the values `vs`, in order. -/
def regsAt : List Nat → List Noun → Map (Option Noun)
  | r :: rs, v :: vs => HoonMap.put (regsAt rs vs) r (some v)
  | _, _ => HoonMap.empty

theorem get_regsAt_not : ∀ (rs : List Nat) (vs : List Noun) (r : Nat), r ∉ rs →
    HoonMap.get (regsAt (Map := Map) rs vs) r = none
  | [], _, r, _ => HoonMap.get_empty r
  | _ :: _, [], r, _ => HoonMap.get_empty r
  | a :: rs, v :: vs, r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [regsAt, HoonMap.get_put, if_neg h.1]
    exact get_regsAt_not rs vs r h.2

theorem get_regsAt_mem : ∀ (rs : List Nat) (vs : List Noun), rs.Nodup → rs.length = vs.length →
    ∀ (i r : Nat), rs[i]? = some r → HoonMap.get (regsAt (Map := Map) rs vs) r = vs[i]?.map some
  | [], _, _, _, i, r, h => by simp at h
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | a :: rs, v :: vs, hn, hl, i, r, h => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp [regsAt, HoonMap.get_put]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      have hr : r ≠ a := fun e => by subst e; exact hn1 (List.mem_of_getElem? h)
      simp only [regsAt, HoonMap.get_put, if_neg hr]
      exact get_regsAt_mem rs vs hn2 (by simpa using hl) i r h

/-- **Registers that hold the arguments at the need's own registers hold the subject** as the need
asks (`holds_of_split`, `Ska/CompEntry.lean`, is the instance at a run of registers). -/
theorem holds_of_splitAt : ∀ (ned : Need) (s : Noun) (a : List Noun) (R : Map (Option Noun)),
    SkaModel.split (needToOrd ned) s = some a →
    a.length = (flattenNeed ned).length ∧
      ((∀ (i r : Nat), (flattenNeed ned)[i]? = some r → SkaModel.read r R = a[i]?) → HoldsN ned R s)
  | Need.none, s, a, R, h => by
    simp [needToOrd, SkaModel.split] at h; subst h; simp [flattenNeed, HoldsN]
  | Need.this r, s, a, R, h => by
    simp [needToOrd, SkaModel.split] at h; subst h
    refine ⟨rfl, fun hr => ?_⟩
    have := hr 0 r rfl; simpa [HoldsN] using this
  | Need.pair p q, s, a, R, h => by
    cases s with
    | atom _ => simp [needToOrd, SkaModel.split] at h
    | cell u v =>
      simp only [needToOrd, SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a1, h1, a2, h2, rfl⟩ := h
      obtain ⟨l1, hp⟩ := holds_of_splitAt p u a1 R h1
      obtain ⟨l2, hq⟩ := holds_of_splitAt q v a2 R h2
      refine ⟨by simp [flattenNeed, l1, l2], fun hr => ⟨hp fun i r hi => ?_, hq fun i r hi => ?_⟩⟩
      · have hlt : i < (flattenNeed p).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr i r (by simp only [flattenNeed]; rw [List.getElem?_append_left hlt]; exact hi)
        rw [this, List.getElem?_append_left (by omega)]
      · have hlt : i < (flattenNeed q).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr ((flattenNeed p).length + i) r (by
          simp only [flattenNeed]; rw [List.getElem?_append_right (by omega)]; simpa using hi)
        rw [this, List.getElem?_append_right (by omega)]; simp [l1]
  | Need.both x p q, s, a, R, h => by
    cases s with
    | atom _ => simp [needToOrd, SkaModel.split] at h
    | cell u v =>
      simp only [needToOrd, SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a1, h1, a2, h2, rfl⟩ := h
      obtain ⟨l1, hp⟩ := holds_of_splitAt p u a1 R h1
      obtain ⟨l2, hq⟩ := holds_of_splitAt q v a2 R h2
      refine ⟨by simp [flattenNeed, l1, l2], fun hr => ⟨by simpa using hr 0 x rfl, hp fun i r hi => ?_,
        hq fun i r hi => ?_⟩⟩
      · have hlt : i < (flattenNeed p).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr (i + 1) r (by
          simp only [flattenNeed, List.getElem?_cons_succ]; rw [List.getElem?_append_left hlt]; exact hi)
        rw [this, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
      · have hlt : i < (flattenNeed q).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr ((flattenNeed p).length + i + 1) r (by
          simp only [flattenNeed, List.getElem?_cons_succ]; rw [List.getElem?_append_right (by omega)]
          simpa using hi)
        rw [this, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]; simp [l1]

/-- **`+rewrite-input` numbers the inputs in order** (map path, inputs distinct, not proxies, not
numbered yet): input `i` gets `st.1 + i`; nothing else changes. -/
theorem rewriteInputGo_num {cond : Map (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat} :
    ∀ (ned : Need) (st st' : Nat × Map Nat) (x : NeedOrd),
    rewriteInputGo (rer cond proxies false ren) ned st = some (x, st') → NDist ned →
    (∀ y, NMem ned y → HoonMap.get cond y = none) → (∀ y, NMem ned y → HoonMap.get st.2 y = none) →
    st'.1 = st.1 + (flattenNeed ned).length ∧
    (∀ (i r : Nat), (flattenNeed ned)[i]? = some r → HoonMap.get st'.2 r = some (st.1 + i)) ∧
    (∀ a, ¬ NMem ned a → HoonMap.get st'.2 a = HoonMap.get st.2 a)
  | Need.none, st, st', x, h, _, _, _ => by
    simp only [rewriteInputGo, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨by simp [flattenNeed], fun i r h => by simp [flattenNeed] at h, fun _ _ => rfl⟩
  | Need.this r, st, st', x, h, _, hc, hs => by
    have hu : (if proxies then unproxy cond r else r) = r := by
      split <;> simp [Comp.unproxy_none (hc r rfl)]
    simp only [rewriteInputGo, bind, StateT.bind, pure, StateT.pure, rer, hu, Bool.false_eq_true, if_false,
      hs r rfl, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨by simp [flattenNeed], fun i r' hi => ?_, fun a ha => ?_⟩
    · simp only [flattenNeed] at hi
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simp [HoonMap.get_put]
      | succ i => simp at hi
    · simp only [NMem] at ha; simp [HoonMap.get_put, ha]
  | Need.pair p q, st, st', x, h, ⟨dp, dq, d⟩, hc, hs => by
    simp only [rewriteInputGo, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨x1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨x2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    obtain ⟨e1, n1, f1⟩ := rewriteInputGo_num p st st1 x1 h1 dp (fun y hy => hc y (Or.inl hy))
      (fun y hy => hs y (Or.inl hy))
    obtain ⟨e2, n2, f2⟩ := rewriteInputGo_num q st1 st2 x2 h2 dq (fun y hy => hc y (Or.inr hy))
      (fun y hy => by rw [f1 y (fun hp => d y hp hy)]; exact hs y (Or.inr hy))
    refine ⟨by simp [flattenNeed, e2, e1]; omega, fun i r hi => ?_, fun a ha => ?_⟩
    · simp only [flattenNeed] at hi
      by_cases hl : i < (flattenNeed p).length
      · rw [List.getElem?_append_left hl] at hi
        have hm : NMem p r := (mem_flatten p r).mp (List.mem_of_getElem? hi)
        rw [f2 r (d r hm), n1 i r hi]
      · rw [List.getElem?_append_right (by omega)] at hi
        rw [n2 _ r hi, e1]; congr 1; omega
    · simp only [NMem, not_or] at ha
      rw [f2 a ha.2, f1 a ha.1]
  | Need.both r p q, st, st', x, h, ⟨dp, dq, d, dr1, dr2⟩, hc, hs => by
    have hu : (if proxies then unproxy cond r else r) = r := by
      split <;> simp [Comp.unproxy_none (hc r (Or.inl rfl))]
    simp only [rewriteInputGo, bind, StateT.bind, pure, StateT.pure, rer, hu, Bool.false_eq_true, if_false,
      hs r (Or.inl rfl), Option.bind_some] at h
    obtain ⟨⟨x1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨x2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    obtain ⟨e1, n1, f1⟩ := rewriteInputGo_num p _ st1 x1 h1 dp (fun y hy => hc y (Or.inr (Or.inl hy)))
      (fun y hy => by
        simp only [HoonMap.get_put, if_neg (show y ≠ r from fun e => dr1 (e ▸ hy))]
        exact hs y (Or.inr (Or.inl hy)))
    obtain ⟨e2, n2, f2⟩ := rewriteInputGo_num q st1 st2 x2 h2 dq (fun y hy => hc y (Or.inr (Or.inr hy)))
      (fun y hy => by
        rw [f1 y (fun hp => d y hp hy)]
        simp only [HoonMap.get_put, if_neg (show y ≠ r from fun e => dr2 (e ▸ hy))]
        exact hs y (Or.inr (Or.inr hy)))
    simp only at e1
    refine ⟨by simp [flattenNeed, e2, e1]; omega, fun i r' hi => ?_, fun a ha => ?_⟩
    · simp only [flattenNeed] at hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        rw [f2 r dr2, f1 r dr1]; simp [HoonMap.get_put]
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        by_cases hl : i < (flattenNeed p).length
        · rw [List.getElem?_append_left hl] at hi
          have hm : NMem p r' := (mem_flatten p r').mp (List.mem_of_getElem? hi)
          rw [f2 r' (d r' hm), n1 i r' hi]; congr 1; omega
        · rw [List.getElem?_append_right (by omega)] at hi
          rw [n2 _ r' hi, e1]; congr 1; omega
    · simp only [NMem, not_or] at ha
      rw [f2 a ha.2.2, f1 a ha.2.1]
      simp [HoonMap.get_put, ha.1]

end

#check @nodup_flatten
#check @regsAt
#check @get_regsAt_not
#check @get_regsAt_mem
#check @holds_of_splitAt
#check @rewriteInputGo_num

section
variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **Entering what `+to-straight` makes, on the map path** (`toStraightF_entryU` where the inputs are
not a run): for distinct inputs that are not proxies, entering `c'` on the arguments `split` takes out
of `s` does what the unproxied block `o` does in `c` from registers that hold `s` as `ned` asks. -/
theorem toStraightF_entryMap {ρ : Nat → Nat} {cond : Map (Nat × List Nat)} {blocks : Map Blob}
    {c : Straight Map} {ned : Need} {o : Nat} {c' : Straight Map} (h : toStraightF cond blocks ned o = some c')
    (hrun : isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0 = false)
    (dn : NDist ned) (hcn : ∀ y, NMem ned y → HoonMap.get cond y = none)
    (hdb : DownRk ρ blocks) (hd : DownRk ρ c.blocks)
    (hag : ∀ k, k ≠ o → HoonMap.get c.blocks k = (HoonMap.get blocks k).map (unproxyBlob cond)) :
    c'.need = needToOrd ned ∧ ∃ start, HoonMap.get blocks o = some start ∧
      ∀ (lib : Lib) {σ : Type} (O : Oracle σ) (st : σ) (s : Noun) (args : List Noun) (t : Trace) (gul : Noun),
        SkaModel.split c'.need s = some args → ∃ R : Map (Option Noun), HoldsN ned R s ∧
          execEntry lib O st c' args t gul = execBlob lib O c gul st R t (unproxyBlob cond start) [] := by
  have hpx : pux cond (hasProxies cond) = unproxy cond := by
    funext r
    cases hp : hasProxies cond
    · simp only [pux, Bool.false_eq_true, if_false, Comp.unproxy_none (hasProxies_none hp r)]
    · rfl
  unfold toStraightF at h
  simp only [hrun, Bool.false_and, Bool.false_eq_true, if_false] at h
  cases hst : HoonMap.get blocks o with
  | none => rw [hst] at h; cases h
  | some start =>
  rw [hst, Option.bind_some] at h
  obtain ⟨⟨input, st0⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨new, h2, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold rewriteInput at hx
  simp only [if_true] at hx
  have hin : input = needToOrd ned := rewriteInputGo_need _ ned _ _ _ hx
  obtain ⟨-, num, -⟩ := rewriteInputGo_num ned _ _ _ hx dn hcn (fun _ _ => HoonMap.get_empty _)
  have h0 : RenInj st0 := rk_rewriteInputGo (rk_rer _ _ _ _) _ _ _ _
    ⟨(fun a b v ha => by rw [HoonMap.get_empty] at ha; cases ha),
      (fun a v ha => by rw [HoonMap.get_empty] at ha; cases ha)⟩ hx
  obtain ⟨G, hG, hGst, hk⟩ := mapBlocks_ren h0 h2
  rw [hpx] at hk
  have hGi : ∀ (i r : Nat), (flattenNeed ned)[i]? = some r → G r = i := fun i r hi => by
    have := hGst r _ (num i r hi); simpa using this
  refine ⟨hin, start, rfl, ?_⟩
  intro lib σ O st s args t gul hsp
  simp only at hsp
  rw [hin] at hsp
  obtain ⟨hlen, hholds⟩ := holds_of_splitAt ned s args (regsAt (Map := Map) (flattenNeed ned) args) hsp
  have hR : ∀ (i r : Nat), (flattenNeed ned)[i]? = some r →
      HoonMap.get (regsAt (Map := Map) (flattenNeed ned) args) r = args[i]?.map some :=
    get_regsAt_mem _ _ (nodup_flatten ned dn) hlen.symm
  have hren : RenRel G (regsAt (Map := Map) (flattenNeed ned) args) (regsOf args) := by
    intro r
    by_cases hm : r ∈ flattenNeed ned
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      have hil : i < args.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
      rw [hGi i r hi, hR i r hi]
      simp only [regsOf, get_regsFrom, HoonMap.get_empty]
      rw [if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
    · rw [get_regsAt_not _ _ r hm]
      have hge : args.length ≤ G r := by
        refine Nat.le_of_not_lt fun hlt => hm ?_
        have hlt' : G r < (flattenNeed ned).length := by omega
        have e := hGi _ _ (List.getElem?_eq_getElem hlt')
        rw [← hG _ _ e]; exact List.getElem_mem hlt'
      simp only [regsOf, get_regsFrom, HoonMap.get_empty]
      rw [if_neg (by omega)]
  refine ⟨regsAt (Map := Map) (flattenNeed ned) args, hholds fun i r hi => ?_, ?_⟩
  · simp only [SkaModel.read, hR i r hi]; cases args[i]? <;> rfl
  have ho1 : 1 ≤ o := (hdb o start hst).1
  have hrk := rankDown_start hdb hst
  generalize hbs : HoonMap.put (HoonMap.del blocks o) 0 start = bs at h2 hk hrk
  generalize hbs' : HoonMap.put (HoonMap.del c.blocks o) 0 (unproxyBlob cond start) = bs'
  have hb : ∀ k, HoonMap.get bs' k = (HoonMap.get bs k).map (renBlob (unproxy cond)) := by
    intro k
    rw [← hbs', ← hbs]
    simp only [HoonMap.get_put, HoonMap.get_del]
    by_cases k0 : k = 0
    · simp [k0, unproxyBlob]
    · by_cases ko : k = o
      · simp [ko, show o ≠ 0 by omega]
      · simp only [k0, ko, if_false, hag k ko]; rfl
  have K : ∀ k b', HoonMap.get bs' k = some b' → (k = 0 ∨ bypassable true b' = false) →
      ∃ fin', chaseFin bs' G b'.fin = some fin' ∧ HoonMap.get new k = some (renB G b' fin') := by
    intro k b' hk' hby
    rw [hb] at hk'
    obtain ⟨b, hb0, rfl⟩ := Option.map_eq_some_iff.mp hk'
    rw [bypassable_ren] at hby
    obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp ((mapBlocks_out _ h2).2 k b hb0 hby)
    obtain ⟨b0, hb00, hkb⟩ := hk k b1 hb1
    rw [hb0] at hb00; cases hb00
    rw [← keepBlock_ren hrk hb G k b] at hkb
    unfold keepBlock at hkb
    have hnb : ¬ (k ≠ 0 ∧ bypassable true (renBlob (unproxy cond) b) = true) := by
      rw [bypassable_ren]; rcases hby with e | e <;> simp [e]
    rw [if_neg hnb] at hkb
    obtain ⟨fin', hf, e⟩ := Option.map_eq_some_iff.mp hkb
    cases e
    exact ⟨fin', hf, hb1⟩
  have hsim : Sim c ⟨input, countArgs input, new⟩ bs' G o ρ := by
    refine ⟨hG, hd, fun k h0 hk => ?_, ?_, fun k b hb' hk hby => ?_⟩
    · simp [← hbs', HoonMap.get_put, HoonMap.get_del, h0, hk]
    · simp [← hbs', HoonMap.get_put, HoonMap.get_del, show o ≠ 0 by omega]
    · have hk0 : k ≠ 0 := by have := (hd k b hb').1; omega
      have hbs1 : HoonMap.get bs' k = some b := by
        simp [← hbs', HoonMap.get_put, HoonMap.get_del, hk0, hk, hb']
      exact K k b hbs1 (Or.inr hby)
  have hbs0 : HoonMap.get bs' 0 = some (unproxyBlob cond start) := by simp [← hbs', HoonMap.get_put]
  obtain ⟨fin', hf, hget⟩ := K 0 _ hbs0 (Or.inl rfl)
  simp only [execEntry, hget, Option.bind_some]
  refine (sim_block hsim lib O gul (ρ o) _ (fun j hj => ?_) fin' hf st _ _ t [] hren).symm
  simp only [unproxyBlob, renBlob, finJumps_renFin, List.mem_map] at hj
  obtain ⟨j0, hj0, rfl⟩ := hj
  exact (hdb o start hst).2 j0 hj0

end

#check @toStraightF_entryMap
#print axioms toStraightF_entryMap

section
variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`SoftEntry` from the state the final pass leaves** (both paths of `+to-straight`): the entry
need's registers distinct and not proxies, the blocks going down in a rank, and the blocks
`+coerce-soft` emitted unchanged by the unproxying.  The program is the unproxied blocks. -/
theorem softEntry_of {lib : Lib} {ρ : Nat → Nat} {g g' : Comp.Gen Map} {nd : Need} {first : Nat}
    {c' : Straight Map} (h : toStraightF g'.cond g'.blocks nd first = some c') (dn : NDist nd)
    (hcn : ∀ y, NMem nd y → HoonMap.get g'.cond y = none) (hD : DownRk ρ g'.blocks)
    (hU : ∀ k, g.bo ≤ k → k < g'.bo →
      (HoonMap.get g'.blocks k).map (unproxyBlob g'.cond) = HoonMap.get g'.blocks k) :
    SoftEntry lib g g' nd first c' := by
  intro σ O st x args t gul hsp
  let c : Straight Map := ⟨NeedOrd.none, 0, mapVals (unproxyBlob g'.cond) g'.blocks⟩
  have hag' : ∀ k, HoonMap.get c.blocks k = (HoonMap.get g'.blocks k).map (unproxyBlob g'.cond) :=
    fun k => get_mapVals _ _ _
  have Dc : DownRk ρ c.blocks := by
    intro k b hk
    rw [hag'] at hk
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact downRk_unproxy _ (hD k b0 hb0)
  have E : ∃ start, HoonMap.get g'.blocks first = some start ∧ ∃ R : Map (Option Noun), HoldsN nd R x ∧
      execEntry lib O st c' args t gul = execBlob lib O c gul st R t (unproxyBlob g'.cond start) [] := by
    cases hr : isRun (flattenNeed nd) ((flattenNeed nd).headD 0) 0
    · obtain ⟨_, start, hst, he⟩ := toStraightF_entryMap h hr dn hcn hD Dc (fun k _ => hag' k)
      exact ⟨start, hst, he lib O st x args t gul hsp⟩
    · obtain ⟨_, start, hst, he⟩ := toStraightF_entryU h hr hD Dc (fun k _ => hag' k)
      exact ⟨start, hst, he lib O st x args t gul hsp⟩
  obtain ⟨start, hst, R, hR, he⟩ := E
  refine ⟨c, R, hR, fun k h1 h2 => by rw [hag', hU k h1 h2], ?_⟩
  rw [he, goJ_jmp0 R t first _ (by rw [hag', hst]; rfl)]

/-- **F1 `FallRun` AS A THEOREM** over the state the final pass leaves: the straight `c'` that
`+to-straight` makes of what `+coerce-soft` returns runs, at every subject the plain need `needToOrd ned`
does not split, as the oracle's call of the bell by subject on `rebuild c'.need b.less x`.  The
premises are facts of the compile state: the code's need distinct and below the registers
(`dn`, `hl`), not dropping (`hd`), the entry need distinct and free of proxies (`dnd`, `hcn`), the
blocks going down in a rank (`hD`), and the blocks `+coerce-soft` emitted unchanged by unproxying
(`hU`). -/
theorem fallRun_of {lib : Lib} {ρ : Nat → Nat} {b : Bell} {rin : Option Noun} {np : NeedOrd} {ned nd : Need}
    {o first : Nat} {g g' : Comp.Gen Map} {c' : Straight Map}
    (h : coerceSoftM b rin np ned o g = some ((nd, first), g'))
    (hs : toStraightF g'.cond g'.blocks nd first = some c')
    (hd : g.drop = false) (dn : NDist ned) (hl : ∀ y, NMem ned y → y < g.re)
    (dnd : NDist nd) (hcn : ∀ y, NMem nd y → HoonMap.get g'.cond y = none) (hD : DownRk ρ g'.blocks)
    (hU : ∀ k, g.bo ≤ k → k < g'.bo →
      (HoonMap.get g'.blocks k).map (unproxyBlob g'.cond) = HoonMap.get g'.blocks k) :
    FallRun lib b (needToOrd ned) c' :=
  fallRun_of_entry h hd dn hl (toStraightF_need _ _ _ _ _ hs) (softEntry_of hs dnd hcn hD hU)

end

#check @softEntry_of
#check @fallRun_of
#print axioms softEntry_of
#print axioms fallRun_of

end Glue
end SkaModel
end Formalization
