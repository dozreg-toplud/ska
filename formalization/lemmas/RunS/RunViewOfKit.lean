import lemmas.RunS.RunViewOfArg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The kit of (LIVE-REL), second part: ops put in front of a block (track V, run two, 2026-12-23)

Run one's kit (`RunViewOf.lean`) has `LiveRel.then`, `LiveRel.same`, `LiveRel.emitOf`.  This file adds the site
kind "ops in front of the target" (`+add-ops`, `+collapse-lazy-atom`), on any graph:

* `Live.front`: what is live at the head of a block that got the ops `K` in front is read by `K` before `K`
  defines it, or was live there before and is not defined by `K`.
* **`LiveRel.front`**: (LIVE-REL) of that step toward the block as the goal's target, handing back the same
  target.  Hypotheses and where a site has them: `hsame`, `hb`, `hb'` are the clause `front` of `PostN0` (or the
  `SameBut` of the site) read through the view, at a target where no entry in flight is filled; `hacy` is the
  falling rank (`TermOK`, `rank_from`); `hread` and `hdef` are what the site knows of its ops (`+add-ops` at a
  `%this` goal: one `%mov`; `+collapse-lazy-atom`: the ops of the `%lax` need).

* **`RawOnce.put`**, `BlkOnce.front`: (RAW-ONCE) of a block put at a label (`+add-ops`, `+insert-hop`, `+emir`).

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

theorem take_app_ge {α : Type} : ∀ {l₁ l₂ : List α} {i : Nat}, l₁.length ≤ i →
    (l₁ ++ l₂).take i = l₁ ++ l₂.take (i - l₁.length)
  | [], l₂, i, _ => by simp
  | a :: l, l₂, 0, h => by simp at h
  | a :: l, l₂, i + 1, h => by
    have h' : l.length ≤ i := by simpa using h
    simp [List.take_succ_cons, take_app_ge h']

theorem take_app_lt {α : Type} : ∀ {l₁ l₂ : List α} {i : Nat}, i < l₁.length → (l₁ ++ l₂).take i = l₁.take i
  | [], l₂, i, h => by simp at h
  | a :: l, l₂, 0, _ => by simp
  | a :: l, l₂, i + 1, h => by
    have h' : i < l.length := by simpa using h
    simp [List.take_succ_cons, take_app_lt h']

/-- **(K-FRONT)**: what is live at the head of a block that got the ops `K` in front. -/
theorem Live.front {G G' : BG} {o : Nat} {b : Blob} {K : List Pole} (hsame : ∀ k, k ≠ o → G' k = G k)
    (hb : G o = some b) (hb' : G' o = some ⟨b.par, K ++ b.body, b.fin⟩)
    (hacy : ∀ j ∈ getJmps b.fin, ¬ GFrom G j.there o) {r : Nat} (h : Live G' o r) :
    (∃ i op, K[i]? = some op ∧ r ∈ aliasReads op ∧ r ∉ b.par ∧ r ∉ (K.take i).filterMap aliasDst) ∨
      (Live G o r ∧ r ∉ K.filterMap aliasDst) := by
  rcases Live.inv h hb' with ⟨i, hr, hp, hd⟩ | ⟨j, hj, hl, hd⟩
  · rcases readAt_pref hr with ⟨op, hop, hro⟩ | ⟨hle, hq⟩
    · have hi : i < K.length := by
        rcases Nat.lt_or_ge i K.length with h1 | h1
        · exact h1
        · rw [List.getElem?_eq_none h1] at hop; cases hop
      refine Or.inl ⟨i, op, hop, hro, hp, ?_⟩
      have e : (K ++ b.body).take i = K.take i := take_app_lt hi
      rw [← e]; exact hd
    · have e : (K ++ b.body).take i = K ++ b.body.take (i - K.length) := take_app_ge hle
      have hd' : r ∉ (K ++ b.body.take (i - K.length)).filterMap aliasDst := by rw [← e]; exact hd
      rw [List.filterMap_append] at hd'
      have hr0 : ReadAt ⟨b.par, b.body, b.fin⟩ (i - K.length) r := by
        have := hq []
        simpa using this
      exact Or.inr ⟨Live.read hb hr0 hp (fun hm => hd' (List.mem_append_right _ hm)),
        fun hm => hd' (List.mem_append_left _ hm)⟩
  · have hd' : r ∉ b.par ++ (K ++ b.body).filterMap aliasDst := hd
    rw [List.filterMap_append] at hd'
    have hl0 : Live G j.there r :=
      (Live.under (T := fun k => k = o) (fun k hk => hsame k hk) (fun t ht => by rw [ht]; exact hacy j hj)).1 hl
    refine Or.inr ⟨Live.edge hb hj hl0 (fun hm => ?_),
      fun hm => hd' (List.mem_append_right _ (List.mem_append_left _ hm))⟩
    have hm' : r ∈ b.par ++ b.body.filterMap aliasDst := hm
    rcases List.mem_append.1 hm' with h1 | h1
    · exact hd' (List.mem_append_left _ h1)
    · exact hd' (List.mem_append_right _ (List.mem_append_right _ h1))

/-- **(K-FRONT): (LIVE-REL) of ops put in front of the goal's target** `t`, handing back the same target with the
registers `s'`: every register that `K` reads before it defines it is handed up, and every register of the goal's
sure need is defined by `K` or handed up. -/
theorem LiveRel.front {G G' : BG} {t : Nat} {b : Blob} {K : List Pole} {gs s' : List Nat}
    (hsame : ∀ k, k ≠ t → G' k = G k) (hb : G t = some b) (hb' : G' t = some ⟨b.par, K ++ b.body, b.fin⟩)
    (hacy : ∀ j ∈ getJmps b.fin, ¬ GFrom G j.there t)
    (hread : ∀ i op r, K[i]? = some op → r ∈ aliasReads op → r ∉ b.par → r ∉ (K.take i).filterMap aliasDst →
      r ∈ s')
    (hdef : ∀ r ∈ gs, r ∉ K.filterMap aliasDst → r ∈ s') : LiveRel G G' [t] gs [t] s' := by
  intro h' hh' r hr
  have e : h' = t := by simpa using hh'
  subst e
  rcases Live.front hsame hb hb' hacy hr with ⟨i, op, hop, hro, hp, hd⟩ | ⟨hl, hk⟩
  · exact Or.inl (hread i op r hop hro hp hd)
  · by_cases hg : r ∈ gs
    · exact Or.inl (hdef r hg hk)
    · exact Or.inr ⟨hg, h', List.mem_singleton.2 rfl, hl⟩

/-! ## (RAW-ONCE) of a block put at a label -/

/-- **(RAW-ONCE) of a step that puts the block `b'` at the label `o`** (over a block: `+add-ops`, the cut block of
`+insert-hop`; at a reserved label: `+emir`) and leaves the other blocks: `b'` defines a register at one place
(`h1`: the old block's `OnceAll.blk` and the new ops' destinations, distinct and apart from it), and no other block
defines a register of `b'` (`h2`: for the old definitions `OnceAll.apart`; for the new ones `NoDef` of the goal's
need, `Post.once`, or a new register, `StOK.defs`). -/
theorem RawOnce.put {s s' : GenSf TM} {o : Nat} {b' : Blob} (h : RawOnce s)
    (hg : ∀ k, HoonMap.get s'.g.blocks k = if k = o then some b' else HoonMap.get s.g.blocks k)
    (h1 : BlkOnce b')
    (h2 : ∀ r ∈ blockDefs b', ∀ k bk, k ≠ o → HoonMap.get s.g.blocks k = some bk → r ∉ blockDefs bk) :
    RawOnce s' := by
  unfold RawOnce at h ⊢
  refine onceAll_of_blocks (fun k b hb => ?_) (fun k k' b bk hne hb hbk r hr hrk => ?_)
  · rw [hg k] at hb
    by_cases hk : k = o
    · rw [if_pos hk] at hb; cases hb; exact h1
    · rw [if_neg hk] at hb; exact OnceAll.blk h hb
  · rw [hg k] at hb
    rw [hg k'] at hbk
    by_cases hk : k = o
    · rw [if_pos hk] at hb
      cases hb
      have hk' : k' ≠ o := fun e => hne (hk.trans e.symm)
      rw [if_neg hk'] at hbk
      exact h2 r hr k' bk hk' hbk hrk
    · rw [if_neg hk] at hb
      by_cases hk' : k' = o
      · rw [if_pos hk'] at hbk
        cases hbk
        exact h2 r hrk k b hk hb hr
      · rw [if_neg hk'] at hbk
        exact OnceAll.apart h hne hb hbk r hr hrk

/-- `BlkOnce` of a block that got the ops `K` in front. -/
theorem BlkOnce.front {b : Blob} {K : List Pole} (h : BlkOnce b) (hK : (K.filterMap aliasDst).Nodup)
    (hd : ∀ r ∈ K.filterMap aliasDst, r ∉ blockDefs b) : BlkOnce ⟨b.par, K ++ b.body, b.fin⟩ := by
  refine ⟨?_, fun r hr hm => ?_⟩
  · show ((K ++ b.body).filterMap aliasDst).Nodup
    rw [List.filterMap_append]
    exact List.nodup_append.2 ⟨hK, h.1, fun x hx y hy e => hd x hx (e ▸ List.mem_append_right _ hy)⟩
  · have hm' : r ∈ (K ++ b.body).filterMap aliasDst := hm
    rw [List.filterMap_append] at hm'
    rcases List.mem_append.1 hm' with h3 | h3
    · exact hd r h3 (List.mem_append_left _ hr)
    · exact h.2 r hr h3

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.Live.front
#print axioms Formalization.SkaModel.Total.LiveRel.front
#print axioms Formalization.SkaModel.Total.RawOnce.put
#print axioms Formalization.SkaModel.Total.BlkOnce.front
