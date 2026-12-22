import lemmas.Total.KerfOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Replacing the prefixes of the blocks of a graph (track TOT, run twenty-one)

The view `preView nex s` of what the walk of `+compile-unary` hands back (`PreOpt.lean`) is the block graph of the
walk with the need met by FILLS: an immediate into each register of the need, in front of the block of that part
of the need, and a block 0 that fills the sure need.  `+kerf` meets the need by OPS that take the subject apart:
in front of the same blocks it puts ops that define the same registers and new ones, and read the register of the
subject or a register that an earlier op of the same prefix defines; and its entry block is at the label `bo-gen`,
not at 0.

`pref_inv`: for two graphs `V` (entry 0) and `K` (entry `o`) that are so related (`Pref`), the four path clauses of
`V` with nothing given from outside give the four path clauses of `K` with the one register `sub` given.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## The labels 0 and `o` swapped -/

/-- The labels with 0 and `o` swapped. -/
def swL (o k : Nat) : Nat := if k = 0 then o else if k = o then 0 else k

theorem swL_zero (o : Nat) : swL o 0 = o := by simp [swL]

theorem swL_self (o : Nat) : swL o o = 0 := by
  unfold swL
  by_cases h : o = 0 <;> simp [h]

theorem swL_other {o k : Nat} (h0 : k ≠ 0) (ho : k ≠ o) : swL o k = k := by simp [swL, h0, ho]

theorem swL_swL (o k : Nat) : swL o (swL o k) = k := by
  by_cases h0 : k = 0
  · subst h0; rw [swL_zero, swL_self]
  · by_cases ho : k = o
    · subst ho; rw [swL_self, swL_zero]
    · rw [swL_other h0 ho, swL_other h0 ho]

theorem swL_inj {o k k' : Nat} (h : swL o k = swL o k') : k = k' := by
  rw [← swL_swL o k, h, swL_swL]

/-! ## Reads and definitions of a block with a prefix -/

theorem readAt_iff {b : Blob} {i r : Nat} :
    ReadAt b i r ↔ (∃ op, b.body[i]? = some op ∧ r ∈ aliasReads op) ∨ (i = b.body.length ∧ r ∈ finRegs b.fin) := by
  unfold ReadAt
  rw [List.head?_drop]
  cases b.body[i]? <;> simp

/-- A read of a block with a prefix is a read of an op of the prefix, or a read behind it, which is there
behind any other prefix. -/
theorem readAt_pref {par : List Nat} {p body : List Pole} {fin : Termin} {i r : Nat}
    (h : ReadAt ⟨par, p ++ body, fin⟩ i r) :
    (∃ op, p[i]? = some op ∧ r ∈ aliasReads op) ∨
      (p.length ≤ i ∧ ∀ q : List Pole, ReadAt ⟨par, q ++ body, fin⟩ (i - p.length + q.length) r) := by
  rw [readAt_iff] at h
  by_cases hi : i < p.length
  · rcases h with ⟨op, hop, hr⟩ | ⟨e, -⟩
    · exact Or.inl ⟨op, by rw [← hop]; exact (List.getElem?_append_left hi).symm, hr⟩
    · have e' : i = p.length + body.length := by simpa using e
      omega
  · have hle : p.length ≤ i := by omega
    refine Or.inr ⟨hle, fun q => ?_⟩
    rw [readAt_iff]
    rcases h with ⟨op, hop, hr⟩ | ⟨e, hr⟩
    · refine Or.inl ⟨op, ?_, hr⟩
      have h1 : (p ++ body)[i]? = body[i - p.length]? := List.getElem?_append_right hle
      have h2 : (q ++ body)[i - p.length + q.length]? = body[i - p.length + q.length - q.length]? :=
        List.getElem?_append_right (by omega)
      show (q ++ body)[i - p.length + q.length]? = some op
      rw [h2, Nat.add_sub_cancel, ← h1]
      exact hop
    · refine Or.inr ⟨?_, hr⟩
      have e' : i = p.length + body.length := by simpa using e
      show i - p.length + q.length = (q ++ body).length
      rw [List.length_append]; omega

theorem mem_blockDefs {par : List Nat} {p body : List Pole} {fin : Termin} {r : Nat} :
    r ∈ blockDefs ⟨par, p ++ body, fin⟩ ↔ r ∈ par ∨ r ∈ dsts p ∨ r ∈ dsts body := by
  simp [blockDefs, dsts, List.filterMap_append]

theorem mem_dsts_take {l : List Pole} {i r : Nat} (h : r ∈ dsts (l.take i)) : r ∈ dsts l := by
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
  exact List.mem_filterMap.2 ⟨op, List.mem_of_mem_take hop, hd⟩

theorem mem_dsts_take_append {p body : List Pole} {i r : Nat} :
    r ∈ dsts ((p ++ body).take i) ↔ r ∈ dsts (p.take i) ∨ r ∈ dsts (body.take (i - p.length)) := by
  rw [List.take_append, dsts_append, List.mem_append]

/-- A destination of a list of ops is the destination of one of its ops. -/
theorem dsts_site {l : List Pole} {r : Nat} (h : r ∈ dsts l) :
    ∃ i op, l[i]? = some op ∧ aliasDst op = some r ∧ i < l.length := by
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hop
  exact ⟨i, op, by rw [List.getElem?_eq_getElem hi, e], hd, hi⟩

theorem site_dsts {l : List Pole} {i r : Nat} {op : Pole} (h : l[i]? = some op) (hd : aliasDst op = some r) :
    r ∈ dsts l :=
  List.mem_filterMap.2 ⟨op, List.mem_of_getElem? h, hd⟩

theorem gDefSite_defd {G : BG} {r : Nat} {s : Nat × Option Nat} (h : GDefSite G r s) : GDefd G r := by
  obtain ⟨x, si⟩ := s
  cases si with
  | none =>
    obtain ⟨b, hb, hr⟩ := h
    exact ⟨x, b, hb, List.mem_append_left _ hr⟩
  | some i =>
    obtain ⟨b, op, hb, hop, hd⟩ := h
    exact ⟨x, b, hb, List.mem_append_right _ (site_dsts hop hd)⟩

/-! ## The relation of the two graphs -/

/-- **`K` is `V` with other prefixes and the entry moved from 0 to `o`.**  The block of `V` at `k` has the body
`pv k ++ body`, the block of `K` at the swapped label has `pk k ++ body`, and the same parameters and end.  The ops
of `pk k` define every register that `pv k` defines, each register once; what else they define is defined nowhere
in `V` and in no other prefix; each reads `sub` or a destination of an earlier op of `pk k`; `sub` is defined
nowhere. -/
structure Pref (V K : BG) (o sub : Nat) (pv pk : Nat → List Pole) : Prop where
  blk : ∀ k b, V k = some b → ∃ body, b.body = pv k ++ body ∧ K (swL o k) = some ⟨b.par, pk k ++ body, b.fin⟩
  non : ∀ k, V k = none → K (swL o k) = none
  tgt : ∀ k b j, V k = some b → j ∈ getJmps b.fin → j.there ≠ 0 ∧ j.there ≠ o
  keep : ∀ k x, x ∈ dsts (pv k) → x ∈ dsts (pk k)
  nd : ∀ k, (dsts (pk k)).Nodup
  new : ∀ k x, x ∈ dsts (pk k) → x ∈ dsts (pv k) ∨ ¬ GDefd V x
  uniq : ∀ k k' x, x ∈ dsts (pk k) → x ∈ dsts (pk k') → ¬ GDefd V x → k = k'
  rd : ∀ k, RdP (· = sub) (pk k)
  src : ¬ GDefd V sub ∧ ∀ k, sub ∉ dsts (pk k)

section
variable {V K : BG} {o sub : Nat} {pv pk : Nat → List Pole}

theorem Pref.kinv' (h : Pref V K o sub pv pk) {k : Nat} {b' : Blob} (hb : K (swL o k) = some b') :
    ∃ b body, V k = some b ∧ b.body = pv k ++ body ∧ b' = ⟨b.par, pk k ++ body, b.fin⟩ := by
  cases hv : V k with
  | none => have := h.non _ hv; rw [hb] at this; cases this
  | some b =>
    obtain ⟨body, e, hk⟩ := h.blk _ b hv
    rw [hb] at hk
    exact ⟨b, body, rfl, e, Option.some.inj hk⟩

theorem Pref.kinv (h : Pref V K o sub pv pk) {x : Nat} {b' : Blob} (hb : K x = some b') :
    ∃ b body, V (swL o x) = some b ∧ b.body = pv (swL o x) ++ body ∧
      b' = ⟨b.par, pk (swL o x) ++ body, b.fin⟩ :=
  h.kinv' (k := swL o x) (by rw [swL_swL]; exact hb)

theorem Pref.swT (h : Pref V K o sub pv pk) {k : Nat} {b : Blob} {j : Jmp} (hb : V k = some b)
    (hj : j ∈ getJmps b.fin) : swL o j.there = j.there :=
  swL_other (h.tgt k b j hb hj).1 (h.tgt k b j hb hj).2

theorem Pref.fromVK (h : Pref V K o sub pv pk) {x z : Nat} (hf : GFrom V x z) : GFrom K (swL o x) (swL o z) := by
  induction hf with
  | refl x => exact GFrom.refl _
  | step hb hj _ ih =>
    obtain ⟨body, -, hk⟩ := h.blk _ _ hb
    rw [h.swT hb hj] at ih
    exact GFrom.step hk hj ih

theorem Pref.fromKV (h : Pref V K o sub pv pk) {x z : Nat} (hf : GFrom K x z) : GFrom V (swL o x) (swL o z) := by
  induction hf with
  | refl x => exact GFrom.refl _
  | step hb hj _ ih =>
    obtain ⟨b, body, hv, -, rfl⟩ := h.kinv hb
    rw [h.swT hv hj] at ih
    exact GFrom.step hv hj ih

theorem Pref.pathKV (h : Pref V K o sub pv pk) {l : List Nat} (hp : GPath K o l) :
    ∃ l', GPath V 0 l' ∧ l = l'.map (swL o) := by
  induction hp with
  | start => exact ⟨[0], GPath.start, by simp [swL_zero]⟩
  | step _ hb hj ih =>
    obtain ⟨l', hl', e⟩ := ih
    cases l' with
    | nil => simp at e
    | cons xv p' =>
      simp only [List.map_cons, List.cons.injEq] at e
      obtain ⟨ex, ep⟩ := e
      subst ex
      obtain ⟨b, body, hv, -, rfl⟩ := h.kinv' hb
      exact ⟨_ :: xv :: p', GPath.step hl' hv hj, by simp [h.swT hv hj, ep]⟩

theorem Pref.defdVK (h : Pref V K o sub pv pk) {r : Nat} (hd : GDefd V r) : GDefd K r := by
  obtain ⟨k, b, hb, hr⟩ := hd
  obtain ⟨body, e, hk⟩ := h.blk _ b hb
  refine ⟨_, _, hk, ?_⟩
  have hr' : r ∈ blockDefs ⟨b.par, pv k ++ body, b.fin⟩ := by
    have : blockDefs b = blockDefs ⟨b.par, pv k ++ body, b.fin⟩ := by simp [blockDefs, e]
    rw [← this]; exact hr
  rcases mem_blockDefs.1 hr' with h1 | h1 | h1
  · exact mem_blockDefs.2 (Or.inl h1)
  · exact mem_blockDefs.2 (Or.inr (Or.inl (h.keep k r h1)))
  · exact mem_blockDefs.2 (Or.inr (Or.inr h1))

theorem Pref.defdKV (h : Pref V K o sub pv pk) {r : Nat} (hd : GDefd K r) : GDefd V r ∨ ∃ k, r ∈ dsts (pk k) := by
  obtain ⟨x, b', hb, hr⟩ := hd
  obtain ⟨b, body, hv, e, rfl⟩ := h.kinv hb
  have dv : ∀ r, r ∈ blockDefs ⟨b.par, pv (swL o x) ++ body, b.fin⟩ → GDefd V r := fun r hr => by
    refine ⟨_, b, hv, ?_⟩
    have : blockDefs b = blockDefs ⟨b.par, pv (swL o x) ++ body, b.fin⟩ := by simp [blockDefs, e]
    rw [this]; exact hr
  rcases mem_blockDefs.1 hr with h1 | h1 | h1
  · exact Or.inl (dv r (mem_blockDefs.2 (Or.inl h1)))
  · exact Or.inr ⟨_, h1⟩
  · exact Or.inl (dv r (mem_blockDefs.2 (Or.inr (Or.inr h1))))

/-- A definition site of `K` is an op of a prefix, or a definition site of `V` (the op behind the prefix moved by
the difference of the lengths). -/
theorem Pref.site (h : Pref V K o sub pv pk) {r : Nat} {s : Nat × Option Nat} (hs : GDefSite K r s) :
    (∃ i op, s.2 = some i ∧ (pk (swL o s.1))[i]? = some op ∧ aliasDst op = some r) ∨
      (GDefSite V r (swL o s.1, s.2.map fun i => i - (pk (swL o s.1)).length + (pv (swL o s.1)).length) ∧
        ∀ i, s.2 = some i → (pk (swL o s.1)).length ≤ i) := by
  obtain ⟨x, si⟩ := s
  cases si with
  | none =>
    obtain ⟨b', hb, hr⟩ := hs
    obtain ⟨b, body, hv, e, rfl⟩ := h.kinv hb
    exact Or.inr ⟨⟨b, hv, hr⟩, fun i hi => by cases hi⟩
  | some i =>
    obtain ⟨b', op, hb, hop, hd⟩ := hs
    obtain ⟨b, body, hv, e, rfl⟩ := h.kinv hb
    have hop' : (pk (swL o x) ++ body)[i]? = some op := hop
    by_cases hi : i < (pk (swL o x)).length
    · exact Or.inl ⟨i, op, rfl, by rw [← hop']; exact (List.getElem?_append_left hi).symm, hd⟩
    · have hle : (pk (swL o x)).length ≤ i := by omega
      refine Or.inr ⟨⟨b, op, hv, ?_, hd⟩, fun i' hi' => by cases hi'; exact hle⟩
      rw [e]
      have h1 : (pk (swL o x) ++ body)[i]? = body[i - (pk (swL o x)).length]? := List.getElem?_append_right hle
      have h2 : (pv (swL o x) ++ body)[i - (pk (swL o x)).length + (pv (swL o x)).length]? =
          body[i - (pk (swL o x)).length + (pv (swL o x)).length - (pv (swL o x)).length]? :=
        List.getElem?_append_right (by omega)
      rw [h2, Nat.add_sub_cancel, ← h1]
      exact hop'

/-- A destination of the prefix `pv k` of a block of `V` is a definition site of `V` inside that prefix. -/
theorem Pref.vsite (h : Pref V K o sub pv pk) {k : Nat} {b : Blob} {body : List Pole} (hv : V k = some b)
    (e : b.body = pv k ++ body) {r : Nat} (hr : r ∈ dsts (pv k)) :
    ∃ iv, iv < (pv k).length ∧ GDefSite V r (k, some iv) := by
  obtain ⟨iv, op, hop, hd, hlt⟩ := dsts_site hr
  exact ⟨iv, hlt, b, op, hv, by rw [e, List.getElem?_append_left hlt]; exact hop, hd⟩

/-- **The prefix-replacement lemma.**  The four path clauses of `V` entered at 0 with nothing given give those of
`K` entered at `o` with `sub` given. -/
theorem pref_inv (h : Pref V K o sub pv pk) (hI : GInv (fun _ => False) V 0) : GInv (· = sub) K o := by
  have from0 : ∀ {x : Nat}, GFrom K o x → GFrom V 0 (swL o x) := fun hx => by
    have := h.fromKV hx
    rwa [swL_self] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- down
    intro y b' j hb hj r hr z bz hz hbz
    obtain ⟨b, body, hv, -, rfl⟩ := h.kinv hb
    obtain ⟨bzv, bodyz, hvz, -, rfl⟩ := h.kinv hbz
    have hz' := h.fromKV hz
    rw [h.swT hv hj] at hz'
    exact hI.down _ b j hv hj r hr _ bzv hz' hvz
  · -- first
    intro x p b' hp hb i r hr hdef
    obtain ⟨l', hl', el⟩ := h.pathKV hp
    cases l' with
    | nil => simp at el
    | cons xv p' =>
      simp only [List.map_cons, List.cons.injEq] at el
      obtain ⟨ex, ep⟩ := el
      subst ex
      obtain ⟨b, body, hv, e, rfl⟩ := h.kinv' hb
      rcases readAt_pref hr with ⟨op, hop, hrd⟩ | ⟨hle, hq⟩
      · rcases (h.rd xv).get i op hop r hrd with hs | hd
        · have hs' : r = sub := hs
          subst hs'
          rcases h.defdKV hdef with h1 | ⟨k, h1⟩
          · exact absurd h1 h.src.1
          · exact absurd h1 (h.src.2 k)
        · exact Or.inr (Or.inl (mem_dsts_take_append.2 (Or.inl hd)))
      · have hrv : ReadAt b (i - (pk xv).length + (pv xv).length) r := by
          unfold ReadAt
          rw [e]
          exact hq (pv xv)
        have hxv : GFrom V 0 xv := gPath_from hl' _ _ rfl
        have hdv : GDefd V r := (hI.reads _ b _ r hxv hv hrv).resolve_right id
        rcases hI.first xv p' b hl' hv _ r hrv hdv with h1 | h1 | ⟨o', ho', bb, hbb, hrbb⟩
        · exact Or.inl h1
        · refine Or.inr (Or.inl ?_)
          have h1' : r ∈ dsts ((pv xv ++ body).take (i - (pk xv).length + (pv xv).length)) := by
            rw [← e]; exact h1
          rcases mem_dsts_take_append.1 h1' with h2 | h2
          · refine mem_dsts_take_append.2 (Or.inl ?_)
            rw [List.take_of_length_le hle]
            exact h.keep xv r (mem_dsts_take h2)
          · refine mem_dsts_take_append.2 (Or.inr ?_)
            rw [Nat.add_sub_cancel] at h2
            exact h2
        · refine Or.inr (Or.inr ⟨swL o o', by rw [ep]; exact List.mem_map.2 ⟨o', ho', rfl⟩, ?_⟩)
          obtain ⟨body', e', hk'⟩ := h.blk _ bb hbb
          refine ⟨_, hk', ?_⟩
          have hr' : r ∈ blockDefs ⟨bb.par, pv o' ++ body', bb.fin⟩ := by
            have : blockDefs bb = blockDefs ⟨bb.par, pv o' ++ body', bb.fin⟩ := by simp [blockDefs, e']
            rw [← this]; exact hrbb
          rcases mem_blockDefs.1 hr' with h1 | h1 | h1
          · exact mem_blockDefs.2 (Or.inl h1)
          · exact mem_blockDefs.2 (Or.inr (Or.inl (h.keep o' r h1)))
          · exact mem_blockDefs.2 (Or.inr (Or.inr h1))
  · -- once
    intro r s s' hs hsd hs' hsd'
    obtain ⟨x, si⟩ := s
    obtain ⟨x', si'⟩ := s'
    have hbx : ∃ b body, V (swL o x) = some b ∧ b.body = pv (swL o x) ++ body := by
      have : ∃ b', K x = some b' := by
        cases si with
        | none => obtain ⟨b', hb, -⟩ := hsd; exact ⟨b', hb⟩
        | some i => obtain ⟨b', op, hb, -, -⟩ := hsd; exact ⟨b', hb⟩
      obtain ⟨b', hb⟩ := this
      obtain ⟨b, body, hv, e, -⟩ := h.kinv hb
      exact ⟨b, body, hv, e⟩
    have hbx' : ∃ b body, V (swL o x') = some b ∧ b.body = pv (swL o x') ++ body := by
      have : ∃ b', K x' = some b' := by
        cases si' with
        | none => obtain ⟨b', hb, -⟩ := hsd'; exact ⟨b', hb⟩
        | some i => obtain ⟨b', op, hb, -, -⟩ := hsd'; exact ⟨b', hb⟩
      obtain ⟨b', hb⟩ := this
      obtain ⟨b, body, hv, e, -⟩ := h.kinv hb
      exact ⟨b, body, hv, e⟩
    obtain ⟨bx, bodyx, hvx, ebx⟩ := hbx
    obtain ⟨bx', bodyx', hvx', ebx'⟩ := hbx'
    have hf : GFrom V 0 (swL o x) := from0 hs
    have hf' : GFrom V 0 (swL o x') := from0 hs'
    rcases h.site hsd with ⟨i, op, es, hop, hdst⟩ | ⟨hv1, hle1⟩ <;>
      rcases h.site hsd' with ⟨i', op', es', hop', hdst'⟩ | ⟨hv2, hle2⟩
    · -- both in prefixes
      have es0 : si = some i := es
      have es0' : si' = some i' := es'
      subst es0; subst es0'
      have m1 : r ∈ dsts (pk (swL o x)) := site_dsts hop hdst
      have m2 : r ∈ dsts (pk (swL o x')) := site_dsts hop' hdst'
      have hk : swL o x = swL o x' := by
        by_cases hdv : GDefd V r
        · have n1 := (h.new _ r m1).resolve_right (fun hn => hn hdv)
          have n2 := (h.new _ r m2).resolve_right (fun hn => hn hdv)
          obtain ⟨iv, -, sv⟩ := h.vsite hvx ebx n1
          obtain ⟨iv', -, sv'⟩ := h.vsite hvx' ebx' n2
          have := hI.once r (swL o x, some iv) (swL o x', some iv') hf sv hf' sv'
          exact (Prod.mk.inj this).1
        · exact h.uniq _ _ r m1 m2 hdv
      have hxx : x = x' := swL_inj hk
      subst hxx
      rw [dsts_index (h.nd _) hop hop' hdst hdst']
    · -- a prefix and a site of `V`
      have es0 : si = some i := es
      subst es0
      have m1 : r ∈ dsts (pk (swL o x)) := site_dsts hop hdst
      have hdv : GDefd V r := gDefSite_defd hv2
      have n1 := (h.new _ r m1).resolve_right (fun hn => hn hdv)
      obtain ⟨iv, hiv, sv⟩ := h.vsite hvx ebx n1
      have := hI.once r _ _ hf sv hf' hv2
      obtain ⟨e1, e2⟩ := Prod.mk.inj this
      cases si' with
      | none => cases e2
      | some i' =>
        have hle := hle2 i' rfl
        have e3 : iv = i' - (pk (swL o x')).length + (pv (swL o x')).length := Option.some.inj e2
        rw [← e1] at e3
        omega
    · -- a site of `V` and a prefix
      have es0' : si' = some i' := es'
      subst es0'
      have m2 : r ∈ dsts (pk (swL o x')) := site_dsts hop' hdst'
      have hdv : GDefd V r := gDefSite_defd hv1
      have n2 := (h.new _ r m2).resolve_right (fun hn => hn hdv)
      obtain ⟨iv', hiv', sv'⟩ := h.vsite hvx' ebx' n2
      have := hI.once r _ _ hf hv1 hf' sv'
      obtain ⟨e1, e2⟩ := Prod.mk.inj this
      cases si with
      | none => cases e2
      | some i =>
        have hle := hle1 i rfl
        have e3 : i - (pk (swL o x)).length + (pv (swL o x)).length = iv' := Option.some.inj e2
        rw [e1] at e3
        omega
    · -- two sites of `V`
      have := hI.once r _ _ hf hv1 hf' hv2
      obtain ⟨e1, e2⟩ := Prod.mk.inj this
      have hxx : x = x' := swL_inj e1
      subst hxx
      cases si with
      | none =>
        cases si' with
        | none => rfl
        | some i' => cases e2
      | some i =>
        cases si' with
        | none => cases e2
        | some i' =>
          have hle : (pk (swL o x)).length ≤ i := hle1 i rfl
          have hle' : (pk (swL o x)).length ≤ i' := hle2 i' rfl
          have e3 : i - (pk (swL o x)).length + (pv (swL o x)).length =
              i' - (pk (swL o x)).length + (pv (swL o x)).length := Option.some.inj e2
          have : i = i' := by omega
          rw [this]
  · -- reads
    intro x b' i r hx hb hr
    obtain ⟨b, body, hv, e, rfl⟩ := h.kinv hb
    rcases readAt_pref hr with ⟨op, hop, hrd⟩ | ⟨hle, hq⟩
    · rcases (h.rd _).get i op hop r hrd with hs | hd
      · exact Or.inr hs
      · exact Or.inl ⟨x, _, hb, mem_blockDefs.2 (Or.inr (Or.inl (mem_dsts_take hd)))⟩
    · have hrv : ReadAt b (i - (pk (swL o x)).length + (pv (swL o x)).length) r := by
        unfold ReadAt
        rw [e]
        exact hq (pv (swL o x))
      rcases hI.reads _ b _ r (from0 hx) hv hrv with hd | hf
      · exact Or.inl (h.defdVK hd)
      · exact hf.elim

end

end Formalization.SkaModel.Total
