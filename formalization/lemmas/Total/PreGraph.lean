import lemmas.Total.PreOpt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The clauses of a block graph through a renaming and through the chase (track TOT, run twenty, 2 c)

Two steps of `+to-straight`, each on block graphs as functions (`BG`, `lemmas/Total/PreOpt.lean`), with no map and
no fold in sight:

* **`gInv_ren`, `gLoc_ren`**: a renaming of the registers by an injective function keeps the four path clauses
  `GInv` (the registers given from outside are renamed with the rest) and the clauses `GLoc`.
* **`chased_inv`, `chased_loc`**: `Chased K F o` says that `F` is `K` behind `+chase`: the entry `o` of `K` is at
  label 0 of `F`, a block of `F` is a block of `K` with the same parameters and body, each jump of its end is the
  end of a `Chain` (a walk through blocks with no parameter and no op that end in a hop), and a block of `K` that
  defines a register is a block of `F`.  Then `F`, entered at 0, has `GInv` and `GLoc` when `K`, entered at `o`,
  has them.  A path of `F` is a path of `K` with blocks that define nothing put in (`chased_path`); a register
  that the end of a block of `F` reads is read by the end of the block of `K` or by the hop of a block passed.

Templates: `lemmas/Ska/RawInvOut.lean`, `RawInvOutMain.lean` of the old chain (not built on this head).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs jmpRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## Paths and reach -/

theorem GFrom.trans {G : BG} {x y z : Nat} (h : GFrom G x y) (h' : GFrom G y z) : GFrom G x z := by
  induction h with
  | refl => exact h'
  | step hb hj _ ih => exact GFrom.step hb hj (ih h')

theorem GFrom.snoc {G : BG} {x y : Nat} {b : Blob} {j : Jmp} (h : GFrom G x y) (hb : G y = some b)
    (hj : j ∈ getJmps b.fin) : GFrom G x j.there := h.trans (GFrom.step hb hj (GFrom.refl _))

theorem gPath_from {G : BG} {e : Nat} {l : List Nat} (h : GPath G e l) : ∀ o p, l = o :: p → GFrom G e o := by
  induction h with
  | start => intro o p e'; cases e'; exact GFrom.refl _
  | step _ hb hj ih => intro o p e'; cases e'; exact (ih _ _ rfl).snoc hb hj

theorem mem_jmpRegs {j : Jmp} {r : Nat} : r ∈ jmpRegs j ↔ some r ∈ j.args := by
  simp [jmpRegs, List.mem_filterMap]

/-- An argument of a jump of an end is a register of the end. -/
theorem finRegs_of_arg {fin : Termin} {j : Jmp} {r : Nat} (hj : j ∈ getJmps fin) (hr : some r ∈ j.args) :
    r ∈ finRegs fin := by
  have hr' := mem_jmpRegs.mpr hr
  cases fin with
  | clq s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hr']
  | eqq l q z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hr']
  | brn s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hr']
  | brz s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hr']
  | lti n s z o => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> simp [finRegs, hr']
  | hop t => simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj; subst hj; simpa [finRegs] using hr'
  | jmp a v => simp [getJmps] at hj
  | jmf a v n => simp [getJmps] at hj
  | jsp a s => simp [getJmps] at hj
  | jsf a s n => simp [getJmps] at hj
  | don s => simp [getJmps] at hj
  | bom x => simp [getJmps] at hj

/-! ## Renaming -/

/-- A block graph with every block changed. -/
def mapG (f : Blob → Blob) (G : BG) : BG := fun k => (G k).map f

/-- An injective renaming. -/
def RInj (ren : Nat → Nat) : Prop := ∀ a b, ren a = ren b → a = b

section Ren
variable {ren : Nat → Nat}

theorem aliasDst_ren (ren : Nat → Nat) (op : Pole) : aliasDst (renPole ren op) = (aliasDst op).map ren := by
  cases op <;> rfl

theorem poleRegs_ren (ren : Nat → Nat) (op : Pole) : poleRegs (renPole ren op) = (poleRegs op).map ren := by
  cases op <;> simp [poleRegs, renPole]

theorem map_erase_inj (hi : RInj ren) (l : List Nat) (d : Nat) : (l.map ren).erase (ren d) = (l.erase d).map ren := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = d
    · subst h; simp
    · have h' : ren a ≠ ren d := fun e => h (hi _ _ e)
      rw [List.map_cons, List.erase_cons, List.erase_cons]
      simp [h, h', ih]

theorem aliasReads_ren (hi : RInj ren) (op : Pole) : aliasReads (renPole ren op) = (aliasReads op).map ren := by
  unfold aliasReads
  rw [aliasDst_ren, poleRegs_ren]
  cases aliasDst op with
  | none => rfl
  | some d => exact map_erase_inj hi _ d

theorem defs_ren (ren : Nat → Nat) (l : List Pole) :
    (l.map (renPole ren)).filterMap aliasDst = (l.filterMap aliasDst).map ren := by
  induction l with
  | nil => rfl
  | cons op l ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, aliasDst_ren]
    cases aliasDst op <;> simp [ih]

theorem blockDefs_ren (ren : Nat → Nat) (b : Blob) : blockDefs (renBlob ren b) = (blockDefs b).map ren := by
  simp only [blockDefs, renBlob, List.map_append, defs_ren]

theorem getJmps_ren (ren : Nat → Nat) (t : Termin) : getJmps (renFin ren t) = (getJmps t).map (renJmp ren) := by
  cases t <;> rfl

theorem jmpRegs_ren (ren : Nat → Nat) (j : Jmp) : jmpRegs (renJmp ren j) = (jmpRegs j).map ren := by
  rcases j with ⟨args, there⟩
  simp only [jmpRegs, renJmp]
  induction args with
  | nil => rfl
  | cons a args ih => cases a <;> simp [List.filterMap_cons, ih]

theorem finRegs_ren (ren : Nat → Nat) (t : Termin) : finRegs (renFin ren t) = (finRegs t).map ren := by
  cases t <;> simp [finRegs, renFin, jmpRegs_ren]

theorem twoWay_ren (ren : Nat → Nat) (t : Termin) : twoWay (renFin ren t) = twoWay t := by
  cases t <;> rfl

theorem mem_map_inj (hi : RInj ren) {r : Nat} {l : List Nat} (h : ren r ∈ l.map ren) : r ∈ l := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp h
  rw [hi x r e] at hx; exact hx

theorem nodup_map_inj (hi : RInj ren) : ∀ {l : List Nat}, l.Nodup → (l.map ren).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => h.1 (mem_map_inj hi hm), nodup_map_inj hi h.2⟩

theorem readAt_ren (hi : RInj ren) {b : Blob} {i r' : Nat} (h : ReadAt (renBlob ren b) i r') :
    ∃ r, ReadAt b i r ∧ ren r = r' := by
  rcases h with h | ⟨hl, h⟩
  · have h1 : r' ∈ (((b.body.map (renPole ren)).drop i).head?.map aliasReads).getD [] := h
    rw [List.head?_drop, List.getElem?_map] at h1
    cases hd : b.body[i]? with
    | none => rw [hd] at h1; cases h1
    | some op =>
      rw [hd] at h1
      simp only [Option.map_some, Option.getD_some, aliasReads_ren hi] at h1
      obtain ⟨r, hr, e'⟩ := List.mem_map.mp h1
      refine ⟨r, Or.inl ?_, e'⟩
      rw [List.head?_drop, hd]
      exact hr
  · have hl' : i = b.body.length := by simpa [renBlob] using hl
    have h' : r' ∈ (finRegs b.fin).map ren := by rw [← finRegs_ren]; exact h
    obtain ⟨r, hr, e'⟩ := List.mem_map.mp h'
    exact ⟨r, Or.inr ⟨hl', hr⟩, e'⟩

theorem gFrom_ren {G : BG} {x z : Nat} (h : GFrom (mapG (renBlob ren) G) x z) : GFrom G x z := by
  induction h with
  | refl => exact GFrom.refl _
  | step hb hj _ ih =>
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hj' : _ ∈ getJmps (renFin ren b0.fin) := hj
    rw [getJmps_ren] at hj'
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj'
    exact GFrom.step hb0 hj0 ih

theorem gPath_ren {G : BG} {e : Nat} {l : List Nat} (h : GPath (mapG (renBlob ren) G) e l) : GPath G e l := by
  induction h with
  | start => exact GPath.start
  | step _ hb hj ih =>
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hj' : _ ∈ getJmps (renFin ren b0.fin) := hj
    rw [getJmps_ren] at hj'
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj'
    exact (GPath.step ih hb0 hj0 : GPath G _ (j0.there :: _))

theorem gDefd_ren (hi : RInj ren) {G : BG} {r : Nat} (h : GDefd (mapG (renBlob ren) G) (ren r)) : GDefd G r := by
  obtain ⟨o, b', hb', hr⟩ := h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  rw [blockDefs_ren] at hr
  exact ⟨o, b, hb, mem_map_inj hi hr⟩

theorem gDefd_ren' {G : BG} {r : Nat} (h : GDefd G r) : GDefd (mapG (renBlob ren) G) (ren r) := by
  obtain ⟨o, b, hb, hr⟩ := h
  exact ⟨o, renBlob ren b, by simp [mapG, hb], by rw [blockDefs_ren]; exact List.mem_map_of_mem hr⟩

theorem gDefSite_ren {G : BG} {r' : Nat} {s : Nat × Option Nat} (h : GDefSite (mapG (renBlob ren) G) r' s) :
    ∃ r, GDefSite G r s ∧ ren r = r' := by
  obtain ⟨o, i⟩ := s
  cases i with
  | none =>
    obtain ⟨b', hb', hr⟩ := h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨r, hr', e⟩ := List.mem_map.mp hr
    exact ⟨r, ⟨b, hb, hr'⟩, e⟩
  | some i =>
    obtain ⟨b', op', hb', hop, hd⟩ := h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    have hop' : (b.body.map (renPole ren))[i]? = some op' := hop
    rw [List.getElem?_map] at hop'
    obtain ⟨op, hop0, rfl⟩ := Option.map_eq_some_iff.mp hop'
    rw [aliasDst_ren] at hd
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨r, ⟨b, op, hb, hop0, hr⟩, e⟩

/-- **A renaming by an injective function keeps the four path clauses.** -/
theorem gInv_ren (hi : RInj ren) {In : Nat → Prop} {G : BG} {e : Nat} (h : GInv In G e) :
    GInv (fun r' => ∃ r, In r ∧ ren r = r') (mapG (renBlob ren) G) e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y b' j' hb' hj' r' hr' z bz' hz hbz' hmem
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨bz, hbz, rfl⟩ := Option.map_eq_some_iff.mp hbz'
    have hj'' : j' ∈ getJmps (renFin ren b.fin) := hj'
    rw [getJmps_ren] at hj''
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj''
    have hr'' : some r' ∈ j.args.map (Option.map ren) := hr'
    obtain ⟨a, ha, e'⟩ := List.mem_map.mp hr''
    cases a with
    | none => cases e'
    | some r =>
      simp only [Option.map_some, Option.some.injEq] at e'
      subst e'
      exact h.down y b j hb hj r ha z bz (gFrom_ren hz) hbz (mem_map_inj hi hmem)
  · intro o p b' hp hb' i r' hr' hd'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨r, hr, rfl⟩ := readAt_ren hi hr'
    rcases h.first o p b (gPath_ren hp) hb i r hr (gDefd_ren hi hd') with h1 | h1 | ⟨o', ho', b1, hb1, hr1⟩
    · exact Or.inl (List.mem_map_of_mem h1)
    · refine Or.inr (Or.inl ?_)
      have e' : (renBlob ren b).body.take i = (b.body.take i).map (renPole ren) := by
        simp [renBlob, List.map_take]
      rw [e', defs_ren]
      exact List.mem_map_of_mem h1
    · exact Or.inr (Or.inr ⟨o', ho', renBlob ren b1, by simp [mapG, hb1],
        by rw [blockDefs_ren]; exact List.mem_map_of_mem hr1⟩)
  · intro r' s s' hs hsd hs' hsd'
    obtain ⟨r1, h1, e1⟩ := gDefSite_ren hsd
    obtain ⟨r2, h2, e2⟩ := gDefSite_ren hsd'
    have e12 : r1 = r2 := hi _ _ (e1.trans e2.symm)
    subst e12
    exact h.once r1 s s' (gFrom_ren hs) h1 (gFrom_ren hs') h2
  · intro o b' i r' ho hb' hr'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨r, hr, rfl⟩ := readAt_ren hi hr'
    exact (h.reads o b i r (gFrom_ren ho) hb hr).imp gDefd_ren' (fun hin => ⟨r, hin, rfl⟩)

/-- **A renaming by an injective function keeps the other clauses.** -/
theorem gLoc_ren (hi : RInj ren) {G : BG} (h : GLoc G) : GLoc (mapG (renBlob ren) G) := by
  have jm : ∀ {b : Blob} {j' : Jmp}, j' ∈ getJmps (renBlob ren b).fin → ∃ j ∈ getJmps b.fin, j' = renJmp ren j := by
    intro b j' hj'
    have hj'' : j' ∈ getJmps (renFin ren b.fin) := hj'
    rw [getJmps_ren] at hj''
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj''
    exact ⟨j, hj, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o b' hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    exact nodup_map_inj hi (h.par o b hb)
  · intro o b' j' hb' h2 hj'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    have h2' : twoWay b.fin = true := by rw [← twoWay_ren ren]; exact h2
    simp [renJmp, h.two o b j hb h2' hj]
  · intro o b' j' b2' hb' hj' hb2'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨b2, hb2, rfl⟩ := Option.map_eq_some_iff.mp hb2'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    simpa [renJmp, renBlob] using h.arity o b j b2 hb hj hb2
  · intro o b' hb' n s z o' e
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    have e' : renFin ren b.fin = Termin.lti n s z o' := e
    cases hf : b.fin with
    | lti n1 s1 z1 o1 => exact h.nolti o b hb n1 s1 z1 o1 hf
    | _ => rw [hf] at e'; cases e'
  · intro o b' j' hb' hj'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    have := h.closed o b j hb hj
    obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp this
    show ((G j.there).map (renBlob ren)).isSome = true
    rw [hb2]; rfl
  · obtain ⟨ρ, hρ⟩ := h.rank
    refine ⟨ρ, fun o b' j' hb' hj' => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
    obtain ⟨j, hj, rfl⟩ := jm hj'
    exact hρ o b j hb hj

end Ren

/-! ## The chase -/

/-- The label of `K` that the label `k` of `F` stands for: the entry `o` for 0. -/
def labOf (o k : Nat) : Nat := if k = 0 then o else k

theorem labOf_zero (o : Nat) : labOf o 0 = o := by simp [labOf]

theorem labOf_pos {o k : Nat} (h : k ≠ 0) : labOf o k = k := by simp [labOf, h]

/-- **A chain of the chase**: from the jump `j` through blocks with no parameter and no op that end in a hop,
entered with no argument, to the jump `j'`.  In branch mode (`br`) the hops passed carry no argument. -/
inductive Chain (G : BG) (br : Bool) : Jmp → Jmp → Prop
  | stop (j : Jmp) : Chain G br j j
  | step {j t j' : Jmp} {b : Blob} : G j.there = some b → b.par = [] → b.body = [] → b.fin = Termin.hop t →
      j.args = [] → (br = true → t.args = []) → Chain G br t j' → Chain G br j j'

/-- **`F` is `K` behind the chase**, the entry `o` of `K` at label 0 of `F`. -/
structure Chased (K F : BG) (o : Nat) : Prop where
  blk : ∀ k b', F k = some b' → (k ≠ 0 → k ≠ o) ∧ ∃ b, K (labOf o k) = some b ∧ b'.par = b.par ∧
    b'.body = b.body ∧ twoWay b'.fin = twoWay b.fin ∧
    (∀ j' ∈ getJmps b'.fin, ∃ j ∈ getJmps b.fin, Chain K (twoWay b.fin) j j' ∧ j'.there ≠ 0 ∧
      (F j'.there).isSome = true) ∧
    (∀ r ∈ finRegs b'.fin, r ∈ finRegs b.fin ∨ ∃ j' ∈ getJmps b'.fin, some r ∈ j'.args) ∧
    (∀ n s z o', b'.fin ≠ Termin.lti n s z o')
  keep : ∀ m b, K m = some b → blockDefs b ≠ [] → ∃ k b', F k = some b' ∧ labOf o k = m

section Chase
variable {K F : BG} {o : Nat}

theorem defless {b : Blob} (hp : b.par = []) (hb : b.body = []) : blockDefs b = [] := by
  simp [blockDefs, hp, hb]

theorem hop_mem_jmps (t : Jmp) : t ∈ getJmps (Termin.hop t) := by simp [getJmps]

theorem chain_from {br : Bool} {j j' : Jmp} (h : Chain K br j j') : GFrom K j.there j'.there := by
  induction h with
  | stop j => exact GFrom.refl _
  | step hb _ _ hf _ _ _ ih => exact GFrom.step hb (by rw [hf]; exact hop_mem_jmps _) ih

theorem chain_args {j j' : Jmp} (h : Chain K true j j') : j.args = [] → j'.args = [] := by
  induction h with
  | stop j => exact id
  | step _ _ _ _ _ ht _ ih => exact fun _ => ih (ht rfl)

theorem chain_rank {ρ : Nat → Nat} (hρ : ∀ o b j, K o = some b → j ∈ getJmps b.fin → ρ j.there < ρ o) {br : Bool}
    {j j' : Jmp} (h : Chain K br j j') : ρ j'.there ≤ ρ j.there := by
  induction h with
  | stop j => exact Nat.le_refl _
  | step hb _ _ hf _ _ _ ih =>
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hρ _ _ _ hb (by rw [hf]; exact hop_mem_jmps _)))

/-- The end of a chain is its start, or the hop of a block passed. -/
theorem chain_hop {br : Bool} {j j' : Jmp} (h : Chain K br j j') :
    j' = j ∨ ∃ m bm, GFrom K j.there m ∧ K m = some bm ∧ bm.par = [] ∧ bm.body = [] ∧ bm.fin = Termin.hop j' := by
  induction h with
  | stop j => exact Or.inl rfl
  | step hb hp hbd hf _ _ _ ih =>
    rcases ih with rfl | ⟨m, bm, hfm, hbm, h1, h2, h3⟩
    · exact Or.inr ⟨_, _, GFrom.refl _, hb, hp, hbd, hf⟩
    · exact Or.inr ⟨m, bm, GFrom.step hb (by rw [hf]; exact hop_mem_jmps _) hfm, hbm, h1, h2, h3⟩

/-- A chain from the head of a path: a path to its end through blocks that define nothing; and to the block whose
hop its end is. -/
theorem chain_path {e : Nat} {br : Bool} {j j' : Jmp} (h : Chain K br j j') :
    ∀ q, GPath K e (j.there :: q) →
      (∃ q', GPath K e (j'.there :: q') ∧ ∀ x ∈ q', x ∈ q ∨ ∃ bx, K x = some bx ∧ blockDefs bx = []) ∧
      (j' = j ∨ ∃ m bm q'', GPath K e (m :: q'') ∧ K m = some bm ∧ bm.par = [] ∧ bm.body = [] ∧
        bm.fin = Termin.hop j' ∧ ∀ x ∈ q'', x ∈ q ∨ ∃ bx, K x = some bx ∧ blockDefs bx = []) := by
  induction h with
  | stop j => exact fun q hq => ⟨⟨q, hq, fun x hx => Or.inl hx⟩, Or.inl rfl⟩
  | @step j0 t0 j0' b0 hb hp hbd hf _ _ _ ih =>
    intro q hq
    have fix : ∀ (l : List Nat), (∀ x ∈ l, x ∈ j0.there :: q ∨ ∃ bx, K x = some bx ∧ blockDefs bx = []) →
        ∀ x ∈ l, x ∈ q ∨ ∃ bx, K x = some bx ∧ blockDefs bx = [] := by
      intro l hl x hx
      rcases hl x hx with hx' | hx'
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact Or.inr ⟨_, hb, defless hp hbd⟩
        · exact Or.inl hx''
      · exact Or.inr hx'
    obtain ⟨⟨q', hq', hsub⟩, hlast⟩ := ih _ (GPath.step hq hb (by rw [hf]; exact hop_mem_jmps _))
    refine ⟨⟨q', hq', fix q' hsub⟩, Or.inr ?_⟩
    rcases hlast with rfl | ⟨m, bm, q'', hq'', hbm, h1, h2, h3, hsub''⟩
    · exact ⟨_, _, q, hq, hb, hp, hbd, hf, fun x hx => Or.inl hx⟩
    · exact ⟨m, bm, q'', hq'', hbm, h1, h2, h3, fix q'' hsub''⟩

theorem chased_defs (hC : Chased K F o) {k : Nat} {b' : Blob} (hb' : F k = some b') :
    ∃ b, K (labOf o k) = some b ∧ blockDefs b' = blockDefs b := by
  obtain ⟨-, b, hb, e1, e2, -⟩ := hC.blk k b' hb'
  exact ⟨b, hb, by simp [blockDefs, e1, e2]⟩

/-- **A path of `F` is a path of `K`** with blocks that define nothing put in. -/
theorem chased_path (hC : Chased K F o) {l : List Nat} (h : GPath F 0 l) : ∀ k p', l = k :: p' →
    ∃ p, GPath K o (labOf o k :: p) ∧
      ∀ x ∈ p, (∃ k'' ∈ p', ∃ b'', F k'' = some b'' ∧ labOf o k'' = x) ∨ ∃ bx, K x = some bx ∧ blockDefs bx = [] := by
  induction h with
  | start =>
    intro k p' e
    cases e
    exact ⟨[], by rw [labOf_zero]; exact GPath.start, fun x hx => by cases hx⟩
  | @step p0 k0 b' j' _ hb' hj' ih =>
    intro k p' e
    cases e
    obtain ⟨p, hpK, hsub⟩ := ih k0 p0 rfl
    obtain ⟨-, b, hb, -, -, -, hjm, -, -⟩ := hC.blk k0 b' hb'
    obtain ⟨j, hj, hch, hne0, -⟩ := hjm j' hj'
    obtain ⟨⟨q', hq', hsub'⟩, -⟩ := chain_path hch _ (GPath.step hpK hb hj)
    refine ⟨q', by rw [labOf_pos hne0]; exact hq', fun x hx => ?_⟩
    rcases hsub' x hx with hx' | hx'
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact Or.inl ⟨k0, List.mem_cons_self, b', hb', rfl⟩
      · rcases hsub x hx'' with ⟨k'', hk'', b'', hb'', e⟩ | h
        · exact Or.inl ⟨k'', List.mem_cons_of_mem _ hk'', b'', hb'', e⟩
        · exact Or.inr h
    · exact Or.inr hx'

theorem chased_from (hC : Chased K F o) {x z : Nat} (h : GFrom F x z) : GFrom K (labOf o x) (labOf o z) := by
  induction h with
  | refl => exact GFrom.refl _
  | step hb' hj' _ ih =>
    obtain ⟨-, b, hb, -, -, -, hjm, -, -⟩ := hC.blk _ _ hb'
    obtain ⟨j, hj, hch, hne0, -⟩ := hjm _ hj'
    rw [labOf_pos hne0] at ih
    exact GFrom.step hb hj ((chain_from hch).trans ih)

theorem chased_lab_inj (hC : Chased K F o) {k k' : Nat} (hk : (F k).isSome = true) (hk' : (F k').isSome = true)
    (e : labOf o k = labOf o k') : k = k' := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hk'
  have h1 := (hC.blk k b hb).1
  have h2 := (hC.blk k' b' hb').1
  by_cases k0 : k = 0
  · by_cases k0' : k' = 0
    · rw [k0, k0']
    · rw [k0, labOf_zero, labOf_pos k0'] at e
      exact absurd e.symm (h2 k0')
  · by_cases k0' : k' = 0
    · rw [k0', labOf_zero, labOf_pos k0] at e
      exact absurd e (h1 k0)
    · rw [labOf_pos k0, labOf_pos k0'] at e
      exact e

/-- **The four path clauses behind the chase.** -/
theorem chased_inv (hC : Chased K F o) {In : Nat → Prop} (hK : GInv In K o) : GInv In F 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y b' j' hb' hj' r hr z bz' hz hbz' hmem
    obtain ⟨-, b, hb, -, -, -, hjm, -, -⟩ := hC.blk y b' hb'
    obtain ⟨j, hj, hch, hne0, -⟩ := hjm j' hj'
    obtain ⟨-, bz, hbz, epar, -⟩ := hC.blk z bz' hbz'
    have hzK : GFrom K j'.there (labOf o z) := by
      have := chased_from hC hz
      rwa [labOf_pos hne0] at this
    rw [epar] at hmem
    rcases chain_hop hch with rfl | ⟨m, bm, -, hbm, -, -, hmf⟩
    · exact hK.down _ b j' hb hj r hr _ bz hzK hbz hmem
    · exact hK.down m bm j' hbm (by rw [hmf]; exact hop_mem_jmps _) r hr _ bz hzK hbz hmem
  · intro k p' b' hp hb' i r hr hd
    obtain ⟨p, hpK, hsub⟩ := chased_path hC hp k p' rfl
    obtain ⟨-, b, hb, hpar, hbody, -, hjm, hfr, -⟩ := hC.blk k b' hb'
    have hdK : GDefd K r := by
      obtain ⟨m, bm', hm, hrm⟩ := hd
      obtain ⟨bm, hbm, e⟩ := chased_defs hC hm
      exact ⟨_, bm, hbm, e ▸ hrm⟩
    have back : (r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨
        ∃ o' ∈ p, ∃ bb, K o' = some bb ∧ r ∈ blockDefs bb) →
        (r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst ∨
          ∃ o' ∈ p', ∃ bb, F o' = some bb ∧ r ∈ blockDefs bb) := by
      rintro (h | h | ⟨o', ho', bb, hbb, hrb⟩)
      · exact Or.inl (hpar ▸ h)
      · exact Or.inr (Or.inl (hbody ▸ h))
      · rcases hsub o' ho' with ⟨k'', hk'', b'', hb'', e⟩ | ⟨bx, hbx, hx⟩
        · obtain ⟨b2, hb2, e2⟩ := chased_defs hC hb''
          rw [e, hbb] at hb2
          cases hb2
          exact Or.inr (Or.inr ⟨k'', hk'', b'', hb'', e2 ▸ hrb⟩)
        · rw [hbb] at hbx
          cases hbx
          rw [hx] at hrb
          cases hrb
    rcases hr with hr | ⟨hi, hr⟩
    · exact back (hK.first _ p b hpK hb i r (Or.inl (hbody ▸ hr)) hdK)
    · have hi' : i = b.body.length := by rw [← hbody]; exact hi
      rcases hfr r hr with hr | ⟨j', hj', hrj⟩
      · exact back (hK.first _ p b hpK hb i r (Or.inr ⟨hi', hr⟩) hdK)
      · obtain ⟨j, hj, hch, hne0, -⟩ := hjm j' hj'
        obtain ⟨-, hlast⟩ := chain_path hch _ (GPath.step hpK hb hj)
        rcases hlast with rfl | ⟨m, bm, q'', hq'', hbm, hmp, hmb, hmf, hsub''⟩
        · exact back (hK.first _ p b hpK hb i r (Or.inr ⟨hi', finRegs_of_arg hj hrj⟩) hdK)
        · have hrd : ReadAt bm 0 r := Or.inr ⟨by rw [hmb]; rfl, by rw [hmf]; exact mem_jmpRegs.mpr hrj⟩
          rcases hK.first m q'' bm hq'' hbm 0 r hrd hdK with h | h | ⟨o', ho', bb, hbb, hrb⟩
          · rw [hmp] at h; cases h
          · simp at h
          · rcases hsub'' o' ho' with ho'' | ⟨bx, hbx, hx⟩
            · rcases List.mem_cons.mp ho'' with rfl | ho'''
              · rw [hb] at hbb
                cases hbb
                rcases List.mem_append.mp hrb with h | h
                · exact Or.inl (hpar ▸ h)
                · refine Or.inr (Or.inl ?_)
                  rw [hi, List.take_length, hbody]
                  exact h
              · exact back (Or.inr (Or.inr ⟨o', ho''', bb, hbb, hrb⟩))
            · rw [hbb] at hbx
              cases hbx
              rw [hx] at hrb
              cases hrb
  · intro r s s' hs hsd hs' hsd'
    have key : ∀ s : Nat × Option Nat, GDefSite F r s →
        GDefSite K r (labOf o s.1, s.2) ∧ (F s.1).isSome = true := by
      rintro ⟨k, _ | i⟩ h
      · obtain ⟨b', hb', hr⟩ := h
        obtain ⟨-, b, hb, e1, -⟩ := hC.blk k b' hb'
        exact ⟨⟨b, hb, e1 ▸ hr⟩, by simp [hb']⟩
      · obtain ⟨b', op, hb', hop, hd⟩ := h
        obtain ⟨-, b, hb, -, e2, -⟩ := hC.blk k b' hb'
        exact ⟨⟨b, op, hb, e2 ▸ hop, hd⟩, by simp [hb']⟩
    have hsK := chased_from hC hs
    have hsK' := chased_from hC hs'
    rw [labOf_zero] at hsK hsK'
    have e := hK.once r _ _ hsK (key s hsd).1 hsK' (key s' hsd').1
    obtain ⟨k, x⟩ := s
    obtain ⟨k', x'⟩ := s'
    simp only [Prod.mk.injEq] at e
    have ek : k = k' := chased_lab_inj hC (key _ hsd).2 (key _ hsd').2 e.1
    rw [ek, e.2]
  · intro k b' i r hk hb' hr
    obtain ⟨-, b, hb, hpar, hbody, -, hjm, hfr, -⟩ := hC.blk k b' hb'
    have hfromK : GFrom K o (labOf o k) := by
      have := chased_from hC hk
      rwa [labOf_zero] at this
    have lift : GDefd K r ∨ In r → GDefd F r ∨ In r := by
      refine Or.imp (fun h => ?_) id
      obtain ⟨m, bm, hbm, hrm⟩ := h
      obtain ⟨k1, b1', hb1', e⟩ := hC.keep m bm hbm (fun h0 => by rw [h0] at hrm; cases hrm)
      obtain ⟨b1, hb1, e1⟩ := chased_defs hC hb1'
      rw [e, hbm] at hb1
      cases hb1
      exact ⟨k1, b1', hb1', e1 ▸ hrm⟩
    rcases hr with hr | ⟨hi, hr⟩
    · exact lift (hK.reads _ b i r hfromK hb (Or.inl (hbody ▸ hr)))
    · have hi' : i = b.body.length := by rw [← hbody]; exact hi
      rcases hfr r hr with hr | ⟨j', hj', hrj⟩
      · exact lift (hK.reads _ b i r hfromK hb (Or.inr ⟨hi', hr⟩))
      · obtain ⟨j, hj, hch, hne0, -⟩ := hjm j' hj'
        rcases chain_hop hch with rfl | ⟨m, bm, hfm, hbm, hmp, hmb, hmf⟩
        · exact lift (hK.reads _ b i r hfromK hb (Or.inr ⟨hi', finRegs_of_arg hj hrj⟩))
        · exact lift (hK.reads m bm 0 r (hfromK.trans (GFrom.step hb hj hfm)) hbm
            (Or.inr ⟨by rw [hmb]; rfl, by rw [hmf]; exact mem_jmpRegs.mpr hrj⟩))

/-- **The other clauses behind the chase.** -/
theorem chased_loc (hC : Chased K F o) (hK : GLoc K) : GLoc F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k b' hb'
    obtain ⟨-, b, hb, e1, -⟩ := hC.blk k b' hb'
    rw [e1]; exact hK.par _ b hb
  · intro k b' j' hb' h2 hj'
    obtain ⟨-, b, hb, -, -, htw, hjm, -, -⟩ := hC.blk k b' hb'
    obtain ⟨j, hj, hch, -, -⟩ := hjm j' hj'
    have h2' : twoWay b.fin = true := by rw [← htw]; exact h2
    rw [h2'] at hch
    exact chain_args hch (hK.two _ b j hb h2' hj)
  · intro k b' j' b2' hb' hj' hb2'
    obtain ⟨-, b, hb, -, -, -, hjm, -, -⟩ := hC.blk k b' hb'
    obtain ⟨j, hj, hch, hne0, -⟩ := hjm j' hj'
    obtain ⟨-, b2, hb2, e1, -⟩ := hC.blk _ b2' hb2'
    rw [labOf_pos hne0] at hb2
    rw [e1]
    rcases chain_hop hch with rfl | ⟨m, bm, -, hbm, -, -, hmf⟩
    · exact hK.arity _ b j' b2 hb hj hb2
    · exact hK.arity m bm j' b2 hbm (by rw [hmf]; exact hop_mem_jmps _) hb2
  · intro k b' hb'
    obtain ⟨-, b, hb, -, -, -, -, -, hn⟩ := hC.blk k b' hb'
    exact hn
  · intro k b' j' hb' hj'
    obtain ⟨-, b, hb, -, -, -, hjm, -, -⟩ := hC.blk k b' hb'
    obtain ⟨j, hj, hch, hne0, hs⟩ := hjm j' hj'
    exact hs
  · obtain ⟨ρ, hρ⟩ := hK.rank
    refine ⟨fun k => ρ (labOf o k), fun k b' j' hb' hj' => ?_⟩
    obtain ⟨-, b, hb, -, -, -, hjm, -, -⟩ := hC.blk k b' hb'
    obtain ⟨j, hj, hch, hne0, -⟩ := hjm j' hj'
    show ρ (labOf o j'.there) < ρ (labOf o k)
    rw [labOf_pos hne0]
    exact Nat.lt_of_le_of_lt (chain_rank hρ hch) (hρ _ b j hb hj)

end Chase

end Formalization.SkaModel.Total
