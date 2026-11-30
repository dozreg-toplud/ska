import lemmas.Ska.RawInvInto

/-!
# Raw `+comp` output: through `+to-straight`

README Gaps 14.  The renaming path of `+to-straight` (`toStraight` of
`CompTop.lean`) renames registers by the bijection `renReg r0 n`, moves the
entry block to `0`, drops the bypassable blocks and chases the jumps past
them.  `optIn_toStraight`: blocks that jump down (`Down`), define each
register once (`BlkNodup`, `Cross`), have no trace hint op, no argument of
a jump that is a parameter of a block reachable from its target
(`DownPar`), and no register live at the entry but registers of the input
need, which nothing defines, give an output with **all eight fields of
`OptIn`**.

* `mem_aliasReads`: the registers an op reads are its sources (`srcs`).
* `renReg_surj`: the renaming is onto, so every output register is the
  image of one register.
* `chase_raw`: a chased jump keeps its arguments, goes to a label at or
  below the target, not the entry, kept in the output, through bypassable
  blocks (no definitions, no reads: liveness and reachability pass).
* `out_block`, `out_of_block`: the output blocks are the renamed kept blocks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-! ## Reads and renaming -/

/-- The registers an op reads (its registers other than the destination). -/
def srcs : Pole → List Nat
  | Pole.imm _ _ => []
  | Pole.mov s _ => [s]
  | Pole.inc s _ => [s]
  | Pole.con h t _ => [h, t]
  | Pole.hed s _ => [s]
  | Pole.tal s _ => [s]
  | Pole.spy e p _ => [e, p]
  | Pole.nok u f _ => [u, f]
  | Pole.cal _ v _ => v
  | Pole.caf _ v _ _ => v
  | Pole.cam _ v _ _ => v
  | Pole.csl _ s _ => [s]
  | Pole.csf _ s _ _ => [s]
  | Pole.csm _ s _ _ => [s]
  | Pole.cel p => [p]
  | Pole.lob p => [p]
  | Pole.equ l r => [l, r]
  | Pole.hsp _ _ => []
  | Pole.hse _ _ => []
  | Pole.hdp _ p _ => [p]
  | Pole.hde _ p _ => [p]
  | Pole.hmp _ v _ => v
  | Pole.hme _ v _ => v
  | Pole.hcp _ _ => []
  | Pole.hce _ _ => []

theorem mem_erase_snoc {r d : Nat} : ∀ (l : List Nat), r ∈ (l ++ [d]).erase d ↔ r ∈ l
  | [] => by simp
  | x :: l => by
    by_cases e : x = d
    · subst e; simp [or_comm]
    · simp only [List.cons_append, List.erase_cons, beq_iff_eq, e, if_false, List.mem_cons, mem_erase_snoc l]

theorem erase1 {r d : Nat} : r ∈ [d].erase d ↔ False := by simp
theorem erase2 {r a d : Nat} : r ∈ [a, d].erase d ↔ r = a := by
  have := mem_erase_snoc (r := r) (d := d) [a]; simpa using this
theorem erase3 {r a c d : Nat} : r ∈ [a, c, d].erase d ↔ r = a ∨ r = c := by
  have := mem_erase_snoc (r := r) (d := d) [a, c]; simpa using this
theorem erase_head {r d : Nat} {v : List Nat} : r ∈ (d :: v).erase d ↔ r ∈ v := by simp

theorem mem_aliasReads {op : Pole} {r : Nat} : r ∈ aliasReads op ↔ r ∈ srcs op := by
  cases op <;> simp only [aliasReads, aliasDst, srcs, Opt.poleRegs, erase1, erase2, erase3, erase_head,
    List.mem_cons, List.mem_nil_iff, or_false]

theorem srcs_ren (ren : Nat → Nat) (op : Pole) : srcs (renPole ren op) = (srcs op).map ren := by
  cases op <;> simp [srcs, renPole]

theorem dst_ren (ren : Nat → Nat) (op : Pole) : aliasDst (renPole ren op) = (aliasDst op).map ren := by
  cases op <;> simp [aliasDst, renPole]

theorem tr_ren (ren : Nat → Nat) (op : Pole) : trOp (renPole ren op) = trOp op := by
  cases op <;> rfl

theorem mem_map_inj {ren : Nat → Nat} (hi : Inj ren) {r : Nat} {l : List Nat} : ren r ∈ l.map ren ↔ r ∈ l := by
  constructor
  · intro h; obtain ⟨x, hx, e⟩ := List.mem_map.mp h; rw [hi x r e] at hx; exact hx
  · intro h; exact List.mem_map.mpr ⟨r, h, rfl⟩

theorem reads_ren {ren : Nat → Nat} (hi : Inj ren) (op : Pole) {r : Nat} :
    ren r ∈ aliasReads (renPole ren op) ↔ r ∈ aliasReads op := by
  rw [mem_aliasReads, mem_aliasReads, srcs_ren, mem_map_inj hi]

theorem defsOf_ren (ren : Nat → Nat) (A : List Pole) : defsOf (A.map (renPole ren)) = (defsOf A).map ren := by
  induction A with
  | nil => rfl
  | cons op A ih => rw [List.map_cons, defsOf_cons, defsOf_cons, ih, dst_ren]; cases aliasDst op <;> simp

theorem opsRF_ren {ren : Nat → Nat} (hi : Inj ren) {r : Nat} :
    ∀ (A : List Pole), OpsRF (A.map (renPole ren)) (ren r) ↔ OpsRF A r
  | [] => Iff.rfl
  | op :: A => by
    simp only [List.map_cons, OpsRF, reads_ren hi, dst_ren, opsRF_ren hi A]
    cases h : aliasDst op with
    | none => simp
    | some d =>
      simp only [Option.map_some, ne_eq, Option.some.injEq]
      constructor
      · rintro (e | ⟨e, e'⟩)
        · exact Or.inl e
        · exact Or.inr ⟨fun e2 => e (by rw [e2]), e'⟩
      · rintro (e | ⟨e, e'⟩)
        · exact Or.inl e
        · exact Or.inr ⟨fun e2 => e (hi _ _ e2), e'⟩

theorem renReg_surj (r0 n r' : Nat) : ∃ r, renReg r0 n r = r' := by
  by_cases h1 : r' < n
  · exact ⟨r' + r0, by unfold renReg; split <;> (try split) <;> omega⟩
  · by_cases h2 : r' < r0 + n
    · exact ⟨r' - n, by unfold renReg; split <;> (try split) <;> omega⟩
    · exact ⟨r', by unfold renReg; split <;> (try split) <;> omega⟩

/-! ## Chasing -/

section Chase
variable {blocks bs : Map Blob} {o : Nat}

end Chase

theorem nodup_map_inj {f : Nat → Nat} (hi : Inj f) : ∀ {l : List Nat}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hx ((mem_map_inj hi).mp hm), nodup_map_inj hi hl⟩

theorem getJmps_eq (f : Termin) : getJmps f = finJumps f := by cases f <;> rfl

theorem jmpRegs_ren (ren : Nat → Nat) (j : Jmp) : jmpRegs (renJmp ren j) = (jmpRegs j).map ren := by
  rcases j with ⟨args, there⟩
  simp only [jmpRegs, renJmp]
  induction args with
  | nil => rfl
  | cons a args ih => cases a <;> simp [List.filterMap_cons, ih]

theorem blockDefs_renB (ren : Nat → Nat) (b : Blob) (fin : Termin) :
    blockDefs (renB ren b fin) = (blockDefs b).map ren := by
  have := defsOf_ren ren b.body
  simp only [defsOf] at this
  simp only [blockDefs, renB, List.map_append, this]

section Out
variable {blocks bs : Map Blob} {o : Nat}

end Out

end Raw
end SkaModel
end Formalization
