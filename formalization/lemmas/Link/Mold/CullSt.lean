import lemmas.Link.State.Molds
import lemmas.Link.Mold.IdentSet
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.Lists

/-!
# `+cull` of `+ska-callgraph` (Hoon 2324), helper k25

* **`cullDel`**: the gate of its `~(rep in dead)`;
* **`cullEndO`**: what the arm does after the loop `live`, the fold in the form that `repIn_l2` reads;
* **`cull_eqK`**: the model `Ana.cull` is `+above`, the loop, then `cullEndO`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Pill

/-- **`+del:by`** at an identity key. -/
theorem delI_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Ident ν) (k : Ident) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.del.battery (C (identNoun k) (C by.battery (C (Treap.toNoun f m) layer2))))
      by.del.battery = some (Tone.zero (Treap.toNoun f (Treap.del m k))) :=
  delByT_l2 lib f m k gul tr

/-- **`+silt`** of a list of identities. -/
theorem siltI_l2 (lib : Lib) (l : List Ident) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C silt.battery (C (listNoun identNoun l) layer2)) silt.battery
      = some (Tone.zero (Treap.setNoun (Treap.silt l : FinMap Ident Unit))) := siltT_l2 lib l gul tr

/-- **`+skip`** of a list of identities by `~(has in s)`. -/
theorem skipHas_l2 (lib : Lib) (s : FinMap Ident Unit) (l : List Ident) (bs c : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C skip.battery (C (C (listNoun identNoun l) (C in.has.battery (C bs (C in.battery
      (C (Treap.setNoun s) layer2))))) c)) skip.battery
      = some (Tone.zero (listNoun identNoun (l.filter fun i => !Treap.has s i))) :=
  skip_l2 lib identNoun (fun i => Treap.has s i) rfl (fun i _ gul tr => hasInI_l2 lib s i gul tr) gul tr

/-- The gate of the `rep` over the dead members (Hoon 2347 to 2352). -/
noncomputable def cullDel (st : SkaState FinMap Total.Regs) (i : Ident) : SkaState FinMap Total.Regs :=
  { st with order := Treap.del st.order i, ticks := Treap.del st.ticks i, g := Treap.del st.g i }

/-- `+cull` from `dead` on (Hoon 2340 to 2352). -/
noncomputable def cullEndO (st : SkaState FinMap Total.Regs) (members live : FinMap Ident Unit) :
    Option (SkaState FinMap Total.Regs) :=
  if A 0 = Treap.setNoun (Treap.dif members live) then some st else
  (Treap.rap (Treap.dif members live)).foldlM (fun s p => some (cullDel s p.1))
    { st with stats := { st.stats with culled := st.stats.culled + Treap.wyt (Treap.dif members live) },
              stk := st.stk.filter (fun i => !Treap.has (Treap.dif members live) i),
              moved := Treap.dif st.moved (Treap.dif members live) }

theorem cullDel_foldlM (L : List (Ident × Unit)) : ∀ st : SkaState FinMap Total.Regs,
    L.foldlM (fun s p => some (cullDel s p.1)) st = some (L.foldl (fun s p => cullDel s p.1) st) := by
  induction L with
  | nil => intro st; rfl
  | cons x L ih => intro st; simp [List.foldlM_cons, ih]

theorem cull_eqK (n : Nat) (id : Ident) (st : SkaState FinMap Total.Regs) :
    Ana.cull n id st = (Ana.above id st.stk).bind fun ab =>
      (liveLoop st (Treap.silt ab) n [id] Treap.empty).bind (cullEndO st (Treap.silt ab)) := by
  unfold Ana.cull
  cases Ana.above id st.stk with
  | none => rfl
  | some ab =>
    simp only [Option.bind_some]
    cases liveLoop st (Treap.silt ab) n [id] Treap.empty with
    | none => rfl
    | some live =>
      simp only [Option.map_some, Option.bind_some, cullEndO, cullDel_foldlM]
      have h := fs_nil_iff (Treap.dif (Treap.silt ab : FinMap Ident Unit) live)
      by_cases ht : Treap.tap (Treap.dif (Treap.silt ab : FinMap Ident Unit) live) = []
      · rw [if_pos ht, if_pos (h.2 (by rw [ht]; rfl)).symm]
      · rw [if_neg ht, if_neg (fun e => ht (List.isEmpty_iff.1 (h.1 e.symm)))]
        rfl

end Link
end Formalization

#print axioms Formalization.Link.cull_eqK
