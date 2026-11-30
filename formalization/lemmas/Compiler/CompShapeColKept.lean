import lemmas.Compiler.CompShapeColMsg
import lemmas.Ska.ShapeColKept

/-! # `+msg-need-ord-kept` is `msgOrdKept` (README Gaps 30)

The join of `member` since 2a5b618 (`memOld`, `CompMemOld.lean`), its nouns cut by
`tools/gen/keptneed.py`: after `?:  =(new old)  new`, `old` `%this` gives `old` (`keptThis`);
`old` `%none` or `new` `%none` / `%this` (`keptOr3`) call `+msg-need-ord` (`keptCall`, linked by
`msg_gate`); the cells under the `~+` are the noun `msgCells` of `+msg-need-ord` (`keptCells_eq`),
whose recursive calls go to the gate itself, so `msg_cells` takes them with the gate body
`keptBody`.  It reads in `K` what `+msg-need-ord-fix-aware` reads (`FixK`: the arms of
`+msg-need-ord` and the cape library).

**`kept_gate`**: the gate body on `[[new old less] K]` is `msgOrdKept new old less`, for every
`new`, `old`, `less`, by induction on `new`; `kept_gate_K` at `K` itself. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem keptCells_eq : keptCells = msgCells := rfl

/-- The subject of the gate body of `+msg-need-ord-kept`. -/
def keptS (new old : NeedOrd) (less : Cape) (KC : Noun) : Noun :=
  C keptBody (C (C new.toNoun (C old.toNoun less.toNoun)) KC)

/-- `%this`. -/
def ordIsThis : NeedOrd → Bool
  | NeedOrd.this => true
  | _ => false

/-- The test of the call to `+msg-need-ord`: `old` `%none`, or `new` `%none` or `%this`. -/
def keptAtm : NeedOrd → NeedOrd → Bool
  | _, NeedOrd.none => true
  | NeedOrd.none, _ => true
  | NeedOrd.this, _ => true
  | _, _ => false

theorem kept_t (MB KC : Noun) (a b : NeedOrd) (less : Cape) :
    nock (C MB (C (C a.toNoun (C b.toNoun less.toNoun)) KC)) keptThis = some (loob (ordIsThis b)) := by
  unfold keptThis
  cases b with
  | pair p q =>
    obtain ⟨u, v, e⟩ := nord_cell p
    simp [nock_exec, NeedOrd.toNoun, e, eqCode, Tag.this, loob, ordIsThis]
  | _ => simp [nock_exec, NeedOrd.toNoun, eqCode, Tag.none, Tag.this, Tag.both, loob, ordIsThis]

theorem kept_or3 (MB KC : Noun) (a b : NeedOrd) (less : Cape) :
    nock (C MB (C (C a.toNoun (C b.toNoun less.toNoun)) KC)) keptOr3 = some (loob (keptAtm a b)) := by
  unfold keptOr3
  cases a <;> cases b <;> simp [nock_exec, NeedOrd.toNoun, eqCode, Tag.none, Tag.this, Tag.both, ord_eqCode,
    atom_eq_nord, nord_eq_atom, loob, keptAtm]

theorem kept_call (MB KC : Noun) (hm : slot? 20 KC = some msgArm) (a b : NeedOrd) (less : Cape) :
    nock (C MB (C (C a.toNoun (C b.toNoun less.toNoun)) KC)) keptCall = nock (msgS a b less KC) msgBody := by
  unfold keptCall msgS
  simp [nock_exec, hm, msg_arm]

/-- **The tests of `+msg-need-ord-kept`** on two different shapes. -/
theorem kept_dispatch (KC : Noun) (hm : slot? 20 KC = some msgArm) (a b : NeedOrd) (less : Cape) (hne : a ≠ b) :
    nock (keptS a b less KC) keptBody =
      if ordIsThis b then some NeedOrd.this.toNoun
      else if keptAtm a b then nock (msgS a b less KC) msgBody
      else nock (keptS a b less KC) msgCells := by
  have h1 := kept_t keptBody KC a b less
  have h2 := kept_or3 keptBody KC a b less
  have h3 := kept_call keptBody KC hm a b less
  have hab : ¬ a.toNoun = b.toNoun := fun h => hne (nord_inj a b h)
  have hb : ordIsThis b = true → b.toNoun = NeedOrd.this.toNoun := by cases b <;> simp [ordIsThis]
  unfold keptS
  conv => { lhs; arg 2; unfold keptBody keptRest }
  rw [← keptCells_eq]
  generalize keptBody = MB at h1 h2 h3 ⊢
  generalize keptCells = Q
  generalize keptCall = CL at h3 ⊢
  generalize nock (msgS a b less KC) msgBody = M at h3 ⊢
  generalize ordIsThis b = x at h1 hb ⊢
  generalize keptAtm a b = y at h2 ⊢
  cases x <;> cases y <;> simp [nock_exec, eqCode, hab, h1, h2, h3, loob] <;> exact hb rfl

/-- `+msg-need-ord-kept` of two equal shapes. -/
theorem kept_self (KC : Noun) (a : NeedOrd) (less : Cape) :
    nock (keptS a a less KC) keptBody = some a.toNoun := kept_eq a.toNoun less.toNoun KC

/-- Both sides cells or `%both`, given the two recursive calls. -/
theorem kept_gate_cells (KC : Noun) (FK : FixK KC) (a b : NeedOrd) (less : Cape) (hne : a ≠ b)
    (ha : ordAtm a = false) (hb : ordAtm b = false)
    (h1 : nock (keptS (ordHed a) (ordHed b) (capeHed less) KC) keptBody
      = some (msgOrdKept (ordHed a) (ordHed b) (capeHed less)).toNoun)
    (h2 : nock (keptS (ordTel a) (ordTel b) (capeTel less) KC) keptBody
      = some (msgOrdKept (ordTel a) (ordTel b) (capeTel less)).toNoun) :
    nock (keptS a b less KC) keptBody = some (msgOrdKept a b less).toNoun := by
  have hbt : ordIsThis b = false := by cases b <;> simp_all [ordAtm, ordIsThis]
  have hka : keptAtm a b = false := by cases a <;> cases b <;> simp_all [ordAtm, keptAtm]
  rw [kept_dispatch KC FK.msg a b less hne, hbt, hka]
  rw [capeHed_eq] at h1
  rw [capeTel_eq] at h2
  unfold keptS at h1 h2 ⊢
  have h := msg_cells keptBody KC FK.toMsgK a b less ha hb _ _ h1 h2
  simp only [Bool.false_eq_true, if_false]
  rw [h, msgOrdKept.eq_def a b less, if_neg hne]
  clear h h1 h2
  cases a <;> cases b <;> simp [ordAtm, ordIsBoth, ordHed, ordTel, capeHed_eq, capeTel_eq] at ha hb ⊢

/-- **`+msg-need-ord-kept`** is `msgOrdKept`: the gate body on `[[new old less] K]` is
`msgOrdKept new old less` for every `new`, `old`, `less`, given the arms it reads in `K`.  By
induction on `new`: the recursive calls on the heads and tails from the induction hypothesis, the
call to `+msg-need-ord` from `msg_gate`. -/
theorem kept_gate (KC : Noun) (FK : FixK KC) :
    ∀ (a b : NeedOrd) (less : Cape), nock (keptS a b less KC) keptBody = some (msgOrdKept a b less).toNoun := by
  intro a
  induction a with
  | pair p q ihp ihq =>
    intro b less
    by_cases e : NeedOrd.pair p q = b
    · subst e; rw [kept_self, msgOrdKept.eq_def, if_pos rfl]
    cases b with
    | pair p' q' => exact kept_gate_cells KC FK _ _ less e rfl rfl (ihp _ _) (ihq _ _)
    | both x y => exact kept_gate_cells KC FK _ _ less e rfl rfl (ihp _ _) (ihq _ _)
    | _ =>
      rw [kept_dispatch KC FK.msg _ _ less e, msgOrdKept.eq_def, if_neg e]
      simp [ordIsThis, keptAtm, msg_gate KC FK.toMsgK]
  | both x y ihx ihy =>
    intro b less
    by_cases e : NeedOrd.both x y = b
    · subst e; rw [kept_self, msgOrdKept.eq_def, if_pos rfl]
    cases b with
    | pair p' q' => exact kept_gate_cells KC FK _ _ less e rfl rfl (ihx _ _) (ihy _ _)
    | both x' y' => exact kept_gate_cells KC FK _ _ less e rfl rfl (ihx _ _) (ihy _ _)
    | _ =>
      rw [kept_dispatch KC FK.msg _ _ less e, msgOrdKept.eq_def, if_neg e]
      simp [ordIsThis, keptAtm, msg_gate KC FK.toMsgK]
  | this =>
    intro b less
    by_cases e : NeedOrd.this = b
    · subst e; rw [kept_self, msgOrdKept.eq_def, if_pos rfl]
    rw [kept_dispatch KC FK.msg _ _ less e, msgOrdKept.eq_def, if_neg e]
    cases b <;> simp [ordIsThis, keptAtm, msg_gate KC FK.toMsgK] at e ⊢
  | none =>
    intro b less
    by_cases e : NeedOrd.none = b
    · subst e; rw [kept_self, msgOrdKept.eq_def, if_pos rfl]
    rw [kept_dispatch KC FK.msg _ _ less e, msgOrdKept.eq_def, if_neg e]
    cases b <;> simp [ordIsThis, keptAtm, msg_gate KC FK.toMsgK] at e ⊢

/-- `+msg-need-ord-kept` of `K` itself. -/
theorem kept_gate_K (a b : NeedOrd) (less : Cape) :
    nock (keptS a b less compK) keptBody = some (msgOrdKept a b less).toNoun := kept_gate compK fixK_compK a b less

end Compiler
end Formalization
