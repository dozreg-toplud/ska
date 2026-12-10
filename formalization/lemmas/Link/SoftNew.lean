import lemmas.Link.Gen.Soft.Links
import lemmas.Compiler.CompGen
import lemmas.Compiler.TreapMap
import lemmas.Hoon.Layer2
import lemmas.Ska.CollapseSpecSoft

/-!
# Layer two of `+soft-new`, by hand, on the generated layer one (track LG1, a prototype)

The statement is `comp_soft_new` of `Compiler/CompRunSoftArms.lean` (the pill's Nock of the gate
is the model `softNew`), with one more hypothesis: the context of the door is a noun of what the
bell knows of its context (`snCtxK`, read off the generated row).  The hypothesis "the context
holds `layer2`" (`CompIn`) stays, because the callee's theorem (`put_gate`) is stated on `layer2`
whole, and the bell's sock knows of `layer2` only the arms that the analysis used.  The proof runs
the generated nomm, not the Nock: no axis of a battery, no copy of the arm's Nock, and no import
of another link.  The nouns of the model (`auxNoun`, `softCallNoun`, `softMapNoun`) are those of
`Compiler/CompSccLoopSoft.lean`, repeated here so that this file does not import the links there.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp Compiler Gen.Soft

def libL : Lib := ⟨fun _ _ => none, fun _ => none, fun _ _ => none, fun _ => A 0⟩

theorem den_lit {st : Store} {i : Nat} {y : Noun} (h : y = st.env i) : den st (K.lit i) y := h

/-- "This closed noun is a noun of this knowledge", whatever the shape of the knowledge: an unknown part
is `trivial`, a literal and an atom are one kernel evaluation, a cell is split. -/
syntax "den_fit" : tactic
macro_rules
  | `(tactic| den_fit) => `(tactic| first
      | exact trivial
      | exact den_lit (by kernel_rfl)
      | exact rfl
      | (refine ⟨_, _, rfl, ?_, ?_⟩ <;> den_fit))

/-! ## The nouns of the model -/

/-- The noun of `aux` of a `+$soft-call`: `~`, or `[epil body]`. -/
def auxNoun : Option (Nat × Noun) → Noun
  | none => A 0
  | some (e, body) => C (A e) body

/-- The noun of `key` of a `+$soft-call`, a `(unit *)`. -/
def keyNoun : Option Noun → Noun
  | none => A 0
  | some k => C (A 0) k

/-- The noun of `+$soft-call`: `[kin b rin ned sur plain head last pro out aux key req]`. -/
def softCallNoun (c : SoftCall) : Noun :=
  C (A (if c.kin = 1 then 1818845556 else if c.kin = 0 then 1819042147 else 1851876717))
    (C c.b.toNoun (C (match c.rin with | none => A 0 | some r => C (A 0) r) (C c.ned.toNoun
      (C c.sur.toNoun (C (A c.plain) (C (A c.head) (C (A c.last) (C (A c.pro) (C (A c.out)
        (C (auxNoun c.aux) (C (keyNoun c.key)
        (c.req.foldr (fun (s, n) acc => C (C (A s) n.toNoun) acc) (A 0)))))))))))))

/-- The noun of `soft.gen`. -/
def softMapNoun (m : TreapMap mugF SoftCall) : Noun := HoonMap.toNoun softCallNoun m

/-! ## `+soft-new` -/

/-- The Nock of the gate of `+soft-new` (the formula of its bell). -/
abbrev snFol : Noun := st.env «s6/comp/$/soft-new/$».row.f

/-- It is the battery of the gate that the pill's arm builds. -/
theorem snFol_pill : slot? 29 armtab.«s6/comp/$/soft-new».arm = some snFol := by kernel_rfl

/-- What the bell of `+soft-new` knows of the context of the door (`+>+>` of its subject). -/
abbrev snCtxK : K := K.slotP st [true, true, true, true] «s6/comp/$/soft-new/$».row.k

/-- **`+soft-new` is `softNew`.**  The sample is `[o kin b rin ned sur pro out aux key]`. -/
theorem soft_new_l2 {ctx : Noun} (hc : slot? 262143 ctx = some layer2) (hctx : den st snCtxK ctx)
    (gs : GenSf (TreapMap mugF)) (x : GenRest) (hx : x.soft = softMapNoun gs.soft) (o kin : Nat)
    (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun)) (key : Option Noun) (KIN B RIN NED SUR : Noun)
    (hE : C KIN (C B (C RIN (C NED (C SUR (C (A o) (C (A o) (C (A o) (C (A pro) (C (A out)
        (C (auxNoun aux) (C (keyNoun key) (A 0))))))))))))
      = softCallNoun ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩) :
    nock (C snFol (C (C (A o) (C KIN (C B (C RIN (C NED (C SUR (C (A pro) (C (A out)
        (C (auxNoun aux) (keyNoun key))))))))))
        (C comp.door (C (genNoun gs.g x) ctx)))) snFol
      = (softNew o kin b rin ned sur pro out aux key gs).map fun p =>
          genNoun p.2.g { x with soft := softMapNoun p.2.soft } := by
  have hput := put_gate layer2 gorIn_morIn_layer2 (A o) _ _ _
    (putF_hoonMap softCallNoun gs.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩)
  rw [← hE] at hput
  obtain ⟨c, s, sofs⟩ := x
  simp only at hx
  subst hx
  have hfit : den st «s6/comp/$/soft-new/$».row.k
      (C snFol (C (C (A o) (C KIN (C B (C RIN (C NED (C SUR (C (A pro) (C (A out)
        (C (auxNoun aux) (keyNoun key))))))))))
        (C comp.door (C (genNoun gs.g ⟨c, softMapNoun gs.soft, sofs⟩) ctx)))) :=
    ⟨_, _, rfl, rfl, _, _, rfl, trivial, _, _, rfl, by den_fit, _, _, rfl, trivial, hctx⟩
  refine nock_of_minkR (lib := libL) (t := []) ?_
  rw [«s6/comp/$/soft-new/$».run libL (A 0) [] hfit]
  have hput' := minkR_of_nock libL (A 0) [] hput
  simp [nommG, «s6/comp/$/soft-new/$».nomm, link_gen, nock_exec, mink_exec, genNoun, hc, hput', softMapNoun]

end Link
end Formalization
