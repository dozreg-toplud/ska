import lemmas.Link.StdLib
import lemmas.Link.Lib.Lists
import lemmas.Link.Mold.SwitchMold
import lemmas.Link.Mold.SwitchPlain

/-!
# The gates that the walk of `+switch-chains` hands to `+turn` and `+skip` (helper k31, for the bell `^9`)

Each `+turn` of the walk is stated at the literal formula of its gate and returns the list of the model, `l.map g`, so
that `+weld`, `+gas:in` and the bells `cases` and `tree` find the list that `switchTagC` / `switchPlainC` name.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon
open SkaModel.TotOpt.Opt (STest SPlain SCase)

/-- `+turn` with a product that is an encoded item. -/
theorem turnMap_l2 (lib : Lib) {α β : Type} (fa : α → Noun) (G : β → Noun) (g : α → β) (l : List α)
    (bp bs bc gul : Noun) (tr : Trace) (hf : ∀ x, nock (C bp (C (fa x) bc)) bp = some (G (g x))) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun fa l) (C bp (C bs bc))) Pill.layer2)) Pill.turn.battery
      = some (Tone.zero (listNoun G (l.map g))) := by
  rw [listNoun_map]
  exact turn_l2 lib fa (fun x => G (g x)) l bp bs bc gul tr (fun x _ => hf x)

/-- `|=(t=test y.t)`. -/
theorem turnTestY_l2 (lib : Lib) (l : List STest) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun swTestN l) (C (C (A 0) (A 222)) (C bs bc))) Pill.layer2))
      Pill.turn.battery = some (Tone.zero (listNoun A (l.map STest.y))) :=
  turnMap_l2 lib swTestN A STest.y l _ bs bc gul tr (fun x => by simp [nock_exec, swTestN])

/-- `|=(t=test miss.t)`. -/
theorem turnTestMiss_l2 (lib : Lib) (l : List STest) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun swTestN l) (C (C (A 0) (A 110)) (C bs bc))) Pill.layer2))
      Pill.turn.battery = some (Tone.zero (listNoun A (l.map STest.miss))) :=
  turnMap_l2 lib swTestN A STest.miss l _ bs bc gul tr (fun x => by simp [nock_exec, swTestN])

/-- `|=(t=test [c hit r]:t)`. -/
theorem turnTestCase_l2 (lib : Lib) (l : List STest) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun swTestN l)
        (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 0) (A 127)))))) (C bs bc)))
        Pill.layer2)) Pill.turn.battery
      = some (Tone.zero (listNoun swCaseN (l.map fun t => (⟨t.c, t.hit, t.r⟩ : SCase)))) :=
  turnMap_l2 lib swTestN swCaseN (fun t => ⟨t.c, t.hit, t.r⟩) l _ bs bc gul tr
    (fun x => by simp [nock_exec, swTestN, swCaseN])

/-- `|=([p=@uwoo *] p)`, on the list of `+plains-of` as the bell `^5` returns it. -/
theorem turnPlainP_l2 (lib : Lib) (l : List (Nat × SPlain)) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun (fun x : Nat × SPlain => C (A x.1) (swPlainN x.2)) l)
        (C (C (A 0) (A 12)) (C bs bc))) Pill.layer2)) Pill.turn.battery
      = some (Tone.zero (listNoun A (l.map Prod.fst))) :=
  turnMap_l2 lib _ A Prod.fst l _ bs bc gul tr (fun x => by simp [nock_exec, swPlainN])

/-- `|=([* t=plain] [c hit r]:t)`. -/
theorem turnPlainCase_l2 (lib : Lib) (l : List (Nat × SPlain)) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun (fun x : Nat × SPlain => C (A x.1) (swPlainN x.2)) l)
        (C (C (A 7) (C (C (A 0) (A 13)) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 0) (A 31)))))) (C bs bc)))
        Pill.layer2)) Pill.turn.battery
      = some (Tone.zero (listNoun swCaseN (l.map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase)))) :=
  turnMap_l2 lib _ swCaseN (fun t => ⟨t.2.c, t.2.hit, t.2.r⟩) l _ bs bc gul tr
    (fun x => by simp [nock_exec, swPlainN, swCaseN])

/-- The same two gates, the encoder of a plain test opened (the run's `simp` opens it under the binder). -/
theorem turnPlainP_l2' (lib : Lib) (l : List (Nat × SPlain)) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun (fun x : Nat × SPlain => C (A x.1) (C (A x.2.d) (C (A x.2.c)
        (C (A x.2.hit) (C (A x.2.miss) (A x.2.r)))))) l) (C (C (A 0) (A 12)) (C bs bc))) Pill.layer2))
      Pill.turn.battery = some (Tone.zero (listNoun A (l.map Prod.fst))) := turnPlainP_l2 lib l bs bc gul tr

theorem turnPlainCase_l2' (lib : Lib) (l : List (Nat × SPlain)) (bs bc gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.turn.battery (C (C (listNoun (fun x : Nat × SPlain => C (A x.1) (C (A x.2.d) (C (A x.2.c)
        (C (A x.2.hit) (C (A x.2.miss) (A x.2.r)))))) l)
        (C (C (A 7) (C (C (A 0) (A 13)) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 0) (A 31)))))) (C bs bc)))
        Pill.layer2)) Pill.turn.battery
      = some (Tone.zero (listNoun swCaseN (l.map fun t => (⟨t.2.c, t.2.hit, t.2.r⟩ : SCase)))) :=
  turnPlainCase_l2 lib l bs bc gul tr

/-- The fold of the bells `^9/^2` and `^9/^5` is the model's. -/
theorem foldl_delC (l : List Nat) (m : TreapMap mugF Blob) :
    l.foldl (fun s o => delBlobC s o) m = l.foldl HoonMap.del m := rfl

/-- The formula of `|=(op=pole &(?=([%imm *] op) =(d.op r.t.i.ps)))`. -/
abbrev skipImmF : Noun :=
  C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (A 1) (A 1)))))
    (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 27)) (C (A 0) (A 262047)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))
      (C (A 1) (A 1))))

/-- What the gate says of an op. -/
def isImmTo (r : Nat) : Pole → Bool
  | Pole.imm _ d => decide (d = r)
  | _ => false

theorem skipImm_nock (r : Nat) (bc : Noun) (h : slot? 65439 bc = some (A r)) (x : Pole) :
    nock (C skipImmF (C (Pole.toNoun x) bc)) skipImmF = some (flag (isImmTo r x)) := by
  cases x
  case imm n d =>
    by_cases hd : d = r <;> simp [skipImmF, nock_exec, isImmTo, h, hd, flag, Pole.toNoun, Tag.imm]
  all_goals simp [skipImmF, nock_exec, isImmTo, h, flag, Pole.toNoun,
    Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp,
    Tag.hde, Tag.hmp, Tag.hme, Tag.hcp, Tag.hce, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf,
    Tag.csm]

/-- `+skip` of the walk: the body without the constants put in `r`. -/
theorem skipImm_l2 (lib : Lib) (r : Nat) (l : List Pole) (bs bc c : Noun) (h : slot? 65439 bc = some (A r))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.skip.battery (C (C (listNoun Pole.toNoun l) (C skipImmF (C bs bc))) c)) Pill.skip.battery
      = some (Tone.zero (listNoun Pole.toNoun (l.filter fun op => match op with
          | Pole.imm _ dd => !(dd = r)
          | _ => true))) := by
  have e : (fun op : Pole => match op with | Pole.imm _ dd => !(decide (dd = r)) | _ => true)
      = fun x => !isImmTo r x := by
    funext x; cases x <;> rfl
  rw [e]
  exact skip_l2 lib Pole.toNoun (isImmTo r) rfl
    (fun x _ gul tr => minkR_of_nock lib gul tr (skipImm_nock r bc h x)) gul tr

end Link
end Formalization

#print axioms Formalization.Link.turnTestY_l2
#print axioms Formalization.Link.turnTestMiss_l2
#print axioms Formalization.Link.turnTestCase_l2
#print axioms Formalization.Link.turnPlainP_l2'
#print axioms Formalization.Link.turnPlainCase_l2'
#print axioms Formalization.Link.skipImm_l2
