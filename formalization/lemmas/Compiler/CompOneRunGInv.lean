import lemmas.Compiler.CompSccOfSoftCall
import lemmas.Compiler.CompRunAllNormSoft

/-! # The invariant of the one-bell run's result at the class `OneStat` (track W5, aim 2)

The one-bell callee's `%done` run `runLCS2 envb (sfSnd CODE) ~ nm %done ~ gen0` of a nomm of the
class `OneStat` (the soft class of `oneRunS_of_soft`) returns a goal with the invariant `GInv`:
the `GRes` half of `comp_run_softChain2`, at the class `SoftChainOk2` that `softChain_static` gives.
The `GRes` half reads no rest: the class is taken at the EMPTY rest predicate (`fun _ => False`),
where `SoftCallOk` and `SoftMeanOk` are their static parts (`softCallOk_false`, `softMeanOk_false`),
so no induction hypothesis of the tower (`CCBelowD`) is asked.  From `GInv` the collapse of the
run answers (`shapeColT_some_s2`) and `+sure-of` of the root answers (`sureOf_some_ginv`).

* `softCallOk_false`, `softMeanOk_false`: the static parts, from `SoftCallStat` and `OneCallOk`;
* **`oneRun_ginv`**: `GInv` of the one-bell run's result at `OneStat`;
* `oneRun_shapeColT`: its collapse answers. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Comp SkaModel.SccLoop SkaModel.Glue

/-- **`SoftCallOk` at the empty rest predicate** (the static part of `softCallOk_one`): the code
entry, the ring, the need of `SoftCallStat`, and the `call.cole` entry of the callee. -/
theorem softCallOk_false {env envb : CallEnv} {CODE JETS CALLS JH COLE : Noun} {ht : Noun → Nat}
    {D : Bell → Prop} {h : Nat} {S ML B : Noun} {st : St Noun NeedOrd} {Y : GenRest → GenRest → Prop}
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {ms : Option Nomm} {p q : Nomm} {c : Bell} {k : Option Noun}
    (hro : RinOk (envb.ring c)) (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : SoftCallStat env envb CODE JH ht D h S st ms p q c k) :
    SoftCallOk envb CODE (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B) (fun _ => False) ms p q c k Y := by
  obtain ⟨⟨hcd, -, hhot, -⟩, ⟨nb, hnb⟩, -⟩ := hst
  have hro' : RinOkN (envb.ring c) := by
    cases e : envb.ring c with
    | none => trivial
    | some u => rw [e] at hro; exact hro
  exact softCallOk_of_stepK rfl hcd hro'
    ⟨COLE, JH, slot6846_memD hcs, by simp [memDCtx, nock_exec], hcole, hhot⟩ hnb (fun _ hE => hE.elim)

/-- **`SoftMeanOk` at the empty rest predicate** (the static part of `softMeanOk_one`). -/
theorem softMeanOk_false {env envb : CallEnv} {CODE JETS CALLS JH COLE : Noun} {ht : Noun → Nat}
    {D : Bell → Prop} {h : Nat} {S ML B : Noun} {st : St Noun NeedOrd} {Y : GenRest → GenRest → Prop}
    (hcs : slot? 190 (C JETS CALLS) = some COLE)
    {c : Bell} {k : Option Noun} (hcole : getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hcd : k.isSome = true → CodePure CODE envb c)
    (hst : (meanKonst envb c k).isSome = true ∨
      (OneCallOk env envb CODE JH ht D h S st c ∧ ∃ nb, envb.need c = some nb)) :
    SoftMeanOk envb CODE (memDCtx S (C CODE (C JETS CALLS)) JH ML (A 0) B) (fun _ => False) Y c k := by
  refine ⟨hcd, ?_⟩
  cases hk : meanKonst envb c k with
  | some n => exact ⟨NeedOrd.none, rfl, fun e => by cases e⟩
  | none =>
    rw [hk] at hst
    rcases hst with h0 | ⟨hok, nb, hnb⟩
    · cases h0
    · exact ⟨nb, hnb, fun _ => ⟨⟨envb.ring c, COLE, JH, slot6846_memD hcs, by simp [memDCtx, nock_exec], hcole,
        hok.2.2.1⟩, fun _ hE => hE.elim⟩⟩

/-- **THE ONE-BELL RUN'S RESULT HAS THE INVARIANT `GInv` AT THE CLASS `OneStat`**: the `GRes` half
of `comp_run_softChain2` at the class `softChain_static` gives at the empty rest predicate.  The
facts are those of `oneRunS_of_calls` but the tower's induction hypothesis (`CCBelowD`), the
height bound (`Above`) and the state facts `InlGateSt`, `SccsHas`, `+inlined`: the class's rest
parts are not read. -/
theorem oneRun_ginv {CODE JETS CALLS JH COLE : Noun} {env envb : CallEnv} {b : Bell} {nm : Nomm}
    {ht : Noun → Nat} {D : Bell → Prop}
    (hana : CodeAna CODE) (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : OneStat env envb CODE JH ht D (ht b.toNoun) (setOne b.toNoun) St.empty nm)
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 envb (sfSnd CODE) Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) =
      some (nex, g1)) :
    GInv g1.g nex.goal := by
  obtain ⟨hsh, hmean, hq⟩ := hst
  have hc : SoftChainOk2 envb (sfSnd CODE) CODE
      (memDCtx (setOne b.toNoun) (C CODE (C JETS CALLS)) JH (A 0) (A 0) b.toNoun) (fun _ => False)
      (ExtSE (fun _ => False)) true Option.none nm :=
    softChain_static (ctxK_memD _ _ _ _ _ _ _ _).1 (by simp [memDCtx, nock_exec]) hana
      (fun ms p q c k _ _ _ _ _ h => softCallOk_false hcs (hring c) (hcole c) h)
      (fun ms p q c k h => h.1.1.imp fun V hV => hV.1)
      (fun ms p q c k h => h.1.2.1)
      nm Option.none (fun s e => by cases e) hsh
      (hintAll_meanBells (T := fun _ => True) (fun c k hm hr _ => And.intro hm hr) nm Option.none hmean
        (fun _ _ => trivial) hq)
      (fun c k h => softMeanOk_false hcs (hcole c) h.2 h.1)
  exact ((comp_run_softChain2 rfl (by simp [memDCtx, nock_exec]) envb (sfSnd CODE) _ _
    (fun msup => yOkS_xnE (fun _ _ h => h) msup) nm true Option.none hc CGoalL.done
    (fun _ _ _ e => by cases e) []).2 (GenSf.ofGen gen0) nex g1 rfl hr).2.2.1

/-- **The collapse of the one-bell run answers at the class `OneStat`** (`shapeColT_some_s2`). -/
theorem oneRun_shapeColT {CODE JETS CALLS JH COLE : Noun} {env envb : CallEnv} {b : Bell} {nm : Nomm}
    {ht : Noun → Nat} {D : Bell → Prop}
    (hana : CodeAna CODE) (hring : ∀ c, RinOk (envb.ring c)) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (envb.ring c)))
    (hst : OneStat env envb CODE JH ht D (ht b.toNoun) (setOne b.toNoun) St.empty nm)
    {nex : NextL CSet} {g1 : GenSf (TreapMap mugF)}
    (hr : runLCS2 envb (sfSnd CODE) Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) =
      some (nex, g1)) (cape : Cape) :
    ∃ ord, shapeColT nex.laz cape = some ord :=
  Option.isSome_iff_exists.1 (shapeColT_some_s2 hr (oneRun_ginv hana hring hcs hcole hst hr) cape)

end Compiler
end Formalization

#check @Formalization.Compiler.softCallOk_false
#check @Formalization.Compiler.softMeanOk_false
#check @Formalization.Compiler.oneRun_ginv
#check @Formalization.Compiler.oneRun_shapeColT
#print axioms Formalization.Compiler.oneRun_ginv
#print axioms Formalization.Compiler.oneRun_shapeColT
