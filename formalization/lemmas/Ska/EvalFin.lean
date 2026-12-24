import lemmas.Ska.Sock
import lemmas.Run.Model.Ska.FolLoop

/-!
# `+eval-finalized`'s trap and `+mean-konst` (the fifth Hoon round, 2026-12-22, track RN1)

The trap `nomm-loop` of `+eval-finalized` (`efGo`, with `haveAx`, `haveO`, `andS`, `FlagTab`) MOVED here from
`lemmas/Ska/PokeFlags.lean`, text unchanged, and `hintFree` and `known` from `lemmas/Ska/Know.lean`: since the
round `+mean-konst` (Hoon 4603) takes the bell alone and runs `+eval-finalized` on it, so the environments of the
model's driver (`Drv.envOf`, `Drv.senvOf` of `lemmas/Fin/FinEnvDef.lean`) read **`meanKonstF`**, and they must not
import the model of the analysis (`lemmas/Ska/FolLoop.lean` has a `Gen` of its own).  This file imports the socks
alone.  `darn_ret`: `+darn:so` returns at an axis that is not `0` (the text of `darn_some` of
`lemmas/Ska/KnowMeets.lean`, for `lemmas/Total/KonstRet.lean`).
-/

namespace Formalization
namespace SkaModel

open Nock

namespace Bake

/-- `?(hint-safe %fast %memo)`: the hints a literal can drop. -/
def hintFree (tag : Nat) : Bool := hintSafe tag || tag == Tag.fast || tag == Tag.memo

/-- A fully known sock's data: `?=(^ sock)` and `(all:ca cape)`. -/
def known : Sock → Option Noun
  | Sock.mk c d => if Ca.all c = true then some d else none
  | Sock.void => none

end Bake

namespace PokeF

open Nock Bake

/-- `+have` of `+eval-finalized` past its assert: whether the sock knows the
cells down to `axe`.  The loop of the Hoon, line by line (round of
2026-12-17): `?:  =(1 axe)  &`, then `?@  sock  &` (`%void`), then
`?:  |(?=(%| cape.sock) ?=(@ data.sock))  |` (nothing known here, or a known
atom: a fetch below it crashes), then the descent by `+cap`. -/
def haveAx (s : Sock) (axe : Nat) : Bool :=
  if axe ≤ 1 then true else
  match s with
  | Sock.void => true
  | Sock.mk Cape.no _ => false
  | Sock.mk _ (Noun.atom _) => false
  | Sock.mk _ _ => if cap axe = 2 then haveAx (So.hed s) (mas axe) else haveAx (So.tel s) (mas axe)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+have` with its assert `?<  =(0 axe)`. -/
def haveO (s : Sock) (axe : Nat) : Option Bool := if axe = 0 then none else some (haveAx s axe)

/-- The flags `[pure total]` of the entries of `acc`, by bell. -/
abbrev FlagTab := Bell → Option (Bool × Bool)

/-- `?&(a b)` when `b` runs only if `a` is `&`. -/
def andS (a b : Option Bool) : Option Bool :=
  match a with
  | some true => b
  | some false => some false
  | none => none

/-- The trap `nomm-loop` of `+eval-finalized` on the sock `sub`. -/
def efGo (ft : FlagTab) : Sock → Nomm → Option (Sock × Bool × Bool)
  | sub, Nomm.cons p q =>
    (efGo ft sub p).bind fun rp => (efGo ft sub q).map fun rq =>
      (So.knit rp.1 rq.1, rp.2.1 && rq.2.1, rp.2.2 && rq.2.2)
  | sub, Nomm.n0 p =>
    if p = 0 then some (Sock.void, false, false) else
    (So.pull sub p).bind fun s => (haveO sub p).map fun h => (s, h, h)
  | _, Nomm.n1 p => some (Sock.mk Cape.yes p, true, true)
  | sub, Nomm.n2 p q info =>
    let ip : Option Bool := match info with
      | none => some false
      | some i => (ft i.1).map (·.1)
    let it : Option Bool := match info with
      | none => some false
      | some i => (ft i.1).map (·.2)
    (andS ((efGo ft sub p).map (·.2.1)) (andS ((efGo ft sub q).map (·.2.1)) ip)).bind fun pu =>
    (andS ((efGo ft sub p).map (·.2.2)) (andS ((efGo ft sub q).map (·.2.2)) it)).map fun to =>
      (Sock.dunno, pu, to)
  | sub, Nomm.n3 p => (efGo ft sub p).map fun r => (Sock.dunno, r.2.1, r.2.2)
  | _, Nomm.n4 _ => some (Sock.dunno, false, false)
  | sub, Nomm.n5 p q =>
    (andS ((efGo ft sub p).map (·.2.1)) ((efGo ft sub q).map (·.2.1))).bind fun pu =>
    (andS ((efGo ft sub p).map (·.2.2)) ((efGo ft sub q).map (·.2.2))).map fun to =>
      (Sock.dunno, pu, to)
  | sub, Nomm.n6 _ q r =>
    (efGo ft sub q).bind fun y => (efGo ft sub r).map fun n => (So.purr y.1 n.1, false, false)
  | sub, Nomm.n7 p q =>
    (efGo ft sub p).bind fun rp => (efGo ft rp.1 q).map fun rq =>
      (rq.1, rp.2.1 && rq.2.1, rp.2.2 && rq.2.2)
  | sub, Nomm.n10 a v q =>
    (efGo ft sub v).bind fun don => (efGo ft sub q).bind fun rec => (haveO rec.1 a).bind fun got =>
    (So.darn rec.1 a don.1).map fun s =>
      (s, rec.2.1 && don.2.1 && got, rec.2.2 && don.2.2 && got)
  | sub, Nomm.n11s _ q _ => (efGo ft sub q).map fun r => (r.1, false, r.2.2)
  | sub, Nomm.n11d tag h q _ =>
    (efGo ft sub h).bind fun tok => (efGo ft sub q).map fun fol =>
      (fol.1, hintFree tag && tok.2.1 && fol.2.1, tok.2.2 && fol.2.2)
  | _, Nomm.n12 _ _ => some (Sock.dunno, false, false)
  | sub, Nomm.mean p _ q _ _ =>
    (efGo ft sub p).bind fun tok => (efGo ft sub q).map fun fol =>
      (fol.1, tok.2.1 && fol.2.1, tok.2.2 && fol.2.2)

/-- **`+mean-konst`** (round of 2026-12-22, Hoon 4603): `+eval-finalized` of the bell on the nomm table `nm`
and the `pure` flags `pu` (the product sock and `pure` of `efGo` do not read the `total` halves); a constant
when it says `pure` and the product sock is a cell `[cape data]` whose cape is `&` everywhere: the data.
`none`: `+eval-finalized` crashes; `some none`: no constant. -/
def meanKonstF (nm : Bell → Option Nomm) (pu : Bell → Option Bool) (b : Bell) : Option (Option Noun) :=
  (nm b).bind fun n => (efGo (fun c => (pu c).map fun p => (p, false)) b.less n).map fun r =>
    if r.2.1 then known r.1 else Option.none

theorem darnDown_ret : ∀ (axe : Nat) (one two : Sock) (acc : List (Nat × Sock)), axe ≠ 0 →
    ∃ s, So.darnDown one axe two acc = some s := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro one two acc h0
  rw [So.darnDown.eq_def]
  split
  · exact ⟨_, rfl⟩
  · rename_i hstop
    have h2' : 2 ≤ axe := by omega
    have hm : mas axe ≠ 0 := by have := mas_pos axe h2'; omega
    split
    · exact ih _ (mas_lt axe h2') _ _ _ hm
    · exact ih _ (mas_lt axe h2') _ _ _ hm

/-- `+darn:so` crashes only at axis `0`. -/
theorem darn_ret (one two : Sock) {axe : Nat} (h0 : axe ≠ 0) : ∃ s, So.darn one axe two = some s := by
  unfold So.darn
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact darnDown_ret axe one two [] h0

end PokeF
end SkaModel
end Formalization
