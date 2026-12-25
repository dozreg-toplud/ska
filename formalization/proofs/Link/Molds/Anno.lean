import proofs.Link.Support.SecondFactBase
import proofs.Link.Molds.Sock
import proofs.Link.Library.All
import proofs.Sound.Analysis.CallGraph
import proofs.Link.Analysis.Anno
import proofs.Sound.Analysis.Bake

/-!
# The mold `[=sock src=spring]` (`+$ sock-anno`, Hoon line 747)

The model's type is the structure `Anno` (`proofs/Sound/Analysis/Pi.lean`) with the encoder `Anno.toNoun`.  `+$  spring` is
`*`: its model is a bare `Noun`, with nothing to prove.  The encoder is not recursive: a script names the equation
`Anno.toNoun_mk`, which opens it at a constructor only.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- The encoder by constructor (named in the `simp` of the entry). -/
theorem Anno.toNoun_mk (s : Sock) (r : Noun) : (Anno.mk s r).toNoun = C s.toNoun r := rfl

theorem Anno.toNoun_ne_atom (a : Anno) (k : Nat) : a.toNoun ≠ A k := by
  simp [Anno.toNoun, A, C]

theorem Anno.atom_ne_toNoun (a : Anno) (k : Nat) : A k ≠ a.toNoun := (Anno.toNoun_ne_atom a k).symm

/-- `+pull:so` returns at an axis that is not 0 (`+patch-prod` asks the registered link for its value). -/
theorem soPull_some (s : Sock) {a : Nat} (h : ¬a = 0) : So.pull s a = some ((So.pull s a).getD Sock.void) := by
  obtain ⟨p, hp⟩ := Compiler.so_pull_some h s
  rw [hp]; rfl

/-! ## Library links at an opened value

The encoder of a cape opens at a constructor, and the registered link of `+all:ca` is stated on the encoder: its
three instances. -/

theorem caAll_link_yes (lib : Lib) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ca.all.battery (C (A 0) ctx)) Pill.ca.all.battery = some (Tone.zero (A 0)) :=
  caAll_link lib Cape.yes ctx gul tr

theorem caAll_link_no (lib : Lib) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ca.all.battery (C (A 1) ctx)) Pill.ca.all.battery = some (Tone.zero (A 1)) :=
  caAll_link lib Cape.no ctx gul tr

theorem caAll_link_cell (lib : Lib) (c d : Cape) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ca.all.battery (C (C c.toNoun d.toNoun) ctx)) Pill.ca.all.battery
      = some (Tone.zero (flag (Ca.all (Cape.cell c d)))) :=
  caAll_link lib (Cape.cell c d) ctx gul tr

/-- The last branch of the model `uniSock` is never taken: a cape that is not `|` and not all `&` is a cell. -/
theorem capes_cell {ca cb : Cape} {P : Prop} (h : ∀ ah aT bh bT : Cape, ca = Cape.cell ah aT → cb = Cape.cell bh bT → False)
    (h1 : ¬Ca.all ca = true) (h2 : ¬Ca.all cb = true) (h3 : ¬ca = Cape.no) (h4 : ¬cb = Cape.no) : P := by
  cases ca with
  | yes => exact absurd rfl h1
  | no => exact absurd rfl h3
  | cell ah aT =>
    cases cb with
    | yes => exact absurd rfl h2
    | no => exact absurd rfl h4
    | cell bh bT => exact (h ah aT bh bT rfl rfl).elim

/-! ## `+norm-sock` with the Hoon's recursion

The model `Bake.normSockH` (`proofs/Sound/Analysis/Bake.lean`) is a wrapper of the recursion `normCD` on a cape and its data; the
Hoon recurses on the sock itself.  `normSockR` is the restated function on socks and `normSock_eq` the equation the
script opens with. -/

/-- The last lines of `+norm-sock`: the two normalized halves put together; `none` is the `?>`. -/
def normJoin : Sock → Sock → Option Sock
  | Sock.mk c1 d1, Sock.mk c2 d2 =>
    if c1 = Cape.no ∧ c2 = Cape.no then some (Sock.mk Cape.no (A 0)) else
    some (Sock.mk (if (c1 = Cape.yes ∨ c1 = Cape.no) ∧ c1 = c2 then c1 else Cape.cell c1 c2) (C d1 d2))
  | _, _ => none

/-- `+norm-sock`, by recursion on the sock. -/
def normSockR : Sock → Option Sock
  | Sock.void => some Sock.void
  | Sock.mk Cape.no _ => some (Sock.mk Cape.no (A 0))
  | Sock.mk Cape.yes d => some (Sock.mk Cape.yes d)
  | Sock.mk (Cape.cell _ _) (Noun.atom _) => none
  | Sock.mk (Cape.cell h t) (Noun.cell dh dt) =>
    (normSockR (Sock.mk h dh)).bind fun l => (normSockR (Sock.mk t dt)).bind fun r => normJoin l r
termination_by s => So.depth s
decreasing_by all_goals simp only [So.depth, So.capeDepth]; omega

theorem normSockR_mk : ∀ (c : Cape) (d : Noun),
    normSockR (Sock.mk c d) = (Bake.normCD c d).map fun p => Sock.mk p.1 p.2
  | Cape.no, _ => by simp [normSockR, Bake.normCD]
  | Cape.yes, _ => by simp [normSockR, Bake.normCD]
  | Cape.cell _ _, Noun.atom _ => by simp [normSockR, Bake.normCD]
  | Cape.cell h t, Noun.cell dh dt => by
    rw [normSockR, normSockR_mk h dh, normSockR_mk t dt, Bake.normCD]
    cases Bake.normCD h dh with
    | none => rfl
    | some l =>
      cases Bake.normCD t dt with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Option.bind_some, normJoin]
        split <;> rfl

/-- **The equation for the link**: `rw [normSock_eq]; fun_induction normSockR s <;> intros`. -/
theorem normSock_eq (s : Sock) : Bake.normSockH s = normSockR s := by
  cases s with
  | void => simp [Bake.normSockH, normSockR]
  | mk c d => rw [normSockR_mk]; rfl

end Link
end Formalization
