module

public import proofs.generated.Pill.Cue.J006

/-
A piece of the proof that `cue pill = some root` (proofs/generated/tools/pill.md, section 4, says what each file of
this directory holds).  Written by the script proofs/generated/tools/pill2cue.py from pill/steel.pill; do not edit.
-/

@[expose] public section

namespace Formalization
namespace Pill
namespace Cue

open Nock CueRel

/-- The table of the nouns of the pill that a reference points to, in the
order in which their decoding ends (23601 entries): the bit where each starts
and the noun. -/
noncomputable def KV (j : Nat) : Nat × Noun :=
  bif Nat.ble 11501 j then
    bif Nat.ble 18967 j then
      bif Nat.ble 22688 j then
        KV6 j
      else
        KV5 j
    else
      bif Nat.ble 15297 j then
        KV4 j
      else
        KV3 j
  else
    bif Nat.ble 3844 j then
      bif Nat.ble 7652 j then
        KV2 j
      else
        KV1 j
    else
      KV0 j

end Cue
end Pill
end Formalization

end
