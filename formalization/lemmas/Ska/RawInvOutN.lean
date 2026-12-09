import lemmas.Ska.RawInvTopX

/-!
# Raw `+comp` output: `OptIn` of any output the renaming path describes

README Gaps 14, the whole-subject pass on `FragX`.  `optIn_toStraight_prep`
takes the equation of `toStraight`.  On the whole-subject pass
`+to-straight` takes its map path (`+kern` makes proxies), which on a run of
inputs renames by `ren ∘ unproxy` (`toStraightF_run`), and
`renameBlocks_ren` of track C says label by label that its output is the
renaming path by `ren` of the unproxied blocks.  So here
**`optIn_prepN`**: `optIn_toStraight_prep` for any output map `new` whose
every block is a block of the renaming path by an injective `ren` of the
blocks `bs` (the raw blocks with the start block moved to `0`), through
`optIn_renOutR` of `RawInvOutMain.lean` (the same for `optIn_toStraightR`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`optIn_toStraight_prep` for any output of the renaming path.** -/
theorem optIn_prepN [MapKeys Map] {bl bl' : Map Blob} {P : Nat → List Pole} {K : Nat → Nat → Prop}
    {ned : Need} {o : Nat}
    (hP : Prep P bl bl') (hrk : DownRk (upRk bl) bl) (haa : ArgsAboveR (upRk bl) bl)
    (hK : ∀ k r, K k r → r ∈ defsOf (P k)) (hl : ∀ r, ¬ LiveK bl K o r)
    (hn : BlkNodup bl') (hx : Cross bl') (ht : NoTr bl')
    (hX : ∀ k r, OpsRF (P k) r → NMem ned r) (hin : ∀ r, NMem ned r → ¬ Defd bl' r)
    {start : Blob} (hst : HoonMap.get bl' o = some start) {bs : Map Blob} (hbs0 : HoonMap.get bs 0 = some start)
    (hbso : HoonMap.get bs o = Option.none) (hbsk : ∀ k, k ≠ 0 → k ≠ o → HoonMap.get bs k = HoonMap.get bl' k)
    {ren : Nat → Nat} (hi : Inj ren) (hsurj : ∀ r', ∃ r, ren r = r') {new : Map Blob}
    (hnew : ∀ k b', HoonMap.get new k = some b' → ∃ b, HoonMap.get bs k = some b ∧ keepBlock bs ren k b = some (some b')) :
    OptIn new := by
  have e : upRk bl' = upRk bl := funext (upRk_prep hP)
  have rk' : DownRk (upRk bl') bl' := by rw [e]; exact downRk_prep hP hrk
  have aa' : ArgsAboveR (upRk bl') bl' := argsAboveR_upRk_prep hP haa
  exact optIn_renOutR hst hbs0 hbso hbsk hi hsurj hnew rk' hn hx ht (downPar_of_argsR aa' (jdownR_of_downRk rk'))
    (fun r hr => live_entry_of_prep hP hK hl hX hr) hin

end Raw
end SkaModel
end Formalization
