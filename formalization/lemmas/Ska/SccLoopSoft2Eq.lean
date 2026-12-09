import lemmas.Ska.SccLoopSoft2

/-! # Where `runLCS2` is `runLCS` (README Gaps 21.20)

`runLCS2` differs from `runLCS` at four places only: `%1` on `%next` (`medeLS` for
`liftS (medeL ..)`) and the `+collapse-lazy-atom` of `%3`, `%4`, `%5` on `%next`
(`collapseLazyAtomLS` for `liftS (collapseLazyAtomL ..)`); everything else is the same text.
Both differ only through `crashNeedS`, which is `crashNeed` at a block that is not soft.
`LiftsAt sm m n`: on every state whose soft map is `sm`, `m` is `liftS n`.  Proved in
`CollapseSpecSoft` (track M47) and `MedeSpec` (track M57), where they moved:
* `crashNeedS_lifts`: at a block not in `sm`;
* `medeLoopS_lifts`: at a block not in `sm`, or where the constant fits the need (`medeOk`:
  track K's `MedeFits`, no atom where a cell is needed);
* `medeLS_lifts`: when every node of the lazy need is such a block (`LazyAll`), the walk's
  needs being those `sureRequireLook` gives;
* `collapseLazyAtomLS_lifts`: when no bond or fork block of the lazy need is soft and asks a
  cell (`colOk`). -/
