import proofs.Link.Library.Sock
import proofs.Link.Analysis.Lib

/-!
# Library links: the rest of the core `so` of `sur/sock.hoon`

The gates of `+so` that read arms of their context (`+knit-fold`, `+purr`, `+pull`, `+darn`), and `+knit`,
`+cell`, `+dark` and `+huge`, which read nothing, from their
November links on the pill (`proofs/Link/Analysis/Lib.lean`: `so_knit_pill`, ..), moved to `minkR`.  The context is
the pill's own core of `+so`, `C so.battery Pill.lib` (`+huge` reads nothing: any context).  A gate whose model
is partial (`So.huge`, `So.pull`, `So.darn` return an `Option`: a crash of the Hoon) is linked where the model
returns: the hypothesis `h`, kind `rw`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+huge:so`**, where the model returns. -/
theorem soHuge_link (lib : Lib) (s1 s2 : Sock) (b : Bool) (ctx gul : Noun) (tr : Trace)
    (h : So.huge s1 s2 = some b) :
    minkR lib gul tr (C so.huge.battery (C (C s1.toNoun s2.toNoun) ctx)) so.huge.battery
      = some (Tone.zero (flag b)) :=
  minkR_of_nock lib gul tr (by rw [so_huge_gate, h]; rfl)

/-- **`+fits:so`**, where the model returns: the model is that of `+huge:so`. -/
theorem soFits_link (lib : Lib) (s1 s2 : Sock) (b : Bool) (ctx gul : Noun) (tr : Trace)
    (h : So.huge s1 s2 = some b) :
    minkR lib gul tr (C so.fits.battery (C (C s1.toNoun s2.toNoun) ctx)) so.fits.battery
      = some (Tone.zero (flag b)) :=
  minkR_of_nock lib gul tr (by rw [so_fits_gate, h]; rfl)

/-- **`+knit:so`**. -/
theorem soKnit_link (lib : Lib) (s1 s2 : Sock) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.knit.battery (C (C s1.toNoun s2.toNoun) (C so.battery Pill.lib))) so.knit.battery
      = some (Tone.zero (So.knit s1 s2).toNoun) :=
  minkR_of_nock lib gul tr (so_knit_gate _ s1 s2)

/-- **`+knit-fold:so`**. -/
theorem soKnitFold_link (lib : Lib) (s1 s2 : Sock) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.knit_fold.battery (C (C s1.toNoun s2.toNoun) (C so.battery Pill.lib)))
      so.knit_fold.battery = some (Tone.zero (So.knitFold s1 s2).toNoun) :=
  minkR_of_nock lib gul tr (so_knit_fold_pill s1 s2)

/-- **`+cell:so`**: it reads nothing from its context. -/
theorem soCell_link (lib : Lib) (s : Sock) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.cell.battery (C s.toNoun ctx)) so.cell.battery
      = some (Tone.zero (flag (So.cell s))) :=
  minkR_of_nock lib gul tr (by rw [so_cell_gate]; rfl)

/-- **`+dark:so`**: it reads nothing from its context. -/
theorem soDark_link (lib : Lib) (s : Sock) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.dark.battery (C s.toNoun ctx)) so.dark.battery
      = some (Tone.zero (flag (So.dark s))) :=
  minkR_of_nock lib gul tr (by rw [so_dark_gate]; rfl)

/-- **`+purr:so`**. -/
theorem soPurr_link (lib : Lib) (s1 s2 : Sock) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C so.purr.battery (C (C s1.toNoun s2.toNoun) (C so.battery Pill.lib))) so.purr.battery
      = some (Tone.zero (So.purr s1 s2).toNoun) :=
  minkR_of_nock lib gul tr (so_purr_pill s1 s2)

/-- **`+pull:so`**, where the model returns. -/
theorem soPull_link (lib : Lib) (s r : Sock) (axe : Nat) (gul : Noun) (tr : Trace) (h : So.pull s axe = some r) :
    minkR lib gul tr (C so.pull.battery (C (C s.toNoun (A axe)) (C so.battery Pill.lib))) so.pull.battery
      = some (Tone.zero r.toNoun) :=
  minkR_of_nock lib gul tr (by rw [so_pull_pill, h]; rfl)

/-- **`+darn:so`**, where the model returns. -/
theorem soDarn_link (lib : Lib) (one two r : Sock) (axe : Nat) (gul : Noun) (tr : Trace)
    (h : So.darn one axe two = some r) :
    minkR lib gul tr (C so.darn.battery (C (C one.toNoun (C (A axe) two.toNoun)) (C so.battery Pill.lib)))
      so.darn.battery = some (Tone.zero r.toNoun) :=
  minkR_of_nock lib gul tr (by rw [so_darn_pill, h]; rfl)

end Link
end Formalization
