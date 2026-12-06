import lemmas.Ska.RunTotalSix

/-!
# The soft run returns: `runLCS2` (track W10, README Gaps 34)

T's totality (`Ret`, `RunT`, `Post`, `Ska/RunTotal*.lean`) is over any state with a `Gen` part
(`HasGen`); the case texts of `Ska/RawStCases.lean` are proved ONCE over a lift that returns
(`LiftRet`, `consG_ret` ... `n12G_ret`, `Ska/RunTotalCases.lean`).  Here they are put together for
the soft run:

* `HasGen (GenSf Map)` (`.g`), **`liftRet_liftS`**: `liftS` is a lift that returns.
* **`SoftCases env snd`**: the soft run's own steps at the invariant, the cases the texts leave as
  parameters (`+collapse-lazy-atom`, `+kerf`, the tail of `%6`: `ColRet`, `KerfRet`, `FinRet` of
  `collapseLazyAtomLS`, `kerfS`, `Raw.finS`), `+mede` under `%next` (`medeLS`), and the three
  cases that are the soft run's own text: `%6` under `%next` (`sixNextLCS`), `%2` (`callLS`),
  `%mean` (`Raw.meanS`).
* **`runLCS2_ret`**: from `SoftCases`, every run of `runLCS2 env snd sup nm` on a nomm with
  `RunPre env snd true` (the class of the `&` run: a soft call and a `%mean` with no constant are
  allowed), from a state in `%run` mode and a good goal, returns a `Post` (`RunT`).  The cases
  `%cons`, `%3`, `%4`, `%5`, `%6` under `%done` / `%pick`, `%7`, `%10`, `%11`, `%12` are the shared
  lemmas at `liftRet_liftS`; `%0` and `%1` off `%next` are `runLCHR_ret`'s, lifted.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The soft run's state has its `Gen` part in `.g`. -/
instance instHasGenGenSf : HasGen (GenSf Map) Map := ⟨GenSf.g⟩

/-- **`liftS` is a lift that returns**: the `CM` step on the `Gen` part, `soft.gen` kept. -/
theorem liftRet_liftS : LiftRet (Map := Map) (σ := GenSf Map) (fun m => liftS m) := by
  intro α m s Q h
  obtain ⟨x, g', e, q⟩ := h
  exact ⟨x, ⟨g', s.soft⟩, by show (m s.g).map _ = _; rw [show m s.g = some (x, g') from e]; rfl, q⟩

/-- **The soft run's own steps at the invariant** (what the shared case lemmas take as parameters,
and the three cases that are the soft run's own text). -/
structure SoftCases (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) : Prop where
  col : ColRet (σ := GenSf Map) (collapseLazyAtomLS (S := S))
  kerf : KerfRet (σ := GenSf Map) (kerfS (S := S) (Map := Map))
  fin : FinRet (σ := GenSf Map) (Raw.finS (S := S) (Map := Map))
  mede : ∀ (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (k : Noun) (s : GenSf Map), s.g.drop = false →
    NOK π s.g ⟨laz, th⟩ → Ret (medeLS th k laz) s fun o s' => Up s.g s'.g ∧ s'.g.drop = false ∧ HasB s'.g o
  six : ∀ (sup : Option Nomm) (p q r : Nomm), RunPre env snd true sup (Nomm.n6 p q r) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup p) → RunT (runLCS2 (S := S) (Map := Map) env snd sup q) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup r) →
    ∀ (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (s : GenSf Map), s.g.drop = false →
      Below s.g → NOK π s.g ⟨laz, th⟩ →
      Ret (sixNextLCS env.cod snd (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r)
        p q r 3 laz th region) s (Post π s)
  call : ∀ (sup : Option Nomm) (p q : Nomm) (info : Option (Bell × Option Noun)),
    RunPre env snd true sup (Nomm.n2 p q info) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup p) → RunT (runLCS2 (S := S) (Map := Map) env snd sup q) →
    RunT (callLS env (runLCS2 (S := S) (Map := Map) env snd sup p) (runLCS2 env snd sup q) p q info sup)
  mean : ∀ (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun),
    RunPre env snd true sup (Nomm.mean p b q body k) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup p) → RunT (runLCS2 (S := S) (Map := Map) env snd sup q) →
    RunT (runLCS2 (S := S) (Map := Map) env snd sup (Nomm.mean p b q body k))

/-- **The soft run returns and keeps the invariant**, at every `env`, `snd`, `sup`, on a nomm with
`RunPre env snd true`, given its own steps (`SoftCases`): from a state in `%run` mode and a good
goal, a `Post`. -/
theorem runLCS2_ret (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (hS : SoftCases S Map env snd) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunPre env snd true sup nm →
      RunT (runLCS2 (S := S) (Map := Map) env snd sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_consG]
    exact consG_ret liftRet_liftS (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      (hinted_some q sup hpre.2) π goal region g hd hf hg
  | n0 ax =>
    intro sup hpre π goal region g hd hf hg
    exact (liftRet_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n0 ax) sup trivial π goal region g.g
      hd hf hg)).mono fun _ _ h => h
  | n1 k =>
    intro sup hpre π goal region g hd hf hg
    cases goal with
    | next laz th =>
      show Ret (medeLS th k laz >>= fun o => pure (⟨ofSure Sure.bunt, jmp0 o⟩ : NextL S)) g (Post π g)
      refine Ret.bind (hS.mede π laz th k g hd hg) fun o g1 h1 => ?_
      exact Ret.pure (Post.of_up ⟨h1.1, h1.2.1, rfl, h1.2.2, lok_ofSure (sok_bunt _)⟩)
    | pick z o =>
      exact (liftRet_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n1 k) sup trivial π _ region g.g
        hd hf hg)).mono fun _ _ h => h
    | done =>
      exact (liftRet_liftS (runLCHR_ret env snd true (sixT env snd true) (Nomm.n1 k) sup trivial π _ region g.g
        hd hf hg)).mono fun _ _ h => h
  | n2 p q info ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    have hpre' := hpre
    rw [RunPre] at hpre
    exact hS.call sup p q info hpre' (ihp sup hpre.2.1) (ihq sup hpre.2.2) π goal region g hd hf hg
  | n3 p ihp =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n3G]
    exact n3G_ret liftRet_liftS hS.col (ihp sup hpre) π goal region g hd hf hg
  | n4 p ihp =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n4G]
    exact n4G_ret liftRet_liftS hS.col (ihp sup hpre) π goal region g hd hf hg
  | n5 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n5G]
    exact n5G_ret liftRet_liftS hS.col (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      π goal region g hd hf hg
  | n6 p q r ihp ihq ihr =>
    intro sup hpre π goal region g hd hf hg
    have hpre' := hpre
    rw [RunPre] at hpre
    have hp := ihp sup hpre.1
    have hq := ihq sup hpre.2.1
    have hr := ihr sup hpre.2.2
    have hhp := hinted_some p sup hpre.1
    cases goal with
    | next laz th => exact hS.six sup p q r hpre' hp hq hr π laz th region g hd hf hg
    | pick z o =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS hS.fin hp hq hr hhp π _ region g hd hf hg
    | done =>
      rw [Raw.runLCS2_eq_n6G _ _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      exact n6G_ret liftRet_liftS hS.fin hp hq hr hhp π _ region g hd hf hg
  | n7 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    exact n7T (ihp sup hpre.1) (ihq (some p) hpre.2) π goal region g hd hf hg
  | n10 a v q ihv ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n10G]
    exact n10G_ret liftRet_liftS hpre.1 (ihv sup hpre.2.1) (ihq sup hpre.2.2) (hinted_some v sup hpre.2.1)
      (hinted_some q sup hpre.2.2) π goal region g hd hf hg
  | n11s tag q body ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11sG]
    exact n11sG_ret liftRet_liftS (ihq sup hpre) π goal region g hd hf hg
  | n11d tag h q body ihh ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n11dG]
    exact n11dG_ret liftRet_liftS (ihh sup hpre.1) (ihq sup hpre.2) (hinted_some h sup hpre.1) π goal region g hd hf hg
  | n12 p q ihp ihq =>
    intro sup hpre π goal region g hd hf hg
    rw [RunPre] at hpre
    rw [Raw.runLCS2_eq_n12G]
    exact n12G_ret liftRet_liftS hS.kerf (ihp sup hpre.1) (ihq sup hpre.2) (hinted_some p sup hpre.1)
      π goal region g hd hf hg
  | mean p b q body k ihp ihq =>
    intro sup hpre
    have hpre' := hpre
    rw [RunPre] at hpre
    exact hS.mean sup p b q body k hpre' (ihp sup hpre.2.1) (ihq sup hpre.2.2)

#check @liftRet_liftS
#check @SoftCases
#check @runLCS2_ret

end Comp
end SkaModel
end Formalization
