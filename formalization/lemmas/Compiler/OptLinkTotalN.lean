import lemmas.Compiler.OptLinkTotalWalkStep

/-!
# The converse of `+optimize` at one `N = nargs`

`PassTotal` (`OptLinkTotalOnce.lean`) asks `+alias` to return at every `n`,
which is false (`not_aliasRet`); `AliasRetN` (`aliasRetN_of`) asks
`ReadsIn n` besides.  The driver calls `+alias` at `s.nargs` only, and the
loop keeps `nargs` (`withBlocks`), so here everything is at one `N`:

* `ReadsKeep P N J`: every pass the driver runs keeps `ReadsIn N` on blocks
  with `J` (and `TopoInvR` where the driver gives it);
* `PassTotalN P ρ L N J`: `PassTotal` with the field `alias` at `N` only,
  on blocks with `ReadsIn N`, and `ReadsKeep` as a field;
* `structLoop_reads`, **`optimizeOnce_totalN`**, **`optLoop_totalN`**,
  **`optimizeF_totalN`**: the old proofs, carrying `ReadsIn N` and
  `s.nargs = N`;
* **`passTotalN_of`**: `PassTotalN` at `DInvR` for the passes of the Hoon,
  from `aliasRetN_of` and `switchRet_of`, given `ReadsKeep`;
* **`opt_gate_totalN_of`**: the pill's `+optimize` returns.
-/

namespace Formalization
namespace Compiler

open Nock SkaModel

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map]

/-- **Every pass of the driver keeps `ReadsIn N`** on blocks with `J`, with
`TopoInvR` where the driver has it. -/
structure ReadsKeep (P : Opt.Passes Map) (N : Nat) (J : Map Blob → Prop) : Prop where
  hops : ∀ fuel bl topo rev ch bl', J bl → Opt.TopoInvR bl topo rev → ReadsIn N bl →
    Opt.removeHops fuel bl rev topo = some (ch, bl') → ReadsIn N bl'
  rub : ∀ bl ch bl', J bl → ReadsIn N bl → Opt.removeUselessBranching bl = some (ch, bl') → ReadsIn N bl'
  middle : ∀ fuel bl ch bl', J bl → ReadsIn N bl → Opt.removeEmptyMiddle fuel bl = some (ch, bl') →
    ReadsIn N bl'
  alias : ∀ bl topo rev f bl', J bl → Opt.TopoInvR bl topo rev → ReadsIn N bl →
    P.alias N bl rev topo = some (f, bl') → ReadsIn N bl'
  trim : ∀ bl topo rev bl', J bl → Opt.TopoInvR bl topo rev → ReadsIn N bl → P.trim bl topo rev = some bl' →
    ReadsIn N bl'
  dead : ∀ bl topo rev bl', J bl → Opt.TopoInvR bl topo rev → ReadsIn N bl →
    Opt.removeDeadCode bl topo.reverse = some bl' → ReadsIn N bl'

/-- **`PassTotal` at one `N`**: `+alias` is asked to return at `N` only, on
blocks with `ReadsIn N`, and every pass keeps `ReadsIn N`. -/
structure PassTotalN (P : Opt.Passes Map) (ρ : Nat → Nat) (L : List Nat) (N : Nat) (J : Map Blob → Prop) :
    Prop where
  drv : ∀ fuel, Opt.DriverHyp fuel P J Opt.TopoInvR (fun _ _ => True)
  alias : ∀ bl topo rev, StInv ρ L bl → J bl → ReadsIn N bl → Opt.TopoInvR bl topo rev →
    ∃ f bl', P.alias N bl rev topo = some (f, bl') ∧ StInv ρ L bl' ∧
      LexLe (mu ρ L bl') (mu ρ L bl) ∧ (f = true → LexLt (mu ρ L bl') (mu ρ L bl))
  trim : ∀ bl topo rev, StInv ρ L bl → J bl → Opt.TopoInvR bl topo rev →
    ∃ bl', P.trim bl topo rev = some bl' ∧ StInv ρ L bl' ∧ LexLe (mu ρ L bl') (mu ρ L bl)
  switch : ∀ bl, StInv ρ L bl → J bl → (P.switch bl).isSome
  keep : ReadsKeep P N J

/-- **What the premise `R` of the FIRST round owes** in place of `ReadsIn N` (tracks O8, O12): the
structural loop of `+optimize-once` (`+bb-topo`, then `structLoop` at the same fuel, as `optimizeOnce`
runs it) takes blocks with `StInv`, `J` and `R` to an output `r = (topo, rev, blocks)` with `R' r`,
and `+alias` returns on blocks with the invariants and `R'`, with `ReadsIn N` after (the later rounds
run on `ReadsIn N`).  `ReadsIn N` owes nothing besides `PassTotalN` (`PassTotalN.first`, through
`structLoop_reads`); `ReadsIn N` at the blocks the walk of `+alias` keeps on the loop's output owes
nothing either (`firstKeep_kept`, `OptLinkTotalFold.lean`). -/
structure FirstKeep (P : Opt.Passes Map) (ρ : Nat → Nat) (L : List Nat) (N : Nat) (J : Map Blob → Prop)
    (R : Map Blob → Prop) (R' : List Nat × Map (List Nat) × Map Blob → Prop) : Prop where
  loop : ∀ fuel bl topo r, StInv ρ L bl → J bl → R bl → Opt.bbTopo fuel bl = some topo →
    Opt.structLoop fuel fuel bl topo (Opt.revCfg bl topo) = some r → R' r
  alias : ∀ bl topo rev, StInv ρ L bl → J bl → R' (topo, rev, bl) → Opt.TopoInvR bl topo rev →
    ∃ f bl', P.alias N bl rev topo = some (f, bl') ∧ StInv ρ L bl' ∧ ReadsIn N bl' ∧
      LexLe (mu ρ L bl') (mu ρ L bl) ∧ (f = true → LexLt (mu ρ L bl') (mu ρ L bl))

variable {P : Opt.Passes Map} {ρ : Nat → Nat} {L : List Nat} {N : Nat} {J : Map Blob → Prop}

/-- The structural loop keeps any `R` that its three passes keep (`ReadsIn N`: `ReadsKeep`). -/
theorem structLoop_reads {fuel : Nat} (H : Opt.DriverHyp fuel P J Opt.TopoInvR (fun _ _ => True))
    {R : Map Blob → Prop}
    (Kh : ∀ fuel bl topo rev ch bl', J bl → Opt.TopoInvR bl topo rev → R bl →
      Opt.removeHops fuel bl rev topo = some (ch, bl') → R bl')
    (Kr : ∀ bl ch bl', J bl → R bl → Opt.removeUselessBranching bl = some (ch, bl') → R bl')
    (Km : ∀ fuel bl ch bl', J bl → R bl → Opt.removeEmptyMiddle fuel bl = some (ch, bl') → R bl') :
    ∀ (n : Nat) (bl : Map Blob) topo rev r, J bl → Opt.TopoInvR bl topo rev → R bl →
      Opt.structLoop fuel n bl topo rev = some r → R r.2.2
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, bl, topo, rev, r, hb, hi, hR, h => by
    simp only [Opt.structLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, b1⟩, h1, ⟨c2, b2⟩, h2, ⟨c3, b3⟩, h3, h⟩ := h
    obtain ⟨-, j1, -⟩ := H.hops _ _ _ _ _ hb hi h1
    obtain ⟨-, j2, -⟩ := H.rub b1 topo rev _ _ j1 h2
    obtain ⟨-, j3, -⟩ := H.middle b2 topo rev _ _ j2 h3
    have R1 := Kh _ _ _ _ _ _ hb hi hR h1
    have R2 := Kr _ _ _ j1 R1 h2
    have R3 := Km _ _ _ _ j2 R2 h3
    simp only at h
    by_cases hc : (c1 || c2 || c3) = false
    · simp only [hc, Bool.not_false, if_true, Option.some.injEq] at h
      subst h
      exact R3
    · simp only [Bool.not_eq_false] at hc
      simp only [hc, Bool.not_true, if_false, Bool.false_eq_true] at h
      obtain ⟨topo', ht, h⟩ := Option.bind_eq_some_iff.mp h
      exact structLoop_reads H Kh Kr Km n b3 topo' _ r j3 (H.topo _ _ j3 ht) R3 h

/-- `ReadsIn N` as the premise of the first round: `PassTotalN` gives what it owes (`R'`: `ReadsIn N`
of the loop's output). -/
theorem PassTotalN.first (H : PassTotalN P ρ L N J) : FirstKeep P ρ L N J (ReadsIn N) (fun r => ReadsIn N r.2.2) where
  loop := fun fuel bl topo r _ hJ hR ht h =>
    structLoop_reads (H.drv fuel) H.keep.hops H.keep.rub H.keep.middle fuel bl topo _ r hJ
      ((H.drv fuel).topo _ _ hJ ht) hR h
  alias := fun bl topo rev hI hJ hR hT => by
    obtain ⟨f, bl', e, I', l', s'⟩ := H.alias bl topo rev hI hJ hR hT
    obtain ⟨-, J', T'⟩ := (H.drv 0).alias _ _ _ _ _ _ hJ hT e
    exact ⟨f, bl', e, I', H.keep.alias _ _ _ _ _ hJ hT hR e, l', s'⟩

/-- **`+optimize-once` returns at `N = nargs`**, past a bound on the fuel,
from blocks with `StInv`, `J` and a premise `R` that owes `FirstKeep` (`ReadsIn N`:
`H.first`), gives `StInv`, `J` and `ReadsIn N`, does not raise the measure and
lowers it when it reports a change. -/
theorem optimizeOnce_totalN (H : PassTotalN P ρ L N J) {R : Map Blob → Prop}
    {R' : List Nat × Map (List Nat) × Map Blob → Prop} (F : FirstKeep P ρ L N J R R')
    (s : Straight Map) (hN : s.nargs = N)
    (hI : StInv ρ L s.blocks) (hJ : J s.blocks) (hR : R s.blocks) :
    ∃ F r, ∀ fuel, F ≤ fuel → Opt.optimizeOnce fuel P s = some r ∧ StInv ρ L r.2.blocks ∧ J r.2.blocks ∧
      ReadsIn N r.2.blocks ∧
      LexLe (mu ρ L r.2.blocks) (mu ρ L s.blocks) ∧ (r.1 = true → LexLt (mu ρ L r.2.blocks) (mu ρ L s.blocks)) ∧
      r.2 = Opt.withBlocks s r.2.blocks := by
  obtain ⟨F0, topo0, hF0⟩ := bbTopo_stable hI.acyclic hI.closed hI.zero
  have t0 := Opt.topoInv_revCfg (Opt.bbTopo_ok hI.acyclic (hF0 F0 (Nat.le_refl _)))
  obtain ⟨Fl, ⟨tp, rv, bs⟩, hFl⟩ := structLoop_total ρ L s.blocks topo0 _ hI t0
  obtain ⟨el, Il, tl, ll⟩ := hFl (F0 + Fl) (F0 + Fl) (by omega) (by omega)
  have tR0 := (H.drv (F0 + Fl)).topo _ _ hJ (hF0 _ (by omega))
  obtain ⟨-, Jl, tRl⟩ := Opt.structLoop_keeps (H.drv (F0 + Fl)) (fun _ _ => trivial) (F0 + Fl) s.blocks topo0 _ _ hJ tR0 el
  have Rl := F.loop (F0 + Fl) s.blocks topo0 _ hI hJ hR (hF0 _ (by omega)) el
  obtain ⟨fa, ba, ea, Ia, Ra, la, sa⟩ := F.alias bs tp rv Il Jl Rl tRl
  obtain ⟨-, Ja, tRa⟩ := (H.drv 0).alias _ _ _ _ _ _ Jl tRl ea
  obtain ⟨bt, et, It, lt⟩ := H.trim ba (topoF ba tp) _ Ia Ja tRa
  obtain ⟨-, Jt, tRt⟩ := (H.drv 0).trim _ _ _ _ Ja tRa et
  have Rt := H.keep.trim _ _ _ _ Ja tRa Ra et
  obtain ⟨bd, ed⟩ := Option.isSome_iff_exists.1
    (dead_isSome (bl := bt) (revTopo := (topoF ba tp).reverse) fun o ho => tRt.1.1.2.2.1 o (List.mem_reverse.mp ho))
  obtain ⟨Id, td, ld⟩ := dead_step It tRt.1 ed
  obtain ⟨-, Jd, tRd⟩ := (H.drv 0).dead _ _ _ _ Jt tRt ed
  have Rd := H.keep.dead _ _ _ _ Jt tRt Rt ed
  obtain ⟨Fh, ⟨c1, b1⟩, hFh⟩ := removeHops_stable td Id.acyclic Id.arity
  obtain ⟨I1, l1, s1⟩ := hops_inv_step Id td (hFh Fh (Nat.le_refl _))
  obtain ⟨⟨c2, b2⟩, h2⟩ := Option.isSome_iff_exists.1 (rub_isSome I1.closed I1.two)
  obtain ⟨I2, l2, s2⟩ := rub_inv_step I1 h2
  obtain ⟨Fm, ⟨c3, b3⟩, hFm⟩ := removeEmptyMiddle_stable I2.acyclic I2.closed I2.arity
  obtain ⟨I3, l3, s3⟩ := mid_inv_step I2 (hFm Fm (Nat.le_refl _))
  obtain ⟨-, J1, -⟩ := (H.drv Fh).hops _ _ _ _ _ Jd tRd (hFh Fh (Nat.le_refl _))
  obtain ⟨-, J2, -⟩ := (H.drv 0).rub _ [] HoonMap.empty _ _ J1 h2
  obtain ⟨-, J3, -⟩ := (H.drv Fm).middle _ [] HoonMap.empty _ _ J2 (hFm Fm (Nat.le_refl _))
  have R1 := H.keep.hops _ _ _ _ _ _ Jd tRd Rd (hFh Fh (Nat.le_refl _))
  have R2 := H.keep.rub _ _ _ J1 R1 h2
  have R3 := H.keep.middle _ _ _ _ J2 R2 (hFm Fm (Nat.le_refl _))
  have lpost : LexLe (mu ρ L b3) (mu ρ L ba) := lexLe_trans l3 (lexLe_trans l2 (lexLe_trans l1 (lexLe_trans ld lt)))
  refine ⟨F0 + Fl + Fh + Fm, (fa || c1 || c2 || c3, Opt.withBlocks s b3), fun fuel hf => ?_⟩
  obtain ⟨el', -⟩ := hFl fuel fuel (by omega) (by omega)
  refine ⟨?_, I3, J3, R3, lexLe_trans lpost (lexLe_trans la ll), fun hc => ?_, rfl⟩
  · subst hN
    simp only [Opt.optimizeOnce, hF0 fuel (by omega), Option.bind_some, el', ea]
    simp only [topoF] at et ed hFh
    simp only [et, Option.bind_some, ed, hFh fuel (by omega), h2, hFm fuel (by omega), Option.map_some]
  · simp only [Bool.or_eq_true] at hc
    rcases hc with ((h | h) | h) | h
    · exact lexLt_of_lt_le (lexLt_of_le_lt lpost (sa h)) ll
    · exact lexLt_of_lt_le (lexLt_of_le_lt (lexLe_trans l3 l2) (lexLt_of_lt_le (s1 h)
        (lexLe_trans ld (lexLe_trans lt la)))) ll
    · exact lexLt_of_lt_le (lexLt_of_le_lt l3 (lexLt_of_lt_le (s2 h)
        (lexLe_trans l1 (lexLe_trans ld (lexLe_trans lt la))))) ll
    · exact lexLt_of_lt_le (lexLt_of_lt_le (s3 h)
        (lexLe_trans l2 (lexLe_trans l1 (lexLe_trans ld (lexLe_trans lt la))))) ll

/-- **The loop of `+optimize` returns at `N = nargs`**, from a premise `R` of the
first round that owes `FirstKeep` (`ReadsIn N`: `H.first`); the later rounds
run on `ReadsIn N`. -/
theorem optLoop_totalN (H : PassTotalN P ρ L N J) {R : Map Blob → Prop}
    {R' : List Nat × Map (List Nat) × Map Blob → Prop} (F : FirstKeep P ρ L N J R R') :
    ∀ (s : Straight Map), s.nargs = N → StInv ρ L s.blocks → J s.blocks → R s.blocks →
    ∃ F r, ∀ fuel n, F ≤ fuel → F ≤ n → Opt.optLoop fuel P n s = some r ∧ StInv ρ L r.blocks ∧ J r.blocks := by
  suffices K : ∀ x (s : Straight Map), mu ρ L s.blocks = x → s.nargs = N → StInv ρ L s.blocks → J s.blocks →
      ∀ {R : Map Blob → Prop} {R' : List Nat × Map (List Nat) × Map Blob → Prop}, FirstKeep P ρ L N J R R' →
        R s.blocks →
      ∃ F r, ∀ fuel n, F ≤ fuel → F ≤ n → Opt.optLoop fuel P n s = some r ∧ StInv ρ L r.blocks ∧ J r.blocks from
    fun s hN hI hJ hR => K _ s rfl hN hI hJ F hR
  refine lex_induction _ fun x ih s hx hN hI hJ R R' F hR => ?_
  obtain ⟨F1, ⟨c, s1⟩, hF1⟩ := optimizeOnce_totalN H F s hN hI hJ hR
  obtain ⟨e1, I1, J1, R1, -, lt1, ew⟩ := hF1 F1 (Nat.le_refl _)
  have hN1 : s1.nargs = N := by
    have : s1 = Opt.withBlocks s s1.blocks := ew
    rw [this]; exact hN
  cases c with
  | false =>
    refine ⟨F1 + 1, s1, fun fuel n hf hn => ⟨?_, I1, J1⟩⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Opt.optLoop, (hF1 fuel (by omega)).1, Option.bind_some, Bool.false_eq_true, if_false]
  | true =>
    obtain ⟨F2, r, hF2⟩ := ih _ (hx ▸ lt1 rfl) s1 rfl hN1 I1 J1 H.first R1
    refine ⟨F1 + F2 + 1, r, fun fuel n hf hn => ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e2, I2, J2⟩ := hF2 fuel n' (by omega) (by omega)
    refine ⟨?_, I2, J2⟩
    simp only [Opt.optLoop, (hF1 fuel (by omega)).1, Option.bind_some, if_true, e2]

/-- **`+optimize` returns at `N = nargs`** on blocks with `StInv`, `J` and a
premise `R` of the first round that owes `FirstKeep` (`ReadsIn N`: `H.first`),
given `PassTotalN`. -/
theorem optimizeF_totalN (H : PassTotalN P ρ L N J) {R : Map Blob → Prop}
    {R' : List Nat × Map (List Nat) × Map Blob → Prop} (F : FirstKeep P ρ L N J R R')
    (s : Straight Map) (hN : s.nargs = N)
    (hI : StInv ρ L s.blocks) (hJ : J s.blocks) (hR : R s.blocks) :
    ∃ F s', ∀ fuel, F ≤ fuel → Opt.optimizeF fuel P s = some s' := by
  obtain ⟨F, r, hF⟩ := optLoop_totalN H F s hN hI hJ hR
  obtain ⟨-, Ir, Jr⟩ := hF F F (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (H.switch r.blocks Ir Jr)
  refine ⟨F, Opt.withBlocks r bs, fun fuel hf => ?_⟩
  simp only [Opt.optimizeF, (hF fuel fuel hf hf).1, Option.bind_some, hbs, Option.map_some]

/-- **`PassTotalN` at `DInvR` with any clause `Br` on the trace hints** for
the model of `+alias` (any `pick` that picks a member), the real
`+trim-trace-hints` and the model of `+switch-chains`, given that the passes
keep the invariants at `Br` (`hD`: `driverHypR_of` at the bracket,
`driverTot_of` at `Br = fun _ => True`, i.e. `TotInv`), `SwitchRet` and
`ReadsKeep`; `+alias` returns by `aliasRetN_of`. -/
theorem passTotalN_of {P : Opt.Passes Map} {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    (ha : P.alias = Opt.aliasM pick) (ht : P.trim = Opt.trimTraceHints) {sfuel : Nat}
    (hsw : P.switch = Opt.switchChains sfuel) {ρ : Nat → Nat} {L : List Nat} {N : Nat} {Br : Map Blob → Prop}
    (hD : ∀ fuel, Opt.DriverHyp fuel P (fun bl => Opt.DInvR bl Br) Opt.TopoInvR (fun _ _ => True))
    (hS : SwitchRet (Map := Map) sfuel ρ L (fun bl => Opt.DInvR bl Br))
    (hK : ReadsKeep P N (fun bl => Opt.DInvR bl Br)) : PassTotalN P ρ L N (fun bl => Opt.DInvR bl Br) where
  drv := hD
  alias := fun bl topo rev hI hJ hR hT => by
    obtain ⟨⟨f, bl'⟩, e⟩ := Option.isSome_iff_exists.1 (aliasRetN_of pick hpick ρ L N bl topo rev hI hJ (hR.k _)
      (fun _ _ => trivial) hT)
    obtain ⟨I', l', s'⟩ := aliasM_step hI hT e
    exact ⟨f, bl', by rw [ha]; exact e, I', l', s'⟩
  trim := fun bl topo rev hI hJ hT => by
    obtain ⟨bl', e, I', l'⟩ := trim_step (rev := rev) hI hT.1.1
    exact ⟨bl', by rw [ht]; exact e, I', l'⟩
  switch := fun bl hI hJ => by rw [hsw]; exact hS bl hI hJ
  keep := hK

end

/-! ## The total link at `N` -/

open Pill Hoon in
/-- **The pill's `+optimize` returns at `N = nargs`**: for the passes of the
Hoon, on blocks with `StInv ρ L`, `DInvR` at any clause `Br` on the trace
hints that the passes keep (`hD`) and a premise `R` that owes `FirstKeep`
(`hF`; `ReadsIn nargs`: `fun _ H => H.first`), given `ReadsKeep` at `nargs`,
there are fuels and `s'` with `optimizeF` returning `s'`, and the pill's
`+optimize` returns the noun of `s'`. -/
theorem opt_gate_totalN_of {ρ : Nat → Nat} {L : List Nat} (s : Straight (TreapMap mugF))
    {Br : TreapMap mugF Blob → Prop}
    (hD : ∀ sfuel fuel, Opt.DriverHyp (Map := TreapMap mugF) fuel
      ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints, Opt.switchChains sfuel⟩ (fun bl => Opt.DInvR bl Br)
      Opt.TopoInvR (fun _ _ => True))
    (hK : ∀ sfuel, ReadsKeep (Map := TreapMap mugF)
      ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints, Opt.switchChains sfuel⟩ s.nargs
      (fun bl => Opt.DInvR bl Br))
    {R : TreapMap mugF Blob → Prop} {R' : List Nat × TreapMap mugF (List Nat) × TreapMap mugF Blob → Prop}
    (hF : ∀ sfuel, PassTotalN (Map := TreapMap mugF)
      ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints, Opt.switchChains sfuel⟩ ρ L s.nargs
      (fun bl => Opt.DInvR bl Br) → FirstKeep ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints,
      Opt.switchChains sfuel⟩ ρ L s.nargs (fun bl => Opt.DInvR bl Br) R R')
    (hI : StInv ρ L s.blocks) (hJ : Opt.DInvR s.blocks Br) (hR : R s.blocks) :
    ∃ sfuel fuel s', Opt.optimizeF fuel ⟨Opt.aliasM (Ana.pickR FinMap), Opt.trimTraceHints,
      Opt.switchChains sfuel⟩ s = some s' ∧ nock (C optBody (C s.toNoun optC)) optBody = some s'.toNoun := by
  let sfuel := (L.map ρ).foldr max 0 + 1
  have hf : ∀ o ∈ L, ρ o < sfuel := fun o ho => by
    have : ρ o ≤ (L.map ρ).foldr max 0 := by
      clear hD hK hF hI hJ hR
      induction L with
      | nil => cases ho
      | cons a l ih =>
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp ho with rfl | h
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
    omega
  have H := passTotalN_of (Map := TreapMap mugF) (fun l hl => Ana.pickR_mem l hl) rfl rfl (sfuel := sfuel) rfl
    (hD sfuel) (switchRet_of hf) (hK sfuel)
  obtain ⟨F, s', hF'⟩ := optimizeF_totalN H (hF sfuel H) s rfl hI hJ hR
  exact ⟨sfuel, F, s', hF' F (Nat.le_refl _), opt_gate_alias _ rfl (fun _ _ _ => rfl) sfuel (fun _ => rfl) F s s'
    (noLti_of_opt hJ.2.2.1) (hF' F (Nat.le_refl _))⟩

end Compiler
end Formalization
