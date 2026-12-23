import lemmas.Link.Sco.Enc
import lemmas.Total.SccOfSpec
import lemmas.Ska.MinkExec

/-!
# The miss of `+scc-of` on any context with `ana` at axis `15`, on the nouns of the state (helper SCO)

The relocated `sco_miss` (`Miss2.lean`) is generic in the context `CTX` of the gate, under `slot? 65535 CTX`,
`slot? 15 CTX = some ana` and `ScoBunts CTX`.  Here the first and the last come from the second:

* `scoSlot15`: a noun with `y` at axis `15` is `[a b c y]`;
* `scoL2_of15`, `scoBunts_of15`: the hoon core at axis `65535`, and the two mold bunts of the roll (they read the
  context only under axis `15`: `sco_b1_ctx`, `sco_b2_ctx`, then `smB1_run`, `smB2_run` at `sccCore`);
* `sccBat_miss_ctx`: the battery `sccBat` on `[[b calls sccs] CTX]`, at a miss, is `scoMiss`.

Then the bridges between the nouns of the model `sccArmF` (`lemmas/Total/InstanceX.lean`) and the nouns the Nock
holds:

* `scoSetN_setNoun`, **`scoCallsN_eq`**, **`scoSccsN_eq`**: `setN (tapKeys s)`, `callsN L.code` and `sccsN sccs`
  ARE the nouns `FinMap.setNoun s`, `callsNoun L` and `FinMap.toNoun FinMap.setNoun sccs` (two maps, or two
  sets, with the same pairs are one noun: `isMap_ext`, `isSet_ext`);
* `scoReadSet`, **`scoMiss_read`**: under (CALLS-IN), the noun `[S SC']` that `scoMiss` returns is the noun of
  the pair `sccArmF` reads back from it (`decSetC`, `decJugC` against `b :: tapKeys L.code`): every member and
  every new key the miss writes is reachable from `b`, so a candidate;
* **`sccOf_miss_ctx`**: the link of the miss: `minkR` of `sccBat` on `[sccBat [[b calls sccs] ctx]]` returns the
  noun of the pair `sccArmF` returns, for every `ctx` with `ana` at axis `15`.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon Formalization.SkaModel Formalization.SkaModel.Comp Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Tarjan Formalization.SkaModel.Total

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The context -/

/-- A noun with `y` at axis `15`. -/
theorem scoSlot15 {x y : Noun} (h : slot? 15 x = some y) : ∃ a b c, x = C a (C b (C c y)) := by
  have hp : axisPath 15 = some [true, true, true] := by rfl
  unfold slot? at h
  rw [hp] at h
  match x, h with
  | Noun.cell a (Noun.cell b (Noun.cell c z)), h =>
    refine ⟨a, b, c, ?_⟩
    simp only [slotAtPath, Option.some.injEq] at h
    subst h
    rfl
  | Noun.atom _, h => simp [slotAtPath] at h
  | Noun.cell _ (Noun.atom _), h => simp [slotAtPath] at h
  | Noun.cell _ (Noun.cell _ (Noun.atom _)), h => simp [slotAtPath] at h

/-- The hoon core of `ana`. -/
theorem scoAna_l2 : slot? 8191 ana = some layer2 := by kernel_rfl

/-- The hoon core at axis `65535` of a context with `ana` at axis `15`. -/
theorem scoL2_of15 {x : Noun} (h : slot? 15 x = some ana) : slot? 65535 x = some layer2 := by
  obtain ⟨a, b, c, rfl⟩ := scoSlot15 h
  have hp : axisPath 65535 = some ([true, true, true] ++ [true, true, true, true, true, true, true, true, true, true,
      true, true]) := by rfl
  have hq : axisPath 8191 = some [true, true, true, true, true, true, true, true, true, true, true, true] := by rfl
  have e := scoAna_l2
  unfold slot? at e ⊢
  rw [hq] at e
  rw [hp]
  simpa [slotAtPath] using e

/-- `smB1` reads the context only under axis `15`. -/
theorem sco_b1_ctx (a b c a' b' c' X : Noun) :
    nock (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C a (C b (C c X))))))) smB1
      = nock (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C a' (C b' (C c' X))))))) smB1 := by
  rw [smB1_eq]
  simp [nock_exec]

/-- `smB2` reads the context only under axis `15`. -/
theorem sco_b2_ctx (a b c a' b' c' X : Noun) :
    nock (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C a (C b (C c X))))))))) smB2
      = nock (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C a' (C b' (C c' X))))))))) smB2 := by
  rw [smB2_eq]
  simp [nock_exec]

/-- **The bunts of the roll return on every context with `ana` at axis `15`.** -/
theorem scoBunts_of15 {x : Noun} (h : slot? 15 x = some ana) : ScoBunts x := by
  obtain ⟨a, b, c, rfl⟩ := scoSlot15 h
  obtain ⟨a', b', c', e⟩ := scoSlot15 sccCore_ana
  have h1 := smB1_run
  have h2 := smB2_run
  rw [e] at h1 h2
  exact ⟨⟨_, (sco_b1_ctx a b c a' b' c' ana).trans h1⟩, ⟨_, (sco_b2_ctx a b c a' b' c' ana).trans h2⟩⟩

/-- **The battery of `+scc-of` on a miss, on any context with `ana` at axis `15`, is `scoMiss`.** -/
theorem sccBat_miss_ctx {CTX : Noun} (h15 : slot? 15 CTX = some ana) (B CA SC : Noun)
    (hg : getF mugF B SC = some (A 0)) (hCA : ScoCallsOK CA) (n : Nat) :
    ∀ r, scoMiss B CA SC n = some r → nock (C sccBat (C (C B (C CA SC)) CTX)) sccBat = some r := by
  intro r h
  have hL := scoL2_of15 h15
  have hm := sco_miss hL h15 (scoBunts_of15 h15) B CA SC hCA n
    (fun SUB hs => tarjanLinkAt_jug (scoSub_start n SUB hs).1 (scoSub_start n SUB hs).2) r h
  have hgc : SomeIn layer2 ∧ GorIn mugF layer2 := ⟨someIn_layer2, gorIn_morIn_layer2.1⟩
  have hg' := get_gate layer2 hgc B SC _ hg
  rw [sccBat_run]
  have h1 : nock (C sccBat (C (C B (C CA SC)) CTX)) sccGetF = some (A 0) := by
    simp [sccGetF, hL, by.arm_at, by_arm, by.get.arm_at, get_arm, nock_exec, hg']
  rw [h1]
  simp only [scoM0] at hm
  simp [sccTestF, nock_exec, hm]

/-! ## The nouns of the model are the nouns of the state -/

/-- The members of the noun of a set of bells. -/
theorem scoHas_setNoun (s : FinMap Bell Unit) (x : Noun) :
    Has (FinMap.setNoun s) x ↔ ∃ c, Treap.get s c = some () ∧ x = c.toNoun := by
  rw [FinMap.has_setNoun]
  exact Iff.rfl

/-- **The set noun of the model is the set noun of the state.** -/
theorem scoSetN_setNoun (s : FinMap Bell Unit) : setN (tapKeys s) = FinMap.setNoun s := by
  apply isSet_ext (setN_isSet _) (FinMap.isSet_setNoun s)
  intro x
  rw [setN_has, scoHas_setNoun]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨v, hv⟩ := (mem_tapKeys s c).mp hc
    exact ⟨c, hv, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, (mem_tapKeys s c).mpr ⟨(), hc⟩, rfl⟩

/-- **`callsN L.code` is `callsNoun L`.** -/
theorem scoCallsN_eq (L : LongB FinMap) : callsN L.code = callsNoun L := by
  have hm : IsMap mugF (callsN L.code) := by unfold callsN; exact (jugN_ok _).1
  apply isMap_ext hm (FinMap.isMap_toNoun _ _)
  intro k v
  rw [callsN_get, FinMap.get_toNoun]
  constructor
  · rintro ⟨a, e, ha, rfl, rfl⟩
    exact ⟨a, e, ha, rfl, scoSetN_setNoun e.calls⟩
  · rintro ⟨a, e, ha, rfl, rfl⟩
    exact ⟨a, e, ha, rfl, (scoSetN_setNoun e.calls).symm⟩

/-- **`sccsN sccs` is the noun of `sccs`.** -/
theorem scoSccsN_eq (sccs : FinMap Bell (FinMap Bell Unit)) : sccsN sccs = FinMap.toNoun FinMap.setNoun sccs := by
  have hm : IsMap mugF (sccsN sccs) := by unfold sccsN; exact (jugN_ok _).1
  apply isMap_ext hm (FinMap.isMap_toNoun _ _)
  intro k v
  rw [sccsN_get, FinMap.get_toNoun]
  constructor
  · rintro ⟨a, s, ha, rfl, rfl⟩
    exact ⟨a, s, ha, rfl, scoSetN_setNoun s⟩
  · rintro ⟨a, s, ha, rfl, rfl⟩
    exact ⟨a, s, ha, rfl, (scoSetN_setNoun s).symm⟩

/-! ## The read-back -/

/-- A set noun whose members are nouns of candidates is the noun of its read-back. -/
theorem scoReadSet (cands : List Bell) {w : Noun} (hw : IsSet mugF w)
    (hc : ∀ x, Has w x → ∃ c ∈ cands, x = c.toNoun) :
    FinMap.setNoun (decSetC (M := FinMap) cands w) = w := by
  apply isSet_ext (FinMap.isSet_setNoun _) hw
  intro x
  rw [scoHas_setNoun]
  constructor
  · rintro ⟨c, hcg, rfl⟩
    have : Treap.has (decSetC (M := FinMap) cands w) c = true := by simp [Treap.has, hcg]
    exact ((decSetC_has cands hw c).mp this).2
  · intro hx
    obtain ⟨c, hcm, rfl⟩ := hc x hx
    have := (decSetC_has (M := FinMap) cands hw c).mpr ⟨hcm, hx⟩
    obtain ⟨v, hv⟩ := (has_iff _ c).mp this
    exact ⟨c, hv, rfl⟩

/-- A noun reachable from `b` in `sub` is the noun of a candidate, under (CALLS-IN). -/
theorem scoReach_cand {L : LongB FinMap} {sccs : FinMap Bell (FinMap Bell Unit)} {b : Bell}
    (hin : CallsIn L.code) {x : Noun} (h : ScoReach (callsN L.code) (sccsN sccs) b.toNoun x) :
    ∃ c ∈ b :: tapKeys L.code, x = c.toNoun := by
  obtain ⟨c, rfl, hc⟩ := (scoReach_dec L.code sccs b x).mp h
  exact ⟨c, mem_cands.mpr (hc.code_or hin), rfl⟩

/-- **The noun the miss returns is the noun of the pair read back from it**, under (CALLS-IN). -/
theorem scoMiss_read {L : LongB FinMap} {sccs : FinMap Bell (FinMap Bell Unit)} {b : Bell} {n : Nat}
    {S SC' : Noun} (hin : CallsIn L.code) (hb : Treap.get sccs b = none)
    (h : scoMiss b.toNoun (callsN L.code) (sccsN sccs) n = some (C S SC')) :
    C S SC' = C (FinMap.setNoun (decSetC (M := FinMap) (b :: tapKeys L.code) S))
      (FinMap.toNoun FinMap.setNoun (decJugC (M := FinMap) (b :: tapKeys L.code) sccs SC')) := by
  have hO := scoOK_enc L.code sccs
  obtain ⟨S1, SC1, e, hmap, hgB, hall, hget⟩ := scoMiss_spec hO h
  simp only [Noun.cell.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hcls : ∀ k v, Get SC' k v → ScoReach (callsN L.code) (sccsN sccs) b.toNoun k →
      IsSet mugF v ∧ ∀ x, Has v x → ∃ c ∈ b :: tapKeys L.code, x = c.toNoun := by
    intro k v hg hr
    rcases (hget k v).mp hg with ⟨hn, -⟩ | ⟨-, hv, hx⟩
    · exact absurd hr hn
    · exact ⟨hv, fun x hxv => scoReach_cand hin (hr.trans ((hx x).mp hxv).1)⟩
  obtain ⟨hSs, hSc⟩ := hcls _ _ hgB (ScoReach.refl _)
  rw [scoReadSet _ hSs hSc]
  congr 1
  have hsm : IsMap mugF (sccsN sccs) := by unfold sccsN; exact (jugN_ok _).1
  have hB0 : getF mugF b.toNoun (sccsN sccs) = some (A 0) := by
    apply getF_none hsm
    intro v hv
    obtain ⟨a, s, ha, e1, -⟩ := (sccsN_get sccs _ _).mp hv
    have e1' := bell_inj e1
    subst e1'
    rw [hb] at ha
    cases ha
  symm
  apply isMap_ext (FinMap.isMap_toNoun _ _) hmap
  intro kn vn
  rw [FinMap.get_toNoun]
  constructor
  · rintro ⟨k, s, hk, rfl, rfl⟩
    have hk' : Treap.get (decJugC (M := FinMap) (b :: tapKeys L.code) sccs SC') k = some s := hk
    rw [decJugC_get] at hk'
    split at hk'
    · rename_i hc
      have hnone : Treap.get sccs k = none := by
        cases hq : Treap.get sccs k with
        | none => rfl
        | some _ =>
          have := hc.2
          simp [Treap.has, hq] at this
      rw [hnone, Option.or_none] at hk'
      obtain ⟨w, hj, rfl⟩ := Option.map_eq_some_iff.mp hk'
      rcases jugGet_spec hmap k.toNoun with ⟨w', hj', hg⟩ | ⟨hj', -⟩
      · rw [hj] at hj'
        cases hj'
        rcases (hget _ _).mp hg with ⟨-, hold⟩ | ⟨hreach, hv, -⟩
        · obtain ⟨a, s', ha, e1, -⟩ := (sccsN_get sccs _ _).mp hold
          have e1' := bell_inj e1
          subst e1'
          rw [hnone] at ha
          cases ha
        · obtain ⟨-, hc'⟩ := hcls _ _ hg hreach
          rw [scoReadSet _ hv hc']
          exact hg
      · rw [hj] at hj'
        cases hj'
    · have hold : Get (sccsN sccs) k.toNoun (setN (tapKeys s)) := (sccsN_get sccs _ _).mpr ⟨k, s, hk', rfl, rfl⟩
      have := scoMiss_keeps hO hB0 h _ _ hold
      rw [scoSetN_setNoun] at this
      exact this
  · intro hg
    rcases (hget _ _).mp hg with ⟨hn, hold⟩ | ⟨hreach, hv, hx⟩
    · obtain ⟨a, s, ha, rfl, rfl⟩ := (sccsN_get sccs _ _).mp hold
      refine ⟨a, s, ?_, rfl, scoSetN_setNoun s⟩
      show Treap.get (decJugC (M := FinMap) (b :: tapKeys L.code) sccs SC') a = some s
      rw [decJugC_get, if_neg (by simp [Treap.has, ha]), ha]
    · obtain ⟨c, rfl, hc⟩ := (scoReach_dec L.code sccs b kn).mp hreach
      have hkn := hc.nonkey hb
      have hcm := mem_cands.mpr (hc.code_or hin)
      obtain ⟨-, hcand⟩ := hcls _ _ hg hreach
      refine ⟨c, decSetC (M := FinMap) (b :: tapKeys L.code) vn, ?_, rfl, (scoReadSet _ hv hcand).symm⟩
      show Treap.get (decJugC (M := FinMap) (b :: tapKeys L.code) sccs SC') c = _
      have hj : jugGet SC' c.toNoun = some vn := by
        rcases jugGet_spec hmap c.toNoun with ⟨v', hj', hg'⟩ | ⟨-, hno⟩
        · rw [hj', get_fun hmap hg' hg]
        · exact absurd hg (hno vn)
      rw [decJugC_get, if_pos ⟨hcm, by simp [Treap.has, hkn]⟩, hj]
      rfl

/-! ## The link of the miss -/

/-- **The link of `+scc-of` at a miss**, on every context with `ana` at axis `15`: `minkR` of the battery on the
nouns of the state returns the noun of the pair that the model `sccArmF` returns, at every fuel. -/
theorem sccOf_miss_ctx (lib : Lib) {ctx : Noun} (h15 : slot? 15 ctx = some ana) (b : Bell) (L : LongB FinMap)
    (sccs : FinMap Bell (FinMap Bell Unit)) (n : Nat) (r : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit))
    (hin : CallsIn L.code) (hb : Treap.get sccs b = none) (hr : sccArmF n b L sccs = some r) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C sccBat (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) ctx)) sccBat =
      some (Tone.zero (C (FinMap.setNoun r.1) (FinMap.toNoun FinMap.setNoun r.2))) := by
  apply minkR_of_nock
  unfold sccArmF at hr
  simp only [hb] at hr
  obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hr
  rcases x with _ | ⟨S, SC'⟩
  · simp at hr
  · simp only [Option.some.injEq] at hr
    subst hr
    have e := scoMiss_read hin hb hx
    dsimp only
    rw [← e]
    rw [scoCallsN_eq, scoSccsN_eq] at hx
    have hb' : sccs.get b = none := hb
    have hg : getF mugF b.toNoun (FinMap.toNoun FinMap.setNoun sccs) = some (A 0) := by
      have h := FinMap.getF_toNoun FinMap.setNoun sccs b
      rw [hb'] at h
      exact h
    exact sccBat_miss_ctx h15 _ _ _ hg (callsOK_callsNoun L) n _ hx

#print axioms scoCallsN_eq
#print axioms scoSccsN_eq
#print axioms scoMiss_read
#print axioms sccOf_miss_ctx

end Link
end Formalization
