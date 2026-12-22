import lemmas.Total.InstanceX
import lemmas.Total.ScanArmRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+scc-of` gives the class (track TOT, run sixteen, task 3)

`sccArmF` (`InstanceX.lean`) is the model of `+scc-of` (Hoon 3265 to 3288): a hit of `sccs.cache`, else `scoMiss`
(the noun model of the miss) on the nouns of `calls.long-ska` and `sccs.cache`.  This file decodes `scoMiss_spec`
(`lemmas/Ska/TarjanSccOfSem.lean`) into a statement on the treaps of the state.

* `callsN_get`, `sccsN_get`, `setN_has`: the nouns `callsN`, `sccsN` are the maps of the state, read back;
* `scoReach_dec`: reachability in `sub` (`ScoReach`, over nouns) is `NReach`: reachability in `calls` through
  bells that are not keys of `sccs.cache`;
* **`SccsOK`**, the invariant of `sccs.cache` across pokes: (K1) the entry of a key is its class (the bells it
  reaches in `calls` that reach it), (K2) the keys are closed under `calls`, (K4) a key has code;
* `nclass_iff`: under (K2), from a bell that is not a key, the class in `NReach` is the class in `calls` (a key on
  a cycle through a bell that is not a key would make that bell a key);
* **`sccArmF_miss`**: on a miss, the set returned is the class of the bell; the old pairs of `sccs.cache` are
  kept; a new pair is at a bell reached through bells that were not keys, with its class; every such bell has a
  pair;
* **`sccArmF_keeps`**: `+scc-of` at a bell with code keeps `SccsOK`, gives the class, and leaves every bell
  reachable from the bell asked a key (so the `+scc-of` of a callee compiled on demand is a hit);
* **`sccsOK_scan`**: `SccsOK` is kept when the code table grows and keeps its old entries whole (what the scan
  does: `scanArmX_keeps`);
* **`sccX_is`**: `SccIs` of the SCCs that the driver of the instance takes (`sccX`: the set it is handed, else
  `+scc-of` on `sccs.cache`).  This was the classical `sccF` of run fifteen.

(CALLS-IN) is what makes a bell reached from a bell with code a bell with code: it gives (K4) of the new keys, and
without (K4) a later poke could give code to a key and change its class.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M]

theorem bell_inj {a b : Bell} (h : a.toNoun = b.toNoun) : a = b := TKey.enc_inj (κ := Bell) a b h

/-! ## The nouns of the state, read back -/

theorem jugFold_get : ∀ (l : List (Noun × Noun)) (acc : Noun), IsMap mugF acc →
    (∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p.2 = q.2) → ∀ out, jugFold l acc = some out →
    ∀ k v, Get out k v ↔ (∃ p ∈ l, k = p.1 ∧ v = p.2) ∨ ((∀ p ∈ l, p.1 ≠ k) ∧ Get acc k v)
  | [], acc, _, _, out, h, k, v => by
    have e : acc = out := by simpa [jugFold] using h
    subst e
    simp
  | p :: l, acc, hm, hf, out, h, k, v => by
    obtain ⟨o, ho, hom, hog⟩ := putF_spec mugF acc p.1 p.2 hm
    have h' : jugFold l o = some out := by
      unfold jugFold at h ⊢
      simpa [List.foldlM_cons, ho] using h
    rw [jugFold_get l o hom (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) out h'
      k v, hog]
    constructor
    · rintro (⟨q, hq, e1, e2⟩ | ⟨hn, ⟨e1, e2⟩ | ⟨hne, hg⟩⟩)
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, e1, e2⟩
      · exact Or.inl ⟨p, List.mem_cons_self, e1, e2⟩
      · refine Or.inr ⟨fun q hq => ?_, hg⟩
        rcases List.mem_cons.mp hq with e | hq
        · rw [e]
          exact fun e' => hne e'.symm
        · exact hn q hq
    · rintro (⟨q, hq, e1, e2⟩ | ⟨hn, hg⟩)
      · rcases List.mem_cons.mp hq with e | hq'
        · by_cases hx : ∃ q' ∈ l, q'.1 = k
          · obtain ⟨q', hq', e'⟩ := hx
            refine Or.inl ⟨q', hq', e'.symm, ?_⟩
            rw [e2]
            exact hf q hq q' (List.mem_cons_of_mem _ hq') (by rw [← e1, e'])
          · refine Or.inr ⟨fun q' hq' e' => hx ⟨q', hq', e'⟩, Or.inl ⟨?_, ?_⟩⟩
            · rw [e1, e]
            · rw [e2, e]
        · exact Or.inl ⟨q, hq', e1, e2⟩
      · exact Or.inr ⟨fun q hq => hn q (List.mem_cons_of_mem _ hq),
          Or.inr ⟨fun e => hn p List.mem_cons_self e.symm, hg⟩⟩

/-- **The pairs of a jug noun**, when the list has one list for a bell. -/
theorem jugN_get (l : List (Bell × List Bell)) (hf : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p.2 = q.2) (k v : Noun) :
    Get (jugN l) k v ↔ ∃ p ∈ l, k = p.1.toNoun ∧ v = setN p.2 := by
  obtain ⟨out, h1, -, -⟩ := jugFold_ok (l.map fun p => (p.1.toNoun, setN p.2)) (A 0) IsMap.nil
    (fun p hp => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; exact setN_isSet q.2) (fun k v h => absurd h Get_atom)
  have h2 := jugFold_get (l.map fun p => (p.1.toNoun, setN p.2)) (A 0) IsMap.nil (by
    intro p hp q hq e
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    dsimp only at e ⊢
    rw [hf p' hp' q' hq' (bell_inj e)]) out h1 k v
  simp only [jugN, h1, Option.getD_some]
  rw [h2]
  constructor
  · rintro (⟨p, hp, e1, e2⟩ | ⟨-, hg⟩)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, hq, e1, e2⟩
    · exact absurd hg Get_atom
  · rintro ⟨q, hq, e1, e2⟩
    exact Or.inl ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, e1, e2⟩

theorem callsN_get (code : M Bell (VarEntry M)) (k v : Noun) :
    Get (callsN code) k v ↔ ∃ a e, Treap.get code a = some e ∧ k = a.toNoun ∧ v = setN (tapKeys e.calls) := by
  unfold callsN
  rw [jugN_get _ (by
    intro p hp q hq e
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have h1 := (Treap.mem_tap code p'.1 p'.2).mp hp'
    have h2 := (Treap.mem_tap code q'.1 q'.2).mp hq'
    dsimp only at e ⊢
    rw [e] at h1
    rw [h1] at h2
    rw [Option.some.inj h2])]
  constructor
  · rintro ⟨p, hp, e1, e2⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q.1, q.2, (Treap.mem_tap code q.1 q.2).mp hq, e1, e2⟩
  · rintro ⟨a, e, ha, e1, e2⟩
    exact ⟨_, List.mem_map.mpr ⟨(a, e), (Treap.mem_tap code a e).mpr ha, rfl⟩, e1, e2⟩

theorem sccsN_get (sccs : M Bell (M Bell Unit)) (k v : Noun) :
    Get (sccsN sccs) k v ↔ ∃ a s, Treap.get sccs a = some s ∧ k = a.toNoun ∧ v = setN (tapKeys s) := by
  unfold sccsN
  rw [jugN_get _ (by
    intro p hp q hq e
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have h1 := (Treap.mem_tap sccs p'.1 p'.2).mp hp'
    have h2 := (Treap.mem_tap sccs q'.1 q'.2).mp hq'
    dsimp only at e ⊢
    rw [e] at h1
    rw [h1] at h2
    rw [Option.some.inj h2])]
  constructor
  · rintro ⟨p, hp, e1, e2⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q.1, q.2, (Treap.mem_tap sccs q.1 q.2).mp hq, e1, e2⟩
  · rintro ⟨a, e, ha, e1, e2⟩
    exact ⟨_, List.mem_map.mpr ⟨(a, e), (Treap.mem_tap sccs a e).mpr ha, rfl⟩, e1, e2⟩

theorem setN_has (l : List Bell) (x : Noun) : Has (setN l) x ↔ ∃ c ∈ l, x = c.toNoun := by
  obtain ⟨S, h, -, hs⟩ := scoSetN_spec (l.map Bell.toNoun)
  simp only [setN, h, Option.getD_some]
  rw [hs]
  constructor
  · intro hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact List.mem_map.mpr ⟨c, hc, rfl⟩

/-! ## Reachability in `sub` -/

/-- Reachability in `calls` through bells that are not keys of `sccs.cache`: the graph `sub` of `+scc-of`. -/
inductive NReach (code : M Bell (VarEntry M)) (sccs : M Bell (M Bell Unit)) : Bell → Bell → Prop
  | refl (b : Bell) : NReach code sccs b b
  | step {a b c : Bell} : Calls code a b → Treap.get sccs b = none → NReach code sccs b c → NReach code sccs a c

theorem NReach.creach {code : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} {a c : Bell}
    (h : NReach code sccs a c) : CReach code a c := by
  induction h with
  | refl => exact CReach.refl _
  | step e _ _ ih => exact CReach.step e ih

theorem NReach.tail {code : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} {a b c : Bell}
    (h : NReach code sccs a b) (e : Calls code b c) (hc : Treap.get sccs c = none) : NReach code sccs a c := by
  induction h with
  | refl => exact NReach.step e hc (NReach.refl _)
  | step e' h' _ ih => exact NReach.step e' h' (ih e)

theorem NReach.nonkey {code : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} {a c : Bell}
    (h : NReach code sccs a c) : Treap.get sccs a = none → Treap.get sccs c = none := by
  induction h with
  | refl => exact id
  | step _ h' _ ih => exact fun _ => ih h'

/-- A bell reached from `b` is `b` or has code, under (CALLS-IN). -/
theorem NReach.code_or {code : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} (hin : CallsIn code) {a c : Bell}
    (h : NReach code sccs a c) : c = a ∨ ∃ e, Treap.get code c = some e := by
  induction h with
  | refl => exact Or.inl rfl
  | @step a b c e _ _ ih =>
    obtain ⟨en, ha, hb⟩ := e
    rcases ih with rfl | h
    · exact Or.inr (hin a en _ ha hb)
    · exact Or.inr h

theorem scoKids_dec (code : M Bell (VarEntry M)) (sccs : M Bell (M Bell Unit)) (a : Bell) (n : Noun) :
    ScoKids (callsN code) (sccsN sccs) a.toNoun n ↔
      ∃ c, n = c.toNoun ∧ Calls code a c ∧ Treap.get sccs c = none := by
  constructor
  · rintro ⟨⟨v, hg, hh⟩, hn⟩
    obtain ⟨a', e, ha', e1, rfl⟩ := (callsN_get code _ _).mp hg
    have e1' := bell_inj e1
    subst e1'
    obtain ⟨c, hc, rfl⟩ := (setN_has _ _).mp hh
    refine ⟨c, rfl, ⟨e, ha', (mem_tap_keys e.calls c).mp hc⟩, ?_⟩
    cases hs : Treap.get sccs c with
    | none => rfl
    | some s => exact absurd ((sccsN_get sccs _ _).mpr ⟨c, s, hs, rfl, rfl⟩) (hn _)
  · rintro ⟨c, rfl, ⟨e, ha, hc⟩, hn⟩
    refine ⟨⟨setN (tapKeys e.calls), (callsN_get code _ _).mpr ⟨a, e, ha, rfl, rfl⟩,
      (setN_has _ _).mpr ⟨c, (mem_tap_keys e.calls c).mpr hc, rfl⟩⟩, fun w hw => ?_⟩
    obtain ⟨k, s, hk, e1, -⟩ := (sccsN_get sccs _ _).mp hw
    have e1' := bell_inj e1
    subst e1'
    rw [hn] at hk
    cases hk

/-- **Reachability in `sub` is `NReach`.** -/
theorem scoReach_dec (code : M Bell (VarEntry M)) (sccs : M Bell (M Bell Unit)) (a : Bell) (n : Noun) :
    ScoReach (callsN code) (sccsN sccs) a.toNoun n ↔ ∃ c, n = c.toNoun ∧ NReach code sccs a c := by
  constructor
  · intro h
    have gen : ∀ x n, ScoReach (callsN code) (sccsN sccs) x n → ∀ a : Bell, x = a.toNoun →
        ∃ c, n = c.toNoun ∧ NReach code sccs a c := by
      intro x n h
      induction h with
      | refl => exact fun a e => ⟨a, e, NReach.refl a⟩
      | step e _ ih =>
        intro a ea
        rw [ea] at e
        obtain ⟨c, rfl, hc, hn⟩ := (scoKids_dec code sccs a _).mp e
        obtain ⟨d, hd, hr⟩ := ih c rfl
        exact ⟨d, hd, NReach.step hc hn hr⟩
    exact gen _ _ h a rfl
  · rintro ⟨c, rfl, h⟩
    induction h with
    | refl => exact ScoReach.refl _
    | step e hn _ ih => exact ScoReach.step ((scoKids_dec code sccs _ _).mpr ⟨_, rfl, e, hn⟩) ih

/-! ## The invariant of `sccs.cache` -/

/-- (K2): the keys of `sccs.cache` are closed under `calls`. -/
def KeysClosed (code : M Bell (VarEntry M)) (sccs : M Bell (M Bell Unit)) : Prop :=
  ∀ k c, Treap.get sccs k ≠ none → Calls code k c → Treap.get sccs c ≠ none

/-- **The invariant of `sccs.cache` across pokes.** -/
structure SccsOK (code : M Bell (VarEntry M)) (sccs : M Bell (M Bell Unit)) : Prop where
  /-- (K1) the entry of a key is its class. -/
  cls : ∀ k s, Treap.get sccs k = some s → ∀ x, Treap.has s x = true ↔ CReach code k x ∧ CReach code x k
  /-- (K2) the keys are closed under `calls`. -/
  closed : KeysClosed code sccs
  /-- (K4) a key has code. -/
  code : ∀ k s, Treap.get sccs k = some s → ∃ e, Treap.get code k = some e

theorem sccsOK_empty (code : M Bell (VarEntry M)) : SccsOK code (Treap.empty : M Bell (M Bell Unit)) where
  cls := fun k s h => by simp [Treap.get_empty] at h
  closed := fun k c h => by simp [Treap.get_empty] at h
  code := fun k s h => by simp [Treap.get_empty] at h

theorem key_reach {code : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} (hK : KeysClosed code sccs)
    {k c : Bell} (h : CReach code k c) : Treap.get sccs k ≠ none → Treap.get sccs c ≠ none := by
  induction h with
  | refl => exact id
  | step e _ ih => exact fun hk => ih (hK _ _ hk e)

theorem nreach_of_creach {code : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} {u v : Bell}
    (h : CReach code u v) :
    (∀ z, CReach code u z → CReach code z v → Treap.get sccs z = none) → NReach code sccs u v := by
  induction h with
  | refl => exact fun _ => NReach.refl _
  | @step a b c e hr ih =>
    exact fun hz => NReach.step e (hz b (CReach.one e) hr) (ih fun z h1 h2 => hz z (CReach.step e h1) h2)

/-- **From a bell that is not a key, the class in `sub` is the class in `calls`**, when the keys are closed under
`calls`. -/
theorem nclass_iff {code : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} (hK : KeysClosed code sccs)
    {a x : Bell} (ha : Treap.get sccs a = none) :
    NReach code sccs a x ∧ NReach code sccs x a ↔ CReach code a x ∧ CReach code x a := by
  constructor
  · exact fun h => ⟨h.1.creach, h.2.creach⟩
  · rintro ⟨h1, h2⟩
    refine ⟨nreach_of_creach h1 fun z _ hz2 => ?_, nreach_of_creach h2 fun z _ hz2 => ?_⟩
    · apply Classical.byContradiction
      intro hne
      exact key_reach hK (hz2.trans h2) hne ha
    · apply Classical.byContradiction
      intro hne
      exact key_reach hK hz2 hne ha

/-! ## The nouns read back -/

theorem decSetC_has (cands : List Bell) {S : Noun} (hS : IsSet mugF S) (x : Bell) :
    Treap.has (decSetC (M := M) cands S) x = true ↔ x ∈ cands ∧ Has S x.toNoun := by
  unfold decSetC
  rw [Treap.has_silt, List.mem_filter, decide_eq_true_iff, mem_preorder_set hS]

theorem get_fun {a k v v' : Noun} (h : IsMap mugF a) (h1 : Get a k v) (h2 : Get a k v') : v = v' := by
  have e1 := getF_some h h1
  rw [getF_some h h2] at e1
  simp only [Option.some.injEq, Noun.cell.injEq] at e1
  exact e1.2.symm

theorem jugGet_spec {SC : Noun} (h : IsMap mugF SC) (k : Noun) :
    (∃ v, jugGet SC k = some v ∧ Get SC k v) ∨ (jugGet SC k = none ∧ ∀ v, ¬ Get SC k v) := by
  cases hj : jugGet SC k with
  | some v =>
    refine Or.inl ⟨v, rfl, ?_⟩
    unfold jugGet at hj
    obtain ⟨n, hn, hf⟩ := List.exists_of_findSome?_eq_some hj
    obtain ⟨k', v', rfl, hg⟩ := (mem_preorder h n).mp hn
    simp only at hf
    split at hf
    · rename_i e
      cases hf
      rw [← e]
      exact hg
    · cases hf
  | none =>
    refine Or.inr ⟨rfl, fun v hg => ?_⟩
    unfold jugGet at hj
    have h1 := List.findSome?_eq_none_iff.mp hj (C k v) ((mem_preorder h _).mpr ⟨k, v, rfl, hg⟩)
    simp at h1

theorem foldl_putOpt {β : Type} (skip : Bell → Bool) (g : Bell → Option β) :
    ∀ (l : List Bell) (acc : M Bell β) (k : Bell),
      Treap.get (l.foldl (fun acc c => if skip c then acc else putOpt acc c (g c)) acc) k =
      if k ∈ l ∧ skip k = false then (g k).or (Treap.get acc k) else Treap.get acc k
  | [], acc, k => by simp
  | c :: l, acc, k => by
    simp only [List.foldl_cons]
    rw [foldl_putOpt skip g l _ k]
    by_cases hs : skip c = true
    · simp only [hs, if_true]
      by_cases e : k = c
      · subst e
        simp [hs]
      · simp [e]
    · have hs' : skip c = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, if_false]
      cases hg : g c with
      | none =>
        simp only [putOpt]
        by_cases e : k = c
        · subst e
          simp [hg, hs']
        · simp [e]
      | some v =>
        simp only [putOpt, Treap.get_put]
        by_cases e : k = c
        · subst e
          simp [hg, hs']
        · simp [e]

theorem decJugC_get (cands : List Bell) (sccs : M Bell (M Bell Unit)) (SC : Noun) (k : Bell) :
    Treap.get (decJugC cands sccs SC) k =
      if k ∈ cands ∧ Treap.has sccs k = false then
        ((jugGet SC k.toNoun).map (decSetC cands)).or (Treap.get sccs k)
      else Treap.get sccs k := by
  unfold decJugC
  exact foldl_putOpt (fun c => Treap.has sccs c) (fun c => (jugGet SC c.toNoun).map (decSetC cands)) cands sccs k

/-! ## `+scc-of` on a miss -/

theorem mem_cands {code : M Bell (VarEntry M)} {b k : Bell} :
    k ∈ b :: tapKeys code ↔ k = b ∨ ∃ e, Treap.get code k = some e := by
  rw [List.mem_cons, mem_tapKeys]

/-- **What `+scc-of` gives on a miss**, when the keys of `sccs.cache` are closed under `calls` and (CALLS-IN)
holds. -/
theorem sccArmF_miss {L : LongB M} {sccs : M Bell (M Bell Unit)} {b : Bell} {n : Nat}
    {q : M Bell Unit × M Bell (M Bell Unit)} (hK : KeysClosed L.code sccs) (hin : CallsIn L.code)
    (hb : Treap.get sccs b = none) (h : sccArmF n b L sccs = some q) :
    (∀ x, Treap.has q.1 x = true ↔ CReach L.code b x ∧ CReach L.code x b) ∧
    (∀ k s, Treap.get sccs k = some s → Treap.get q.2 k = some s) ∧
    (∀ k s, Treap.get sccs k = none → Treap.get q.2 k = some s →
      NReach L.code sccs b k ∧ ∀ x, Treap.has s x = true ↔ CReach L.code k x ∧ CReach L.code x k) ∧
    (∀ k, NReach L.code sccs b k → ∃ s, Treap.get q.2 k = some s) := by
  unfold sccArmF at h
  simp only [hb] at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨S, SC', rfl, hmap, hgB, hall, hget⟩ := scoMiss_spec (scoOK_enc L.code sccs) hr
  simp only [Option.some.injEq] at h
  subst h
  -- the class of a bell reached, read back
  have F1 : ∀ k v, NReach L.code sccs b k → IsSet mugF v →
      (∀ x, Has v x ↔ ScoReach (callsN L.code) (sccsN sccs) k.toNoun x ∧
        ScoReach (callsN L.code) (sccsN sccs) x k.toNoun) →
      ∀ x, Treap.has (decSetC (M := M) (b :: tapKeys L.code) v) x = true ↔
        CReach L.code k x ∧ CReach L.code x k := by
    intro k v hbk hv hx x
    have hkn := hbk.nonkey hb
    rw [decSetC_has _ hv, hx, ← nclass_iff hK hkn]
    constructor
    · rintro ⟨-, h1, h2⟩
      obtain ⟨c, ec, hc⟩ := (scoReach_dec L.code sccs k _).mp h1
      have ec' := bell_inj ec
      subst ec'
      obtain ⟨c, ec, hc'⟩ := (scoReach_dec L.code sccs x _).mp h2
      have ec' := bell_inj ec
      subst ec'
      exact ⟨hc, hc'⟩
    · rintro ⟨h1, h2⟩
      refine ⟨mem_cands.mpr ?_, (scoReach_dec L.code sccs k _).mpr ⟨x, rfl, h1⟩,
        (scoReach_dec L.code sccs x _).mpr ⟨k, rfl, h2⟩⟩
      rcases hbk.code_or hin with e | hc
      · by_cases ex : x = k
        · exact Or.inl (ex.trans e)
        · exact Or.inr (h2.creach.code_of_ne ex)
      · by_cases ex : x = k
        · rw [ex]
          exact Or.inr hc
        · exact Or.inr (h2.creach.code_of_ne ex)
  have hBB : IsSet mugF S ∧ ∀ x, Has S x ↔ ScoReach (callsN L.code) (sccsN sccs) b.toNoun x ∧
      ScoReach (callsN L.code) (sccsN sccs) x b.toNoun := by
    rcases (hget _ _).mp hgB with ⟨hn, -⟩ | ⟨-, h2⟩
    · exact absurd (ScoReach.refl _) hn
    · exact h2
  refine ⟨F1 b S (NReach.refl b) hBB.1 hBB.2, fun k s hk => ?_, fun k s hk hq => ?_, fun k hr => ?_⟩
  · show Treap.get (decJugC (b :: tapKeys L.code) sccs SC') k = some s
    rw [decJugC_get, if_neg (by simp [Treap.has, hk]), hk]
  · have hq' : Treap.get (decJugC (b :: tapKeys L.code) sccs SC') k = some s := hq
    rw [decJugC_get] at hq'
    split at hq'
    · rw [hk, Option.or_none] at hq'
      obtain ⟨v, hj, rfl⟩ := Option.map_eq_some_iff.mp hq'
      rcases jugGet_spec hmap k.toNoun with ⟨v', hj', hg⟩ | ⟨hj', -⟩
      · rw [hj] at hj'
        cases hj'
        rcases (hget _ _).mp hg with ⟨-, hold⟩ | ⟨hreach, hv, hx⟩
        · obtain ⟨a, s', ha, e1, -⟩ := (sccsN_get sccs _ _).mp hold
          have e1' := bell_inj e1
          subst e1'
          rw [hk] at ha
          cases ha
        · obtain ⟨c, ec, hc⟩ := (scoReach_dec L.code sccs b _).mp hreach
          have ec' := bell_inj ec
          subst ec'
          exact ⟨hc, F1 k v hc hv hx⟩
      · rw [hj] at hj'
        cases hj'
    · rw [hk] at hq'
      cases hq'
  · have hkn := hr.nonkey hb
    obtain ⟨v, hv⟩ := hall k.toNoun ((scoReach_dec L.code sccs b _).mpr ⟨k, rfl, hr⟩)
    have hkc : k ∈ b :: tapKeys L.code := mem_cands.mpr (hr.code_or hin)
    rcases jugGet_spec hmap k.toNoun with ⟨v', hj', -⟩ | ⟨-, hno⟩
    · refine ⟨decSetC (b :: tapKeys L.code) v', ?_⟩
      show Treap.get (decJugC (b :: tapKeys L.code) sccs SC') k = _
      rw [decJugC_get, if_pos ⟨hkc, by simp [Treap.has, hkn]⟩, hj']
      rfl
    · exact absurd hv (hno v)

/-- **`+scc-of` at a bell with code keeps `SccsOK`**, gives the class of the bell, keeps the old pairs, and
leaves every bell reachable from the bell asked a key. -/
theorem sccArmF_keeps {L : LongB M} {sccs : M Bell (M Bell Unit)} {b : Bell} {n : Nat}
    {q : M Bell Unit × M Bell (M Bell Unit)} (hS : SccsOK L.code sccs) (hin : CallsIn L.code)
    (hbc : ∃ e, Treap.get L.code b = some e) (h : sccArmF n b L sccs = some q) :
    SccsOK L.code q.2 ∧ (∀ x, Treap.has q.1 x = true ↔ CReach L.code b x ∧ CReach L.code x b) ∧
      (∀ k s, Treap.get sccs k = some s → Treap.get q.2 k = some s) ∧
      ∀ k, CReach L.code b k → Treap.get q.2 k ≠ none := by
  cases hb : Treap.get sccs b with
  | some s =>
    have e : q = (s, sccs) := by
      unfold sccArmF at h
      simp only [hb, Option.some.injEq] at h
      exact h.symm
    subst e
    exact ⟨hS, hS.cls b s hb, fun _ _ h => h, fun k hk => key_reach hS.closed hk (by simp [hb])⟩
  | none =>
    obtain ⟨h1, h2, h3, h4⟩ := sccArmF_miss hS.closed hin hb h
    have hS' : SccsOK L.code q.2 := by
      refine ⟨fun k s hk => ?_, fun k c hk hc => ?_, fun k s hk => ?_⟩
      · cases hks : Treap.get sccs k with
        | some s0 =>
          rw [h2 k s0 hks] at hk
          rw [← Option.some.inj hk]
          exact hS.cls k s0 hks
        | none => exact (h3 k s hks hk).2
      · cases hks : Treap.get sccs k with
        | some s0 =>
          have hc' := hS.closed k c (by simp [hks]) hc
          cases hcs : Treap.get sccs c with
          | none => exact absurd hcs hc'
          | some s1 => simp [h2 c s1 hcs]
        | none =>
          cases hq : Treap.get q.2 k with
          | none => exact absurd hq hk
          | some s =>
            have hr := (h3 k s hks hq).1
            cases hcs : Treap.get sccs c with
            | none =>
              obtain ⟨s1, hs1⟩ := h4 c (hr.tail hc hcs)
              simp [hs1]
            | some s1 => simp [h2 c s1 hcs]
      · cases hks : Treap.get sccs k with
        | some s0 => exact hS.code k s0 hks
        | none =>
          rcases (h3 k s hks hk).1.code_or hin with rfl | hc
          · exact hbc
          · exact hc
    refine ⟨hS', h1, h2, fun k hk => key_reach hS'.closed hk ?_⟩
    obtain ⟨s, hs⟩ := h4 b (NReach.refl b)
    simp [hs]

/-- A hit of `sccs.cache` at any fuel: the entry, and the cache as it was. -/
theorem sccArmF_hit {sccs : M Bell (M Bell Unit)} {k : Bell} {s : M Bell Unit} (h : Treap.get sccs k = some s)
    (n : Nat) (L : LongB M) : sccArmF n k L sccs = some (s, sccs) := by
  unfold sccArmF
  simp only [h]

/-- **After `+scc-of` of a bell, `+scc-of` of every bell it reaches is a hit that writes nothing** (Hoon 3265 to
3270: the first branch hands back the entry and the cache), at any fuel.  This is why a call of `+scc-of` for a
callee (Hoon 4594) or a candidate of `+inlined` (Hoon 3361) within the compile of `func` leaves `sccs.cache` as
`+scc-of` of `func` left it. -/
theorem sccArmF_hits {L : LongB M} {sccs : M Bell (M Bell Unit)} {b : Bell} {n : Nat}
    {q : M Bell Unit × M Bell (M Bell Unit)} (hS : SccsOK L.code sccs) (hin : CallsIn L.code)
    (hbc : ∃ e, Treap.get L.code b = some e) (h : sccArmF n b L sccs = some q) {k : Bell}
    (hk : CReach L.code b k) (m : Nat) : ∃ s, sccArmF m k L q.2 = some (s, q.2) := by
  have h4 := (sccArmF_keeps hS hin hbc h).2.2.2 k hk
  cases hg : Treap.get q.2 k with
  | none => exact absurd hg h4
  | some s => exact ⟨s, sccArmF_hit hg m L⟩

/-! ## `SccsOK` across the scan -/

/-- **`SccsOK` is kept when the code table grows and keeps its old entries whole.** -/
theorem sccsOK_scan {code code' : M Bell (VarEntry M)} {sccs : M Bell (M Bell Unit)} (hS : SccsOK code sccs)
    (hold : ∀ b e, Treap.get code b = some e → Treap.get code' b = some e) : SccsOK code' sccs := by
  have hup : ∀ a c, Calls code a c → Calls code' a c := fun a c ⟨e, ha, hc⟩ => ⟨e, hold a e ha, hc⟩
  have hup' : ∀ a c, CReach code a c → CReach code' a c := by
    intro a c h
    induction h with
    | refl => exact CReach.refl _
    | step e _ ih => exact CReach.step (hup _ _ e) ih
  have hdn : ∀ a c, Treap.get sccs a ≠ none → Calls code' a c → Calls code a c := by
    intro a c ha ⟨e', ha', hc⟩
    cases hs : Treap.get sccs a with
    | none => exact absurd hs ha
    | some s =>
      obtain ⟨e, he⟩ := hS.code a s hs
      rw [hold a e he] at ha'
      rw [← Option.some.inj ha'] at hc
      exact ⟨e, he, hc⟩
  have hdn' : ∀ a c, CReach code' a c → Treap.get sccs a ≠ none → CReach code a c ∧ Treap.get sccs c ≠ none := by
    intro a c h
    induction h with
    | refl => exact fun ha => ⟨CReach.refl _, ha⟩
    | step e _ ih =>
      intro ha
      have e' := hdn _ _ ha e
      obtain ⟨h1, h2⟩ := ih (hS.closed _ _ ha e')
      exact ⟨CReach.step e' h1, h2⟩
  refine ⟨fun k s hk x => ?_, fun k c hk hc => hS.closed k c hk (hdn k c hk hc), fun k s hk => ?_⟩
  · rw [hS.cls k s hk x]
    constructor
    · exact fun h => ⟨hup' _ _ h.1, hup' _ _ h.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨g1, gx⟩ := hdn' _ _ h1 (by simp [hk])
      exact ⟨g1, (hdn' _ _ h2 gx).1⟩
  · obtain ⟨e, he⟩ := hS.code k s hk
    exact ⟨e, hold k e he⟩

/-! ## The SCCs that the driver takes -/

/-- The fuel of `+scc-of` is enough: it returns. -/
def SccFuelOK (fS : SccFuel M) : Prop :=
  ∀ b (L : LongB M) sccs, ∃ q, sccArmF (fS b L sccs) b L sccs = some q

/-- The fuel `scoFuel` of the old layer, as a fuel of `+scc-of`. -/
noncomputable def sccFuelX : SccFuel M := fun b L sccs => scoFuel (callsN L.code) (sccsN sccs) b.toNoun

theorem sccFuelX_ok : SccFuelOK (sccFuelX (M := M)) := by
  intro b L sccs
  unfold sccArmF sccFuelX
  cases hg : Treap.get sccs b with
  | some s => exact ⟨_, rfl⟩
  | none =>
    obtain ⟨r, hr⟩ := scoMiss_total (B := b.toNoun) (scoOK_enc L.code sccs)
    obtain ⟨S, SC', rfl, -⟩ := scoMiss_spec (scoOK_enc L.code sccs) hr
    simp only [hr, Option.bind_some]
    exact ⟨_, rfl⟩

theorem set_ext {t t' : M Bell Unit} (h : ∀ x, Treap.has t x = true ↔ Treap.has t' x = true) : t = t' := by
  apply Treap.ext
  intro k
  have hk := h k
  unfold Treap.has at hk
  cases h1 : Treap.get t k <;> cases h2 : Treap.get t' k <;> simp [h1, h2] at hk ⊢

/-- **The SCC of every bell is `~(tap in s)` of a set that is its class.**  Two such functions are one
(`sccT_unique`: a set is its members, `Treap.ext`). -/
def SccT (code : M Bell (VarEntry M)) (sc : Bell → List Bell) : Prop :=
  ∀ b, ∃ t : M Bell Unit, sc b = tapKeys t ∧ ∀ x, Treap.has t x = true ↔ CReach code b x ∧ CReach code x b

theorem sccT_unique {code : M Bell (VarEntry M)} {sc sc' : Bell → List Bell} (h : SccT code sc)
    (h' : SccT code sc') : sc = sc' := by
  funext b
  obtain ⟨t, e, ht⟩ := h b
  obtain ⟨t', e', ht'⟩ := h' b
  rw [e, e', set_ext (fun x => (ht x).trans (ht' x).symm)]

theorem sccT_is {code : M Bell (VarEntry M)} {sc : Bell → List Bell} (key : SccT code sc) : SccIs code sc := by
  constructor
  · intro b x
    obtain ⟨t, ht, hc⟩ := key b
    rw [ht, mem_tapKeys, ← has_iff]
    exact hc x
  · intro b k hbk hkb
    obtain ⟨t, ht, hc⟩ := key b
    obtain ⟨t', ht', hc'⟩ := key k
    rw [ht, ht']
    congr 1
    apply set_ext
    intro x
    rw [hc x, hc' x]
    exact ⟨fun h => ⟨hbk.trans h.1, h.2.trans hkb⟩, fun h => ⟨hkb.trans h.1, h.2.trans hbk⟩⟩

/-- `SccT` of the SCCs that the driver takes. -/
theorem sccX_sccT {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs) (hin : CallsIn L.code)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func) :
    SccT L.code (sccX fS L sccs scc) := by
    intro b
    by_cases hb : b ∈ tapKeys scc
    · refine ⟨scc, by simp [sccX, hb], fun x => ?_⟩
      have hb' : Treap.has scc b = true := (has_iff scc b).mpr ((mem_tapKeys scc b).mp hb)
      obtain ⟨h1, h2⟩ := (hscc b).mp hb'
      rw [hscc x]
      exact ⟨fun h => ⟨h2.trans h.1, h.2.trans h1⟩, fun h => ⟨h1.trans h.1, h.2.trans h2⟩⟩
    · obtain ⟨q, hq⟩ := hfS b L sccs
      refine ⟨q.1, by simp [sccX, hb, sccRead, hq], ?_⟩
      cases hg : Treap.get sccs b with
      | some s =>
        have e : q = (s, sccs) := by
          unfold sccArmF at hq
          simp only [hg, Option.some.injEq] at hq
          exact hq.symm
        subst e
        exact hS.cls b s hg
      | none => exact (sccArmF_miss hS.closed hin hg hq).1

/-- **(S-CLASS) and the class, of the SCCs that the driver takes**: `SccIs` of `sccX`, when `sccs.cache`
satisfies `SccsOK`, (CALLS-IN) holds and the set handed is the class of `func`. -/
theorem sccX_is {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {func : Bell} (hS : SccsOK L.code sccs) (hin : CallsIn L.code)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func) :
    SccIs L.code (sccX fS L sccs scc) := sccT_is (sccX_sccT hfS hS hin hscc)

end Formalization.SkaModel.Total
