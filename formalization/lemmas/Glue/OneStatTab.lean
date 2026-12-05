import lemmas.Glue.TabOf
import lemmas.Compiler.CompSccOfSoftCall
import lemmas.Compiler.PokeLinkGood5

/-!
# The static facts of a one-bell callee from the table model (track N5, 2026-12-04)

`oneCalleeS_of_calls` (`Compiler/CompSccOfSoftCall.lean`) builds the table's disjunct `OneCalleeS`
from `OneStat env envb CODE JH ht D b nm`, a HYPOTHESIS: nothing derived it for the table's own
`envb` and nomm.  Here it is derived at the table `tabOf cf` of `Glue/TabOf.lean`.

* **`ht_reach`**: the height.  At any `ht` with `HtRank` and `HtScc` of a `sccs.cache` that holds
  SCCs of the table (`SccsIs`) and is closed under `calls` (`SccsClosedM`), a bell `c` that a bell
  `b` with an entry reaches has an entry and is not higher, and it is LOWER where it does not
  reach `b` back.  So the height does decrease along every direct call of the inlined nomm of a
  one-bell callee, through the chain of inlined callees (`inl_calls`).
* **`single_eq`**, **`inlSt_inlOf`**: the two models of `+inlined`.  `Compiler.inlSt` (on nouns,
  `singleOf`: the set noun of the SCC is `[n ~ ~]`) and `Glue.inlOf` (on bells, `singleP`: every
  member of the SCC is the bell) give the same nomm at a key of a closed table.  The two singleton
  tests DIFFER off the keys (the SCC of a bell with no entry is empty: `singleOf` is false there,
  `singleP` true), and `+inlined` asks the test at keys only (`CodeClosed`).
* `HintAll.imp`, `hintAll_bells`: the per-call recursion is monotone, and carries the direct calls
  of the `sup`, of the two formulas and the callee of every call.
* **`oneCallOk_tab`**: `OneCallOk` at the table's environments, at every direct call and trap of
  the inlined nomm.
* **`sofIsTest_tab`**: `SofIsTest` at the table's `envb` (`sofT_eq`).
* **`oneStat_tab`**: `OneStat` at the table, from the class of the nomm and the VALUE of the
  table's test at each direct call (`OneTabCls`).
* **`oneCalleeS_tab`**: the table's disjunct `OneCalleeS` at the table's environment and the
  records' `inl := inlSt`, through `oneCalleeS_of_calls`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-! ## The height -/

/-- The noun of an entry of `sccs.cache`. -/
theorem sccs_getF {sc : FinMap Bell (FinMap Bell Unit)} {b : Bell} {S : FinMap Bell Unit}
    (h : FinMap.get sc b = some S) : getF mugF b.toNoun (sccsNoun sc) = some (C (A 0) (FinMap.setNoun S)) := by
  have hg := FinMap.getF_toNoun FinMap.setNoun sc b
  rw [show sc.get b = some S from h] at hg
  exact hg

/-- **The height along `calls`**: a bell that `b` reaches has an entry in `sccs.cache`, is not
higher than `b`, and is lower where it does not reach `b` back.  (`HtRank` speaks of one edge out
of an SCC and `HtScc` of the members of one SCC; the entries along the path are there by
`SccsClosedM`, and they are the table's SCCs by `SccsIs`.) -/
theorem ht_reach {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {ht : Noun → Nat}
    (hs : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht) {b c : Bell}
    (hr : Compiler.Reach L.code b c) (hb : ∃ S, FinMap.get sc b = some S) :
    (∃ S, FinMap.get sc c = some S) ∧ ht c.toNoun ≤ ht b.toNoun ∧
      (¬ Compiler.Reach L.code c b → ht c.toNoun < ht b.toNoun) := by
  induction hr with
  | refl b => exact ⟨hb, Nat.le_refl _, fun h => absurd (Compiler.Reach.refl b) h⟩
  | @step a x c hed hxc ih =>
    obtain ⟨S, hSa⟩ := hb
    obtain ⟨e, he, hcx, ex, hex⟩ := hed
    obtain ⟨hc, hle, hlt⟩ := ih (hcl a S e x hSa he hcx)
    have hax : Compiler.Reach L.code a x := Compiler.Reach.step ⟨e, he, hcx, ex, hex⟩ (Compiler.Reach.refl x)
    have hgS := sccs_getF hSa
    have hSeq : S = sccSet L.code a := hs a S hSa
    by_cases hxa : Compiler.Reach L.code x a
    · have hmem : x.toNoun ∈ tapList (FinMap.setNoun S) := by
        rw [mem_tapList_set (FinMap.isSet_setNoun _)]
        exact (FinMap.has_setNoun _ _).2 ⟨x, by rw [hSeq]; exact sccSet_get.2 ⟨⟨ex, hex⟩, hax, hxa⟩, rfl⟩
      have heq : ht x.toNoun = ht a.toNoun := hS _ _ hgS _ hmem
      refine ⟨hc, heq ▸ hle, fun hn => ?_⟩
      have h1 := hlt (fun hcx' => hn (hcx'.trans hxa))
      omega
    · have hnm : x.toNoun ∉ tapList (FinMap.setNoun S) := by
        intro hm
        rw [mem_tapList_set (FinMap.isSet_setNoun _)] at hm
        obtain ⟨k, hk, hke⟩ := (FinMap.has_setNoun _ _).1 hm
        obtain rfl : x = k := TKey.enc_inj _ _ hke
        rw [hSeq] at hk
        exact hxa (sccSet_get.1 hk).2.2
      have hci : CalleeIn (callsNoun L) a.toNoun x.toNoun :=
        ⟨FinMap.setNoun e.calls, (FinMap.get_toNoun _ _ _ _).2 ⟨a, e, he, rfl, rfl⟩,
          (FinMap.has_setNoun _ _).2 ⟨x, hcx, rfl⟩⟩
      have h1 := hR _ _ _ hgS hci hnm
      exact ⟨hc, by omega, fun _ => by omega⟩

/-! ## The two models of `+inlined` -/

open Classical in
/-- **The two singleton tests agree at a key**: the set noun of the SCC of `c` is `[n ~ ~]`
(`singleOf`, the Hoon's `?=([* ~ ~] s)`) exactly when every member of the SCC is `c` (`singleP`).
Off the keys they differ: the SCC is empty, `singleOf` is `|` and `singleP` is `&`. -/
theorem single_eq {L : LongB FinMap} {c : Bell} (hc : ∃ e, FinMap.get L.code c = some e) :
    singleOf L.code c = singleP L c := by
  have hcc : InScc L.code c c := ⟨hc, Compiler.Reach.refl c, Compiler.Reach.refl c⟩
  have hset := FinMap.isSet_setNoun (sccSet L.code c)
  have hmem : ∀ d : Bell, Has (FinMap.setNoun (sccSet L.code c)) d.toNoun ↔ InScc L.code c d := by
    intro d
    rw [FinMap.has_setNoun]
    constructor
    · rintro ⟨k, hk, hke⟩
      obtain rfl : d = k := TKey.enc_inj _ _ hke
      exact sccSet_get.1 hk
    · exact fun h => ⟨d, sccSet_get.2 h, rfl⟩
  unfold singleOf singleP
  by_cases h : ∀ d, InScc L.code c d → d = c
  · rw [decide_eq_true h]
    have e : FinMap.setNoun (sccSet L.code c) = setOne c.toNoun := by
      refine isSet_ext hset (isSet_setOne _) fun k => ?_
      rw [← mem_tapList_set (isSet_setOne _), tapList_setOne, List.mem_singleton]
      constructor
      · intro hk
        obtain ⟨d, hd, rfl⟩ := (FinMap.has_setNoun _ _).1 hk
        rw [h d (sccSet_get.1 hd)]
        rfl
      · rintro rfl
        exact (hmem c).2 hcc
    rw [e]
    rfl
  · rw [decide_eq_false h]
    cases hsg : sing (FinMap.setNoun (sccSet L.code c)) with
    | false => rfl
    | true =>
      exfalso
      apply h
      intro d hd
      have hd' := (mem_tapList_set hset _).2 ((hmem d).2 hd)
      have hc' := (mem_tapList_set hset _).2 ((hmem c).2 hcc)
      generalize FinMap.setNoun (sccSet L.code c) = S at hsg hd' hc'
      match S, hsg with
      | Noun.cell n (Noun.cell (Noun.atom 0) (Noun.atom 0)), _ =>
        simp only [tapList, List.nil_append, List.mem_singleton] at hd' hc'
        exact TKey.enc_inj _ _ (hd'.trans hc'.symm)

/-- **The bridge of the two `inlOf`**: what the records fix (`Compiler.inlSt` of the table, on
nouns) is, at a key of a closed table, the nomm of the table model (`Glue.inlOf` with no hot jet,
on bells), which is what `inl_calls` and `calleeOf_inl` speak of. -/
theorem inlSt_inlOf {L : LongB FinMap} (hC : CodeClosed L.code) {b : Bell}
    (hb : ∃ e, FinMap.get L.code b = some e) {nm : Nomm} (h : Compiler.inlSt L.code b.toNoun = some nm) :
    Glue.inlOf L (fun _ => false) b = some nm := by
  obtain ⟨b', f, hk, hm⟩ := Compiler.inlOf_M h
  rw [← inl_bell_inj hk] at hm
  refine inlOf_of (fuel := f) ?_
  rw [← inlinedM_congr (fun c => ∃ e, FinMap.get L.code c = some e)
    (fun c n hc hn c' hc' => by
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hn
      exact (hC c e he).2 c' hc')
    (fun c _ => rfl) (fun c _ => rfl) (fun c _ => rfl) (fun c hc => single_eq hc) f b hb]
  exact hm

/-! ## The per-call recursion `HintAll` and the bells of a nomm -/

/-- The callees of the direct calls (`hintBells`) are the bells of the direct calls. -/
theorem hintBells_sub : ∀ (n : Nomm) (c : Bell), c ∈ Compiler.hintBells n → c ∈ Comp.callBells n := by
  intro n
  induction n with
  | n2 p q info ihp ihq =>
    intro c h
    rcases info with _ | ⟨b, k⟩ <;>
      simp only [Compiler.hintBells, Comp.callBells, List.mem_append, List.mem_cons, List.nil_append,
        List.not_mem_nil, or_false] at h ⊢
    · exact h.imp (ihp c) (ihq c)
    · rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (ihp c h))
      · exact Or.inr (ihq c h)
  | n0 _ | n1 _ => intro c h; simp [Compiler.hintBells] at h
  | n3 p ihp | n4 p ihp | n11s _ p _ ihp => intro c h; exact ihp c h
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq
  | n12 p q ihp ihq | mean p _ q _ _ ihp ihq =>
    intro c h
    simp only [Compiler.hintBells, Comp.callBells, List.mem_append] at h ⊢
    exact h.imp (ihp c) (ihq c)
  | n6 p q r ihp ihq ihr =>
    intro c h
    simp only [Compiler.hintBells, Comp.callBells, List.mem_append] at h ⊢
    exact h.imp (fun h => h.imp (ihp c) (ihq c)) (ihr c)

/-- A callee whose need the call reads (`hintKeyBells`) is a callee of a direct call. -/
theorem hintKeyBells_sub : ∀ (n : Nomm) (c : Bell), c ∈ Compiler.hintKeyBells n → c ∈ Compiler.hintBells n := by
  intro n
  induction n with
  | n2 p q info ihp ihq =>
    intro c h
    rcases info with _ | ⟨b, k⟩ <;>
      simp only [Compiler.hintKeyBells, Compiler.hintBells, List.mem_append, List.mem_cons] at h ⊢
    · exact h.imp (ihp c) (ihq c)
    · rcases h with h | h | h
      · left
        unfold Compiler.keyHead at h
        split at h <;> simp_all
      · exact Or.inr (Or.inl (ihp c h))
      · exact Or.inr (Or.inr (ihq c h))
  | n0 _ | n1 _ => intro c h; simp [Compiler.hintKeyBells] at h
  | n3 p ihp | n4 p ihp | n11s _ p _ ihp => intro c h; exact ihp c h
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq
  | n12 p q ihp ihq | mean p _ q _ _ ihp ihq =>
    intro c h
    simp only [Compiler.hintKeyBells, Compiler.hintBells, List.mem_append] at h ⊢
    exact h.imp (ihp c) (ihq c)
  | n6 p q r ihp ihq ihr =>
    intro c h
    simp only [Compiler.hintKeyBells, Compiler.hintBells, List.mem_append] at h ⊢
    exact h.imp (fun h => h.imp (ihp c) (ihq c)) (ihr c)

/-- The trap of a constant `%mean` (`Compiler.meanBells`) is a trap. -/
theorem meanBells_sub : ∀ (n : Nomm) (c : Bell), c ∈ Compiler.meanBells n → c ∈ Comp.trapBells n := by
  intro n
  induction n with
  | mean p b q _ k ihp ihq =>
    intro c h
    simp only [Compiler.meanBells, Comp.trapBells, List.mem_append, List.mem_cons] at h ⊢
    rcases h with h | h | h
    · left
      split at h <;> simp_all
    · exact Or.inr (Or.inl (ihp c h))
    · exact Or.inr (Or.inr (ihq c h))
  | n0 _ | n1 _ => intro c h; simp [Compiler.meanBells] at h
  | n3 p ihp | n4 p ihp | n11s _ p _ ihp => intro c h; exact ihp c h
  | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n10 _ p q ihp ihq | n11d _ p q _ ihp ihq
  | n12 p q ihp ihq | n2 p q _ ihp ihq =>
    intro c h
    simp only [Compiler.meanBells, Comp.trapBells, List.mem_append] at h ⊢
    exact h.imp (ihp c) (ihq c)
  | n6 p q r ihp ihq ihr =>
    intro c h
    simp only [Compiler.meanBells, Comp.trapBells, List.mem_append] at h ⊢
    exact h.imp (fun h => h.imp (ihp c) (ihq c)) (ihr c)

/-- The direct calls of `(made p sup)` are those of `p` or of `sup`. -/
theorem made_bells {R : Bell → Prop} {p : Nomm} {ms : Option Nomm} (hp : ∀ x ∈ Comp.callBells p, R x)
    (hms : ∀ s, ms = some s → ∀ x ∈ Comp.callBells s, R x) : ∀ x ∈ Comp.callBells (Comp.made p ms), R x := by
  unfold Comp.made
  split
  · exact hms _ rfl
  · exact hp

/-- Membership in the direct calls of a part. -/
local macro "sub_bells " hb:ident : term =>
  `(fun x hx => $hb x (by simp [Comp.callBells, hx]))

/-- **`HintAll` is monotone in the per-call fact, and the new fact may use the bells of the call**:
on a nomm whose direct calls all satisfy `R`, at a `sup` whose direct calls do, the fact `Q` of a
call `[%2 p q [~ c k]]` becomes `Q'` given that `R` holds of the direct calls of `(made p sup)`,
of `p`, of `q`, and of the callee `c`. -/
theorem hintAll_bells {R : Bell → Prop} {Q Q' : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop}
    {M : Bell → Option Noun → Prop}
    (hQ : ∀ ms p q c k, (∀ x ∈ Comp.callBells (Comp.made p ms), R x) → (∀ x ∈ Comp.callBells p, R x) →
      (∀ x ∈ Comp.callBells q, R x) → R c → Q ms p q c k → Q' ms p q c k) :
    ∀ (n : Nomm) (ms : Option Nomm), (∀ s, ms = some s → ∀ x ∈ Comp.callBells s, R x) →
      (∀ x ∈ Comp.callBells n, R x) → HintAll Q M ms n → HintAll Q' M ms n
  | Nomm.cons p q, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.1) (hintAll_bells hQ q ms hs (sub_bells hb) h.2)
  | Nomm.n2 p q Option.none, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.1) (hintAll_bells hQ q ms hs (sub_bells hb) h.2)
  | Nomm.n2 p q (some (c, k)), ms, hs, hb, h =>
    And.intro (hQ ms p q c k (made_bells (sub_bells hb) hs) (sub_bells hb) (sub_bells hb)
        (hb c (by simp [Comp.callBells])) h.1)
      (And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.2.1) (hintAll_bells hQ q ms hs (sub_bells hb) h.2.2))
  | Nomm.n3 p, ms, hs, hb, h => hintAll_bells hQ p ms hs hb h
  | Nomm.n4 p, ms, hs, hb, h => hintAll_bells hQ p ms hs hb h
  | Nomm.n5 p q, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.1) (hintAll_bells hQ q ms hs (sub_bells hb) h.2)
  | Nomm.n6 p q r, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.1)
      (And.intro (hintAll_bells hQ q ms hs (sub_bells hb) h.2.1) (hintAll_bells hQ r ms hs (sub_bells hb) h.2.2))
  | Nomm.n7 p q, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.1)
      (hintAll_bells hQ q (some p) (fun s e => by cases e; exact sub_bells hb) (sub_bells hb) h.2)
  | Nomm.n10 _ v q, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ v ms hs (sub_bells hb) h.1) (hintAll_bells hQ q ms hs (sub_bells hb) h.2)
  | Nomm.n11s _ q _, ms, hs, hb, h => hintAll_bells hQ q ms hs hb h
  | Nomm.n11d _ hh q _, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ hh ms hs (sub_bells hb) h.1) (hintAll_bells hQ q ms hs (sub_bells hb) h.2)
  | Nomm.n12 p q, ms, hs, hb, h =>
    And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.1) (hintAll_bells hQ q ms hs (sub_bells hb) h.2)
  | Nomm.mean p _ q _ _, ms, hs, hb, h =>
    And.intro h.1 (And.intro (hintAll_bells hQ p ms hs (sub_bells hb) h.2.1)
      (hintAll_bells hQ q ms hs (sub_bells hb) h.2.2))
  | Nomm.n0 _, _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _, _ => trivial

/-! ## `OneCallOk` and `SofIsTest` at the table -/

open Classical in
/-- A callee of `b` in the table's sense is reached from `b`. -/
theorem calleeOf_reach {cf : Nat} {L : LongB FinMap} {b c : Bell} (h : CalleeOf cf L b c) :
    Compiler.Reach L.code b c := by
  rcases h with ⟨hc, -⟩ | hc
  · exact (mem_sccL.1 hc).2.1
  · exact (of_decide_eq_true (p := Compiler.Reach L.code b c ∧ ¬ Compiler.Reach L.code c b) hc).1

/-- The table's environment of the `%done` compile of `b` with rings from `call.cole` reads the
code noun (`EnvFrom`). -/
theorem envFrom_fin {cf : Nat} {L : LongB FinMap} {b : Bell} {e : Comp.CallEnv} (COLE : Noun)
    (hpu : e.pure = (tabEnv cf L b).pure) (hcod : e.cod = (tabEnv cf L b).cod) :
    EnvFrom { e with ring := ringOf COLE } (codeNoun flagsOf L.code) COLE :=
  ⟨fun x => congrFun hcod x,
    fun x v hv => by
      show e.pure x = v
      rw [hpu]
      show (Compiler.codeOf (codeNoun flagsOf L.code) x).getD false = v
      rw [hv]; rfl,
    fun x hx => by show ringOf COLE x = Option.none; simp [ringOf, hx]⟩

open Classical in
/-- **`OneCallOk` at the table** (the static facts of a direct callee, or of a trap, of a one-bell
callee `b`): at the callers' environment `envOf CODE COLE T.need T.sure sof` and the callee's own
environment, the table's `envFinT cf L b` with the rings of `call.cole`, EVERY conjunct of
`OneCallOk` holds at every direct call and every trap of the nomm of `+inlined`, at `jets-hot = ~`.
The code entry is `calleeOf_inl` with `FlagsLoob`; `D c` and `ht c < ht b` are `ht_reach` (the
callee is below `b`: `b` is alone in its SCC and does not call itself, `doneT`); the need and the
sure need are `envFinT_at` (which asks L1 only where the SCC goes through the loop, so nothing
here: N11).  Hypotheses that are no state fact: `TrapCalls`, that the table answers at `b`, and
that `D` holds the bells of `sccs.cache`. -/
theorem oneCallOk_tab (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {COLE h : Noun}
    {ht : Noun → Nat} {D : Bell → Prop} {b c : Bell} {s : St Noun NeedOrd} {e : Comp.CallEnv} {nm : Nomm}
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    (hD : ∀ c, (∃ S, FinMap.get sc c = some S) → D c)
    (hbs : ∃ S, FinMap.get sc b = some S) (hbk : ∃ e, FinMap.get L.code b = some e) (hdone : doneT L b = true)
    (hst : tabSt cf L b = some s) (he : envFinT cf L b = some e)
    (hn : Glue.inlOf L (fun _ => false) b = some nm)
    (hc : (∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm) :
    OneCallOk (envOf (codeNoun flagsOf L.code) COLE ((tabOf cf).need L h) ((tabOf cf).sure L h) sof)
      { e with ring := ringOf COLE } (codeNoun flagsOf L.code) (A 0) ht D (ht b.toNoun) (setOne b.toNoun) St.empty c := by
  obtain ⟨hco, hkey⟩ := calleeOf_inl cf hC hI hT hn hc
  have hbel : (tabSrc cf L).below b c = true := by
    rcases hco with ⟨-, hd⟩ | hb
    · rw [hdone] at hd; cases hd
    · exact hb
  have hrr : Compiler.Reach L.code b c ∧ ¬ Compiler.Reach L.code c b := of_decide_eq_true hbel
  obtain ⟨hcS, -, hlt⟩ := ht_reach hsi hcl hR hS hrr.1 hbs
  obtain ⟨e', he', hpu, hcod, hat⟩ := envFinT_at cf L h b hst
    (mem_sccL.2 ⟨hbk, Compiler.Reach.refl b, Compiler.Reach.refl b⟩) (fun hd => by rw [hdone] at hd; cases hd)
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  obtain ⟨hne, hsu, -⟩ := hat c (Or.inr hbel)
  obtain ⟨v, hv⟩ := codeOf_key hFL hkey
  obtain ⟨h1, h2⟩ := codePure_of (envFrom_fin COLE hpu hcod) hv
  exact ⟨h1, h2, fun u _ => by simp [getF], Or.inl ⟨hD c hcS, hlt hrr.2, hne, hsu⟩⟩

open Classical in
/-- **`SofIsTest` at the table** (K22's 4.1): the test `sof` of the table's environment of the
`%done` compile of `b` IS `sofTest` with `+sound` of the code table, the environment's flags and
its sure needs, at every call `[%2 p q [~ c k]]` whose callee is a callee of `b` and where `b`
reaches the direct calls of `(made p sup)`, `p` and `q`.  It is `envFinT_at` (the test is the
table's at a callee) and `sofT_eq` (the mask changes nothing where `b` reaches); the flags of the
environment are the code noun's, and `sofTest` reads the sure needs at the callee only. -/
theorem sofIsTest_tab (cf : Nat) {L : LongB FinMap} (COLE h : Noun) {b c : Bell} {s : St Noun NeedOrd}
    {e : Comp.CallEnv} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hbk : ∃ e, FinMap.get L.code b = some e)
    (hst : tabSt cf L b = some s) (hL1 : doneT L b = false → FinalStillT cf L b) (he : envFinT cf L b = some e)
    (hco : CalleeOf cf L b c) {ms : Option Nomm} {p q : Nomm}
    (hm : ∀ x ∈ Comp.callBells (Comp.made p ms), reachB L b x = true)
    (hp : ∀ x ∈ Comp.callBells p, reachB L b x = true) (hq : ∀ x ∈ Comp.callBells q, reachB L b x = true)
    (nb : NeedOrd) :
    SofIsTest { e with ring := ringOf COLE } (codeNoun flagsOf L.code) ms p q c nb := by
  obtain ⟨e', he', hpu, hcod, hat⟩ := envFinT_at cf L h b hst
    (mem_sccL.2 ⟨hbk, Compiler.Reach.refl b, Compiler.Reach.refl b⟩) hL1
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  obtain ⟨-, hsu, hso⟩ := hat c hco
  have hrc : reachB L b c = true := decide_eq_true (calleeOf_reach hco)
  show e'.sof (Comp.made p ms) p q c nb =
    sofTest (sfSnd (codeNoun flagsOf L.code)) e'.cod e'.sure (Comp.made p ms) p q c nb
  rw [hso, show (tabOf cf).sof L h b = sofT L b ((tabSrc cf L).sure (rkT L)) from rfl,
    sofT_eq L b _ (reachB_closed hC hI b) hm hp hq hrc nb, hcod]
  have hsu' : e'.sure c = (tabSrc cf L).sure (rkT L) c := hsu
  simp only [sofTest, hsu']
  rfl

/-! ## `OneStat` at the table -/

/-- **What is left of `OneStat` at the table, stated on the table** (`T := tabOf cf`): the class of
the nomm of `+inlined` and the facts no static derivation gives.  EITHER the hinted class
(`HintOkM`), a need of the table at each callee whose need the call reads, at each keyless direct
call the VALUE `|` of the table's test of `b`, and a constant at every `%mean`; OR the soft class
(`softForm true true`, with kept `%11` cell tags: a soft call under a kept dynamic hint is inside,
K30) and, at each direct call, a need of the table (track K38: the value `&` of the table's test was
asked there too; `SoftCallStat` no longer asks a value, and the shape has the call in a part and
beside a call with `sof` `|`, so the class is wider and the leaf weaker).  Track K36: the soft
disjunct asked two more facts of the soft callee, "no ring" and "not pure", which `SoftCallStat`
dropped in track K35 (the ring form of the call, and the dropped call of a pure callee under
`%next`) and which `oneStat_tab` never read; they are gone, so the class is wider and the leaf
`TableLeaves.oneOut` (asked outside the class) weaker.  Track K44: the soft disjunct asks a
constant at every `%mean`, as the hinted one does (it asked nothing of a `%mean`, and the shape had
none; the shape now has the constant `%mean`, `Compiler.OneStat`).  Track K46: the soft disjunct's
`M` is "a constant, OR a need of the table at the trap's bell" (the shape has the `%mean` with a
computed trap; `OneCallOk` at the trap's bell is derived, `oneCallOk_tab`).  Track K50: the shape
has the direct call at any `p`, `q` and the call with an atom memo key, and the soft disjunct asks
one fact more at each direct call, `Compiler.SoftCallStat`'s last conjunct: the callee of a call
that is not `[%2 [%0 1] [%1 f]]` is not pure (by the code flag the callee's environment reads).
Track K52: that fact is GONE again (the dropped call is linked at any `p`, `q`,
`Compiler.comp_run_n2_softDrop`): the soft disjunct asks a need of the table at each direct call
and nothing of the callee's purity.
Track K53: ONE CLASS, NO DISJUNCTION, AND NO VALUE OF THE TEST.  The definition is the soft class
(TS1 the shape, TS2 a need at each direct call, TS3 at each `%mean` a constant or a need at the
trap), with TS2 in the form the call reads, `memoNeed k ..`: at a CELL memo key it asks nothing.
The hinted class (the first disjunct until now, and everything written above about it) is inside
as a theorem, `oneTabCls_of_hinted`, so the class is not narrower at any nomm; it is wider at a
call with a cell key whose callee has no need.  From `Bake.NoAx0` of the nomm: `oneTabCls_of_noAx0`. -/
def OneTabCls (cf : Nat) (L : LongB FinMap) (COLE h : Noun) (b : Bell) (e : Comp.CallEnv) (nm : Nomm) : Prop :=
  Comp.softForm true true nm = true ∧
    HintAll (fun _ _ _ c k => ∃ nb, Comp.memoNeed k ((tabOf cf).need L h c) = some nb)
      (fun c k => (Comp.meanKonst ({ e with ring := ringOf COLE } : Comp.CallEnv) c k).isSome = true ∨
        ∃ nb, (tabOf cf).need L h c = some nb)
      Option.none nm

/-- **The hinted class of the table is inside `OneTabCls`** (track K53: what was the first disjunct
of the definition, as a theorem; the twin of `Compiler.oneStat_of_hinted`): `HintOkM`, a need of
the table at each callee whose need the call reads, and a constant at every `%mean` give the class.
THE VALUE OF THE TABLE'S TEST IS NOT READ (the old disjunct asked `sof .. = false` at each keyless
direct call): any `Q` will do. -/
theorem oneTabCls_of_hinted {cf : Nat} {L : LongB FinMap} {COLE h : Noun} {b : Bell} {e : Comp.CallEnv} {nm : Nomm}
    {Q : Option Nomm → Nomm → Nomm → Bell → Option Noun → Prop}
    (hn : HintOkM nm = true) (hk : ∀ c ∈ Compiler.hintKeyBells nm, ∃ nb, (tabOf cf).need L h c = some nb)
    (hall : HintAll Q (fun c k => (Comp.meanKonst ({ e with ring := ringOf COLE } : Comp.CallEnv) c k).isSome = true)
      Option.none nm) :
    OneTabCls cf L COLE h b e nm :=
  ⟨Comp.softForm_of_scan nm true (Compiler.noAx0_of_hintM nm hn),
    Compiler.hintAll_hintBells (R := fun _ => True) (K := fun c => ∃ nb, (tabOf cf).need L h c = some nb)
      (fun ms p q c k _ hkc _ => by
        rcases k with _ | (a | ⟨a, d⟩)
        · exact hkc (fun _ _ e => by cases e)
        · exact hkc (fun _ _ e => by cases e)
        · exact ⟨NeedOrd.this, rfl⟩)
      (fun c k hm => Or.inl hm) nm Option.none (fun _ _ => trivial) hk hall⟩

/-- **`OneTabCls` from `Bake.NoAx0` of the nomm** (track K53, K52's 4.0 and 4.2): the shape is
`softForm_of_scan`; what is left of the class is a need of the table at each direct callee whose
need the call reads (TS2) and, at each `%mean`, a constant or a need of the table at the trap's
bell (TS3): K52's M1, nothing else. -/
theorem oneTabCls_of_noAx0 {cf : Nat} {L : LongB FinMap} {COLE h : Noun} {b : Bell} {e : Comp.CallEnv} {nm : Nomm}
    (hn : Bake.NoAx0 nm)
    (hall : HintAll (fun _ _ _ c k => ∃ nb, Comp.memoNeed k ((tabOf cf).need L h c) = some nb)
      (fun c k => (Comp.meanKonst ({ e with ring := ringOf COLE } : Comp.CallEnv) c k).isSome = true ∨
        ∃ nb, (tabOf cf).need L h c = some nb)
      Option.none nm) :
    OneTabCls cf L COLE h b e nm :=
  ⟨Comp.softForm_of_scan nm true hn, hall⟩

open Classical in
/-- **`OneStat` at the table's own `envb` and nomm** (the hypothesis `hst` of
`oneCalleeS_of_calls`, K28's 5.1): for a bell `b` alone in its SCC with no self call, at the nomm
`nm` of `+inlined`, the callers' environment `envOf CODE COLE T.need T.sure sof` and the callee's
`envFinT cf L b` with the rings of `call.cole`, at `jets-hot = ~` and every height `ht` with
`HtRank` and `HtScc`.  What is left of `OneStat` is `hcls`, stated on the TABLE: the shape of the
nomm (`softForm true true`, decidable; from `Bake.NoAx0` by `oneTabCls_of_noAx0`), a need of the
table at each callee whose need the call reads, and at every `%mean` a constant or a need of the
table at the trap's bell (no value of the table's test: K38, and track K53 for the hinted class,
which is inside).  `OneCallOk`
at every callee and trap (`oneCallOk_tab`) and `SofIsTest` at every call (`sofIsTest_tab`) are
derived. -/
theorem oneStat_tab (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {COLE h : Noun}
    {ht : Noun → Nat} {D : Bell → Prop} {b : Bell} {s : St Noun NeedOrd} {e : Comp.CallEnv} {nm : Nomm}
    (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    (hD : ∀ c, (∃ S, FinMap.get sc c = some S) → D c)
    (hbs : ∃ S, FinMap.get sc b = some S) (hbk : ∃ e, FinMap.get L.code b = some e) (hdone : doneT L b = true)
    (hst : tabSt cf L b = some s) (he : envFinT cf L b = some e)
    (hn : Glue.inlOf L (fun _ => false) b = some nm)
    (hcls : OneTabCls cf L COLE h b e nm) :
    OneStat (envOf (codeNoun flagsOf L.code) COLE ((tabOf cf).need L h) ((tabOf cf).sure L h) sof)
      { e with ring := ringOf COLE } (codeNoun flagsOf L.code) (A 0) ht D (ht b.toNoun) (setOne b.toNoun) St.empty nm := by
  have hL1 : doneT L b = false → FinalStillT cf L b := fun hd => by rw [hdone] at hd; cases hd
  obtain ⟨e', he', hpu, hcod, hat⟩ := envFinT_at cf L h b hst
    (mem_sccL.2 ⟨hbk, Compiler.Reach.refl b, Compiler.Reach.refl b⟩) hL1
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  have hcal : ∀ c, c ∈ Comp.callBells nm → CalleeOf cf L b c := fun c hc =>
    (calleeOf_inl cf hC hI hT hn (Or.inl (callBells_infos nm c hc))).1
  have hreach : ∀ c, c ∈ Comp.callBells nm → reachB L b c = true := fun c hc =>
    decide_eq_true (calleeOf_reach (hcal c hc))
  have hok : ∀ c, (∃ key, (c, key) ∈ Comp.callInfos nm) ∨ c ∈ Comp.trapBells nm →
      OneCallOk (envOf (codeNoun flagsOf L.code) COLE ((tabOf cf).need L h) ((tabOf cf).sure L h) sof)
        { e' with ring := ringOf COLE } (codeNoun flagsOf L.code) (A 0) ht D (ht b.toNoun) (setOne b.toNoun) St.empty c := fun c hc =>
    oneCallOk_tab cf sof hC hI hT hFL hsi hcl hR hS hD hbs hbk hdone hst he hn hc
  have hnd : ∀ c, c ∈ Comp.callBells nm → e'.need c = (tabOf cf).need L h c := fun c hc => (hat c (hcal c hc)).1
  -- `SofIsTest` at one call, and with it the value of the test
  have hsit : ∀ ms p q c, (∀ x ∈ Comp.callBells (Comp.made p ms), x ∈ Comp.callBells nm) →
      (∀ x ∈ Comp.callBells p, x ∈ Comp.callBells nm) → (∀ x ∈ Comp.callBells q, x ∈ Comp.callBells nm) →
      c ∈ Comp.callBells nm → ∀ nb,
      SofIsTest { e' with ring := ringOf COLE } (codeNoun flagsOf L.code) ms p q c nb :=
    fun ms p q c hm hp hq hc nb =>
      sofIsTest_tab cf COLE h hC hI hbk hst hL1 he (hcal c hc) (fun x hx => hreach x (hm x hx))
        (fun x hx => hreach x (hp x hx)) (fun x hx => hreach x (hq x hx)) nb
  obtain ⟨hsh, hall⟩ := hcls
  refine ⟨hsh, fun c hc => (hok c (Or.inr (meanBells_sub nm c hc))).1, ?_⟩
  -- track K46: at a `%mean` with no constant, `OneCallOk` at the trap's bell and the table's need read by `e'`
  refine Compiler.hintAll_meanBells (R := fun _ => True) (T := fun c => c ∈ Comp.trapBells nm)
    (M := fun c k => (Comp.meanKonst ({ e' with ring := ringOf COLE } : Comp.CallEnv) c k).isSome = true ∨
      ∃ nb, (tabOf cf).need L h c = some nb)
    (fun c k hm _ ht => hm.imp id fun hnb => hnb.elim fun nb hnb =>
      ⟨hok c (Or.inr ht), nb, ((hat c (calleeOf_inl cf hC hI hT hn (Or.inr ht)).1).1).trans hnb⟩)
    nm Option.none (fun _ _ => trivial) (fun c hc => hc) ?_
  exact hintAll_bells (R := fun x => x ∈ Comp.callBells nm)
    (fun ms p q c k hm hp hq hc hval =>
      ⟨hok c (Or.inl (callBells_infos nm c hc)),
        hval.elim fun nb hnb => ⟨nb, by
          show Comp.memoNeed k (e'.need c) = some nb
          rw [hnd c hc]; exact hnb⟩,
        fun _ nb _ => hsit ms p q c hm hp hq hc nb⟩)
    nm Option.none (fun s e => by cases e) (fun x hx => hx) hall

/-! ## `OneCalleeS` at the table -/

open Comp in
open Classical in
/-- **The four facts `oneCalleeS_tab` hands to `Compiler.oneCalleeS_of_calls`, at the table's own
witnesses** (track K57: cut out of the proof of `oneCalleeS_tab`, nothing else changed, so that the
kind's leaf of a one-bell callee, `Glue.kindLeafAt_tabOne`, reads the SAME run link `OneRunS` at the
witnesses the record `OneCalleeS` hides under its `∃`): the bell's `sccs.cache` entry is the bell
alone, it does not call itself, `call.cole` reads as the rings `ringOf COLE`, and the static facts
`OneStat` of the nomm at the table's environment with those rings. -/
theorem oneTab_facts (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)}
    {COLE h : Noun}
    (hcm : IsMap mugF COLE)
    {ht : Noun → Nat} {D : Bell → Prop} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    (hD : ∀ c, (∃ S, FinMap.get sc c = some S) → D c)
    {b : Bell}
    {S : FinMap Bell Unit} (hbs : FinMap.get sc b = some S)
    {eb : VarEntry FinMap} (hbk : FinMap.get L.code b = some eb) (hdone : doneT L b = true)
    {s : St Noun NeedOrd} (hst : tabSt cf L b = some s)
    {e : CallEnv} (he : envFinT cf L b = some e)
    {nm : Nomm} (hn : Compiler.inlSt L.code b.toNoun = some nm)
    (hcls : OneTabCls cf L COLE h b e nm) :
    getF mugF b.toNoun (sccsNoun sc) = some (C (A 0) (setOne b.toNoun)) ∧
    NoSelfCall b.toNoun (callsNoun L) ∧
    (∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (ringOf COLE c))) ∧
    OneStat (envOf (codeNoun flagsOf L.code) COLE ((tabOf cf).need L h) ((tabOf cf).sure L h) sof)
      ({ e with ring := ringOf COLE } : CallEnv) (codeNoun flagsOf L.code) (A 0) ht D (ht b.toNoun)
      (setOne b.toNoun) St.empty nm := by
  have hbk' : ∃ e, FinMap.get L.code b = some e := ⟨eb, hbk⟩
  have hstat := oneStat_tab cf sof hC hI hT hFL hsi hcl hR hS hD ⟨S, hbs⟩ hbk' hdone hst he
    (inlSt_inlOf hC hbk' hn) hcls
  have hd1 : sccL L b = [b.toNoun] ∧ callsP L b b = false := by
    have hd := hdone
    unfold doneT at hd
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hd
  have hSeq : FinMap.setNoun S = setOne b.toNoun := by
    rw [hsi _ S hbs]
    refine isSet_ext (FinMap.isSet_setNoun _) (isSet_setOne _) fun k => ?_
    rw [← mem_tapList_set (FinMap.isSet_setNoun _), ← mem_tapList_set (isSet_setOne _), tapList_setOne]
    show k ∈ sccL L b ↔ _
    rw [hd1.1]
  have hsc := sccs_getF hbs
  rw [hSeq] at hsc
  have hself : NoSelfCall b.toNoun (callsNoun L) := by
    have hg : getF mugF b.toNoun (callsNoun L) = some (C (A 0) (FinMap.setNoun eb.calls)) := by
      have hg := FinMap.getF_toNoun (fun e => FinMap.setNoun e.calls) L.code b
      rw [show L.code.get b = some eb from hbk] at hg
      exact hg
    refine Or.inr ⟨_, hg, FinMap.isSet_setNoun _, fun hh => ?_⟩
    obtain ⟨k, hk, hke⟩ := (FinMap.has_setNoun _ _).1 hh
    obtain rfl : b = k := TKey.enc_inj _ _ hke
    have h2 := hd1.2
    simp [callsP, hbk, show FinMap.get eb.calls b = some () from hk] at h2
  have hcole : ∀ c : Bell, getF mugF c.toNoun COLE = some (unitNoun id (ringOf COLE c)) := by
    intro c
    rcases inl_getF_cases (k := c.toNoun) hcm with h0 | ⟨u, hu⟩
    · simp [ringOf, h0, unitNoun]
    · simp [ringOf, hu, unitNoun]
  exact ⟨hsc, hself, hcole, hstat⟩

open Comp in
/-- **The table's disjunct `OneCalleeS` at the table's own environment** (aim 3; the first
disjunct of `CalleeHSDSw`, the field `table` of `GateRest8` and `GateRestH`): for a bell `b` with
an entry in `sccs.cache`, alone in its SCC with no self call, at the records' `inl := inlSt` of the
table (`gateRestAt_inlSt` at a reached state), `jets-hot = ~`, the callers' environment
`envOf CODE COLE T.need T.sure sof` and the callee's `envFinT cf L b` with the rings of `call.cole`.
It is `oneCalleeS_of_calls` with `oneStat_tab`; the SCC entry `[b ~ ~]` and `NoSelfCall` are
`doneT`, the rings of `envb` are those of `call.cole` by definition.  LEFT as hypotheses: the
model's compile at the table's environment answers (the run, `+shape-collapse`, the finisher, with
the table's need and sure need of `b`), the class and the values `OneTabCls`, `TrapCalls`,
ring nouns in `call.cole`, and `D` on the bells of `sccs.cache`.  (`FinalStillT` was a hypothesis
until N11: at a `doneT` bell the table runs no sweep, `envFinT_at`.) -/
theorem oneCalleeS_tab (cf : Nat) {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)}
    {μ : Type} [NestKind μ] {JETS CALL COLE h : Noun} {MO0 : μ} {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    (G : InlGateSt code calls single (codeNoun flagsOf L.code) JETS (callsNoun L) CALL (A 0) (sccsNoun sc)
      (Compiler.inlSt L.code))
    (hana : CodeAna (codeNoun flagsOf L.code))
    (hcs : slot? 190 (C JETS (callsNoun L)) = some COLE) (hcm : IsMap mugF COLE)
    (hring : ∀ c, RinOk (ringOf COLE c))
    {ht : Noun → Nat} {D : Bell → Prop} (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool)
    (hC : CodeClosed L.code) (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hsi : SccsIs L.code sc) (hcl : SccsClosedM L.code sc)
    (hR : HtRank (sccsNoun sc) (callsNoun L) ht) (hS : HtScc (sccsNoun sc) ht)
    (hD : ∀ c, (∃ S, FinMap.get sc c = some S) → D c)
    {b : Bell} {cape : Cape} {DATA FOL : Noun} (hb : b = ⟨Sock.mk cape DATA, FOL⟩)
    {S : FinMap Bell Unit} (hbs : FinMap.get sc b = some S)
    {eb : VarEntry FinMap} (hbk : FinMap.get L.code b = some eb) (hdone : doneT L b = true)
    {s : St Noun NeedOrd} (hst : tabSt cf L b = some s)
    {e : CallEnv} (he : envFinT cf L b = some e)
    {nm : Nomm} (hn : Compiler.inlSt L.code b.toNoun = some nm)
    (fuel : Nat) (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)) (ord : NeedOrd) (nedF : Comp.Need)
    (g2 : Comp.Gen (TreapMap mugF)) (st : Straight (TreapMap mugF))
    (hrunL : runLCS2 ({ e with ring := ringOf COLE } : CallEnv) (sfSnd (codeNoun flagsOf L.code)) Option.none nm
      (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (hcol : shapeCol fuel nex.laz cape = some ord) (hargs : nex.th.args = [])
    (hnoar : needOrdAllocRegs ord g1.g = some (nedF, g2))
    (hsur : sureOf (needToOrd nex.laz.sure.ned) nex.laz.sure.lok cape = some ((tabOf cf).sure L h b))
    (hfin : finishLFCS2 (S := CSet) (Map := TreapMap mugF) ({ e with ring := ringOf COLE } : CallEnv)
      (sfSnd (codeNoun flagsOf L.code)) TreapMap.tap nm ord cape (fun n => bakeNeed n (Sock.mk cape DATA)) = some st)
    (hneed : (tabOf cf).need L h b = some st.need)
    (hcls : OneTabCls cf L COLE h b e nm) :
    OneCalleeS (envOf (codeNoun flagsOf L.code) COLE ((tabOf cf).need L h) ((tabOf cf).sure L h) sof)
      (sccsNoun sc) MO0 (codeNoun flagsOf L.code) JETS (callsNoun L) (A 0) (Compiler.inlSt L.code) ht D b := by
  obtain ⟨hsc, hself, hcole, hstat⟩ := oneTab_facts cf hcm sof hC hI hT hFL hsi hcl hR hS hD hbs hbk hdone hst he hn
    hcls
  subst hb
  exact oneCalleeS_of_calls G hana _ _ ht D cape DATA FOL nm fuel nex g1 ord nedF g2 st hsc hn hself hrunL hcol
    hargs hnoar hsur hfin hneed hring hcs hcole hstat

end Glue
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Glue.ht_reach
#print axioms Formalization.SkaModel.Glue.single_eq
#print axioms Formalization.SkaModel.Glue.inlSt_inlOf
#print axioms Formalization.SkaModel.Glue.hintAll_bells
#print axioms Formalization.SkaModel.Glue.oneCallOk_tab
#print axioms Formalization.SkaModel.Glue.sofIsTest_tab
#print axioms Formalization.SkaModel.Glue.oneStat_tab
#check @Formalization.SkaModel.Glue.oneTab_facts
#print axioms Formalization.SkaModel.Glue.oneTab_facts
#print axioms Formalization.SkaModel.Glue.oneCalleeS_tab
#check @Formalization.SkaModel.Glue.OneTabCls
#check @Formalization.SkaModel.Glue.oneTabCls_of_hinted
#check @Formalization.SkaModel.Glue.oneTabCls_of_noAx0
#print axioms Formalization.SkaModel.Glue.oneTabCls_of_hinted
#print axioms Formalization.SkaModel.Glue.oneStat_tab
