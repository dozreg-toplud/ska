import proofs.Total.RunFacts
import proofs.Total.NeedKeeps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (CACHE-AGREE) under (SCC-CONG-A)

**`runAgree : SccCongA → RunAgree`**: the statement `RunAgree` of `NeedKeeps.lean` is a theorem under the congruence
of `+compile-scc` at the bells it asks (`SccCongA`, itself the theorem `Drv.sccCongA`).

The proof is an induction over the list of the FIRST run, the second run fixed with what `compileAll_facts` says
of it, with the invariant `AgreeC c1 c'`: where the cache of the first run so far and the END cache of the second
both have a straight, it is one straight with one sure need.  At an SCC the first run compiles and the second
holds at its end: either the second run started with it (then the hypothesis on its start cache gives the entry
of the first run's end cache, which keeps what the compile made), or the second run made it (`MadeAt`), by a
compile of the same SCC (the hypothesis on shared bells) from a cache that agrees with the first run's at the
asked bells (`cacheAgree_ask`: the members have nothing in either, `Whole` and `SureDom`; an asked bell outside is
held by both, (ORDER) under both tables, and the invariant says the two entries are one; the shapes of
`rets.cache` at `Drv.retBells` are those of the two START caches, which no compile of the driver writes:
`Drv.compileScc_rets`, `MadeAt.rets`, and the two start caches have the same there by the premise), so
(SCC-CONG-A) gives the same straights and the same sure needs.

* `needB_congr`: the asks of a nomm under two `+mean-konst` that agree at the bells it calls;
* `AgreeC`, `cacheAgree_ask`, `runAgree_aux`;
* `compileAll_holds`: behind a run every member of an SCC of the list has a straight;
* `runAgree`, and `runAgree' : RunAgree` with `Drv.sccCongA`: no premise beside those of the statement `RunAgree`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **The asks of a nomm depend on `+mean-konst` only at the bells the nomm calls.** -/
theorem needB_congr {kon kon' : Bell → Option Bool} : ∀ (nm : Nomm), (∀ x ∈ callB nm, kon' x = kon x) →
    needB kon' nm = needB kon nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    simp only [callB, List.mem_append] at h
    simp only [needB]
    rw [ihp (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr hx))]
  | n0 a => intro _; rfl
  | n1 x => intro _; rfl
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none =>
      simp only [callB, List.mem_append] at h
      simp only [needB]
      rw [ihp (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr hx))]
    | some bk =>
      obtain ⟨b', k⟩ := bk
      simp only [callB, List.mem_cons, List.mem_append] at h
      simp only [needB]
      rw [ihp (fun x hx => h x (Or.inr (Or.inl hx))), ihq (fun x hx => h x (Or.inr (Or.inr hx)))]
  | n3 p ih => intro h; exact ih h
  | n4 p ih => intro h; exact ih h
  | n5 p q ihp ihq =>
    intro h
    simp only [callB, List.mem_append] at h
    simp only [needB]
    rw [ihp (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr hx))]
  | n6 p q r ihp ihq ihr =>
    intro h
    simp only [callB, List.mem_append] at h
    simp only [needB]
    rw [ihp (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr (Or.inl hx))),
      ihr (fun x hx => h x (Or.inr (Or.inr hx)))]
  | n7 p q ihp ihq =>
    intro h
    simp only [callB, List.mem_append] at h
    simp only [needB]
    rw [ihp (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr hx))]
  | n10 a v q ihv ihq =>
    intro h
    simp only [callB, List.mem_append] at h
    simp only [needB]
    rw [ihv (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr hx))]
  | n11s tag q body ih => intro h; exact ih h
  | n11d tag hh q body ihh ihq =>
    intro h
    simp only [callB, List.mem_append] at h
    simp only [needB]
    rw [ihh (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr hx))]
  | n12 p q ihp ihq =>
    intro h
    simp only [callB, List.mem_append] at h
    simp only [needB]
    rw [ihp (fun x hx => h x (Or.inl hx)), ihq (fun x hx => h x (Or.inr hx))]
  | mean p b' q body k ihp ihq =>
    intro h
    simp only [callB, List.mem_cons, List.mem_append] at h
    simp only [needB]
    rw [ihp (fun x hx => h x (Or.inr (Or.inl hx))), ihq (fun x hx => h x (Or.inr (Or.inr hx))),
      h b' (Or.inl rfl)]

/-- **Where both caches have a straight at a bell, it is one straight with one sure need.** -/
def AgreeC (c c' : Drv.Cache) : Prop :=
  ∀ k s, Drv.get c.nary k = some s → (Drv.get c'.nary k).isSome = true →
    Drv.get c'.nary k = some s ∧ Drv.get c'.sure k = Drv.get c.sure k

/-- A compile of an SCC whose members all have a straight hands the cache back. -/
theorem compileScc_hit {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true)
    (h : Drv.compileScc T fuel scc order c log = some r) : r.2.1 = c := by
  unfold Drv.compileScc at h
  rw [ite_eq_left hall] at h
  cases h
  rfl

/-- **The two caches of two compiles of one SCC agree at the asked bells**: `c1` of the first run, `ci'` of the
second, both without the SCC, both with (ORDER) of it under their tables, `ci'` held by the end cache `c'` of the
second run, `AgreeC c1 c'`, and the same shapes of `rets.cache` at `Drv.retBells`. -/
theorem cacheAgree_ask {T T' : Drv.Tab} {scc order : List Bell} {c1 ci' c' : Drv.Cache}
    (hhot : ∀ a, T.hot a = Option.none) (hhot' : ∀ a, T'.hot a = Option.none)
    (hT : Drv.TabAgree (Drv.sccBells T scc) T T') (hmem : ∀ b ∈ scc, b ∈ order)
    (hw1 : Drv.Whole c1 scc) (hmiss1 : (scc.all fun b => (Drv.get c1.nary b).isSome) = false) (hd1 : SureDom c1)
    (ho1 : OrderOK T scc order c1.nary)
    (hw' : Drv.Whole ci' scc) (hmiss' : (scc.all fun b => (Drv.get ci'.nary b).isSome) = false)
    (hd' : SureDom ci') (ho' : OrderOK T' scc order ci'.nary)
    (hpost : ∀ a s, Drv.get ci'.nary a = some s →
      Drv.get c'.nary a = some s ∧ Drv.get c'.sure a = Drv.get ci'.sure a)
    (hA : AgreeC c1 c') (hrets : ∀ b ∈ Drv.retBells T scc, Drv.get ci'.rets b = Drv.get c1.rets b) :
    Drv.CacheAgree (askBells T scc) (Drv.retBells T scc) c1 ci' := by
  obtain ⟨n1, s1⟩ := members_none hw1 hmiss1
  obtain ⟨n2, s2⟩ := members_none hw' hmiss'
  have key : ∀ b ∈ askBells T scc,
      Drv.get ci'.nary b = Drv.get c1.nary b ∧ Drv.get ci'.sure b = Drv.get c1.sure b := by
    intro b hb
    by_cases hbs : b ∈ scc
    · exact ⟨by rw [n1 b hbs, n2 b hbs], by rw [s1 hd1 b hbs, s2 hd' b hbs]⟩
    · unfold askBells at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact absurd hb hbs
      · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
        cases hi : T.inl a with
        | none => rw [hi] at hb; simp at hb
        | some nm =>
          rw [hi] at hb
          have hb0 : b ∈ needB (Drv.konS T) nm := hb
          obtain ⟨w1, hg1, -⟩ := ho1 a (hmem a ha) nm hi b hb0 (hhot b) hbs
          have hi' : T'.inl a = some nm := (hT.inl a (Drv.mem_sccBells_self ha)).trans hi
          have ek : needB (Drv.konS T') nm = needB (Drv.konS T) nm :=
            needB_congr nm (fun x hx =>
              congrArg (Option.map Option.isSome) (hT.konst x (Drv.mem_sccBells_call ha hi hx)))
          have hb' : b ∈ needB (Drv.konS T') nm := by rw [ek]; exact hb0
          obtain ⟨w2, hg2, -⟩ := ho' a (hmem a ha) nm hi' b hb' (hhot' b) hbs
          obtain ⟨p1, p2⟩ := hpost b w2 hg2
          obtain ⟨q1, q2⟩ := hA b w1 hg1 (by rw [p1]; rfl)
          have e : w2 = w1 := Option.some.inj (p1.symm.trans q1)
          exact ⟨by rw [hg1, hg2, e], p2.symm.trans q2⟩
  exact ⟨fun b hb => by unfold Drv.tabNeed; rw [(key b hb).1], fun b hb => (key b hb).2, hrets⟩

/-- **The induction of (CACHE-AGREE)** over the list of the first run, from any cache `c1` of it; the second run
is given by what `compileAll_facts` says of it (`hK'`, `hM'`). -/
theorem runAgree_aux (hA : SccCongA) {T T' : Drv.Tab} (ht : TabOK T) {fuel fuel' : Nat}
    (hhot : ∀ a, T.hot a = Option.none) (hhot' : ∀ a, T'.hot a = Option.none)
    {l' : List (List Bell × List Bell)} {c0' c' c : Drv.Cache} (hd0' : SureDom c0')
    (hK' : ∀ a s, Drv.get c0'.nary a = some s →
      Drv.get c'.nary a = some s ∧ Drv.get c'.sure a = Drv.get c0'.sure a)
    (hM' : ∀ x, Drv.get c0'.nary x = Option.none → (Drv.get c'.nary x).isSome = true →
      ∃ so ∈ l', x ∈ so.1 ∧ ∃ ci logi r, MadeAt T' fuel' c0' c' so ci logi r) :
    ∀ (l : List (List Bell × List Bell)) (c1 : Drv.Cache) (log1 log : List Drv.Ev),
      (∀ so ∈ l, Drv.SccCov T so) → Drv.ListPart l → (∀ so ∈ l, Drv.Whole c1 so.1) → Drv.ListStat T l c1 →
      SureDom c1 → Drv.compileAll T fuel l c1 log1 = some (c, log) →
      (∀ so ∈ l, Drv.TabAgree (Drv.sccBells T so.1) T T') →
      (∀ so ∈ l, ∀ so' ∈ l', (∃ a, a ∈ so.1 ∧ a ∈ so'.1) → so' = so) →
      (∀ so ∈ l, ∀ b ∈ so.1, ∀ s, Drv.get c0'.nary b = some s →
        Drv.get c.nary b = some s ∧ Drv.get c0'.sure b = Drv.get c.sure b) →
      (∀ so ∈ l, so ∈ l' → ∀ b ∈ Drv.retBells T so.1, Drv.get c0'.rets b = Drv.get c1.rets b) →
      AgreeC c1 c' → AgreeC c c'
  | [], c1, log1, log, _, _, _, _, _, h, _, _, _, _, hA1 => by
    simp only [Drv.compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hA1
  | (scc, order) :: l, c1, log1, log, hcov, hpart, hw, hls, hd1, h, hT, hsame, hnew, hR, hA1 => by
    simp only [Drv.compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c2, log2⟩, h1, h2⟩ := h
    have hc0 := hcov (scc, order) List.mem_cons_self
    have hord0 : ∀ b ∈ order, b ∈ scc := hc0.ord
    have hw0 : Drv.Whole c1 scc := hw (scc, order) List.mem_cons_self
    have hk1 := compileScc_keepS hord0 hw0 h1
    have hw2 : ∀ so ∈ l, Drv.Whole c2 so.1 := fun so hso =>
      compileScc_whole h1 (hw so (List.mem_cons_of_mem _ hso))
        (fun a ha ha' k hk => hpart so (List.mem_cons_of_mem _ hso) (scc, order) List.mem_cons_self a ha' ha k hk)
    have hpart2 : Drv.ListPart l := fun so hso so' hso' =>
      hpart so (List.mem_cons_of_mem _ hso) so' (List.mem_cons_of_mem _ hso')
    have hls2 := Drv.ListStat.tail ht hls h1
    have hd2 : SureDom c2 := compileScc_sureDom hord0 h1 hd1
    obtain ⟨tK, -, -⟩ := compileAll_facts ht l c2 log2 c log
      (fun so hso => (hcov so (List.mem_cons_of_mem _ hso)).ord) hpart2 hw2 hls2 h2
    refine runAgree_aux hA ht hhot hhot' hd0' hK' hM' l c2 log2 log
      (fun so hso => hcov so (List.mem_cons_of_mem _ hso)) hpart2 hw2 hls2 hd2 h2
      (fun so hso => hT so (List.mem_cons_of_mem _ hso)) (fun so hso => hsame so (List.mem_cons_of_mem _ hso))
      (fun so hso => hnew so (List.mem_cons_of_mem _ hso))
      (fun so hso hso' b hb => by
        have e2r : c2.rets = c1.rets := Drv.compileScc_rets h1
        rw [e2r]
        exact hR so (List.mem_cons_of_mem _ hso) hso' b hb) ?_
    intro k s hg hs
    cases hk : Drv.get c1.nary k with
    | some s0 =>
      obtain ⟨g1, g2⟩ := hk1 k s0 hk
      have e : s0 = s := Option.some.inj (g1.symm.trans hg)
      subst e
      obtain ⟨q1, q2⟩ := hA1 k s0 hk hs
      exact ⟨q1, q2.trans g2.symm⟩
    | none =>
      have hnot : (scc.all fun b => (Drv.get c1.nary b).isSome) = false := by
        apply all_false_of_not
        intro hall
        have e' : c2 = c1 := compileScc_hit hall h1
        rw [e', hk] at hg
        cases hg
      obtain ⟨f1, f2, f3⟩ := compileScc_fin hnot h1
      have hfk : Drv.get fin k = some s := by
        have hg' := hg
        rw [f1, get_append, hk] at hg'
        cases hf : Drv.get fin k with
        | none => rw [hf] at hg'; cases hg'
        | some v => rw [hf] at hg'; exact hg'
      have hks : k ∈ scc := f2 k s hfk
      obtain ⟨t1, t2⟩ := tK k s hg
      cases hk0 : Drv.get c0'.nary k with
      | some s' =>
        obtain ⟨n1, n2⟩ := hnew (scc, order) List.mem_cons_self k hks s' hk0
        have e : s' = s := Option.some.inj (n1.symm.trans t1)
        subst e
        obtain ⟨u1, u2⟩ := hK' k s' hk0
        exact ⟨u1, u2.trans (n2.trans t2)⟩
      | none =>
        obtain ⟨so', hso', hkso', ci', logi', r', hm⟩ := hM' k hk0 hs
        have e := hsame (scc, order) List.mem_cons_self so' hso' ⟨k, hks, hkso'⟩
        subst e
        have hCA : Drv.CacheAgree (askBells T scc) (Drv.retBells T scc) c1 ci' :=
          cacheAgree_ask hhot hhot' (hT (scc, order) List.mem_cons_self) hc0.mem hw0 hnot hd1 hls.order
            hm.whole hm.miss (hm.dom hd0') hm.ord hm.post hA1
            (fun b hb => by rw [hm.rets]; exact hR (scc, order) List.mem_cons_self hso' b hb)
        obtain ⟨e1, e2⟩ := hA T T' fuel fuel' scc order c1 ci' log1 logi' (fin, c2, log2) r'
          (hT (scc, order) List.mem_cons_self) hCA hord0 hnot h1 hm.run
        obtain ⟨m1, m2⟩ := hm.mem k hks
        exact ⟨by rw [m1, e1]; exact hfk, m2.trans (e2 k hks)⟩

/-- **Behind a run every member of an SCC of the list has a straight.** -/
theorem compileAll_holds {T : Drv.Tab} (ht : TabOK T) {fuel : Nat} :
    ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache) (log : List Drv.Ev) (c' : Drv.Cache) (log' : List Drv.Ev),
      (∀ so ∈ l, ∀ b ∈ so.2, b ∈ so.1) → Drv.ListPart l → (∀ so ∈ l, Drv.Whole c so.1) →
      Drv.ListStat T l c → Drv.compileAll T fuel l c log = some (c', log') →
      ∀ so ∈ l, ∀ b ∈ so.1, (Drv.get c'.nary b).isSome = true
  | [], _, _, _, _, _, _, _, _, _ => fun so hso => by cases hso
  | (scc, order) :: l, c, log, c', log', hord, hpart, hw, hls, h => by
    simp only [Drv.compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    have hw1 : ∀ so ∈ l, Drv.Whole c1 so.1 := fun so hso =>
      compileScc_whole h1 (hw so (List.mem_cons_of_mem _ hso))
        (fun a ha ha' k hk => hpart so (List.mem_cons_of_mem _ hso) (scc, order) List.mem_cons_self a ha' ha k hk)
    have hpart1 : Drv.ListPart l := fun so hso so' hso' =>
      hpart so (List.mem_cons_of_mem _ hso) so' (List.mem_cons_of_mem _ hso')
    have hls1 := Drv.ListStat.tail ht hls h1
    obtain ⟨tK, -, -⟩ := compileAll_facts ht l c1 log1 c' log'
      (fun so hso => hord so (List.mem_cons_of_mem _ hso)) hpart1 hw1 hls1 h2
    intro so hso b hb
    rcases List.mem_cons.mp hso with rfl | hso
    · have hb1 : (Drv.get c1.nary b).isSome = true := by
        by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
        · have e : c1 = c := compileScc_hit hall h1
          rw [e]
          exact List.all_eq_true.mp hall b hb
        · obtain ⟨f1, -, f3⟩ := compileScc_fin (all_false_of_not hall) h1
          obtain ⟨w, hwb⟩ := Option.isSome_iff_exists.mp (f3 b hb)
          rw [f1, get_append, hwb]
          rfl
      obtain ⟨w, hwb⟩ := Option.isSome_iff_exists.mp hb1
      rw [(tK b w hwb).1]
      rfl
    · exact compileAll_holds ht l c1 log1 c' log' (fun so hso => hord so (List.mem_cons_of_mem _ hso)) hpart1 hw1
        hls1 h2 so hso b hb

/-- **(CACHE-AGREE) under (SCC-CONG-A).** -/
theorem runAgree (hA : SccCongA) : RunAgree := by
  intro T T' fuel fuel' l l' c0 c c0' c' log log' hhot ht hls hcov hpart hw _ hd hhot' ht' hls' hcov' hpart' hw' _
    hd' hrun hrun' hT hsame hold hnew hR so hso hso' b hb
  obtain ⟨K', -, M'⟩ := compileAll_facts ht' l' c0' [] c' log' (fun so hso => (hcov' so hso).ord) hpart' hw' hls'
    hrun'
  have hA0 : AgreeC c0 c' := by
    intro k s hg _
    obtain ⟨a1, a2⟩ := hold k s hg
    obtain ⟨b1, b2⟩ := K' k s a1
    exact ⟨b1, b2.trans a2⟩
  have hAg := runAgree_aux hA ht hhot hhot' hd' K' M' l c0 [] log hcov hpart hw hls hd hrun hT hsame hnew
    hR hA0
  have h1 := compileAll_holds ht l c0 [] c log (fun so hso => (hcov so hso).ord) hpart hw hls hrun so hso b hb
  have h2 := compileAll_holds ht' l' c0' [] c' log' (fun so hso => (hcov' so hso).ord) hpart' hw' hls' hrun' so
    hso' b hb
  obtain ⟨w, hwb⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨g1, g2⟩ := hAg b w hwb h2
  exact ⟨g1.trans hwb.symm, g2⟩

/-- **(CACHE-AGREE), a theorem**: `Drv.sccCongA` (`proofs/Sound/Compile/FinSccCong.lean`) is (SCC-CONG-A). -/
theorem runAgree' : RunAgree := runAgree Drv.sccCongA

end Formalization.SkaModel.Total
