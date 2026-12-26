import proofs.Sound.Analysis.RunStep

/-!
# Normal capes: no cell of a cape knows nothing

`+axe-in-less-cape` of `+comp` reads a cell cape as "the axis exists", so the
proofs about the compilation assume of a bell's cape that it has no cell whose two
halves both know nothing (`[| |]`, or deeper cells of such).  `+con:ca` and
`+knit-fold:so` normalize such a cell to `|`.  `NormCape` is that condition.  `NormSock` is
`NormCape` of the cape of a sock (`%void` is normal).

The analysis keeps `[| |]` in its PRODUCTS: `+knit:so` conses without folding, so the product
of `[[0 2] [0 3]]` on an unknown subject is `[[| |] 0 0]`, and `+darn:so`, `+purr:so`,
`+double-int`, `+msg-anno` and the product of an autocons are not normal either.  What is
normal: the subject sock of an identity (`+fold-dark` at the lookup of a direct call,
`foldDark_norm`; `+msg-sock`, which conses by `+knit-fold:so`; the root sock `&+sub` of a
poke), the code requirement (`+app:ca` conses by `+knit-fold:so`), and what `+patch-prod`
makes of a normal product on a normal subject sock.

Here: these operations keep it: `+con:ca`, `+uni:ca`, `+lack:ca`, `+pat:ca`,
`+knit-fold:so`, `+hed:so`, `+tel:so`, `+pull:so`, `+app:ca` (whatever the mask),
`+msg-sock`, `+patch-prod`, and the code requirement of the datum `+run` writes
(`runDatum_norm`).  `+fold-dark` makes a normal sock (`foldDark_norm`) and returns a
well-formed normal sock as it is (`foldDark_of_norm`).
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **A normal cape**: no cell knows nothing (`[| |]` is normalized to `|`). -/
def NormCape : Cape → Prop
  | Cape.cell h t => (h.isNo && t.isNo) = false ∧ NormCape h ∧ NormCape t
  | _ => True

/-- A normal sock: its cape is normal. -/
def NormSock : Sock → Prop
  | Sock.void => True
  | Sock.mk c _ => NormCape c

theorem normCape_yes : NormCape Cape.yes := trivial
theorem normCape_no : NormCape Cape.no := trivial
theorem normSock_void : NormSock Sock.void := trivial
theorem normSock_dunno : NormSock Sock.dunno := trivial
theorem normSock_yes (d : Noun) : NormSock (Sock.mk Cape.yes d) := trivial

theorem NormCape.hed {h t : Cape} (n : NormCape (Cape.cell h t)) : NormCape h := n.2.1
theorem NormCape.tel {h t : Cape} (n : NormCape (Cape.cell h t)) : NormCape t := n.2.2

/-- A normal cape that knows nothing is `|`. -/
theorem NormCape.eq_no {c : Cape} (n : NormCape c) (h : c.isNo = true) : c = Cape.no := by
  cases c with
  | yes => simp [Cape.isNo] at h
  | no => rfl
  | cell a b =>
    have h1 : (a.isNo && b.isNo) = false := n.1
    simp only [Cape.isNo] at h
    rw [h] at h1; cases h1

/-! ## `+ca` -/

theorem normCape_con {h t : Cape} (hh : NormCape h) (ht : NormCape t) : NormCape (Ca.con h t) := by
  unfold Ca.con
  split
  · exact normCape_no
  · rename_i hn
    refine ⟨?_, hh, ht⟩
    cases e1 : h.isNo <;> cases e2 : t.isNo <;> simp
    exact hn ⟨hh.eq_no e1, ht.eq_no e2⟩

theorem normCape_hed {c : Cape} (h : NormCape c) : NormCape (Ca.hed c) := by
  cases c with
  | cell a b => exact h.hed
  | _ => exact h

theorem normCape_tel {c : Cape} (h : NormCape c) : NormCape (Ca.tel c) := by
  cases c with
  | cell a b => exact h.tel
  | _ => exact h

theorem normCape_uni : ∀ {a b : Cape}, NormCape a → NormCape b → NormCape (Ca.uni a b)
  | a, b, ha, hb => by
    unfold Ca.uni
    split
    · exact ha
    · split
      · exact normCape_yes
      · exact hb
      · exact normCape_yes
      · exact ha
      · exact normCape_con (normCape_uni ha.hed hb.hed) (normCape_uni ha.tel hb.tel)

theorem normCape_lack : ∀ {a b : Cape}, NormCape a → NormCape (Ca.lack a b)
  | a, b, ha => by
    unfold Ca.lack
    split
    · exact normCape_no
    · exact normCape_no
    · exact ha
    · split
      · exact normCape_no
      · exact normCape_con (normCape_lack (normCape_hed ha)) (normCape_lack (normCape_tel ha))

theorem normCape_patLoop (c : Cape) (hc : c ≠ Cape.no) (hn : NormCape c) :
    ∀ a, NormCape (Ca.patLoop c a) ∧ Ca.patLoop c a ≠ Cape.no := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
  rw [Ca.patLoop]
  split
  · exact ⟨hn, hc⟩
  · have ih' := ih (mas a) (mas_lt a (by omega))
    have hk : (Ca.patLoop c (mas a)).isNo = false := by
      cases e : (Ca.patLoop c (mas a)).isNo
      · rfl
      · exact absurd (ih'.1.eq_no e) ih'.2
    split
    · exact ⟨⟨by simp [hk], ih'.1, normCape_no⟩, by simp⟩
    · exact ⟨⟨by simp [hk], normCape_no, ih'.1⟩, by simp⟩

/-! ## `+so` -/

theorem normSock_knitFold {S1 S2 : Sock} (h1 : NormSock S1) (h2 : NormSock S2) :
    NormSock (So.knitFold S1 S2) := by
  cases S1 with
  | void => exact normSock_void
  | mk l d1 =>
  cases S2 with
  | void => exact normSock_void
  | mk r d2 =>
  simp only [So.knitFold]
  split
  · exact normSock_dunno
  · exact normCape_con h1 h2

theorem normSock_hed {S : Sock} (h : NormSock S) : NormSock (So.hed S) := by
  cases S with
  | void => exact normSock_void
  | mk c d =>
    cases c <;> cases d <;> first | exact normSock_dunno | exact normSock_yes _ | exact h.hed

theorem normSock_tel {S : Sock} (h : NormSock S) : NormSock (So.tel S) := by
  cases S with
  | void => exact normSock_void
  | mk c d =>
    cases c <;> cases d <;> first | exact normSock_dunno | exact normSock_yes _ | exact h.tel

theorem normSock_pullLoop : ∀ (axe : Nat) (c : Cape) (d : Noun), NormCape c → NormSock (So.pullLoop c d axe) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro c d hc
  rw [So.pullLoop.eq_def]
  split
  · exact hc
  · split
    · exact normSock_dunno
    · split
      · exact normSock_dunno
      · split
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _ hc.hed
          · exact ih _ (mas_lt axe (by omega)) _ _ hc.tel
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _ hc
          · exact ih _ (mas_lt axe (by omega)) _ _ hc

theorem normSock_pull {S s : Sock} {a : Nat} (h : NormSock S) (hp : So.pull S a = some s) : NormSock s := by
  unfold So.pull at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp; exact normSock_void
    · cases hp; exact normSock_pullLoop a _ _ h

/-- **`+app:ca` keeps a normal sock normal, whatever the mask.** -/
theorem normSock_app : ∀ (c : Cape) (s : Sock), NormSock s → NormSock (Ca.app c s)
  | c, s, h => by
    unfold Ca.app
    split
    · exact normSock_void
    · split
      · exact h
      · split
        · exact normSock_dunno
        · split
          · exact h
          · exact normSock_knitFold (normSock_app _ _ (normSock_hed h)) (normSock_app _ _ (normSock_tel h))
          · exact h

/-! ## `+msg-sock` and `+patch-prod` -/

theorem normSock_msgSock' : ∀ (k : Nat) (a b m : Sock), nsize a.data < k → NormSock a → NormSock b →
    msgSock a b = some m → NormSock m := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
  intro a b m hk ha hb hm
  unfold msgSock at hm
  split at hm
  · cases hm; exact ha
  · split at hm
    · cases hm; exact hb
    · cases hm; exact ha
    · rename_i ah aT ad1 ad2 bh bT bd1 bd2 _
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
      obtain ⟨h, hh, t, ht, rfl⟩ := hm
      simp only [Sock.data, nsize] at hk
      exact normSock_knitFold (ih (Sock.mk ah ad1) _ _ (by simp only [Sock.data]; omega) (normSock_hed ha) (normSock_hed hb) hh)
        (ih (Sock.mk aT ad2) _ _ (by simp only [Sock.data]; omega) (normSock_tel ha) (normSock_tel hb) ht)
    · cases hm
    · cases hm; exact normSock_dunno

/-- **`+msg-sock` keeps normal socks normal.** -/
theorem normSock_msgSock {a b m : Sock} (ha : NormSock a) (hb : NormSock b) (hm : msgSock a b = some m) :
    NormSock m :=
  normSock_msgSock' _ a b m (Nat.lt_succ_self _) ha hb hm

/-- **`+patch-prod` keeps normal socks normal**: it conses by `+knit-fold:so`. -/
theorem normSock_patchProd {new : Sock} (hn : NormSock new) :
    ∀ (σ : Noun) (S : Sock), NormSock S → NormSock (patchProd S σ new).sock := by
  intro σ
  induction σ with
  | atom a =>
    intro S hS
    by_cases ha : a = 0
    · subst ha; rw [patchProd_zero]; exact hS
    by_cases hv : S = Sock.void
    · subst hv; rw [patchProd]; simp only [ite_eq_right (by simp [ha] : ¬ A a = A 0), ite_true]; exact normSock_void
    rw [patchProd_atom new ha hv]
    cases hp : So.pull new a with
    | none => exact normSock_void
    | some s' => exact normSock_pull hn hp
  | cell h t ih1 ih2 =>
    intro S hS
    by_cases hv : S = Sock.void
    · subst hv; rw [patchProd]; simp; exact normSock_void
    rw [patchProd_cell new hv]
    exact normSock_knitFold (ih1 _ (normSock_hed hS)) (ih2 _ (normSock_tel hS))

theorem normSock_patchDatum {d : Datum} {s : Sock} (hd : NormSock d.prod) (hs : NormSock s) :
    NormSock (patchDatum d s).prod :=
  normSock_patchProd hs d.map d.prod hd

/-- **The datum `+run` writes**: its code requirement `app:ca want bus` is normal for a normal `bus`.  (Its
product is the merge of the products as they are, which keeps `[| |]`.) -/
theorem runDatum_norm {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    (hb : NormSock bus) {r : Datum × Bool × Bool} (hr : runDatum moved bus out gen' old = some r) :
    NormSock r.1.less := by
  unfold runDatum at hr
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
  obtain ⟨pmF, -, oldF, -, rfl⟩ := hr
  exact normSock_app _ _ hb

/-! ## `+fold-dark` -/

theorem foldDarkGo_no (d : Noun) : foldDarkGo Cape.no d = some (Cape.no, d) := by cases d <;> rfl

theorem foldDarkGo_yes (d : Noun) : foldDarkGo Cape.yes d = some (Cape.yes, d) := by cases d <;> rfl

/-- The walk of `+fold-dark` makes a normal cape. -/
theorem foldDarkGo_norm : ∀ (c : Cape) (d : Noun) (r : Cape × Noun), foldDarkGo c d = some r → NormCape r.1 := by
  intro c
  induction c with
  | no => intro d r e; rw [foldDarkGo_no] at e; cases e; trivial
  | yes => intro d r e; rw [foldDarkGo_yes] at e; cases e; trivial
  | cell ch ct ih1 ih2 =>
    intro d r e
    cases d with
    | atom k => simp [foldDarkGo] at e
    | cell dh dt =>
      simp only [foldDarkGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨l, hl, r', hr, rfl⟩ := e
      have nl := ih1 dh l hl
      have nr := ih2 dt r' hr
      split
      · trivial
      · rename_i hno
        have hk : (l.1.isNo && r'.1.isNo) = false := by
          cases e1 : l.1.isNo <;> cases e2 : r'.1.isNo <;> simp
          exact hno ⟨nl.eq_no e1, nr.eq_no e2⟩
        split
        · rename_i heq
          rw [← heq.1, ← heq.2]; exact ⟨hk, nl, nr⟩
        · exact ⟨hk, nl, nr⟩

/-- **`+fold-dark` makes a normal sock**: the subject sock of an identity has no `[| |]`. -/
theorem foldDark_norm {S S' : Sock} (e : foldDark S = some S') : NormSock S' := by
  cases S with
  | void => cases e; exact normSock_void
  | mk c d =>
    simp only [foldDark, Option.map_eq_some_iff] at e
    obtain ⟨r, hr, rfl⟩ := e
    exact foldDarkGo_norm c d r hr

theorem foldDarkGo_of_norm : ∀ (c : Cape) (d : Noun), NormCape c → WellFormed (Sock.mk c d) →
    foldDarkGo c d = some (c, d) := by
  intro c
  induction c with
  | no => intro d _ _; exact foldDarkGo_no d
  | yes => intro d _ _; exact foldDarkGo_yes d
  | cell ch ct ih1 ih2 =>
    intro d hn hw
    cases d with
    | atom k => exact absurd rfl (hw [] ch ct k)
    | cell dh dt =>
      have hno : ¬ (ch = Cape.no ∧ ct = Cape.no) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hn.1 (by simp [Cape.isNo])
      simp only [foldDarkGo, ih1 dh hn.hed (wf_hed hw), ih2 dt hn.tel (wf_tel hw), Option.bind_some,
        Option.map_some, ite_eq_right hno, and_self, ite_true]

/-- **`+fold-dark` returns a well-formed normal sock as it is**: an identity looked up again is the same
identity. -/
theorem foldDark_of_norm {S : Sock} (hn : NormSock S) (hw : WellFormed S) : foldDark S = some S := by
  cases S with
  | void => rfl
  | mk c d => simp only [foldDark, foldDarkGo_of_norm c d hn hw, Option.map_some]

/-- `+fold-dark` twice is `+fold-dark` once. -/
theorem foldDark_idem {S S' : Sock} (hw : WellFormed S) (e : foldDark S = some S') : foldDark S' = some S' :=
  foldDark_of_norm (foldDark_norm e) (wf_foldDark hw e)

end SkaModel
end Formalization
