import proofs.Sound.Analysis.PassEntryKnow
import proofs.Sound.Analysis.FolRel
import proofs.Sound.Analysis.ProvFacts

/-!
# Tidy subject socks, loosely tidy products, normal maps: an invariant of the graph

The measure of `PassEntryKnow.lean` needs of an entry `Tidy bus` (data `0`
under every `|`, a cell of data under every cell of the cape, no `[| |]`) and
`PiNorm` of its old map (no `[~ ~]`).

Two predicates on socks are carried.  `Tidy` holds of the subject sock of an
identity and of a code requirement (`less-code`): an identity goes through
`+fold-dark` and a code requirement through `+app:ca`, and neither leaves a
`[| |]`.  `TidyLoose` is `Tidy` without the clause "no `[| |]`".  It holds of
a product and of the subject sock at a place inside a formula: the cons of two
unknown nouns has the product `[[| |] 0 0]`, which is loosely tidy and not
tidy.

## 1. Why the hypothesis holds on the real compiler (an argument by reading, not a theorem here)

The analysis takes socks from outside only at the root `&+sub` of a `%full`
poke (tidy) and from the memo of earlier pokes (`memo.lon`, written only by
`+ska-poke` from `+memo-final-entry` of the graph: the subject `+app:ca indi
more` and the product of an entry).  The other pokes that `+poke` accepts do
not reach a subject sock: `%fast` templates are clammed by `+validate-ovum`
(which keeps data under `|` and `[| |]`), but `+register-template` normalizes
each (`|` to `|+~`, `[& &]` to `&`, a cell cape over an atom crashes the poke),
and templates only feed `+cole-match` and `+register-fast` (a `%fast` hint's
template), never an identity; `%dire` (bell by `+validate-bell`, data
unchecked, cape `[| |]` accepted) writes only the compile caches; `%jets ~`
only the rings.  Inside the analysis every sock comes from `&+d`, `|+~`,
`%void`, `+pull:so`, `+knit:so`, `+knit-fold:so`, `+darn:so`, `+double-int`,
`+msg-anno`, `+patch-prod`, `+msg-sock` (`%he`), `+fold-dark` (the identity of
a call) and `+app:ca` (`less-code`, the memo key).  All of them keep
`TidyLoose`.  `+pull:so`, `+knit-fold:so`, `+msg-sock` and `+app:ca` keep
`Tidy` too, and `+fold-dark` makes a tidy sock of a loosely tidy one
(`foldDark_tidy`).  `+knit:so` and `+darn:so` do not keep `Tidy`: the cons of
`[| 0]` with `[| 0]` is `[[| |] 0 0]`, and `+darn:so` of `[| 0]` at the axis
`2` with `[| 0]` is the same sock.

## 2. What this file proves

Every one of those operations keeps `TidyLoose` and `PiNorm` (`AnnoTP` for a
sock with its map); so does one level of `fol-loop` with a table whose answers
at loosely tidy subject socks have loosely tidy products (`folStep_tp`), hence
every run (`folR_tp`, `folTopR_tp`, from `[bus 1]`), and the datum `+run`
writes where it returns (`runDatum_tp`: its `less-code` is tidy).  `GStepT` is
`GStepR` with the side conditions on tidiness (the subject of a new identity,
the table of a run, the hit of the memo), and every write keeps `GraphTP`
(`GStepT.tp`): every identity's subject sock and `less-code` is tidy, its
product loosely tidy and its map `PiNorm`.  So on a graph built by `GStepT`
writes the tidiness that the measure asks for is there.
That the writes of the state-passing analysis (`Analysis.lean`) keep these facts is the
subject of `PassTidyWrites.lean`.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## Socks -/

theorem tidy_void : Tidy Sock.void := trivial

theorem tidy_yes (d : Noun) : Tidy (Sock.mk Cape.yes d) := trivial

theorem tidyC_of_not {c : Cape} (h1 : ¬ c = Cape.no) (h2 : ∀ x y, c = Cape.cell x y → False)
    (d : Noun) : TidyC c d := by
  cases c with
  | no => exact absurd rfl h1
  | yes => trivial
  | cell x y => exact (h2 x y rfl).elim

theorem tidy_pullLoop : ∀ (axe : Nat) (c : Cape) (d : Noun), TidyC c d → Tidy (So.pullLoop c d axe) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro c d hc
  rw [So.pullLoop.eq_def]
  split
  · exact hc
  · split
    · exact tidy_dunno
    · split
      · exact tidy_dunno
      · split
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _ hc.2.1
          · exact ih _ (mas_lt axe (by omega)) _ _ hc.2.2
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _ (tidyC_of_not (by assumption) (by assumption) _)
          · exact ih _ (mas_lt axe (by omega)) _ _ (tidyC_of_not (by assumption) (by assumption) _)

/-- **`+pull:so` keeps a tidy sock tidy.** -/
theorem tidy_pull {S s : Sock} {a : Nat} (h : Tidy S) (hp : So.pull S a = some s) : Tidy s := by
  unfold So.pull at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp; exact tidy_void
    · cases hp; exact tidy_pullLoop a _ _ h

theorem tidyLooseC_of_not {c : Cape} (h1 : ¬ c = Cape.no) (h2 : ∀ x y, c = Cape.cell x y → False)
    (d : Noun) : TidyLooseC c d := by
  cases c with
  | no => exact absurd rfl h1
  | yes => trivial
  | cell x y => exact (h2 x y rfl).elim

theorem tidyLoose_pullLoop : ∀ (axe : Nat) (c : Cape) (d : Noun), TidyLooseC c d →
    TidyLoose (So.pullLoop c d axe) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro c d hc
  rw [So.pullLoop.eq_def]
  split
  · exact hc
  · split
    · exact tidyLoose_dunno
    · split
      · exact tidyLoose_dunno
      · split
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _ hc.1
          · exact ih _ (mas_lt axe (by omega)) _ _ hc.2
        · split
          · exact ih _ (mas_lt axe (by omega)) _ _ (tidyLooseC_of_not (by assumption) (by assumption) _)
          · exact ih _ (mas_lt axe (by omega)) _ _ (tidyLooseC_of_not (by assumption) (by assumption) _)

/-- **`+pull:so` keeps a loosely tidy sock loosely tidy**: the part of
`[[| |] 0 0]` at the axis `2` is `[| 0]`. -/
theorem tidyLoose_pull {S s : Sock} {a : Nat} (h : TidyLoose S) (hp : So.pull S a = some s) : TidyLoose s := by
  unfold So.pull at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp; exact tidyLoose_void
    · cases hp; exact tidyLoose_pullLoop a _ _ h

theorem tidyLoose_darnUp : ∀ (acc : List (Nat × Sock)) (two : Sock), TidyLoose two →
    (∀ p ∈ acc, TidyLoose p.2) → TidyLoose (So.darnUp two acc)
  | [], two, h, _ => h
  | (n, s) :: acc, two, h, ha => by
    have hs : TidyLoose s := ha (n, s) (by simp)
    have ht : ∀ p ∈ acc, TidyLoose p.2 := fun p hp => ha p (by simp [hp])
    rw [darnUp_eq]
    split
    · exact tidyLoose_darnUp _ _ (tidyLoose_knit h hs) ht
    · exact tidyLoose_darnUp _ _ (tidyLoose_knit hs h) ht

theorem tidyLoose_darnDown : ∀ (ax : Nat) (one two : Sock) (acc : List (Nat × Sock)) (s : Sock),
    TidyLoose one → TidyLoose two → (∀ p ∈ acc, TidyLoose p.2) →
    So.darnDown one ax two acc = some s → TidyLoose s := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro one two acc s h1 h2 ha hd
  rw [So.darnDown] at hd
  split at hd
  · cases hd; exact tidyLoose_darnUp acc two h2 ha
  · split at hd
    · cases hd
    · split at hd
      · exact ih (mas ax) (mas_lt ax (by omega)) _ _ _ _ (tidyLoose_hed h1) h2
          (fun p hp => by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact tidyLoose_tel h1
            · exact ha p hp) hd
      · exact ih (mas ax) (mas_lt ax (by omega)) _ _ _ _ (tidyLoose_tel h1) h2
          (fun p hp => by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact tidyLoose_hed h1
            · exact ha p hp) hd

/-- **`+darn:so` keeps loosely tidy socks loosely tidy.**  It does not keep
tidy socks tidy: it conses the path with `+knit:so`, so the edit of `[| 0]` at
the axis `2` with `[| 0]` is `[[| |] 0 0]`. -/
theorem tidyLoose_darn {one two s : Sock} {ax : Nat} (h1 : TidyLoose one) (h2 : TidyLoose two)
    (hd : So.darn one ax two = some s) : TidyLoose s := by
  unfold So.darn at hd
  split at hd
  · cases hd; exact h2
  · split at hd
    · cases hd; exact tidyLoose_void
    · exact tidyLoose_darnDown ax one two [] s h1 h2 (by simp) hd

theorem tidy_msgSock' : ∀ (k : Nat) (a b m : Sock), nsize a.data < k → Tidy a → Tidy b →
    msgSock a b = some m → Tidy m := by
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
      exact tidy_knitFold (ih (Sock.mk ah ad1) _ _ (by simp only [Sock.data]; omega) (tidy_hed ha) (tidy_hed hb) hh)
        (ih (Sock.mk aT ad2) _ _ (by simp only [Sock.data]; omega) (tidy_tel ha) (tidy_tel hb) ht)
    · cases hm
    · cases hm; exact tidy_dunno

/-- **`+msg-sock` (the `%he` generalization) keeps tidy socks tidy.** -/
theorem tidy_msgSock {a b m : Sock} (ha : Tidy a) (hb : Tidy b) (hm : msgSock a b = some m) : Tidy m :=
  tidy_msgSock' _ a b m (Nat.lt_succ_self _) ha hb hm

/-! ## Maps -/

theorem piNorm_atom (k : Nat) : PiNorm (A k) := trivial

theorem piNorm_cons {x y : Noun} (hx : PiNorm x) (hy : PiNorm y) : PiNorm (Pi.cons x y) := by
  unfold Pi.cons; split
  · trivial
  · rename_i h; exact ⟨h, hx, hy⟩

theorem piNorm_slot : ∀ (ax : Nat) (pin : Noun), PiNorm pin → PiNorm (Pi.slot pin ax) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro pin hp
  rw [Pi.slot.eq_def]
  split
  · exact hp
  · split
    · trivial
    · trivial
    · split
      · trivial
      · split
        · exact ih _ (mas_lt ax (by omega)) _ hp.2.1
        · exact ih _ (mas_lt ax (by omega)) _ hp.2.2

theorem piNorm_composeLoop {b : Noun} (hb : PiNorm b) : ∀ a, PiNorm (Pi.composeLoop b a)
  | Noun.atom 0 => by simp only [Pi.composeLoop]; trivial
  | Noun.atom (k + 1) => by simp only [Pi.composeLoop]; exact piNorm_slot _ _ hb
  | Noun.cell h t => by
    simp only [Pi.composeLoop]; exact piNorm_cons (piNorm_composeLoop hb h) (piNorm_composeLoop hb t)

/-- **`+compose:pi`** is normal when the provenance of the subject is. -/
theorem piNorm_compose {b : Noun} (hb : PiNorm b) (a : Noun) : PiNorm (Pi.compose a b) := by
  unfold Pi.compose; split
  · trivial
  · exact piNorm_composeLoop hb a

theorem piNorm_editUp : ∀ (tack : List (Nat × Noun)) (don : Noun), PiNorm don →
    (∀ p ∈ tack, PiNorm p.2) → PiNorm (Pi.editUp don tack)
  | [], don, h, _ => h
  | (n, s) :: tack, don, h, ha => by
    have hs : PiNorm s := ha (n, s) (by simp)
    have ht : ∀ p ∈ tack, PiNorm p.2 := fun p hp => ha p (by simp [hp])
    rw [editUp_eq]
    split
    · exact piNorm_editUp _ _ (piNorm_cons h hs) ht
    · exact piNorm_editUp _ _ (piNorm_cons hs h) ht

theorem piNorm_editDown : ∀ (ax : Nat) (rec don : Noun) (tack : List (Nat × Noun)),
    PiNorm rec → PiNorm don → (∀ p ∈ tack, PiNorm p.2) → PiNorm (Pi.editDown rec ax don tack) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro rec don tack h1 h2 ha
  rw [Pi.editDown]
  split
  · exact piNorm_editUp tack don h2 ha
  · split
    · trivial
    · split
      · exact ih (mas ax) (mas_lt ax (by omega)) _ _ _ (piNorm_hed h1) h2
          (fun p hp => by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact piNorm_tel h1
            · exact ha p hp)
      · exact ih (mas ax) (mas_lt ax (by omega)) _ _ _ (piNorm_tel h1) h2
          (fun p hp => by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact piNorm_hed h1
            · exact ha p hp)

/-- **`+edit:pi`** keeps normal maps normal. -/
theorem piNorm_edit {rec don : Noun} {ax : Nat} (h1 : PiNorm rec) (h2 : PiNorm don) :
    PiNorm (Pi.edit rec ax don) := by
  unfold Pi.edit
  split
  · exact h2
  · split
    · trivial
    · exact piNorm_editDown ax rec don [] h1 h2 (by simp)

/-! ## Sock-annotated nouns -/

/-- A loosely tidy sock with a normal map.  The sock of a product or of a
subject inside a formula is only loosely tidy: a cons of two unknown nouns
gives `[[| |] 0 0]`, which `+fold-dark` folds to `[| 0]` where the sock
becomes an identity. -/
def AnnoTP (a : Anno) : Prop := TidyLoose a.sock ∧ PiNorm a.src

theorem annoTP_dunno : AnnoTP Anno.dunno := ⟨tidyLoose_dunno, trivial⟩

/-- The product of a crash, `[%void 0]`, is loosely tidy with a normal map. -/
theorem annoTP_void : AnnoTP ⟨Sock.void, A 0⟩ := ⟨tidyLoose_void, trivial⟩

/-- The sock `[[| |] 0 0]` with no provenance, which a join gives where a side
knows only cells. -/
theorem annoTP_darkCell : AnnoTP ⟨Sock.darkCell, A 0⟩ := ⟨tidyLoose_darkCell, trivial⟩

theorem annoTP_hed {s : Sock} {r : Noun} (h : AnnoTP ⟨s, r⟩) : AnnoTP ⟨So.hed s, Pi.hed r⟩ :=
  ⟨tidyLoose_hed h.1, piNorm_hed h.2⟩

theorem annoTP_tel {s : Sock} {r : Noun} (h : AnnoTP ⟨s, r⟩) : AnnoTP ⟨So.tel s, Pi.tel r⟩ :=
  ⟨tidyLoose_tel h.1, piNorm_tel h.2⟩

/-- The cons of a formula: `+knit:so` on the socks, `+cons:pi` on the maps. -/
theorem annoTP_knit {h t : Anno} (hh : AnnoTP h) (ht : AnnoTP t) :
    AnnoTP ⟨So.knit h.sock t.sock, Pi.cons h.src t.src⟩ :=
  ⟨tidyLoose_knit hh.1 ht.1, piNorm_cons hh.2 ht.2⟩

/-- The cons of `+patch-prod`: `+knit-fold:so` on the socks. -/
theorem annoTP_fold {h t : Anno} (hh : AnnoTP h) (ht : AnnoTP t) : AnnoTP (foldAnno h t) :=
  ⟨tidyLoose_knitFold hh.1 ht.1, piNorm_cons hh.2 ht.2⟩

/-- The cons of a join, sure of the cell or not. -/
theorem annoTP_joinKnit (sure : Bool) {h t : Anno} (hh : AnnoTP h) (ht : AnnoTP t) :
    AnnoTP ⟨joinKnit sure h.sock t.sock, Pi.cons h.src t.src⟩ :=
  ⟨tidyLoose_joinKnit sure hh.1 ht.1, piNorm_cons hh.2 ht.2⟩

theorem annoTP_joinDark (sure : Bool) : AnnoTP (joinDark sure) := by
  unfold joinDark; split
  · exact annoTP_darkCell
  · exact annoTP_dunno

theorem annoTP_doubleInt' : ∀ (k : Nat) (a b : Anno), Sock.msr a.sock + Sock.msr b.sock < k →
    AnnoTP a → AnnoTP b → AnnoTP (doubleInt a b) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
  intro a b hk ha hb
  by_cases hab : a = b
  · subst hab; rw [doubleInt_self]; exact ha
  obtain ⟨sa, ra⟩ := a
  obtain ⟨sb, rb⟩ := b
  cases sa with
  | void => rw [doubleInt_void_left rfl hab]; exact hb
  | mk ca da =>
  cases sb with
  | void => rw [doubleInt_void_right rfl (by simp) hab]; exact ha
  | mk cb db =>
    apply doubleInt_cases AnnoTP hab annoTP_dunno (fun _ => annoTP_darkCell)
    intro hno
    simp only [not_or] at hno
    have h1 : Sock.msr (So.hed (Sock.mk ca da)) + Sock.msr (So.hed (Sock.mk cb db)) < k := by
      have := msr_hed_lt hno.1 da; have := msr_hed_lt hno.2 db; simp only at hk; omega
    have h2 : Sock.msr (So.tel (Sock.mk ca da)) + Sock.msr (So.tel (Sock.mk cb db)) < k := by
      have := msr_tel_lt hno.1 da; have := msr_tel_lt hno.2 db; simp only at hk; omega
    exact annoTP_joinKnit _ (ih _ _ h1 (annoTP_hed ha) (annoTP_hed hb)) (ih _ _ h2 (annoTP_tel ha) (annoTP_tel hb))

/-- **`+double-int`** keeps loosely tidy socks and normal maps. -/
theorem annoTP_doubleInt {a b : Anno} (ha : AnnoTP a) (hb : AnnoTP b) : AnnoTP (doubleInt a b) :=
  annoTP_doubleInt' _ a b (Nat.lt_succ_self _) ha hb

/-- **`+msg-anno`** keeps loosely tidy socks and normal maps. -/
theorem annoTP_msgAnno (a b : Anno) (ha : AnnoTP a) (hb : AnnoTP b) : AnnoTP (msgAnno a b) := by
  fun_induction msgAnno a b with
  | case1 => exact ha
  | case2 => exact hb
  | case3 => exact ha
  | case4 => exact annoTP_joinDark _
  | case5 =>
    rename_i ih1 ih2
    exact annoTP_joinKnit _ (ih1 (annoTP_hed ha) (annoTP_hed hb)) (ih2 (annoTP_tel ha) (annoTP_tel hb))
  | case6 => exact annoTP_dunno

theorem annoTP_mergeProd (moved : Bool) {a b : Anno} (ha : AnnoTP a) (hb : AnnoTP b) :
    AnnoTP (mergeProd moved a b) := by
  unfold mergeProd
  split
  · exact annoTP_msgAnno a b ha hb
  · exact annoTP_doubleInt ha hb

theorem patchProd_void' (σ : Noun) (new : Sock) : patchProd Sock.void σ new = ⟨Sock.void, σ⟩ := by
  rw [patchProd.eq_def]; simp

/-- **`+patch-prod`** keeps a loosely tidy product with a normal map, for a
loosely tidy subject sock.  The subject sock may be the sock of a call site as
it is (the `%rec` branch of the `resolve` loop patches with it), which is only
loosely tidy. -/
theorem annoTP_patchProd {new : Sock} (hn : TidyLoose new) :
    ∀ (σ : Noun) (S : Sock), AnnoTP ⟨S, σ⟩ → AnnoTP (patchProd S σ new) := by
  intro σ
  induction σ with
  | atom a =>
    intro S hS
    by_cases ha : a = 0
    · subst ha; rw [patchProd_zero]; exact hS
    by_cases hv : S = Sock.void
    · subst hv; rw [patchProd_void']; exact hS
    rw [patchProd_atom new ha hv]
    refine ⟨?_, trivial⟩
    cases hp : So.pull new a with
    | none => exact tidyLoose_void
    | some s' => exact tidyLoose_pull hn hp
  | cell h t ih1 ih2 =>
    intro S hS
    by_cases hv : S = Sock.void
    · subst hv; rw [patchProd_void']; exact hS
    rw [patchProd_cell new hv]
    exact annoTP_fold (ih1 _ ⟨tidyLoose_hed hS.1, hS.2.2.1⟩) (ih2 _ ⟨tidyLoose_tel hS.1, hS.2.2.2⟩)

theorem annoTP_patchDatum {d : Datum} {s : Sock} (hd : AnnoTP ⟨d.prod, d.map⟩) (hs : TidyLoose s) :
    AnnoTP ⟨(patchDatum d s).prod, (patchDatum d s).map⟩ :=
  annoTP_patchProd hs d.map d.prod hd

theorem annoTP_consProd {l r : FolOut} (hl : AnnoTP l.prod) (hr : AnnoTP r.prod) :
    AnnoTP (consProd l r).1 := by
  unfold consProd; split
  · exact ⟨trivial, trivial⟩
  · exact annoTP_knit hl hr

/-! ## `fol-loop` -/

/-- The table's answers at loosely tidy subject socks have loosely tidy
products.  The table is asked at the sock of the call site as it is, which may
hold `[| |]`. -/
def TabTP (tab : Tab) : Prop := ∀ s f a, TidyLoose s → tab s f = some a → TidyLoose a.prod

/-- A recursion that keeps a loosely tidy subject's product loosely tidy and
its map normal. -/
def GoTP (go : FolGo) : Prop :=
  ∀ fol sub mk bc df gen out gen', AnnoTP sub → go fol sub mk bc df gen = some (out, gen') → AnnoTP out.prod

theorem callStep_tp {tab : Tab} {go : FolGo} (htab : TabTP tab) (IH : GoTP go)
    {mk : Option Noun} {bc df : Bool} {s f out : FolOut} {gen gen' : Gen}
    (hs : AnnoTP s.prod) (h : callStep tab go mk bc df s f gen = some (out, gen')) : AnnoTP out.prod := by
  unfold callStep at h
  by_cases hv : s.prod.sock = Sock.void ∨ f.prod.sock = Sock.void
  · rw [ite_eq_left hv] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, trivial⟩
  rw [ite_eq_right hv] at h
  have dflt : ∀ (o : FolOut) (g : Gen), some (o, g) = some (out, gen') → o.prod = Anno.dunno →
      AnnoTP out.prod := by
    intro o g e hp
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hp]; exact annoTP_dunno
  cases hf : f.prod.sock with
  | void => exact absurd (Or.inr hf) hv
  | mk c d =>
  rw [hf] at h
  cases c with
  | no => exact dflt _ _ h rfl
  | cell _ _ => exact dflt _ _ h rfl
  | yes =>
  cases d with
  | atom _ => exact dflt _ _ h rfl
  | cell fa fb =>
  cases bc with
  | true => exact dflt _ _ h rfl
  | false =>
  simp only at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨i, hi, rfl, rfl⟩ := h
    have w := IH _ _ _ _ _ _ _ _ hs hi
    exact w
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨dd, hd, h⟩ := h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨htab _ _ _ hs.1 hd, piNorm_compose hs.2 _⟩

/-- What is known of a value is loosely tidy, where what is known of the subject is. -/
theorem evSockOf_tidy {k : Sock} (hk : TidyLoose k) :
    ∀ (v : EvVal) (s : Sock), evSockOf k v = some s → TidyLoose s := by
  intro v
  induction v with
  | konst n => intro s h; cases h; exact tidy_yes n
  | rest a => intro s h; exact tidyLoose_pull hk h
  | pair x y ihx ihy =>
    intro s h
    simp only [evSockOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s1, h1, s2, h2, rfl⟩ := h
    exact tidyLoose_knit (ihx _ h1) (ihy _ h2)

theorem foldStep_tp {tab : Tab} {go : FolGo} (htab : TabTP tab) (IH : GoTP go)
    {mk : Option Noun} {bc df : Bool} {s f out : FolOut} {gen gen' : Gen}
    (hs : AnnoTP s.prod) (h : foldStep tab go mk bc df s f gen = some (out, gen')) : AnnoTP out.prod := by
  rcases foldStep_cases h with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ok, _, rfl⟩ | h
  · exact ⟨trivial, trivial⟩
  · exact ⟨evSockOf_tidy hs.1 _ _ ok.2.2.1, piNorm_compose hs.2 _⟩
  · exact callStep_tp htab IH hs h

/-- **One level of `fol-loop` keeps `GoTP`.** -/
theorem folStep_tp {tab : Tab} {go : FolGo} (htab : TabTP tab) (IH : GoTP go) :
    GoTP (folStep tab go) := by
  intro fol sub mk bc df gen out gen' hsub h
  cases hs : shape fol with
  | cons a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨l, g1⟩, h1, ⟨r, g2⟩, h2, rfl, rfl⟩ := h
    exact annoTP_consProd (IH _ _ _ _ _ _ _ _ hsub h1) (IH _ _ _ _ _ _ _ _ hsub h2)
  | op0 p =>
    simp only [folStep, hs, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨pr, hpr, rfl, rfl⟩ := h
    split at hpr
    · cases hpr; exact annoTP_void
    · split at hpr
      · cases hpr; exact hsub
      · simp only [Option.map_eq_some_iff] at hpr
        obtain ⟨s', hs', rfl⟩ := hpr
        exact ⟨tidyLoose_pull hsub.1 hs', piNorm_slot _ _ hsub.2⟩
  | op1 p =>
    simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, trivial⟩
  | op2 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, g1⟩, h1, ⟨f1, g2⟩, h2, h3⟩ := h
    exact foldStep_tp htab IH (IH _ _ _ _ _ _ _ _ hsub h1) h3
  | op3 a b =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, rfl, rfl⟩ := h
    exact annoTP_dunno
  | op4 a b =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, rfl, rfl⟩ := h
    exact annoTP_dunno
  | op5 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, rfl, rfl⟩ := h
    exact annoTP_dunno
  | op6 a b q r =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, ⟨r1, g3⟩, h3, rfl, rfl⟩ := h
    exact annoTP_doubleInt (IH _ _ _ _ _ _ _ _ hsub h2) (IH _ _ _ _ _ _ _ _ hsub h3)
  | op7 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, rfl, rfl⟩ := h
    have w := IH _ _ _ _ _ _ _ _ (IH _ _ _ _ _ _ _ _ hsub h1) h2
    exact w
  | op8 a b q =>
    simp only [folStep, hs] at h
    exact IH _ _ _ _ _ _ _ _ hsub h
  | op9 p a b =>
    simp only [folStep, hs] at h
    exact IH _ _ _ _ _ _ _ _ hsub h
  | op10 ax don r1 r2 =>
    simp only [folStep, hs] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact annoTP_void
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨dn, g1⟩, h1, ⟨rc, g2⟩, h2, s', hd, rfl, rfl⟩ := h
      have w1 := IH _ _ _ _ _ _ _ _ hsub h1
      have w2 := IH _ _ _ _ _ _ _ _ hsub h2
      exact ⟨tidyLoose_darn w2.1 w1.1 hd, piNorm_edit w2.2 w1.2⟩
  | op11s p a b =>
    simp only [folStep, hs] at h
    split at h
    · exact IH _ _ _ _ _ _ _ _ hsub h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨q1, g1⟩, h1, rfl, rfl⟩ := h
      have w := IH _ _ _ _ _ _ _ _ hsub h1
      exact w
  | op11d tag h1 h2 f =>
    simp only [folStep, hs, Option.bind_eq_some_iff] at h
    obtain ⟨⟨hh, g1⟩, e1, h⟩ := h
    split at h
    · exact IH _ _ _ _ _ _ _ _ hsub h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨arm, harm, ⟨fr, g3⟩, h3, rfl, rfl⟩ := h
      have w := IH _ _ _ _ _ _ _ _ hsub h3
      exact w
  | op11c x y h1 h2 f =>
    simp only [folStep, hs] at h
    exact IH _ _ _ _ _ _ _ _ hsub h
  | op12 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, rfl, rfl⟩ := h
    exact annoTP_dunno
  | other =>
    simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact annoTP_void

/-- **A run with answers in `P`** keeps a loosely tidy subject's product
loosely tidy and its map normal, when the answers of `P` at loosely tidy
subject socks have loosely tidy products. -/
theorem folR_tp {P : Sock → Noun → TabEntry → Prop} (hP : ∀ tab, TabIn P tab → TabTP tab) :
    ∀ (n : Nat) {fol : Noun} {sub : Anno} {mk : Option Noun} {bc df : Bool} {gen gen' : Gen}
      {out : FolOut}, AnnoTP sub → FolR P n fol sub mk bc df gen out gen' → AnnoTP out.prod
  | 0, _, _, _, _, _, _, _, _, _, h => h.elim
  | n + 1, _, _, _, _, _, _, _, _, hs, h => by
    obtain ⟨tab, go, g', ht, hgo, h, _⟩ := h
    exact folStep_tp (hP tab ht) (fun _ _ _ _ _ _ _ _ hs' hg => folR_tp hP n hs' (hgo _ _ _ _ _ _ _ _ hg))
      _ _ _ _ _ _ _ _ hs h

/-- **The run of an entry** from a tidy `bus`: the first map is `1`. -/
theorem folTopR_tp {P : Sock → Noun → TabEntry → Prop} (hP : ∀ tab, TabIn P tab → TabTP tab)
    {n : Nat} {bus : Sock} {fol : Noun} {out : FolOut} {gen' : Gen} (hb : Tidy bus)
    (h : FolTopR P n bus fol out gen') : AnnoTP out.prod :=
  folR_tp hP n (sub := ⟨bus, A 1⟩) ⟨tidy_loose hb, trivial⟩ h

/-- **The datum `+run` writes**, where the end of `+run` returns: `less-code`
is tidy, the product loosely tidy and the map normal. -/
theorem runDatum_tp {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    {rd : Datum × Bool × Bool} (hr : runDatum moved bus out gen' old = some rd)
    (hb : Tidy bus) (ho : AnnoTP out.prod) (hd : AnnoTP ⟨old.prod, old.map⟩) :
    Tidy rd.1.less ∧ AnnoTP ⟨rd.1.prod, rd.1.map⟩ := by
  obtain ⟨-, hl, hp, -⟩ := runDatum_parts hr
  refine ⟨?_, ?_⟩
  · rw [hl]; exact tidy_app _ hb
  · rw [hp]; exact annoTP_mergeProd moved ho hd

/-! ## The graph -/

/-- **The invariant**: every identity's subject sock and `less-code` is tidy,
its product is loosely tidy, and every map is normal. -/
def GraphTP (g : Graph) : Prop :=
  ∀ i d, g i = some d → Tidy i.1 ∧ Tidy d.less ∧ TidyLoose d.prod ∧ PiNorm d.map

theorem graphTP_put {g : Graph} {i : Sock × Noun} {d : Datum} (hg : GraphTP g) (hi : Tidy i.1)
    (hl : Tidy d.less) (hp : TidyLoose d.prod) (hm : PiNorm d.map) : GraphTP (g.put i d) := by
  intro j e hj
  unfold Graph.put at hj
  split at hj
  · rename_i h; subst h; cases hj; exact ⟨hi, hl, hp, hm⟩
  · exact hg j e hj

/-- The writes of `GStepR` with the side conditions on tidiness: the subject
sock of a new identity, the answers of the run's table, the hit of the memo.
The write of a run is the datum that the end of `+run` makes where it returns
(`runDatum .. = some rd`). -/
inductive GStepT : Graph → Graph → Prop where
  | start {g : Graph} {i : Sock × Noun} : Tidy i.1 → GStepT g (g.put i Datum.bunt)
  | run {g : Graph} {i : Sock × Noun} {P : Sock → Noun → TabEntry → Prop} {n : Nat} {out : FolOut}
      {gen' : Gen} {moved : Bool} {old : Datum} {rd : Datum × Bool × Bool} :
      (∀ tab, TabIn P tab → TabTP tab) → FolTopR P n i.1 i.2 out gen' → g i = some old →
      runDatum moved i.1 out gen' old = some rd → GStepT g (g.put i rd.1)
  | pop {g : Graph} {i : Sock × Noun} {d : Datum} : g i = some d →
      GStepT g (g.put i (if d.prod = Sock.void then { d with prod := Sock.dunno } else d))
  | cull {g : Graph} {i : Sock × Noun} : GStepT g (g.del i)
  | memo {g : Graph} {i : Sock × Noun} {d : Datum} : Tidy i.1 → Tidy d.less → TidyLoose d.prod →
      PiNorm d.map → GStepT g (g.put i (patchDatum d i.1))

/-- **Every write keeps `GraphTP`.** -/
theorem GStepT.tp {g g' : Graph} (hs : GStepT g g') (hg : GraphTP g) : GraphTP g' := by
  cases hs with
  | start hi => exact graphTP_put hg hi tidy_dunno tidyLoose_void trivial
  | run hP h ho hrd =>
    obtain ⟨hi, _, hp, hm⟩ := hg _ _ ho
    obtain ⟨hl', hpm⟩ := runDatum_tp hrd hi (folTopR_tp hP hi h) ⟨hp, hm⟩
    exact graphTP_put hg hi hl' hpm.1 hpm.2
  | pop ho =>
    obtain ⟨hi, hl, hp, hm⟩ := hg _ _ ho
    split
    · exact graphTP_put hg hi hl tidyLoose_dunno hm
    · exact graphTP_put hg hi hl hp hm
  | cull =>
    intro j e hj
    unfold Graph.del at hj
    split at hj
    · cases hj
    · exact hg j e hj
  | memo hi hl hp hm =>
    have := annoTP_patchDatum (d := _) ⟨hp, hm⟩ (tidy_loose hi)
    exact graphTP_put hg hi hl this.1 this.2

end SkaModel
end Formalization
