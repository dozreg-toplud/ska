import proofs.Total.RegFastUni
import proofs.Sound.Analysis.PassMeasureT
import proofs.Sound.Analysis.BakeTotal
import proofs.Sound.Analysis.PokeBake
import proofs.Sound.Analysis.FolHalts

/-!
# `+register-fast` returns and keeps the invariant of the registrations

`registerFastN` (`RegFast.lean`) is the model of `+register-fast` (Hoon 1162) on the five nouns of `regs`.  Until
here the two facts the totality of the poke needs of it were premises of `fullAnswersXO`: `FastOK env RG` (it
returns on loosely tidy products at registrations with `RG`, and every return keeps `RG`) and `RegsOK RG X` (emptying `new`
keeps `RG`; under `RG` every template of `core` is the noun of a tidy sock).  Here `RG` is concrete and both are
theorems.

**The invariant `RGN`** of the registrations:

* `root`, `core`, `batt`, `arms` are jugs (`JugOK`: an `IsMap mugF` whose values are `IsSet mugF`);
* every template of `core` is the noun of a tidy sock that is not `%void` (`TemOK`);
* every path in a value of `root` or of `batt` is a cell.

The last clause is what keeps a child registration out of the root branch of `+register-template`
(`?=([* ~] pax)`, Hoon 1281): the path of a child is `[label parent-path]`, and a parent path that were `~` would
send it to `?> (all:ca cape.tem)`, which fails on the template of a child.  Paths are made by `+register-fast` only
(`~[label]` and `[label i.past]`), so they are cells.

**Where the Hoon can crash, and why it does not under `RGN` on loosely tidy products** (a sock is loosely tidy when
it has `0` under every `|` and no cell cape over an atom; unlike a tidy sock it may hold `[| |]`, for example
`[[| |] 0 0]`):

* `+huge:so` of a stored template against `fore`: both loosely tidy (`huge_tidyLoose`; the stored template is
  tidy, `fore` by `tidyLoose_pullLoop`).
* `?> ?=(^ tem)` (1258): the template of a child is `(darn:so [[& |] batt ~] axis i.socks)` with `i.socks` not
  `%void` and `axis` in the tail: a cell cape `[& c]` over `[batt d]` (`darn_child`).
* `-.data.s` of the normalization: the template is loosely tidy, which means that it has no cell cape over an atom
  (`tidyLoose_darn`, `normCD_tidyLoose`).  It need not be tidy: `+darn:so` conses with `+knit:so`, which keeps
  `[| |]`, so the edit at the axis 6 of `[[& |] batt 0]` with the sock `[| 0]` is `[[& | |] batt 0 0]`.
* `?> &(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))` (1277): the head of the normalized template is `[& batt]`
  with `batt` a cell (`normCD_child`; for a root the whole is known, `normCD_all`).
* `?> (all:ca cape.tem)` (1283) on a root: `normCD_all`.
* the jug and set gates on nouns that are not treaps: `JugOK`; `+uni:in` ends on two sets (`setUniN_spec`).

Theorems: `registerFastN_ret`, `registerFastN_keep`, **`fastOK_N`** (`FastOK env RGN` at
`env.registerFast = registerFastN`), **`regsOK_N`** (`RegsOK RGN XN`), `rgN_empty`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

/-! ## Jugs -/

/-- A jug: a map whose values are sets. -/
def JugOK (a : Noun) : Prop := IsMap mugF a ∧ ∀ k s, Get a k s → IsSet mugF s

/-- Every member of every set of a jug has `P`. -/
def JugAll (P : Noun → Prop) (a : Noun) : Prop := ∀ k s x, Get a k s → Has s x → P x

theorem jugOK_nil : JugOK (A 0) := ⟨IsMap.nil, fun _ _ h => absurd h Get_atom⟩

theorem jugAll_nil (P : Noun → Prop) : JugAll P (A 0) := fun _ _ _ h _ => absurd h Get_atom

/-- `+get:by` on a map returns. -/
theorem getF_ret {a : Noun} (h : IsMap mugF a) (k : Noun) : ∃ u, getF mugF k a = some u := by
  by_cases hx : ∃ s, Get a k s
  · obtain ⟨s, hs⟩ := hx
    exact ⟨_, getF_some h hs⟩
  · exact ⟨_, getF_none h (fun s hs => hx ⟨s, hs⟩)⟩

/-- `+get:ju` on a jug: a set, the value of the key, or `~` where the key has none. -/
theorem juGet_spec {a : Noun} (h : JugOK a) (b : Noun) :
    ∃ d, juGetF mugF b a = some d ∧ IsSet mugF d ∧ (Get a b d ∨ d = A 0) := by
  by_cases hx : ∃ s, Get a b s
  · obtain ⟨s, hs⟩ := hx
    refine ⟨s, ?_, h.2 b s hs, Or.inl hs⟩
    unfold juGetF
    rw [getF_some h.1 hs]
    rfl
  · refine ⟨A 0, ?_, isSet_nil, Or.inr rfl⟩
    unfold juGetF
    rw [getF_none h.1 (fun s hs => hx ⟨s, hs⟩)]
    rfl

/-- The members of what `+get:ju` gives have what every member of the jug has. -/
theorem juGet_all {a : Noun} (h : JugOK a) {P : Noun → Prop} (hP : JugAll P a) (b : Noun) :
    ∃ d, juGetF mugF b a = some d ∧ IsSet mugF d ∧ ∀ x, Has d x → P x := by
  obtain ⟨d, hd, hs, hg⟩ := juGet_spec h b
  refine ⟨d, hd, hs, fun x hx => ?_⟩
  rcases hg with hg | rfl
  · exact hP b d x hg hx
  · exact absurd hx not_has_atom

/-- `+has:ju` on a jug returns. -/
theorem juHas_ret {a : Noun} (h : JugOK a) (b c : Noun) : ∃ t, juHasF mugF b c a = some t := by
  obtain ⟨d, hd, hs, _⟩ := juGet_spec h b
  obtain ⟨t, ht, _⟩ := hasInF_spec mugF d c hs
  exact ⟨t, by simp [juHasF, hd, ht]⟩

/-- **`+put:ju` on a jug** returns a jug, and what every member had, every member has, when the new one has it. -/
theorem juPut_spec {a : Noun} (h : JugOK a) (b c : Noun) :
    ∃ out, juPutF mugF b c a = some out ∧ JugOK out ∧
      ∀ P : Noun → Prop, JugAll P a → P c → JugAll P out := by
  obtain ⟨d, hd, hs, hdd⟩ := juGet_spec h b
  obtain ⟨e, hp, he, hhe⟩ := putInF_spec mugF d c hs
  obtain ⟨out, ho, hm, hg⟩ := putF_spec mugF a b e h.1
  refine ⟨out, by simp [juPutF, hd, hp, ho], ⟨hm, fun k v hk => ?_⟩, fun P hP hc k s x hk hx => ?_⟩
  · rcases (hg k v).1 hk with ⟨_, rfl⟩ | ⟨_, hk'⟩
    · exact he
    · exact h.2 k v hk'
  · rcases (hg k s).1 hk with ⟨_, rfl⟩ | ⟨_, hk'⟩
    · rcases (hhe x).1 hx with rfl | hx'
      · exact hc
      · rcases hdd with hdd | rfl
        · exact hP b d x hdd hx'
        · exact absurd hx' not_has_atom
    · exact hP k s x hk' hx

/-- `+tap:in` of a set is the list of its members. -/
theorem tapF_set {s : Noun} (h : IsSet mugF s) :
    tapF s (A 0) = some (listN (tapList s)) ∧ ∀ x, x ∈ tapList s ↔ Has s x := by
  refine ⟨?_, mem_tapList_set h⟩
  have := tapF_list (Tree.of_isSet h) []
  rwa [List.append_nil] at this

/-! ## `+index-arms` -/

/-- A cell. -/
def IsCellN (p : Noun) : Prop := ∃ x y, p = C x y

theorem indexLoop_spec (pax : Noun) : ∀ (b arms : Noun), IsCellN b → JugOK arms →
    ∃ arms', indexLoop pax b arms = some arms' ∧ JugOK arms' := by
  intro b
  induction b with
  | atom _ => rintro _ ⟨_, _, e⟩; cases e
  | cell h t ihh iht =>
    intro arms _ ha
    obtain ⟨a1, h1, ha1, -⟩ := juPut_spec ha (C h t) pax
    unfold indexLoop
    simp only [h1, Option.bind_some]
    cases h with
    | atom _ => exact ⟨a1, rfl, ha1⟩
    | cell hh ht =>
      obtain ⟨a2, h2, ha2⟩ := ihh a1 ⟨_, _, rfl⟩ ha1
      simp only [h2, Option.bind_some]
      cases t with
      | atom _ => exact ⟨a2, rfl, ha2⟩
      | cell th tt => exact iht a2 ⟨_, _, rfl⟩ ha2

/-- `+index-arms` (Hoon 1287) on a battery that is a cell returns a jug. -/
theorem indexArms_spec (pax h t : Noun) {arms : Noun} (ha : JugOK arms) :
    ∃ arms', indexArms (C h t) pax arms = some arms' ∧ JugOK arms' := by
  obtain ⟨b, hb⟩ := juHas_ret ha (C h t) pax
  unfold indexArms
  simp only [hb, Option.bind_some]
  cases b with
  | true => exact ⟨arms, rfl, ha⟩
  | false => exact indexLoop_spec pax (C h t) arms ⟨_, _, rfl⟩ ha

/-! ## The invariant of the registrations -/

/-- The noun of a tidy sock that is not `%void`. -/
def TemOK (t : Noun) : Prop := ∃ k, sockOfNoun? t = some k ∧ Tidy k ∧ k ≠ Sock.void

/-- **The invariant of the registrations.** -/
structure RGN (r : Regs) : Prop where
  root : JugOK r.root
  core : JugOK r.core
  batt : JugOK r.batt
  arms : JugOK r.arms
  /-- every template of `core` is the noun of a tidy sock that is not `%void` -/
  tems : JugAll TemOK r.core
  /-- every path of `root` is a cell -/
  rootP : JugAll IsCellN r.root
  /-- every path of `batt` is a cell -/
  battP : JugAll IsCellN r.batt

/-- The registrations of the empty state have the invariant. -/
theorem rgN_empty (new : Noun) : RGN ⟨A 0, A 0, A 0, A 0, new⟩ :=
  ⟨jugOK_nil, jugOK_nil, jugOK_nil, jugOK_nil, jugAll_nil _, jugAll_nil _, jugAll_nil _⟩

/-! ## The template of a child and its normalization -/

theorem hed_ne_void {s : Sock} (h : s ≠ Sock.void) : So.hed s ≠ Sock.void := by
  cases s with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.hed, Sock.dunno]

theorem tel_ne_void {s : Sock} (h : s ≠ Sock.void) : So.tel s ≠ Sock.void := by
  cases s with
  | void => exact absurd rfl h
  | mk c d => cases c <;> cases d <;> simp [So.tel, Sock.dunno]

theorem knit_ne_void {a b : Sock} (ha : a ≠ Sock.void) (hb : b ≠ Sock.void) : So.knit a b ≠ Sock.void := by
  cases a with
  | void => exact absurd rfl ha
  | mk c d =>
    cases b with
    | void => exact absurd rfl hb
    | mk c' d' =>
      simp [So.knit]

/-- The downward loop of `+darn:so` at an axis that is not `0` gives the upward loop of a sock that is not
`%void`. -/
theorem darnDown_up : ∀ (ax : Nat), 1 ≤ ax → ∀ (one two : Sock) (acc : List (Nat × Sock)),
    one ≠ Sock.void → two ≠ Sock.void →
    ∃ t, t ≠ Sock.void ∧ So.darnDown one ax two acc = some (So.darnUp t acc) := by
  intro ax
  induction ax using Nat.strongRecOn with
  | _ ax ih =>
  intro hax one two acc h1 h2
  rw [So.darnDown]
  split
  · exact ⟨two, h2, rfl⟩
  · rename_i hne
    have hax2 : 2 ≤ ax := by omega
    rw [if_neg (by omega)]
    split
    · obtain ⟨t, ht, e⟩ := ih (mas ax) (mas_lt ax hax2) (mas_pos ax hax2) (So.hed one) two
        ((2, So.tel one) :: acc) (hed_ne_void h1) h2
      refine ⟨So.knit t (So.tel one), knit_ne_void ht (tel_ne_void h1), ?_⟩
      rw [e, darnUp_eq, if_pos rfl]
    · obtain ⟨t, ht, e⟩ := ih (mas ax) (mas_lt ax hax2) (mas_pos ax hax2) (So.tel one) two
        ((3, So.hed one) :: acc) (tel_ne_void h1) h2
      refine ⟨So.knit (So.hed one) t, knit_ne_void (hed_ne_void h1) ht, ?_⟩
      rw [e, darnUp_eq, if_neg (by decide)]

/-- **The template of a child** (Hoon 1245): the parent's template `i` put into `[[& |] batt ~]` at an axis of the
tail is a cell cape `[& c]` over `[batt d]`. -/
theorem darn_child {axis : Nat} (h1 : 1 < axis) (h3 : cap axis = 3) (b : Noun) {i : Sock} (hi : i ≠ Sock.void) :
    ∃ c d, So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))) axis i = some (Sock.mk (Cape.cell Cape.yes c) (C b d)) := by
  unfold So.darn
  rw [if_neg (by omega), if_neg (by simp [hi])]
  rw [So.darnDown, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨t, ht, e⟩ := darnDown_up (mas axis) (mas_pos axis (by omega))
    (So.tel (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0)))) i
    [(3, So.hed (Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))))] (tel_ne_void (by simp)) hi
  rw [e]
  cases t with
  | void => exact absurd rfl ht
  | mk c d => exact ⟨c, d, by simp [So.darnUp, So.hed, So.knit, Ca.con]⟩

/-- The normalization of a sock that is known whole is the sock, with the cape `&`. -/
theorem normCD_all : ∀ (c : Cape) (d : Noun), Ca.all c = true → TidyLooseC c d → normCD c d = some (Cape.yes, d)
  | Cape.no, _, h, _ => by simp [Ca.all] at h
  | Cape.yes, _, _, _ => rfl
  | Cape.cell _ _, Noun.atom _, _, ht => absurd ht id
  | Cape.cell l r, Noun.cell x y, h, ht => by
    simp only [Ca.all, Bool.and_eq_true] at h
    simp [normCD, normCD_all l x h.1 ht.1, normCD_all r y h.2 ht.2]

/-- The normalization of the template of a child: the head is still `[& batt]`. -/
theorem normCD_child {c : Cape} {b d : Noun} (ht : TidyLooseC c d) :
    ∃ n, normCD (Cape.cell Cape.yes c) (C b d) = some n ∧ So.hed (Sock.mk n.1 n.2) = Sock.mk Cape.yes b := by
  obtain ⟨r, hr⟩ := normCD_tidyLoose ht
  by_cases e : Cape.yes = r.1
  · exact ⟨(Cape.yes, C b r.2), by simp [normCD, hr, ← e], rfl⟩
  · refine ⟨(Cape.cell Cape.yes r.1, C b r.2), ?_, rfl⟩
    simp [normCD, hr, e]

/-! ## `+register-template` -/

/-- The writes of `+register-template` keep the invariant, when the path is a cell and the template is the noun
of a tidy sock. -/
theorem regPut_keep {reg r : Regs} (hR : RGN reg) {pax batt clue nd : Noun} {nc : Cape} (hp : IsCellN pax)
    (ht : TemOK (C nc.toNoun nd)) (hb : IsCellN batt) (h : regPut pax nc nd batt clue reg = some r) : RGN r := by
  obtain ⟨core, hc, hcj, hca⟩ := juPut_spec hR.core pax (C nc.toNoun nd)
  obtain ⟨bh, bt, rfl⟩ := hb
  obtain ⟨arms, ha, haj⟩ := indexArms_spec pax bh bt hR.arms
  unfold regPut at h
  simp only [hc, ha, Option.bind_some] at h
  split at h
  · split at h
    · cases h
    · obtain ⟨root, hr, hrj, hra⟩ := juPut_spec hR.root nd pax
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨hrj, hcj, hR.batt, haj, hca _ hR.tems ht, hra _ hR.rootP hp, hR.battP⟩
  · obtain ⟨batt', hr, hrj, hra⟩ := juPut_spec hR.batt (C bh bt) pax
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨hR.root, hcj, hrj, haj, hca _ hR.tems ht, hR.rootP, hra _ hR.battP hp⟩

/-- The writes of `+register-template` return, when a root path comes with a template that is known whole. -/
theorem regPut_ret {reg : Regs} (hR : RGN reg) (pax bh bt clue nd : Noun) (nc : Cape)
    (hroot : isRootPax pax = true → Ca.all nc = true) : ∃ r, regPut pax nc nd (C bh bt) clue reg = some r := by
  obtain ⟨core, hc, -, -⟩ := juPut_spec hR.core pax (C nc.toNoun nd)
  obtain ⟨arms, ha, -⟩ := indexArms_spec pax bh bt hR.arms
  unfold regPut
  simp only [hc, ha, Option.bind_some]
  split
  · rename_i hx
    obtain ⟨root, hr, -, -⟩ := juPut_spec hR.root nd pax
    simp [hroot hx, hr]
  · obtain ⟨batt', hr, -, -⟩ := juPut_spec hR.batt (C bh bt) pax
    simp [hr]

/-- The noun of a normalized template is the noun of a tidy sock that is not `%void`. -/
theorem temOK_norm {c : Cape} {d : Noun} {n : Cape × Noun} (hn : normCD c d = some n) : TemOK (C n.1.toNoun n.2) := by
  refine ⟨Sock.mk n.1 n.2, sockOfNoun?_toNoun (Sock.mk n.1 n.2), ?_, by simp⟩
  exact tidy_normSockH (s := Sock.mk c d) (by simp [normSockH, hn])

/-- **`+register-template` keeps the invariant** when the path is a cell. -/
theorem registerTemplateN_keep {reg r : Regs} (hR : RGN reg) {pax clue : Noun} {tem : Sock} (hp : IsCellN pax)
    (h : registerTemplateN pax tem clue reg = some r) : RGN r := by
  unfold registerTemplateN at h
  split at h
  · cases h
  · rename_i c d
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    unfold regTem at h
    obtain ⟨has, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact hR
    · split at h
      · split at h
        · cases h
        · exact regPut_keep hR hp (temOK_norm hn) ⟨_, _, rfl⟩ h
      · cases h

/-- `+register-template` returns on a template whose normalization has a head `[& batt]` with `batt` a cell,
when a root path comes with a template that is known whole. -/
theorem registerTemplateN_ret {reg : Regs} (hR : RGN reg) (pax clue : Noun) {c : Cape} {d : Noun} {n : Cape × Noun}
    (hn : normCD c d = some n) {bh bt : Noun} (hh : So.hed (Sock.mk n.1 n.2) = Sock.mk Cape.yes (C bh bt))
    (hroot : isRootPax pax = true → Ca.all n.1 = true) :
    ∃ r, registerTemplateN pax (Sock.mk c d) clue reg = some r := by
  obtain ⟨has, hhas⟩ := juHas_ret hR.core pax (C n.1.toNoun n.2)
  obtain ⟨r, hr⟩ := regPut_ret hR pax bh bt clue n.2 n.1 hroot
  unfold registerTemplateN
  simp only [hn, Option.bind_some]
  unfold regTem
  simp only [hhas, Option.bind_some, hh]
  cases has with
  | true => exact ⟨reg, rfl⟩
  | false => exact ⟨r, by simp [Ca.all, hr]⟩

/-! ## The child registration -/

/-- `+pull:so` of a sock with a noun has a noun. -/
theorem pullLoop_mk : ∀ (axe : Nat) (c : Cape) (d : Noun), ∃ c' d', So.pullLoop c d axe = Sock.mk c' d' := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro c d
  rw [So.pullLoop.eq_def]
  split
  · exact ⟨_, _, rfl⟩
  · rename_i h
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · split <;> split <;> exact ih _ (mas_lt axe (by omega)) _ _

/-- `sock-loop` returns, and a template it finds is the template of a child: a cell cape `[& c]` over
`[batt d]`, loosely tidy (no cell cape over an atom; it may hold `[| |]`, which `+darn:so` can make). -/
theorem rfSocks_ret {fore : Sock} (hf : TidyLoose fore) (b : Noun) {axis : Nat} (h1 : 1 < axis) (h3 : cap axis = 3) :
    ∀ (l : List Noun), (∀ s ∈ l, TemOK s) →
      ∃ m, rfSocks fore b axis (listN l) = some m ∧
        ∀ tem, m = some tem → ∃ c d, tem = Sock.mk (Cape.cell Cape.yes c) (C b d) ∧ TidyLooseC c d
  | [], _ => ⟨none, rfl, fun _ h => by cases h⟩
  | s :: l, hl => by
    obtain ⟨i, hi, hti, hiv⟩ := hl s List.mem_cons_self
    obtain ⟨x, hx⟩ := huge_tidyLoose (tidy_loose hti) hf
    obtain ⟨m, hm, hmm⟩ := rfSocks_ret hf b h1 h3 l (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    obtain ⟨c, d, hd⟩ := darn_child h1 h3 b hiv
    have hT : TidyLoose (Sock.mk (Cape.cell Cape.yes c) (C b d)) :=
      tidyLoose_darn (one := Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))) (by simp [TidyLoose, TidyLooseC])
        (tidy_loose hti) hd
    show ∃ m, rfSocks fore b axis (C s (listN l)) = some m ∧ _
    unfold rfSocks
    simp only [hi, hx, Option.bind_some]
    cases x with
    | true =>
      refine ⟨some (Sock.mk (Cape.cell Cape.yes c) (C b d)), by simp [hd], fun tem ht => ?_⟩
      cases ht
      exact ⟨c, d, rfl, hT.2⟩
    | false => exact ⟨m, by simpa using hm, hmm⟩

/-- **`past-loop` returns** on a list of paths that are cells. -/
theorem rfPast_ret {reg : Regs} (hR : RGN reg) (label : Nat) {fore : Sock} (hf : TidyLoose fore) (bh bt : Noun)
    {axis : Nat} (h1 : 1 < axis) (h3 : cap axis = 3) (clue : Noun) :
    ∀ (l : List Noun), (∀ p ∈ l, IsCellN p) → ∃ q, rfPast label fore (C bh bt) axis clue reg (listN l) = some q
  | [], _ => ⟨_, rfl⟩
  | p :: l, hl => by
    obtain ⟨set, hset, hs, hall⟩ := juGet_all hR.core hR.tems p
    obtain ⟨htap, hmem⟩ := tapF_set hs
    obtain ⟨m, hm, hmm⟩ := rfSocks_ret hf (C bh bt) h1 h3 (tapList set) (fun s hs => hall s ((hmem s).1 hs))
    obtain ⟨q, hq⟩ := rfPast_ret hR label hf bh bt h1 h3 clue l (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    show ∃ q, rfPast label fore (C bh bt) axis clue reg (C p (listN l)) = some q
    unfold rfPast
    simp only [hset, htap, hm, Option.bind_some]
    cases m with
    | none => exact ⟨q, hq⟩
    | some tem =>
      obtain ⟨c, d, rfl, ht⟩ := hmm tem rfl
      obtain ⟨n, hn, hh⟩ := normCD_child (b := C bh bt) ht
      obtain ⟨x, y, rfl⟩ := hl p List.mem_cons_self
      obtain ⟨r, hr⟩ := registerTemplateN_ret hR (C (A label) (C x y)) clue hn hh (by simp [isRootPax])
      exact ⟨(false, r), by simp [hr]⟩

/-- `past-loop` keeps the invariant. -/
theorem rfPast_keep (label : Nat) (fore : Sock) (b : Noun) (axis : Nat) (clue : Noun) {reg : Regs} (hR : RGN reg) :
    ∀ (past : Noun) (q : Bool × Regs), rfPast label fore b axis clue reg past = some q → RGN q.2
  | Noun.atom _, q, h => by
    simp only [rfPast, Option.some.injEq] at h
    subst h
    exact hR
  | Noun.cell p t, q, h => by
    unfold rfPast at h
    obtain ⟨set, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨socks, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases m with
    | none => exact rfPast_keep label fore b axis clue hR t q h
    | some tem =>
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
      subst e
      exact registerTemplateN_keep hR ⟨_, _, rfl⟩ hr

/-- The candidate paths of the parent: a list of cells. -/
theorem rfCands_ret {reg : Regs} (hR : RGN reg) (fc : Cape) (fd : Noun) :
    ∃ l : List Noun, rfCands (Sock.mk fc fd) reg = some (listN l) ∧ ∀ p ∈ l, IsCellN p := by
  obtain ⟨u0, hu0⟩ := getF_ret hR.root.1 fd
  obtain ⟨s1, h1, hs1, hc1⟩ : ∃ s1, rfRootSet fc fd reg = some s1 ∧ IsSet mugF s1 ∧ ∀ x, Has s1 x → IsCellN x := by
    unfold rfRootSet
    simp only [hasByN, hu0, Option.map_some, Option.bind_some]
    split
    · exact ⟨_, rfl, isSet_nil, fun x hx => absurd hx not_has_atom⟩
    · split
      · exact ⟨_, rfl, isSet_nil, fun x hx => absurd hx not_has_atom⟩
      · exact juGet_all hR.root hR.rootP fd
  obtain ⟨s2, h2, hs2, hc2⟩ : ∃ s2, rfBattSet fc fd reg = some s2 ∧ IsSet mugF s2 ∧ ∀ x, Has s2 x → IsCellN x := by
    unfold rfBattSet
    split
    · split
      · exact juGet_all hR.batt hR.battP _
      · exact ⟨_, rfl, isSet_nil, fun x hx => absurd hx not_has_atom⟩
    · exact ⟨_, rfl, isSet_nil, fun x hx => absurd hx not_has_atom⟩
  obtain ⟨u, hu, hsu, hmu⟩ := setUniN_spec hs1 hs2
  obtain ⟨htap, hmem⟩ := tapF_set hsu
  refine ⟨tapList u, ?_, fun p hp => ?_⟩
  · unfold rfCands
    simp only [h1, h2, hu, htap, Option.bind_some]
  · rcases (hmu p).1 ((hmem p).1 hp) with h | h
    · exact hc1 p h
    · exact hc2 p h

/-! ## `+register-fast` -/

/-- **`+register-fast` keeps the invariant**, whatever its products. -/
theorem registerFastN_keep {reg : Regs} (hR : RGN reg) (clue prod : Sock) {p : Bool × Regs}
    (h : registerFastN clue prod reg = some p) : RGN p.2 := by
  unfold registerFastN at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; exact hR)
    | (unfold rfRoot at h
       obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
       subst e
       exact registerTemplateN_keep hR ⟨_, _, rfl⟩ hr)
    | (unfold rfChild at h
       obtain ⟨past, -, h⟩ := Option.bind_eq_some_iff.mp h
       exact rfPast_keep _ _ _ _ _ hR past p h)

/-- The root registration returns on a product that is known whole and loosely tidy. -/
theorem rfRoot_ret {reg : Regs} (hR : RGN reg) (label : Nat) {pc : Cape} {a b t : Noun} (clue : Noun)
    (hall : Ca.all pc = true) (hp : TidyLooseC pc (C (C a b) t)) : ∃ p, rfRoot label pc (C (C a b) t) clue reg = some p := by
  have hn := normCD_all pc (C (C a b) t) hall hp
  obtain ⟨r, hr⟩ := registerTemplateN_ret hR (C (A label) (A 0)) clue hn (bh := a) (bt := b) rfl (fun _ => rfl)
  exact ⟨(false, r), by simp [rfRoot, hr]⟩

/-- The child registration returns on a loosely tidy product, at an axis of the tail. -/
theorem rfChild_ret {reg : Regs} (hR : RGN reg) (label : Nat) {axis : Nat} (h1 : 1 < axis) (h3 : cap axis = 3)
    {pc : Cape} {pd : Noun} (hp : TidyLooseC pc pd) (bh bt clue : Noun) :
    ∃ p, rfChild label axis pc pd (C bh bt) clue reg = some p := by
  obtain ⟨fc, fd, hfore⟩ := pullLoop_mk axis pc pd
  have hft : TidyLoose (So.pullLoop pc pd axis) := tidyLoose_pullLoop axis pc pd hp
  obtain ⟨l, hl, hlc⟩ := rfCands_ret hR fc fd
  obtain ⟨q, hq⟩ := rfPast_ret hR label hft bh bt h1 h3 clue l hlc
  refine ⟨q, ?_⟩
  unfold rfChild
  rw [hfore] at hq ⊢
  simp only [hl, Option.bind_some]
  exact hq

/-- **`+register-fast` returns** on loosely tidy products (no cell cape over an atom; `[| |]` allowed), at
registrations with the invariant. -/
theorem registerFastN_ret {reg : Regs} (hR : RGN reg) {clue prod : Sock} (hp : TidyLoose prod) :
    ∃ p, registerFastN clue prod reg = some p := by
  unfold registerFastN
  repeat' split
  all_goals first
    | exact ⟨_, rfl⟩
    | skip
  · -- the root
    rename_i hall _ _ _ _
    exact rfRoot_ret hR _ _ (by simpa using hall) hp
  · -- the child
    rename_i axis _ hax _ _ _ _ _ _
    have hax' : 1 < axis ∧ cap axis = 3 := by simpa using hax
    exact rfChild_ret hR _ hax'.1 hax'.2 hp _ _ _

/-! ## The two premises are theorems -/

/-- **(FAST)**: at `env.registerFast = registerFastN`, `+register-fast` returns on loosely tidy products at
registrations with `RGN`, and every return keeps `RGN`. -/
theorem fastOK_N {env : Env Regs} (he : env.registerFast = registerFastN) : FastOK env RGN :=
  ⟨fun h f r p hR hp => by rw [he] at hp; exact registerFastN_keep hR h f hp,
   fun h f r hR _ hf hn => by
    rw [he] at hn
    obtain ⟨p, hp⟩ := registerFastN_ret (clue := h) hR hf
    rw [hp] at hn
    cases hn⟩

theorem temsOK_of_has : ∀ (q : Noun), (∀ x, Has q x → TemOK x) → TemsOK q
  | Noun.cell n (Noun.cell l r), h => by
    simp only [TemsOK]
    obtain ⟨k, hk, ht, -⟩ := h n (has_node.2 (Or.inl rfl))
    exact ⟨⟨k, hk, ht⟩, temsOK_of_has l (fun x hx => h x (has_node.2 (Or.inr (Or.inl hx)))),
      temsOK_of_has r (fun x hx => h x (has_node.2 (Or.inr (Or.inr hx))))⟩
  | Noun.atom _, _ => by simp [TemsOK]
  | Noun.cell _ (Noun.atom _), _ => by simp [TemsOK]

theorem coreOK_of_get : ∀ (a : Noun), (∀ k s, Get a k s → TemsOK s) → CoreOK a
  | Noun.cell (Noun.cell p q) (Noun.cell l r), h => by
    simp only [CoreOK]
    exact ⟨h p q Get.here, coreOK_of_get l (fun k s hk => h k s (Get.left hk)),
      coreOK_of_get r (fun k s hk => h k s (Get.right hk))⟩
  | Noun.atom _, _ => by simp [CoreOK]
  | Noun.cell (Noun.atom _) _, _ => by simp [CoreOK]
  | Noun.cell (Noun.cell _ _) (Noun.atom _), _ => by simp [CoreOK]

/-- **(REGS)**: what the tail of `+ska-poke` reads of the registrations: emptying `new` keeps `RGN`, and under
`RGN` every template of `core` is the noun of a tidy sock. -/
theorem regsOK_N : RegsOK RGN XN where
  fresh := fun _ hR => ⟨hR.root, hR.core, hR.batt, hR.arms, hR.tems, hR.rootP, hR.battP⟩
  core := fun r hR => coreOK_of_get r.core (fun k s hk => temsOK_of_has s (fun x hx => hR.tems k s x hk hx))

end Formalization.SkaModel.Total
