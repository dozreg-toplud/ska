import lemmas.Total.FastPoke
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Ska.Types

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Every value of `call.cole` is a ring: the writers (track RING, run one, 2026-12-24)

The model's state keeps `jets.cole : M Bell Noun`, raw nouns (`JX`, `lemmas/Total/ScanLoop.lean`).  Where the
compiler's Nock copies a value of `call.cole` into code (`%caf`, `%jmf`, `%jsf`), the model writes
`ringOfNoun u` (`lemmas/Run/Model/Ska/CompRingCall.lean`), which reads a noun as `[path axe]` and normalizes what is
not one.  So the two agree only at values that are rings.  The Hoon types the table (`call=(map bell ring)`,
`+$  ring  [=path axe=@]`, Hoon 748); here it is an invariant of the model's state, with every writer.

* `PathN p`: a null-terminated list of atoms (`isKnots`, the test of the `%fast` ovum's mold in `fastRoll`).
* **`ColeRing cole`**: `∀ b u, Treap.get cole b = some u → (ringOfNoun u).toNoun = u`.
* `JugKeys P a`: every key of the map noun `a` has `P`.
* **`RGP reg`**: the clause of the registrations that `RGN` (`RegFastRet.lean`) does not have: every key of `core`
  and every member of a set of `root` or of `batt` is a `PathN` (`RGN` has "is a cell" for the last two).

THE WRITERS of `cole` (`pokeSF`, `lemmas/Total/PokeFuel.lean` 57: `jets` is written by the scan of a `%full`, by a
`%fast`, and by `%jets`, which the top does not have):

* `coleUpdate` (`ColeMatch.lean` 148: `+ska-cole-update`, Hoon 1356; and `+ska-cole-restore`, Hoon 1395, which is
  `coleUpdate` from the empty table) puts what `coleMatch` gives, and that is `C p (A a)` with `p` THE KEY OF A NODE
  of the noun `core` (`cmPaths` 124, Hoon 1307): `coleMatch_key`.  So `coleUpdate` keeps `ColeRing` when the keys of
  `core` are paths: **`coleUpdate_ring`**.
* the keys of `core` are written by `regPut` (`RegFast.lean` 177, Hoon 1226) at the `pax` of `registerTemplateN`:
  `regPut_keepP`, `registerTemplateN_keepP`.  Its three callers: `fastRoll` under `isLest pax` (**`fastRoll_keepP`**),
  the root registration at `~[label]` and the child registration at `[label p]`, `p` a member of a set of `root` or
  of `batt` (**`registerFastN_keepP`**, with `rfCands_retP`, `rfPast_keepP`, `rfChild_keepP`).
* the analysis keeps any predicate of the registrations that `+register-fast` keeps (`skaPoke_rg`, generic);
  `fastKeep_ring` is that premise for `RGN` with `RGP`, and **`scanX_ring`** is the scan of a `%full` poke.
* **`fastPokeN_ring`**: the `%fast` branch, with and without a reset.
* `rgp_empty`, `coleRing_empty`: the empty state.

REFUTATION ATTEMPT for the universal clause `RGP` (by reading, before the proofs): a key of `core` that is not a
list of atoms would have to be the `pax` of a `regPut`.  (i) `fastRoll`: the ovum's path passed `isLest`, a
non-empty null-terminated list of atoms.  (ii) the root registration: `[label ~]`, `label : Nat`.  (iii) the child
registration: `[label p]` with `p` a member of a set of `root` or `batt`; those sets get only the `pax` of a
`regPut` (lines 183, 185), so `p` is a path by the clause itself.  The empty registrations have no key.  No value
built by hand escapes the three; the proofs below are the same case split.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon Formalization.SkaModel.Comp
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Compiler Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.TotOpt

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-! ## Paths and rings -/

/-- A path: a null-terminated list of atoms. -/
def PathN (p : Noun) : Prop := isKnots p = true

theorem pathN_nil : PathN (A 0) := rfl

theorem pathN_cons (a : Nat) {p : Noun} (h : PathN p) : PathN (C (A a) p) := h

/-- The path of an accepted `%fast` ovum is a path. -/
theorem pathN_of_lest : ∀ {p : Noun}, isLest p = true → PathN p
  | Noun.atom _, h => by simp [isLest] at h
  | Noun.cell (Noun.atom _) _, h => h
  | Noun.cell (Noun.cell _ _) _, h => by simp [isLest] at h

/-- A path is the list noun of its atoms. -/
theorem listNoun_ringAtoms : ∀ {p : Noun}, PathN p → listNoun A (ringAtoms p) = p
  | Noun.atom v, h => by
    have hv : v = 0 := by simpa [PathN, isKnots] using h
    subst hv
    rfl
  | Noun.cell (Noun.atom a) t, h => by
    have ht : PathN t := h
    show C (A a) (listNoun A (ringAtoms t)) = C (A a) t
    rw [listNoun_ringAtoms ht]
  | Noun.cell (Noun.cell _ _) _, h => by simp [PathN, isKnots] at h

/-- **A path with an axis is a ring**: `ringOfNoun` reads it back. -/
theorem ring_of_path {p : Noun} (h : PathN p) (a : Nat) : (ringOfNoun (C p (A a))).toNoun = C p (A a) := by
  show C (listNoun A (ringAtoms p)) (A a) = C p (A a)
  rw [listNoun_ringAtoms h]

/-- **Every value of `call.cole` is a ring.** -/
def ColeRing (cole : M Bell Noun) : Prop :=
  ∀ (b : Bell) (u : Noun), Treap.get cole b = some u → (ringOfNoun u).toNoun = u

theorem coleRing_empty : ColeRing (Treap.empty : M Bell Noun) :=
  fun b u h => by simp [Treap.get_empty] at h

/-! ## `+cole-match` gives a key of `core` with an axis -/

/-- Every key of a map noun has `P`. -/
def JugKeys (P : Noun → Prop) (a : Noun) : Prop := ∀ k s, Get a k s → P k

theorem jugKeys_nil (P : Noun → Prop) : JugKeys P (A 0) := fun _ _ h => absurd h Get_atom

/-- What `path-loop` gives is the key of a node of `core` with an axis. -/
theorem cmPaths_key (b : Bell) (seek : Cape) (hot : Noun → Nat → Bool) (cands : Noun) :
    ∀ (t rg : Noun), cmPaths b seek hot cands t = some (some rg) → ∃ p s a, Get t p s ∧ rg = C p (A a)
  | Noun.cell (Noun.cell p q) (Noun.cell l r), rg, h => by
    unfold cmPaths at h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    cases m with
    | some a =>
      simp only [Option.some.injEq] at h
      exact ⟨p, q, a, Get.here, h.symm⟩
    | none =>
      dsimp only at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      cases x with
      | some rg' =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨p', s, a, hg, e⟩ := cmPaths_key b seek hot cands l rg' hx
        exact ⟨p', s, a, Get.left hg, e⟩
      | none =>
        dsimp only at h
        obtain ⟨p', s, a, hg, e⟩ := cmPaths_key b seek hot cands r rg h
        exact ⟨p', s, a, Get.right hg, e⟩
  | Noun.atom _, rg, h => by simp [cmPaths] at h
  | Noun.cell (Noun.atom _) _, rg, h => by simp [cmPaths] at h
  | Noun.cell (Noun.cell _ _) (Noun.atom _), rg, h => by simp [cmPaths] at h

/-- **What `+cole-match` gives is the key of a node of `core` with an axis** (Hoon 1307). -/
theorem coleMatch_key {b : Bell} {seek : Cape} {core arms : Noun} {hot : Noun → Nat → Bool} {rg : Noun}
    (h : coleMatch b seek core arms hot = some (some rg)) : ∃ p s a, Get core p s ∧ rg = C p (A a) := by
  unfold coleMatch at h
  split at h
  · split at h
    · cases h
    · exact cmPaths_key b seek hot _ core rg h
  · cases h

/-- **`+ska-cole-update` keeps `ColeRing`** when the keys of `core` are paths. -/
theorem coleUpdate_ring {core arms : Noun} {hot : Noun → Nat → Bool} (hk : JugKeys PathN core) :
    ∀ (l : List (Bell × Cape)) (c c' : M Bell Noun), ColeRing c → coleUpdate core arms hot l c = some c' →
      ColeRing c'
  | [], c, c', hc, h => by
    simp only [coleUpdate, Option.some.injEq] at h
    subst h
    exact hc
  | p :: l, c, c', hc, h => by
    simp only [coleUpdate] at h
    obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    refine coleUpdate_ring hk l c1 c' ?_ h
    unfold coleStep at h1
    obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h1
    subst e
    cases r with
    | none => exact hc
    | some rg =>
      obtain ⟨p', s, a, hg, rfl⟩ := coleMatch_key hr
      intro b u hb
      dsimp only at hb
      rw [Treap.get_put] at hb
      split at hb
      · simp only [Option.some.injEq] at hb
        subst hb
        exact ring_of_path (hk p' s hg) a
      · exact hc b u hb

/-! ## The registrations: paths -/

/-- **The paths of the registrations are paths**: the clause that `RGN` does not have. -/
structure RGP (r : Regs) : Prop where
  /-- every key of `core` is a path -/
  coreK : JugKeys PathN r.core
  /-- every path of `root` is a path -/
  rootP : JugAll PathN r.root
  /-- every path of `batt` is a path -/
  battP : JugAll PathN r.batt

theorem rgp_empty (new : Noun) : RGP ⟨A 0, A 0, A 0, A 0, new⟩ :=
  ⟨jugKeys_nil _, jugAll_nil _, jugAll_nil _⟩

/-- Emptying `new` keeps `RGP`. -/
theorem rgp_fresh {r : Regs} (h : RGP r) : RGP (XN.fresh r) := ⟨h.coreK, h.rootP, h.battP⟩

/-- `+put:ju` keeps what every key has, when the new key has it. -/
theorem juPut_keys {a : Noun} (h : JugOK a) (b c : Noun) {out : Noun} (ho : juPutF mugF b c a = some out)
    {P : Noun → Prop} (hP : JugKeys P a) (hb : P b) : JugKeys P out := by
  obtain ⟨d, hd, hs, -⟩ := juGet_spec h b
  obtain ⟨e, hp, -, -⟩ := putInF_spec mugF d c hs
  obtain ⟨out', ho', -, hg⟩ := putF_spec mugF a b e h.1
  have e1 : juPutF mugF b c a = some out' := by simp [juPutF, hd, hp, ho']
  rw [e1] at ho
  cases ho
  intro k s hk
  rcases (hg k s).1 hk with ⟨hkb, -⟩ | ⟨-, hk'⟩
  · subst hkb
    exact hb
  · exact hP k s hk'

/-- `+put:ju` keeps what every member has, when the new member has it. -/
theorem juPut_all {a : Noun} (h : JugOK a) (b c : Noun) {out : Noun} (ho : juPutF mugF b c a = some out)
    {P : Noun → Prop} (hP : JugAll P a) (hc : P c) : JugAll P out := by
  obtain ⟨out', ho', -, hall⟩ := juPut_spec h b c
  rw [ho'] at ho
  cases ho
  exact hall P hP hc

/-- The writes of `+register-template` keep `RGP` at a path. -/
theorem regPut_keepP {reg r : Regs} (hR : RGN reg) (hQ : RGP reg) {pax batt clue nd : Noun} {nc : Cape}
    (hp : PathN pax) (h : regPut pax nc nd batt clue reg = some r) : RGP r := by
  unfold regPut at h
  obtain ⟨core, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨arms, -, h⟩ := Option.bind_eq_some_iff.mp h
  have hck := juPut_keys hR.core pax _ hc hQ.coreK hp
  split at h
  · split at h
    · cases h
    · obtain ⟨root, hr, e⟩ := Option.map_eq_some_iff.mp h
      subst e
      exact ⟨hck, juPut_all hR.root nd pax hr hQ.rootP hp, hQ.battP⟩
  · obtain ⟨batt', hr, e⟩ := Option.map_eq_some_iff.mp h
    subst e
    exact ⟨hck, hQ.rootP, juPut_all hR.batt batt pax hr hQ.battP hp⟩

/-- **`+register-template` keeps `RGP`** at a path. -/
theorem registerTemplateN_keepP {reg r : Regs} (hR : RGN reg) (hQ : RGP reg) {pax clue : Noun} {tem : Sock}
    (hp : PathN pax) (h : registerTemplateN pax tem clue reg = some r) : RGP r := by
  unfold registerTemplateN at h
  split at h
  · cases h
  · rename_i c d
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    unfold regTem at h
    obtain ⟨has, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact hQ
    · split at h
      · split at h
        · cases h
        · exact regPut_keepP hR hQ hp h
      · cases h

/-- `past-loop` keeps `RGP` on a list of paths. -/
theorem rfPast_keepP (label : Nat) (fore : Sock) (b : Noun) (axis : Nat) (clue : Noun) {reg : Regs} (hR : RGN reg)
    (hQ : RGP reg) :
    ∀ (l : List Noun) (q : Bool × Regs), (∀ p ∈ l, PathN p) →
      rfPast label fore b axis clue reg (listN l) = some q → RGP q.2
  | [], q, _, h => by
    have h' : some (true, reg) = some q := h
    cases h'
    exact hQ
  | p :: l, q, hl, h => by
    have h' : rfPast label fore b axis clue reg (C p (listN l)) = some q := h
    unfold rfPast at h'
    obtain ⟨set, -, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨socks, -, h'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨m, -, h'⟩ := Option.bind_eq_some_iff.mp h'
    cases m with
    | none => exact rfPast_keepP label fore b axis clue hR hQ l q (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h'
    | some tem =>
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h'
      subst e
      exact registerTemplateN_keepP hR hQ (pathN_cons label (hl p List.mem_cons_self)) hr

/-- The candidate paths of the parent: a list of paths. -/
theorem rfCands_retP {reg : Regs} (hR : RGN reg) (hQ : RGP reg) (fc : Cape) (fd : Noun) :
    ∃ l : List Noun, rfCands (Sock.mk fc fd) reg = some (listN l) ∧ ∀ p ∈ l, PathN p := by
  obtain ⟨u0, hu0⟩ := getF_ret hR.root.1 fd
  obtain ⟨s1, h1, hs1, hc1⟩ : ∃ s1, rfRootSet fc fd reg = some s1 ∧ IsSet mugF s1 ∧ ∀ x, Has s1 x → PathN x := by
    unfold rfRootSet
    simp only [hasByN, hu0, Option.map_some, Option.bind_some]
    split
    · exact ⟨_, rfl, isSet_nil, fun x hx => absurd hx not_has_atom⟩
    · split
      · exact ⟨_, rfl, isSet_nil, fun x hx => absurd hx not_has_atom⟩
      · exact juGet_all hR.root hQ.rootP fd
  obtain ⟨s2, h2, hs2, hc2⟩ : ∃ s2, rfBattSet fc fd reg = some s2 ∧ IsSet mugF s2 ∧ ∀ x, Has s2 x → PathN x := by
    unfold rfBattSet
    split
    · split
      · exact juGet_all hR.batt hQ.battP _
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

/-- The child registration keeps `RGP`. -/
theorem rfChild_keepP {reg : Regs} (hR : RGN reg) (hQ : RGP reg) (label axis : Nat) (pc : Cape)
    (pd batt cd : Noun) {q : Bool × Regs} (h : rfChild label axis pc pd batt cd reg = some q) : RGP q.2 := by
  unfold rfChild at h
  obtain ⟨past, hpast, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fc, fd, hfore⟩ := pullLoop_mk axis pc pd
  rw [hfore] at hpast h
  obtain ⟨l, hl, hlp⟩ := rfCands_retP hR hQ fc fd
  rw [hl] at hpast
  cases hpast
  exact rfPast_keepP label _ batt axis cd hR hQ l q hlp h

/-- **`+register-fast` keeps `RGP`**, whatever its products. -/
theorem registerFastN_keepP {reg : Regs} (hR : RGN reg) (hQ : RGP reg) (clue prod : Sock) {p : Bool × Regs}
    (h : registerFastN clue prod reg = some p) : RGP p.2 := by
  unfold registerFastN at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; exact hQ)
    | (unfold rfRoot at h
       obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.mp h
       subst e
       exact registerTemplateN_keepP hR hQ (pathN_cons _ pathN_nil) hr)
    | exact rfChild_keepP hR hQ _ _ _ _ _ _ h

/-- **The roll of the `%fast` branch keeps `RGP`**: the paths of the ovum passed `isLest`. -/
theorem fastRoll_keepP : ∀ (p : Noun) (reg r : Regs), RGN reg → RGP reg → fastRoll p reg = some r → RGP r
  | Noun.atom v, reg, r, hR, hQ, h => by
    simp only [fastRoll] at h
    split at h
    · cases h; exact hQ
    · cases h
  | Noun.cell (Noun.atom _) _, _, _, _, _, h => by simp [fastRoll] at h
  | Noun.cell (Noun.cell pax tem) rest, reg, r, hR, hQ, h => by
    simp only [fastRoll] at h
    split at h
    · rename_i hl
      cases hk : sockOfNoun? tem with
      | none => rw [hk] at h; cases h
      | some k =>
        rw [hk] at h
        simp only [Option.bind_some] at h
        cases hr : registerTemplateN pax k (A 0) reg with
        | none => rw [hr] at h; cases h
        | some reg' =>
          rw [hr] at h
          exact fastRoll_keepP rest reg' r (registerTemplateN_keep hR (isLest_cell hl) hr)
            (registerTemplateN_keepP hR hQ (pathN_of_lest hl) hr) h
    · cases h

/-! ## The scan of a `%full` poke -/

/-- The invariant of the registrations with the paths. -/
def RGR (r : Regs) : Prop := RGN r ∧ RGP r

/-- **`+register-fast` keeps `RGN` with `RGP`**: the premise under which the analysis keeps it (`skaPoke_rg`). -/
theorem fastKeep_ring {env : Env Regs} (he : env.registerFast = registerFastN) : FastKeep env RGR :=
  fun h f r p hr hp => by
    rw [he] at hp
    exact ⟨registerFastN_keep hr.1 h f hp, registerFastN_keepP hr.1 hr.2 h f hp⟩

/-- `skaPokeB` keeps any predicate of the registrations that `+register-fast` keeps. -/
theorem skaPokeB_rg {R : Type} {env : Env R} {RG : R → Prop} (hF : FastKeep env RG)
    {jet : (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat}
    {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell} (hR : RG reg)
    (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) : RG reg' := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  exact skaPoke_rg hF hR hsk

/-- **The scan of a `%full` poke keeps the paths of the registrations and `ColeRing`** (`+ska-poke` with its
`+ska-cole-update`). -/
theorem scanX_ring {env : Env Regs} (he : env.registerFast = registerFastN)
    {jet : H → JX M Regs → (Bell → Option Datum) → Regs → Bell → Bool} {fold frozen : Bool} {n : Nat}
    {bf : BEnv M → Nat} {root : Ident} {L : LongB M} {j : JX M Regs} {hot : H}
    {r : Bell × LongB M × JX M Regs × Noun} (hR : RGN j.reg) (hQ : RGP j.reg) (hC : ColeRing j.cole)
    (h : scanX env jet fold frozen n bf XN root L j hot = some r) :
    RGP r.2.2.1.reg ∧ ColeRing r.2.2.1.cole := by
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  dsimp only at h4 ⊢
  have hrg : RGR reg' := skaPokeB_rg (fastKeep_ring he) ⟨regsOK_N.fresh _ hR, rgp_fresh hQ⟩ hk
  exact ⟨rgp_fresh hrg.2, coleUpdate_ring hrg.2.coreK _ _ _ hC h4⟩

/-- The scan arm of `%full`. -/
theorem scanArmX_ring {env : Env Regs} (he : env.registerFast = registerFastN)
    {jet : H → JX M Regs → (Bell → Option Datum) → Regs → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M Regs → Nat} {bf : BEnv M → Nat} {s f : Noun} {L : LongB M}
    {j : JX M Regs} {hot : H} {r : Bell × LongB M × JX M Regs × Noun} (hR : RGN j.reg) (hQ : RGP j.reg)
    (hC : ColeRing j.cole) (h : scanArmX env jet fold frozen fuel bf XN s f L j hot = some r) :
    RGP r.2.2.1.reg ∧ ColeRing r.2.2.1.cole :=
  scanX_ring he hR hQ hC (scanArmX_some h)

/-! ## The `%fast` branch -/

/-- **The `%fast` branch keeps the paths of the registrations and `ColeRing`**: without a reset `call.cole` stays;
with one it is `+ska-cole-restore`, `coleUpdate` from the empty table at the registrations of the roll. -/
theorem fastPokeN_ring {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    {q : JX M Regs × PokeM.Cache M TM (CRX M)} (hR : RGN st.jets.reg) (hQ : RGP st.jets.reg)
    (hC : ColeRing st.jets.cole) (h : fastPokeN st reset p = some q) : RGP q.1.reg ∧ ColeRing q.1.cole := by
  unfold fastPokeN at h
  obtain ⟨reg, hr, h⟩ := Option.bind_eq_some_iff.mp h
  have hR0 : RGN (if reset then (⟨A 0, A 0, A 0, A 0, A 0⟩ : Regs) else XN.fresh st.jets.reg) := by
    cases reset with
    | true => exact rgN_empty (A 0)
    | false => exact regsOK_N.fresh _ hR
  have hQ0 : RGP (if reset then (⟨A 0, A 0, A 0, A 0, A 0⟩ : Regs) else XN.fresh st.jets.reg) := by
    cases reset with
    | true => exact rgp_empty (A 0)
    | false => exact rgp_fresh hQ
  have hQ1 : RGP reg := fastRoll_keepP p _ reg hR0 hQ0 hr
  cases reset with
  | false =>
    simp only [Bool.false_eq_true, if_false, Option.some.injEq] at h
    subst h
    exact ⟨rgp_fresh hQ1, hC⟩
  | true =>
    simp only [if_true] at h
    obtain ⟨cole, hc, e⟩ := Option.map_eq_some_iff.mp h
    subst e
    exact ⟨rgp_fresh hQ1, coleUpdate_ring hQ1.coreK _ _ _ coleRing_empty hc⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.ring_of_path
#print axioms Formalization.SkaModel.Total.coleUpdate_ring
#print axioms Formalization.SkaModel.Total.registerFastN_keepP
#print axioms Formalization.SkaModel.Total.fastRoll_keepP
#print axioms Formalization.SkaModel.Total.scanX_ring
#print axioms Formalization.SkaModel.Total.fastPokeN_ring
