import proofs.Total.RegFastRet
import proofs.Link.State.JugLaws
import proofs.Link.Library.JugOps

/-!
# `+register-fast` and `+register-template`

The models of `+index-arms` (`Regs.indexArms`, Hoon 1287), `+register-template` (`Regs.registerTemplate`, Hoon
1255) and `+register-fast` (`Regs.registerFast`, Hoon 1162) on the typed `Regs`, each with the text of its Hoon
arm.  The jugs are typed, so `+get:ju`, `+put:ju`, `+has:ju`, `+uni:in` and `+tap:in` cannot fail, and what is left
as `none` is what the Hoon itself checks: the `?>` of `+register-template`, the normalization on a cell cape over
an atom, `+huge:so` and `+darn:so`.

* `juGetF_jug`, `juPutF_jug`, `juHasF_jug`, `tapF_fs`, `setUniN_fs`: the models of the library gates on the nouns of
  typed jugs and sets give the nouns of the typed operations (what the generated links of the two arms read).
* **`Regs.registerFast_ret`**: `+register-fast` returns on loosely tidy products, at every value of the
  registrations (why: the head of `RegFastRet.lean`).
* `fastOK_N`, `regsOK_N`: the two premises of the stack of the poke about the registrations.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon Formalization.Compiler Formalization.Link
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Jug

/-! ## The functions -/

noncomputable section

namespace Regs

/-- The loop of `+index-arms` (Hoon 1291 to 1296). -/
def indexLoop (pax : Pax) : Noun → FinMap Noun (FinMap Pax Unit) → FinMap Noun (FinMap Pax Unit)
  | Noun.cell h t, arms =>
    match h with
    | Noun.cell _ _ =>
      match t with
      | Noun.cell _ _ => indexLoop pax t (indexLoop pax h (putJu arms (C h t) pax))
      | _ => indexLoop pax h (putJu arms (C h t) pax)
    | _ => putJu arms (C h t) pax
  | _, arms => arms

/-- `+index-arms` (Hoon 1287). -/
def indexArms (batt : Noun) (pax : Pax) (arms : FinMap Noun (FinMap Pax Unit)) : FinMap Noun (FinMap Pax Unit) :=
  if Treap.has (getJu arms batt) pax then arms else indexLoop pax batt arms

/-- The writes of `+register-template` (Hoon 1278 to 1284) for the normalized template with the battery `batt`. -/
def put (pax : Pax) (tem : Tem) (batt clue : Noun) (reg : Regs) : Option Regs :=
  if pax.tail.isEmpty then
    if !Ca.all tem.cape then none else
    some ⟨putJu reg.root tem.data pax, putJu reg.core pax tem, reg.batt, indexArms batt pax reg.arms,
      (pax, tem, clue) :: reg.new⟩
  else
    some ⟨reg.root, putJu reg.core pax tem, putJu reg.batt batt pax, indexArms batt pax reg.arms,
      (pax, tem, clue) :: reg.new⟩

/-- `+register-template` from its normalized template on (Hoon 1275 to 1284). -/
def tem (pax : Pax) (t : Tem) (clue : Noun) (reg : Regs) : Option Regs :=
  if Treap.has (getJu reg.core pax) t then some reg else
  match So.hed t.1 with
  | Sock.mk bc (Noun.cell bh bt) => if !Ca.all bc then none else put pax t (C bh bt) clue reg
  | _ => none

/-- **`+register-template`** (Hoon 1255); the normalization of the template (1259 to 1273) is `normCD`, and what
it gives is a template (`Tem.ofSock?`, which does not fail there: `ofSock?_normCD`). -/
def registerTemplate (pax : Pax) (t : Sock) (clue : Noun) (reg : Regs) : Option Regs :=
  match t with
  | Sock.void => none
  | Sock.mk c d =>
    (normCD c d).bind fun n => (Tem.ofSock? (Sock.mk n.1 n.2)).bind fun t => tem pax t clue reg

/-- `sock-loop` of `+register-fast` (Hoon 1231 to 1243) on the templates of a path: the template of the child,
where a template of the parent holds of `fore`. -/
def socks (fore : Sock) (battD : Noun) (axis : Nat) : List Tem → Option (Option Sock)
  | i :: t =>
    (So.huge i.1 fore).bind fun h =>
      if h then (So.darn (Sock.mk (Cape.cell Cape.yes Cape.no) (C battD (A 0))) axis i.1).map some
      else socks fore battD axis t
  | [] => some none

/-- `past-loop` of `+register-fast` (Hoon 1224 to 1243) on the candidate paths of the parent. -/
def past (label : Nat) (fore : Sock) (battD : Noun) (axis : Nat) (clue : Noun) (reg : Regs) :
    List Pax → Option (Bool × Regs)
  | p :: t =>
    (socks fore battD axis ((Treap.tap (getJu reg.core p)).map Prod.fst)).bind fun m =>
      match m with
      | some tm => (registerTemplate ⟨label, p.toList⟩ tm clue reg).map fun r => (false, r)
      | none => past label fore battD axis clue reg t
  | [] => some (true, reg)

/-- The root registrations of the noun of `fore`, where it is known whole (Hoon 1219 to 1221). -/
def rootSet (fc : Cape) (fd : Noun) (reg : Regs) : FinMap Pax Unit :=
  if Treap.has reg.root fd && Ca.all fc then getJu reg.root fd else Treap.empty

/-- The registrations of the battery of `fore` (Hoon 1224 to 1227). -/
def battSet (fc : Cape) (fd : Noun) (reg : Regs) : FinMap Pax Unit :=
  match So.pullLoop fc fd 2 with
  | Sock.mk bc (Noun.cell bh bt) => if Ca.all bc then getJu reg.batt (C bh bt) else Treap.empty
  | _ => Treap.empty

/-- The candidate paths of the parent, `past` of `+register-fast` (Hoon 1213 to 1227). -/
def cands (fore : Sock) (reg : Regs) : Option (List Pax) :=
  match fore with
  | Sock.void => none
  | Sock.mk fc fd => some ((Treap.tap (uniIn (rootSet fc fd reg) (battSet fc fd reg))).map Prod.fst)

/-- The child registration of `+register-fast` from `fore` on (Hoon 1211 to 1248). -/
def child (label axis : Nat) (pc : Cape) (pd batt cd : Noun) (reg : Regs) : Option (Bool × Regs) :=
  (cands (So.pullLoop pc pd axis) reg).bind fun l => past label (So.pullLoop pc pd axis) batt axis cd reg l

/-- **`+register-fast`** (Hoon 1162) on the products of the hint and of the hinted formula: whether a child
registration missed its parent, and the registrations. -/
def registerFast (clue prod : Sock) (reg : Regs) : Option (Bool × Regs) :=
  match clue, prod with
  | Sock.void, _ => some (false, reg)
  | _, Sock.void => some (false, reg)
  | Sock.mk cc cd, Sock.mk pc pd =>
    if !Ca.all cc then some (false, reg) else
    match cd with
    | Noun.cell name (Noun.cell (Noun.cell dh dt) _) =>
      match labelOf name with
      | none => some (false, reg)
      | some label =>
        if !saneTas label then some (false, reg) else
        match fastParent (C dh dt) with
        | none => some (false, reg)
        | some none =>
          if !Ca.all pc then some (false, reg) else
          match pd with
          | Noun.cell (Noun.cell _ _) _ =>
            (registerTemplate ⟨label, []⟩ (Sock.mk pc pd) cd reg).map fun r => (false, r)
          | _ => some (false, reg)
        | some (some axis) =>
          if !(decide (axis > 1) && cap axis == 3) then some (false, reg) else
          match So.pullLoop pc pd 2 with
          | Sock.mk bc (Noun.cell bh bt) =>
            if !Ca.all bc then some (false, reg) else child label axis pc pd (C bh bt) cd reg
          | _ => some (false, reg)
    | _ => some (false, reg)

end Regs

end

/-! ## The nouns of typed jugs -/

theorem jugOK_toNoun {κ ν : Type} [DecidableEq κ] [TKey κ] [TKey ν] (a : FinMap κ (FinMap ν Unit)) :
    JugOK a.jugNoun :=
  jugOK_jugNoun a

/-- A member of a set of the noun of a jug is the noun of a member. -/
theorem jug_member {κ ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq ν] [TKey ν] (a : FinMap κ (FinMap ν Unit))
    {k s x : Noun} (hg : Get a.jugNoun k s) (hx : Has s x) : ∃ v : ν, x = TKey.enc v := by
  obtain ⟨_, q, -, -, rfl⟩ := (FinMap.get_toNoun _ a k s).1 hg
  obtain ⟨v, -, rfl⟩ := (fs_has q x).1 hx
  exact ⟨v, rfl⟩

/-! ## The library gates on the nouns of typed jugs -/

section Jug

variable {κ ν : Type} [DecidableEq κ] [TKey κ] [DecidableEq ν] [TKey ν]

theorem juGetF_jug (a : FinMap κ (FinMap ν Unit)) (k : κ) :
    juGetF mugF (TKey.enc k) a.jugNoun = some (Treap.setNoun (getJu a k)) := juGetF_T a k

theorem juPutF_jug (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) :
    juPutF mugF (TKey.enc k) (TKey.enc v) a.jugNoun = some (putJu a k v).jugNoun := juPutF_T a k v

theorem juHasF_jug (a : FinMap κ (FinMap ν Unit)) (k : κ) (v : ν) :
    juHasF mugF (TKey.enc k) (TKey.enc v) a.jugNoun = some (Treap.has (getJu a k) v) := by
  obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF (Treap.setNoun (getJu a k)) (TKey.enc v) (fs_isSet _)
  have e : t = Treap.has (getJu a k) v := by
    rw [Bool.eq_iff_iff, hiff, fs_has]
    exact ⟨fun ⟨k', h, e⟩ => TKey.enc_inj _ _ e ▸ h, fun h => ⟨v, h, rfl⟩⟩
  subst e
  unfold juHasF
  rw [juGetF_jug, Option.bind_some]
  exact ht

/-- `+tap:in` on the noun of a set. -/
theorem tapF_fs (s : FinMap κ Unit) :
    tapF (Treap.setNoun s) (A 0) = some (listN (((Treap.tap s).map Prod.fst).map TKey.enc)) := by
  rw [(tapF_set (fs_isSet s)).1, fs_tapList]

/-- `+uni:in` on the nouns of two sets. -/
theorem setUniN_fs (a b : FinMap κ Unit) :
    setUniN (Treap.setNoun a) (Treap.setNoun b) = some (Treap.setNoun (uniIn a b)) := by
  obtain ⟨out, ho, hs, hh⟩ := setUniN_spec (fs_isSet a) (fs_isSet b)
  have hu : ∀ k, Treap.has (uniIn a b) k = true ↔ Treap.has a k = true ∨ Treap.has b k = true := fun k => by
    have e : ∀ m : FinMap κ Unit, Treap.has m k = true ↔ Treap.get m k = some () := fun m => by
      unfold Treap.has
      cases Treap.get m k <;> simp
    rw [e, e, e, get_uniIn]
  rw [ho, fs_eq (uniIn a b) hs fun kn => by
    rw [hh, fs_has a, fs_has b]
    constructor
    · rintro (⟨k, h, rfl⟩ | ⟨k, h, rfl⟩)
      · exact ⟨k, (hu k).2 (Or.inl h), rfl⟩
      · exact ⟨k, (hu k).2 (Or.inr h), rfl⟩
    · rintro ⟨k, h, rfl⟩
      rcases (hu k).1 h with h | h
      · exact Or.inl ⟨k, h, rfl⟩
      · exact Or.inr ⟨k, h, rfl⟩]

end Jug

theorem ofSock?_normCD {c : Cape} {d : Noun} {n : Cape × Noun} (hn : normCD c d = some n) :
    ∃ h, Tem.ofSock? (Sock.mk n.1 n.2) = some ⟨Sock.mk n.1 n.2, h⟩ :=
  ⟨⟨tidy_normSockH (s := Sock.mk c d) (by simp [normSockH, hn]), Sock.noConfusion⟩, Tem.ofSock?_of _⟩

/-! ## The typed `+register-fast` returns -/

/-- `+register-template` returns on a template whose normalization has a head `[& batt]` with `batt` a cell,
when a root path comes with a template that is known whole. -/
theorem Regs.registerTemplate_ret (reg : Regs) (pax : Pax) (clue : Noun) {c : Cape} {d : Noun} {n : Cape × Noun}
    (hn : normCD c d = some n) {bh bt : Noun} (hh : So.hed (Sock.mk n.1 n.2) = Sock.mk Cape.yes (C bh bt))
    (hroot : pax.tail.isEmpty = true → Ca.all n.1 = true) :
    ∃ r, Regs.registerTemplate pax (Sock.mk c d) clue reg = some r := by
  obtain ⟨h, ho⟩ := ofSock?_normCD hn
  simp only [Regs.registerTemplate, hn, Option.bind_some, ho, Regs.tem]
  split
  · exact ⟨reg, rfl⟩
  · simp only [hh, Ca.all, Bool.not_true, Bool.false_eq_true, ite_false, Regs.put, Tem.cape_mk]
    split
    · rename_i hx
      simp [hroot hx]
    · exact ⟨_, rfl⟩

/-- `sock-loop` returns, and a template it finds is the template of a child: a cell cape `[& c]` over
`[batt d]`, loosely tidy (no cell cape over an atom; it may hold `[| |]`, which `+darn:so` can make). -/
theorem Regs.socks_ret {fore : Sock} (hf : TidyLoose fore) (b : Noun) {axis : Nat} (h1 : 1 < axis)
    (h3 : cap axis = 3) :
    ∀ l : List Tem, ∃ m, Regs.socks fore b axis l = some m ∧
      ∀ tem, m = some tem → ∃ c d, tem = Sock.mk (Cape.cell Cape.yes c) (C b d) ∧ TidyLooseC c d
  | [] => ⟨none, rfl, fun _ h => by cases h⟩
  | i :: l => by
    obtain ⟨x, hx⟩ := huge_tidyLoose (tidy_loose i.2.1) hf
    obtain ⟨m, hm, hmm⟩ := Regs.socks_ret hf b h1 h3 l
    obtain ⟨c, d, hd⟩ := darn_child h1 h3 b i.2.2
    have hT : TidyLoose (Sock.mk (Cape.cell Cape.yes c) (C b d)) :=
      tidyLoose_darn (one := Sock.mk (Cape.cell Cape.yes Cape.no) (C b (A 0))) (by simp [TidyLoose, TidyLooseC])
        (tidy_loose i.2.1) hd
    unfold Regs.socks
    simp only [hx, Option.bind_some]
    cases x with
    | true =>
      refine ⟨some (Sock.mk (Cape.cell Cape.yes c) (C b d)), by simp [hd], fun tem ht => ?_⟩
      cases ht
      exact ⟨c, d, rfl, hT.2⟩
    | false => exact ⟨m, by simpa using hm, hmm⟩

/-- **`past-loop` returns.** -/
theorem Regs.past_ret (reg : Regs) (label : Nat) {fore : Sock} (hf : TidyLoose fore) (bh bt : Noun)
    {axis : Nat} (h1 : 1 < axis) (h3 : cap axis = 3) (clue : Noun) :
    ∀ l : List Pax, ∃ q, Regs.past label fore (C bh bt) axis clue reg l = some q
  | [] => ⟨_, rfl⟩
  | p :: l => by
    obtain ⟨m, hm, hmm⟩ := Regs.socks_ret hf (C bh bt) h1 h3 ((Treap.tap (getJu reg.core p)).map Prod.fst)
    obtain ⟨q, hq⟩ := Regs.past_ret reg label hf bh bt h1 h3 clue l
    unfold Regs.past
    simp only [hm, Option.bind_some]
    cases m with
    | none => exact ⟨q, hq⟩
    | some tem =>
      obtain ⟨c, d, rfl, ht⟩ := hmm tem rfl
      obtain ⟨n, hn, hh⟩ := normCD_child (b := C bh bt) ht
      obtain ⟨r, hr⟩ := Regs.registerTemplate_ret reg ⟨label, p.toList⟩ clue hn hh (by simp [Pax.toList])
      exact ⟨(false, r), by simp [hr]⟩

/-- **`+register-fast` returns** on loosely tidy products (no cell cape over an atom; `[| |]` allowed). -/
theorem Regs.registerFast_ret (reg : Regs) (clue : Sock) {prod : Sock} (hp : TidyLoose prod) :
    ∃ p, Regs.registerFast clue prod reg = some p := by
  unfold Regs.registerFast
  repeat' split
  all_goals first
    | exact ⟨_, rfl⟩
    | skip
  · -- the root
    rename_i hall _ a b t
    have hn := normCD_all _ (C (C a b) t) (by simpa using hall) hp
    obtain ⟨r, hr⟩ := Regs.registerTemplate_ret reg ⟨_, []⟩ _ hn (bh := a) (bt := b) rfl (fun _ => rfl)
    exact ⟨(false, r), by rw [hr]; rfl⟩
  · -- the child
    rename_i axis _ hax _ _ bh bt _ _
    have hax' : 1 < axis ∧ cap axis = 3 := by simpa using hax
    obtain ⟨fc, fd, hfore⟩ := pullLoop_mk axis _ _
    have hft := tidyLoose_pullLoop axis _ _ hp
    obtain ⟨q, hq⟩ := Regs.past_ret reg _ hft bh bt hax'.1 hax'.2 _
      ((Treap.tap (uniIn (Regs.rootSet fc fd reg) (Regs.battSet fc fd reg))).map Prod.fst)
    refine ⟨q, ?_⟩
    unfold Regs.child
    rw [hfore] at hq ⊢
    simpa only [Regs.cands, Option.bind_some] using hq

/-! ## The two premises of the stack -/

/-- **(FAST)**: at `env.registerFast = Regs.registerFast`, `+register-fast` returns on loosely tidy products. -/
theorem fastOK_N {env : Env Regs} (he : env.registerFast = Regs.registerFast) : FastOK env :=
  fun h f r _ hf hn => by
    rw [he] at hn
    obtain ⟨p, hp⟩ := Regs.registerFast_ret r h hf
    rw [hp] at hn
    cases hn

/-- **(REGS)**: every template of `core` is the noun of a tidy sock. -/
theorem regsOK_N : RegsOK XN where
  core := fun r => coreOK_of_get r.core.jugNoun fun k s hk =>
    temsOK_of_has s fun x hx => by
      obtain ⟨t, rfl⟩ := jug_member r.core hk hx
      exact ⟨t.1, sockOfNoun?_toNoun t.1, t.2.1, t.2.2⟩

end Formalization.SkaModel.Total
