import proofs.Sound.Analysis.BakeHaltNorm
import proofs.Sound.Analysis.KnowMeets
import proofs.Sound.Analysis.TidyRet

/-!
# `BakeDrops` from three facts about the poke's analysis

`BakeDrops` (`BakeHaltNorm.lean`) asks, per poke, a finite `U` holding every
bell whose bake changes and a set `Rs` of states from which every step of the
worklist returns.  This file proves it (`bakeDropsAt_of`, `bakeDrops_of_ok`)
from what the analysis of the poke gives:

* **`U`**: the bells `+know` can list as sites of a nomm are its `%2` infos
  and `%mean` traps (`siteBells`, `knowGo_tp`), and the callees a step
  touches are sites of `cur`'s datum now or under an older bake (`StepInv.out`).
  So `U` is the `siteBells` of the datums of the finitely many bells that
  have one (`datBells`, `pokeDat_mem`).
* **No crash** (`StepInv`): `+know` with `idc` returns on a nomm with no `%10`
  at axis `0` (`knowGo_nf_some`, `NoAx0Dat` of `poke_datFacts`); `+huge:so`
  and `+norm-sock` return on loosely tidy socks (`huge_tidyLoose`,
  `normSockH_tidyLoose`).  A loosely tidy sock (`TidyLoose`,
  `PassEntryKnow.lean`) is a tidy one that may hold cells `[| |]`: the sock
  `[[| |] 0 0]` of a cons of two unknown nouns is loosely tidy and not tidy.
  `+uni-sock`, `+purr:so`, the meet and `+know`'s products and sites
  (`knowGo_tp`, from loosely tidy datum products) keep socks loosely tidy.
  The bake and the rebake (`bakeOf_some`, `rebakeG_some`) are tidy, because
  each is a code requirement or made by `+norm-sock`.  Every queued bell has
  a datum (it is a site of a datum, `BakeEnvOK.calls`) and a bake (bakes are
  never dropped).
* **Variants**: `+pick:so` returns on a code bell with a tidy code
  requirement because its variants are tidy (`InvB.varsTidy`: a bake is the
  code requirement or a `+norm-sock`, `bakes_norm`).

What is left is `PokeBakeOK`: `BakeEnvOK` of the environment of every poke from an `InvB` state, two facts about the
poke's datums, `calls` and `tp` (owner: the analysis).
-/

namespace Formalization
namespace SkaModel

open Nock Ana Bake

namespace Bake

variable {M : Type → Type → Type} [Treap M]

/-! ## Loosely tidy socks through the bake -/

theorem normCD_tidyLoose : ∀ {c : Cape} {d : Noun}, TidyLooseC c d → ∃ p, normCD c d = some p := by
  intro c
  induction c with
  | no => intro d _; exact ⟨_, rfl⟩
  | yes => intro d _; exact ⟨_, rfl⟩
  | cell h t ih1 ih2 =>
    intro d hc
    cases d with
    | atom a => exact absurd hc id
    | cell x y =>
      obtain ⟨l, hl⟩ := ih1 hc.1
      obtain ⟨r, hr⟩ := ih2 hc.2
      simp [normCD, hl, hr]

/-- **`+norm-sock` does not crash on a loosely tidy sock**: its one crash is
`-.data` on a cell cape over atom data. -/
theorem normSockH_tidyLoose {s : Sock} (h : TidyLoose s) : ∃ s', normSockH s = some s' := by
  cases s with
  | void => exact ⟨_, rfl⟩
  | mk c d =>
    obtain ⟨p, hp⟩ := normCD_tidyLoose (c := c) (d := d) h
    exact ⟨Sock.mk p.1 p.2, by simp [normSockH, hp]⟩

/-- `+norm-sock` does not crash on a tidy sock. -/
theorem normSockH_tidy {s : Sock} (h : Tidy s) : ∃ s', normSockH s = some s' :=
  normSockH_tidyLoose (tidy_loose h)

theorem tidyLoose_uniSock : ∀ (k : Nat) (a b : Sock), So.depth a + So.depth b < k → TidyLoose a → TidyLoose b →
    TidyLoose (uniSock a b) := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro a b hk ha hb
    refine uniSock_cases a b TidyLoose ha hb fun ah aT da bh bT db ea eb => ?_
    subst ea; subst eb
    have d1 := So.depth_hed_lt (ch := ah) (ct := aT) (d := da)
    have d2 := So.depth_hed_lt (ch := bh) (ct := bT) (d := db)
    have d3 := So.depth_tel_lt (ch := ah) (ct := aT) (d := da)
    have d4 := So.depth_tel_lt (ch := bh) (ct := bT) (d := db)
    exact tidyLoose_knit (ih _ _ (by omega) (tidyLoose_hed ha) (tidyLoose_hed hb))
      (ih _ _ (by omega) (tidyLoose_tel ha) (tidyLoose_tel hb))

theorem tidyLoose_purrData (d1 d2 : Noun) : TidyLoose (So.purrData d1 d2) := by
  fun_induction So.purrData d1 d2 with
  | case1 => trivial
  | case2 _ _ _ _ _ ih1 ih2 => exact tidyLoose_knit ih1 ih2
  | case3 => exact tidyLoose_dunno

/-- **`+purr:so` keeps loosely tidy socks.**  The meet of two tidy socks need
not be tidy: of `[[& |] 5 0]` and `[[& |] 6 0]` it is the cons of two unknown
socks, `[[| |] 0 0]`. -/
theorem tidyLoose_purr (one two : Sock) : TidyLoose one → TidyLoose two → TidyLoose (So.purr one two) := by
  fun_induction So.purr one two with
  | case1 => exact fun h _ => h
  | case2 => exact fun _ h => h
  | case3 => exact fun h _ => h
  | case4 => exact fun _ _ => tidyLoose_dunno
  | case5 => exact fun h _ => h
  | case6 => exact fun _ _ => tidyLoose_dunno
  | case7 => exact fun _ _ => tidyLoose_purrData _ _
  | case8 =>
    rename_i ih2 ih1
    exact fun h1 h2 => tidyLoose_knit (ih2 (tidyLoose_hed h1) (tidyLoose_hed h2))
      (ih1 (tidyLoose_tel h1) (tidyLoose_tel h2))
  | case9 =>
    rename_i ih2 ih1
    exact fun h1 h2 => tidyLoose_knit (ih2 (tidyLoose_hed h1) (tidyLoose_hed h2))
      (ih1 (tidyLoose_tel h1) (tidyLoose_tel h2))
  | case10 => exact fun _ _ => tidyLoose_dunno

theorem tidyLoose_meet : ∀ (ks : List Sock) (k : Sock), TidyLoose k → (∀ k' ∈ ks, TidyLoose k') →
    TidyLoose (meet k ks)
  | [], _, h, _ => h
  | k' :: ks, k, h, hs =>
    tidyLoose_meet ks _ (tidyLoose_purr _ _ (hs k' List.mem_cons_self) h)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))

/-- **The bake returns** on a tidy code requirement and loosely tidy socks of
the sites, and is tidy: it is the code requirement or made by `+norm-sock`. -/
theorem bakeOf_some {lessc : Sock} {ks : List Sock} (hl : Tidy lessc) (hk : ∀ k ∈ ks, TidyLoose k) (fixed : Bool) :
    ∃ s, bakeOf fixed lessc ks = some s ∧ Tidy s := by
  cases fixed
  · cases ks with
    | nil =>
      obtain ⟨s, hs⟩ := normSockH_tidy hl
      exact ⟨s, by simpa [bakeOf] using hs, tidy_normSockH hs⟩
    | cons k0 ks0 =>
      obtain ⟨both, hb⟩ := normSockH_tidyLoose (tidyLoose_uniSock _ _ _ (Nat.lt_succ_self _) (tidy_loose hl)
        (tidyLoose_meet ks0 k0 (hk k0 List.mem_cons_self) fun x hx => hk x (List.mem_cons_of_mem _ hx)))
      have hbt : Tidy both := tidy_normSockH hb
      obtain ⟨x, hx⟩ := Ana.huge_tidy hl hbt
      cases x
      · obtain ⟨s, hs⟩ := normSockH_tidy hl
        exact ⟨s, by simp [bakeOf, hb, hx, hs], tidy_normSockH hs⟩
      · exact ⟨both, by simp [bakeOf, hb, hx], hbt⟩
  · exact ⟨lessc, by simp [bakeOf], hl⟩

/-- **The rebake returns** on tidy bakes, and is tidy. -/
theorem rebakeG_some {bake : Sock} {old : Option Sock} (hb : Tidy bake) (ho : ∀ o, old = some o → Tidy o) (g : Nat) :
    ∃ s g', rebakeG bake old g = some (s, g') ∧ Tidy s := by
  cases old with
  | none => exact ⟨bake, g, rfl, hb⟩
  | some o =>
    have hot := ho o rfl
    obtain ⟨x, hx⟩ := Ana.huge_tidy hb hot
    cases x
    · obtain ⟨s, hs⟩ := normSockH_tidyLoose (tidyLoose_purr _ _ (tidy_loose hb) (tidy_loose hot))
      exact ⟨s, g + 1, by simp [rebakeG, hx, hs], tidy_normSockH hs⟩
    · exact ⟨bake, g, by simp [rebakeG, hx], hb⟩

theorem pickFold_some (k : Sock) (hk : TidyLoose k) :
    ∀ (l : List Bell) (b : Option Bell), (∀ v ∈ l, Tidy v.less) → (∀ u, b = some u → Tidy u.less) →
      ∃ b', l.foldl (pickGate k) (some b) = some b' ∧ ∀ u, b' = some u → Tidy u.less
  | [], b, _, hb => ⟨b, rfl, hb⟩
  | v :: l, b, hl, hb => by
    have hv := hl v List.mem_cons_self
    have hl' : ∀ w ∈ l, Tidy w.less := fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨x, hx⟩ := Ana.huge_tidyLoose (tidy_loose hv) hk
    cases x
    · have e : pickGate k (some b) v = some b := by simp [pickGate, hx]
      rw [List.foldl_cons, e]
      exact pickFold_some k hk l b hl' hb
    · cases b with
      | none =>
        have e : pickGate k (some none) v = some (some v) := by simp [pickGate, hx]
        rw [List.foldl_cons, e]
        exact pickFold_some k hk l (some v) hl' (fun u e => by cases e; exact hv)
      | some u =>
        obtain ⟨y, hy⟩ := Ana.huge_tidy (hb u rfl) hv
        have e : pickGate k (some (some u)) v = some (if y then some v else some u) := by simp [pickGate, hx, hy]
        rw [List.foldl_cons, e]
        refine pickFold_some k hk l _ hl' fun w e => ?_
        split at e <;> cases e
        · exact hv
        · exact hb _ rfl

/-- **`+pick` does not crash** on a tidy code requirement, tidy variants and
a loosely tidy sock of the site. -/
theorem pick_some {vars : M Bell (M Bell Unit)} {c : Bell} {k : Sock} (hc : Tidy c.less) (hk : TidyLoose k)
    (hvars : ∀ v, Treap.has (Treap.gut vars c Treap.empty) v = true → Tidy v.less) : ∃ p, pick vars c k = some p := by
  unfold pick
  obtain ⟨x, hx⟩ := Ana.huge_tidyLoose (tidy_loose hc) hk
  rw [hx, Option.bind_some]
  cases x
  · exact ⟨_, rfl⟩
  · obtain ⟨b, hb, _⟩ := pickFold_some k hk ((Treap.rap (Treap.gut vars c Treap.empty)).map Prod.fst) none
      (fun v hv => by
        obtain ⟨⟨v', u'⟩, hm, rfl⟩ := List.mem_map.mp hv
        exact hvars v' ((has_iff _ _).mpr ⟨u', (Treap.mem_rap _ _ _).mp hm⟩))
      (fun u e => by cases e)
    exact ⟨b, by simpa using hb⟩

/-- **The `roll` over the sites returns**, and the callees of `new` are
callees of its sites. -/
theorem newFold_some (vars : M Bell (M Bell Unit)) (hvars : VarsTidy vars) :
    ∀ (l : List Site) (acc : M Bell (List Sock)), (∀ s ∈ l, Tidy s.1.less ∧ TidyLoose s.2) →
      ∃ new, l.foldl (newStep vars) (some acc) = some new ∧
        ∀ b ks, Treap.get new b = some ks → Treap.get acc b ≠ none ∨ ∃ k, (b, k) ∈ l
  | [], acc, _ => ⟨acc, rfl, fun b ks h => Or.inl (by rw [h]; simp)⟩
  | s :: l, acc, hl => by
    obtain ⟨p, hp⟩ := pick_some (vars := vars) (hl s List.mem_cons_self).1 (hl s List.mem_cons_self).2
      (fun v hv => hvars s.1 v hv (hl s List.mem_cons_self).1)
    have hl' : ∀ x ∈ l, Tidy x.1.less ∧ TidyLoose x.2 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    cases p with
    | some v =>
      have h1 : newStep vars (some acc) s = some acc := by simp [newStep, hp]
      obtain ⟨new, hnew, hk⟩ := newFold_some vars hvars l acc hl'
      refine ⟨new, by rw [List.foldl_cons, h1]; exact hnew, fun b ks hb => ?_⟩
      rcases hk b ks hb with h | ⟨k, hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk⟩
    | none =>
      have h1 : newStep vars (some acc) s = some (Treap.put acc s.1 (s.2 :: Treap.gut acc s.1 [])) := by
        simp [newStep, hp]
      obtain ⟨new, hnew, hk⟩ := newFold_some vars hvars l _ hl'
      refine ⟨new, by rw [List.foldl_cons, h1]; exact hnew, fun b ks hb => ?_⟩
      rcases hk b ks hb with h | ⟨k, hk⟩
      · simp only [Treap.get_put] at h
        split at h
        · rename_i e; subst e; exact Or.inr ⟨s.2, List.mem_cons_self⟩
        · exact Or.inl h
      · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk⟩

/-! ## The sites of `+know` -/

/-- The bells `+know` can list as sites of a nomm: its `%2` infos and its
`%mean` traps. -/
def siteBells : Nomm → List Bell
  | Nomm.cons p q => siteBells p ++ siteBells q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q info => siteBells p ++ siteBells q ++ (info.map (·.1)).toList
  | Nomm.n3 p => siteBells p
  | Nomm.n4 p => siteBells p
  | Nomm.n5 p q => siteBells p ++ siteBells q
  | Nomm.n6 p q r => siteBells p ++ siteBells q ++ siteBells r
  | Nomm.n7 p q => siteBells p ++ siteBells q
  | Nomm.n10 _ v q => siteBells v ++ siteBells q
  | Nomm.n11s _ q _ => siteBells q
  | Nomm.n11d _ h q _ => siteBells h ++ siteBells q
  | Nomm.n12 p q => siteBells p ++ siteBells q
  | Nomm.mean p b q _ _ => siteBells p ++ [b] ++ siteBells q

/-- The sites `r` extends `st` with have a bell of `A` and a loosely tidy sock. -/
def SitesIn (st r : List Site) (A : List Bell) : Prop := ∀ s ∈ r, s ∈ st ∨ (s.1 ∈ A ∧ TidyLoose s.2)

theorem SitesIn.refl (st : List Site) (A : List Bell) : SitesIn st st A := fun _ h => Or.inl h

theorem SitesIn.trans {st l r : List Site} {A B : List Bell} (ha : SitesIn st l A) (hb : SitesIn l r B) :
    SitesIn st r (A ++ B) := fun s hs => by
  rcases hb s hs with h | ⟨h1, h2⟩
  · rcases ha s h with h' | ⟨h1, h2⟩
    · exact Or.inl h'
    · exact Or.inr ⟨List.mem_append_left _ h1, h2⟩
  · exact Or.inr ⟨List.mem_append_right _ h1, h2⟩

theorem SitesIn.mono {st r : List Site} {A B : List Bell} (h : SitesIn st r A) (hs : ∀ x ∈ A, x ∈ B) :
    SitesIn st r B := fun s hm => (h s hm).imp id fun ⟨h1, h2⟩ => ⟨hs _ h1, h2⟩

theorem SitesIn.cons {st l : List Site} {A : List Bell} (h : SitesIn st l A) {b : Bell} {k : Sock}
    (hk : TidyLoose k) :
    SitesIn st ((b, k) :: l) (A ++ [b]) := fun s hs => by
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Or.inr ⟨List.mem_append_right _ List.mem_cons_self, hk⟩
  · exact (h s hs).imp id fun ⟨h1, h2⟩ => ⟨List.mem_append_left _ h1, h2⟩

theorem annoTP_lit (x : Noun) : AnnoTP (litAnno x) := ⟨tidy_yes x, piNorm_atom 0⟩

/-- **`+know` keeps loosely tidy socks**: from a subject with a loosely tidy
sock and a normal provenance, and datums whose products are, the product is,
and every site it adds is a bell of `siteBells` with a loosely tidy sock. -/
theorem knowGo_tp (fold : Bool) {dat : Bell → Option Datum} (res : Bell → Sock → Option Bell)
    (hdat : ∀ b d, dat b = some d → AnnoTP ⟨d.prod, d.map⟩) :
    ∀ (nm : Nomm) (sub : Anno) (st : List Site) (r : (Nomm × Anno) × List Site),
      knowGo fold dat res nm sub st = some r → AnnoTP sub → AnnoTP r.1.2 ∧ SitesIn st r.2 (siteBells nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, r1, hr1, h⟩ := h
    obtain ⟨a1, a2⟩ := ihp sub st l hl hs
    obtain ⟨b1, b2⟩ := ihq sub l.2 r1 hr1 hs
    split at h <;> (cases h; refine ⟨?_, a2.trans b2⟩)
    · exact annoTP_lit _
    · exact annoTP_knit a1 b1
  | n0 p =>
    intro sub st r h hs
    simp only [knowGo] at h
    split at h
    · cases h; exact ⟨annoTP_void, SitesIn.refl _ _⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨prod, hprod, h⟩ := h
      have hp : AnnoTP prod := by
        split at hprod
        · cases hprod; exact hs
        · simp only [Option.map_eq_some_iff] at hprod
          obtain ⟨s', hs', rfl⟩ := hprod
          exact ⟨tidyLoose_pull hs.1 hs', piNorm_slot _ _ hs.2⟩
      split at h <;> (cases h; refine ⟨?_, SitesIn.refl _ _⟩)
      · exact ⟨hp.1, piNorm_atom 0⟩
      · exact hp
  | n1 p =>
    intro sub st r h _
    simp only [knowGo, Option.some.injEq] at h
    cases h
    exact ⟨annoTP_lit _, SitesIn.refl _ _⟩
  | n2 p q info ihp ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs1, f, hf, h⟩ := h
    obtain ⟨a1, a2⟩ := ihp sub st s hs1 hs
    obtain ⟨b1, b2⟩ := ihq sub s.2 f hf hs
    split at h
    · cases h
      exact ⟨annoTP_dunno, (a2.trans b2).mono fun x hx => List.mem_append_left _ hx⟩
    · rename_i b mk _a
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨pr, hpr, v, _, rfl⟩ := h
      refine ⟨?_, ((a2.trans b2).cons a1.1).mono fun x hx => by simpa [siteBells] using hx⟩
      unfold siteProd at hpr
      split at hpr
      · simp only [Option.map_eq_some_iff] at hpr
        obtain ⟨sk, hsk, rfl⟩ := hpr
        exact ⟨evSockOf_tidy a1.1 _ _ hsk, piNorm_compose a1.2 _⟩
      cases hpr
      dsimp only
      split
      · exact annoTP_dunno
      · rename_i d hd
        exact ⟨(annoTP_patchProd a1.1 d.map d.prod (hdat b d hd)).1, piNorm_compose a1.2 _⟩
  | n3 p ih =>
    intro sub st r h hs
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, h⟩ := h
    have := (ih sub st r' hr hs).2
    split at h <;> (cases h; refine ⟨?_, this⟩)
    · exact annoTP_lit _
    · exact annoTP_dunno
  | n4 p ih =>
    intro sub st r h hs
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, h⟩ := h
    have := (ih sub st r' hr hs).2
    split at h <;> (cases h; refine ⟨?_, this⟩)
    · exact annoTP_lit _
    · exact annoTP_dunno
  | n5 p q ihp ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have := (ihp sub st a ha hs).2.trans (ihq sub a.2 b hb hs).2
    split at h <;> (cases h; refine ⟨?_, this⟩)
    · exact annoTP_lit _
    · exact annoTP_dunno
  | n6 p q r0 ihp ihq ihr =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨pp, hpp, h⟩ := h
    have a2 := (ihp sub st pp hpp hs).2
    have sub3 : ∀ x ∈ siteBells p ++ siteBells q, x ∈ siteBells (Nomm.n6 p q r0) := fun x hx => by
      simp only [siteBells, List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    have sub4 : ∀ x ∈ siteBells p ++ siteBells r0, x ∈ siteBells (Nomm.n6 p q r0) := fun x hx => by
      simp only [siteBells, List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    split at h
    · obtain ⟨b1, b2⟩ := ihq sub pp.2 r h hs
      exact ⟨b1, (a2.trans b2).mono sub3⟩
    · obtain ⟨b1, b2⟩ := ihr sub pp.2 r h hs
      exact ⟨b1, (a2.trans b2).mono sub4⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨qq, hqq, rr, hrr, rfl⟩ := h
      obtain ⟨b1, b2⟩ := ihq sub pp.2 qq hqq hs
      obtain ⟨c1, c2⟩ := ihr sub qq.2 rr hrr hs
      exact ⟨annoTP_doubleInt b1 c1, (a2.trans b2).trans c2⟩
  | n7 p q ihp ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨a1, a2⟩ := ihp sub st a ha hs
    obtain ⟨b1, b2⟩ := ihq a.1.2 a.2 b hb a1
    split at h <;> (cases h; refine ⟨?_, a2.trans b2⟩)
    · exact annoTP_lit _
    · exact b1
  | n10 ax v q ihv ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨a1, a2⟩ := ihv sub st a ha hs
    obtain ⟨b1, b2⟩ := ihq sub a.2 b hb hs
    split at h
    · cases h; exact ⟨annoTP_lit _, a2.trans b2⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, hs', rfl⟩ := h
      exact ⟨⟨tidyLoose_darn b1.1 a1.1 (darnK_some hs'), piNorm_edit b1.2 a1.2⟩, a2.trans b2⟩
  | n11s tag q body ih =>
    intro sub st r h hs
    simp only [knowGo, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a1, a2⟩ := ih sub st a ha hs
    split at h <;> (cases h; refine ⟨?_, a2⟩)
    · exact annoTP_lit _
    · exact a1
  | n11d tag hh q body ihh ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have a2 := (ihh sub st a ha hs).2
    obtain ⟨b1, b2⟩ := ihq sub a.2 b hb hs
    split at h <;> (cases h; refine ⟨?_, a2.trans b2⟩)
    · exact annoTP_lit _
    · exact b1
  | n12 p q ihp ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    cases h
    exact ⟨annoTP_dunno, (ihp sub st a ha hs).2.trans (ihq sub a.2 b hb hs).2⟩
  | mean p b q body k ihp ihq =>
    intro sub st r h hs
    simp only [knowGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pp, hpp, v, _, qq, hqq, rfl⟩ := h
    obtain ⟨a1, a2⟩ := ihp sub st pp hpp hs
    obtain ⟨b1, b2⟩ := ihq sub _ qq hqq hs
    exact ⟨b1, (a2.cons a1.1).trans b2⟩

/-! ## The touches -/

/-- Every bake is tidy and every sock a callee is told is loosely tidy. -/
def BTidy (st : BSt M) : Prop :=
  (∀ c s, Treap.get st.bak c = some s → Tidy s) ∧
    ∀ c b ks, Treap.get (Treap.gut st.inn c Treap.empty) b = some ks → ∀ k ∈ ks, TidyLoose k

theorem touchStep_out {E : BEnv M} {cur : Bell} {new : M Bell (List Sock)} {c : Bell} {ch ch' : List Bell}
    {st st' : BSt M} (h : touchStep E cur new (some (ch, st)) c = some (ch', st')) : st'.out = st.out := by
  simp only [touchStep, Option.bind_some] at h
  split at h
  · cases h; rfl
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨_, _⟩, _, h⟩ := h
    split at h <;> (cases h; rfl)

/-- **A touch returns** from a tidy state, and keeps it tidy; it keeps every
bake (perhaps changed), and queues at most the callee, which then has a
bake. -/
theorem touchStep_some {E : BEnv M} {cur : Bell} {new : M Bell (List Sock)} {c : Bell} {ch : List Bell}
    {st : BSt M} (hT : BTidy st) (hnew : ∀ b ks, Treap.get new b = some ks → ∀ k ∈ ks, TidyLoose k)
    (hc : c ≠ E.root → Tidy c.less) :
    ∃ ch' st', touchStep E cur new (some (ch, st)) c = some (ch', st') ∧ BTidy st' ∧ st'.out = st.out ∧
      (∀ b s, Treap.get st.bak b = some s → ∃ s', Treap.get st'.bak b = some s') ∧
      ∀ b ∈ ch', b ∈ ch ∨ (b = c ∧ ∃ s, Treap.get st'.bak b = some s) := by
  have hm : ∀ b ks, Treap.get (innUpd new cur c (Treap.gut st.inn c Treap.empty)) b = some ks →
      ∀ k ∈ ks, TidyLoose k := by
    intro b ks hb k hk
    rcases innUpd_get _ _ _ _ _ hb with h0 | h0
    · exact hT.2 c b ks h0 k hk
    · exact hnew c ks h0 k hk
  have hks : ∀ k ∈ ((Treap.tap (innUpd new cur c (Treap.gut st.inn c Treap.empty))).map Prod.snd).flatten,
      TidyLoose k := by
    intro k hk
    obtain ⟨ks, hks, hk⟩ := List.mem_flatten.mp hk
    obtain ⟨⟨b, ks'⟩, hb, rfl⟩ := List.mem_map.mp hks
    exact hm b ks' ((Treap.mem_tap _ _ _).mp hb) k hk
  cases h : touchStep E cur new (some (ch, st)) c with
  | none =>
    exfalso
    by_cases hr : c = E.root
    · simp [touchStep, hr] at h
    · simp only [touchStep, Option.bind_some, ite_eq_right hr, Option.bind_eq_none_iff] at h
      obtain ⟨bake, hb, hbt⟩ := bakeOf_some (hc hr) hks
        (E.frozen || Treap.has (if E.jetted c then Treap.put st.fix c () else st.fix) c)
      obtain ⟨s, g', hs, _⟩ := rebakeG_some hbt (fun o ho => hT.1 c o ho) st.grew
      have := h bake hb (s, g') hs
      dsimp only at this
      split at this <;> cases this
  | some p =>
    obtain ⟨ch', st'⟩ := p
    refine ⟨ch', st', rfl, ?_, touchStep_out h, ?_⟩
    · obtain ⟨hinn, -, hcase⟩ := touchStep_cases h
      have hI2 : ∀ c' b ks, Treap.get (Treap.gut st'.inn c' Treap.empty) b = some ks →
          ∀ k ∈ ks, TidyLoose k := by
        intro c' b ks hb k hk
        rw [hinn] at hb
        simp only [Treap.gut, Treap.get_put] at hb
        by_cases e : c' = c
        · subst e
          simp only [ite_true, Option.getD_some] at hb
          exact hm b ks hb k hk
        · rw [ite_eq_right e] at hb
          exact hT.2 c' b ks hb k hk
      rcases hcase with ⟨_, hbak, _⟩ | ⟨hr, fixed, bake, bake', g, g', -, hbo, hre, hcase⟩
      · exact ⟨fun c' s hs => hT.1 c' s (by rw [← hbak]; exact hs), hI2⟩
      · obtain ⟨b0, hb0, hbt⟩ := bakeOf_some (hc hr) hks fixed
        rw [hb0] at hbo; cases hbo
        obtain ⟨s0, g0, hs0, hst⟩ := rebakeG_some hbt (fun o ho => hT.1 c o ho) g
        rw [hs0] at hre; cases hre
        rcases hcase with ⟨_, hbak, _⟩ | ⟨_, hbak, _⟩
        · exact ⟨fun c' s hs => hT.1 c' s (by rw [← hbak]; exact hs), hI2⟩
        · refine ⟨fun c' s hs => ?_, hI2⟩
          rw [hbak, Treap.get_put] at hs
          split at hs
          · cases hs; exact hst
          · exact hT.1 c' s hs
    · obtain ⟨-, -, hcase⟩ := touchStep_cases h
      rcases hcase with ⟨_, hbak, rfl⟩ | ⟨_, _, _, bake', _, _, -, -, -, hcase⟩
      · exact ⟨fun b s hs => ⟨s, by rw [hbak]; exact hs⟩, fun b hb => Or.inl hb⟩
      · rcases hcase with ⟨_, hbak, rfl⟩ | ⟨_, hbak, rfl⟩
        · exact ⟨fun b s hs => ⟨s, by rw [hbak]; exact hs⟩, fun b hb => Or.inl hb⟩
        · refine ⟨fun b s hs => ?_, fun b hb => ?_⟩
          · rw [hbak, Treap.get_put]
            split
            · exact ⟨_, rfl⟩
            · exact ⟨s, hs⟩
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact Or.inr ⟨rfl, bake', by rw [hbak, Treap.get_put, ite_eq_left rfl]⟩
            · exact Or.inl hb

/-- **The `roll` over the touched callees returns.** -/
theorem touchFold_some {E : BEnv M} {cur : Bell} {new : M Bell (List Sock)}
    (hnew : ∀ b ks, Treap.get new b = some ks → ∀ k ∈ ks, TidyLoose k) :
    ∀ (L ch : List Bell) (st : BSt M), BTidy st → (∀ c ∈ L, c ≠ E.root → Tidy c.less) →
      ∃ ch' st', L.foldl (touchStep E cur new) (some (ch, st)) = some (ch', st') ∧ BTidy st' ∧
        st'.out = st.out ∧ (∀ b s, Treap.get st.bak b = some s → ∃ s', Treap.get st'.bak b = some s') ∧
        ∀ b ∈ ch', b ∈ ch ∨ (b ∈ L ∧ ∃ s, Treap.get st'.bak b = some s)
  | [], ch, st, hT, _ => ⟨ch, st, rfl, hT, rfl, fun _ s h => ⟨s, h⟩, fun _ hb => Or.inl hb⟩
  | c :: L, ch, st, hT, hL => by
    obtain ⟨ch1, st1, h1, hT1, ho1, hp1, hc1⟩ :=
      touchStep_some (E := E) (cur := cur) (c := c) (ch := ch) hT hnew (hL c List.mem_cons_self)
    obtain ⟨ch2, st2, h2, hT2, ho2, hp2, hc2⟩ :=
      touchFold_some hnew L ch1 st1 hT1 (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    refine ⟨ch2, st2, by rw [List.foldl_cons, h1]; exact h2, hT2, ho2.trans ho1, fun b s h => ?_, fun b hb => ?_⟩
    · obtain ⟨s1, hs1⟩ := hp1 b s h; exact hp2 b s1 hs1
    · rcases hc2 b hb with h | ⟨hm, hs⟩
      · rcases hc1 b h with h' | ⟨rfl, s, hs⟩
        · exact Or.inl h'
        · exact Or.inr ⟨List.mem_cons_self, hp2 _ s hs⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hs⟩

theorem foldW_of_mem {E : BEnv M} {U : List Bell} {cur : Bell} {new : M Bell (List Sock)} :
    ∀ (l : List Bell) (x : List Bell × BSt M), (∀ c ∈ l, c ∈ U) → FoldW E U cur new l x
  | [], _, _ => trivial
  | c :: l, (_, _), h =>
    ⟨fun _ _ _ _ _ => h c List.mem_cons_self, fun r _ => foldW_of_mem l r fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem bakeStep_of {E : BEnv M} {cur : Bell} {rest : List Bell} {qs : M Bell Unit} {st : BSt M}
    {sites : List Site} {new : M Bell (List Sock)} {changed : List Bell} {st3 : BSt M}
    (hs : sitesOf E st cur = some sites) (hn : sites.foldl (newStep E.vars) (some Treap.empty) = some new)
    (hf : ((Treap.tap (uniIn (Treap.gut st.out cur Treap.empty) (keySet new))).map Prod.fst).foldl
      (touchStep E cur new) (some ([], { st with evals := st.evals + 1, out := Treap.put st.out cur (keySet new) }))
        = some (changed, st3)) :
    bakeStep E cur rest qs st = some (rest ++ changed.filter (fun c => !Treap.has (Treap.del qs cur) c),
      gasIn (Treap.del qs cur) (changed.filter fun c => !Treap.has (Treap.del qs cur) c), st3) := by
  simp only [bakeStep, hs, Option.bind_some, hn]
  rw [hf]
  rfl

/-! ## The worklist -/

/-- **What `+bake-graph` needs of its poke's analysis**, besides `NoAx0Dat`
(no `%10` at axis `0`, proved for every poke by `poke_datFacts`) and
`VarsTidy` of its variants (`InvB.varsTidy`). -/
structure BakeEnvOK (E : BEnv M) : Prop where
  /-- The root has a datum, and so does every bell a datum's nomm calls (a
  `%2` info or a `%mean` trap): the analysis analysed it in this poke or an
  earlier one.  Owner: the analysis (`skaPoke`'s graph and memo). -/
  calls : (∃ d, E.dat E.root = some d) ∧ ∀ b d, E.dat b = some d → ∀ c ∈ siteBells d.nomm, ∃ d', E.dat c = some d'
  /-- Every bell with a datum has a tidy code requirement, and its datum a
  loosely tidy product with a normal provenance.  Owner: the analysis (track F:
  `MemoTP`, `TInv` of `PassTidyWrites.lean` carry it for the memo). -/
  tp : ∀ b d, E.dat b = some d → Tidy b.less ∧ AnnoTP ⟨d.prod, d.map⟩

/-- **The states a step returns from**: every queued bell has a datum and a
bake, the state is tidy, and the callees each bell told before are bells of
its datum's sites. -/
structure StepInv (E : BEnv M) (q : List Bell) (st : BSt M) : Prop where
  queue : ∀ c ∈ q, (∃ d, E.dat c = some d) ∧ ∃ s, Treap.get st.bak c = some s
  tidy : BTidy st
  out : ∀ b c, Treap.has (Treap.gut st.out b Treap.empty) c = true → ∃ d, E.dat b = some d ∧ c ∈ siteBells d.nomm

/-- **A step from a `StepInv` state**: `cur` has a datum `d`, its sites and the map of what they
tell return, every callee the step touches is a site bell of `d`, the fold of the touches
returns, and the step ends in `StepInv` (whatever `qs` is). -/
theorem stepInv_step {E : BEnv M} (hE : BakeEnvOK E) (hv : VarsTidy E.vars) (hn : NoAx0Dat E) {cur : Bell}
    {rest : List Bell} {st : BSt M} (hR : StepInv E (cur :: rest) st) :
    ∃ d sites new changed st3, E.dat cur = some d ∧ sitesOf E st cur = some sites ∧
      sites.foldl (newStep E.vars) (some Treap.empty) = some new ∧
      (∀ c ∈ (Treap.tap (uniIn (Treap.gut st.out cur Treap.empty) (keySet new))).map Prod.fst,
        c ∈ siteBells d.nomm) ∧
      ((Treap.tap (uniIn (Treap.gut st.out cur Treap.empty) (keySet new))).map Prod.fst).foldl
        (touchStep E cur new) (some ([], { st with evals := st.evals + 1, out := Treap.put st.out cur (keySet new) }))
          = some (changed, st3) ∧
      ∀ qs : M Bell Unit, StepInv E (rest ++ changed.filter fun c => !Treap.has (Treap.del qs cur) c) st3 := by
  have hless : ∀ b d, E.dat b = some d → ∀ c ∈ siteBells d.nomm, Tidy c.less := fun b d hd c hc => by
    obtain ⟨d', hd'⟩ := hE.calls.2 b d hd c hc
    exact (hE.tp c d' hd').1
  obtain ⟨⟨d, hd⟩, ⟨s, hs⟩⟩ := hR.queue cur List.mem_cons_self
  obtain ⟨r, hr⟩ := knowGo_nf_some E.fold E.dat d.nomm (hn cur d hd) ⟨s, A 1⟩ []
  have hsites : sitesOf E st cur = some r.2 := by simp [sitesOf, hd, hs, know, hr]
  have hS : SitesIn [] r.2 (siteBells d.nomm) :=
    (knowGo_tp E.fold idc (fun b d hb => (hE.tp b d hb).2) d.nomm _ [] r hr
      ⟨tidy_loose (hR.tidy.1 cur s hs), piNorm_atom 1⟩).2
  have hS' : ∀ x ∈ r.2, x.1 ∈ siteBells d.nomm ∧ TidyLoose x.2 := fun x hx =>
    (hS x hx).resolve_left (List.not_mem_nil)
  obtain ⟨new, hnew, hkeys⟩ := newFold_some E.vars hv r.2 Treap.empty
    (fun x hx => ⟨hless cur d hd x.1 (hS' x hx).1, (hS' x hx).2⟩)
  have hnewT : ∀ b ks, Treap.get new b = some ks → ∀ k ∈ ks, TidyLoose k := by
    intro b ks hb k hk
    rcases newFold_back E.vars r.2 Treap.empty new hnew b ks hb k hk with ⟨_, h0, _⟩ | hm
    · simp [Treap.get_empty] at h0
    · exact (hS' _ hm).2
  have hnewK : ∀ b ks, Treap.get new b = some ks → b ∈ siteBells d.nomm := by
    intro b ks hb
    rcases hkeys b ks hb with h0 | ⟨k, hm⟩
    · simp [Treap.get_empty] at h0
    · exact (hS' _ hm).1
  have hL : ∀ c ∈ (Treap.tap (uniIn (Treap.gut st.out cur Treap.empty) (keySet new))).map Prod.fst,
      c ∈ siteBells d.nomm := by
    intro c hc
    rw [mem_tap_keys, has_uniIn] at hc
    rcases hc with hc | hc
    · obtain ⟨d', hd', hc'⟩ := hR.out cur c hc
      rw [hd] at hd'; cases hd'; exact hc'
    · obtain ⟨ks, hks⟩ := (has_keySet new c).mp hc
      exact hnewK c ks hks
  have hT2 : BTidy ({ st with evals := st.evals + 1, out := Treap.put st.out cur (keySet new) } : BSt M) :=
    hR.tidy
  obtain ⟨changed, st3, hfold, hT3, hout3, hpers, hch⟩ :=
    touchFold_some hnewT _ [] _ hT2 (fun c hc _ => hless cur d hd c (hL c hc))
  refine ⟨d, r.2, new, changed, st3, hd, hsites, hnew, hL, hfold, fun qs => ⟨fun c hc => ?_, hT3, fun b c hb => ?_⟩⟩
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hdc, ⟨s', hs'⟩⟩ := hR.queue c (List.mem_cons_of_mem _ hc)
      exact ⟨hdc, hpers c s' hs'⟩
    · rcases hch c (List.mem_filter.mp hc).1 with h0 | ⟨hm, hb⟩
      · cases h0
      · exact ⟨hE.calls.2 cur d hd c (hL c hm), hb⟩
  · rw [hout3] at hb
    simp only [Treap.gut, Treap.get_put] at hb
    by_cases e : b = cur
    · subst e
      simp only [ite_true, Option.getD_some] at hb
      obtain ⟨ks, hks⟩ := (has_keySet new c).mp hb
      exact ⟨d, hd, hnewK c ks hks⟩
    · rw [ite_eq_right e] at hb
      exact hR.out b c hb

/-- `StepInv` of the first state: the root has a datum and its bake is its tidy code
requirement. -/
theorem stepInv_init {E : BEnv M} (hE : BakeEnvOK E) : StepInv E [E.root] (bakeInit E) := by
  obtain ⟨d0, hd0⟩ := hE.calls.1
  refine ⟨fun c hc => ?_, ⟨fun c s hs => ?_, fun c b ks hb => ?_⟩, fun b c hb => ?_⟩
  · rw [List.mem_singleton.mp hc]
    exact ⟨⟨d0, hd0⟩, E.root.less, by simp [bakeInit, Treap.get_put]⟩
  · simp only [bakeInit, Treap.get_put, Treap.get_empty] at hs
    split at hs
    · rename_i e; cases hs; subst e; exact (hE.tp _ d0 hd0).1
    · cases hs
  · simp [bakeInit, Treap.gut, Treap.get_empty] at hb
  · simp [bakeInit, Treap.gut, Treap.has, Treap.get_empty] at hb

/-- **The measure of the worklist drops at every step**, given the facts
`BakeEnvOK` and `NoAx0Dat` of the analysis, `VarsTidy` of the variants and a
finite list `D` of the bells with a datum. -/
theorem bakeDropsAt_of {E : BEnv M} {D : List Bell} (hD : ∀ b d, E.dat b = some d → b ∈ D)
    (hE : BakeEnvOK E) (hv : VarsTidy E.vars) (hn : NoAx0Dat E) : BakeDropsAt E := by
  refine ⟨D.flatMap (fun b => match E.dat b with
      | some d => siteBells d.nomm
      | none => []), fun q _ st => StepInv E q st, stepInv_init hE, ?_⟩
  intro cur rest qs st hR _
  obtain ⟨d, sites, new, changed, st3, hd, hsites, hnew, hL, hfold, hI⟩ := stepInv_step hE hv hn hR
  refine ⟨_, _, _, bakeStep_of hsites hnew hfold, hI qs, ?_⟩
  intro sites' new' hs' hn'
  rw [hsites] at hs'; cases hs'
  rw [hnew] at hn'; cases hn'
  refine foldW_of_mem _ _ fun c hc => List.mem_flatMap.mpr ⟨cur, hD cur d hd, ?_⟩
  simp only [hd]
  exact hL c hc

/-! ## Every poke -/

/-- The bells with a datum in `+ska-poke`: the keys of this poke's datums and
of the memo. -/
def datBells (dats : M Bell (FDatum M)) (memo : Memo M) : List Bell :=
  (Treap.tap dats).map Prod.fst ++ (Treap.tap memo).flatMap fun e => (Treap.tap e.2).map fun x => (⟨x.1, e.1⟩ : Bell)

theorem pokeDat_mem {dats : M Bell (FDatum M)} {memo : Memo M} {b : Bell} {d : Datum}
    (h : pokeDat dats memo b = some d) : b ∈ datBells dats memo := by
  unfold pokeDat at h
  split at h
  · rename_i d' hd'
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(b, d'), (Treap.mem_tap _ _ _).mpr hd', rfl⟩)
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ent, he, -⟩ := h
    unfold gutMi Treap.gut at he
    cases hm : Treap.get memo b.fol with
    | none => simp [hm, Treap.get_empty] at he
    | some ms =>
      simp only [hm, Option.getD_some] at he
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(b.fol, ms), (Treap.mem_tap _ _ _).mpr hm, ?_⟩)
      exact List.mem_map.mpr ⟨(b.less, ent), (Treap.mem_tap _ _ _).mpr he, rfl⟩

end Bake

namespace PokeM

variable {M : Type → Type → Type} [Treap M] {J H R : Type}

/-- **What is left of `BakeDrops`**: `BakeEnvOK` (`calls` and `tp`) at the
environment of every poke from an `InvB` state. -/
def PokeBakeOK (lib : Lib) (env : Env R) (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (fuel : Noun → Noun → LongB M → J → Nat) (regOf : J → R) : Prop :=
  ∀ s f (L : LongB M) j hot pr dats memo' rd reg', InvB lib L →
    skaPoke env (fuel s f L j) (Sock.mk Cape.yes s, f) L.memo (regOf j) = some (pr, dats, memo', rd, reg') →
    BakeEnvOK (anaEnv jet fold frozen s f L j hot dats memo' rd reg')

/-- **`BakeDrops` from `PokeBakeOK`**: `U` is the `siteBells` of the datums
of `datBells`, `NoAx0Dat` is `poke_datFacts`, `VarsTidy` is `InvB.varsTidy`
(the environment's `vars` are the state's). -/
theorem bakeDrops_of_ok {lib : Lib} {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → J → Nat} {regOf : J → R}
    (h : PokeBakeOK lib env jet fold frozen fuel regOf) : BakeDrops lib env jet fold frozen fuel regOf :=
  fun s f L j hot pr dats memo' rd reg' hI hp =>
    bakeDropsAt_of (D := datBells dats memo') (fun _ _ hb => pokeDat_mem hb) (h s f L j hot pr dats memo' rd reg' hI hp)
      hI.varsTidy (poke_datFacts (jet := jet) (fold := fold) (frozen := frozen) (j := j) (hot := hot) hI hp).2.2

end PokeM

end SkaModel
end Formalization
