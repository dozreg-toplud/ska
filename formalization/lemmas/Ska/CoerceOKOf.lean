import lemmas.Ska.TotInvSoftDone
import lemmas.Compiler.CompSccLoopSoftFinGate
import lemmas.Ska.RawInvCLKUCopy

/-! # `CoerceOK`: the step facts of `+coerce-lazy` with soft calls (track C1)

`CoerceOK` (`Ska/TotInvSoftDone.lean`, track O30) asks three facts of `coerceLazyLS` (L2's model of
the patched `+coerce-lazy`, `sure-loop` with `.up`) at every input.  Here it is a THEOREM,
`coerceOK_holds`:

* `np` (no block parameter is made): `+coerce-lazy` makes no label at all (`qs_coerceLazyLS`), and
  a quiet step keeps every per-block clause (`BTrip.quiet`);
* `re` (`re` grows): every step is a lifted step that grows `re` (`RB`: `+sure-require-look`,
  `+kern-need`, `+add-ops`, the crash) or `+soft-ask`, which leaves `gen` as it is;
* `req` (the req fact is kept): `+soft-ask` records a part of the node's target (`sure-loop`'s
  target or a part of it, or `fromPath` of one: the same registers), and the target's registers are
  the node's own (distinct and below `re` by `GXL`, `lzS_dn_of_gxl`) or fresh from `re` and distinct
  (`sureRequireLook_spec`).  Only the need of a requirement is asked to be below `re`, not its
  source register (`ReqLt`), so `.up`'s register needs no bound.

The walk: `kcsT_sureLoopS` (an invariant kept by lifted steps that grow `re` and by `+soft-ask` of a
need meeting `T`, where `T` passes to the parts of a target and through `fromPath`) and
`kcsQ_coerceLazyLS` (an invariant kept at every node meeting `Q`, `Glue.LzS Q` of the tree).
Also **`kc_coerceLazyLS`**: `+coerce-lazy` keeps `cond` (`kcs_coerceLazyLS` at `keptI_cond`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-! ## `sure-loop` -/

section Sure
variable {I : GenSf Map → Prop} {T : Need → Prop}
  (hlift : ∀ {α : Type} (m : CM Map α), RB (Map := Map) m → KCS I (liftS m))
  (hask : ∀ o src N, T N → KCS I (softAsk o src N : CMS Map Unit))
  (hsub : ∀ N, T N → ∀ a b, (N = Need.pair a b ∨ ∃ r, N = Need.both r a b) → T a ∧ T b)
  (hpath : ∀ N a, T N → T (fromPath N a))
include hlift hask hsub hpath

theorem kcsT_sureNoneS (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) (ht : T tgt) :
    KCS I (sureNoneS o up tgt : CMS Map Unit) := by
  unfold sureNoneS
  refine KCS.ite' _ (KCS.pure' _) ?_
  split
  · exact hlift _ kum_crashM
  · exact KCS.withSoft' fun _ => KCS.ite' _ (hask _ _ _ (hpath _ _ ht))
      (hlift _ (rb_bind (kuc_kernLoop _ _ _) fun _ => rb_addOps _ _))

/-- **`sure-loop` keeps an invariant** that lifted steps growing `re` keep and `+soft-ask` keeps at
a need meeting `T`, from a target meeting `T`. -/
theorem kcsT_sureLoopS (o : Nat) :
    ∀ (up : Option (Nat × Nat)) (ned tgt : Need), T tgt → KCS I (sureLoopS o up ned tgt : CMS Map Unit)
  | up, Need.none, tgt, ht => by
    unfold sureLoopS
    exact kcsT_sureNoneS hlift hask hsub hpath o up _ ht
  | _, Need.this _, tgt, ht => by
    unfold sureLoopS
    exact KCS.withSoft' fun _ => KCS.ite' _ (hask _ _ _ ht)
      (hlift _ (rb_bind (kuc_kernLoop _ _ _) fun _ => rb_addOps _ _))
  | up, Need.pair p q, tgt, ht => by
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      have h2 := hsub _ ht tp tq (Or.inl rfl)
      exact KCS.bind' (kcsT_sureLoopS o _ p _ h2.1) fun _ => kcsT_sureLoopS o _ q _ h2.2
    | none => exact KCS.pure' _
    | this _ => exact kcsT_sureNoneS hlift hask hsub hpath o up _ ht
    | both _ _ _ => exact kcsT_sureNoneS hlift hask hsub hpath o up _ ht
  | _, Need.both _ h t, tgt, ht => by
    unfold sureLoopS
    cases tgt with
    | pair tp tq =>
      have h2 := hsub _ ht tp tq (Or.inl rfl)
      exact KCS.bind' (kcsT_sureLoopS o _ h _ h2.1) fun _ => kcsT_sureLoopS o _ t _ h2.2
    | both d th tt =>
      have h2 := hsub _ ht th tt (Or.inr ⟨d, rfl⟩)
      exact KCS.ite' _ (hlift _ kum_crashM) (KCS.bind' (hlift _ (rb_addOps _ _)) fun _ =>
        KCS.bind' (kcsT_sureLoopS o _ h _ h2.1) fun _ => kcsT_sureLoopS o _ t _ h2.2)
    | this _ => exact KCS.ite' _ (hlift _ kum_crashM) (hlift _ (rb_addOps _ _))
    | none => exact KCS.pure' _

end Sure

/-! ## The walk of `+coerce-lazy` -/

section Walk
variable {I : GenSf Map → Prop} {Q : Sure S → Prop} {ned : Need} {less : Cape}
  (hf : ∀ o s, Q s → KCS I (coerceLazyS ned o s less : CMS Map Unit))
include hf

mutual
/-- **`+coerce-lazy` keeps an invariant its node step keeps at every node meeting `Q`.** -/
theorem kcsQ_coerceLazyLS : ∀ (o : Nat) (l : Lazy S), Glue.LzS Q l → KCS I (coerceLazyLS ned less o l : CMS Map Unit)
  | o, mk s f b, hl => by
    cases hl with
    | mk hs hfy hfn hb =>
      unfold coerceLazyLS
      exact KCS.bind' (hf o s hs) fun _ => KCS.ite' _ (KCS.pure' _)
        (KCS.bind' (kcsQ_coerceBondsS b hb) fun _ => kcsQ_coerceForksS f hfy hfn)

theorem kcsQ_coerceBondsS : ∀ (l : List (Nat × Lazy S)), (∀ e ∈ l, Glue.LzS Q e.2) →
    KCS I (coerceBondsS ned less l : CMS Map Unit)
  | [], _ => by unfold coerceBondsS; exact KCS.pure' _
  | (o, l) :: rest, hb => by
    unfold coerceBondsS
    exact KCS.bind' (kcsQ_coerceLazyLS o l (hb (o, l) List.mem_cons_self)) fun _ =>
      kcsQ_coerceBondsS rest fun e he => hb e (List.mem_cons_of_mem _ he)

theorem kcsQ_coerceForksS : ∀ (l : List (ForkE S)), (∀ e ∈ l, Glue.LzS Q e.1.2) → (∀ e ∈ l, Glue.LzS Q e.2.2) →
    KCS I (coerceForksS ned less l : CMS Map Unit)
  | [], _, _ => by unfold coerceForksS; exact KCS.pure' _
  | ((oy, y), (on, n)) :: rest, hy, hn => by
    unfold coerceForksS
    exact KCS.bind' (kcsQ_coerceLazyLS oy y (hy _ List.mem_cons_self)) fun _ =>
      KCS.bind' (kcsQ_coerceLazyLS on n (hn _ List.mem_cons_self)) fun _ =>
        kcsQ_coerceForksS rest (fun e he => hy e (List.mem_cons_of_mem _ he)) fun e he => hn e (List.mem_cons_of_mem _ he)
end

end Walk

mutual
theorem lzS_true : ∀ l : Lazy S, Glue.LzS (fun _ => True) l
  | mk _ f b => Glue.LzS.mk trivial (lzS_trueF f).1 (lzS_trueF f).2 (lzS_trueB b)
theorem lzS_trueF : ∀ f : List (ForkE S), (∀ e ∈ f, Glue.LzS (fun _ => True) e.1.2) ∧ (∀ e ∈ f, Glue.LzS (fun _ => True) e.2.2)
  | [] => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | ((_, y), (_, n)) :: r =>
    ⟨fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact lzS_true y
      · exact (lzS_trueF r).1 e he,
     fun e he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact lzS_true n
      · exact (lzS_trueF r).2 e he⟩
theorem lzS_trueB : ∀ b : List (Nat × Lazy S), ∀ e ∈ b, Glue.LzS (fun _ => True) e.2
  | [], _, h => absurd h List.not_mem_nil
  | (_, l) :: r, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact lzS_true l
    · exact lzS_trueB r e he
end

/-! ## The steps -/

/-- A lifted step that grows `re` keeps an invariant that only grows with `re`. -/
theorem kcs_liftS_rb {I : GenSf Map → Prop} (hI : ∀ (g g' : Comp.Gen Map) (sm : Map SoftCall), g.re ≤ g'.re →
    I ⟨g, sm⟩ → I ⟨g', sm⟩) {α : Type} (m : CM Map α) (hm : RB (Map := Map) m) : KCS I (liftS m) := by
  constructor
  intro s x s' h hs
  unfold liftS at h
  obtain ⟨⟨a, g1⟩, h1, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact hI s.g g1 s.soft (hm _ _ _ h1).1 hs

/-- The looks of `+coerce-lazy` leave the state as it is. -/
theorem rb_coerceLok (lok : S) (less : Cape) (ned : Need) :
    RB (Map := Map) (fun g => (coerceLok lok less ned).map fun l => (l, g) : CM Map S) := by
  intro g x g' h
  obtain ⟨l, -, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- `+soft-ask` leaves `gen` as it is. -/
theorem softAsk_g {o src : Nat} {N : Need} {s s' : GenSf Map} (h : softAsk o src N s = some ((), s')) : s'.g = s.g := by
  unfold softAsk at h
  split at h
  · cases h; rfl
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp h
    cases e; rfl

/-- **`re` grows** at every node of `+coerce-lazy`. -/
theorem re_coerceLazyS (R : Nat) (ned : Need) (o : Nat) (laz : Sure S) (less : Cape) :
    KCS (fun s : GenSf Map => R ≤ s.g.re) (coerceLazyS ned o laz less : CMS Map Unit) := by
  have hl : ∀ {α : Type} (m : CM Map α), RB (Map := Map) m → KCS (fun s : GenSf Map => R ≤ s.g.re) (liftS m) :=
    fun m hm => kcs_liftS_rb (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) m hm
  unfold coerceLazyS
  refine KCS.bind' (hl _ (rb_coerceLok _ _ _)) fun _ => KCS.bind' (hl _ (kuc_sure _)) fun _ =>
    kcsT_sureLoopS (T := fun _ => True) hl (fun o src N _ => ⟨fun s x s' h hs => ?_⟩)
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) _ _ _ _ trivial
  rw [softAsk_g h]; exact hs

/-- The req fact at a bound of `re`. -/
def ReqAt (R : Nat) (s : GenSf Map) : Prop := R ≤ s.g.re ∧ SoftReqLt s.g s.soft

theorem softReqLt_up {g g' : Comp.Gen Map} {sm : Map SoftCall} (h : SoftReqLt g sm) (hr : g.re ≤ g'.re) :
    SoftReqLt g' sm := fun k e he p hp => ndLt_mono (h k e he p hp) hr

theorem kcs_liftS_req (R : Nat) {α : Type} (m : CM Map α) (hm : RB (Map := Map) m) : KCS (ReqAt (Map := Map) R) (liftS m) :=
  kcs_liftS_rb (fun _ _ _ h1 h2 => ⟨Nat.le_trans h2.1 h1, softReqLt_up h2.2 h1⟩) m hm

/-- **`+soft-ask` keeps the req fact** when the need it records has distinct registers below the
bound. -/
theorem kcs_softAsk_req (R : Nat) (o src : Nat) (N : Need) (hN : NdLt R N) :
    KCS (ReqAt (Map := Map) R) (softAsk o src N : CMS Map Unit) := by
  constructor
  intro s x s' h hs
  unfold softAsk at h
  split at h
  · cases h; exact hs
  · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    refine ⟨hs.1, fun k e he p hp => ?_⟩
    rw [HoonMap.get_put] at he
    split at he
    · cases he
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ndLt_mono hN hs.1
      · exact hs.2 o c hc p hp
    · exact hs.2 k e he p hp

/-- **The req fact is kept at a node** whose sure need has distinct registers below the bound. -/
theorem req_coerceLazyS (R : Nat) (ned : Need) (o : Nat) (laz : Sure S) (less : Cape) (hl : Glue.DN R laz) :
    KCS (ReqAt (Map := Map) R) (coerceLazyS ned o laz less : CMS Map Unit) := by
  constructor
  intro s x s' h hs
  unfold coerceLazyS at h
  simp only [bind, StateT.bind] at h
  obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tgt, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  have e1 : s1 = s := by
    unfold liftS at h1
    obtain ⟨⟨a, g1⟩, h1', e⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨l, -, e'⟩ := Option.map_eq_some_iff.mp h1'
    cases e'; cases e; rfl
  subst e1
  unfold liftS at h2
  obtain ⟨⟨t, g2⟩, h2', e2⟩ := Option.map_eq_some_iff.mp h2
  cases e2
  have L := sureRequireLook_spec h2'
  have hlo : ∀ r, NMem laz.ned r → r < s1.g.re := fun r hr => Nat.lt_of_lt_of_le (hl.2 r hr) hs.1
  have hN : NdLt g2.re t := by
    refine ⟨flatten_nodup (L.dist hl.1 hlo), fun y hy => ?_⟩
    rcases L.mem y ((mem_flatten _ _).mp hy) with hy | hy
    · exact Nat.lt_of_lt_of_le (hlo y hy) L.le
    · exact hy.2
  have hs2 : ReqAt (Map := Map) g2.re ⟨g2, s1.soft⟩ := ⟨Nat.le_refl _, softReqLt_up hs.2 L.le⟩
  have k := (kcsT_sureLoopS (I := ReqAt (Map := Map) g2.re) (T := NdLt g2.re) (fun m hm => kcs_liftS_req g2.re m hm)
    (fun o src N hN' => kcs_softAsk_req g2.re o src N hN')
    (fun N hN' a b hab => by
      rcases hab with rfl | ⟨r, rfl⟩
      · exact ⟨ndLt_sub (by simp [flattenNeed]) hN', ndLt_sub (by simp [flattenNeed]) hN'⟩
      · exact ⟨ndLt_sub (List.Sublist.cons _ (by simp)) hN', ndLt_sub (List.Sublist.cons _ (by simp)) hN'⟩)
    (fun N a hN' => by unfold NdLt; rw [sar_fromPath]; exact hN') o Option.none ned t hN).keep _ x s' h hs2
  exact ⟨Nat.le_trans hs.1 (Nat.le_trans L.le k.1), k.2⟩

/-! ## `CoerceOK` -/

/-- **`CoerceOK` is a theorem** (track C1): `+coerce-lazy` with soft calls makes no block parameter,
grows `re`, and keeps the req fact. -/
theorem coerceOK_holds : CoerceOK S Map where
  np := fun ned less o l PB h0 => BTrip.quiet (qs_coerceLazyLS ned less o l)
  re := fun ned less o l s s' u h =>
    (kcsQ_coerceLazyLS (I := fun x : GenSf Map => s.g.re ≤ x.g.re) (Q := fun _ => True)
      (fun o x _ => re_coerceLazyS s.g.re ned o x less) o l (lzS_true l)).keep s u s' h (Nat.le_refl _)
  req := fun ned less o l s s' u h hg hr =>
    ((kcsQ_coerceLazyLS (I := ReqAt (Map := Map) s.g.re) (Q := Glue.DN s.g.re)
      (fun o x hx => req_coerceLazyS s.g.re ned o x less hx) o l (lzS_dn_of_gxl hg)).keep s u s' h
      ⟨Nat.le_refl _, hr⟩).2

/-- **`+coerce-lazy` keeps `cond`** (the `KC` of the coerce step, for `KeyFree` past it). -/
theorem kc_coerceLazyLS (ned : Need) (less : Cape) (o : Nat) (l : Lazy S) {s s' : GenSf Map} {u : Unit}
    (h : coerceLazyLS ned less o l s = some (u, s')) : s'.g.cond = s.g.cond :=
  (kcs_coerceLazyLS (keptI_cond s.g.cond) ned less o l).keep s u s' h rfl

#check @coerceOK_holds
#check @kc_coerceLazyLS
#check @kcsT_sureLoopS
#check @kcsQ_coerceLazyLS
#print axioms coerceOK_holds
#print axioms kc_coerceLazyLS

end Raw
end SkaModel
end Formalization
