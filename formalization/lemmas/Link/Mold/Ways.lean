import lemmas.Link.Mold.Inter1
import lemmas.Link.ModelEq.WaysKid
import lemmas.Link.Lib.SetOps
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.Lists
import lemmas.Link.Lib.Higher
import lemmas.Hoon.IntIn
import lemmas.Pill.Facts

/-!
# `+ways-to-inter1` (Hoon line 7985) at the look set of the model (helper k2)

The generator reads neither the header of the arm (over several lines) nor its trap, so the Nock is run here, on a
context `ctx` of which layer 2 is known at `65535` and `+uni-need-ord` at `1396` with its link as a hypothesis
(`hu1` .. `hu3`; the table's theorem takes it from the link of that arm).  The model is track L2M's `waysToI1T`
(the table `kid` a map), equal to `waysToI1`.

* `ways_scan`: the trap over the entries, against `waysScanT`.
* `ways_end`: the trap with no entry left: `+turn` over the forks, each side the arm itself (`tree`).
* `ways_gate`: the arm, by induction on the fuel of the model.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp Compiler

/-- The battery of the gate of its `+turn`. -/
def waysGate : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))))) (C (A 0) (A 127)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (A 8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2)))))))))) (C (A 0) (A 127)))))))))

/-- Its trap. -/
def waysLoop : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (C (A 0) (A 124)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) waysGate) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))) (C (A 8) (C (C (A 0) (A 250)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (C (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (A 0) (A 1016)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 1017))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 27))) (C (A 0) (A 2))))))))) (C (A 0) (A 507)))) (C (A 0) (A 3)))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 48)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (C (A 0) (A 25)) (C (A 0) (A 13))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 125) (C (A 0) (A 2043))) (C (A 10) (C (C (A 14) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 240))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 126)) (C (C (A 0) (A 112)) (C (A 0) (A 126))))))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 240)) (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 0) (A 113)) (C (C (A 10) (C (C (A 2) (C (C (A 0) (A 2)) (C (A 0) (A 12)))) (C (A 0) (A 6)))) (C (A 10) (C (C (A 3) (C (C (A 0) (A 2)) (C (A 0) (A 13)))) (C (A 0) (A 6))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 15))))))))))))))))))))))

/-- The arm. -/
def waysFol : Noun :=
  C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0))
    (C (A 8) (C (C (A 1) waysLoop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))

/-- The value of `kid`: `[y=lis n=lis]`. -/
def kidNoun (p : KidVal LS) : Noun := C (listNoun wayEntNoun p.1) (listNoun wayEntNoun p.2)

/-- The core of the trap. -/
def waysCore (ctx : Noun) (m : TreapMap mugF (KidVal LS)) (ord : List Nat) (ned : NeedOrd) (lok : LS) (en : Noun) : Noun :=
  C waysLoop (C (HoonMap.toNoun kidNoun m) (C (listNoun A ord) (C waysFol (C (C (C ned.toNoun (HoonSet.toNoun lok)) en) ctx))))

variable {ctx ub uf ut : Noun}

theorem kid_getD (o : Option (KidVal LS)) : (o.map kidNoun).getD (C (A 0) (A 0)) = kidNoun (o.getD ([], [])) := by
  cases o <;> simp [kidNoun, listNoun]

/-- The trap over the entries, against the trap of the model. -/
theorem ways_scan (lib : Lib) (hc : slot? 65535 ctx = some layer2) (hu1 : slot? 1396 ctx = some uf)
    (hu2 : nock ctx uf = some (C ub (C ut ctx)))
    (hu3 : ∀ a b : NeedOrd, nock (C ub (C (C a.toNoun b.toNoun) ctx)) ub = some (uniOrd a b).toNoun) :
    ∀ (ents : List (WayEnt LS)) (ned : NeedOrd) (lok : LS) (ord : List Nat) (m : TreapMap mugF (KidVal LS)),
      nock (waysCore ctx m ord ned lok (listNoun wayEntNoun ents)) waysLoop
        = nock (waysCore ctx (waysScanT ents ned lok ord m).2.2.2 (waysScanT ents ned lok ord m).2.2.1
            (waysScanT ents ned lok ord m).1 (waysScanT ents ned lok ord m).2.1 (A 0)) waysLoop := by
  intro ents
  induction ents with
  | nil => intro ned lok ord m; simp [waysScanT, listNoun]
  | cons e rest ih =>
    obtain ⟨way, n, l⟩ := e
    intro ned lok ord m
    cases way with
    | nil =>
      rw [waysScanT, ← ih]
      have hu := nock_of_minkR (uniIn_l2 lib lok l (A 0) [])
      unfold waysCore
      nock_open waysLoop
      simp [nock_exec, listNoun, wayEntNoun, hc, hu1, hu2, hu3, in_arm, in.arm_at, in.uni.arm_at, uni_in_arm, hu]
    | cons st tw =>
      obtain ⟨f, y⟩ := st
      rw [waysScanT]
      rw [← ih]
      have hg := nock_of_minkR (gutBy_l2 lib kidNoun m f (C (A 0) (A 0)) (A 0) [])
      have hh := nock_of_minkR (hasBy_l2 lib kidNoun m f (A 0) [])
      have hp := fun v => nock_of_minkR (putBy_l2 lib kidNoun m f v (A 0) [])
      rw [kid_getD] at hg
      generalize (HoonMap.get m f).getD ([], []) = k at hg ⊢
      obtain ⟨k1, k2⟩ := k
      unfold waysCore
      nock_open waysLoop
      cases y
      · have hp' := hp (k1, (tw, n, l) :: k2)
        simp only [kidNoun, listNoun, wayEntNoun] at hg hp'
        cases hs : (HoonMap.get m f).isSome <;> rw [hs] at hh <;>
        simp [nock_exec, listNoun, wayEntNoun, wayStepNoun, flag, hc, by_arm, by.arm_at, by.gut.arm_at, by.has.arm_at,
          by.put.arm_at, gut_arm, has_arm, put_arm, hg, hh, hp']
      · have hp' := hp ((tw, n, l) :: k1, k2)
        simp only [kidNoun, listNoun, wayEntNoun] at hg hp'
        cases hs : (HoonMap.get m f).isSome <;> rw [hs] at hh <;>
        simp [nock_exec, listNoun, wayEntNoun, wayStepNoun, flag, hc, by_arm, by.arm_at, by.gut.arm_at, by.has.arm_at,
          by.put.arm_at, gut_arm, has_arm, put_arm, hg, hh, hp']

/-- Every block of `ord` is in `kid`. -/
theorem ways_ord : ∀ (ents : List (WayEnt LS)) (ned : NeedOrd) (lok : LS) (ord : List Nat) (m : TreapMap mugF (KidVal LS)),
    (∀ f ∈ ord, (HoonMap.get m f).isSome) →
      ∀ f ∈ (waysScanT ents ned lok ord m).2.2.1, (HoonMap.get (waysScanT ents ned lok ord m).2.2.2 f).isSome := by
  intro ents
  induction ents with
  | nil => intro ned lok ord m h; simpa [waysScanT] using h
  | cons e rest ih =>
    obtain ⟨way, n, l⟩ := e
    intro ned lok ord m h
    cases way with
    | nil => rw [waysScanT]; exact ih _ _ _ _ h
    | cons st tw =>
      obtain ⟨f, y⟩ := st
      rw [waysScanT]
      refine ih _ _ _ _ ?_
      intro g hg
      rw [HoonMap.get_put]
      by_cases e : g = f
      · simp [e]
      · simp only [e, if_false]
        cases hs : (HoonMap.get m f).isSome <;> simp only [hs, if_true, if_false, Bool.false_eq_true] at hg
        · rcases List.mem_cons.mp hg with h1 | h1
          · exact absurd h1 e
          · exact h g h1
        · exact h g hg

/-- The trap with no entry left. -/
theorem ways_end (lib : Lib) (hc : slot? 65535 ctx = some layer2) (sub : List (WayEnt LS) → Option (I1 LS))
    (hsub : ∀ es r, sub es = some r → nock (C waysFol (C (C (C NeedOrd.none.toNoun (A 0)) (listNoun wayEntNoun es)) ctx)) waysFol
      = some (inter1Noun r))
    (m : TreapMap mugF (KidVal LS)) (ord : List Nat) (ned : NeedOrd) (lok : LS) (fk : List (I1 LS × I1 LS))
    (ho : ∀ f ∈ ord, (HoonMap.get m f).isSome)
    (hr : ord.reverse.mapM (fun f => (sub ((HoonMap.get m f).getD ([], [])).1.reverse).bind fun y =>
      (sub ((HoonMap.get m f).getD ([], [])).2.reverse).map fun n => (y, n)) = some fk) :
    nock (waysCore ctx m ord ned lok (A 0)) waysLoop = some (inter1Noun (I1.mk ned lok fk)) := by
  have hf := nock_of_minkR (flop_l2 lib A ord (A 0) [])
  have ht := nock_of_minkR (turnM_l2 lib A (fun p : I1 LS × I1 LS => C (inter1Noun p.1) (inter1Noun p.2)) _
    (xl := listNoun A ord.reverse) (bp := waysGate) (bs := A 0) (bc := waysCore ctx m ord ned lok (A 0)) hr rfl
    (by
      intro f hf p hp gul tr
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ho f (List.mem_reverse.mp hf))
      obtain ⟨k1, k2⟩ := k
      simp only [hk, Option.getD_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      obtain ⟨y, hy, n, hn, rfl⟩ := hp
      have h1 := hsub _ _ hy
      have h2 := hsub _ _ hn
      have hg := nock_of_minkR (gotBy_l2 lib kidNoun m f _ (A 0) [] hk)
      have hf1 := nock_of_minkR (flop_l2 lib wayEntNoun k1 (A 0) [])
      have hf2 := nock_of_minkR (flop_l2 lib wayEntNoun k2 (A 0) [])
      simp only [kidNoun] at hg
      simp only [NeedOrd.toNoun, Tag.none] at h1 h2
      apply minkR_of_nock
      unfold waysCore
      nock_open waysGate
      simp [nock_exec, hc, by_arm, by.arm_at, by.got.arm_at, got_arm, hg, flop_arm, flop.arm_at, hf1, hf2, h1, h2]) (A 0) [])
  unfold waysCore at ht ⊢
  nock_open waysLoop
  simp [nock_exec, hc, flop_arm, flop.arm_at, turn_arm, turn.arm_at, hf, ht, inter1Noun, inter1Forks_list]

/-- **`+ways-to-inter1`**, for any fuel at which the model returns. -/
theorem ways_gate (lib : Lib) (hc : slot? 65535 ctx = some layer2) (hu1 : slot? 1396 ctx = some uf)
    (hu2 : nock ctx uf = some (C ub (C ut ctx)))
    (hu3 : ∀ a b : NeedOrd, nock (C ub (C (C a.toNoun b.toNoun) ctx)) ub = some (uniOrd a b).toNoun) :
    ∀ (fuel : Nat) (ned : NeedOrd) (lok : LS) (ents : List (WayEnt LS)) (r : I1 LS),
      waysToI1 fuel ned lok ents = some r →
      nock (C waysFol (C (C (C ned.toNoun (HoonSet.toNoun lok)) (listNoun wayEntNoun ents)) ctx)) waysFol
        = some (inter1Noun r) := by
  intro fuel
  induction fuel with
  | zero => intro ned lok ents r h; simp [waysToI1] at h
  | succ fuel ih =>
    intro ned lok ents r h
    rw [← waysToI1T_eq (Map := TreapMap mugF), waysToI1T] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨fk, hr, rfl⟩ := h
    have h1 := ways_scan lib hc hu1 hu2 hu3 ents ned lok [] HoonMap.empty
    have h2 := ways_end lib hc (fun es => waysToI1 fuel NeedOrd.none HoonSet.empty es)
      (fun es r h => by
        have h3 := ih NeedOrd.none HoonSet.empty es r h
        rwa [HoonSet.toNoun_empty] at h3)
      _ _ (waysScanT (Map := TreapMap mugF) ents ned lok [] HoonMap.empty).1
      (waysScanT (Map := TreapMap mugF) ents ned lok [] HoonMap.empty).2.1 fk
      (ways_ord ents ned lok [] HoonMap.empty (by simp)) (by simpa only [waysToI1T_eq] using hr)
    rw [h2] at h1
    have he : HoonMap.toNoun kidNoun (HoonMap.empty : TreapMap mugF (KidVal LS)) = A 0 := HoonMap.toNoun_empty _
    unfold waysCore at h1
    rw [he] at h1
    simp only [listNoun] at h1
    nock_open waysFol
    simp [nock_exec, h1]

/-- The link of the arm as the table states it (entries `way × sure-ordered`, as the header of the Hoon has them) at the
entries of the model (`way × need × looks`): what the callers `+lazy-to-inter1`, `+laze-to-inter1` ask. -/
theorem ways_triples {lib : Lib} {f : Noun}
    (H : ∀ (sur : SureO LS) (ents : List (LazyWay × SureO LS)) (r : I1 LS),
      waysToI1 (waysFuel (ents.map fun e => (e.1, e.2.ned, e.2.lok))) sur.ned sur.lok (ents.map fun e => (e.1, e.2.ned, e.2.lok)) = some r →
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C f (C (C (sureONoun sur) (listNoun (fun x : LazyWay × SureO LS =>
        C (listNoun (fun x : Nat × Bool => C (A x.1) (flag x.2)) x.1) (sureONoun x.2)) ents)) ctx)) f = some (Tone.zero (inter1Noun r))) :
    ∀ (ned : NeedOrd) (lok : LS) (ents : List (WayEnt LS)) (r : I1 LS) (gul : Noun) (tr : Trace),
      waysToI1 (waysFuel ents) ned lok ents = some r →
      minkR lib gul tr (C f (C (C (C ned.toNoun (HoonSet.toNoun lok)) (listNoun wayEntNoun ents)) ctx)) f
        = some (Tone.zero (inter1Noun r)) := by
  intro ned lok ents r gul tr h
  have e : (ents.map fun e => (e.1, (⟨e.2.1, e.2.2⟩ : SureO LS))).map (fun e => (e.1, e.2.ned, e.2.lok)) = ents := by
    rw [List.map_map]; exact List.map_id ents
  have h1 := H ⟨ned, lok⟩ (ents.map fun e => (e.1, ⟨e.2.1, e.2.2⟩)) r (by rw [e]; exact h) gul tr
  rw [← listNoun_map_comp] at h1
  exact h1

end Link
end Formalization

#print axioms Formalization.Link.ways_gate
