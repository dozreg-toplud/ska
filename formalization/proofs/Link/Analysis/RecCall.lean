import proofs.Link.Analysis.HeSig
import proofs.generated.Pill.Arm.Recursive_call

/-!
`+recursive-call` of the analysis core `ana` against `recursiveCall` of `proofs/Sound/Analysis/CallGraph.lean`, with
the pill's `+mug` and with `+he-sock` given by `heSock`, on call graphs of `FinMap` (read through `gCore`, as
`proofs/Sound/Analysis/Analysis.lean` does) and on the map `kith` of finders (read through `kCore`).

The gate computes `kmug`, the hash of the subject of `id-kid` under the cape `cap`, and goes over the functions `kin`
in progress with the formula of `id-kid` (`recursive_call.loop0`, `rc_kin`, the model `recKin`).  Then it slams
`+walk-kith`, which goes up the chain of finders from `top`, at most `left` steps (`walk_up`, the model `heUp`;
`walk_kith_gate`, the model `walkKith`).  Last, with `+he-stack` functions in `kin`, it checks the embedding against
each of them (`recursive_call.loop1`, `rc_he`, the model is the `find?` of `hePartner`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

/-- The noun of an answer of `+recursive-call`: `[%rec id]` or `[%he id]`. -/
def rcNoun (r : Bool × Ident) : Noun := C (A (if r.1 then 0x636572 else 0x6568)) (identNoun r.2)

theorem listNoun_cons {α : Type} (f : α → Noun) (x : α) (l : List α) :
    listNoun f (x :: l) = C (f x) (listNoun f l) := rfl

theorem listNoun_nil {α : Type} (f : α → Noun) : listNoun f ([] : List α) = A 0 := rfl

theorem unitNoun_none {α : Type} (f : α → Noun) : unitNoun f none = A 0 := rfl

theorem unitNoun_some {α : Type} (f : α → Noun) (x : α) : unitNoun f (some x) = C (A 0) (f x) := rfl

theorem listNoun_map_listN {α : Type} (f : α → Noun) : ∀ l : List α, listNoun f l = listN (l.map f)
  | [] => rfl
  | x :: l => by
    show C (f x) (listNoun f l) = appendN (f x :: l.map f) (A 0)
    rw [listNoun_map_listN f l]; rfl

/-- `he-threshold` in `ana`. -/
theorem ana_threshold : slot? 510 ana = some (A 32) := by kernel_rfl

/-- The graph as `+recursive-call` reads it: `+git-g` of the whole datum. -/
theorem gitG_gCore (g : Callgraph FinMap) (i : Ident) :
    SkaModel.gitG (gCore g) i = (Ana.gitG g i).core := by
  unfold SkaModel.gitG gCore Ana.gitG Treap.gut
  cases Treap.get g i <;> rfl

/-- The sample of `+recursive-call`. -/
noncomputable def rcSamp (kid : Ident) (kin : List Ident) (g : Callgraph FinMap) (cap : Cape) (top : Option Ident)
    (kith : FinMap Ident (Kith FinMap)) : Noun :=
  C (identNoun kid) (C (listNoun identNoun kin) (C (Treap.toNoun FDatum.toNoun g) (C cap.toNoun
    (C (unitNoun identNoun top) (Treap.toNoun Kith.toNoun kith)))))

theorem ana_lib : slot? 7 ana = some lib := patch_prod.lib.arm_at
theorem ana_git_g : slot? 4 ana = some git_g.arm := git_g.arm_at
theorem ana_he_sock : slot? 5470 ana = some he_sock.arm := he_sock.arm_at
theorem ana_msg_sock : slot? 5492 ana = some msg_sock.arm := msg_sock.arm_at
theorem ana_layer1' : slot? 16383 ana = some layer1 := ana_layer1
theorem ana_layer2'' : slot? 8191 ana = some layer2 := ana_layer2

/-- Equality of the nouns of two identities. -/
theorem identNoun_inj {a b : Ident} : identNoun a = identNoun b ↔ a = b := ⟨TKey.enc_inj a b, fun h => h ▸ rfl⟩

set_option maxHeartbeats 1000000 in
/-- The first loop of `+recursive-call`: `recKin`. -/
theorem rc_kin (kid : Ident) (g : Callgraph FinMap) (cap : Cape) (top : Option Ident)
    (kith : FinMap Ident (Kith FinMap)) (kmug : Nat) : ∀ kin : List Ident,
    nock (C recursive_call.loop0 (C (A kmug) (C recursive_call.battery (C (rcSamp kid kin g cap top kith) ana))))
        recursive_call.loop0
      = (recKin mugF (gCore g) cap kid kmug kin).map (unitNoun identNoun)
  | [] => by nock_open recursive_call.loop0; simp [nock_exec, rcSamp, listNoun_nil, recKin, unitNoun_none, unitNoun_some]
  | i :: kin => by
    have ih := rc_kin kid g cap top kith kmug kin
    have hm := mask_mug_gate cap i.1
    have hgg := git_g_gate ana gitGIn_ana g i
    simp only [rcSamp, listNoun_cons, identNoun] at hgg ih ⊢
    unfold recKin
    rw [gitG_gCore]
    generalize Ana.gitG g i = d at hgg ⊢
    have hu1 := so_huge_gate (C so.battery lib) d.less kid.1
    have hu2 := so_huge_gate (C so.battery lib) (Ca.app d.indi kid.1) (Ca.app d.indi i.1)
    nock_open recursive_call.loop0
    by_cases hk : kmug = maskMug mugF cap i.1
    rotate_left
    · simp [nock_exec, maskMug_at, hm, hk, ih]
    simp only [hk, ne_eq, not_true_eq_false, ite_false, hitTest, testUnder, FDatum.core]
    rw [hk] at ih
    cases h1 : So.huge d.less kid.1 with
    | none =>
      rw [h1] at hu1
      simp [nock_exec, maskMug_at, hm, ana_lib, ana_git_g, git_g_arm, hgg, FDatum.toNoun, so.lib.arm_at,
        so_lib_arm, so.huge.arm_at, so_huge_arm, hu1]
    | some b1 =>
    rw [h1] at hu1
    cases b1 with
    | false =>
      simp [nock_exec, maskMug_at, hm, ana_lib, ana_git_g, git_g_arm, hgg, FDatum.toNoun, so.lib.arm_at,
        so_lib_arm, so.huge.arm_at, so_huge_arm, hu1, ih]
    | true =>
    cases h2 : So.huge (Ca.app d.indi kid.1) (Ca.app d.indi i.1) with
    | none =>
      rw [h2] at hu2
      simp [nock_exec, maskMug_at, hm, ana_lib, ana_git_g, git_g_arm, hgg, FDatum.toNoun, so.lib.arm_at,
        so_lib_arm, so.huge.arm_at, so_huge_arm, hu1, ca.lib.arm_at, ca_lib_arm, ca.app.arm_at,
        ca_app_arm, ca_app_pill, hu2]
    | some b2 =>
    rw [h2] at hu2
    cases b2 <;>
      simp [nock_exec, maskMug_at, hm, ana_lib, ana_git_g, git_g_arm, hgg, FDatum.toNoun, so.lib.arm_at,
        so_lib_arm, so.huge.arm_at, so_huge_arm, hu1, ca.lib.arm_at, ca_lib_arm, ca.app.arm_at,
        ca_app_arm, ca_app_pill, hu2, ih, unitNoun_none, unitNoun_some, identNoun]

/-- `+get:by` of `kith`. -/
theorem kith_get (kith : FinMap Ident (Kith FinMap)) (i : Ident) :
    nock (C by.get.battery (C (identNoun i) (C by.battery (C (Treap.toNoun Kith.toNoun kith) layer2)))) by.get.battery
      = some (unitNoun Kith.toNoun (Treap.get kith i)) :=
  get_gate layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ (FinMap.getF_toNoun Kith.toNoun kith i)

/-! ## `+walk-kith` -/

/-- The loop of `+walk-kith`. -/
def walkLoop : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A
  0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 29)) (C (A 0)
  (A 508)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10942) (C
  (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 122))) (C (A 0) (A 2)))))))) (C (A 5) (C (C
  (A 0) (A 2)) (C (A 8) (C (C (A 9) (C (A 1518) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C
  (C (A 0) (A 6)) (C (A 0) (A 126)))) (C (A 0) (A 2)))))))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 5470) (C
  (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2040)) (C (A 0) (A 122)))) (C (A 0) (A
  2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 14)) (C (A 8)
  (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6)
  (C (A 0) (A 2043))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A
  2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 9) (C (A 2) (C (A 10)
  (C (C (A 14) (C (A 0) (A 10))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 0x3fffff)))) (C
  (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2))))))))) (C (A 0) (A 3))))))))))))))))))))))

/-- The battery of the gate `+walk-kith`. -/
def walkBat : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 8) (C
  (C (A 9) (C (A 6103) (C (A 0) (A 32767)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A
  2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 117))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C
  (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A
  0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 4) (C (A 0) (A 22))))) (C
  (A 0) (A 8190)))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10942) (C (A 0) (A 15)))) (C (A
  9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 120))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 122)) (C (A 8)
  (C (C (A 4) (C (A 0) (A 118))) (C (A 8) (C (C (A 1) walkLoop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) (C (A 1)
  (A 0)))))))))))))

/-- The arm `+walk-kith`. -/
def walkArm : Noun :=
  (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) (C (C (A 1) walkBat) (C (A 0) (A
  1)))))

theorem walkArm_at : slot? 49149 ana = some walkArm := by kernel_rfl

@[nock_exec] theorem walkArm_nock (c : Noun) :
    nock c walkArm = some (C walkBat (C (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0))) c)) := by
  unfold walkArm; simp only [nock_exec]

/-- The sample of `+walk-kith`. -/
noncomputable def walkSamp (kid : Ident) (top : Option Ident) (kith : FinMap Ident (Kith FinMap)) : Noun :=
  C (identNoun kid) (C (unitNoun identNoun top) (Treap.toNoun Kith.toNoun kith))

set_option maxHeartbeats 1000000 in
/-- The loop of `+walk-kith`: `heUp`. -/
theorem walk_up (kid : Ident) (top : Option Ident) (kith : FinMap Ident (Kith FinMap)) (k : Noun) :
    ∀ (left : Nat) (up : Option Ident),
    nock (C walkLoop (C (A left) (C (unitNoun identNoun up) (C (A (heSig mugF kid.1)) (C k
        (C walkBat (C (walkSamp kid top kith) ana))))))) walkLoop
      = some (unitNoun identNoun (heUp (heTest mugF heSock) (kCore kith) kid left up))
  | left, none => by
    unfold walkLoop
    cases left <;> simp [nock_exec, unitNoun_none, unitNoun_some, heUp]
  | 0, some u => by unfold walkLoop; simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, heUp]
  | left + 1, some u => by
    have ih := walk_up kid top kith k left
    have hs := he_sig_gate u.1
    have hd := dis_gate layer2 disIn_layer2.2 (heSig mugF u.1) (heSig mugF kid.1)
    have hh := he_sock_gate ana heSockIn_ana kid.1 u.1
    have hg := kith_get kith u
    have hdec := dec_gate layer1 (left + 1) (by omega)
    have hne : (C u.1.toNoun u.2 = C kid.1.toNoun kid.2) ↔ u = kid := identNoun_inj
    have hl0 : ¬ (0 = left + 1) := by omega
    simp only [walkSamp, identNoun] at ih hg ⊢
    unfold heUp
    unfold walkLoop at ih ⊢
    by_cases h1 : u = kid
    · subst h1
      cases hk : Treap.get kith u with
      | none =>
        rw [hk] at hg
        simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, hl0, ana_layer2'', by_arm, by.arm_at, by.get.arm_at, get_arm, hg, kCore, hk]
      | some q =>
        rw [hk] at hg
        have ih := ih q.up
        simp only [Kith.toNoun, unitNoun_some] at hg
        simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, hl0, ana_layer2'', by_arm, by.arm_at, by.get.arm_at, get_arm, hg, kCore, hk,
          ana_layer1', dec.arm_at, dec_arm, hdec, ih]
    · have h1' : ¬ (C u.1.toNoun u.2 = C kid.1.toNoun kid.2) := fun e => h1 (hne.1 e)
      by_cases h2 : heSig mugF u.1 = heSig mugF u.1 &&& heSig mugF kid.1
      · rw [← h2] at hd
        cases h3 : heSock kid.1 u.1 with
        | true =>
          rw [h3] at hh
          simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, hl0, h1', h1, heSig_at, hs, ana_layer2'', dis.arm_at,
            dis_arm, hd, ana_he_sock, he_sock_arm, hh, heTest, ← h2, h3]
        | false =>
          rw [h3] at hh
          cases hk : Treap.get kith u with
          | none =>
            rw [hk] at hg
            simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, hl0, h1', h1, heSig_at, hs, ana_layer2'', dis.arm_at,
              dis_arm, hd, ana_he_sock, he_sock_arm, hh, heTest, ← h2, h3, by_arm, by.arm_at, by.get.arm_at, get_arm, hg, kCore, hk]
          | some q =>
            rw [hk] at hg
            have ih := ih q.up
            simp only [Kith.toNoun, unitNoun_some] at hg
            simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, hl0, h1', h1, heSig_at, hs, ana_layer2'', dis.arm_at,
              dis_arm, hd, ana_he_sock, he_sock_arm, hh, heTest, ← h2, h3, by_arm, by.arm_at, by.get.arm_at, get_arm, hg, kCore, hk, ana_layer1', dec.arm_at, dec_arm, hdec, ih]
      · cases hk : Treap.get kith u with
        | none =>
          rw [hk] at hg
          simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, hl0, h1', h1, heSig_at, hs, ana_layer2'', dis.arm_at,
            dis_arm, hd, heTest, h2, by_arm, by.arm_at, by.get.arm_at, get_arm, hg, kCore, hk]
        | some q =>
          rw [hk] at hg
          have ih := ih q.up
          simp only [Kith.toNoun, unitNoun_some] at hg
          simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, hl0, h1', h1, heSig_at, hs, ana_layer2'', dis.arm_at,
            dis_arm, hd, heTest, h2, by_arm, by.arm_at, by.get.arm_at, get_arm, hg, kCore, hk, ana_layer1', dec.arm_at, dec_arm, hdec, ih]

/-- **The gate `+walk-kith`** is `walkKith`. -/
theorem walk_kith_gate (kid : Ident) (top : Option Ident) (kith : FinMap Ident (Kith FinMap)) :
    nock (C walkBat (C (walkSamp kid top kith) ana)) walkBat
      = some (unitNoun identNoun (walkKith (heTest mugF heSock) 32 kid top (kCore kith))) := by
  unfold walkKith
  cases top with
  | none => unfold walkBat; simp [nock_exec, walkSamp, unitNoun_none]
  | some u =>
  have hg := kith_get kith u
  cases hq : Treap.get kith u with
  | none =>
    rw [hq] at hg
    unfold walkBat
    simp only [walkSamp, identNoun, unitNoun_none, unitNoun_some] at hg ⊢
    simp [nock_exec, unitNoun_none, ana_layer2'', by_arm, by.arm_at, by.get.arm_at, get_arm, hg, kCore, hq]
  | some q =>
    rw [hq] at hg
    have ht := gte_gate layer1 arith_layer1.2.2.2.1 (q.n + 1) 32
    have hs := he_sig_gate kid.1
    have hu := walk_up kid (some u) kith (C (A 0) q.toNoun) (q.n + 1) (some u)
    have hb : nock (C walkBat (C (walkSamp kid (some u) kith) ana)) walkBat
        = nock (C walkBat (C (walkSamp kid (some u) kith) ana)) (id walkBat) := rfl
    rw [hb]
    unfold walkBat at hu ⊢
    simp only [walkSamp, identNoun, Kith.toNoun, unitNoun_none, unitNoun_some, id] at hg hu ⊢
    by_cases h : 32 ≤ q.n + 1 <;>
    simp [nock_exec, unitNoun_none, unitNoun_some, identNoun, ana_layer2'', by_arm, by.arm_at, by.get.arm_at, get_arm,
      hg, kCore, hq, ana_layer1', gte.arm_at, gte_arm, ht, ana_threshold, h, heSig_at, hs, hu]

/-! ## The check against all functions in progress -/

/-- The arm `+he-stack`. -/
theorem heStack_at : slot? 1372 ana = some (C (A 1) (A heStack)) := by kernel_rfl

set_option maxHeartbeats 1000000 in
/-- The second loop of `+recursive-call`: the first of `kin` that `kid` embeds. -/
theorem rc_he (kid : Ident) (g : Callgraph FinMap) (cap : Cape) (top : Option Ident)
    (kith : FinMap Ident (Kith FinMap)) (f r m : Noun) : ∀ kin : List Ident,
    nock (C recursive_call.loop1 (C (A (heSig mugF kid.1)) (C f (C r (C m
        (C recursive_call.battery (C (rcSamp kid kin g cap top kith) ana))))))) recursive_call.loop1
      = match kin.find? (fun i => heTest mugF heSock kid.1 i.1) with
        | none => some (A 0)
        | some u => (msgSock kid.1 u.1).map fun s => unitNoun rcNoun (some (false, (s, kid.2)))
  | [] => by nock_open recursive_call.loop1; simp [nock_exec, rcSamp, listNoun_nil]
  | u :: kin => by
    have ih := rc_he kid g cap top kith f r m kin
    have hs := he_sig_gate u.1
    have hd := dis_gate layer2 disIn_layer2.2 (heSig mugF u.1) (heSig mugF kid.1)
    have hh := he_sock_gate ana heSockIn_ana kid.1 u.1
    have hms := msg_sock_gate ana ⟨lib, ana_lib, soOf_lib⟩ kid.1 u.1
    simp only [rcSamp, listNoun_cons, identNoun] at ih ⊢
    rw [List.find?_cons]
    nock_open recursive_call.loop1
    by_cases h2 : heSig mugF u.1 = heSig mugF u.1 &&& heSig mugF kid.1
    · rw [← h2] at hd
      cases h3 : heSock kid.1 u.1 with
      | true =>
        rw [h3] at hh
        cases h4 : msgSock kid.1 u.1 <;> rw [h4] at hms <;>
          simp [nock_exec, heSig_at, hs, ana_layer2'', dis.arm_at, dis_arm, hd, ana_he_sock, he_sock_arm, hh,
            ana_msg_sock, msg_sock_arm, hms, h4, heTest, ← h2, h3, rcNoun, unitNoun_some, identNoun]
      | false =>
        rw [h3] at hh
        simp [nock_exec, heSig_at, hs, ana_layer2'', dis.arm_at, dis_arm, hd, ana_he_sock, he_sock_arm, hh, heTest,
          ← h2, h3, ih]
    · simp [nock_exec, heSig_at, hs, ana_layer2'', dis.arm_at, dis_arm, hd, heTest, h2, ih]

/-! ## The gate -/

@[nock_exec] theorem recursive_call_arm (c : Noun) :
    nock c recursive_call.arm
      = some (C recursive_call.battery (C (C (C (C (A 1) (A 0)) (C (A 0) (A 0)))
          (C (A 0) (C (A 0) (C (A 1) (C (A 0) (A 0)))))) c)) := by
  nock_open recursive_call.arm; simp only [nock_exec]

/-- The part of `recursive_call.battery` that computes `kmug`. -/
def rcKmug : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 84) (C (A
  0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 238)) (C (A 0) (A 56)))) (C (A 0) (A
  2)))))))))))

/-- The part of `recursive_call.battery` after `kmug`. -/
def rcRest : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 1) recursive_call.loop0) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6)
  (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A
  49149) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (C (A 0) (A 2014)) (C (A
  0) (A 2015))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A
  1) (A 0))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C
  (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 0x2fbd5) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A
  2) (C (A 10) (C (C (A 6) (C (A 0) (A 506))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A
  1372) (C (A 0) (A 63)))))))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 10942) (C (A 0) (A
  63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 504))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1)
  recursive_call.loop1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (C (A 1) (A
  25960)) (C (C (A 8) (C (C (A 9) (C (A 5492) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0)
  (A 504)) (C (A 0) (A 26)))) (C (A 0) (A 2)))))))) (C (A 0) (A 249)))))))))) (C (C (A 1) (A 0)) (C (C (A 1) (A
  0x636572)) (C (A 0) (A 5)))))))))

set_option maxHeartbeats 1000000 in
/-- **The gate `+recursive-call`** is `recursiveCall`. -/
theorem recursive_call_pill (kid : Ident) (kin : List Ident) (g : Callgraph FinMap) (cap : Cape) (top : Option Ident)
    (kith : FinMap Ident (Kith FinMap)) :
    nock (C recursive_call.battery (C (rcSamp kid kin g cap top kith) ana)) recursive_call.battery
      = (recursiveCall mugF heSock 32 kid kin (gCore g) cap top (kCore kith)).map (unitNoun rcNoun) := by
  have hk : ∃ km : Nat, recKin mugF (gCore g) cap kid (maskMug mugF cap kid.1) kin = recKin mugF (gCore g) cap kid km kin ∧
      nock (C recursive_call.battery (C (rcSamp kid kin g cap top kith) ana)) rcKmug = some (A km) := by
    cases kin with
    | nil => exact ⟨0, rfl, by unfold rcKmug rcSamp; simp [nock_exec, listNoun_nil]⟩
    | cons i kin =>
      have hm := mask_mug_gate cap kid.1
      exact ⟨_, rfl, by unfold rcKmug rcSamp; simp [nock_exec, listNoun_cons, identNoun, maskMug_at, hm]⟩
  obtain ⟨km, hk1, hk2⟩ := hk
  have hl := rc_kin kid g cap top kith km kin
  unfold recursiveCall
  rw [hk1]
  have hbat : ∀ s, nock s recursive_call.battery = nock s (C (A 8) (C rcKmug rcRest)) := by
    intro s; nock_open recursive_call.battery; rfl
  rw [hbat]
  simp only [nock_exec, hk2]
  cases hr : recKin mugF (gCore g) cap kid km kin with
  | none =>
    rw [hr] at hl
    unfold rcRest
    simp [nock_exec, hl]
  | some r =>
  rw [hr] at hl
  cases r with
  | some i =>
    unfold rcRest
    simp [nock_exec, hl, unitNoun_some, identNoun, rcNoun]
  | none =>
  have hw := walk_kith_gate kid top kith
  have hs := he_sig_gate kid.1
  simp only [hePartner]
  cases hk : walkKith (heTest mugF heSock) 32 kid top (kCore kith) with
  | some u =>
    rw [hk] at hw
    have hms := msg_sock_gate ana ⟨lib, ana_lib, soOf_lib⟩ kid.1 u.1
    unfold rcRest
    simp only [rcSamp, walkSamp, identNoun, unitNoun_none, unitNoun_some] at hl hw ⊢
    cases h4 : msgSock kid.1 u.1 <;> rw [h4] at hms <;>
      simp [nock_exec, hl, hw, walkArm_at, ana_msg_sock, msg_sock_arm, hms, h4, rcNoun, unitNoun_none, unitNoun_some,
        identNoun]
  | none =>
    rw [hk] at hw
    have hn := lent_gate layer2 (kin.map identNoun)
    rw [← listNoun_map_listN, List.length_map] at hn
    have ht := gte_gate layer1 arith_layer1.2.2.2.1 kin.length heStack
    have hh := rc_he kid g cap top kith (A 0) (A 0) (A km) kin
    unfold rcRest
    simp only [rcSamp, walkSamp, identNoun, unitNoun_none] at hl hw hh ⊢
    by_cases h : heStack ≤ kin.length
    · simp only [h, decide_true] at ht
      simp [nock_exec, hl, hw, walkArm_at, ana_layer1', ana_layer2'', gte.arm_at, gte_arm, lent.arm_at, lent_arm, hn,
        heStack_at, ht, h, heSig_at, hs, hh, unitNoun_none]
      cases kin.find? (fun i => heTest mugF heSock kid.1 i.1) with
      | none => simp [unitNoun_none]
      | some u => simp; rfl
    · simp only [h, decide_false] at ht
      simp [nock_exec, hl, hw, walkArm_at, ana_layer1', ana_layer2'', gte.arm_at, gte_arm, lent.arm_at, lent_arm, hn,
        heStack_at, ht, h, unitNoun_none]

end Compiler
end Formalization
