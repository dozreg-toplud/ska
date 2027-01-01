import proofs.Link.Run.SoftCut
import proofs.Link.Molds.SoftCall
import proofs.Link.Run.SoftEmit

/-!
# `+soft-emit`: its loop over the requests and the arm

* `softReqL`: the loop `^0/$` at the classes of the link, the table `axs` as the association list that
  `+soft-axes` returns (`alMap`), one round written with the gate `softCutG` of `+soft-cut`; `softReqL_eq`: from the
  empty tables it is the model's `softCutsM`;
* `SeRun`: the paths of the model `softEmit` where it returns, each with its calls in the order of the Hoon;
  `softEmit_open`: the model returns only along one of them.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Ana Hoon Compiler Pill

/-- The loop of `+soft-emit` over the requests: a request that `+soft-fits` refuses is a crash. -/
noncomputable def softReqL (axs : AxMap) (sur : NeedOrd) (k : Sock) :
    List (Nat × Need × Nat × Nat) → SoftChkL → SoftGotL → List Pole × List (Nat × Nat × Need) →
      CM (TreapMap mugF) (List Pole × List (Nat × Nat × Need))
  | [], _, _, acc => pure acc
  | (src, ned, node, pre) :: rest, chk, got, acc =>
    if softFits axs node pre ned 1 = some true then
      softCutG sur k src ned node pre got chk >>= fun (o, t, got', chk') =>
        softReqL axs sur k rest chk' got' (acc.1 ++ o, acc.2 ++ t)
    else crashM

theorem mapOf_alMap (axs : AxMap) : MapOf (alMap axs) axs := fun k => get_alMap axs k

theorem softReqL_cuts (axs : AxMap) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (chk : SoftChkL) (got : SoftGotL) (acc : List Pole × List (Nat × Nat × Need)),
      softReqL axs sur k reqs chk got acc = softCutsL (alMap axs) sur k reqs got chk acc
  | [], chk, got, acc => by rw [softReqL, softCutsL_nil]
  | (src, ned, node, pre) :: rest, chk, got, acc => by
    letI : TKey (Nat × Nat) := pairKey
    rw [softReqL, softCutsL_cons, softFitsT_eq (mapOf_alMap axs)]
    cases h : softFits axs node pre ned 1 with
    | none => simp
    | some b =>
      cases b
      · simp
      · simp only [↓reduceIte]
        exact congrArg _ (funext fun ⟨o, t, got', chk'⟩ => softReqL_cuts axs sur k rest _ _ _)

/-- From the empty tables the loop is the model's. -/
theorem softReqL_eq (axs : AxMap) (sur : NeedOrd) (k : Sock) (reqs : List (Nat × Need × Nat × Nat))
    (acc : List Pole × List (Nat × Nat × Need)) :
    softReqL axs sur k reqs Treap.empty Treap.empty acc = softCutsM axs sur k reqs [] [] acc := by
  rw [softReqL_cuts]
  exact softCutsL_eq (mapOf_alMap axs) sur k reqs acc

instance keepsDrop_softCutG (sur : NeedOrd) (k : Sock) (src : Nat) (ned : Need) (node pre : Nat) (got : SoftGotL)
    (chk : SoftChkL) : KeepsDrop (softCutG sur k src ned node pre got chk) :=
  ⟨fun g r h => (keepsDrop_softCutL sur k _ src ned 1 node pre got chk).keeps g r ((softCutG_eq ..).symm.trans h)⟩

instance keepsDrop_softReqL (axs : AxMap) (sur : NeedOrd) (k : Sock) (reqs : List (Nat × Need × Nat × Nat))
    (chk : SoftChkL) (got : SoftGotL) (acc : List Pole × List (Nat × Nat × Need)) :
    KeepsDrop (softReqL axs sur k reqs chk got acc) := by
  fun_induction softReqL axs sur k reqs chk got acc <;> keeps_drop

/-! ## The model of the arm by its paths -/

/-- The mode of `gen` through the walks of `+soft-emit`. -/
instance keepsDrop_softWalksE (wal : List SoftWalk) (nxt : Nat) :
    KeepsDrop (softWalksM wal nxt : CM (TreapMap mugF) Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softWalksM wal nxt g r.1 r.2 h).2⟩

instance keepsDrop_softConsE (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock) :
    KeepsDrop (softConsM tom ned axe k : CM (TreapMap mugF) (List SoftWalk × List Pole × Nat)) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softConsM tom ned axe k g r.1 r.2 h).2⟩

instance keepsDrop_retsRegs (ret : Rets) : KeepsDrop (retsRegs ret : CM (TreapMap mugF) (List Nat)) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.retsRegs ret g r.1 r.2 h).2⟩

instance keepsDrop_conv (n : Nat) (ret : Rets) (v : List Nat) : KeepsDrop (conv n ret v : CM (TreapMap mugF) (List Pole)) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.conv ret n v g r.1 r.2 h).2⟩

instance keepsDrop_softBack (mine : Rets) (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) :
    KeepsDrop (softBack mine kon b rin rub : CM (TreapMap mugF) Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softBack mine kon b rin rub g r.1 r.2 h).2⟩

theorem se_bind {α β : Type} {m : CM (TreapMap mugF) α} {f : α → CM (TreapMap mugF) β} {g : Gen (TreapMap mugF)}
    {r : β × Gen (TreapMap mugF)} (h : (m >>= f) g = some r) : ∃ a g1, m g = some (a, g1) ∧ f a g1 = some r := by
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨a, g1, h1, h2⟩

/-- `hopOf` returns: the block has no parameter and ends in a jump with no argument. -/
theorem hopOf_open {o : Nat} {b : Bool} {g : Gen (TreapMap mugF)} {r : (Blob × Jmp) × Gen (TreapMap mugF)}
    (h : hopOf o b g = some r) : ∃ body t, HoonMap.get g.blocks o = some ⟨[], body, Termin.hop (jmp0 t)⟩ ∧
      (b = true ∨ body = []) ∧ r = ((⟨[], body, Termin.hop (jmp0 t)⟩, jmp0 t), g) := by
  unfold hopOf at h
  obtain ⟨⟨par, body, fin⟩, hb, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rename_i hp
    obtain ⟨rfl, hp⟩ := hp
    cases fin <;> simp only [reduceCtorEq] at h
    rename_i t
    obtain ⟨args, t⟩ := t
    dsimp only at h
    split at h
    · rename_i ha
      subst ha
      simp only [Option.some.injEq] at h
      exact ⟨body, t, hb, hp, h.symm⟩
    · cases h
  · cases h

/-- What every path past the empty `req` has done: the axes, the loop, the head of the call. -/
structure SeFront (s : SoftCall) (g : Gen (TreapMap mugF)) (axs : AxMap) (opsC : List Pole)
    (tops : List (Nat × Nat × Need)) (g1 : Gen (TreapMap mugF)) (body : List Pole) (ht : Nat) : Prop where
  req : s.req ≠ []
  ax : softAxes s.ned 1 [] = some axs
  cut : softReqL axs s.sur s.b.less s.req.reverse Treap.empty Treap.empty ([], []) g = some ((opsC, tops), g1)
  d1 : g1.drop = false
  one : Lazy.tagsOnce (tops.map fun e => e.1) = true
  hed : HoonMap.get g1.blocks s.head = some ⟨[], body, Termin.hop (jmp0 ht)⟩

/-- What a path with something to try has done next: the last block, and `+soft-cons`. -/
structure SeCons (s : SoftCall) (tops : List (Nat × Nat × Need)) (g1 : Gen (TreapMap mugF)) (t : Nat × Nat × Need)
    (ts : List (Nat × Nat × Need)) (lt : Nat) (wal : List SoftWalk) (kon : List Pole) (rub : Nat)
    (g2 : Gen (TreapMap mugF)) : Prop where
  tries : softTriesP tops = t :: ts
  las : HoonMap.get g1.blocks s.last = some ⟨[], [], Termin.hop (jmp0 lt)⟩
  con : softConsM (tops.map fun (q, r, _) => (q, r)).reverse s.ned 1 (softKno s) g1 = some ((wal, kon, rub), g2)
  d2 : g2.drop = false

/-- The two blocks of a call and the block they go on to, the product in the parts of `ret.s`: `opt` receives it from the
plain version, `mer` are the parameters of the common block, `pv` the parts taken from the one noun of the subject version. -/
inductive SeCall (s : SoftCall) (rub : Nat) (g2 : Gen (TreapMap mugF)) (pes : Nat) (g : Gen (TreapMap mugF)) : Prop
  | mk (o0 : Nat) (orest mer pv : List Nat) (movs kov : List Pole) (merge : Nat) (ga gb g3 g4 gc gd : Gen (TreapMap mugF))
      (ho : retsRegs s.ret g2 = some (o0 :: orest, ga))
      (hm : retsRegs s.ret ga = some (mer, gb))
      (hv : movsOf mer s.pros = some movs)
      (h1 : emit ⟨mer, movs, Termin.hop (jmp0 s.out)⟩ gb = some (merge, g3))
      (h2 : emir s.plain ⟨[], (match s.key with
          | some k => Pole.cam s.b (flattenNeed s.ned) o0 k
          | Option.none => callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) o0) :: rtls orest,
        Termin.hop ⟨(o0 :: orest).map some, merge⟩⟩ g3 = some ((), g4))
      (hp : retsRegs s.ret { g4 with re := g4.re + 1 } = some (pv, gc))
      (hc : conv g4.re s.ret pv gc = some (kov, gd))
      (h3 : emit ⟨[], (match s.key with
          | some k => Pole.csm s.b rub g4.re k
          | Option.none => callOpR s.b s.rin Option.none (some rub) [] g4.re) :: kov,
        Termin.hop ⟨pv.map some, merge⟩⟩ gd = some (pes, g))

/-- The end of a call and of a tail call, from the block `pes` on. -/
inductive SeRest (o : Nat) (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Nat)
    (wal : List SoftWalk) (kon : List Pole) (pes : Nat) (g : Gen (TreapMap mugF)) (r : Unit × Gen (TreapMap mugF)) : Prop
  | flag (n fail0 fail f : Nat) (g1 g2 g3 : Gen (TreapMap mugF))
      (h1 : emit ⟨[], kon, Termin.hop (jmp0 pes)⟩ g = some (fail0, g1))
      (h2 : softWalksM wal fail0 g1 = some (fail, g2))
      (h3 : softFreeF g2.blocks s.last (tries.map fun (_, _, n) => flattenNeed n).flatten n [o] [] = some false)
      (h4 : softFlag s ops tries (jmp0 ht) (jmp0 lt) fail g2 = some (f, g3)) (hr : r = ((), g3))
  | free (n fail0 fail first : Nat) (g1 g2 g3 g4 : Gen (TreapMap mugF))
      (h1 : emit ⟨[], kon, Termin.hop (jmp0 pes)⟩ g = some (fail0, g1))
      (h2 : softWalksM wal fail0 g1 = some (fail, g2))
      (h3 : softFreeF g2.blocks s.last (tries.map fun (_, _, n) => flattenNeed n).flatten n [o] [] = some true)
      (h4 : softTriesLoop fail tries lt g2 = some (first, g3))
      (h5 : emir s.head ⟨[], ops, Termin.hop (jmp0 ht)⟩ g3 = some ((), g4))
      (h6 : emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩ g4 = some r)

/-- **The paths of `+soft-emit`** where it returns in the mode `%run`, the calls in the order of the Hoon. -/
inductive SeRun (mine : Rets) (o : Nat) (s : SoftCall) (g : Gen (TreapMap mugF)) (r : Unit × Gen (TreapMap mugF)) : Prop
  | nil (h : s.req = []) (hr : r = ((), g))
  | whole (axs : AxMap) (opsC : List Pole) (tops : List (Nat × Nat × Need)) (g1 : Gen (TreapMap mugF))
      (body : List Pole) (ht : Nat) (F : SeFront s g axs opsC tops g1 body ht) (h0 : softTriesP tops = [])
      (h1 : emir s.head ⟨[], body ++ (opsC ++ softMoves tops), Termin.hop (jmp0 ht)⟩ g1 = some r)
  | tail (axs : AxMap) (opsC : List Pole) (tops : List (Nat × Nat × Need)) (g1 g2 g3 : Gen (TreapMap mugF))
      (body : List Pole) (ht lt : Nat) (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need))
      (wal : List SoftWalk) (kon : List Pole) (rub pes : Nat)
      (F : SeFront s g axs opsC tops g1 body ht) (K : SeCons s tops g1 t ts lt wal kon rub g2) (hk : s.kin = 1)
      (h1 : softBack mine [] s.b s.rin rub g2 = some (pes, g3))
      (R : SeRest o s (body ++ (opsC ++ softMoves tops)) (t :: ts) ht lt wal kon pes g3 r)
  | call (axs : AxMap) (opsC : List Pole) (tops : List (Nat × Nat × Need)) (g1 g2 g3 : Gen (TreapMap mugF))
      (body : List Pole) (ht lt : Nat) (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need))
      (wal : List SoftWalk) (kon : List Pole) (rub pes : Nat)
      (F : SeFront s g axs opsC tops g1 body ht) (K : SeCons s tops g1 t ts lt wal kon rub g2) (hk : s.kin = 0)
      (C : SeCall s rub g2 pes g3) (R : SeRest o s (body ++ (opsC ++ softMoves tops)) (t :: ts) ht lt wal kon pes g3 r)
  | mean (axs : AxMap) (opsC : List Pole) (tops : List (Nat × Nat × Need))
      (g1 g2 g3 g4 g5 : Gen (TreapMap mugF))
      (body : List Pole) (ht lt : Nat) (t : Nat × Nat × Need) (ts : List (Nat × Nat × Need))
      (wal : List SoftWalk) (kon : List Pole) (rub fail0 fail f : Nat) (bdy : Noun)
      (F : SeFront s g axs opsC tops g1 body ht) (K : SeCons s tops g1 t ts lt wal kon rub g2) (hk : s.kin = 2)
      (hx : s.aux = some bdy)
      (h1 : emit ⟨[], kon ++ [Pole.htp TraceTag.mean rub bdy], Termin.hop (jmp0 s.out)⟩ g2 = some (fail0, g3))
      (h2 : softWalksM wal fail0 g3 = some (fail, g4))
      (h3 : softFlag s (body ++ (opsC ++ softMoves tops)) (t :: ts) (jmp0 ht) (jmp0 lt) fail g4 = some (f, g5))
      (hr : r = ((), g5))

theorem blobAt_open {o : Nat} {g : Gen (TreapMap mugF)} {b : Blob} {g1 : Gen (TreapMap mugF)}
    (h : blobAt o g = some (b, g1)) : HoonMap.get g.blocks o = some b ∧ g1 = g := by
  obtain ⟨b', hb, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨hb, rfl⟩

/-- The end of the arm from the block `pes` on, as the model writes it. -/
theorem seRest_open {o : Nat} {s : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {ht lt : Nat}
    {wal : List SoftWalk} {kon : List Pole} {pes : Nat} {g : Gen (TreapMap mugF)} {r : Unit × Gen (TreapMap mugF)}
    (h : (do
      let fail0 ← emit ⟨[], kon, Termin.hop (jmp0 pes)⟩
      let fail ← softWalksM wal fail0
      let g ← get
      match softFreeF g.blocks s.last (tries.map fun (_, _, n) => flattenNeed n).flatten (softFuel g.blocks) [o] [] with
      | none => crashM
      | some false => do
        let _ ← softFlag s ops tries (jmp0 ht) (jmp0 lt) fail
        pure ()
      | some true => do
        let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) (jmp0 lt).there
        emir s.head ⟨[], ops, Termin.hop (jmp0 ht)⟩
        emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩ : CM (TreapMap mugF) Unit) g = some r) :
    SeRest o s ops tries ht lt wal kon pes g r := by
  obtain ⟨fail0, g1, h1, h⟩ := se_bind h
  obtain ⟨fail, g2, h2, h⟩ := se_bind h
  obtain ⟨g', g2', e, h⟩ := se_bind h
  cases e
  generalize h3 : softFreeF (Map := TreapMap mugF) _ _ _ _ _ _ = q at h
  rcases q with _ | _ | _
  · cases h
  · dsimp only at h
    obtain ⟨f, g3, h4, h⟩ := se_bind h
    cases h
    exact .flag _ fail0 fail f g1 g2 g3 h1 h2 h3 h4 rfl
  · dsimp only at h
    obtain ⟨first, g3, h4, h⟩ := se_bind h
    obtain ⟨⟨⟩, g4, h5, h⟩ := se_bind h
    exact .free _ fail0 fail first g1 g2 g3 g4 h1 h2 h3 ((congrFun (softTriesLoop_eq fail tries lt) g2).trans h4) h5 h

theorem softEmit_open {mine : Rets} {o : Nat} {s : SoftCall} {g : Gen (TreapMap mugF)} {r : Unit × Gen (TreapMap mugF)}
    (h : softEmit mine o s g = some r) (hd : g.drop = false) : SeRun mine o s g r := by
  unfold softEmit at h
  split at h
  · rename_i hq; cases h; exact .nil hq rfl
  rename_i hq
  cases hax : softAxes s.ned 1 [] with
  | none => rw [hax] at h; cases h
  | some axs =>
  rw [hax] at h
  dsimp only at h
  obtain ⟨⟨opsC, tops⟩, g1, hcut, h⟩ := se_bind h
  rw [← softReqL_eq] at hcut
  have d1 : g1.drop = false := (drop_of hcut).trans hd
  dsimp only at h
  split at h
  · cases h
  rename_i hone
  obtain ⟨⟨hed, htj⟩, g1', hh, h⟩ := se_bind h
  obtain ⟨body, ht, hhed, _, e⟩ := hopOf_open hh
  cases e
  dsimp only at h
  have F : SeFront s g axs opsC tops g1 body ht := ⟨hq, hax, hcut, d1, by simpa using hone, hhed⟩
  split at h
  · rename_i h0
    exact .whole axs opsC tops g1 body ht F h0 h
  rename_i h0
  obtain ⟨t, ts, htr⟩ := List.exists_cons_of_ne_nil h0
  obtain ⟨⟨lab, ltj⟩, g1', hh, h⟩ := se_bind h
  obtain ⟨bl, lt, hlas, hbl, e⟩ := hopOf_open hh
  cases e
  simp only [Bool.false_eq_true, false_or] at hbl
  subst hbl
  dsimp only at h
  obtain ⟨⟨wal, kon, rub⟩, g2, hcon, h⟩ := se_bind h
  have d2 : g2.drop = false := (drop_of hcon).trans d1
  have K : SeCons s tops g1 t ts lt wal kon rub g2 := ⟨htr, hlas, hcon, d2⟩
  dsimp only at h
  rw [htr] at h
  split at h
  · rename_i hk
    unfold softEmitMean at h
    cases hx : s.aux with
    | none => rw [hx] at h; cases h
    | some bdy =>
    rw [hx] at h
    dsimp only at h
    obtain ⟨fail0, g3, h1, h⟩ := se_bind h
    obtain ⟨fail, g4, h2, h⟩ := se_bind h
    obtain ⟨f, g5, h3, h⟩ := se_bind h
    cases h
    exact .mean axs opsC tops g1 g2 g3 g4 g5 body ht lt t ts wal kon rub fail0 fail f bdy F K hk hx h1 h2 h3 rfl
  rename_i hk2
  obtain ⟨pes, g6, hp, h⟩ := se_bind h
  have R := seRest_open h
  split at hp
  · rename_i hk
    exact .tail axs opsC tops g1 g2 g6 body ht lt t ts wal kon rub pes F K hk hp R
  split at hp
  · rename_i hk
    obtain ⟨opt, ga, ho, hp⟩ := se_bind hp
    obtain ⟨mer, gb, hm, hp⟩ := se_bind hp
    obtain ⟨⟨o0, orest⟩, gb', e, hp⟩ := se_bind hp
    cases opt <;> simp only [lest, pure, StateT.pure, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    dsimp only at hp
    obtain ⟨movs, gb', e, hp⟩ := se_bind hp
    obtain ⟨movs', hv, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨merge, g3, h1, hp⟩ := se_bind hp
    obtain ⟨⟨⟩, g4, h2, hp⟩ := se_bind hp
    obtain ⟨_, _, e, hp⟩ := se_bind hp
    cases e
    obtain ⟨pv, gc, hpv, hp⟩ := se_bind hp
    obtain ⟨kov, gd, hc, hp⟩ := se_bind hp
    exact .call axs opsC tops g1 g2 g6 body ht lt t ts wal kon rub pes F K hk
      ⟨_, _, mer, pv, movs, kov, merge, ga, gb, g3, g4, gc, gd, ho, hm, hv, h1, h2, hpv, hc, hp⟩ R
  · cases hp

end Link
end Formalization
