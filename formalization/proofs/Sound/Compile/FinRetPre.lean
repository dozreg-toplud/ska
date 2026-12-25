import proofs.Total.SoftFold
import proofs.Sound.Run.RunSoftRet
import proofs.Sound.Run.RunMedeSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Half 2a of (SOFT-RET): `RetPre` of every open call at the state behind `+coerce-lazy`

`RetPre g o e` (`proofs/Sound/Run/RunSoftRet.lean`) is what `softEmit o e` reads of the `gen` and of the record of an
open call.  `softDone_ret_of_softPre` (`proofs/Total/SoftRetFold.lean`) takes it of every open call at the state `s3`
behind `+coerce-lazy`.

* `retPre_of_preR`: from the pre-record invariant `PreR need s P` (what `walk_s3` gives at `s3`) the fields `drop`,
  `kin`, `bell`, `regs`, `head`, `last`, `bond`, `lab`, `nolax` at the kinds 0 and 1, and all of `k2` are PROVED
  ((EPI-SHAPE) of `k2` is the field `epi` of `CallShape`); so are `nolax` at the kind 2 (the field `nolax2` of
  `CallShape`, (NED-NOLAX-2)) and `pre` (the third conjunct of (REQ-SHAPE), `ReqShAll s`, a hypothesis here and a
  theorem at `s3`: `reqSh_s3`, `proofs/Sound/Compile/FinSoftStatic.lean`) and `once` (`once_of_nodes`, from the nodes
  of the recorded requests pairwise apart, the first conjunct of (REQ-NODES), a hypothesis here and a theorem at `s3`:
  `reqNodes_s3`) and `fits` (the fourth conjunct of (REQ-SHAPE), (REQ-FITS)) and `norm` (the needs of the
  recorded requests normal, a hypothesis here and a theorem at `s3`: `reqNorm_s3`).  That no
  need of the environment holds a `%lax` is `EnvStat.nolax`, passed as `hnl`.
* `retPre_s3`: the same at the state behind `+coerce-lazy`, under the hypotheses of `Total.SoftPre`, concluding
  the text that `softDone_ret_of_softPre` takes.  Its three hypotheses on `s3` ((REQ-SHAPE), the nodes apart, the
  normal needs) are theorems one file up (`proofs/Sound/Compile/FinSoftStatic.lean`, which imports the walk at the empty
  table); `retPre2a` of `proofs/Sound/Compile/FinGapJ.lean` is half 2a with none of them.
* `noLax_of_ordB`, `softRel_pre`: the two small facts behind `nolax` and `pre` (`+soft-ask` records what
  `softRel` gives, and the prefix it gives is never 0; `softRel_pre` has no reader since `pre` is read off
  (REQ-SHAPE)).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A need whose order form holds no `%lax` holds none. -/
theorem noLax_of_ordB : ∀ n : Need, ordNoLax (needToOrd n) = true → noLax n = true
  | Need.none, _ => rfl
  | Need.this _, _ => rfl
  | Need.pair p q, h => by
    simp only [needToOrd, ordNoLax, Bool.and_eq_true] at h
    simp only [noLax, Bool.and_eq_true]
    exact ⟨noLax_of_ordB p h.1, noLax_of_ordB q h.2⟩
  | Need.both _ p q, h => by
    simp only [needToOrd, ordNoLax, Bool.and_eq_true] at h
    simp only [noLax, Bool.and_eq_true]
    exact ⟨noLax_of_ordB p h.1, noLax_of_ordB q h.2⟩
  | Need.lax _ _ _ _, h => by simp [needToOrd, ordNoLax] at h

/-- A list without a number twice passes the fold of `+soft-emit`. -/
theorem tagsOnce_nodupF : ∀ (l : List Nat), l.Nodup → tagsOnce l = true
  | [], _ => rfl
  | x :: rest, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp [tagsOnce, h1, tagsOnce_nodupF rest h2]

/-- **(REQ-ONCE) from the first conjunct of (REQ-NODES)** (the second one, (LAB-REQ), fails behind the walk of
`+coerce-lazy`, which records at the nodes of labels it keeps): the parts of recorded requests whose nodes are
pairwise apart, in the order `+soft-emit` reads them (flopped), are at different axes. -/
theorem once_of_nodes {e : SoftCall} (hp : e.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1) :
    tagsOnce ((e.req.reverse.flatMap (reqTops e.sur e.b.less)).map (·.1)) = true := by
  have hr : e.req.reverse.Pairwise (fun a b => NApart a.2.2.1 b.2.2.1) :=
    List.pairwise_reverse.2 (hp.imp NApart.symm)
  have ht := reqs_apart e.sur e.b.less _ hr
  apply tagsOnce_nodupF
  rw [List.Nodup, List.pairwise_map]
  exact ht.imp (fun {a b} (hab : TApart a b) (e' : a.1 = b.1) => hab.1 (by rw [← e']; exact under_refl a.1))

/-- **`RetPre` of every open call of a state of the pre-record invariant**, with `EnvStat.nolax` of the needs
(`hnl`), (REQ-SHAPE) of the recorded requests (`hsh`), their nodes pairwise apart (`hnod`) and their needs normal
(`hnorm`).  (EPI-SHAPE) is read off the invariant: the field `epi` of `CallShape`. -/
theorem retPre_of_preR {need : Bell → Option NeedOrd} {s : GenSf TM} {P : Nat → Nat → Prop}
    (hP : PreR need s P) (hnl : ∀ b ned, need b = some ned → ordNoLax ned = true) (hsh : ReqShAll s)
    (hnod : ∀ o e, HoonMap.get s.soft o = some e → e.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1)
    (hnorm : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, NormT q.2.1) :
    ∀ o e, HoonMap.get s.soft o = some e → RetPre s.g o e := by
  intro o e he
  have sh := hP.ok.dom.shape o e he
  have hc := hP.call o e he
  obtain ⟨p1, p2, p3⟩ := sh.pos
  refine
    { drop := hP.ok.nodrop
      kin := sh.kin
      nolax := ?_
      bell := sh.bell
      fits := fun axs hax q hq => (hsh o e he q hq).2.2.2 axs hax
      pre := fun q hq _ => (hsh o e he q hq).2.2.1
      regs := fun q hq => (hP.ok.soft.req o e he q hq).2
      norm := hnorm o e he
      once := once_of_nodes (hnod o e he)
      head := sh.head
      last := sh.lastE
      bond := ?_
      lab := ⟨hP.ok.w.key_lt he, hP.lt o e he e.plain (by simp [ownL]), by omega⟩
      k2 := ?_ }
  · by_cases hk : e.kin = 2
    · exact sh.nolax2 hk
    · exact noLax_of_ordB e.ned (hnl e.b _ (hc.env hk))
  · obtain ⟨b, hb, -, hf⟩ := sh.bond
    exact ⟨b, hb, hf⟩
  · intro hk
    obtain ⟨ep, body, haux, hlt⟩ := sh.aux2 hk
    obtain ⟨epi, hepi, hpar, hhop, hhme⟩ := sh.epi hk ep body haux
    exact ⟨ep, body, _, epi, haux, sh.plain2x hk ep body haux, rfl, rfl, hepi, hpar, hhop, hhme,
      hP.ok.soft.epi o e he hk ep body haux, by omega, by omega, by omega⟩

/-- **Half 2a at the state behind `+coerce-lazy`**: under the hypotheses of `Total.SoftPre`, with (REQ-SHAPE), the
nodes of the recorded requests pairwise apart and their needs normal at `s3` given, every open call of `s3` has
`RetPre`: the text that `softDone_ret_of_softPre` takes. -/
theorem retPre_s3 (hSP : Total.SoftPre) :
    ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
      (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
      EnvStat env (Comp.sndOf code) → (∀ b, b ∈ Total.callB nm → Drv.sockNorm b.less = true) →
      Total.SofOK env (Comp.sndOf code) → Total.Hinted env.cod nm → Total.Called env nm → Total.Axis10 nm →
      runModel false env (Comp.sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      Total.PreOptN nex s1 →
      collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
      coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
      ReqShAll s3 →
      (∀ o e, HoonMap.get s3.soft o = some e → e.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1) →
      (∀ o e, HoonMap.get s3.soft o = some e → ∀ q ∈ e.req, NormT q.2.1) →
      ∀ x e, HoonMap.get s3.soft x = some e → RetPre s3.g x e := by
  intro env code nm nex s1 cape nedF g2 s3 hst hno hsof hh hc ha hrun hpre hcol hco hsh hnod hnorm
  obtain ⟨P, hR, -, -⟩ := hSP env code nm nex s1 cape nedF g2 s3 hst hno hsof hh hc ha hrun hpre hcol hco
  exact retPre_of_preR hR hst.nolax hsh hnod hnorm

end Formalization.SkaModel.RunSpec
