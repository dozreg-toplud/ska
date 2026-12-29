import proofs.Sound.Compile.FinExec
import proofs.Link.State.PokeLink
import proofs.Link.Analysis.SkaPokeLinkProved
import proofs.Link.Poke.FastBranchLink
import proofs.Link.Hoon.CueLink

/-!
# From the worker compiler to the original pill statement

The step below is the worker compiler, including final switch conversion.
The old SCC compiler does not enter this reduction. In particular no
equality between the old and new SSA or caches is required.
-/
namespace Formalization.Top

open Nock SkaModel SkaModel.Top SkaModel.Frame SkaModel.Total SkaModel.Glue
open Link Link.PokeCore SkaModel.Raw.RawStGenCheck

set_option autoImplicit false

variable {step : Compile} {I : SX → Prop} {P : SX → Bell → Prop}

def framed (P : SX → Bell → Prop) (cr : Noun) (b : Bell) : Prop :=
  ∃ s, bridge.dec cr = some s ∧ P s b

private theorem kept (h : DireLaws (poke step) I P) {s t : SX} {ov : Ovum} {p : Prod TM}
    (hi : I s) (ho : DireOrFull ov) (hp : poke step s ov = some (p,t)) : I t := by
  rcases ho with ⟨b,m,rfl⟩ | ⟨u,f,rfl⟩
  · exact h.keep.dire _ _ _ _ _ hi hp
  · exact h.keep.full _ _ _ _ _ hi hp

theorem worker_dire (ok : ∀ s, I s → OkX s) (h : DireLaws (poke step) I P) :
    DireLaws (pkFr bridge (poke step)) (InvFr bridge I) (framed P) := by
  have lift : ∀ cr ov p cr', InvFr bridge I cr → pkFr bridge (poke step) cr ov = some (p,cr') →
      ∃ s t, bridge.dec cr = some s ∧ I s ∧ poke step s ov = some (p,t) ∧
        (I t → bridge.dec cr' = some t) := by
    rintro cr ov p cr' ⟨s,hd,hi⟩ hp
    obtain ⟨s',t,he,ht,rfl⟩ := pkFr_some hp
    rw [hd] at he
    cases he
    exact ⟨s,t,hd,hi,ht,fun i => bridge.dec_enc _ _ _ _ _ hd (ok t i)⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro cr b m p cr' hi hp
    obtain ⟨s,t,_,hs,ht,hd⟩ := lift _ _ _ _ hi hp
    have j := h.keep.dire _ _ _ _ _ hs ht
    exact ⟨t,hd j,j⟩
  · intro cr u f p cr' hi hp
    obtain ⟨s,t,_,hs,ht,hd⟩ := lift _ _ _ _ hi hp
    have j := h.keep.full _ _ _ _ _ hs ht
    exact ⟨t,hd j,j⟩
  · intro cr r q p cr' hi hp
    obtain ⟨s,t,_,hs,ht,hd⟩ := lift _ _ _ _ hi hp
    have j := h.fast _ _ _ _ _ hs ht
    exact ⟨t,hd j,j⟩
  · rintro cr a m ⟨s,hd,hi⟩ ⟨s',he,ha⟩
    rw [hd] at he
    cases he
    obtain ⟨r,hr⟩ := h.answered s a m hi ha
    simp [pkFr,hd,hr]
  · intro cr ov b c new cr' hi ho hp
    obtain ⟨s,t,_,hs,ht,hd⟩ := lift _ _ _ _ hi hp
    exact (h.good _ _ _ _ _ _ hs ho ht).mono fun a ha => ⟨t,hd (kept h hs ho ht),ha⟩
  · rintro cr ov p cr' a hi ho hp ⟨s',he,ha⟩
    obtain ⟨s,t,hdec,hs,ht,hd⟩ := lift _ _ _ _ hi hp
    rw [hdec] at he
    cases he
    exact ⟨t,hd (kept h hs ho ht),h.kept _ _ _ _ _ hs ho ht ha⟩

/-- For the proof, retain even a split whose two arguments have been
removed. Only the need field returned for an internal call changes.
This field is never inspected by callBody. -/
abbrev Shapes := SX → Bell → Bool → NeedOrd

def describe (n : NeedOrd) : Prod TM → Prod TM
  | .ir b c w => .ir b {c with need := n} w
  | p => p

noncomputable def view (shape : Shapes) (step : Compile) (s : SX) :
    Ovum → Option (Prod TM × SX)
  | .dire b m => (poke step s (.dire b m)).map fun r => (describe (shape s b m) r.1,r.2)
  | ov => poke step s ov

private theorem enc_dire (cr : Noun) (b : Bell) (m : Bool) (p q : Prod TM) (s : SX) :
    bridge.enc cr (.dire b m) p s = bridge.enc cr (.dire b m) q s := by
  rcases cr with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> rfl

private theorem internal (shape : Shapes) (O : Oracle Noun) :
    callBody libP (pkFr bridge (poke step)) O = callBody libP (pkFr bridge (view shape step)) O := by
  letI : Comp.LibAt libP := ⟨⟩
  funext cr b m args tr gul
  unfold callBody pkFr
  cases bridge.dec cr with
  | none => rfl
  | some s =>
    simp only [Option.bind_some,view]
    cases poke step s (.dire b m) with
    | none => rfl
    | some r =>
      obtain ⟨p,t⟩ := r
      cases p with
      | nil | drop => rfl
      | ir a x new =>
        simp only [Option.map_some, Option.bind_some, describe]
        rw [RunSpec.execEntry_runFrom,RunSpec.execEntry_runFrom,enc_dire cr b m (.ir a x new)
          (.ir a {x with need := shape s b m} new) t]

/-- Even deferred calls made by trace rendering have identical behavior
at each fuel level. No precondition on the values or the core is needed. -/
theorem view_exec (shape : Shapes) (step : Compile) :
    interp libP (pkFr bridge (poke step)) = interp libP (pkFr bridge (view shape step)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [interp,interp,ih,internal shape]
    rfl

/-- Select the derivation using the pending registrations of the current
core. One poke can change them, including when it discovers new code. -/
noncomputable def current (f : Noun → Noun → Ovum → Option (Prod TM × Noun)) (cr : Noun) :=
  f (pendOf cr) cr

variable {f : Noun → Noun → Ovum → Option (Prod TM × Noun)} {K : Noun → Prop}

theorem current_dire {Q : Noun → Bell → Prop} (h : ∀ a, DireLaws (f a) K Q) :
    DireLaws (current f) K Q where
  keep := ⟨fun cr => (h (pendOf cr)).keep.dire cr,fun cr => (h (pendOf cr)).keep.full cr⟩
  fast cr := (h (pendOf cr)).fast cr
  answered cr := (h (pendOf cr)).answered cr
  good cr := (h (pendOf cr)).good cr
  kept cr := (h (pendOf cr)).kept cr

theorem current_sound (h : ∀ a, Sound libP (f a) K)
    (eq : ∀ cr, K cr → ∀ a, needOf (current f) cr = needOf (f a) cr) :
    Sound libP (current f) K where
  dire := by
    intro cr b m p t hi hp
    obtain ⟨ht,le⟩ := (h (pendOf cr)).dire cr b m p t hi hp
    rw [eq cr hi (pendOf cr),eq t ht (pendOf cr)]
    exact ⟨ht,le⟩
  full := by
    intro cr s q p t hi hp
    obtain ⟨ht,le⟩ := (h (pendOf cr)).full cr s q p t hi hp
    rw [eq cr hi (pendOf cr),eq t ht (pendOf cr)]
    exact ⟨ht,le⟩
  dire_code := by
    intro cr b m p t hi hp
    have ht := ((h (pendOf cr)).dire cr b m p t hi hp).1
    rw [eq t ht (pendOf cr)]
    exact (h (pendOf cr)).dire_code cr b m p t hi hp
  full_code := by
    intro cr s q p t hi hp
    have ht := ((h (pendOf cr)).full cr s q p t hi hp).1
    rw [eq t ht (pendOf cr)]
    exact (h (pendOf cr)).full_code cr s q p t hi hp

private theorem current_exec (shape : Shapes) (family : Noun → Compile) :
    interp libP (current fun a => pkFr bridge (poke (family a))) =
    interp libP (current fun a => pkFr bridge (view shape (family a))) := by
  have eq (O : Oracle Noun) :
      callBody libP (current fun a => pkFr bridge (poke (family a))) O =
      callBody libP (current fun a => pkFr bridge (view shape (family a))) O := by
    funext cr
    exact congrFun (internal (step := family (pendOf cr)) shape O) cr
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [interp,interp,ih,eq]
    rfl

theorem full_of_workers (family : Noun → Compile) (shape : Shapes)
    (start : I (emptyN ())) (ok : ∀ s, I s → OkX s)
    (links : ∀ a s, I s → Linked (family a) s a)
    (calls : ∀ a, DireLaws (poke (family a)) I P)
    (sound : ∀ a, Sound libP (view shape (family a)) I)
    (halts : ∀ a, FullAnswers (poke (family a)) I)
    (same : ∀ s, I s → ∀ a b, needOf (view shape (family a)) s = needOf (view shape (family b)) s) :
    Ska.Full := by
  let pk := fun a => pkFr bridge (poke (family a))
  let vw := fun a => pkFr bridge (view shape (family a))
  have hok (a) : OkKept (view shape (family a)) I OkX :=
    ⟨fun _ _ _ _ t _ i _ => ok t i, fun _ _ _ _ t _ i _ => ok t i, fun _ _ _ _ t _ i _ => ok t i⟩
  have h₀ := invStart_fr bridge bridge_hd0 start
  have hD : DireLaws (current pk) (InvFr bridge I) (framed P) :=
    current_dire fun a => worker_dire ok (calls a)
  have hpm : Assembly.PokeModel (current pk) := by
    refine ⟨InvFr bridge I, framed P, h₀, hD, ?_⟩
    rintro cr hc ⟨s,hd,hi⟩
    exact pokeAt skaPokeLink fastBranchLink hc hd (links _ s hi) (fun u a b => halts _ s u a b hi)
  have hs : Sound libP (current vw) (InvFr bridge I) := by
    apply current_sound (fun a => sound_fr bridge (hok a) (sound a))
    rintro cr ⟨s,hd,hi⟩ a
    change needOf (vw (pendOf cr)) cr = needOf (vw a) cr
    unfold vw
    rw [needOf_pkFr _ _ hd,needOf_pkFr _ _ hd,same s hi (pendOf cr) a]
  have ht : FullAnswers (current vw) (InvFr bridge I) := by
    intro cr sub x y hi
    exact halting_fr bridge (show FullAnswers (view shape (family (pendOf cr))) I from halts _) cr sub x y hi
  have hp : Assembly.Via libP (current pk) (current vw) (InvFr bridge I) :=
    ⟨hpm,hs,ht,h₀,hD.fast,libSlam_libP,libFormat_libP,mookFormat_libP,
      fun _ _ _ => rfl,fun _ _ _ => rfl,current_exec shape family⟩
  exact Assembly.Via.full_of_premises hp Assembly.cueLink

end Formalization.Top
