import proofs.Sound.Workers.TrimExec
import proofs.Sound.Analysis.Analysis
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open Ana Treap
variable {σ : Type} {O O' : Oracle σ} {l : Masks} {F : Frame → Frame}
    {R : Trace → Trace → Prop} {lib : Lib} {gul : Noun} {st st' : σ}
    {m m' r : Map (Option Noun)} {t t' : Trace} {a : Tone} {s : List Nat}

def projected (l : Masks) (b : Bell) (mono : Bool) (vs : List Noun) :=
  if mono then vs else select (l b) 0 vs

def onTone (f : Frame → Frame) : Tone → Tone
  | .zero v => .zero v
  | .one x => .one x
  | .two tr => .two (tr.map f)

/-- Change the arguments at the oracle boundary. The trace encoding is
internal to this comparison of two SSA executions. -/
def pull (l : Masks) (F G : Frame → Frame) (O : Oracle σ) : Oracle σ where
  call st b mono vs tr g := (O.call st b mono (projected l b mono vs) (tr.map F) g).map
    (fun (a,s) => (onTone G a,s))
  nok st u f g := (O.nok st u f g).map (fun (a,s) => (onTone G a,s))

structure Projects (l : Masks) (F G : Frame → Frame) : Prop where
  inv : ∀ a, F (G a) = a
  stop : ∀ n v, stopTag n = true → F (n,v) = (n,v)
  meac : ∀ n, F (Tag.meac,n) = (Tag.meac,n)
  meaf : ∀ (b : Bell) vs, F (Tag.meaf,C b.toNoun (listNoun id vs)) =
    (Tag.meaf,C b.toNoun (listNoun id (select (l b) 0 vs)))

def Mapped (F : Frame → Frame) (u v : Trace) := u.map F = v

variable {G : Frame → Frame}

theorem Projects.trace (h : Projects l F G) (tr : Trace) : (tr.map G).map F = tr := by
  induction tr <;> simp_all [List.map_cons,h.inv]

theorem Projects.sim (h : Projects l F G) (O : Oracle σ) (gul : Noun) :
    Sim l F (Mapped F) (pull l F G O) O gul where
  stop := h.stop
  meac := h.meac
  meaf := h.meaf
  localTrace _ := rfl
  call := by
    intro s b mono vs tr a s' he
    obtain ⟨⟨a',q⟩,e,hq⟩ := Option.map_eq_some_iff.mp he
    cases hq
    refine ⟨_,e,?_⟩
    cases a' <;> constructor
    exact h.trace _
  nok := by
    intro s u f a s' he
    obtain ⟨⟨a',q⟩,e,hq⟩ := Option.map_eq_some_iff.mp he
    cases hq
    refine ⟨_,e,fun t => ?_⟩
    cases a' <;> constructor
    simp [Mapped,h.trace]


private theorem list_inj : ∀ xs ys : List Noun, listNoun id xs = listNoun id ys → xs = ys
  | [], [], _ => rfl
  | x::xs, y::ys, h => by
    obtain ⟨rfl,ht⟩ := Noun.cell.inj h
    rw [list_inj _ _ ht]; rfl
  | [], _::_, h | _::_, [], h => by cases h

def payload (p : Bell × List Noun) : Noun := C p.1.toNoun (listNoun id p.2)

private theorem payload_inj {a b : Bell × List Noun} (e : payload a = payload b) : a = b := by
  obtain ⟨h,h'⟩ := Noun.cell.inj e
  obtain ⟨k,f⟩ := Noun.cell.inj h
  refine Prod.ext ?_ (list_inj _ _ h')
  have eq := Sock.toNoun_inj _ _ k
  rcases a with ⟨⟨x,y⟩,v⟩
  rcases b with ⟨⟨u,w⟩,z⟩
  change x = u at eq
  change y = w at f
  rw [eq,f]

/-- A private tag on the input side of the simulation distinguishes
frames returned by the target oracle from frames pushed by raw code. -/
def wrap (x : Frame) : Frame := (0,C (A x.1) x.2)

noncomputable def projectFrame (l : Masks) (x : Frame) : Frame :=
  open Classical in
  if x.1 = 0 then
    match x.2 with
    | .cell (.atom tag) v => (tag,v)
    | _ => x
  else if x.1 = Tag.meaf then
    if h : ∃ p, payload p = x.2 then
      let p := h.choose
      (Tag.meaf,payload (p.1,select (l p.1) 0 p.2))
    else x
  else x

theorem project_ok (l : Masks) : Projects l (projectFrame l) wrap where
  inv _ := rfl
  stop := by
    intro n v h
    simp [stopTag,or_assoc] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  meac _ := rfl
  meaf := by
    intro b vs
    have h : ∃ p, payload p = C b.toNoun (listNoun id vs) := ⟨(b,vs),rfl⟩
    have e : h.choose = (b,vs) := payload_inj h.choose_spec
    simp only [projectFrame,show Tag.meaf ≠ 0 by decide,↓reduceIte,h,e]
    rfl
