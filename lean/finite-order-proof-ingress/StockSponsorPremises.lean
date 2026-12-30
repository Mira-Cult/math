import StockSponsorIncidencePR
/-!
**Search terms** · source proof recursion | strictly smaller premises |
actual child views | logical branches | solver-free numerical driver

Use the original source proof code as a natural recursion parameter.
Child handles appear only as witnesses for correctness on the selected
arcs. Every call is made on a computed address. No such handle or
child proof output is an input to the program.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

namespace Rules

abbrev Setting := Ctx × Scope × Seq
abbrev Return := Seq × Plan
def frameAt (n : Occurrence) : Setting := (n.address.2.1,n.address.2.2,n.header)
def answer (n : Occurrence) : Return := (n.header,n.output)
def lower := Below key rank written

def Single (n : Occurrence) (addr : Address) (f : Return → Plan) :=
  ∃ y : Occurrence, y.address = addr ∧ n.output = f (answer y)

def Double (n : Occurrence) (a b : Address) (f : Return → Return → Plan) :=
  ∃ y z : Occurrence, y.address = a ∧ z.address = b ∧ n.output = f (answer y) (answer z)


def scene : Rep key frameAt :=
  inputWord.second.first.pair (inputWord.second.second.pair inferAt)

def invoke {n y : X → Occurrence} (site : Rep u (fun x => (y x).address))
    (less : ∀ x, (y x).rank < (n x).rank) :
    Task u (fun x => lower (n x)) (fun x => answer (y x)) := by
  have ask : Task u (fun x => lower (n x)) (fun x => (y x).output) :=
    Task.call site _ (fun x => ⟨y x,less x,rfl,rfl⟩)
  exact ask.endWith fun t reply => (inferAt.via y (site.out.before id t)).pair reply

def record {a : X → Address} {n y : X → Occurrence}
    (site : Rep u a) (eq : ∀ x, (y x).address = a x)
    (less : ∀ x, proof (a x).1 < (n x).rank) :
    Task u (fun x => lower (n x)) (fun x => answer (y x)) :=
  invoke (site.change (fun x => (eq x).symm))
    (fun x => by change proof (y x).address.1 < _; rw [eq]; exact less x)

variable {n : X → Occurrence} {a b : X → Address}
variable {f : X → Return → Plan} {g : X → Return → Return → Plan}

def unaryPrice (s : Rep u a)
    (bill : Rep (fun j : Return × X => encode (code j.1) (u j.2)) (fun j => f j.2 j.1))
    (smaller : ∀ x, proof (a x).1 < (n x).rank)
    (paid : ∀ x, Single (n x) (a x) (f x)) :
    Task u (fun x => lower (n x)) (fun x => (n x).output) := by
  let T := {p : X × Occurrence // p.2.address = a p.1}
  let i := fun z : T => z.val.1
  let y := fun z : T => z.val.2
  let ask := record (n:=fun z => n (i z)) (y:=y) (s.via i (input _))
    (fun z => z.property) (fun z => smaller (i z))
  let job := ask.endWith (b:=fun z => f (i z) (answer (y z))) fun t v =>
    bill.via (fun z => (answer (y z),i z)) (v.out.zip t)
  refine branch job.box ?_
  intro x
  obtain ⟨p,e,h⟩ := paid x
  rw [h]
  exact job.holds ⟨(x,p),e⟩

def binaryPrice (l : Rep u a) (m : Rep u b)
    (bill : Rep (fun j : (Return × Return) × X => encode (code j.1) (u j.2))
      (fun j => g j.2 j.1.1 j.1.2))
    (smallL : ∀ x, proof (a x).1 < (n x).rank)
    (smallR : ∀ x, proof (b x).1 < (n x).rank)
    (paid : ∀ x, Double (n x) (a x) (b x) (g x)) :
    Task u (fun x => lower (n x)) (fun x => (n x).output) := by
  let T := {p : X × Occurrence × Occurrence //
    p.2.1.address = a p.1 ∧ p.2.2.address = b p.1}
  let i := fun z : T => z.val.1
  let y := fun z : T => z.val.2.1
  let z := fun t : T => t.val.2.2
  let left := record (n:=fun x => n (i x)) (y:=y) (l.via i (input _))
    (fun x => x.property.1) (fun x => smallL (i x))
  let right := record (n:=fun x => n (i x)) (y:=z) (m.via i (input _))
    (fun x => x.property.2) (fun x => smallR (i x))
  let job := left.thenBoth (c:=fun x => g (i x) (answer (y x)) (answer (z x))) right
    fun t v w => bill.via (fun x => ((answer (y x),answer (z x)),i x)) ((v.pair w).out.zip t)
  refine branch job.box ?_
  intro x
  obtain ⟨p,q,e,j,h⟩ := paid x
  rw [h]
  exact job.holds ⟨(x,p,q),e,j⟩

structure At (shape : A → Pf) where
  n : Occurrence
  args : A
  face : n.address.1 = shape args

variable {shape : A → Pf}

def At.word (x : At shape) := x.n.key
def At.plan (x : At shape) := x.n.output
def At.descend (x : At shape) := lower x.n
def At.scene (x : At shape) := frameAt x.n
def At.scenePR : Rep (At.word (shape:=shape)) At.scene :=
  Rules.scene.via At.n (input _)

def At.operand [Pack B] (j : Nat) (f : A → B)
    (read : ∀ x, inspectWord (proof (shape x)) j = code (f x)) :
    Rep (At.word (shape:=shape)) (fun x => f x.args) :=
  Rep.extract (inputWord.first.via At.n (input _)).out j _ (fun x => by
    change inspectWord (proof x.n.address.1) j = _
    rw [x.face]
    exact read x.args)

theorem At.lower (x : At shape) (p : A → Pf)
    (h : ∀ a, proof (p a) < proof (shape a)) :
    proof (p x.args) < x.n.rank := by
  unfold rank
  rw [x.face]
  exact h _

def same (s : Setting) (p : Pf) : Address := (p,s.1,s.2.1)

#print axioms unaryPrice
#print axioms binaryPrice
end Rules
end StockSponsor.Static
