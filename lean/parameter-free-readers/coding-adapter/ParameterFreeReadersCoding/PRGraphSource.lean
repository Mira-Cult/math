import ParameterFreeReaders.BuchholzIDEquality
import ArithmeticCoding.ProgramDecode

namespace ParameterFreeReaders.Buchholz.ID.PRSource
open Aperture.Bridge Aperture.Batch Aperture.Graded.PrimitiveDescent.Index

/-- Literal graph predicate symbol for every finite coded PR expression.
The arity is included, so programs of different arities cannot be
mistaken for one another. Output is the first argument. -/
def graphSymbol {n : Nat} (p : PR n) : Nat := 2*(encode n (serialFast p)+1)

def graphTruth (s : Nat) (args : List Nat) : Bool :=
  match args with
  | [] => false
  | y::xs =>
    let pair := decode (s/2-1)
    if pair.1=xs.length then
      match decodePR xs.length pair.2 with
      | none => false
      | some p => decide (y=p.eval (fun i=>xs[i.val]?.getD 0))
    else false

theorem graphTruthExact {n : Nat} (p : PR n) (y : Nat) (xs : List Nat) (hn : xs.length=n) :
    graphTruth (graphSymbol p) (y::xs)=true ↔ y=p.eval (fun i=>xs[i.val]?.getD 0) := by
  subst n
  have h : graphSymbol p / 2 - 1 = encode xs.length (serialFast p) := by
    unfold graphSymbol
    omega
  simp [graphTruth,h,decoded,serialFast_eq,decode_serial]

def GraphParity (truth : Nat → List Nat → Bool) : Prop :=
  ∀ {n} (p : PR n) (y : Nat) (xs : List Nat),xs.length=n →
    (truth (graphSymbol p) (y::xs)=true ↔ y=p.eval (fun i=>xs[i.val]?.getD 0))

theorem graphTruthParity : GraphParity graphTruth := fun {_n} p y xs h=>graphTruthExact p y xs h

def graphAtom {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm) : Formula :=
  .arith (graphSymbol p) (y::xs) true

def graphBody {n : Nat} (p : PR n) (xs : List NTerm) : Formula :=
  graphAtom p (xs.map (NTerm.rename Nat.succ)) (.var 0)

def total {n : Nat} (p : PR n) (xs : List NTerm) : Formula :=
  .ex (graphBody p xs)

theorem NTerm.shiftAt (t u : NTerm) : (t.rename Nat.succ).subst (argSub u)=t := by
  cases t <;> rfl

theorem graphAt {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm) :
    (graphBody p xs).at y=graphAtom p xs y := by
  simp only [graphBody,graphAtom,Formula.at,Formula.subst,List.map_cons,List.map_map,argSub,NTerm.subst,
    Function.comp_def]
  congr 1
  simp only [List.cons.injEq,true_and]
  calc
    xs.map (fun t=>(t.rename Nat.succ).subst (argSub y))=xs.map id := by
      apply List.map_congr_left
      intro t ht
      exact NTerm.shiftAt t y
    _=xs := List.map_id _

theorem NTerm.renameAdd (t : NTerm) (a b : Nat) :
    (t.rename (fun n=>n+a)).rename (fun n=>n+b)=t.rename (fun n=>n+(a+b)) := by
  cases t <;> simp [NTerm.rename,Nat.add_assoc]

theorem graphRename {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm) (r : Nat → Nat) :
    (graphAtom p xs y).rename r=graphAtom p (xs.map (NTerm.rename r)) (y.rename r) := rfl

theorem totalRename {n : Nat} (p : PR n) (xs : List NTerm) (r : Nat → Nat) :
    (total p xs).rename r=total p (xs.map (NTerm.rename r)) := by
  simp only [total,Formula.rename,graphBody,graphRename,List.map_map,Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro t ht
  cases t <;> rfl

theorem totalSubst {n : Nat} (p : PR n) (xs : List NTerm) (f : Nat → NTerm) :
    (total p xs).subst f=total p (xs.map (NTerm.subst f)) := by
  simp only [total,Formula.subst,graphBody,graphAtom,List.map_cons,List.map_map,Function.comp_def]
  congr 2
  change NTerm.var 0 :: _ = NTerm.var 0 :: _
  simp only [List.cons.injEq,true_and]
  apply List.map_congr_left
  intro t ht
  rw [NTerm.rename_subst,NTerm.subst_rename]
  rfl

/-- Introduce a graph's existential output using an actual numerical
term witness. -/
def introGraph {B truth n} (p : PR n) (xs : List NTerm) (y : NTerm) (Γ : Sequent)
    (h : StandardProof B truth (graphAtom p xs y::Γ)) :
    StandardProof B truth (total p xs::Γ) :=
  .ex Γ (graphBody p xs) y (by rw [graphAt]; exact h)

/-- Eliminate a total graph existential by an ordinary quantified cut.
The continuation sees a bound numerical witness, not a chosen host
value. This is the reusable source-level Skolem-witness operation. -/
def bindGraph {B truth n} (p : PR n) (xs : List NTerm) (Γ : Sequent)
    (h : StandardProof B truth (total p xs::Γ))
    (k : StandardProof B truth ((graphAtom p (xs.map (NTerm.rename Nat.succ)) (.var 0)).neg::
      Γ.map (Formula.rename Nat.succ))) :
    StandardProof B truth Γ :=
  .cut Γ (total p xs) h (.all Γ (graphBody p xs).neg k)

def bindGraphClosed {B truth n} (p : PR n) (xs : List NTerm) (Γ : Sequent)
    (h : StandardProof B truth [total p xs])
    (k : StandardProof B truth ((graphAtom p (xs.map (NTerm.rename Nat.succ)) (.var 0)).neg::
      Γ.map (Formula.rename Nat.succ))) :
    StandardProof B truth Γ :=
  bindGraph p xs Γ (h.weaken (fun _a ha=>List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha)))) k

theorem evalMapLength (env : Nat → Nat) (xs : List NTerm) : (xs.map (NTerm.eval env)).length=xs.length := List.length_map _

theorem evalNth (env : Nat → Nat) (xs : List NTerm) {i : Nat} (h : i<xs.length) :
    (xs.map (NTerm.eval env))[i]?.getD 0=xs[i].eval env := by
  rw [List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

/-- The graph axioms are finite universally true numerical clauses.
No quantifier truth is admitted as a proof leaf. -/
def graphAxiom {B : Bank} {truth : Nat → List Nat → Bool} {n : Nat}
    (parity : GraphParity truth) (p : PR n) (xs : List NTerm) (hxs : xs.length=n) (y : NTerm)
    (he : ∀ env,y.eval env=p.eval (fun i=>(xs.map (NTerm.eval env))[i.val]?.getD 0)) :
    StandardProof B truth [graphAtom p xs y] :=
  .arithmetic _ _ true (fun env=>(parity p _ _ (by simpa using hxs)).mpr (he env))

def zeroTotal {B truth n} (parity : GraphParity truth) (xs : List NTerm) (hxs : xs.length=n) :
    StandardProof B truth [total (.zero : PR n) xs] :=
  introGraph .zero xs (.num 0) [] (graphAxiom parity .zero xs hxs (.num 0) (fun _=>rfl))

def succTotal {B truth} (parity : GraphParity truth) (xs : List NTerm) (hxs : xs.length=1) :
    StandardProof B truth [total PR.succ xs] :=
  let x := xs[0]?.getD (NTerm.num 0)
  introGraph .succ xs (x.succ) [] (graphAxiom parity .succ xs hxs x.succ (by
    intro env
    have hh : 0<xs.length := by omega
    simp only [x,PR.eval,NTerm.succ]
    change ((xs[0]?.getD (NTerm.num 0)).add 1).eval env = (xs.map (NTerm.eval env))[0]?.getD 0+1
    rw [List.getElem?_eq_getElem hh,Option.getD_some,evalNth env xs hh,NTerm.eval_add]))

def projTotal {B truth n} (parity : GraphParity truth) (i : Fin n) (xs : List NTerm) (hxs : xs.length=n) :
    StandardProof B truth [total (.proj i) xs] :=
  let h : i.val<xs.length := by omega
  introGraph (.proj i) xs xs[i.val] [] (graphAxiom parity (.proj i) xs hxs xs[i.val] (by
    intro env
    exact (evalNth env xs h).symm))

#print axioms graphTruthExact
#print axioms bindGraph
#print axioms zeroTotal
#print axioms succTotal
#print axioms projTotal

end ParameterFreeReaders.Buchholz.ID.PRSource
