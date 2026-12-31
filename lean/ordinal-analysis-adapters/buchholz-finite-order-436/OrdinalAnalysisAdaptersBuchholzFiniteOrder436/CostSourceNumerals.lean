import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostFundamental
set_option autoImplicit false
namespace Aperture.PRA
open Aperture.Bridge
variable {M : Type} [Ops M] [Model M]

theorem evalLit {n : Nat} (p : PR n) (xs : Fin n→Nat) :
    eval p (fun i=>(lit (xs i) : M)) = lit (p.eval xs) := by
  induction p with
  | zero=>exact Equations.zero _
  | succ=>
    change eval .succ _=S (lit (xs 0))
    unfold S at1
    congr 1
    funext i;cases i using Fin.cases with | zero=>rfl | succ i=>exact Fin.elim0 i
  | proj i=>exact Equations.proj i _
  | comp f args ihf ihs=>
    rw [Equations.comp]
    calc
      _=eval f (fun i=>lit ((args i).eval xs)) := congrArg (eval f) (funext (fun i=>ihs i xs))
      _= _ := ihf _
  | @recN n b r ib ir=>
    let tail := fun i : Fin n=>xs i.succ
    have hxs : xs=cons (xs 0) tail := by
      funext i;cases i using Fin.cases <;> rfl
    have eq (k : Nat) (ys : Fin n→Nat) :
        eval (.recN b r) (fun i=>lit ((cons k ys) i)) = (lit ((PR.recN b r).eval (cons k ys)) : M) := by
      induction k with
      | zero=>
        change eval (.recN b r) (fun i=>lit ((cons 0 ys) i)) = _
        have e : (fun i=>lit ((cons 0 ys) i))=push (Z:M) (fun i=>lit (ys i)) := by
          funext i;cases i using Fin.cases <;> rfl
        rw [e,Equations.recZ]
        exact ib ys
      | succ k ih=>
        have e : (fun i=>lit ((cons (k+1) ys) i))=push (S (lit k):M) (fun i=>lit (ys i)) := by
          funext i;cases i using Fin.cases <;> rfl
        rw [e,Equations.recS]
        have e' : push (lit k : M) (fun i=>lit (ys i))=(fun i=>lit ((cons k ys) i)) := by
          funext i;cases i using Fin.cases <;> rfl
        rw [e',ih]
        let z := (PR.recN b r).eval (cons k ys)
        have e'' : push (lit z:M) (fun i=>lit ((cons k ys) i))=(fun i=>lit ((cons z (cons k ys)) i)) := by
          funext i;cases i using Fin.cases <;> rfl
        rw [e'']
        exact ir _
    rw [hxs]
    exact eq _ _
end Aperture.PRA

namespace FiniteTrace.LazyNumeric
open Aperture.PRA Aperture.Bridge
variable {M : Type} [Ops M] [Model M]

theorem nodeLit (t : Nat) (xs : List Nat) :
    nodeM t (xs.map (lit (M:=M)))=lit (node t xs) := by
  let p : List (PR 0) := xs.map numPR
  have a := mkPRE t p (Fin.elim0 : Fin 0→M)
  have b := mkPRRun t p Fin.elim0
  have c := evalLit (M:=M) (mkPR t p) Fin.elim0
  have ec : (fun i : Fin 0=>lit (Fin.elim0 i))=(Fin.elim0 : Fin 0→M) := by
    funext i;exact Fin.elim0 i
  rw [ec,a,b] at c
  simpa [p,List.map_map,Function.comp_def,numPRRun,numPRE] using c

theorem exprLit (B : Aperture.Names.Mixed.Numerics.Base) (e : Aperture.Pure.S) :
    FiniteOrderAnalysis.HenkinCostAccessibility.exprM (B:=B) e =
      lit (exprCode (StructuralMajorant.emit e)) := by
  induction e with
  | var i=>exact nodeLit 0 [i]
  | lam b ih=>change nodeM 1 [_]=lit (node 1 [_]);rw [ih];exact nodeLit 1 [_]
  | app f x hf hx=>change nodeM 2 [_,_]=lit (node 2 [_,_]);rw [hf,hx];exact nodeLit 2 [_,_]
  | draw=>exact nodeLit 3 []

theorem widthLit (e : StructuralMajorant.Expr) :
    widthM (lit (exprCode e) : M)=lit (StructuralMajorant.width e) := by
  have h:=evalLit (M:=M) widthPR (Aperture.Bridge.cons (exprCode e) Fin.elim0)
  have e' : (fun i=>lit (Aperture.Bridge.cons (exprCode e) Fin.elim0 i))=push (lit (exprCode e):M) Fin.elim0 := by
    funext i;cases i using Fin.cases with
    | zero=>rfl
    | succ i=>exact Fin.elim0 i
  rw [e',widthEval] at h
  exact h
end FiniteTrace.LazyNumeric

namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source.Diagram Aperture.Names.Mixed.Numerics Aperture.Tier Aperture.Tier.Native
open FiniteTrace.LazyNumeric
theorem typedWidth {g : Nat} {Γ : List Ty} {m : Aperture.Pure.S} {a : Ty} (d : CBV g Γ m a) :
    FiniteTrace.StructuralMajorant.width (FiniteTrace.StructuralMajorant.emit m)≤Γ.length := by
  induction d with
  | var h=>
    have hh := (List.getElem?_eq_some_iff.mp h).choose
    simp only [FiniteTrace.StructuralMajorant.emit,FiniteTrace.StructuralMajorant.width]
    omega
  | lam _ ih=>simp only [FiniteTrace.StructuralMajorant.emit,FiniteTrace.StructuralMajorant.width];simp at ih;omega
  | app _ _ ihf ihx=>exact Nat.max_le.mpr ⟨ihf,ihx⟩
  | draw=>simp [FiniteTrace.StructuralMajorant.emit,FiniteTrace.StructuralMajorant.width]
  | gen _ _ ih=>simpa using ih
  | spec _ _ _ ih=>exact ih

theorem closedCertificateGood (B : Base) (p : FiniteTrace.OperatorCertificate.Cert)
    {a : Ty} (hp : FiniteTrace.OperatorCertificate.infer 0 [] p=some a) :
    CostGood (B:=B) (rootCostM (Aperture.PRA.lit (exprCode (FiniteTrace.StructuralMajorant.emit (FiniteTrace.OperatorCertificate.source p))))) := by
  rw [←exprLit B]
  apply closedRootGood p hp
  obtain ⟨d⟩:=FiniteTrace.OperatorCertificate.sound p hp
  have hw:=Nat.eq_zero_of_le_zero (typedWidth d)
  rw [exprLit B,widthLit,hw]
  rfl
#print axioms closedCertificateGood
end FiniteOrderAnalysis.HenkinCostAccessibility
