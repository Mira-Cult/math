import FiniteOrderAnalysis.Internal.ApertureDiagramPivot

/-! The mixed parameter calculus includes the literal PR language,
and its number tests are eligible for actual source induction. -/
namespace Aperture.Names.Mixed
open Bridge Formula Z3Source Z3Source.Diagram
variable {k m n : Nat} {M : Henkin k} {Y : Type} {a : Y → Assign.Map}

def raise (q : Assign.Map) : Nat → Assign.Map
  | 0 => q
  | j+1 => Assign.up (raise q j) .nat

theorem fmVec (q : Assign.Map) (m : Nat) (a : Fm) :
    Assign.fm q (exVec m a) = exVec m (Assign.fm (raise q m) a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m h => rw [exVec,h,exVec]; rfl

theorem fmCon (q : Assign.Map) (m : Nat) (f : Fin m → Fm) :
    Assign.fm q (conjunction m f) = conjunction m (fun j => Assign.fm q (f j)) := by
  induction m with
  | zero => rfl
  | succ m h => rw [conjunction,conjunction,←h]; rfl

theorem numRise (q : Assign.Map) (m : Nat) (t : NumTm) :
    Assign.num (raise q m).nv (shift m t) = shift m (Assign.num q.nv t) := by
  induction m with
  | zero => rfl
  | succ m h =>
    rw [raise,shift,shift]
    change Assign.num (Assign.raised _) _ = _
    rw [Assign.num_shift,h]

theorem raisedVar (q : Assign.Map) (m : Nat) (i : Fin m) :
    Assign.num (raise q m).nv (.var i) = .var i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m h =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change ((raise q m).nv j).lift 0 = _
      have e : (raise q m).nv j = .var j := h j
      rw [e]; simp [NumTm.lift]

theorem numMap (v : Nat → NumTm) (t : NumTm) (w : Terms n) :
    (fun i => Assign.num v (terms t w i)) =
      terms (Assign.num v t) (fun j => Assign.num v (w j)) := by
  funext i; cases i using Fin.cases <;> rfl

theorem fmRep (q : Assign.Map) (p : PR n) (xs : Terms n) (y : NumTm) :
    Assign.fm q (represent p xs y) =
    represent p (fun i => Assign.num q.nv (xs i)) (Assign.num q.nv y) := by
  induction p generalizing q y with
  | zero | succ | proj => rfl
  | comp p ps a b => simp only [represent,fmVec,Assign.fm,fmCon,a,b,numRise,raisedVar]
  | recN b f a l =>
    have w (t : NumTm) :
        Assign.num (Assign.up (Assign.up q .real) .nat).nv (shift 1 t) =
          shift 1 (Assign.num q.nv t) := numRise (Assign.up q .real) 1 t
    have z (t : NumTm) :
        Assign.num (Assign.up (Assign.up (Assign.up (Assign.up q .real) .nat) .nat) .nat).nv
          (shift 3 t) = shift 3 (Assign.num q.nv t) := numRise (Assign.up q .real) 3 t
    simp only [represent,Assign.fm,a,l,numMap,w,z]
    rfl

theorem Form.graph (M : Henkin k) (g : 2 ≤ k) (p : PR n)
    {xs : Y → Terms n} {v : Y → NumTm}
    (d : ∀ i, Atom a .nat (fun y => xs y i)) (e : Atom a .nat v) :
    Form M a (fun y => Graph M p (xs y) (v y)) := by
  obtain ⟨u,f⟩ := e.extract
  let z : Terms n := fun i => Classical.choose (d i).extract
  have h (i) (y) : Assign.num (a y).nv (z i) = xs y i := Classical.choose_spec (d i).extract y
  refine ⟨_,graphShape g p z u,fun y => ?_⟩
  rw [fmRep,f]
  simp only [h,Graph]

theorem Test.natural {P : NumTm → Prop} (d : Test M .nat P) : Unary M P := by
  obtain ⟨x,b,t⟩ := d.witness
  refine ⟨x,b,fun xs => ?_⟩
  rw [unfoldTerms xs,envOpen,env,Assign.up_embed,Ren.id_up,Assign.fm_embed,Ren.id_fm]
  exact t (xs 0)

theorem Test.induct {P : NumTm → Prop} (g : 2 ≤ k) (d : Test M .nat P)
    (b : P .zero) (s : ∀ i, P i → P i.succ) : ∀ i, P i :=
  inductionOnTerms g d.natural b s

end Aperture.Names.Mixed

