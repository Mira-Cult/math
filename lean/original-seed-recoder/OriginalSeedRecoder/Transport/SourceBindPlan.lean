import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceBindJoin
import OriginalSeedRecoder.Transport.ReviewCanonForm
import OriginalSeedRecoder.Transport.SourcePermit
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)

open Quantifier
open View (enter hNeg hQuant hWk wkNeg wkQuant)
variable {s i j k t e f g a v d n z m x y b r l D : M}
open View (qH vNeg hArr wkArr)
open Checker (wfM pushM)
variable {c X Y w u p q : M}

open BinderBox
variable {u' : M}

def nBound (t z n : M) := newNN t (S (width (ports z))) n
def allChild (b z t a : M) := bindZone (grow z (origin b z (bin 7 t a))) t
def allInput (b z t a : M) :=
  let b' := underB b t
  let z' := allChild b z t a
  Binder.inputPack t (width (ports z)) (offset b' a) (origin b' z' a) (ports (sink b' z' a))
def allCert (b z t a w y : M) := allJoin t (origin b z (bin 7 t a)) w y
def exBound (b z t a : M) := bindZone (grow z (existential b z t a)) t
def exChild (b z t a : M) :=
  let z' := exBound b z t a
  grow z' (origin (underB b t) z' a)
def exInput (b z t a : M) :=
  fetchAt (ports (sink (underB b t) (exChild b z t a) a)) (width (ports (exBound b z t a)))
def exCert (b z t a w y : M) :=
  let b' := underB b t
  let z' := exBound b z t a
  exJoin t (ports z) (existential b z t a) (origin b' z' a) (target b' z' a) w y

declare_model_quote qZNBound for nBound [a, b, c]

declare_model_quote qZAllChild for allChild [a, b, c, d] unfolding [allChild, bin]

declare_model_quote qZAllInput for allInput [a, b, c, d]

declare_model_quote qZAllCert for allCert [a, b, c, d, e, f] unfolding [allCert, bin]

declare_model_quote qZExBound for exBound [a, b, c, d]

declare_model_quote qZExChild for exChild [a, b, c, d]

declare_model_quote qZExInput for exInput [a, b, c, d]

declare_model_quote qZExCert for exCert [a, b, c, d, e, f]

namespace BinderBox

theorem principalDepth (h : lit 7 ≤ₚ u) (t a : M) :
    depth a ≤ₚ depth (pairN u (pairN t a)) := by
  rw [View.depthQuant h,fstPair,sndPair,View.binderH]
  by_cases l : u = lit 7
  · rw [eqvHit _ _ l];exact qLe ..
  rw [eqvMiss _ _ l]
  exact leTrans (leStep _) (leTrans (qLe ..) (leStep _))

theorem canonicalChild (h : lit 7 ≤ₚ u)
    (n : Checker.normF (pairN u (pairN t a)) = pairN u (pairN t a)) : Checker.normF a = a := by
  obtain ⟨i,w,rfl⟩ := Checker.formTag _ _ n
  have l : lit i = (lit 7 : M) ∨ lit i = (lit 8 : M) := by
    rcases ltOrEq h with hi|hi
    · have h8 : lit 8 ≤ₚ (lit i : M) := hi
      rcases ltOrEq (leLiteral (M:=M) w) with u|u
      · exact (ltNe (show lit i <ₚ (lit i : M) from leTrans u h8) rfl).elim
      exact .inr u
    exact .inl hi.symm
  rcases l with e|e
  all_goals
    rw [e] at n
    simpa only [Checker.formShape (show 7 ≤ 8 by decide),Checker.formShape (show 8 ≤ 8 by decide),
      Checker.FormData,pairEq,fstPair,sndPair,true_and] using n

theorem underGuard (h : lit 7 ≤ₚ u)
    (q : Enforce v d c n f r b z (pairN u (pairN t a))) (l : Good X) :
    Enforce v d (pushM c t) (nBound t z n) f r (underB b t) (bindZone (grow z X) t) a := by
  obtain ⟨cx,bv,bm,depth,wf,norm,ok,_,nums,lr,rl⟩ := q
  obtain ⟨allowed,wa⟩ := (Checker.wfQuant h ..).mp wf
  have e := lr.next (wk X)
  have j := rl.next (wk X)
  unfold opposed at j
  rw [relationWk] at e j
  have p := (nums.step (wk X)).enterB cx t allowed
  rw [widthCons,weakLength] at p
  simp only [Enforce,opposed,underB,A,I,J,K,order,bindZone,zone,
    ports,ghost,scope,grow,fstPair,sndPair]
  exact ⟨Checker.ctxOK cx _,bv,bm,leTrans (leAddRight (principalDepth h ..) _) depth,
    wa,canonicalChild h norm,(ok.next l.weaker).enterB _,View.normalEnter ..,p,acrossEq e,acrossEq j⟩

theorem growGuard (q : Enforce v d c n f r b z a) (l : Good X) :
    Enforce v d c n f r b (grow z X) a := by
  obtain ⟨cx,bv,bm,dep,wf,norm,ok,_,nums,lr,rl⟩ := q
  have e := lr.next (wk X)
  have j := rl.next (wk X)
  unfold opposed at j
  rw [relationWk] at e j
  simp only [Enforce,opposed,scopeGrow,portsGrow,ghostGrow]
  exact ⟨cx,bv,bm,dep,wf,norm,ok.next l.weaker,View.normalScope ..,nums.step _,e,j⟩

theorem upOrd (b t : M) : A (underB b t) = A b := by rw [underB,order,A,fstPair,A]
theorem upIndex (b t : M) : I (underB b t) = underM (S (A b)) (I b) t := by
  rw [underB,order,I,sndPair,fstPair,I]
theorem upJ (b t : M) : J (underB b t) = underM (S (A b)) (J b) t := by
  rw [underB,order,J,sndPair,sndPair,fstPair,J]
theorem upK (b t : M) : K (underB b t) = underM (S (A b)) (K b) t := by
  rw [underB,order,K,sndPair,sndPair,sndPair,K]
theorem bindCols (z t : M) : scope (bindZone z t) = View.enter (scope z) t := by
  rw [bindZone,zone,scope,fstPair,scope]
theorem bindDepth (z t : M) : ghost (bindZone z t) = ghostB t (ghost z) := by
  rw [bindZone,zone,ghost,sndPair,fstPair,ghost]
theorem bindPorts (z t : M) : ports (bindZone z t) = ctxB t (ports z) := by
  rw [bindZone,zone,ports,sndPair,sndPair,ports]

theorem allOrigin (b z t a : M) :
    wk (origin b z (bin 7 t a)) = quant t (origin (underB b t) (allChild b z t a) a) := by
  rw [origin,sideWk,sideAll,origin,upOrd,upIndex,upJ,allChild,bindCols,scopeGrow]
theorem allTarget (b z t a : M) :
    wk (target b z (bin 7 t a)) = quant t (target (underB b t) (allChild b z t a) a) := by
  rw [target,sideWk,sideAll,target,upOrd,upIndex,upK,allChild,bindCols,scopeGrow]
theorem exOrigin (b z t a : M) :
    wk (exBox (scope z) (A b) (I b) (J b) t a) =
      quant t (View.neg (origin (underB b t) (exBound b z t a) a)) := by
  rw [exBoxWk,exBox,origin,upOrd,upIndex,upJ,exBound,bindCols,scopeGrow]
theorem exTarget (b z t a : M) :
    wk (existential b z t a) =
      quant t (View.neg (target (underB b t) (exBound b z t a) a)) := by
  rw [existential,exBoxWk,exBox,target,upOrd,upIndex,upK,exBound,bindCols,scopeGrow]

theorem freshVar (g x : M) : Var (PA.plus g x) (width g) (wk x) := by
  have h := Var.here (weak g) (wk x)
  rw [weakLength] at h
  exact h

theorem allWidth (b z t a : M) : width (ports (allChild b z t a)) = newLN t (S (width (ports z))) := by
  rw [allChild,bindPorts,ctxBWidth,widthGrow]
theorem exWidth (b z t a : M) : width (ports (exBound b z t a)) = newLN t (S (width (ports z))) := by
  rw [exBound,bindPorts,ctxBWidth,widthGrow]

theorem allSlot (b z t a : M) : Var (PA.plus (ports z) (origin b z (bin 7 t a))) (width (ports z))
    (quant t (origin (underB b t) (allChild b z t a) a)) := by
  rw [←allOrigin];exact freshVar ..

theorem exSlot (b z t a : M) : Var (ports (exChild b z t a)) (width (ports (exBound b z t a)))
    (origin (underB b t) (exChild b z t a) a) := by
  rw [exChild]
  change Var (ports (grow _ _)) _ (origin _ (grow _ _) _)
  rw [portsGrow,originGrow]
  exact freshVar ..

theorem threeToOne {x d : M} (k : x ⊕ₚ lit 3 ≤ₚ d) : S x ≤ₚ d := by
  have a := leTrans (leAddLeft x (leLiteral (show 1 ≤ 3 by decide))) k
  rw [show (lit 1:M) = S Z from rfl,addS,addZ] at a
  exact a

#print axioms underGuard
#print axioms allSlot
#print axioms exSlot
end BinderBox
end Relay
end Aperture.PRA.Finite.Expr.Plain
