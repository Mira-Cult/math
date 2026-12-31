import GradedClockArithmetic.ModelWords

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.Graded.ArrowFloor.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic Aperture.Bridge Aperture.Code
open Candidate L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def rootState : M:=S (lit Graded.Code.initial)
def finalState (d:Nat)(w:M):M:=finish (transition d) w rootState
def valid (d:Nat)(w:M):Prop:=finalState d w≠Z
def before (d:Nat)(y x:M):Prop:=at2 (program d) y x=O

theorem legalAt (d:Nat)(w:M):at1 (legalCode d) w=cond (finalState d w) Z O:=by
  unfold at1 legalCode
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  unfold at1 liveTest
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  change cond (G (run (advance (transition d)) w (pairN w (lit (Graded.Code.state Graded.start+1))))) _ _=_
  rfl

theorem validAt (d:Nat)(w:M):at1 (legalCode d) w≠Z↔valid d w:=by
  unfold valid
  rw [legalAt]
  by_cases h:finalState d w=Z
  · rw [h,condZ]
  · rw [condNZ h];exact ⟨fun _=>h,fun _=>Equations.nz _⟩

theorem comparatorAt (d:Nat)(y x:M):at2 (program d) y x=
    cond (at1 (legalCode d) y)
      (cond (at1 (legalCode d) x) (less y x O Z) O)
      (cond (at1 (legalCode d) x) Z (at2 compareWords y x)):=by
  unfold at2 program
  simp only [pra_eval,clock_model,Aperture.PRA.push,Fin.cases_zero]
  rfl
theorem beforeValid (d:Nat){y x:M}(hy:valid d y)(hx:valid d x):
    before d y x↔at2 compareWords y x=O:=by
  unfold before
  rw [comparatorAt,condNZ ((validAt d y).mpr hy),condNZ ((validAt d x).mpr hx)]
theorem beforeInvalid (d:Nat){y x:M}(hy:¬valid d y)(hx:¬valid d x):
    before d y x↔y<ₚ x:=by
  unfold before
  rw [comparatorAt,Classical.byContradiction (fun e=>hy ((validAt d y).mp e)),
    Classical.byContradiction (fun e=>hx ((validAt d x).mp e)),condZ,condZ,Arithmetic.numeric]
theorem invalidDown (d:Nat){y x:M}(hx:¬valid d x)(h:before d y x):¬valid d y:=by
  intro hy
  unfold before at h
  rw [comparatorAt,condNZ ((validAt d y).mpr hy),
    Classical.byContradiction (fun e=>hx ((validAt d x).mp e)),condZ] at h
  exact Equations.nz _ h.symm

theorem beforeCat {B:Nat→M→Prop}(I:FullInduction B)(w y x:M):
    at2 compareWords (cat w y) (cat w x)=at2 compareWords y x:=by
  let r:Relation 3:=eqF (two compareWords (prCat (.proj 0) (.proj 1)) (prCat (.proj 0) (.proj 2)))
    (two compareWords (.proj 1) (.proj 2))
  apply I.word r (args2 y x) ?_ ?_ ?_ w
  · intro a;simp only [r,eqModel,twoE,prCatE,Equations.proj];rfl
  · rw [catZero,catZero]
  · intro i w ih;rw [catPush I,catPush I,cancel,ih]

theorem finalCat {B:Nat→M→Prop}(I:FullInduction B)(d:Nat)(w u:M):
    finalState d (cat w u)=finish (transition d) u (finalState d w):=finishCat I _ _ _ _
theorem prefixValid {B:Nat→M→Prop}(I:FullInduction B)(d:Nat){w u:M}
    (h:valid d (cat w u)):valid d w:=by
  intro q
  unfold valid at h
  rw [finalCat I,q,finishFail] at h
  exact h rfl

def Cone (d:Nat)(w x:M):Prop:=valid d x ∧ ∃ u,cat w u=x
def Child (w i:M):M:=cat w (consN i Z)
def Defect (d:Nat)(P:M→Prop)(w:M):Prop:=
    (∃ x,Cone d w x∧P x) ∧ ∀ x,Cone d w x→P x→∃ y,Cone d w y∧P y∧before d y x
def WholeDefect (d:Nat)(P:M→Prop):Prop:=
    (∃ x,P x) ∧ ∀ x,P x→∃ y,P y∧before d y x
def Occupied (d:Nat)(P:M→Prop)(w i:M):Prop:=∃ t,valid d (cat w (consN i t))∧P (cat w (consN i t))

theorem childCone {B:Nat→M→Prop}(I:FullInduction B)(d:Nat)(w i x:M):
    Cone d (Child w i) x↔valid d x∧∃ t,cat w (consN i t)=x:=by
  unfold Cone Child
  apply and_congr_right
  intro _
  apply exists_congr fun t=>?_
  rw [catAssoc I,catPush I,catZero]

/-- Formula builders for the literal code relations. -/
def validF (d:Nat){n:Nat}(x:PR n):Relation n:=.neg (eqF (one (legalCode d) x) (constant 0))
def beforeF (d:Nat){n:Nat}(y x:PR n):Relation n:=.check (two (program d) y x)
def coneF (d:Nat){n:Nat}(w x:PR n):Relation n:=.and (validF d x)
  (.ex (eqF (prCat (liftPR w) (.proj 0)) (liftPR x)))
def occupiedF (d:Nat)(X:Nat){n:Nat}(w i:PR n):Relation n:=
  let x:=prCat (liftPR w) (prCons (liftPR i) (.proj 0))
  .ex (.and (validF d x) (.mem X x))
def invalidF (d:Nat)(X:Nat):Relation 1:=.and (.mem X (.proj 0)) (.neg (validF d (.proj 0)))
def defectF (d:Nat)(X:Nat){n:Nat}(w:PR n):Relation n:=
  .and (.ex (.and (coneF d (liftPR w) (.proj 0)) (.mem X (.proj 0))))
    (.all (.imp (.and (coneF d (liftPR w) (.proj 0)) (.mem X (.proj 0)))
      (.ex (.and (coneF d (liftPR (liftPR w)) (.proj 0))
        (.and (.mem X (.proj 0)) (beforeF d (.proj 0) (.proj 1)))))))

theorem validFExact (B:Nat→M→Prop)(d:Nat){n:Nat}(x:PR n)(xs:Fin n→M):
    modelHolds B (validF d x) xs↔valid d (eval x xs):=by
  unfold validF;rw [modelHolds,eqModel,oneE,constE];exact validAt _ _
theorem beforeFExact (B:Nat→M→Prop)(d:Nat){n:Nat}(y x:PR n)(xs:Fin n→M):
    modelHolds B (beforeF d y x) xs↔before d (eval y xs) (eval x xs):=by
  unfold beforeF before;rw [modelHolds,twoE]
set_option linter.unusedSimpArgs false in
theorem coneFExact (B:Nat→M→Prop)(d:Nat){n:Nat}(w x:PR n)(xs:Fin n→M):
    modelHolds B (coneF d w x) xs↔Cone d (eval w xs) (eval x xs):=by
  unfold coneF Cone
  simp only [modelAnd,modelEx,validFExact,eqModel,prCatE,liftPREval,Equations.proj,Fin.cases_zero]
set_option linter.unusedSimpArgs false in
theorem occupiedFExact (B:Nat→M→Prop)(d X:Nat){n:Nat}(w i:PR n)(xs:Fin n→M):
    modelHolds B (occupiedF d X w i) xs↔Occupied d (B X) (eval w xs) (eval i xs):=by
  unfold occupiedF Occupied
  simp only [modelEx,modelAnd,validFExact,modelHolds,prCatE,prConsE,liftPREval,Equations.proj,Fin.cases_zero]
set_option linter.unusedSimpArgs false in
theorem defectFExact (B:Nat→M→Prop)(d X:Nat){n:Nat}(w:PR n)(xs:Fin n→M):
    modelHolds B (defectF d X w) xs↔Defect d (B X) (eval w xs):=by
  unfold defectF Defect
  simp only [modelAnd,modelEx,coneFExact,modelHolds,beforeFExact,liftPREval,Equations.proj,Fin.cases_zero]
  constructor
  · intro h;exact ⟨h.1,fun x hx px=>h.2 x ⟨hx,px⟩⟩
  · intro h;exact ⟨h.1,fun x hx=>h.2 x hx.1 hx.2⟩

theorem rootDefect {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat)(h:WholeDefect d (B X)):
    Defect d (B X) Z:=by
  have validAll (x:M)(p:B X x):valid d x:=by
    by_cases e:valid d x
    · exact e
    · exfalso
      have en:∃ i,modelHolds B (invalidF d X) (Fin.cases i Fin.elim0):=by
        refine ⟨x,?_⟩
        rw [invalidF,modelAnd,modelHolds,Equations.proj,modelHolds,validFExact,Equations.proj]
        exact ⟨p,e⟩
      obtain ⟨a,ha,least⟩:=I.least (invalidF d X) Fin.elim0 en
      have exactAt (i:M):modelHolds B (invalidF d X) (Fin.cases i Fin.elim0)↔B X i∧¬valid d i:=by
        rw [invalidF,modelAnd,modelHolds,Equations.proj,modelHolds,validFExact,Equations.proj]
        rfl
      obtain ⟨pa,va⟩:=(exactAt a).mp ha
      obtain ⟨b,pb,hb⟩:=h.2 a pa
      have vb:=invalidDown d va hb
      exact least b ((beforeInvalid d vb va).mp hb) ((exactAt b).mpr ⟨pb,vb⟩)
  obtain ⟨x,px⟩:=h.1
  refine ⟨⟨x,⟨validAll x px,x,catZero _⟩,px⟩,?_⟩
  intro a _ pa
  obtain ⟨y,py,hy⟩:=h.2 a pa
  exact ⟨y,⟨validAll y py,y,catZero _⟩,py,hy⟩

theorem lowerDefect {B:Nat→M→Prop}(I:FullInduction B)(d X:Nat)(w:M)
    (h:Defect d (B X) w):∃ i,Defect d (B X) (Child w i):=by
  obtain ⟨a,⟨va,v,e⟩,pa⟩:=h.1
  obtain ⟨b,⟨vb,u,f⟩,pb,ab⟩:=h.2 a ⟨va,v,e⟩ pa
  have cmp:at2 compareWords u v=O:=by
    have q:at2 compareWords b a=O:=(beforeValid d vb va).mp ab
    rw [←e,←f,beforeCat I] at q;exact q
  have occ:∃ i,Occupied d (B X) w i:=by
    rcases splitWord u with k|⟨i,t,k⟩
    · rw [k] at cmp;exact (Arithmetic.afterNil _ cmp).elim
    · rw [k] at f;exact ⟨i,t,f.symm ▸ vb,f.symm ▸ pb⟩
  have exactAt (i:M):modelHolds B (occupiedF d X (.proj 1) (.proj 0)) (Fin.cases i (fun _ : Fin 1=>w))↔Occupied d (B X) w i:=by
    rw [occupiedFExact,Equations.proj,Equations.proj];rfl
  obtain ⟨i,hi,least⟩:=I.least (occupiedF d X (.proj 1) (.proj 0)) (fun _=>w)
    (by obtain ⟨j,hj⟩:=occ; exact ⟨j,(exactAt j).mpr hj⟩)
  obtain ⟨t,vt,pt⟩:=(exactAt i).mp hi
  refine ⟨i,⟨cat w (consN i t),(childCone I d w i _).mpr ⟨vt,t,rfl⟩,pt⟩,?_⟩
  intro x cx px
  obtain ⟨vx,s,sx⟩:=(childCone I d w i x).mp cx
  obtain ⟨y,⟨vy,z,zy⟩,py,yx⟩:=h.2 x ⟨vx,consN i s,sx⟩ px
  have q:at2 compareWords z (consN i s)=O:=by
    have p:at2 compareWords y x=O:=(beforeValid d vy vx).mp yx
    rw [←zy,←sx,beforeCat I] at p;exact p
  rcases splitWord z with e|⟨j,b,e⟩
  · rw [e] at q;exact (Arithmetic.afterNil _ q).elim
  · rw [e] at zy q
    rcases Arithmetic.offOrSame q with lt|⟨ej,_⟩
    · exact (least j lt ((exactAt j).mpr ⟨b,zy.symm ▸ vy,zy.symm ▸ py⟩)).elim
    · subst j;exact ⟨y,(childCone I d w i y).mpr ⟨vy,b,zy⟩,py,yx⟩

#print axioms beforeCat
#print axioms rootDefect
#print axioms lowerDefect
end Aperture.Graded.ArrowFloor.Model
