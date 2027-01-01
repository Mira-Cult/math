import ArithmeticCalculusL2.TypedProof
import L2Logic.ACA0Theory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2.Named
open ArithmeticCalculusL2.Scoped L2Logic.L2
open PALogic.Spec.PA (Term)
variable {n r m s:Nat}

def putName {A:Type}(ρ:Nat→A)(x:Nat)(v:A):Nat→A:=fun y=>if y=x then v else ρ y
def numUp (ρ:Nat→N n)(x:Nat):Nat→N (n+1):=putName (fun y=>(ρ y).num) x (.atN 0)
def setUp (σ:Nat→Fin r)(X:Nat):Nat→Fin (r+1):=putName (fun Y=>(σ Y).succ) X 0
def number (ρ:Nat→N n):Term→N n
 | .var x=>ρ x | .zero=>.zero | .succ a=>.succ (number ρ a)
 | .add a b=>.add (number ρ a) (number ρ b)
 | .mul a b=>.mul (number ρ a) (number ρ b)
def less (a b:N n):F n r:=.exN (.eq (.add a.num (.succ (.atN 0))) b.num)
def formula : {n r:Nat}→(Nat→N n)→(Nat→Fin r)→Form→F n r
 | _,_,ρ,_,.eq a b=>.eq (number ρ a) (number ρ b)
 | _,_,ρ,_,.lt a b=>less (number ρ a) (number ρ b)
 | _,_,ρ,σ,.mem a X=>.bit (number ρ a) (σ X)
 | _,_,ρ,σ,.imp a b=>.imp (formula ρ σ a) (formula ρ σ b)
 | _,_,ρ,σ,.neg a=>.neg (formula ρ σ a)
 | _,_,ρ,σ,.all0 x a=>.allN (formula (numUp ρ x) σ a)
 | _,_,ρ,σ,.all1 X a=>.allR (formula ρ (setUp σ X) a)

theorem numberRun (ρ:Nat→N n)(t:Term)(h:Num n m):
 (number ρ t).run h=number (fun y=>(ρ y).run h) t:=by
 induction t <;> simp only [number,N.run, *]

theorem lessRun (a b:N n)(h:Num n m)(f:Sets r s):
 (less (r:=r) a b).run h f=less (a.run h) (b.run h):=by
 simp only [less,F.run,N.run,N.slip,upZero]

theorem numUpRun (ρ:Nat→N n)(x:Nat)(h:Num n m):
 (fun y=>(numUp ρ x y).run (up h))=numUp (fun y=>(ρ y).run h) x:=by
 funext y;unfold numUp putName;split
 · rfl
 · exact N.slip _ _

theorem setUpRun (σ:Nat→Fin r)(X:Nat)(f:Sets r s):
 (fun Y=>liftS f (setUp σ X Y))=setUp (fun Y=>f (σ Y)) X:=by
 funext Y;unfold setUp putName;split <;> rfl

theorem formulaRun (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(h:Num n m)(f:Sets r s):
 (formula ρ σ p).run h f=formula (fun y=>(ρ y).run h) (fun Y=>f (σ Y)) p:=by
 induction p generalizing n r m s with
 | eq a b=>simp only [formula,F.run,numberRun]
 | lt a b=>simp only [formula,lessRun,numberRun]
 | mem a X=>simp only [formula,F.run,numberRun]
 | imp a b ih jh=>simp only [formula,F.run,ih,jh]
 | neg a ih=>simp only [formula,F.run,ih]
 | all0 x a ih=>simp only [formula,F.run,ih,numUpRun]
 | all1 X a ih=>simp only [formula,F.run,ih,setUpRun]

theorem together {A B C:Type}(f:A→B→C){a b:A}{c d:B}(h:a=b)(k:c=d):f a c=f b d:=by rw [h,k]
theorem numberCong (t:Term){ρ τ:Nat→N n}(h:∀ x∈t.vars,ρ x=τ x):
 number ρ t=number τ t:=by
 induction t with
 | var x=>exact h x (by simp [Term.vars])
 | zero=>rfl
 | succ t ih=>exact congrArg N.succ (ih h)
 | add t u ih jh=>exact together N.add (ih (fun x hx=>h x (List.mem_append_left _ hx))) (jh (fun x hx=>h x (List.mem_append_right _ hx)))
 | mul t u ih jh=>exact together N.mul (ih (fun x hx=>h x (List.mem_append_left _ hx))) (jh (fun x hx=>h x (List.mem_append_right _ hx)))

theorem formulaCong (p:Form){ρ τ:Nat→N n}{σ υ:Nat→Fin r}
 (h:∀ x∈p.freeNumVars,ρ x=τ x)(k:∀ X∈p.freeSetVars,σ X=υ X):
 formula ρ σ p=formula τ υ p:=by
 induction p generalizing n r with
 | eq a b | lt a b=>
   have e:=numberCong a (fun x hx=>h x (List.mem_append_left _ hx))
   have f:=numberCong b (fun x hx=>h x (List.mem_append_right _ hx))
   simp only [formula,e,f]
 | mem a X=>simp only [formula,numberCong a h,k X (by simp [Form.freeSetVars])]
 | imp a b ih jh=>
   rw [formula,formula,ih (fun x hx=>h x (List.mem_append_left _ hx)) (fun X hx=>k X (List.mem_append_left _ hx)),jh (fun x hx=>h x (List.mem_append_right _ hx)) (fun X hx=>k X (List.mem_append_right _ hx))]
 | neg a ih=>exact congrArg F.neg (ih h k)
 | all0 x a ih=>
   apply congrArg F.allN
   apply ih _ k
   intro y hy;unfold numUp putName
   split
   · rfl
   · dsimp only; rw [h y (by simp [Form.freeNumVars,hy, *])]
 | all1 X a ih=>
   apply congrArg F.allR
   apply ih h
   intro Y hy;unfold setUp putName
   split
   · rfl
   · dsimp only; rw [k Y (by simp [Form.freeSetVars,hy, *])]

theorem putNumUp (ρ:Nat→N n)(x:Nat)(w:N n):
 (fun y=>(numUp ρ x y).run (put w))=putName ρ x w:=by
 funext y;unfold numUp putName;split
 · rfl
 · exact N.drop _ _
theorem putSetUp (σ:Nat→Fin r)(X:Nat)(w:Fin r):
 (fun Y=>useSet w (setUp σ X Y))=putName σ X w:=by
 funext Y;unfold setUp putName;split <;> rfl

theorem subBodyN (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(x:Nat)(w:N n):
 (formula (numUp ρ x) σ p).sub w=formula (putName ρ x w) σ p:=by
 rw [F.sub,formulaRun,putNumUp];rfl
theorem subBodyR (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(X:Nat)(w:Fin r):
 (formula ρ (setUp σ X) p).sel w=formula ρ (putName σ X w) p:=by
 rw [F.sel,formulaRun,putSetUp]
 congr
 funext y;exact N.ident _

theorem numberSub (p t:Term)(ρ:Nat→N n)(x:Nat):
 number ρ (p.subst x t)=number (putName ρ x (number ρ t)) p:=by
 induction p with
 | var y=>by_cases e:y=x <;> simp [Term.subst,number,putName,e]
 | zero=>rfl
 | succ p ih=>simp only [Term.subst,number,ih]
 | add p q ih jh | mul p q ih jh=>simp only [Term.subst,number,ih,jh]

theorem numberUpFresh (ρ:Nat→N n)(t:Term)(x:Nat)(h:x∉t.vars):
 number (numUp ρ x) t=(number ρ t).num:=by
 rw [N.num,numberRun]
 apply numberCong _ _
 intro y hy
 have e:y≠x:=fun e=>h (e ▸ hy)
 simp [numUp,putName,e]

theorem numUpShadow (ρ:Nat→N n)(x:Nat)(v:N n):
 numUp (putName ρ x v) x=numUp ρ x:=by
 funext y;by_cases e:y=x <;> simp [numUp,putName,e]

theorem numUpCommute (ρ:Nat→N n)(x y:Nat)(v:N n)(h:y≠x):
 numUp (putName ρ x v) y=putName (numUp ρ y) x v.num:=by
 funext z
 by_cases e:z=x
 · subst z; simp [numUp,putName,Ne.symm h]
 · by_cases f:z=y <;> simp [numUp,putName,e,f,h]

theorem formulaSubN (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(x:Nat)(t:Term)(hs:SafeSubst0 x t p):
 formula ρ σ (p.subst0 x t)=formula (putName ρ x (number ρ t)) σ p:=by
 induction p generalizing n r with
 | eq a b | lt a b=>simp only [Form.subst0,formula,numberSub]
 | mem a X=>simp only [Form.subst0,formula,numberSub]
 | imp a b ih jh=>simp only [Form.subst0,formula,ih _ _ hs.1,jh _ _ hs.2]
 | neg a ih=>exact congrArg F.neg (ih _ _ hs)
 | all0 y a ih=>
   by_cases e:y=x
   · subst y;simp only [Form.subst0,ite_true,formula,numUpShadow]
   · obtain ⟨ht,ha⟩:=hs.resolve_left e
     rw [Form.subst0,ite_eq_right e,formula,formula,ih _ _ ha,numberUpFresh _ _ _ ht,numUpCommute _ _ _ _ e]
 | all1 X a ih=>exact congrArg F.allR (ih _ _ hs)

theorem setUpShadow (σ:Nat→Fin r)(X:Nat)(v:Fin r):
 setUp (putName σ X v) X=setUp σ X:=by
 funext Y;by_cases e:Y=X <;> simp [setUp,putName,e]
theorem setUpCommute (σ:Nat→Fin r)(X Y:Nat)(v:Fin r)(h:Y≠X):
 setUp (putName σ X v) Y=putName (setUp σ Y) X v.succ:=by
 funext Z;by_cases e:Z=X
 · subst Z;simp [setUp,putName,Ne.symm h]
 · by_cases f:Z=Y <;> simp [setUp,putName,e,f,h]

theorem formulaSubR (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(X Y:Nat)(hs:SafeSubst1 X Y p):
 formula ρ σ (p.subst1 X Y)=formula ρ (putName σ X (σ Y)) p:=by
 induction p generalizing n r with
 | eq a b | lt a b=>rfl
 | mem a Z=>by_cases e:Z=X <;> simp [Form.subst1,formula,putName,e]
 | imp a b ih jh=>simp only [Form.subst1,formula,ih _ _ hs.1,jh _ _ hs.2]
 | neg a ih=>exact congrArg F.neg (ih _ _ hs)
 | all0 x a ih=>exact congrArg F.allN (ih _ _ hs)
 | all1 Z a ih=>
   by_cases e:Z=X
   · subst Z;simp only [Form.subst1,ite_true,formula,setUpShadow]
   · obtain ⟨hy,ha⟩:=hs.resolve_left e
     rw [Form.subst1,ite_eq_right e,formula,formula,ih _ _ ha,setUpCommute _ _ _ _ e]
     have q:setUp σ Z Y=(σ Y).succ:=by simp [setUp,putName,Ne.symm hy]
     rw [q]

theorem formulaArith (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(h:IsArith p):
 (formula ρ σ p).flat:=by
 induction p generalizing n r with
 | eq a b | lt a b | mem a X=>rfl
 | imp a b ih jh=>exact Bool.and_eq_true_iff.mpr ⟨ih _ _ h.1,jh _ _ h.2⟩
 | neg a ih=>exact ih _ _ h
 | all0 x a ih=>exact ih _ _ h
 | all1 X a ih=>contradiction
#print axioms formulaRun
#print axioms formulaSubN
#print axioms formulaSubR
#print axioms formulaArith
end ArithmeticCalculusL2.Named
