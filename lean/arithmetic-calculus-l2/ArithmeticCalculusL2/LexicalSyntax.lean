import ArithmeticCalculusL2.ACAStatement
import ArithmeticCalculusL2.Closed

set_option autoImplicit false
namespace ArithmeticCalculusL2.Named
open ArithmeticCalculusL2.Scoped Z3Source L2Logic.L2
variable {n r s : Nat}

/-- A lexical set-name map needs to be defined only on free names. This
includes genuinely closed formulas in a context with zero free sets. -/
abbrev REnv (p:Form)(r:Nat):= (X:Nat)→X∈p.freeSetVars→Fin r

def runder {p:Form}(X:Nat)(σ:REnv (.all1 X p) r):REnv p (r+1):=
  fun Y h=>if e:Y=X then 0 else (σ Y (by simp [Form.freeSetVars,h,e])).succ

def lexical : {n r : Nat}→(p:Form)→(Nat→N n)→REnv p r→F n r
 | _,_,.eq a b,ρ,_=>.eq (number ρ a) (number ρ b)
 | _,_,.lt a b,ρ,_=>less (number ρ a) (number ρ b)
 | _,_,.mem a X,ρ,σ=>.bit (number ρ a) (σ X (by simp [Form.freeSetVars]))
 | _,_,.imp a b,ρ,σ=>.imp (lexical a ρ (fun X h=>σ X (List.mem_append_left _ h)))
    (lexical b ρ (fun X h=>σ X (List.mem_append_right _ h)))
 | _,_,.neg a,ρ,σ=>.neg (lexical a ρ σ)
 | _,_,.all0 x a,ρ,σ=>.allN (lexical a (numUp ρ x) σ)
 | _,_,.all1 X a,ρ,σ=>.allR (lexical a ρ (runder X σ))

theorem partialRun (p:Form)(ρ:Nat→N n)(σ:REnv p r)(f:Sets r s):
   (lexical p ρ σ).run N.atN f=lexical p ρ (fun X h=>f (σ X h)):=by
 induction p generalizing n r s with
 | eq a b=>simp [lexical,F.run]
 | lt a b=>simp [lexical,less,F.run]
 | mem a X=>simp [lexical,F.run]
 | imp a b ih jh=>simp only [lexical,F.run]; rw [ih,jh]
 | neg a ih=>exact congrArg F.neg (ih ρ (show REnv a r from σ) f)
 | all0 x a ih=>
   simp only [lexical,F.run,upId]
   exact congrArg F.allN (ih (numUp ρ x) (show REnv a r from σ) f)
 | all1 X a ih=>
   simp only [lexical,F.run]; rw [ih]
   apply congrArg F.allR
   congr 1
   funext Y h
   unfold runder
   split <;> rfl

theorem partialAgrees (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r):
   lexical p ρ (fun X _=>σ X)=formula ρ σ p:=by
 induction p generalizing n r with
 | eq a b | lt a b | mem a X=>rfl
 | imp a b ih jh=>simp only [lexical,formula]; rw [ih,jh]
 | neg a ih=>exact congrArg F.neg (ih ρ σ)
 | all0 x a ih=>exact congrArg F.allN (ih (numUp ρ x) σ)
 | all1 X a ih=>
   simp only [lexical,formula]
   apply congrArg F.allR
   rw [←ih]
   rfl

def closedForm (p:Form)(h:p.freeSetVars=[]):F 0 0:=
  lexical p (fun _=>.zero) (fun _ k=>False.elim (by rw [h] at k;exact List.not_mem_nil k))

theorem closedDerives {p:Form}(h:p.freeSetVars=[])
    (d:L2Logic.ACA0.Derives (fun _=>False) p):
    Nonempty (Typed [] (closedForm p h)):=by
  obtain ⟨q⟩:=aca0 d (n:=0) (r:=1) (fun _=>.zero) (fun _=>0)
  have eq:(closedForm p h).real=formula (fun _=>.zero) (fun _=>(0:Fin 1)) p:=by
    unfold closedForm F.real
    rw [partialRun,←partialAgrees]
    congr 1
    funext X k
    exact False.elim (by rw [h] at k; exact List.not_mem_nil k)
  rw [←eq] at q
  exact ⟨closeSet (closedForm p h).wf (by simpa only [Typed,List.map_nil,F.rawReal] using q)⟩

#print axioms partialRun
#print axioms partialAgrees
#print axioms closedDerives
end ArithmeticCalculusL2.Named
