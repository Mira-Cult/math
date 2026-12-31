import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessDictionary
import OrdinalAnalysisAdaptersAggregate436.SignatureSemantics
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation
open NativeLongAsk.TypeDenotation

def WitnessContextDenote (e : WitnessTypeEnv) (Γ : List Ty) (C : List WitnessSpecies) : Prop :=
  Zip (fun a A=>WDenote e a ⟨.star,A⟩) Γ C
def WitnessSourceContext (C : List WitnessSpecies) (v : List Value) : Prop := Zip WitnessSpecies.sourceOK C v
def WitnessTargetContext (C : List WitnessSpecies) (v : List Value) : Prop := Zip WitnessSpecies.targetOK C v

inductive WitnessRelatedContext : List WitnessSpecies → List Value → List Value → List Nat → Prop where
  | nil : WitnessRelatedContext [] [] [] []
  | cons {A : WitnessSpecies} {v p : Value} {u : Nat} {C : List WitnessSpecies} {vs ps : List Value} {us : List Nat} :
      A.rel v p u → WitnessRelatedContext C vs ps us → WitnessRelatedContext (A::C) (v::vs) (p::ps) (u::us)

theorem WitnessRelatedContext.lookup {C : List WitnessSpecies} {v p : List Value} {w : List Nat}
    (h : WitnessRelatedContext C v p w) {i : Nat} {A : WitnessSpecies} (ha : C[i]?=some A) :
    ∃ x y u,v[i]?=some x ∧ p[i]?=some y ∧ w[i]?=some u ∧ A.rel x y u := by
  induction h generalizing i with
  | nil=>simp at ha
  | cons r _ ih=>
    cases i with
    | zero=>simp at ha;subst A;exact ⟨_,_,_,rfl,rfl,rfl,r⟩
    | succ i=>exact ih ha

theorem WitnessRelatedContext.lengths {C : List WitnessSpecies} {v p : List Value} {w : List Nat}
    (h : WitnessRelatedContext C v p w) : v.length=C.length ∧ p.length=C.length := by
  induction h with
  | nil=>exact ⟨rfl,rfl⟩
  | cons _ _ ih=>simp [ih]

def WitnessSourceValid (s : Signature) (t : Term) : Prop :=
  ∀ e C v d w A, TypeDenotation.kindEnv e=s.kinds  →  WitnessContextDenote e s.context C  → 
    WDenote e s.result ⟨.star,A⟩  →  WitnessSourceContext C v  →  WitnessRealizingEnv e d w  → 
    ∃ a,Eval t v a ∧ A.sourceOK a

def WitnessTargetValid (s : Signature) (t : Term) : Prop :=
  ∀ e C v d w A, TypeDenotation.kindEnv e=s.kinds  →  WitnessContextDenote e s.context C  → 
    WDenote e s.result ⟨.star,A⟩  →  WitnessTargetContext C v  →  WitnessRealizingEnv e d w  → 
    ∃ a,Eval t (v++d) a ∧ A.targetOK a

theorem witnessContextWeak {e : WitnessTypeEnv} {Γ : List Ty} {C : List WitnessSpecies}
    (h : WitnessContextDenote e Γ C) (X : Any effectiveTypeAlgebra) :
    WitnessContextDenote (X::e) (Γ.map (fun a=>a.ren (·+1))) C :=
  h.mapLeft _ (fun _ _ h=>h.weak X)

theorem witnessRealizedSpecies {e : WitnessTypeEnv} {t : Ty} {A : WitnessSpecies} {d : List Value} {w : List Nat}
    (h : WDenote e t ⟨.star,A⟩) (hd : WitnessRealizingEnv e d w) :
    ∃ j u,Eval (joinTerm t) d j ∧ A.Implements j u := by
  obtain ⟨j,u,hj,hu,hr⟩ := WDenote.dictionary h hd
  exact ⟨j,u,hj,hr⟩

theorem witnessTargetStableSpecies {S : WitnessSpecies} {d a b : Value} {w : Nat}
    (h : S.Implements d w) (r : RenVal a b) : S.targetOK a↔S.targetOK b := by
  obtain ⟨A,rfl,rfl,st,_⟩ := h
  exact st.target r

theorem witnessRelStableSpecies {S : WitnessSpecies} {d a b p q : Value} {w u : Nat}
    (h : S.Implements d w) (ra : RenVal a b) (rp : RenVal p q) : S.rel a p u↔S.rel b q u := by
  obtain ⟨A,rfl,rfl,st,_⟩ := h
  exact st.rel ra rp

theorem witnessDenoteEq {e : WitnessTypeEnv} {t : Ty} {A B : WitnessSpecies}
    (h : WDenote e t ⟨.star,A⟩) (h' : WDenote e t ⟨.star,B⟩) : A=B :=
  eq_of_heq (Sigma.mk.inj (h.unique h')).2

theorem witnessSourceRuleValid {g : Nat} {s : Signature} (r : Rule g s)
    (p : (i : Fin (premises s r.val).length)  →  Term)
    (hp : ∀ i, WitnessSourceValid ((premises s r.val).get i) (p i)) :
    WitnessSourceValid s (assemble s r.val p) := by
  obtain ⟨r,hr⟩ := r
  have hs : signatureOK g s=true := ruleResult ⟨r,hr⟩
  have hlocal : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    intro e C v d w A he hc ha hv hd
    have hi : s.context[i]?=some s.result := by simpa [localCheck] using hlocal
    obtain ⟨B,hB,hB'⟩ := Zip.lookup hc hi
    have eq := witnessDenoteEq ha hB'
    subst B
    obtain ⟨x,hx,ok⟩ := Zip.lookup hv hB
    exact ⟨x,.var hx,ok⟩
  | lam a b =>
    intro e C v d w A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    cases ha with
    | arr hA hB =>
      refine ⟨.closure (p ⟨0,by simp [premises]⟩) v,.lam _ _ _,?_⟩
      intro x hx
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ e (_::C) (x::v) d w _ he
        (.cons hA hc) hB (.cons hx hv) hd
      exact ⟨y,.closure hy,ok⟩
  | app a =>
    intro e C v d w A he hc ha hv hd
    have ka : Kinded s.kinds a .star := (inferSound (by simpa [localCheck] using hlocal)).kinded
    obtain ⟨B,hB⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) ka he
    obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d w _ he hc (.arr hB ha) hv hd
    obtain ⟨x,hx,okx⟩ := hp ⟨1,by simp [premises]⟩ e C v d w _ he hc hB hv hd
    obtain ⟨y,hy,oky⟩ := okf x okx
    exact ⟨y,.app hf hx hy,oky⟩
  | gen k b =>
    intro e C v d w A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal] at ha
    cases ha with
    | all hB =>
      refine ⟨.poly (p ⟨0,by simp [premises]⟩) v,.gen _ _ _,?_⟩
      intro x
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ (⟨k,x.val.1⟩::e) C v (x.val.2.1::d) (x.val.2.2::w) _
        (by change k::TypeDenotation.kindEnv e=k::s.kinds;rw [he]) (witnessContextWeak hc ⟨k,x.val.1⟩) (hB x.val.1) hv (WitnessRealizingEnv.cons x.property hd)
      exact ⟨y,.poly hy,ok⟩
  | spec k b a =>
    intro e C v d w A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    have kA := (inferSound hlocal.2).kinded
    obtain ⟨X,hX⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) kA he
    obtain ⟨j,u,_,_,rj⟩ := WDenote.dictionary hX hd
    have kF := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.spec k b a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    obtain ⟨F,hF⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) kF he
    cases hF with
    | all hB =>
      have hres := (hB X).plug hX
      have eq := witnessDenoteEq ha hres
      subst A
      obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d w _ he hc (.all hB) hv hd
      let x : WitnessAdmitted k := ⟨⟨X,j,u⟩,rj⟩
      obtain ⟨y,hy,oky⟩ := okf x
      exact ⟨y,.spec hf hy,oky⟩
  | conv a =>
    intro e C v d w A he hc ha hv hd
    have ka := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.conv a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    simp [localCheck,reductionsExact] at hlocal
    have ha' : WDenote e a ⟨.star,A⟩ := by
      exact hlocal.elim (fun h => h.elim (fun eq=>eq.symm ▸ ha)
        (fun st=>TypeDenotation.Denote.stepBack st (he.symm ▸ ka) ha)) (fun st=>ha.step st)
    exact hp ⟨0,by simp [premises]⟩ e C v d w A he hc ha' hv hd


theorem witnessTargetRuleValid {g : Nat} {s : Signature} (r : Rule g s)
    (p : (i : Fin (premises s r.val).length)  →  Term)
    (hp : ∀ i, WitnessTargetValid ((premises s r.val).get i) (p i)) :
    WitnessTargetValid s (assemblePotential s r.val p) := by
  obtain ⟨r,hr⟩ := r
  have hs : signatureOK g s=true := ruleResult ⟨r,hr⟩
  have hlocal : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    intro e C v d w A he hc ha hv hd
    have hi : s.context[i]?=some s.result := by simpa [localCheck] using hlocal
    obtain ⟨B,hB,hB'⟩ := Zip.lookup hc hi
    have eq := witnessDenoteEq ha hB'
    subst B
    obtain ⟨x,hx,ok⟩ := Zip.lookup hv hB
    have hi : i<v.length := (List.getElem?_eq_some_iff.mp hx).choose
    exact ⟨x,.var (by rwa [List.getElem?_append_left hi]),ok⟩
  | lam a b =>
    intro e C v d w A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    cases ha with
    | arr hA hB =>
      refine ⟨.closure (p ⟨0,by simp [premises]⟩) (v++d),.lam _ _ _,?_⟩
      intro x hx
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ e (_::C) (x::v) d w _ he
        (.cons hA hc) hB (.cons hx hv) hd
      exact ⟨y,.closure hy,ok⟩
  | app a =>
    intro e C v d w A he hc ha hv hd
    have ka : Kinded s.kinds a .star := (inferSound (by simpa [localCheck] using hlocal)).kinded
    obtain ⟨B,hB⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) ka he
    obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d w _ he hc (.arr hB ha) hv hd
    obtain ⟨x,hx,okx⟩ := hp ⟨1,by simp [premises]⟩ e C v d w _ he hc hB hv hd
    obtain ⟨y,hy,oky⟩ := okf x okx
    exact ⟨y,.app hf hx hy,oky⟩
  | gen k b =>
    intro e C v d w A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal] at ha
    cases ha with
    | all hB =>
      refine ⟨.poly (.lam (dict k (.var 0)) ((p ⟨0,by simp [premises]⟩).ren (moveDictionary s.context.length))) (v++d),.gen _ _ _,?_⟩
      intro x
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ (⟨k,x.val.1⟩::e) C v (x.val.2.1::d) (x.val.2.2::w) _
        (by change k::TypeDenotation.kindEnv e=k::s.kinds;rw [he]) (witnessContextWeak hc ⟨k,x.val.1⟩) (hB x.val.1) hv (WitnessRealizingEnv.cons x.property hd)
      have eq : s.context.length=v.length := (Zip.length hc).trans (Zip.length hv)
      have hm : EnvMatch (moveDictionary s.context.length) (v++x.val.2.1::d) (x.val.2.1::v++d) :=
        eq.symm ▸ moveDictionaryEnv v d x.val.2.1
      obtain ⟨y',hy',rr⟩ := hy.forward (.eval (.ren _ _) hm)
      obtain ⟨j,u,_,hj⟩ := witnessRealizedSpecies (hB x.val.1) (WitnessRealizingEnv.cons x.property hd)
      exact ⟨_,y',.poly (.lam _ _ _),.closure hy',(witnessTargetStableSpecies hj rr).mp ok⟩
  | spec k b a =>
    intro e C v d w A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    have kA := (inferSound hlocal.2).kinded
    obtain ⟨X,hX⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) kA he
    obtain ⟨j,u,hj,_,rj⟩ := WDenote.dictionary hX hd
    have eq : s.context.length=v.length := (Zip.length hc).trans (Zip.length hv)
    have hshift : EnvMatch (fun i=>s.context.length+i) d (v++d) := eq.symm ▸ appendShift v d
    obtain ⟨j',hj',rj'⟩ := hj.forward (.eval (.ren _ _) hshift)
    have kF := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.spec k b a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    obtain ⟨F,hF⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) kF he
    cases hF with
    | all hB =>
      have hres := (hB X).plug hX
      have eq := witnessDenoteEq ha hres
      subst A
      obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d w _ he hc (.all hB) hv hd
      let x : WitnessAdmitted k := ⟨⟨X,j,u⟩,rj⟩
      obtain ⟨z,y,hz,hy,oky⟩ := okf x
      obtain ⟨y',hy',rr⟩ := hy.forward (.app (.refl _) rj')
      obtain ⟨j'',u',_,himpl⟩ := witnessRealizedSpecies (hB X) (WitnessRealizingEnv.cons rj hd)
      exact ⟨y',.app (.spec hf hz) hj' hy',(witnessTargetStableSpecies himpl rr).mp oky⟩
  | conv a =>
    intro e C v d w A he hc ha hv hd
    have ka := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.conv a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    simp [localCheck,reductionsExact] at hlocal
    have ha' : WDenote e a ⟨.star,A⟩ := by
      exact hlocal.elim (fun h => h.elim (fun eq=>eq.symm ▸ ha)
        (fun st=>TypeDenotation.Denote.stepBack st (he.symm ▸ ka) ha)) (fun st=>ha.step st)
    exact hp ⟨0,by simp [premises]⟩ e C v d w A he hc ha' hv hd


#print axioms witnessSourceRuleValid
#print axioms witnessTargetRuleValid
end NativeLongAsk.OrderSemantic