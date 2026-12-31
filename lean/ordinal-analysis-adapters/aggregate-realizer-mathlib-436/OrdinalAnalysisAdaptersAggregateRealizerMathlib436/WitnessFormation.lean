import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessJoin
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation
open NativeLongAsk.TypeDenotation

noncomputable def formationWitness (s : Signature) (r : OrderFormation.Shape) :
    ((i : Fin (premises s r).length)→RCode)→RCode :=
  match r with
  | .var i=>fun _=>variableWitness i
  | .lam _ _=>fun c=>termLambdaWitness (c ⟨0,by simp [premises]⟩)
  | .app _=>fun c=>applicationWitness (c ⟨0,by simp [premises]⟩) (c ⟨1,by simp [premises]⟩)
  | .gen _ _=>fun c=>typeLambdaWitness (c ⟨0,by simp [premises]⟩)
  | .spec _ _ a=>fun c=>specializationWitness (c ⟨0,by simp [premises]⟩) a
  | .conv _=>fun c=>c ⟨0,by simp [premises]⟩

/-- Full witnessed counterpart of the original rule semantics. The
source term and target potential term are exactly the preexisting
formation constructors, and each rule generates a recursive
transformer of its child evidence. -/
theorem witnessMajorRule {g : Nat} {s : Signature} (r : Rule g s)
    (p q : (i : Fin (premises s r.val).length)→Term)
    (c : (i : Fin (premises s r.val).length)→RCode)
    (hp : ∀ i,WitnessSourceValid ((premises s r.val).get i) (p i))
    (hq : ∀ i,WitnessTargetValid ((premises s r.val).get i) (q i))
    (hm : ∀ i,WitnessMajorizes ((premises s r.val).get i) (p i) (q i) (c i)) :
    WitnessMajorizes s (assemble s r.val p) (assemblePotential s r.val q) (formationWitness s r.val c) := by
  have hsvalid := witnessSourceRuleValid r p hp
  have htvalid := witnessTargetRuleValid r q hq
  obtain ⟨r,hr⟩ := r
  have hlocal : localCheck g s r=true := by simp [ruleCheck] at hr;exact hr.2
  cases r with
  | var i =>
    intro e C v w d u z A he hc ha hv hd
    have hi : s.context[i]?=some s.result := by simpa [localCheck] using hlocal
    obtain ⟨B,hB,hB'⟩ := Zip.lookup hc hi
    have eq := witnessDenoteEq ha hB'
    subst B
    obtain ⟨x,y,k,hx,hy,hk,ok⟩ := hv.lookup hB
    have hi : i<w.length := (List.getElem?_eq_some_iff.mp hy).choose
    exact ⟨x,y,k,.var hx,.var (by rwa [List.getElem?_append_left hi]),by
      change k∈(variableWitness i).eval (witnessInput u z)
      rw [variableWitnessEval _ _ _ _ hk];exact Part.mem_some _,ok⟩
  | lam a b =>
    intro e C v w d u z A he hc ha hv hd
    obtain ⟨f,hf,okf⟩ := hsvalid e C v d u A he hc ha (hv.source hc hd) hd
    obtain ⟨g,hg,okg⟩ := htvalid e C w d u A he hc ha (hv.target hc hd) hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    cases ha with
    | arr hA hB =>
      have ef := hf.unique (.lam _ _ _)
      have eg := hg.unique (.lam _ _ _)
      subst f;subst g
      let child := c ⟨0,by simp [premises]⟩
      refine ⟨_,_,termLambdaValue child u z,hf,hg,?_,okf,okg,?_⟩
      · change termLambdaValue child u z∈(termLambdaWitness child).eval (witnessInput u z)
        rw [termLambdaWitnessEval];exact Part.mem_some _
      · intro x y k hxy
        obtain ⟨a,b,j,ha',hb',hj,hrel⟩ := hm ⟨0,by simp [premises]⟩ e (_::C) (x::v) (y::w) d u (k::z) _ he
          (.cons hA hc) hB (.cons hxy hv) hd
        exact ⟨a,b,j,.closure ha',.closure hb',by rw [termLambdaValueEval];exact hj,hrel⟩
  | app a =>
    intro e C v w d u z A he hc ha hv hd
    have ka : Kinded s.kinds a .star := (inferSound (by simpa [localCheck] using hlocal)).kinded
    obtain ⟨B,hB⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) ka he
    obtain ⟨f,g,k,hf,hg,hk,okf⟩ := hm ⟨0,by simp [premises]⟩ e C v w d u z _ he hc (.arr hB ha) hv hd
    obtain ⟨x,y,l,hx,hy,hl,okx⟩ := hm ⟨1,by simp [premises]⟩ e C v w d u z _ he hc hB hv hd
    obtain ⟨a,b,m,ha',hb',hm',ok⟩ := okf.2.2 x y l okx
    exact ⟨a,b,m,.app hf hx ha',.app hg hy hb',applicationWitnessEval hk hl hm',ok⟩
  | gen k b =>
    intro e C v w d u z A he hc ha hv hd
    obtain ⟨f,hf,okf⟩ := hsvalid e C v d u A he hc ha (hv.source hc hd) hd
    obtain ⟨p',hp',okp'⟩ := htvalid e C w d u A he hc ha (hv.target hc hd) hd
    simp [localCheck] at hlocal
    rw [hlocal] at ha
    cases ha with
    | all hB =>
      have ef := hf.unique (.gen _ _ _)
      have eg := hp'.unique (.gen _ _ _)
      subst f;subst p'
      let child := c ⟨0,by simp [premises]⟩
      refine ⟨_,_,typeLambdaValue child u z,hf,hp',?_,okf,okp',?_⟩
      · change typeLambdaValue child u z∈(typeLambdaWitness child).eval (witnessInput u z)
        rw [typeLambdaWitnessEval];exact Part.mem_some _
      · intro x
        obtain ⟨a,b',j,ha',hb',hj,hrel⟩ := hm ⟨0,by simp [premises]⟩ (⟨k,x.val.1⟩::e) C v w
          (x.val.2.1::d) (x.val.2.2::u) z _
          (by change k::TypeDenotation.kindEnv e=k::s.kinds;rw [he])
          (witnessContextWeak hc ⟨k,x.val.1⟩) (hB x.val.1) hv (.cons x.property hd)
        have eq : s.context.length=w.length := (Zip.length hc).trans hv.lengths.2.symm
        have hm' : EnvMatch (moveDictionary s.context.length) (w++x.val.2.1::d) (x.val.2.1::w++d) :=
          eq.symm ▸ moveDictionaryEnv w d x.val.2.1
        obtain ⟨b'',hb'',rr⟩ := hb'.forward (.eval (.ren _ _) hm')
        obtain ⟨d',u',_,himpl⟩ := witnessRealizedSpecies (hB x.val.1) (.cons x.property hd)
        exact ⟨a,_,b'',j,.poly ha',.poly (.lam _ _ _),.closure hb'',
          by rw [typeLambdaValueEval];exact hj,(witnessRelStableSpecies himpl (.refl _) rr).mp hrel⟩
  | spec k b a =>
    intro e C v w d u z A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    have kA := (inferSound hlocal.2).kinded
    obtain ⟨X,hX⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) kA he
    obtain ⟨j,n,hj,hn,rj⟩ := WDenote.dictionary hX hd
    have eq : s.context.length=w.length := (Zip.length hc).trans hv.lengths.2.symm
    have hshift : EnvMatch (fun i=>s.context.length+i) d (w++d) := eq.symm ▸ appendShift w d
    obtain ⟨j',hj',rj'⟩ := hj.forward (.eval (.ren _ _) hshift)
    have kF := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.spec k b a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    obtain ⟨F,hF⟩ := TypeDenotation.Denote.total (L:=effectiveTypeAlgebra) kF he
    cases hF with
    | all hB =>
      have hres := (hB X).plug hX
      have eq := witnessDenoteEq ha hres
      subst A
      obtain ⟨f,p',k',hf,hp',hk',ok⟩ := hm ⟨0,by simp [premises]⟩ e C v w d u z _ he hc (.all hB) hv hd
      let x : WitnessAdmitted k := ⟨⟨X,j,n⟩,rj⟩
      obtain ⟨v',z',y,m,hv',hz',hy,hm',hr⟩ := ok.2.2 x
      obtain ⟨y',hy',rr⟩ := hy.forward (.app (.refl _) rj')
      obtain ⟨j'',n',_,himpl⟩ := witnessRealizedSpecies (hB X) (.cons rj hd)
      exact ⟨v',y',m,.spec hf hv',.app (.spec hp' hz') hj' hy',
        specializationWitnessEval hk' hn hm',(witnessRelStableSpecies himpl (.refl _) rr).mp hr⟩
  | conv a =>
    intro e C v w d u z A he hc ha hv hd
    have ka := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.conv a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    simp [localCheck,reductionsExact] at hlocal
    have ha' : WDenote e a ⟨.star,A⟩ :=
      hlocal.elim (fun h=>h.elim (fun eq=>eq.symm ▸ ha)
        (fun st=>TypeDenotation.Denote.stepBack st (he.symm ▸ ka) ha)) (fun st=>ha.step st)
    exact hm ⟨0,by simp [premises]⟩ e C v w d u z A he hc ha' hv hd

#print axioms witnessMajorRule
end NativeLongAsk.OrderSemantic