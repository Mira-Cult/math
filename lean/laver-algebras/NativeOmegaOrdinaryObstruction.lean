import NativeOmegaStaircaseWitness
import NativeOrdinaryCoherentBound
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 100000

theorem omegaOutputRank (n : Nat) : ∃ s : Paired OmegaMember,omegaRank (act omegaGood omegaPair s).val=some n := by
  obtain ⟨p,st,rk⟩:=omegaRank_allLowerTop n
  obtain ⟨ha,x,y,hx,hy,fx,fy⟩:=st
  let P : Paired OmegaMember := ⟨p,fx.member hx,fy.member hy⟩
  have st' : Step OmegaMember P.val omegaPair.val:=⟨ha,x,y,hx,hy,fx,fy⟩
  obtain ⟨_,s,eq⟩:=(stepIffAct omegaGood omegaPair P).mp st'
  refine ⟨s,?_⟩
  rw [←eq]
  exact rk

def omegaArgPair (n : Nat) : Paired OmegaMember := Classical.choose (omegaOutputRank n)
def omegaArg (n : Nat) : ActorQuotient OmegaMember := Quotient.mk _ (omegaArgPair n)

theorem omegaOutputChain (i k : Nat) :
    NativeRankFaithfulProductMap.Covers (mul omegaGood) (top omegaGood) (mul omegaGood omegaClass (omegaArg i)) (chain k) ↔ k≤i :=
  (quotientCovers omegaGood (chain k) (act omegaGood omegaPair (omegaArgPair i))).symm.trans
    (omegaChainExact k _ i (Classical.choose_spec (omegaOutputRank i)))

/-- Restrict a homomorphism to its actual image. Surjectivity on this
    image is automatic, and no extraneous ordinary right operand is used. -/
def Image {A D : Type} (h : A→D) := {d : D // ∃ a,h a=d}

def imageMap {A D : Type} (h : A→D) (a : A) : Image h := ⟨h a,a,rfl⟩

def imageMul {A D : Type} (mA : A→A→A) (mD : D→D→D) (h : A→D)
    (hom : ∀ a b,h (mA a b)=mD (h a) (h b)) (x y : Image h) : Image h :=
  ⟨mD x.val y.val,by obtain ⟨a,ha⟩:=x.property;obtain ⟨b,hb⟩:=y.property;exact ⟨mA a b,by rw [hom,ha,hb]⟩⟩

theorem imageSurj {A D : Type} (h : A→D) : Function.Surjective (imageMap h) := by
  intro x
  obtain ⟨a,ha⟩:=x.property
  exact ⟨a,Subtype.ext ha⟩

theorem imageCovers {A D : Type} (mA : A→A→A) (mD : D→D→D) (sA : A) (sD : D) (h : A→D)
    (hom : ∀ a b,h (mA a b)=mD (h a) (h b)) (stop : ∀ a,h a=sD↔a=sA)
    (T : Aperture.Tree Nat) (q : A) :
    NativeRankFaithfulProductMap.Covers mA sA q T ↔
    NativeRankFaithfulProductMap.Covers (imageMul mA mD h hom) (imageMap h sA) (imageMap h q) T :=
  NativeRankFaithfulProductMap.productMapCovers mA (imageMul mA mD h hom) sA (imageMap h sA)
    (imageMap h) (imageSurj h) (fun a b=>Subtype.ext (hom a b))
    (fun a=>⟨fun e=>(stop a).mp ((congrArg Subtype.val e).trans ((stop sA).mpr rfl)),
      fun e=>congrArg (imageMap h) e⟩) T q

theorem outputImageInjective {D : Type} (mD : D→D→D) (stopD : D) (h : ActorQuotient OmegaMember→D)
    (hom : ∀ a b,h (mul omegaGood a b)=mD (h a) (h b))
    (terminal : ∀ a,h a=stopD↔a=top omegaGood) :
    Function.Injective (fun i=>h (mul omegaGood omegaClass (omegaArg i))) := by
  intro i j e
  have coeEq : imageMap h (mul omegaGood omegaClass (omegaArg i))=imageMap h (mul omegaGood omegaClass (omegaArg j)):=Subtype.ext e
  have le : ∀ i j, imageMap h (mul omegaGood omegaClass (omegaArg i))=imageMap h (mul omegaGood omegaClass (omegaArg j))→i≤j := by
    intro i j eq
    have c:=(omegaOutputChain i i).mpr (Nat.le_refl i)
    have d:=(imageCovers (mul omegaGood) mD (top omegaGood) stopD h hom terminal (chain i) _).mp c
    rw [eq] at d
    exact (omegaOutputChain j i).mp ((imageCovers (mul omegaGood) mD (top omegaGood) stopD h hom terminal (chain i) _).mpr d)
  exact Nat.le_antisymm (le i j coeEq) (le j i coeEq.symm)

/-- No homomorphism into the ordinary coherent inverse limit which
    reflects the inactive class can preserve this actual native chart.
    In fact the proof only needs the defining finite-table identities
    in NativeOrdinaryPeriod.Coherent. -/
theorem noOrdinaryOmegaHom {D : Type} (C : NativeOrdinaryPeriod.Coherent D) (h : ActorQuotient OmegaMember→D)
    (hom : ∀ a b,h (mul omegaGood a b)=C.mul (h a) (h b))
    (terminal : ∀ a,h a=C.stop↔a=top omegaGood) : False := by
  have nz : h omegaClass≠C.stop:=fun e=>omegaClassActive ((terminal _).mp e)
  have sq : C.mul (h omegaClass) (h omegaClass)=C.stop:=by
    rw [←hom,omegaClassSquare]
    exact (terminal _).mpr rfl
  have inj : Function.Injective (fun i=>C.mul (h omegaClass) (h (omegaArg i))) := by
    intro i j e
    apply outputImageInjective C.mul C.stop h hom terminal
    change h (mul omegaGood omegaClass (omegaArg i))=h (mul omegaGood omegaClass (omegaArg j))
    rw [hom,hom]
    exact e
  exact NativeOrdinaryPeriod.noInfiniteSquareZeroRow C (h omegaClass) nz sq (fun i=>h (omegaArg i)) inj

#print axioms noOrdinaryOmegaHom
#print axioms outputImageInjective
end
end NativeFiniteActorLD
