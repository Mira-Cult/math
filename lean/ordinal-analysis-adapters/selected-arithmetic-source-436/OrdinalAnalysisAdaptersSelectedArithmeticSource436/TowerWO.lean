import OrdinalAnalysisAdaptersSelectedArithmeticSource436.TowerMinimum

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open Aperture.Bridge
open OrdinalProperties.Goodstein.Coded
open BeeperPA.Ordinal.Coding
open _root_.OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
variable {T:Form→Prop}{Γ:List Form}

theorem p2v2 {A:Type}(a b:A):p2 a b=v2 a b:=by
 funext i;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun y=>Fin.elim0 y) z) i

theorem goodParts (X:Nat)(q:PR 2)(j a:Term)(h:D T Γ ((goodRange X q).compile (p2 a j))):
 D T Γ ((rangeRel X q).compile (p2 a j)) ∧
 D T Γ (graph domainCode (p2 j a) (.num 1)):=
 ⟨mp ((under T Γ).and_left _ _) h,(domainRead a j).mp (mp ((under T Γ).and_right _ _) h)⟩

theorem goodIntro (X:Nat)(q:PR 2)(j a i:Term)
 (h:D T Γ ((row X q).compile (p2 i a)))
 (d:D T Γ (graph domainCode (p2 j a) (.num 1))) :
 D T Γ ((goodRange X q).compile (p2 a j)):=
 (under T Γ).and_intro (rangeIntro X q i a j h) ((domainRead a j).mpr d)

theorem goodRangeExists (X:Nat)(q:PR 2)(j:Nat)
 (d:D T Γ ((total X q).compile Fin.elim0))
 (n:D T Γ (.neg ((Relation.ex (badRange X q)).compile (singleton (.num j))))) :
 D T Γ ((Relation.ex (goodRange X q)).compile (singleton (.num j))) := by
 apply withRow X q .zero _ [] d
 intro Δ a _ ex h
 have v:=validFromNoBad X q (.num j) (.var a) .zero h (weaken n ex)
 apply existsCompileIntro (goodRange X q) (singleton (.num j)) (.var a)
 rw [singletonPair]
 exact goodIntro X q (.num j) (.var a) .zero h v

theorem goodFiberFresh (X:Nat)(q:PR 2)(j:Term)(x:Nat)(h:X≠0):
 0∉((goodRange X q).compile (Fin.cases (.var x) (badBoundArgs j))).freeSetVars:=by
 rw [Relation.compile_setVars]
 simp [goodRange,rangeRel,rangeBody,row,domRel,Relation.setVars,Relation.project,Relation.ex,Relation.and,Ne.symm h]

/-- Both cases of the padded minimum argument are now actual object
derivations. This branch uses only the existing fixed alphabet minimum
and a newly comprehended arithmetic range of the given stream. -/
theorem validRangeContradiction (X:Nat)(q:PR 2)(j:Nat)(goal:Form)
 (hX:X≠0)
 (fresh1:∀ f∈Γ,1∉f.freeNumVars)(freshSet:∀ f∈Γ,0∉f.freeSetVars)(goalSet:0∉goal.freeSetVars)
 (d:D T Γ ((total X q).compile Fin.elim0))
 (s:D T Γ ((desc X q (towerComparator j)).compile Fin.elim0))
 (n:D T Γ (.neg ((Relation.ex (badRange X q)).compile (singleton (.num j))))):D T Γ goal:=by
 let J:=Term.num j
 let min:D T Γ (alphabetMinimum J):=lift (alphabetAt j)
 have ne:D T Γ ((Relation.ex (goodRange X q)).compile (badBoundArgs J)):=goodRangeExists X q j d n
 refine withLeastRelationInAlphabet (goodRange X q) J goal (by simp [J,numVars]) (by simp [J,numVars]) fresh1 freshSet goalSet
   (fun x=>goodFiberFresh X q J x hX) ?_ min ne ?_
 · intro Δ z h
   have e:(Fin.cases (.var z) (badBoundArgs J):Fin 2→Term)=p2 (.var z) J:=singletonPair _ _
   rw [e] at h
   have p:=(goodParts X q J (.var z) h).2
   rwa [p2v2] at p
 · intro Δ x y xj y1 ex member pref spec
   let B:=Form.iff (.mem (.var x) 0) ((goodRange X q).compile (Fin.cases (.var x) (badBoundArgs J)))
   let P:=Form.imp (alphabetMember 0 J (.var 1)) (.neg (graph rawLess (v2 (.var 1) (.var y)) (.num 1)))
   have eq:(Fin.cases (.var y) (badBoundArgs J):Fin 2→Term)=p2 (.var y) J:=singletonPair _ _
   rw [eq] at member
   obtain ⟨range,legal⟩:=goodParts X q J (.var y) member
   apply withRange X q (.var y) J goal [] range
   intro Ξ i _ ex2 row'
   apply withNextLower X q (towerComparator j) (.var i) (.var y) goal (boundNums B++boundNums P)
     (weaken d (fun f hf=>ex2 f (ex f hf))) (weaken s (fun f hf=>ex2 f (ex f hf))) row'
   intro Ω b hb ex3 row lt
   have ext:∀ f∈Γ,f∈Ω:=fun f hf=>ex3 f (ex2 f (ex f hf))
   have extD:∀ f∈Δ,f∈Ω:=fun f hf=>ex3 f (ex2 f hf)
   have newLegal:=validFromNoBad X q J (.var b) (.succ (.var i)) row (weaken n ext)
   have low:=legalComparisonRead j (.var b) (.var y) lt newLegal (weaken legal extD)
   have good:=goodIntro X q J (.var b) (.succ (.var i)) row newLegal
   rw [←singletonPair] at good
   have mem: D T Ω (.mem (.var b) 0):=(relationFiberAtVar (goodRange X q) (badBoundArgs J) 0 x b
     (weaken spec extD) (fun _=>xj) (fun h=>hb (List.mem_append_left _ h))).mpr good
   rw [p2v2] at newLegal low
   exact alphabetPrefixReject 0 1 b J (.var y) goal (by simp [J,numVars])
     (by simp [Term.vars,Ne.symm y1]) (fun h=>hb (List.mem_append_right _ h)) (weaken pref extD)
     ((under T Ω).and_intro mem newLegal) low

#print axioms validRangeContradiction
end OrdinalAnalysisAdaptersSelectedArithmeticSource436
