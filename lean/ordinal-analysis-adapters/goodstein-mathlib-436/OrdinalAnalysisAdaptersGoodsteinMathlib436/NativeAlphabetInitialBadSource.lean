import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetInitialDownSource
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadBoundSource
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinBase

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def initialLowerRel (X:Nat):Relation 3:=
  .and (.and (.mem X (.proj 0)) (.check (projectPR domainCode (v2 (2:Fin 3) 0))))
    (.check (projectPR rawLess (v2 (0:Fin 3) 1)))

theorem initialLowerRead (X:Nat)(b a j:Term):
    D T Γ ((initialLowerRel X).compile (args3 b a j))↔
      D T Γ (alphabetMember X j b)∧D T Γ (graph rawLess (v2 b a) (.num 1)):=by
  let ts:=args3 b a j
  let P:=(Relation.mem X (.proj 0)).compile ts
  let Q:=(Relation.check (projectPR domainCode (v2 (2:Fin 3) 0))).compile ts
  let R:=(Relation.check (projectPR rawLess (v2 (0:Fin 3) 1))).compile ts
  change D T Γ (.and (.and P Q) R)↔_
  let H:=under T Γ
  have pp:=projectMemRead (T:=T) (Γ:=Γ) X (0:Fin 3) ts
  have qq:=projectCheckRead (T:=T) (Γ:=Γ) domainCode (v2 (2:Fin 3) 0) ts
  have rr:=projectCheckRead (T:=T) (Γ:=Γ) rawLess (v2 (0:Fin 3) 1) ts
  rw [mapArgs2] at qq rr
  constructor
  · intro d
    have h:=mp (H.and_left _ _) d
    exact ⟨H.and_intro (pp.mp (mp (H.and_left _ _) h)) (qq.mp (mp (H.and_right _ _) h)),
      rr.mp (mp (H.and_right _ _) d)⟩
  · rintro ⟨h,r⟩
    exact H.and_intro (H.and_intro (pp.mpr (mp (H.and_left _ _) h)) (qq.mpr (mp (H.and_right _ _) h))) (rr.mpr r)

def badBoundExists (X:Nat)(j:Term):L2Logic.L2.Form:=
  (Relation.ex (badBoundRel X)).compile (fun _=>j)

theorem initialBadBoundFromDescent (X:Nat)(j a:Term)
    (member:D T Γ (alphabetMember X (.succ j) a))
    (desc:∀ Δ b,(∀ f∈Γ,f∈Δ)→D T Δ (alphabetMember X (.succ j) b)→
      D T Δ ((Relation.ex (initialLowerRel X)).compile (v2 b (.succ j)))):
    D T Γ (badBoundExists X j):=by
  apply withGraphValue slotProgram (v2 .zero a) _ []
  intro y _ head
  let Δ:=Γ++[graph slotProgram (v2 .zero a) (.var y)]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have mem:=weaken member ext
  have da:D T Δ (graph domainCode (v2 (.succ j) a) (.num 1)):=mp ((under T Δ).and_right _ _) mem
  have ac:D T Δ (classFormula X a .zero .zero (.var y) j):=
    (classRead X a .zero .zero (.var y) j).mpr ⟨mp ((under T Δ).and_left _ _) mem,initialClassGraph a (.var y) j da head⟩
  have bad:D T Δ (badFormula X .zero .zero (.var y) j):=by
    apply badIntro X .zero .zero (.var y) j
    · exact existsCompileIntro (classRel X) (args4 .zero .zero (.var y) j) a ac
    · intro b
      let Ξ:=Δ++[classFormula X b .zero .zero (.var y) j]
      have ex2:∀ f∈Δ,f∈Ξ:=fun f h=>List.mem_append_left _ h
      have cb:D T Ξ (classFormula X b .zero .zero (.var y) j):=hyp (by simp [Ξ])
      have hb:=(classRead X b .zero .zero (.var y) j).mp cb
      have mb:D T Ξ (alphabetMember X (.succ j) b):=
        (under T Ξ).and_intro hb.1 (classIsDomainGraph b .zero .zero (.var y) j hb.2)
      have d:=desc Ξ b (fun f h=>ex2 f (ext f h)) mb
      apply existsCompileElimFresh (initialLowerRel X) (v2 b (.succ j)) _ d []
      intro z _ _ _ _
      let Ω:=Ξ++[(initialLowerRel X).compile (Fin.cases (.var z) (v2 b (.succ j)))]
      have ex3:∀ f∈Ξ,f∈Ω:=fun f h=>List.mem_append_left _ h
      have hd:D T Ω ((initialLowerRel X).compile (args3 (.var z) b (.succ j))):=by
        change D T Ω ((initialLowerRel X).compile (Fin.cases (.var z) (v2 b (.succ j))))
        exact hyp (by simp [Ω])
      have qr:=(initialLowerRead X (.var z) b (.succ j)).mp hd
      have dc:D T Ω (graph domainCode (v2 (.succ j) (.var z)) (.num 1)):=mp ((under T Ω).and_right _ _) qr.1
      have c:D T Ω (classFormula X (.var z) .zero .zero (.var y) j):=
        (classRead X (.var z) .zero .zero (.var y) j).mpr
          ⟨mp ((under T Ω).and_left _ _) qr.1,initialClassDownGraph (.var z) b (.var y) j dc (weaken hb.2 ex3) qr.2⟩
      exact existsCompileIntro (belowRel X) (args5 b .zero .zero (.var y) j) (.var z)
        ((belowRead X (.var z) b .zero .zero (.var y) j).mpr ⟨c,qr.2⟩)
  have d:=badBoundFromHead X a .zero .zero (.var y) (.var y) j bad ac head
  apply existsCompileIntro (badBoundRel X) (fun _=>j) (.var y)
  have e:(Fin.cases (.var y) (fun _ : Fin 1=>j))=v2 (.var y) j:=by
    funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
  rw [e]
  exact d

#print axioms initialLowerRead
#print axioms initialBadBoundFromDescent
end OrdinalProperties.Goodstein.Coded
