import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinimalFrames
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetEmptyRefinement
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRefinementSource
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetSuffixCases

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

structure CountWitnessFrame (T:L2Logic.L2.Form→Prop)(Γ:List L2Logic.L2.Form)
    (j p k e m q:Term):Prop where
  mem:D T Γ (.mem q 1)
  cls:D T Γ (graph classProgram (args5 q p k e j) (.num 1))
  live:D T Γ (graph liveProgram (v2 k q) (.num 1))
  head:D T Γ (graph slotProgram (v2 k q) e)
  count:D T Γ (graph countProgram (args3 k q e) m)

namespace CountWitnessFrame
variable {j p k e m q:Term}{Δ:List L2Logic.L2.Form}
theorem weaken (h:CountWitnessFrame T Γ j p k e m q)(ext:∀ f∈Γ,f∈Δ):
    CountWitnessFrame T Δ j p k e m q:=
  ⟨L2Logic.ACA0.Context.weaken h.mem ext,L2Logic.ACA0.Context.weaken h.cls ext,
   L2Logic.ACA0.Context.weaken h.live ext,L2Logic.ACA0.Context.weaken h.head ext,
   L2Logic.ACA0.Context.weaken h.count ext⟩
theorem classMem (h:CountWitnessFrame T Γ j p k e m q):D T Γ (classFormula 1 q p k e j):=
  (classRead 1 q p k e j).mpr ⟨h.mem,h.cls⟩
theorem nonzero (h:CountWitnessFrame T Γ j p k e m q):D T Γ (graph nonzeroTest (fun _=>m) (.num 1)):=
  refinementPositiveGraph q p k e j m h.cls h.live h.head h.count
end CountWitnessFrame

theorem liveRefinementBadClass (j p k q r f:Term)(x y u m:Nat)
    (mc:MinimalClassFrame T Γ j p k x y)
    (lc:MinimumCountFrame T Γ j p k y u m)
    (qw:CountWitnessFrame T Γ j p k (.var y) (.var m) q)
    (kr:D T Γ (graph plus (v2 (.var m) k) r))
    (rl:D T Γ (graph liveProgram (v2 r q) (.num 1)))
    (rf:D T Γ (graph slotProgram (v2 r q) f)):
    D T Γ (badFormula 1 q r f j) ∧ D T Γ (graph rawLess (v2 f (.var y)) (.num 1)) ∧
      D T Γ (graph domainCode (v2 j f) (.num 1)):=by
  let e:=Term.var y
  let mv:=Term.var m
  have rep:=refinementRepresentativeGraph q p k e j mv r f qw.cls qw.live qw.head qw.count kr rf
  have small:=refinementHeadLessGraph q p k e j mv r f qw.cls qw.live qw.head qw.count kr rf rl
  have df:=classDomainHeadGraph q q r f f j rep rl rf
  refine ⟨?_,small,df⟩
  apply badIntro 1 q r f j
  · exact existsCompileIntro (classRel 1) (args4 q r f j) q ((classRead 1 q q r f j).mpr ⟨qw.mem,rep⟩)
  · intro b
    let Δ:=Γ++[classFormula 1 b q r f j]
    have ext:∀ h∈Γ,h∈Δ:=fun h hmem=>List.mem_append_left _ hmem
    have qw':=qw.weaken ext
    have bm:D T Δ (classFormula 1 b q r f j):=hyp (by simp [Δ])
    have bparts:=(classRead 1 b q r f j).mp bm
    have oldGraph:=refinementSubsetGraph q p k e j mv r f b qw'.cls qw'.live qw'.head qw'.count
        (weaken kr ext) qw'.nonzero bparts.2
    have old:D T Δ (classFormula 1 b p k e j):=(classRead 1 b p k e j).mpr ⟨bparts.1,oldGraph⟩
    have desc:=badDescend 1 b p k e j (weaken mc.bad ext) old
    apply existsCompileElimFresh (belowRel 1) (args5 b p k e j) _ desc []
    intro a _ _ _ _
    let Ξ:=Δ++[belowFormula 1 (.var a) b p k e j]
    have ex2:∀ h∈Δ,h∈Ξ:=fun h hh=>List.mem_append_left _ hh
    have ex3:∀ h∈Γ,h∈Ξ:=fun h hh=>ex2 h (ext h hh)
    have below:D T Ξ (belowFormula 1 (.var a) b p k e j):=hyp (by simp [Ξ])
    have ap:=(belowRead 1 (.var a) b p k e j).mp below
    let target:=(Relation.ex (belowRel 1)).compile (args5 b q r f j)
    apply (lc.weaken ex3).withCountAbove (mc.weaken ex3) (.var a) target ap.1
    intro Θ w ex4 al ae aw amin
    have ex5:∀ h∈Γ,h∈Θ:=fun h hh=>ex4 h (ex3 h hh)
    have ex6:∀ h∈Δ,h∈Θ:=fun h hh=>ex4 h (ex2 h hh)
    have qwp:=qw.weaken ex5
    have ap':=(classRead 1 (.var a) p k e j).mp (weaken ap.1 ex4)
    have new:=refinementDownGraph q p k e j mv r f (.var a) b (.var w)
        qwp.cls qwp.live qwp.head qwp.count (weaken kr ex5) qwp.nonzero (weaken small ex5)
        ap'.2 al ae aw amin (weaken bparts.2 ex6) (weaken ap.2 ex4)
    have cls:D T Θ (classFormula 1 (.var a) q r f j):=(classRead 1 (.var a) q r f j).mpr ⟨ap'.1,new⟩
    exact existsCompileIntro (belowRel 1) (args5 b q r f j) (.var a)
      ((belowRead 1 (.var a) b q r f j).mpr ⟨cls,weaken ap.2 ex4⟩)

theorem emptyCountRefinement (j p k q r:Term)(x y u m:Nat)
    (mc:MinimalClassFrame T Γ j p k x y)
    (lc:MinimumCountFrame T Γ j p k y u m)
    (qw:CountWitnessFrame T Γ j p k (.var y) (.var m) q)
    (kr:D T Γ (graph plus (v2 (.var m) k) r))
    (empty:D T Γ (graph liveFalseProgram (v2 r q) (.num 1)))(goal:L2Logic.L2.Form):
    D T Γ goal:=by
  let e:=Term.var y
  let mv:=Term.var m
  have desc:=badDescend 1 q p k e j mc.bad qw.classMem
  apply existsCompileElimFresh (belowRel 1) (args5 q p k e j) goal desc []
  intro a _ _ _ _
  let Δ:=Γ++[belowFormula 1 (.var a) q p k e j]
  have ext:∀ h∈Γ,h∈Δ:=fun h hh=>List.mem_append_left _ hh
  have bl:D T Δ (belowFormula 1 (.var a) q p k e j):=hyp (by simp [Δ])
  have ap:=(belowRead 1 (.var a) q p k e j).mp bl
  apply (lc.weaken ext).withCountAbove (mc.weaken ext) (.var a) goal ap.1
  intro Ξ w ex2 _ _ aw amin
  have ex3:∀ h∈Γ,h∈Ξ:=fun h hh=>ex2 h (ext h hh)
  have qw':=qw.weaken ex3
  have ac:=((classRead 1 (.var a) p k e j).mp (weaken ap.1 ex2)).2
  exact emptyRefinementReject q p k e j mv r (.var a) (.var w) qw'.cls qw'.live qw'.head qw'.count
    (weaken kr ex3) ac aw amin (weaken empty ex3) (weaken ap.2 ex2) goal

#print axioms liveRefinementBadClass
#print axioms emptyCountRefinement
end OrdinalProperties.Goodstein.Coded
