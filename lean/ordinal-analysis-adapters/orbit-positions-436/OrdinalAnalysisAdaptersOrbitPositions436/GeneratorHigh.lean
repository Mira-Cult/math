import OrdinalAnalysisAdaptersOrbitPositions436.GeneratorInterval
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def highChild {I:Index}(C:CoherentTags I)(a:RawTerm)(μ n:Nat):RawTerm:=
  branch C a (.high (highSequence C a μ n))

theorem highSequenceAdmitted {I:Index}(C:CoherentTags I)(a:RawTerm)
    (ha:rawLabels I a){μ:Nat}(hd:domain C a=.high μ)(n:Nat):
    BranchAdmits I (.high μ) (.high (highSequence C a μ n)):=by
  have hm:=highTagValid C a ha hd
  induction n with
  | zero=>exact unitAdmitted C hm
  | succ n ih=>
    apply principalAdmitted hm
    apply branchLabels C a ha
    rwa [hd]

theorem highChildLabels {I:Index}(C:CoherentTags I)(a:RawTerm)
    (ha:rawLabels I a){μ:Nat}(hd:domain C a=.high μ)(n:Nat):
    rawLabels I (highChild C a μ n):=by
  apply branchLabels C a ha
  rw [hd];exact highSequenceAdmitted C a ha hd n

theorem highChildStrict {I:Index}(C:CoherentTags I)(a:RawTerm)
    (ha:rawLabels I a){μ:Nat}(hd:domain C a=.high μ)(n:Nat):
    rawBefore I (highChild C a μ n) (highChild C a μ (n+1))=true:=
  highMonotone C a hd (highSequenceStrict C a μ ha hd n)

theorem highChildLe {I:Index}(C:CoherentTags I)(e:Encoding I)(a:RawTerm)
    (ha:rawLabels I a){μ:Nat}(hd:domain C a=.high μ){k n:Nat}(h:k≤n):
    RawLe I (highChild C a μ k) (highChild C a μ n):=by
  induction n generalizing k with
  | zero=>
    have q:k=0:=by omega
    subst k
    exact .inl rfl
  | succ n ih=>
    by_cases eq:k=n+1
    · subst k;exact .inl rfl
    · have q:k≤n:=by omega
      exact rawLeTrans e (highChildLabels C a ha hd k) (highChildLabels C a ha hd n)
        (highChildLabels C a ha hd (n+1)) (ih q) (.inr (highChildStrict C a ha hd n))

/-- The collapsed-high interval transfer from equation (4.5).
The only recursive premise concerns the actual proper syntax argument.
All iterations and finite generator bounds are constructed here. -/
theorem collapsedHighTransfer {I:Index}(C:CoherentTags I)(e:Encoding I)
    {i μ:Nat}{a:RawTerm}(hi:I.valid i=true)(ha:rawLabels I a)
    (hd:domain C a=.high μ)
    (sub:∀ x,BranchAdmits I (.high μ) (.high x)→GenTransfer I (branch C a (.high x)) a x)
    (n:Nat)(z:RawTerm):
    GenTransfer I (principal i (highChild C a μ n)) (principal i a) z:=by
  have hn:=highSequenceAdmitted C a ha hd n
  refine ⟨rawPrincipal I i (sub _ hn).1,?_⟩
  intro c hc hlow hupp u x hx
  obtain ⟨d,t,rfl,hnd,hda⟩:=principalInterval e hi hc hlow hupp
  let D:List RawTerm:=d::(generators I u d++[.zero])
  have hdL:=hc.2.1
  have Dlabels : ∀ y∈D,rawLabels I y:=by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hdL
    · rcases List.mem_append.mp hy with hy|hy
      · exact generatorLabels u d hdL hy
      · simp at hy;subst y;trivial
  have childLe (k:Nat)(hk:k≤n):RawLe I (highChild C a μ k) d:=
    rawLeTrans e (highChildLabels C a ha hd k) (highChildLabels C a ha hd n) hdL
      (highChildLe C e a ha hd hk) hnd
  have propagate (k:Nat)(hk:k≤n)
      (hdom:Dominates I (generators I u (highSequence C a μ k)) D):
      Dominates I (generators I u (highChild C a μ k)) D:=by
    intro x hx
    obtain ⟨y,hy,hxy⟩:=(sub _ (highSequenceAdmitted C a ha hd k)).2 d hdL (childLe k hk) hda u x hx
    simp only [List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hy
    rcases hy with (hy|hy)|hy
    · exact ⟨y,List.mem_cons_of_mem _ (List.mem_append_left _ hy),hxy⟩
    · obtain ⟨w,hw,hyw⟩:=hdom y hy
      have hxL:=generatorLabels u _ (highChildLabels C a ha hd k) hx
      have hyL:=generatorLabels u _ (highSequenceAdmitted C a ha hd k).1 hy
      exact ⟨w,hw,rawLeTrans e hxL hyL (Dlabels w hw) hxy hyw⟩
    · subst y
      exact ⟨.zero,List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)),hxy⟩
  have loop (k:Nat)(hk:k≤n):Dominates I (generators I u (highSequence C a μ k)) D:=by
    induction k with
    | zero=>
      intro x hx
      change x∈generators I u (unit I) at hx
      by_cases h:I.before I.bottom u=true
      · simp [unit,principal,generators,h] at hx
      · simp [unit,principal,generators,h] at hx
        subst x
        exact ⟨.zero,List.mem_cons_of_mem _ (List.mem_append_right _ (by simp)),.inl rfl⟩
    | succ k ih=>
      have hkn:k≤n:=by omega
      intro x hx
      change x∈generators I u (principal μ (highChild C a μ k)) at hx
      by_cases h:I.before μ u=true
      · simp [principal,generators,h] at hx
      · simp only [principal,generators,h,Bool.false_eq_true,ite_false,List.append_nil,List.mem_cons] at hx
        rcases hx with rfl|hx
        · exact ⟨d,List.mem_cons_self,childLe k hkn⟩
        · exact propagate k hkn (ih hkn) x hx
  by_cases h:I.before i u=true
  · simp [principal,generators,h] at hx
  · simp only [principal,generators,h,Bool.false_eq_true,ite_false,List.append_nil,List.mem_cons] at hx
    have liftD : ∀ y∈D,y∈generators I u (.cons i d t)++generators I u z++[.zero]:=by
      intro y hy
      simp only [D,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hy
      simp only [generators,h,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false]
      rcases hy with rfl|hy|rfl
      · exact .inl (.inl (.inl (.inl rfl)))
      · exact .inl (.inl (.inl (.inr hy)))
      · exact .inr rfl
    rcases hx with rfl|hx
    · exact ⟨d,liftD d List.mem_cons_self,hnd⟩
    · obtain ⟨y,hy,hxy⟩:=propagate n (Nat.le_refl _) (loop n (Nat.le_refl _)) x hx
      exact ⟨y,liftD y hy,hxy⟩

#print axioms collapsedHighTransfer
end NativeLongAsk.OrderSemantic.OrbitPosition
