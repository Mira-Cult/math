import OrdinalAnalysisAdaptersOrbitPositions436.GeneratorTransfer
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

theorem rawConsLeParts {I:Index}{i j:Nat}{a b s t:RawTerm}
    (h:RawLe I (.cons i a s) (.cons j b t)):
    I.before i j=true∨(i=j∧(rawBefore I a b=true∨(a=b∧RawLe I s t))) :=by
  rcases h with h|h
  · cases h
    exact .inr ⟨rfl,.inr ⟨rfl,.inl rfl⟩⟩
  · simp only [rawBefore,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h,q⟩
    · exact .inl h
    · rcases q with q|⟨q,r⟩
      · exact .inr ⟨h,.inl q⟩
      · exact .inr ⟨h,.inr ⟨q,.inr r⟩⟩

theorem rawHeadLe {I:Index}{i j:Nat}{a b s t:RawTerm}
    (h:RawLe I (.cons i a s) (.cons j b t)):
    I.before i j=true∨(i=j∧RawLe I a b) :=by
  rcases rawConsLeParts h with h|⟨h,q⟩
  · exact .inl h
  · rcases q with q|⟨q,_⟩
    · exact .inr ⟨h,.inr q⟩
    · exact .inr ⟨h,.inl q⟩

theorem rawLeAntisymm {I:Index}(e:Encoding I){a b:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(h:RawLe I a b)(q:RawLe I b a):a=b:=by
  rcases h with h|h
  · exact h
  rcases q with q|q
  · exact q.symm
  exact False.elim (rawAsymm e ha hb h q)

theorem sameTagHead {I:Index}(e:Encoding I){i j:Nat}{a b c s t u:RawTerm}
    (hi:I.valid i=true)(hj:I.valid j=true)
    (h:RawLe I (.cons i a s) (.cons j c u))
    (q:RawLe I (.cons j c u) (.cons i b t)):i=j:=by
  rcases rawHeadLe h with h|⟨h,_⟩
  · rcases rawHeadLe q with q|⟨q,_⟩
    · exact False.elim (tagAsymm e hi hj h q)
    · exact q.symm
  · exact h

theorem sameTagArgLe {I:Index}(e:Encoding I){i:Nat}{a b s t:RawTerm}
    (hi:I.valid i=true)(h:RawLe I (.cons i a s) (.cons i b t)):RawLe I a b:=by
  rcases rawHeadLe h with h|⟨_,q⟩
  · exact False.elim (tagIrrefl e hi h)
  · exact q

theorem sameHeadTailLe {I:Index}(e:Encoding I){i:Nat}{a s t:RawTerm}
    (hi:I.valid i=true)(ha:rawLabels I a)
    (h:RawLe I (.cons i a s) (.cons i a t)):RawLe I s t:=by
  rcases rawConsLeParts h with h|⟨_,q⟩
  · exact False.elim (tagIrrefl e hi h)
  · rcases q with q|⟨_,q⟩
    · exact False.elim (rawIrrefl e ha q)
    · exact q

/-- An interval between two principals with a common outer tag consists of
terms whose leading tag is that tag, and whose arguments are between
the endpoint arguments. -/
theorem principalInterval {I:Index}(e:Encoding I){i:Nat}{a b c:RawTerm}
    (hi:I.valid i=true)(hc:rawLabels I c)
    (h:RawLe I (principal i a) c)(q:RawLe I c (principal i b)):
    ∃ d t,c=.cons i d t∧RawLe I a d∧RawLe I d b:=by
  cases c with
  | zero=>rcases h with h|h <;>simp [principal,rawBefore] at h
  | cons j d t=>
    have hj:=hc.1
    have he:=sameTagHead e hi hj h q
    subst j
    exact ⟨d,t,rfl,sameTagArgLe e hi h,sameTagArgLe e hi q⟩

/-- A fixed head can be stripped from every member of its lexicographic
tail interval. -/
theorem prefixInterval {I:Index}(e:Encoding I){i:Nat}{a b d c:RawTerm}
    (hi:I.valid i=true)(ha:rawLabels I a)(hc:rawLabels I c)
    (h:RawLe I (.cons i a b) c)(q:RawLe I c (.cons i a d)):
    ∃ t,c=.cons i a t∧RawLe I b t∧RawLe I t d:=by
  cases c with
  | zero=>rcases h with h|h <;>simp [rawBefore] at h
  | cons j f t=>
    have he:=sameTagHead e hi hc.1 h q
    subst j
    have h₁:=sameTagArgLe e hi h
    have h₂:=sameTagArgLe e hi q
    have hEq:=rawLeAntisymm e ha hc.2.1 h₁ h₂
    subst f
    exact ⟨t,rfl,sameHeadTailLe e hi ha h,sameHeadTailLe e hi ha q⟩

theorem principalTransfer {I:Index}(e:Encoding I){i:Nat}{a b z:RawTerm}
    (hi:I.valid i=true)(h:GenTransfer I b a z):
    GenTransfer I (principal i b) (principal i a) z:=by
  refine ⟨rawPrincipal I i h.1,?_⟩
  intro c hc hb ha u x hx
  obtain ⟨d,t,rfl,hbd,hda⟩:=principalInterval e hi hc hb ha
  by_cases hu:I.before i u=true
  · simp [principal,generators,hu] at hx
  · simp only [principal,generators,hu,Bool.false_eq_true,ite_false,List.append_nil,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ⟨d,by simp [generators,hu],hbd⟩
    · obtain ⟨y,hy,hxy⟩:=h.2 d hc.2.1 hbd hda u x hx
      refine ⟨y,?_,hxy⟩
      simp only [List.mem_append,List.mem_singleton] at hy
      simp only [generators,hu,Bool.false_eq_true,ite_false,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
      rcases hy with (hy|hy)|hy
      · exact .inl (.inl (.inl (.inr hy)))
      · exact .inl (.inr hy)
      · exact .inr hy

def headGenerators (I:Index)(u i:Nat)(a:RawTerm):List RawTerm:=
  if I.before i u then [] else a::generators I u a

theorem prefixTransfer {I:Index}(e:Encoding I){i:Nat}{a b d z:RawTerm}
    (hi:I.valid i=true)(ha:rawLabels I a)(h:GenTransfer I b d z):
    GenTransfer I (.cons i a b) (.cons i a d) z:=by
  refine ⟨rawPrefix I i a h.1,?_⟩
  intro c hc hb hd u x hx
  obtain ⟨t,rfl,hbt,htd⟩:=prefixInterval e hi ha hc hb hd
  change x∈headGenerators I u i a++generators I u b at hx
  rcases List.mem_append.mp hx with hx|hx
  · refine ⟨x,?_,.inl rfl⟩
    change x∈headGenerators I u i a++generators I u t++generators I u z++[.zero]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
  · obtain ⟨y,hy,hxy⟩:=h.2 t hc.2.2 hbt htd u x hx
    refine ⟨y,?_,hxy⟩
    change y∈headGenerators I u i a++generators I u t++generators I u z++[.zero]
    simp only [List.mem_append,List.mem_singleton] at hy ⊢
    rcases hy with (hy|hy)|hy
    · exact .inl (.inl (.inr hy))
    · exact .inl (.inr hy)
    · exact .inr hy

#print axioms principalTransfer
#print axioms prefixTransfer
end NativeLongAsk.OrderSemantic.OrbitPosition
