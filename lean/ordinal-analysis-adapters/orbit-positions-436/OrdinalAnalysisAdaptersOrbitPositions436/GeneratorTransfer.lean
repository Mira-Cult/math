import OrdinalAnalysisAdaptersOrbitPositions436.IterativeTop
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def RawLe (I:Index)(a b:RawTerm):Prop:=a=b∨rawBefore I a b=true

theorem rawIrrefl {I:Index}(e:Encoding I){a:RawTerm}(ha:rawLabels I a):
    rawBefore I a a≠true:=fun h=>Key.irrefl _ ((rawCompareExact e _ _ ha ha).mpr h)
theorem rawTri {I:Index}(e:Encoding I){a b:RawTerm}(ha:rawLabels I a)(hb:rawLabels I b):
    rawBefore I a b=true∨a=b∨rawBefore I b a=true:=by
  rcases Key.trichotomy (rawEncode e a) (rawEncode e b) with h|h|h
  · exact .inl ((rawCompareExact e _ _ ha hb).mp h)
  · exact .inr (.inl (rawEncodeInj e ha hb h))
  · exact .inr (.inr ((rawCompareExact e _ _ hb ha).mp h))
theorem rawAsymm {I:Index}(e:Encoding I){a b:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(h:rawBefore I a b=true):
    rawBefore I b a≠true:=fun q=>rawIrrefl e ha (rawTrans e ha hb ha h q)
theorem rawLeTrans {I:Index}(e:Encoding I){a b c:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(hc:rawLabels I c)
    (h:RawLe I a b)(q:RawLe I b c):RawLe I a c:=by
  rcases h with rfl|h
  · exact q
  rcases q with rfl|q
  · exact .inr h
  exact .inr (rawTrans e ha hb hc h q)
theorem rawLeLt {I:Index}(e:Encoding I){a b c:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(hc:rawLabels I c)
    (h:RawLe I a b)(q:rawBefore I b c=true):rawBefore I a c=true:=by
  rcases h with rfl|h
  · exact q
  exact rawTrans e ha hb hc h q
theorem rawLtLe {I:Index}(e:Encoding I){a b c:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(hc:rawLabels I c)
    (h:rawBefore I a b=true)(q:RawLe I b c):rawBefore I a c=true:=by
  rcases q with rfl|q
  · exact h
  exact rawTrans e ha hb hc h q
theorem rawNotLt {I:Index}(e:Encoding I){a b:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(h:rawBefore I a b≠true):RawLe I b a:=by
  rcases rawTri e ha hb with q|q|q
  · exact False.elim (h q)
  · exact .inl q.symm
  · exact .inr q
theorem zeroLe (I:Index)(t:RawTerm):RawLe I .zero t:=by
  cases t with
  | zero=>exact .inl rfl
  | cons i a b=>exact .inr (by simp [rawBefore])
theorem zeroLt (I:Index){t:RawTerm}(h:t≠.zero):rawBefore I .zero t=true:=by
  cases t with
  | zero=>contradiction
  | cons i a b=>simp [rawBefore]

theorem tagIrrefl {I:Index}(e:Encoding I){i:Nat}(hi:I.valid i=true):I.before i i≠true:=
  fun h=>Key.irrefl _ ((e.exactOrder _ _ hi hi).mpr h)
theorem tagAsymm {I:Index}(e:Encoding I){i j:Nat}(hi:I.valid i=true)(hj:I.valid j=true)
    (h:I.before i j=true):I.before j i≠true:=fun q=>tagIrrefl e hi (tagTrans e hi hj hi h q)

theorem generatorNested {I:Index}(u:Nat)(t:RawTerm){a b:RawTerm}
    (ha:a∈generators I u t)(hb:b∈generators I u a):b∈generators I u t:=by
  induction t with
  | zero=>simp [generators] at ha
  | cons j c d ic id=>
    rw [generators] at ha ⊢
    rcases List.mem_append.mp ha with h|h
    · apply List.mem_append_left
      by_cases hf:I.before j u=true
      · simp [hf] at h
      · simp only [hf,ite_false] at h ⊢
        rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_of_mem _ hb
        · exact List.mem_cons_of_mem _ (ic h)
    · exact List.mem_append_right _ (id h)

theorem generatorSize {I:Index}(u:Nat)(t:RawTerm){a:RawTerm}
    (ha:a∈generators I u t):sizeOf a<sizeOf t:=by
  induction t with
  | zero=>simp [generators] at ha
  | cons j c d ic id=>
    rw [generators] at ha
    rcases List.mem_append.mp ha with h|h
    · split at h
      · simp at h
      · rcases List.mem_cons.mp h with rfl|h
        · simp;omega
        · have h:=ic h
          simp;omega
    · have h:=id h
      simp;omega

/-- Comparison of finite generator sets, pointwise below some member of
the target list. The relation counts every generator, not merely the
leading principal. -/
def Dominates (I:Index)(xs ys:List RawTerm):Prop:=
  ∀ x∈xs,∃ y∈ys,RawLe I x y

def GenTransfer (I:Index)(b a z:RawTerm):Prop:=
  rawBefore I b a=true∧∀ c,rawLabels I c→RawLe I b c→RawLe I c a→
    ∀ u,Dominates I (generators I u b) (generators I u c++generators I u z++[.zero])

theorem dominatedLt {I:Index}(e:Encoding I){xs ys:List RawTerm}{t:RawTerm}
    (hx:∀ x∈xs,rawLabels I x)(hy:∀ y∈ys,rawLabels I y)(ht:rawLabels I t)
    (h:Dominates I xs ys)(hylt:∀ y∈ys,rawBefore I y t=true):
    ∀ x∈xs,rawBefore I x t=true:=by
  intro x hmem
  obtain ⟨y,hy',hle⟩:=h x hmem
  exact rawLeLt e (hx x hmem) (hy y hy') ht hle (hylt y hy')

def generatorsBelow (I:Index)(u:Nat)(a:RawTerm):Prop:=
  ∀ x∈generators I u a,rawBefore I x a=true

/-- Minimal offending generator, selected by structural descent through
its proper subterms; the recursion is on finite syntax size. -/
theorem minimalBadGenerator {I:Index}(e:Encoding I)(u:Nat)(a:RawTerm)
    (ha:rawLabels I a){b:RawTerm}(hb:rawLabels I b)
    (h:∃ x∈generators I u a,rawBefore I x b≠true):
    ∃ c∈generators I u a,RawLe I b c∧∀ y∈generators I u c,rawBefore I y b=true:=by
  obtain ⟨x,hx,hbad⟩:=h
  have explore : ∀ x:RawTerm,rawLabels I x→rawBefore I x b≠true→
      ∃ c, (c=x∨c∈generators I u x)∧RawLe I b c∧∀ y∈generators I u c,rawBefore I y b=true:=by
    intro x
    induction x using (measure (fun x:RawTerm=>sizeOf x)).wf.induction with
    | h x ih=>
      intro hx hbad
      by_cases hs:∀ y∈generators I u x,rawBefore I y b=true
      · exact ⟨x,.inl rfl,rawNotLt e hx hb hbad,hs⟩
      · have hex:∃ y∈generators I u x,rawBefore I y b≠true:=by
          apply Classical.byContradiction
          intro q
          apply hs
          intro y hy
          apply Classical.byContradiction
          intro h
          exact q ⟨y,hy,h⟩
        obtain ⟨y,hy,hbad⟩:=hex
        obtain ⟨c,hc,hbc,hg⟩:=ih y (generatorSize u x hy) (generatorLabels u x hx hy) hbad
        rcases hc with rfl|hc
        · exact ⟨c,.inr hy,hbc,hg⟩
        · exact ⟨c,.inr (generatorNested u x hy hc),hbc,hg⟩
  obtain ⟨c,hc,hbc,hg⟩:=explore x (generatorLabels u a ha hx) hbad
  rcases hc with rfl|hc
  · exact ⟨c,hx,hbc,hg⟩
  · exact ⟨c,generatorNested u a hx hc,hbc,hg⟩

/-- The substantive Buchholz interval-transfer lemma. No well-foundedness
assumption on the raw notation order is needed; the bad-generator search
is finite structural descent. -/
theorem transferGeneratorBound {I:Index}(e:Encoding I){a b z:RawTerm}
    (ha:rawLabels I a)(hb:rawLabels I b)(hz:rawLabels I z)
    (h:GenTransfer I b a z)(u:Nat)
    (hga:generatorsBelow I u a)
    (hgz:∀ y∈generators I u z,rawBefore I y b=true):
    generatorsBelow I u b:=by
  by_cases bz:b=.zero
  · subst b;intro x h;cases h
  · have az:a≠.zero:=by
      intro q;subst a
      have hs:=h.1
      cases b <;>simp [rawBefore] at hs
    have hza:∀ y∈generators I u z,rawBefore I y a=true:=fun y hy=>
      rawTrans e (generatorLabels u z hz hy) hb ha (hgz y hy) h.1
    have gensA:∀ y∈generators I u a++generators I u z++[.zero],rawBefore I y a=true:=by
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · rcases List.mem_append.mp hy with hy|hy
        · exact hga y hy
        · exact hza y hy
      · simp at hy;subst y;exact zeroLt I az
    have genLabels : ∀ c,rawLabels I c→∀ y∈generators I u c++generators I u z++[.zero],rawLabels I y:=by
      intro c hc y hy
      rcases List.mem_append.mp hy with hy|hy
      · rcases List.mem_append.mp hy with hy|hy
        · exact generatorLabels u c hc hy
        · exact generatorLabels u z hz hy
      · simp at hy;subst y;trivial
    have allBelowA:=dominatedLt e (fun x hx=>generatorLabels u b hb hx)
      (genLabels a ha) ha (h.2 a ha (.inr h.1) (.inl rfl) u) gensA
    intro x hx
    apply Classical.byContradiction
    intro hbad
    obtain ⟨c,hc,hbc,hg⟩:=minimalBadGenerator e u b hb hb ⟨x,hx,hbad⟩
    have hcL:=generatorLabels u b hb hc
    have hca:RawLe I c a:=.inr (allBelowA _ hc)
    have allBelowB:∀ y∈generators I u c++generators I u z++[.zero],rawBefore I y b=true:=by
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · rcases List.mem_append.mp hy with hy|hy
        · exact hg y hy
        · exact hgz y hy
      · simp at hy;subst y;exact zeroLt I bz
    have q:=dominatedLt e (fun x hx=>generatorLabels u b hb hx)
      (genLabels c hcL) hb (h.2 c hcL hbc hca u) allBelowB
    rcases hbc with rfl|hbc
    · exact rawIrrefl e hcL (q _ hc)
    · exact rawAsymm e hb hcL hbc (q _ hc)

#print axioms transferGeneratorBound
end NativeLongAsk.OrderSemantic.OrbitPosition
