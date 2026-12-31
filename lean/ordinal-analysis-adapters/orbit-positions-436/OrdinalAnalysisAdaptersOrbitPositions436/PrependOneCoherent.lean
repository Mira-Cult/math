import OrdinalAnalysisAdaptersOrbitPositions436.PrependOne
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def prependCoherent {I:Index}(C:CoherentTags I)(e:Encoding I):CoherentTags (prependIndex I) where
  kind:=prependKind C
  bottomValid:=newBottomValid I
  bottomZero:=prependKindBottom C
  zeroExact:=by
    intro n hn h
    rcases prependValidCases C n hn with rfl|⟨a,ha,rfl⟩
    · rfl
    · by_cases he:a=I.bottom
      · subst a;rw [prependKindSourceBottom] at h;cases h
      · rw [prependKindImage C he] at h
        cases q:C.kind a with
        | zero=>exact False.elim (he (C.zeroExact a ha q))
        | succ j=>simp [shiftCase,q] at h
        | limit f=>simp [shiftCase,q] at h
  min:=by
    intro n hn
    rcases prependValidCases C n hn with rfl|⟨a,ha,rfl⟩
    · exact .inl rfl
    · exact .inr (newBottomBefore I a)
  succValid:=by
    intro n j hn h
    rcases prependValidCases C n hn with rfl|⟨a,ha,rfl⟩
    · rw [prependKindBottom] at h;cases h
    · by_cases he:a=I.bottom
      · subst a;rw [prependKindSourceBottom] at h;cases h
        exact ⟨newBottomValid I,newBottomBefore I _⟩
      · rw [prependKindImage C he] at h
        cases q:C.kind a with
        | zero=>simp [shiftCase,q] at h
        | limit f=>simp [shiftCase,q] at h
        | succ b=>
          simp only [q,shiftCase] at h
          cases h
          have hb:=C.succValid a b ha q
          exact ⟨shiftValid hb.1,by rw [shiftBefore C e hb.1 ha];exact hb.2⟩
  limitValid:=by
    intro n f hn h k
    rcases prependValidCases C n hn with rfl|⟨a,ha,rfl⟩
    · rw [prependKindBottom] at h;cases h
    · by_cases he:a=I.bottom
      · subst a;rw [prependKindSourceBottom] at h;cases h
      · rw [prependKindImage C he] at h
        cases q:C.kind a with
        | zero=>simp [shiftCase,q] at h
        | succ j=>simp [shiftCase,q] at h
        | limit s=>
          simp only [shiftCase,q] at h
          cases h
          have hk:=C.limitValid a s ha q k
          exact ⟨shiftValid hk.1,by rw [shiftBefore C e hk.1 ha];exact hk.2⟩
  limitCover:=by
    intro n f hn h j hj hjlt
    rcases prependValidCases C n hn with rfl|⟨a,ha,rfl⟩
    · rw [prependKindBottom] at h;cases h
    · by_cases he:a=I.bottom
      · subst a;rw [prependKindSourceBottom] at h;cases h
      · rw [prependKindImage C he] at h
        cases q:C.kind a with
        | zero=>simp [shiftCase,q] at h
        | succ j=>simp [shiftCase,q] at h
        | limit s=>
          simp only [shiftCase,q] at h
          cases h
          rcases prependValidCases C j hj with rfl|⟨b,hb,rfl⟩
          · exact ⟨0,newBottomBefore I _⟩
          · rw [shiftBefore C e hb ha] at hjlt
            obtain ⟨k,hk⟩:=C.limitCover a s ha q b hb hjlt
            exact ⟨k,by rw [shiftBefore C e hb (C.limitValid a s ha q k).1];exact hk⟩

theorem prependImmediate {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C):
    ImmediateSuccessors (prependCoherent C e) where
  cover:=by
    intro n μ hn h j hj hjlt
    change prependKind C n=.succ μ at h
    rcases prependValidCases C n hn with rfl|⟨a,ha,rfl⟩
    · rw [prependKindBottom] at h;cases h
    · by_cases he:a=I.bottom
      · subst a;rw [prependKindSourceBottom] at h;cases h
        rcases prependValidCases C j hj with rfl|⟨b,hb,rfl⟩
        · exact .inl rfl
        · rw [shiftBefore C e hb C.bottomValid] at hjlt
          rcases C.min b hb with h|h
          · subst b;exact False.elim (tagIrrefl e C.bottomValid hjlt)
          · exact False.elim (tagAsymm e C.bottomValid hb h hjlt)
      · rw [prependKindImage C he] at h
        cases q:C.kind a with
        | zero=>simp [shiftCase,q] at h
        | limit s=>simp [shiftCase,q] at h
        | succ b=>
          simp only [q,shiftCase] at h
          cases h
          rcases prependValidCases C j hj with rfl|⟨c,hc,rfl⟩
          · exact .inr (newBottomBefore I _)
          · rw [shiftBefore C e hc ha] at hjlt
            exact shiftTagLe C e hc (C.succValid a b ha q).1 (S.cover a b ha q c hc hjlt)

theorem prependTopEq (I:Index):(prependIndex I).top=shiftTag I I.top:=by
  by_cases h:I.top=I.bottom
  · simp [prependIndex,sumIndex,oneIndex,h,shiftTag]
  · have q:I.bottom≠I.top:=fun q=>h q.symm
    simp [prependIndex,sumIndex,oneIndex,h,q,shiftTag]

theorem prependGreatest {I:Index}(C:CoherentTags I)(e:Encoding I)(G:GreatestTag I):GreatestTag (prependIndex I) where
  valid:=by rw [prependTopEq];exact shiftValid G.valid
  max:=by
    intro n hn
    rw [prependTopEq]
    rcases prependValidCases C n hn with rfl|⟨a,ha,rfl⟩
    · exact .inr (newBottomBefore I _)
    · exact shiftTagLe C e ha G.valid (G.max a ha)

theorem prependRecursiveChildren {I:Index}(C:CoherentTags I)(e:Encoding I)(rc:RecursiveTagChildren C):
    RecursiveTagChildren (prependCoherent C e) where
  limitComp:=by
    intro n f h
    change prependKind C n=.limit f at h
    by_cases h0:(dec n).1=0
    · simp only [prependKind,h0,ite_true] at h
      split at h <;>cases h
    · simp only [prependKind,h0,ite_false] at h
      cases q:C.kind (dec n).2 with
      | zero=>simp [q,shiftCase] at h
      | succ j=>simp [q,shiftCase] at h
      | limit s=>
        simp only [q,shiftCase] at h
        cases h
        exact (shiftTagComp I).comp (rc.limitComp _ s q)

def CoherentEffectiveIndex.prependOne (a:CoherentEffectiveIndex):CoherentEffectiveIndex where
  effective:=EffectiveIndex.one.add a.effective
  tags:=prependCoherent a.tags a.effective.encoding
  immediate:=prependImmediate a.tags a.effective.encoding a.immediate
  greatest:=prependGreatest a.tags a.effective.encoding a.greatest
  recursiveChildren:=prependRecursiveChildren a.tags a.effective.encoding a.recursiveChildren

/-- Actual host-level G(X)=T(1+X), on the same independently specified
coherent numerical index algebra. The implementation preserves all local
coherence and effective position-map data. -/
noncomputable def CoherentEffectiveIndex.G (a:CoherentEffectiveIndex):CoherentEffectiveIndex:=
  a.prependOne.collapse

#print axioms prependCoherent
#print axioms CoherentEffectiveIndex.G
end NativeLongAsk.OrderSemantic.OrbitPosition
