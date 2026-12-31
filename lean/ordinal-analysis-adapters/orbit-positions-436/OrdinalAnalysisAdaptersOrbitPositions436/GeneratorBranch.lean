import OrdinalAnalysisAdaptersOrbitPositions436.GeneratorHigh
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def inputTerm (I:Index):BranchInput→RawTerm
 | .num n=>repeatRaw I.bottom .zero n
 | .high z=>z

theorem inputLabels {I:Index}(C:CoherentTags I){D:Domain}{z:BranchInput}
    (h:BranchAdmits I D z):rawLabels I (inputTerm I z):=by
  cases z with
  | num n=>exact repeatLabels I.bottom .zero C.bottomValid trivial n
  | high z=>cases D <;> simp [BranchAdmits] at h
            exact h.1

theorem repeatGenerators {I:Index}(u i:Nat)(a:RawTerm)(n:Nat){x:RawTerm}
    (hx:x∈generators I u (repeatRaw i a n)):
    x∈generators I u (principal i a):=by
  induction n with
  | zero=>simp [repeatRaw,generators] at hx
  | succ n ih=>
    change x∈headGenerators I u i a++generators I u (repeatRaw i a n) at hx
    rcases List.mem_append.mp hx with hx|hx
    · simpa [principal,generators,headGenerators] using hx
    · exact ih hx

theorem principalLeRepeat (I:Index)(i:Nat)(b:RawTerm)(n:Nat):
    RawLe I (principal i b) (repeatRaw i b (n+1)):=by
  cases n with
  | zero=>exact .inl rfl
  | succ n=>exact .inr (rawPrefix I i b (zeroLt I (by intro h;cases h)))

/-- Repeated smaller principal, with its fixed generator set. The
numerical input may be any numeral, since the underlying successor
child uses the unique zero input. -/
theorem repeatedTransfer {I:Index}(e:Encoding I){i:Nat}{a b z:RawTerm}
    (hi:I.valid i=true)(hb:rawLabels I b)
    (h:GenTransfer I b a .zero)(n:Nat):
    GenTransfer I (repeatRaw i b (n+1)) (principal i a) z:=by
  refine ⟨repeatBelow h.1 _,?_⟩
  intro c hc hlow hupp u x hx
  have lp:=principalLeRepeat I i b n
  have hlow':RawLe I (principal i b) c:=
    rawLeTrans e ⟨hi,hb,trivial⟩ (repeatLabels i b hi hb _) hc lp hlow
  obtain ⟨y,hy,hxy⟩:=(principalTransfer e hi h).2 c hc hlow' hupp u x
    (repeatGenerators u i b _ hx)
  refine ⟨y,?_,hxy⟩
  simp [generators] at hy
  simp only [List.mem_append,List.mem_singleton]
  rcases hy with hy|hy
  · exact .inl (.inl hy)
  · exact .inr hy

theorem principalZeroGen {I:Index}(i u:Nat){x:RawTerm}
    (hx:x∈generators I u (principal i .zero)):x=.zero:=by
  by_cases h:I.before i u=true <;>simp [principal,generators,h] at hx
  exact hx

/-- Exact relation (4.6), for every generalized raw branch from (4.4).
This is the stronger interval version of raw strictness needed by the
legal descent proof. -/
theorem branchTransfer {I:Index}(C:CoherentTags I)(e:Encoding I)
    (t:RawTerm)(ht:rawLabels I t)(z:BranchInput)
    (hz:BranchAdmits I (domain C t) z):
    GenTransfer I (branch C t z) t (inputTerm I z):=by
  induction t generalizing z with
  | zero=>exact False.elim hz
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      rw [branch]
      exact prefixTransfer e ht.1 ht.2.1 (it ht.2.2 z hz)
    | zero=>
      cases a with
      | zero=>
        have hstrict:=branchStrict C e _ ht z hz
        rw [branch] at hstrict ⊢
        cases h:C.kind i with
        | zero=>
          refine ⟨by simpa [h] using hstrict,?_⟩
          intro c hc hlow hupp u x hx
          cases hx
        | succ μ=>
          rw [domain,h] at hz
          cases z with
          | num n=>exact False.elim hz
          | high z=>
            refine ⟨by simpa [h] using hstrict,?_⟩
            intro c hc hlow hupp u x hx
            exact ⟨x,List.mem_append_left _ (List.mem_append_right _ hx),.inl rfl⟩
        | limit f=>
          refine ⟨by simpa [h] using hstrict,?_⟩
          intro c hc hlow hupp u x hx
          have q:=principalZeroGen (f z.numValue) u hx
          subst x
          exact ⟨.zero,List.mem_append_right _ (by simp),.inl rfl⟩
      | cons j b t=>
        rw [domain] at hz
        rw [branch]
        cases h:domain C (.cons j b t) with
        | empty=>simp [h,Domain.collapse,BranchAdmits] at hz
        | successor=>
          have h0:BranchAdmits I (domain C (.cons j b t)) (.num 0):=by rw [h];rfl
          exact repeatedTransfer e ht.1 (branchLabels C _ ht.2.1 _ h0)
            (ia ht.2.1 _ h0) z.numValue
        | numeric=>
          apply principalTransfer e ht.1
          apply ia ht.2.1
          simpa [h,Domain.collapse] using hz
        | high μ=>
          by_cases hh:I.before μ i=true
          · simp only [hh,ite_true]
            apply principalTransfer e ht.1
            apply ia ht.2.1
            simpa [h,Domain.collapse,hh] using hz
          · have hf:I.before μ i=false:=Bool.eq_false_iff.mpr hh
            simp only [hf,ite_false,Bool.false_eq_true]
            exact collapsedHighTransfer C e ht.1 ht.2.1 h
              (fun x hx=>ia ht.2.1 (.high x) (by simpa [h] using hx)) z.numValue (inputTerm I z)

#print axioms branchTransfer
end NativeLongAsk.OrderSemantic.OrbitPosition
