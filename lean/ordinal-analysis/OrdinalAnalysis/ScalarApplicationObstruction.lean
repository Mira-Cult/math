import OrdinalAnalysis.OperatorArithmetic
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis

/-- A single scalar carrier for operator indices cannot have an
application monotone in the index and simultaneously realize all
ordinary finite sum operators. Exact finite values already conflict.
No restriction on monotonicity in the numerical argument is needed. -/
theorem noMonotoneScalarApplication {S:Type} (rel:S→S→Prop)
    (total:∀ a b:S, a=b∨rel a b∨rel b a)
    (apply:S→Nat→Nat)
    (mono:∀ {a b},rel a b→∀ n,apply a n≤apply b n)
    (f g:S)
    (hf:∀ n,apply f n=n+n)
    (hg:∀ n,apply g n=1+n):False:=by
  rcases total f g with eq|lt|lt
  · have h:=hf 0
    rw [eq,hg] at h
    omega
  · have h:=mono lt 2
    rw [hf,hg] at h
    omega
  · have h:=mono lt 0
    rw [hf,hg] at h
    omega

#print axioms noMonotoneScalarApplication
end OrdinalAnalysis
