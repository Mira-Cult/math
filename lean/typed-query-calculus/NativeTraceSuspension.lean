import NativeStreamTrace
set_option autoImplicit false
namespace NativeQuery.NativeStreamTrace
open NativeLongAsk NativeLazyReceipt

/-- Locate the actual next question at any intermediate chronological
index in a terminating stream trace. The endpoint is a suspension,
not an arbitrary administrative configuration. -/
theorem Trace.atAsk {r : Nat→Nat} {i j k : Nat} {t u : Term}
    (h : Trace r i t j u) (hk : i≤k) (hj : k<j) :
    ∃ v w, Trace r i t k v ∧ Selected v (some (r k)) w := by
  induction h with
  | refl => omega
  | silent e h ih =>
    obtain ⟨v,w,hv,hw⟩ := ih hk hj
    exact ⟨v,w,.silent e hv,hw⟩
  | ask e h ih =>
    rename_i i t x j u
    by_cases eq : i=k
    · subst k
      exact ⟨t,x,.refl _ _,e⟩
    · obtain ⟨v,w,hv,hw⟩ := ih (by omega) hj
      exact ⟨v,w,.ask e hv,hw⟩

theorem Trace.atIndex {r : Nat→Nat} {i j k : Nat} {t u : Term}
    (h : Trace r i t j u) (hk : i≤k) (hj : k≤j) :
    ∃ v, Trace r i t k v := by
  by_cases e : k=j
  · subst k; exact ⟨u,h⟩
  · obtain ⟨v,_,hv,_⟩ := h.atAsk hk (by omega)
    exact ⟨v,hv⟩

#print axioms Trace.atAsk
#print axioms Trace.atIndex
end NativeQuery.NativeStreamTrace