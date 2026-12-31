import ArithmeticCoding.FastPairing

/-! Arithmetic order bounds for the literal existing Cantor code.
Used by course-of-values recoders of finite syntax. -/
namespace Aperture.Batch

theorem encode_leLeft (a b : Nat) : a≤encode a b := by
  unfold encode
  have h := tri_lower (a+b)
  omega

theorem encode_leRight (a b : Nat) : b≤encode a b := by
  unfold encode
  omega

theorem tri_monotone (u v : Nat) (h : u≤v) : tri u≤tri v := by
  induction v with
  | zero =>
    have e : u=0 := by omega
    rw [e]
    exact Nat.le_refl _
  | succ v ih =>
    by_cases e : u=v+1
    · rw [e]
      exact Nat.le_refl _
    · have hh := ih (by omega)
      simp only [tri]
      omega

theorem encode_lt_of_sum_lt {a b x y : Nat} (h : a+b<x+y) :
    encode a b<encode x y := by
  have hs := tri_monotone (a+b+1) (x+y) (by omega)
  rw [tri] at hs
  unfold encode
  omega

theorem encode_mono {a b x y : Nat} (ha : a≤x) (hb : b≤y) : encode a b≤encode x y := by
  by_cases e : a+b=x+y
  · have ha' : a=x := by omega
    have hb' : b=y := by omega
    subst x y
    exact Nat.le_refl _
  · exact Nat.le_of_lt (encode_lt_of_sum_lt (by omega))

theorem encode_lt_left {a b x y : Nat} (ha : a<x) (hb : b≤y) : encode a b<encode x y :=
  encode_lt_of_sum_lt (by omega)

theorem encode_lt_right {a b x y : Nat} (ha : a≤x) (hb : b<y) : encode a b<encode x y :=
  encode_lt_of_sum_lt (by omega)

theorem decodeFast_leLeft (n : Nat) : (decodeFast n).1≤n := by
  have e := encode_leLeft (decodeFast n).1 (decodeFast n).2
  rwa [decodeFast_inverse] at e

theorem decodeFast_leRight (n : Nat) : (decodeFast n).2≤n := by
  have e := encode_leRight (decodeFast n).1 (decodeFast n).2
  rwa [decodeFast_inverse] at e

#print axioms encode_lt_of_sum_lt
#print axioms decodeFast_leLeft
#print axioms decodeFast_leRight
end Aperture.Batch
