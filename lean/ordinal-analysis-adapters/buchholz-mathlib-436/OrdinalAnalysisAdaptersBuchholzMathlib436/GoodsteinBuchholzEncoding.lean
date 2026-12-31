import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinIndexOne
import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinA4Map
set_option autoImplicit false
namespace OrdinalAnalysis.HereditaryGoodstein
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
abbrev OneArg := CutArg 1
def enc : Tree OneArg→Term
  | .nil=>.zero
  | .cons a x t=>.cons 1 (.cons 1 (enc a) (D 0 x.val)) (enc t)
theorem encBefore {a b : Tree OneArg} (h : Before cutLT a b) : LT (enc a) (enc b) := by
  induction h with
  | nil=>exact .zero
  | exp _ ih=>exact .arg (.arg ih)
  | coeff h=>exact .arg (.tail (.arg h))
  | tail _ ih=>exact .tail ih

theorem encBounded (t : Tree OneArg) : Bounded 1 (enc t) := by
  induction t with
  | nil=>trivial
  | cons a x t ia it=>exact ⟨by decide,⟨by decide,ia,⟨by decide,x.property.2,trivial⟩⟩,it⟩

theorem encLegal {t : Tree OneArg} (h : Legal cutLT t) : ParameterFreeReaders.Buchholz.Legal (enc t) := by
  induction h with
  | nil=>trivial
  | @cons a t x ha ht hb ia it=>
    have hp : ParameterFreeReaders.Buchholz.Legal (.cons 1 (enc a) (D 0 x.val)) :=
      ⟨ia,x.property.1,legalOneO _ ia (encBounded a),Or.inl (by decide)⟩
    refine ⟨hp,it,legalOneO _ hp (by exact ⟨by decide,encBounded a,⟨by decide,x.property.2,trivial⟩⟩),?_⟩
    cases t with
    | nil=>trivial
    | cons b y z=>
      exact Or.inr ⟨rfl,Or.inl (.arg (encBefore hb))⟩

theorem encSupport (t : Tree OneArg) (x : OneArg) (h : x∈support t) : x.val∈ParameterFreeReaders.Buchholz.G 0 (enc t) := by
  induction t with
  | nil=>simp [support] at h
  | cons a y t ia it=>
    simp only [support,List.mem_append,List.mem_cons] at h
    rcases h with h|rfl|h
    · simp [enc,ParameterFreeReaders.Buchholz.G,D,ia h]
    · simp [enc,ParameterFreeReaders.Buchholz.G,D]
    · simp [enc,ParameterFreeReaders.Buchholz.G,D,it h]

theorem encGenerators (t : Tree OneArg) (q : Term) (h : q∈ParameterFreeReaders.Buchholz.G 0 (enc t)) :
    q∈ParameterFreeReaders.Buchholz.G 1 (enc t) ∨ ∃ x∈support t, q=x.val ∨ q∈ParameterFreeReaders.Buchholz.G 0 x.val := by
  induction t with
  | nil=>simp [enc,ParameterFreeReaders.Buchholz.G] at h
  | cons a x t ia it=>
    simp only [enc,ParameterFreeReaders.Buchholz.G,D,Nat.not_lt_zero,ite_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ((rfl|((rfl|h)|(rfl|h)))|h)
    · exact Or.inl (by simp [enc,ParameterFreeReaders.Buchholz.G,D])
    · exact Or.inl (by simp [enc,ParameterFreeReaders.Buchholz.G,D])
    · rcases ia h with e|⟨y,hy,e⟩
      · exact Or.inl (by simp [enc,ParameterFreeReaders.Buchholz.G,D,e])
      · exact Or.inr ⟨y,by simp [support,hy],e⟩
    · exact Or.inr ⟨x,by simp [support],Or.inl rfl⟩
    · exact Or.inr ⟨x,by simp [support],Or.inr h⟩
    · rcases it h with e|⟨y,hy,e⟩
      · exact Or.inl (by simp [enc,ParameterFreeReaders.Buchholz.G,D,e])
      · exact Or.inr ⟨y,by simp [support,hy],e⟩

#print axioms encLegal
#print axioms encGenerators
end OrdinalAnalysis.HereditaryGoodstein
