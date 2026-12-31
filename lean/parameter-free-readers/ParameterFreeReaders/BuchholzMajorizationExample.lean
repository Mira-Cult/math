import ParameterFreeReaders.BuchholzMajorization

namespace ParameterFreeReaders.Buchholz

namespace Example

def head : Nat → SourceHead Nat
  | 0 => .axiom
  | n+1 => .repetition n

def zeroWitness : Majorizer Nat head oneTerm 0 :=
  majorizerBuild (.axiom 0 rfl (by intro h; cases h))

def oneWitness : Majorizer Nat head (highSeed 0) 1 :=
  majorizerBuild (.repetition 1 0 rfl oneTerm
    (.step (numericSeedBranch 0) (.same _)) (by intro h; cases h) zeroWitness)

def weakOne : Majorizer Nat head (D 0 (highSeed 0)) 1 :=
  majorizerBuild (.weaken 1 (highSeed 0)
    (.step (defaultRestricted (by intro h; cases h)) (.same _))
    (by intro h; cases h) oneWitness)

def actualChild : ActualMajorizerChild Nat head (D 0 (highSeed 0)) 0 :=
  repetitionChild rfl weakOne

-- A concrete executable view: weakening is stripped, repetition is
-- retained, and the returned path records both actual numerical steps.
#eval actualChild.b
#eval actualChild.path.indices

#print axioms actualChild

end Example
end ParameterFreeReaders.Buchholz
