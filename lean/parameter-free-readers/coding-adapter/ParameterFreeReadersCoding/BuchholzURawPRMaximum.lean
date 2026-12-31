import ParameterFreeReadersCoding.BuchholzURawPRParts

set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.Relative
open ParameterFreeReaders.Buchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
attribute [local instance] Classical.propDecidable

def maxScanStep : PR 3 :=
  let a : PR 3 := .proj 0
  let u : PR 3 := .proj 1
  let t : PR 3 := .proj 2
  chooseZero (three generatorPR t .zero u) a
    (chooseZero (two comparePR a u) a u)

def maxScanPR : PR 2 := .recN .zero maxScanStep

theorem maxScanStepExact (N t : Nat) :
    test maxScanPR (N+1) t =
      if uncode N∈G 0 (uncode t) ∧ LT (uncode (test maxScanPR N t)) (uncode N)
      then N else test maxScanPR N t := by
  classical
  change maxScanStep.eval (cons (test maxScanPR N t) (cons N (cons t Fin.elim0)))=_
  simp only [maxScanStep,runChoose,runTwo,runThree,generatorPRExact,comparePRExact]
  change (if (if uncode N∈G 0 (uncode t) then 1 else 0)=0 then test maxScanPR N t else if (if beforeCode (test maxScanPR N t) N=true then 1 else 0)=0 then test maxScanPR N t else N)=_
  by_cases h:uncode N∈G 0 (uncode t)
  · by_cases h':LT (uncode (test maxScanPR N t)) (uncode N)
    · have he:beforeCode (test maxScanPR N t) N=true:=(before_iff _ _).mpr h'
      simp [h,h',he]
    · have he:beforeCode (test maxScanPR N t) N=false:=by
        cases eq:beforeCode (test maxScanPR N t) N
        · rfl
        · exact False.elim (h' ((before_iff _ _).mp eq))
      simp [h,h',he]
  · simp [h]

theorem maxScanInvariant (N t : Nat) :
    (uncode (test maxScanPR N t)=.zero ∨ uncode (test maxScanPR N t)∈G 0 (uncode t)) ∧
    (∀ u<N,uncode u∈G 0 (uncode t)→
      uncode u=uncode (test maxScanPR N t) ∨ LT (uncode u) (uncode (test maxScanPR N t))) := by
  induction N with
  | zero=>exact ⟨Or.inl (by change uncode 0=.zero; rw [uncode]),fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ N ih=>
    rw [maxScanStepExact]
    split
    · rename_i h
      refine ⟨Or.inr h.1,?_⟩
      intro u hu hg
      by_cases he:u=N
      · subst u; exact Or.inl rfl
      · rcases ih.2 u (by omega) hg with e|e
        · exact Or.inr (e ▸ h.2)
        · exact Or.inr (trans e h.2)
    · rename_i h
      refine ⟨ih.1,?_⟩
      intro u hu hg
      by_cases he:u=N
      · subst u
        rcases trichotomy (uncode N) (uncode (test maxScanPR N t)) with e|e|e
        · exact Or.inr e
        · exact Or.inl e
        · exact False.elim (h ⟨hg,e⟩)
      · exact ih.2 _ (by omega) hg

def maxGPR : PR 1 := two maxScanPR (inc (.proj 0)) (.proj 0)

theorem maxGPRExact (t : Nat) :
    unary maxGPR t=code (maxWord (G 0 (uncode t))) := by
  unfold unary maxGPR
  simp only [runTwo,runInc]
  change test maxScanPR (t+1) t=_
  let w:=uncode (test maxScanPR (t+1) t)
  let z:=maxWord (G 0 (uncode t))
  have inv:=maxScanInvariant (t+1) t
  have h1 : w=z ∨ LT w z := by
    rcases inv.1 with e|e
    · change w=.zero at e
      rw [e]
      cases z with
      | zero=>exact Or.inl rfl
      | cons=>exact Or.inr LT.zero
    · exact maxWord_bounds _ _ e
  have h2 : z=w ∨ LT z w := by
    rcases maxWord_mem (G 0 (uncode t)) with e|e
    · change z=.zero at e
      rw [e]
      cases w with
      | zero=>exact Or.inl rfl
      | cons=>exact Or.inr LT.zero
    · have e' : z∈G 0 (uncode t):=e
      have h : code z<t := by simpa only [code_uncode] using code_G_lt 0 (uncode t) e'
      have hh:=inv.2 (code z) (Nat.lt_succ_of_lt h) (by simpa only [uncode_code] using e')
      simpa only [uncode_code] using hh
  have eq:w=z:=by
    rcases h1 with h|h
    · exact h
    · rcases h2 with e|e
      · exact e.symm
      · exact False.elim (irrefl w (trans h e))
  exact (code_uncode _).symm.trans (congrArg code eq)

def padPR : PR 2 :=
  three appendPR (.proj 0) (.proj 1) (one maxGPR (nodePR (.proj 0) (.proj 1) .zero))

theorem padPRExact (i a : Nat) : test padPR i a=code (rawPad i (uncode a)) := by
  unfold padPR test
  simp only [runThree,runOne,nodePR,runInc,runPair]
  change eval3 appendPR i a (unary maxGPR (encode i (encode a 0)+1))=_
  rw [appendPRExact,maxGPRExact,uncode_code]
  have h : encode i (encode a 0)+1=code (D i (uncode a)):=by simp [code,D,code_uncode]
  rw [h,uncode_code]
  rfl

#print axioms maxGPRExact
#print axioms padPRExact
end ParameterFreeReaders.Buchholz.Relative
