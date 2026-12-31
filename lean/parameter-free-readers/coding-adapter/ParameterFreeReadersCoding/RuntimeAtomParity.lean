import ParameterFreeReadersCoding.RuntimeAtomPR
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.KB ParameterFreeReaders.Numeric

theorem andBitExact {n : Nat} (p q : PR n) (v : Fin n→Nat) :
    (andBit p q).eval v=if p.eval v=0 then 0 else q.eval v :=
  runChoose _ _ _ _

private theorem bitAndOne (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then if Q then 1 else 0 else 0)=1 ↔ P ∧ Q := by
  by_cases hp:P <;> by_cases hq:Q <;> simp [hp,hq]

theorem runtimeExtraPRExact (history : PR 2) (p : PR 3) (s : Nat) (xs : List Nat) :
    (runtimeExtraPR history p s xs.length).eval (fun j=>xs[j.val]?.getD 0)=1 ↔
      runtimeExtra history p s xs=true := by
  cases s with
  | zero=>
    cases xs with
    | nil=>
      simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
    | cons a xs=>
      cases xs with
      | nil=>
        simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
      | cons b xs=>
        cases xs with
        | nil=>
          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
        | cons c xs=>
          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
  | succ s=>
    cases s with
    | zero=>
      cases xs with
      | nil=>
        simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
      | cons a xs=>
        cases xs with
        | nil=>
          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
        | cons b xs=>
          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
    | succ s=>
      cases s with
      | zero=>
        simp [runtimeExtraPR,runtimeExtra]
      | succ s=>
        cases s with
        | zero=>
          cases xs with
          | nil=>
            simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
          | cons a xs=>
            cases xs with
            | nil=>
              simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
            | cons b xs=>
              simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
        | succ s=>
          cases s with
          | zero=>
            simp [runtimeExtraPR,runtimeExtra]
          | succ s=>
            cases s with
            | zero=>
              cases xs with
              | nil=>
                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
              | cons a xs=>
                cases xs with
                | nil=>
                  simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                | cons b xs=>
                  simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
            | succ s=>
              cases s with
              | zero=>
                simp [runtimeExtraPR,runtimeExtra]
              | succ s=>
                cases s with
                | zero=>
                  cases xs with
                  | nil=>
                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                  | cons a xs=>
                    cases xs with
                    | nil=>
                      simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                    | cons b xs=>
                      cases xs with
                      | nil=>
                        simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                      | cons c xs=>
                        cases xs with
                        | nil=>
                          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                        | cons d xs=>
                          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                | succ s=>
                  cases s with
                  | zero=>
                    simp [runtimeExtraPR,runtimeExtra]
                  | succ s=>
                    cases s with
                    | zero=>
                      cases xs with
                      | nil=>
                        simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                      | cons a xs=>
                        cases xs with
                        | nil=>
                          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                        | cons b xs=>
                          cases xs with
                          | nil=>
                            simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                          | cons c xs=>
                            cases xs with
                            | nil=>
                              simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                            | cons d xs=>
                              cases xs with
                              | nil=>
                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                              | cons e xs=>
                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                    | succ s=>
                      cases s with
                      | zero=>
                        simp [runtimeExtraPR,runtimeExtra]
                      | succ s=>
                        cases s with
                        | zero=>
                          cases xs with
                          | nil=>
                            simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                          | cons a xs=>
                            cases xs with
                            | nil=>
                              simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                            | cons b xs=>
                              cases xs with
                              | nil=>
                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                              | cons c xs=>
                                cases xs with
                                | nil=>
                                  simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                | cons d xs=>
                                  cases xs with
                                  | nil=>
                                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                  | cons e xs=>
                                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                        | succ s=>
                          cases s with
                          | zero=>
                            simp [runtimeExtraPR,runtimeExtra]
                          | succ s=>
                            cases s with
                            | zero=>
                              cases xs with
                              | nil=>
                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                              | cons a xs=>
                                cases xs with
                                | nil=>
                                  simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                | cons b xs=>
                                  cases xs with
                                  | nil=>
                                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                  | cons c xs=>
                                    cases xs with
                                    | nil=>
                                      simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                    | cons d xs=>
                                      simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                            | succ s=>
                              cases s with
                              | zero=>
                                simp [runtimeExtraPR,runtimeExtra]
                              | succ s=>
                                cases s with
                                | zero=>
                                  cases xs with
                                  | nil=>
                                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                  | cons a xs=>
                                    cases xs with
                                    | nil=>
                                      simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                    | cons b xs=>
                                      cases xs with
                                      | nil=>
                                        simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                      | cons c xs=>
                                        cases xs with
                                        | nil=>
                                          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                        | cons d xs=>
                                          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                | succ s=>
                                  cases s with
                                  | zero=>
                                    simp [runtimeExtraPR,runtimeExtra]
                                  | succ s=>
                                    cases s with
                                    | zero=>
                                      cases xs with
                                      | nil=>
                                        simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                      | cons a xs=>
                                        cases xs with
                                        | nil=>
                                          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                        | cons b xs=>
                                          cases xs with
                                          | nil=>
                                            simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                          | cons c xs=>
                                            simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                    | succ s=>
                                      cases s with
                                      | zero=>
                                        simp [runtimeExtraPR,runtimeExtra]
                                      | succ s=>
                                        cases s with
                                        | zero=>
                                          cases xs with
                                          | nil=>
                                            simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                          | cons a xs=>
                                            cases xs with
                                            | nil=>
                                              simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                            | cons b xs=>
                                              cases xs with
                                              | nil=>
                                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                              | cons c xs=>
                                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                        | succ s=>
                                          cases s with
                                          | zero=>
                                            simp [runtimeExtraPR,runtimeExtra]
                                          | succ s=>
                                            cases s with
                                            | zero=>
                                              cases xs with
                                              | nil=>
                                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                              | cons a xs=>
                                                cases xs with
                                                | nil=>
                                                  simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                | cons b xs=>
                                                  cases xs with
                                                  | nil=>
                                                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> exact bitAndOne _ _
                                                  | cons c xs=>
                                                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                            | succ s=>
                                              cases s with
                                              | zero=>
                                                simp [runtimeExtraPR,runtimeExtra]
                                              | succ s=>
                                                cases s with
                                                | zero=>
                                                  cases xs with
                                                  | nil=>
                                                    simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                  | cons a xs=>
                                                    cases xs with
                                                    | nil=>
                                                      simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                    | cons b xs=>
                                                      cases xs with
                                                      | nil=>
                                                        simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                      | cons c xs=>
                                                        cases xs with
                                                        | nil=>
                                                          simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                        | cons d xs=>
                                                          cases xs with
                                                          | nil=>
                                                            simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                          | cons e xs=>
                                                            cases xs with
                                                            | nil=>
                                                              simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                            | cons f xs=>
                                                              cases xs with
                                                              | nil=>
                                                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                              | cons g xs=>
                                                                simp [runtimeExtraPR,runtimeExtra,eqBitExact,ltBitExact,andBitExact,argPRExact,packPRListExact,atPRExact,runTwo,runInc,runConstant] <;> simp [argPR,PR.eval] <;> first | rfl | (split <;> simp_all)
                                                | succ s=>
                                                  simp [runtimeExtraPR,runtimeExtra]


#print axioms runtimeExtraPRExact
end ParameterFreeReaders.Buchholz.ID.Candidates
