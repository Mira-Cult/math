import PAKit.ObjectConSyntax1

/-!
# Bridge from `StairCore.ObjectCon.allRows` to `PAKit.Buchholz` Syntax Predicates (Part 2)

Exports `TermBelow 800` (with `21 ∉ vars`) `allRows_slot_*`, `allRows_gPRow_isFormO`,
`row_gP_isFormO`, and `allRows_premise_*` projection theorems with zero freshness assumptions on `Γ`.
-/
namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel
open StairCore.ObjectCon (slot row premise clauseAt allRows syntaxClauses hilbertClauses clauses
  railB railC gT gF gST gSF gNT gNF gS gP shift shiftTest CExpr Goal Clause Test
  tv tz ts ta tm eqn ltn imp neg all orN andN iffN bottom nz)
open StairCore.ObjectConPA (capTerm)

set_option autoImplicit false

/-! ## 4. Exported `allRows` Projection Theorems (`TermBelow 800`, Zero Freshness on `Γ`) -/

/-- Specialize `allRows_syntaxRowOk` at any term `i` (`TermBelow 790`, `21 ∉ i.vars`) with `i < S v0`. -/
theorem allRows_syntaxRowOk_at {Γ : List Form} {i : Term}
    (hi : TermBelow 790 i) (hi21 : 21 ∉ i.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0)))) :
    Prov Γ (SyntaxRowOk i) := by
  have h1 := bAllE 11 (.succ (.var 0)) i (SyntaxRowOk (.var 11)) (by simp [Term.vars])
    (syntaxRowOk_safe hi hi21)
    (cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_syntaxRowOk))
    hLt
  rw [syntaxRowOk_subst (by omega) (by omega) (by omega)] at h1
  simpa [Term.subst] using h1

private theorem allRows_ok1_closed :
    Prov [allRows] (.all 906 (.all 907 (.imp (.lt (.var 906) (.succ (.var 0)))
      (.imp (slot 0 (.var 906) (.num 1)) (.imp (slot 1 (.var 906) (.var 907)) (IsTermO (.var 907))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.imp (.lt (.var 11) (.succ (.var 0)))
      (.imp (slot 0 (.var 11) (.num 1)) (.imp (slot 1 (.var 11) (.var 12)) (IsTermO (.var 12))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (use_syntaxRowOk_1 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)))
      (weakHead assumeHead) assumeHead)))))
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_)
  have h1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
    safe_of_boundIn_above (isTermO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩⟩⟩⟩)
  simp only [Form.subst, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), ND.term_subst_num,
    isTermO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega] at h1
  have h2 := allE' h1 (.var 907) ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
    safe_of_boundIn_above (isTermO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩⟩⟩
  simp only [Form.subst, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), ND.term_subst_num,
    isTermO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at h2
  exact h2

theorem allRows_slot_isTermO {Γ : List Form} {i a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 1))) (h1 : Prov Γ (slot 1 i a)) : Prov Γ (IsTermO a) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok1_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, safe_of_boundIn_below (isTermO_boundIn _) hi⟩⟩⟩⟩)
  simp only [Form.subst, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), ND.term_subst_num,
    isTermO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 a ⟨trivial, ⟨slot_safe ha21, ⟨slot_safe ha21, safe_of_boundIn_below (isTermO_boundIn _) ha⟩⟩⟩
  simp only [Form.subst, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), ND.term_subst_num,
    isTermO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, term_subst_of_not_free i 907 a (termBelow_not_mem hi (by omega))] at q2
  exact impE (impE (impE q2 hLt) h0) h1

private theorem allRows_ok2_closed :
    Prov [allRows] (.all 906 (.all 907 (.imp (.lt (.var 906) (.succ (.var 0)))
      (.imp (slot 0 (.var 906) (.num 2)) (.imp (slot 1 (.var 906) (.var 907)) (IsFormO (.var 907))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.imp (.lt (.var 11) (.succ (.var 0)))
      (.imp (slot 0 (.var 11) (.num 2)) (.imp (slot 1 (.var 11) (.var 12)) (IsFormO (.var 12))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (use_syntaxRowOk_2 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)))
      (weakHead assumeHead) assumeHead)))))
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_)
  have h1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
    safe_of_boundIn_above (isFormO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩⟩⟩⟩)
  simp only [Form.subst, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega] at h1
  have h2 := allE' h1 (.var 907) ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
    safe_of_boundIn_above (isFormO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩⟩⟩
  simp only [Form.subst, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at h2
  exact h2

theorem allRows_slot_isFormO {Γ : List Form} {i a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 2))) (h1 : Prov Γ (slot 1 i a)) : Prov Γ (IsFormO a) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok2_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, safe_of_boundIn_below (isFormO_boundIn _) hi⟩⟩⟩⟩)
  simp only [Form.subst, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 a ⟨trivial, ⟨slot_safe ha21, ⟨slot_safe ha21, safe_of_boundIn_below (isFormO_boundIn _) ha⟩⟩⟩
  simp only [Form.subst, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, term_subst_of_not_free i 907 a (termBelow_not_mem hi (by omega))] at q2
  exact impE (impE (impE q2 hLt) h0) h1

private theorem allRows_ok8_closed :
    Prov [allRows] (.all 906 (.all 907 (.imp (.lt (.var 906) (.succ (.var 0)))
      (.imp (slot 0 (.var 906) (.num 8)) (.imp (slot 1 (.var 906) (.var 907)) (IsFormO (.var 907))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.imp (.lt (.var 11) (.succ (.var 0)))
      (.imp (slot 0 (.var 11) (.num 8)) (.imp (slot 1 (.var 11) (.var 12)) (IsFormO (.var 12))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (use_syntaxRowOk_8 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)))
      (weakHead assumeHead) assumeHead)))))
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_)
  have h1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
    safe_of_boundIn_above (isFormO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩⟩⟩⟩)
  simp only [Form.subst, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega] at h1
  have h2 := allE' h1 (.var 907) ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
    safe_of_boundIn_above (isFormO_boundIn _) (fun _ hz => by simp [Term.vars] at hz; omega)⟩⟩⟩
  simp only [Form.subst, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at h2
  exact h2

/-- Every Hilbert proof row (`gPRow i p`) under `allRows` with `i < S v0` satisfies `IsFormO p`. -/
theorem allRows_gPRow_isFormO {Γ : List Form} {i p : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars) (hp : TermBelow 800 p) (hp21 : 21 ∉ p.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (hGP : Prov Γ (gPRow i p)) : Prov Γ (IsFormO p) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok8_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, safe_of_boundIn_below (isFormO_boundIn _) hi⟩⟩⟩⟩)
  simp only [Form.subst, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 p ⟨trivial, ⟨slot_safe hp21, ⟨slot_safe hp21, safe_of_boundIn_below (isFormO_boundIn _) hp⟩⟩⟩
  simp only [Form.subst, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), ND.term_subst_num,
    isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, term_subst_of_not_free i 907 p (termBelow_not_mem hi (by omega))] at q2
  exact impE (impE (impE q2 hLt) (andEL hGP)) (andER hGP)

/-- Every `row i (gP a)` under `allRows` with `i < S v0` satisfies `IsFormO (shift 12 a)`. -/
theorem row_gP_isFormO {Γ : List Form} {i : Term} {a : CExpr}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars) (ha : TermBelow 800 (shift 12 a)) (ha21 : 21 ∉ (shift 12 a).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (hRow : Prov Γ (row i (gP a))) : Prov Γ (IsFormO (shift 12 a)) :=
  allRows_gPRow_isFormO hi hi21 ha ha21 hAll hLt (row_gP_to_gPRow hRow)

private theorem allRows_ok3_closed :
    Prov [allRows] (.all 906 (.all 907 (.all 908 (.all 909 (.all 910
      (.imp (.lt (.var 906) (.succ (.var 0)))
        (.imp (slot 0 (.var 906) (.num 3)) (.imp (slot 1 (.var 906) (.var 907)) (.imp (slot 2 (.var 906) (.var 908))
          (.imp (slot 3 (.var 906) (.var 909)) (.imp (slot 4 (.var 906) (.var 910))
            (.and (SubstTO (.var 907) (.var 908) (.var 909) (.var 910))
              (.and (IsTermO (.var 908)) (.and (IsTermO (.var 909)) (IsTermO (.var 910)))))))))))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.all 13 (.all 14 (.all 15
      (.imp (.lt (.var 11) (.succ (.var 0)))
        (.imp (slot 0 (.var 11) (.num 3)) (.imp (slot 1 (.var 11) (.var 12)) (.imp (slot 2 (.var 11) (.var 13))
          (.imp (slot 3 (.var 11) (.var 14)) (.imp (slot 4 (.var 11) (.var 15))
            (.and (SubstTO (.var 12) (.var 13) (.var 14) (.var 15))
              (.and (IsTermO (.var 13)) (.and (IsTermO (.var 14)) (IsTermO (.var 15)))))))))))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 13 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 14 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 15 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (impI (impI (impI (use_syntaxRowOk_3 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars]) (tbV8 13) (by simp [Term.vars])
      (tbV8 14) (by simp [Term.vars]) (tbV8 15) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)))))))))))
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 908 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 909 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 910 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_))))
  have e1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 906 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _,
          hsfA 906 (by omega) _ (isTermO_boundIn _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), slot2_subst 11 (by omega) (by omega), slot3_subst 11 (by omega) (by omega), slot4_subst 11 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 11) (Or.inl (by omega)), isTermO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega, show (13 : Nat) ≠ 11 by omega, show (14 : Nat) ≠ 11 by omega, show (15 : Nat) ≠ 11 by omega] at e1
  have e2 := allE' e1 (.var 907) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 907 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _,
          hsfA 907 (by omega) _ (isTermO_boundIn _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), slot2_subst 12 (by omega) (by omega), slot3_subst 12 (by omega) (by omega), slot4_subst 12 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 12) (Or.inl (by omega)), isTermO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (13 : Nat) ≠ 12 by omega, show (14 : Nat) ≠ 12 by omega, show (15 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at e2
  have e3 := allE' e2 (.var 908) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 908 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _,
          hsfA 908 (by omega) _ (isTermO_boundIn _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 13 (by omega) (by omega), slot1_subst 13 (by omega) (by omega), slot2_subst 13 (by omega) (by omega), slot3_subst 13 (by omega) (by omega), slot4_subst 13 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 13) (Or.inl (by omega)), isTermO_subst (x := 13) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 13 by omega, show (14 : Nat) ≠ 13 by omega, show (15 : Nat) ≠ 13 by omega, show (906 : Nat) ≠ 13 by omega, show (907 : Nat) ≠ 13 by omega] at e3
  have e4 := allE' e3 (.var 909) (Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 909 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 909 (by omega) _ (isTermO_boundIn _) _,
          hsfA 909 (by omega) _ (isTermO_boundIn _) _, hsfA 909 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 14 (by omega) (by omega), slot1_subst 14 (by omega) (by omega), slot2_subst 14 (by omega) (by omega), slot3_subst 14 (by omega) (by omega), slot4_subst 14 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 14) (Or.inl (by omega)), isTermO_subst (x := 14) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 14 by omega, show (15 : Nat) ≠ 14 by omega, show (906 : Nat) ≠ 14 by omega, show (907 : Nat) ≠ 14 by omega, show (908 : Nat) ≠ 14 by omega] at e4
  have e5 := allE' e4 (.var 910)
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 910 (by omega) _ (substTO_boundIn _ _ _ _) _, hsfA 910 (by omega) _ (isTermO_boundIn _) _,
          hsfA 910 (by omega) _ (isTermO_boundIn _) _, hsfA 910 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 15 (by omega) (by omega), slot1_subst 15 (by omega) (by omega), slot2_subst 15 (by omega) (by omega), slot3_subst 15 (by omega) (by omega), slot4_subst 15 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 15) (Or.inl (by omega)), isTermO_subst (x := 15) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 15 by omega, show (906 : Nat) ≠ 15 by omega, show (907 : Nat) ≠ 15 by omega, show (908 : Nat) ≠ 15 by omega, show (909 : Nat) ≠ 15 by omega] at e5
  exact e5

theorem allRows_slot_substTO_full {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 800 b) (hb21 : 21 ∉ b.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 3))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b)) :
    Prov Γ (.and (SubstTO x w a b) (.and (IsTermO w) (.and (IsTermO a) (IsTermO b)))) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok3_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega),
    ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21,
      ⟨safe_of_boundIn_below (substTO_boundIn _ _ _ _) hi, safe_of_boundIn_below (isTermO_boundIn _) hi,
        safe_of_boundIn_below (isTermO_boundIn _) hi, safe_of_boundIn_below (isTermO_boundIn _) hi⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), slot3_subst 906 (by omega) (by omega), slot4_subst 906 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 x (Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨trivial, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21,
      ⟨safe_of_boundIn_below (substTO_boundIn _ _ _ _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx,
        safe_of_boundIn_below (isTermO_boundIn _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), slot3_subst 907 (by omega) (by omega), slot4_subst 907 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    term_subst_of_not_free i 907 x (termBelow_not_mem hi (by omega))] at q2
  have q3 := allE' q2 w (Or.inr ⟨termBelow_not_mem hw (by omega), Or.inr ⟨termBelow_not_mem hw (by omega),
    ⟨trivial, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21,
      ⟨safe_of_boundIn_below (substTO_boundIn _ _ _ _) hw, safe_of_boundIn_below (isTermO_boundIn _) hw,
        safe_of_boundIn_below (isTermO_boundIn _) hw, safe_of_boundIn_below (isTermO_boundIn _) hw⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), slot3_subst 908 (by omega) (by omega), slot4_subst 908 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 908) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 908 by omega, show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega,
    term_subst_of_not_free i 908 w (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 w (termBelow_not_mem hx (by omega))] at q3
  have q4 := allE' q3 a (Or.inr ⟨termBelow_not_mem ha (by omega),
    ⟨trivial, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21,
      ⟨safe_of_boundIn_below (substTO_boundIn _ _ _ _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha,
        safe_of_boundIn_below (isTermO_boundIn _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 909 (by omega) (by omega), slot1_subst 909 (by omega) (by omega), slot2_subst 909 (by omega) (by omega), slot3_subst 909 (by omega) (by omega), slot4_subst 909 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 909) (Or.inr (by omega)), isTermO_subst (x := 909) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 909 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free i 909 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 909 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 909 a (termBelow_not_mem hw (by omega))] at q4
  have q5 := allE' q4 b
    ⟨trivial, ⟨slot_safe hb21, ⟨slot_safe hb21, ⟨slot_safe hb21, ⟨slot_safe hb21, ⟨slot_safe hb21,
      ⟨safe_of_boundIn_below (substTO_boundIn _ _ _ _) hb, safe_of_boundIn_below (isTermO_boundIn _) hb,
        safe_of_boundIn_below (isTermO_boundIn _) hb, safe_of_boundIn_below (isTermO_boundIn _) hb⟩⟩⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 910 (by omega) (by omega), slot1_subst 910 (by omega) (by omega), slot2_subst 910 (by omega) (by omega), slot3_subst 910 (by omega) (by omega), slot4_subst 910 (by omega) (by omega), ND.term_subst_num,
    substTO_subst (z := 910) (Or.inr (by omega)), isTermO_subst (x := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 910 by omega,
    term_subst_of_not_free i 910 b (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 910 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 910 b (termBelow_not_mem hw (by omega)), term_subst_of_not_free a 910 b (termBelow_not_mem ha (by omega))] at q5
  exact impE (impE (impE (impE (impE (impE q5 hLt) h0) h1) h2) h3) h4

theorem allRows_slot_substTO {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 800 b) (hb21 : 21 ∉ b.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 3))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b)) : Prov Γ (SubstTO x w a b) :=
  andEL (allRows_slot_substTO_full hi hi21 hx hx21 hw hw21 ha ha21 hb hb21 hAll hLt h0 h1 h2 h3 h4)

private theorem allRows_ok4_closed :
    Prov [allRows] (.all 906 (.all 907 (.all 908 (.all 909 (.all 910
      (.imp (.lt (.var 906) (.succ (.var 0)))
        (.imp (slot 0 (.var 906) (.num 4)) (.imp (slot 1 (.var 906) (.var 907)) (.imp (slot 2 (.var 906) (.var 908))
          (.imp (slot 3 (.var 906) (.var 909)) (.imp (slot 4 (.var 906) (.var 910))
            (.and (SubstFO (.var 907) (.var 908) (.var 909) (.var 910))
              (.and (IsTermO (.var 908)) (.and (IsFormO (.var 909)) (IsFormO (.var 910)))))))))))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.all 13 (.all 14 (.all 15
      (.imp (.lt (.var 11) (.succ (.var 0)))
        (.imp (slot 0 (.var 11) (.num 4)) (.imp (slot 1 (.var 11) (.var 12)) (.imp (slot 2 (.var 11) (.var 13))
          (.imp (slot 3 (.var 11) (.var 14)) (.imp (slot 4 (.var 11) (.var 15))
            (.and (SubstFO (.var 12) (.var 13) (.var 14) (.var 15))
              (.and (IsTermO (.var 13)) (.and (IsFormO (.var 14)) (IsFormO (.var 15)))))))))))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 13 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 14 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 15 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (impI (impI (impI (use_syntaxRowOk_4 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars]) (tbV8 13) (by simp [Term.vars])
      (tbV8 14) (by simp [Term.vars]) (tbV8 15) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead)))
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)))))))))))
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 908 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 909 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 910 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_))))
  have e1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 906 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _,
          hsfA 906 (by omega) _ (isFormO_boundIn _) _, hsfA 906 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), slot2_subst 11 (by omega) (by omega), slot3_subst 11 (by omega) (by omega), slot4_subst 11 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 11) (Or.inl (by omega)), isTermO_subst (x := 11) (Or.inl (by omega)), isFormO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega, show (13 : Nat) ≠ 11 by omega, show (14 : Nat) ≠ 11 by omega, show (15 : Nat) ≠ 11 by omega] at e1
  have e2 := allE' e1 (.var 907) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 907 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _,
          hsfA 907 (by omega) _ (isFormO_boundIn _) _, hsfA 907 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), slot2_subst 12 (by omega) (by omega), slot3_subst 12 (by omega) (by omega), slot4_subst 12 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 12) (Or.inl (by omega)), isTermO_subst (x := 12) (Or.inl (by omega)), isFormO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (13 : Nat) ≠ 12 by omega, show (14 : Nat) ≠ 12 by omega, show (15 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at e2
  have e3 := allE' e2 (.var 908) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 908 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _,
          hsfA 908 (by omega) _ (isFormO_boundIn _) _, hsfA 908 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 13 (by omega) (by omega), slot1_subst 13 (by omega) (by omega), slot2_subst 13 (by omega) (by omega), slot3_subst 13 (by omega) (by omega), slot4_subst 13 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 13) (Or.inl (by omega)), isTermO_subst (x := 13) (Or.inl (by omega)), isFormO_subst (x := 13) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 13 by omega, show (14 : Nat) ≠ 13 by omega, show (15 : Nat) ≠ 13 by omega, show (906 : Nat) ≠ 13 by omega, show (907 : Nat) ≠ 13 by omega] at e3
  have e4 := allE' e3 (.var 909) (Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 909 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 909 (by omega) _ (isTermO_boundIn _) _,
          hsfA 909 (by omega) _ (isFormO_boundIn _) _, hsfA 909 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 14 (by omega) (by omega), slot1_subst 14 (by omega) (by omega), slot2_subst 14 (by omega) (by omega), slot3_subst 14 (by omega) (by omega), slot4_subst 14 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 14) (Or.inl (by omega)), isTermO_subst (x := 14) (Or.inl (by omega)), isFormO_subst (x := 14) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 14 by omega, show (15 : Nat) ≠ 14 by omega, show (906 : Nat) ≠ 14 by omega, show (907 : Nat) ≠ 14 by omega, show (908 : Nat) ≠ 14 by omega] at e4
  have e5 := allE' e4 (.var 910)
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
        ⟨hsfA 910 (by omega) _ (substFO_boundIn _ _ _ _) _, hsfA 910 (by omega) _ (isTermO_boundIn _) _,
          hsfA 910 (by omega) _ (isFormO_boundIn _) _, hsfA 910 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 15 (by omega) (by omega), slot1_subst 15 (by omega) (by omega), slot2_subst 15 (by omega) (by omega), slot3_subst 15 (by omega) (by omega), slot4_subst 15 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 15) (Or.inl (by omega)), isTermO_subst (x := 15) (Or.inl (by omega)), isFormO_subst (x := 15) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 15 by omega, show (906 : Nat) ≠ 15 by omega, show (907 : Nat) ≠ 15 by omega, show (908 : Nat) ≠ 15 by omega, show (909 : Nat) ≠ 15 by omega] at e5
  exact e5

theorem allRows_slot_substFO_full {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 800 b) (hb21 : 21 ∉ b.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 4))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b)) :
    Prov Γ (.and (SubstFO x w a b) (.and (IsTermO w) (.and (IsFormO a) (IsFormO b)))) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok4_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega),
    ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21,
      ⟨safe_of_boundIn_below (substFO_boundIn _ _ _ _) hi, safe_of_boundIn_below (isTermO_boundIn _) hi,
        safe_of_boundIn_below (isFormO_boundIn _) hi, safe_of_boundIn_below (isFormO_boundIn _) hi⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), slot3_subst 906 (by omega) (by omega), slot4_subst 906 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega, show (910 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 x (Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨trivial, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21,
      ⟨safe_of_boundIn_below (substFO_boundIn _ _ _ _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx,
        safe_of_boundIn_below (isFormO_boundIn _) hx, safe_of_boundIn_below (isFormO_boundIn _) hx⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), slot3_subst 907 (by omega) (by omega), slot4_subst 907 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega, show (910 : Nat) ≠ 907 by omega,
    term_subst_of_not_free i 907 x (termBelow_not_mem hi (by omega))] at q2
  have q3 := allE' q2 w (Or.inr ⟨termBelow_not_mem hw (by omega), Or.inr ⟨termBelow_not_mem hw (by omega),
    ⟨trivial, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21,
      ⟨safe_of_boundIn_below (substFO_boundIn _ _ _ _) hw, safe_of_boundIn_below (isTermO_boundIn _) hw,
        safe_of_boundIn_below (isFormO_boundIn _) hw, safe_of_boundIn_below (isFormO_boundIn _) hw⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), slot3_subst 908 (by omega) (by omega), slot4_subst 908 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 908) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 908 by omega, show (909 : Nat) ≠ 908 by omega, show (910 : Nat) ≠ 908 by omega,
    term_subst_of_not_free i 908 w (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 w (termBelow_not_mem hx (by omega))] at q3
  have q4 := allE' q3 a (Or.inr ⟨termBelow_not_mem ha (by omega),
    ⟨trivial, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21,
      ⟨safe_of_boundIn_below (substFO_boundIn _ _ _ _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha,
        safe_of_boundIn_below (isFormO_boundIn _) ha, safe_of_boundIn_below (isFormO_boundIn _) ha⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 909 (by omega) (by omega), slot1_subst 909 (by omega) (by omega), slot2_subst 909 (by omega) (by omega), slot3_subst 909 (by omega) (by omega), slot4_subst 909 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 909) (Or.inr (by omega)), isTermO_subst (x := 909) (Or.inr (by omega)), isFormO_subst (x := 909) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 909 by omega, show (910 : Nat) ≠ 909 by omega,
    term_subst_of_not_free i 909 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 909 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 909 a (termBelow_not_mem hw (by omega))] at q4
  have q5 := allE' q4 b
    ⟨trivial, ⟨slot_safe hb21, ⟨slot_safe hb21, ⟨slot_safe hb21, ⟨slot_safe hb21, ⟨slot_safe hb21,
      ⟨safe_of_boundIn_below (substFO_boundIn _ _ _ _) hb, safe_of_boundIn_below (isTermO_boundIn _) hb,
        safe_of_boundIn_below (isFormO_boundIn _) hb, safe_of_boundIn_below (isFormO_boundIn _) hb⟩⟩⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 910 (by omega) (by omega), slot1_subst 910 (by omega) (by omega), slot2_subst 910 (by omega) (by omega), slot3_subst 910 (by omega) (by omega), slot4_subst 910 (by omega) (by omega), ND.term_subst_num,
    substFO_subst (z := 910) (Or.inr (by omega)), isTermO_subst (x := 910) (Or.inr (by omega)), isFormO_subst (x := 910) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 910 by omega,
    term_subst_of_not_free i 910 b (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 910 b (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 910 b (termBelow_not_mem hw (by omega)), term_subst_of_not_free a 910 b (termBelow_not_mem ha (by omega))] at q5
  exact impE (impE (impE (impE (impE (impE q5 hLt) h0) h1) h2) h3) h4

theorem allRows_slot_substFO {Γ : List Form} {i x w a b : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars) (hb : TermBelow 800 b) (hb21 : 21 ∉ b.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 4))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w))
    (h3 : Prov Γ (slot 3 i a)) (h4 : Prov Γ (slot 4 i b)) : Prov Γ (SubstFO x w a b) :=
  andEL (allRows_slot_substFO_full hi hi21 hx hx21 hw hw21 ha ha21 hb hb21 hAll hLt h0 h1 h2 h3 h4)

private theorem allRows_ok5_closed :
    Prov [allRows] (.all 906 (.all 907 (.all 908
      (.imp (.lt (.var 906) (.succ (.var 0)))
        (.imp (slot 0 (.var 906) (.num 5)) (.imp (slot 1 (.var 906) (.var 907)) (.imp (slot 2 (.var 906) (.var 908))
          (.and (NotFreeTO (.var 907) (.var 908)) (IsTermO (.var 908)))))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.all 13
      (.imp (.lt (.var 11) (.succ (.var 0)))
        (.imp (slot 0 (.var 11) (.num 5)) (.imp (slot 1 (.var 11) (.var 12)) (.imp (slot 2 (.var 11) (.var 13))
          (.and (NotFreeTO (.var 12) (.var 13)) (IsTermO (.var 13)))))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 13 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (impI (use_syntaxRowOk_5 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars]) (tbV8 13) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)))))))
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 908 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_))
  have e1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 906 (by omega) _ (notFreeTO_boundIn _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), slot2_subst 11 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 11) (Or.inl (by omega)), isTermO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega, show (13 : Nat) ≠ 11 by omega] at e1
  have e2 := allE' e1 (.var 907) (Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 907 (by omega) _ (notFreeTO_boundIn _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), slot2_subst 12 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 12) (Or.inl (by omega)), isTermO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (13 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at e2
  have e3 := allE' e2 (.var 908)
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 908 (by omega) _ (notFreeTO_boundIn _ _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 13 (by omega) (by omega), slot1_subst 13 (by omega) (by omega), slot2_subst 13 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 13) (Or.inl (by omega)), isTermO_subst (x := 13) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 13 by omega, show (906 : Nat) ≠ 13 by omega, show (907 : Nat) ≠ 13 by omega] at e3
  exact e3

theorem allRows_slot_notFreeTO_full {Γ : List Form} {i x a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 5))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a)) :
    Prov Γ (.and (NotFreeTO x a) (IsTermO a)) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok5_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega),
    ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21,
      ⟨safe_of_boundIn_below (notFreeTO_boundIn _ _) hi, safe_of_boundIn_below (isTermO_boundIn _) hi⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 x (Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨trivial, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21,
      ⟨safe_of_boundIn_below (notFreeTO_boundIn _ _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free i 907 x (termBelow_not_mem hi (by omega))] at q2
  have q3 := allE' q2 a
    ⟨trivial, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21,
      ⟨safe_of_boundIn_below (notFreeTO_boundIn _ _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), ND.term_subst_num,
    notFreeTO_subst (z := 908) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 908 by omega,
    term_subst_of_not_free i 908 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega))] at q3
  exact impE (impE (impE (impE q3 hLt) h0) h1) h2

theorem allRows_slot_notFreeTO {Γ : List Form} {i x a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 5))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a)) :
    Prov Γ (NotFreeTO x a) :=
  andEL (allRows_slot_notFreeTO_full hi hi21 hx hx21 ha ha21 hAll hLt h0 h1 h2)

private theorem allRows_ok6_closed :
    Prov [allRows] (.all 906 (.all 907 (.all 908
      (.imp (.lt (.var 906) (.succ (.var 0)))
        (.imp (slot 0 (.var 906) (.num 6)) (.imp (slot 1 (.var 906) (.var 907)) (.imp (slot 2 (.var 906) (.var 908))
          (.and (NotFreeFO (.var 907) (.var 908)) (IsFormO (.var 908)))))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.all 13
      (.imp (.lt (.var 11) (.succ (.var 0)))
        (.imp (slot 0 (.var 11) (.num 6)) (.imp (slot 1 (.var 11) (.var 12)) (.imp (slot 2 (.var 11) (.var 13))
          (.and (NotFreeFO (.var 12) (.var 13)) (IsFormO (.var 13)))))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 13 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (impI (use_syntaxRowOk_6 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars]) (tbV8 13) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead assumeHead))))
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)))))))
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 908 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_))
  have e1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 906 (by omega) _ (notFreeFO_boundIn _ _) _, hsfA 906 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), slot2_subst 11 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 11) (Or.inl (by omega)), isFormO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega, show (13 : Nat) ≠ 11 by omega] at e1
  have e2 := allE' e1 (.var 907) (Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 907 (by omega) _ (notFreeFO_boundIn _ _) _, hsfA 907 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), slot2_subst 12 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 12) (Or.inl (by omega)), isFormO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (13 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at e2
  have e3 := allE' e2 (.var 908)
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 908 (by omega) _ (notFreeFO_boundIn _ _) _, hsfA 908 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 13 (by omega) (by omega), slot1_subst 13 (by omega) (by omega), slot2_subst 13 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 13) (Or.inl (by omega)), isFormO_subst (x := 13) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 13 by omega, show (906 : Nat) ≠ 13 by omega, show (907 : Nat) ≠ 13 by omega] at e3
  exact e3

theorem allRows_slot_notFreeFO_full {Γ : List Form} {i x a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 6))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a)) :
    Prov Γ (.and (NotFreeFO x a) (IsFormO a)) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok6_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega),
    ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21,
      ⟨safe_of_boundIn_below (notFreeFO_boundIn _ _) hi, safe_of_boundIn_below (isFormO_boundIn _) hi⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 906) (Or.inr (by omega)), isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 x (Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨trivial, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21,
      ⟨safe_of_boundIn_below (notFreeFO_boundIn _ _) hx, safe_of_boundIn_below (isFormO_boundIn _) hx⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 907) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, show (908 : Nat) ≠ 907 by omega,
    term_subst_of_not_free i 907 x (termBelow_not_mem hi (by omega))] at q2
  have q3 := allE' q2 a
    ⟨trivial, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21,
      ⟨safe_of_boundIn_below (notFreeFO_boundIn _ _) ha, safe_of_boundIn_below (isFormO_boundIn _) ha⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), ND.term_subst_num,
    notFreeFO_subst (z := 908) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 908 by omega,
    term_subst_of_not_free i 908 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 a (termBelow_not_mem hx (by omega))] at q3
  exact impE (impE (impE (impE q3 hLt) h0) h1) h2

theorem allRows_slot_notFreeFO {Γ : List Form} {i x a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 6))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i a)) :
    Prov Γ (NotFreeFO x a) :=
  andEL (allRows_slot_notFreeFO_full hi hi21 hx hx21 ha ha21 hAll hLt h0 h1 h2)

private theorem allRows_ok7_closed :
    Prov [allRows] (.all 906 (.all 907 (.all 908 (.all 909
      (.imp (.lt (.var 906) (.succ (.var 0)))
        (.imp (slot 0 (.var 906) (.num 7)) (.imp (slot 1 (.var 906) (.var 907)) (.imp (slot 2 (.var 906) (.var 908))
          (.imp (slot 3 (.var 906) (.var 909))
            (.and (SafeSubstO (.var 907) (.var 908) (.var 909)) (.and (IsTermO (.var 908)) (IsFormO (.var 909))))))))))))) := by
  have h11 : Prov [allRows] (.all 11 (.all 12 (.all 13 (.all 14
      (.imp (.lt (.var 11) (.succ (.var 0)))
        (.imp (slot 0 (.var 11) (.num 7)) (.imp (slot 1 (.var 11) (.var 12)) (.imp (slot 2 (.var 11) (.var 13))
          (.imp (slot 3 (.var 11) (.var 14))
            (.and (SafeSubstO (.var 12) (.var 13) (.var 14)) (.and (IsTermO (.var 13)) (IsFormO (.var 14))))))))))))) :=
    allI 11 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 12 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 13 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 14 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (impI (impI (impI (impI (impI (use_syntaxRowOk_7 (tbV790 11 (by omega)) (tbV8 12) (by simp [Term.vars]) (tbV8 13) (by simp [Term.vars])
      (tbV8 14) (by simp [Term.vars])
      (allRows_syntaxRowOk_at (tbV790 11 (by omega)) (by simp [Term.vars])
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead assumeHead)) (weakHead assumeHead) assumeHead)))))))))
  have hsfA : ∀ (v : Nat), 906 ≤ v → ∀ (f : Form), AllBoundIn 800 906 f → ∀ z, SafeSubst z (.var v) f :=
    fun v hv f hf _ => safe_of_boundIn_above hf (fun _ hz => by simp [Term.vars] at hz; omega)
  refine allI 906 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 907 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 908 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))
    (allI 909 (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _)) ?_)))
  have e1 := allE' h11 (.var 906) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 906 (by omega) _ (safeSubstO_boundIn _ _ _) _, hsfA 906 (by omega) _ (isTermO_boundIn _) _, hsfA 906 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 11 (by omega) (by omega), slot1_subst 11 (by omega) (by omega), slot2_subst 11 (by omega) (by omega), slot3_subst 11 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 11) (Or.inl (by omega)), isTermO_subst (x := 11) (Or.inl (by omega)), isFormO_subst (x := 11) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 11 by omega, show (12 : Nat) ≠ 11 by omega, show (13 : Nat) ≠ 11 by omega, show (14 : Nat) ≠ 11 by omega] at e1
  have e2 := allE' e1 (.var 907) (Or.inr ⟨by simp [Term.vars], Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 907 (by omega) _ (safeSubstO_boundIn _ _ _) _, hsfA 907 (by omega) _ (isTermO_boundIn _) _, hsfA 907 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 12 (by omega) (by omega), slot1_subst 12 (by omega) (by omega), slot2_subst 12 (by omega) (by omega), slot3_subst 12 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 12) (Or.inl (by omega)), isTermO_subst (x := 12) (Or.inl (by omega)), isFormO_subst (x := 12) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 12 by omega, show (13 : Nat) ≠ 12 by omega, show (14 : Nat) ≠ 12 by omega, show (906 : Nat) ≠ 12 by omega] at e2
  have e3 := allE' e2 (.var 908) (Or.inr ⟨by simp [Term.vars],
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 908 (by omega) _ (safeSubstO_boundIn _ _ _) _, hsfA 908 (by omega) _ (isTermO_boundIn _) _, hsfA 908 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 13 (by omega) (by omega), slot1_subst 13 (by omega) (by omega), slot2_subst 13 (by omega) (by omega), slot3_subst 13 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 13) (Or.inl (by omega)), isTermO_subst (x := 13) (Or.inl (by omega)), isFormO_subst (x := 13) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 13 by omega, show (14 : Nat) ≠ 13 by omega, show (906 : Nat) ≠ 13 by omega, show (907 : Nat) ≠ 13 by omega] at e3
  have e4 := allE' e3 (.var 909)
    ⟨trivial, ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]), ⟨slot_safe (by simp [Term.vars]),
      ⟨hsfA 909 (by omega) _ (safeSubstO_boundIn _ _ _) _, hsfA 909 (by omega) _ (isTermO_boundIn _) _, hsfA 909 (by omega) _ (isFormO_boundIn _) _⟩⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 14 (by omega) (by omega), slot1_subst 14 (by omega) (by omega), slot2_subst 14 (by omega) (by omega), slot3_subst 14 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 14) (Or.inl (by omega)), isTermO_subst (x := 14) (Or.inl (by omega)), isFormO_subst (x := 14) (Or.inl (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 14 by omega, show (906 : Nat) ≠ 14 by omega, show (907 : Nat) ≠ 14 by omega, show (908 : Nat) ≠ 14 by omega] at e4
  exact e4

theorem allRows_slot_safeSubstO_full {Γ : List Form} {i x w a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 7))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w)) (h3 : Prov Γ (slot 3 i a)) :
    Prov Γ (.and (SafeSubstO x w a) (.and (IsTermO w) (IsFormO a))) := by
  have q0 := cut hAll (weakSub (fun f hf => by cases List.mem_singleton.mp hf; exact List.mem_cons_self) allRows_ok7_closed)
  have q1 := allE' q0 i (Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega), Or.inr ⟨termBelow_not_mem hi (by omega),
    ⟨trivial, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21, ⟨slot_safe hi21,
      ⟨safe_of_boundIn_below (safeSubstO_boundIn _ _ _) hi, safe_of_boundIn_below (isTermO_boundIn _) hi,
        safe_of_boundIn_below (isFormO_boundIn _) hi⟩⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 906 (by omega) (by omega), slot1_subst 906 (by omega) (by omega), slot2_subst 906 (by omega) (by omega), slot3_subst 906 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 906) (Or.inr (by omega)), isTermO_subst (x := 906) (Or.inr (by omega)), isFormO_subst (x := 906) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 906 by omega, show (907 : Nat) ≠ 906 by omega, show (908 : Nat) ≠ 906 by omega, show (909 : Nat) ≠ 906 by omega] at q1
  have q2 := allE' q1 x (Or.inr ⟨termBelow_not_mem hx (by omega), Or.inr ⟨termBelow_not_mem hx (by omega),
    ⟨trivial, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21, ⟨slot_safe hx21,
      ⟨safe_of_boundIn_below (safeSubstO_boundIn _ _ _) hx, safe_of_boundIn_below (isTermO_boundIn _) hx,
        safe_of_boundIn_below (isFormO_boundIn _) hx⟩⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 907 (by omega) (by omega), slot1_subst 907 (by omega) (by omega), slot2_subst 907 (by omega) (by omega), slot3_subst 907 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 907) (Or.inr (by omega)), isTermO_subst (x := 907) (Or.inr (by omega)), isFormO_subst (x := 907) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 907 by omega, show (908 : Nat) ≠ 907 by omega, show (909 : Nat) ≠ 907 by omega,
    term_subst_of_not_free i 907 x (termBelow_not_mem hi (by omega))] at q2
  have q3 := allE' q2 w (Or.inr ⟨termBelow_not_mem hw (by omega),
    ⟨trivial, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21, ⟨slot_safe hw21,
      ⟨safe_of_boundIn_below (safeSubstO_boundIn _ _ _) hw, safe_of_boundIn_below (isTermO_boundIn _) hw,
        safe_of_boundIn_below (isFormO_boundIn _) hw⟩⟩⟩⟩⟩⟩⟩)
  simp only [Form.subst, form_subst_and, slot0_subst 908 (by omega) (by omega), slot1_subst 908 (by omega) (by omega), slot2_subst 908 (by omega) (by omega), slot3_subst 908 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 908) (Or.inr (by omega)), isTermO_subst (x := 908) (Or.inr (by omega)), isFormO_subst (x := 908) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 908 by omega, show (909 : Nat) ≠ 908 by omega,
    term_subst_of_not_free i 908 w (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 908 w (termBelow_not_mem hx (by omega))] at q3
  have q4 := allE' q3 a
    ⟨trivial, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21, ⟨slot_safe ha21,
      ⟨safe_of_boundIn_below (safeSubstO_boundIn _ _ _) ha, safe_of_boundIn_below (isTermO_boundIn _) ha,
        safe_of_boundIn_below (isFormO_boundIn _) ha⟩⟩⟩⟩⟩⟩
  simp only [Form.subst, form_subst_and, slot0_subst 909 (by omega) (by omega), slot1_subst 909 (by omega) (by omega), slot2_subst 909 (by omega) (by omega), slot3_subst 909 (by omega) (by omega), ND.term_subst_num,
    safeSubstO_subst (z := 909) (Or.inr (by omega)), isTermO_subst (x := 909) (Or.inr (by omega)), isFormO_subst (x := 909) (Or.inr (by omega)), Term.subst, ↓reduceIte,
    show (0 : Nat) ≠ 909 by omega,
    term_subst_of_not_free i 909 a (termBelow_not_mem hi (by omega)), term_subst_of_not_free x 909 a (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free w 909 a (termBelow_not_mem hw (by omega))] at q4
  exact impE (impE (impE (impE (impE q4 hLt) h0) h1) h2) h3

theorem allRows_slot_safeSubstO {Γ : List Form} {i x w a : Term}
    (hi : TermBelow 800 i) (hi21 : 21 ∉ i.vars)
    (hx : TermBelow 800 x) (hx21 : 21 ∉ x.vars) (hw : TermBelow 800 w) (hw21 : 21 ∉ w.vars)
    (ha : TermBelow 800 a) (ha21 : 21 ∉ a.vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt i (.succ (.var 0))))
    (h0 : Prov Γ (slot 0 i (.num 7))) (h1 : Prov Γ (slot 1 i x)) (h2 : Prov Γ (slot 2 i w)) (h3 : Prov Γ (slot 3 i a)) :
    Prov Γ (SafeSubstO x w a) :=
  andEL (allRows_slot_safeSubstO_full hi hi21 hx hx21 hw hw21 ha ha21 hAll hLt h0 h1 h2 h3)

/-! ### Bounded-Existential Premise Eliminators (`bEx 20 idx (row 20 g)`) -/

private theorem allRows_bEx20_core {Γ : List Form} {idx : Term} {g : Goal} {q : Form}
    (hidx20 : 20 ∉ idx.vars) (hq20 : 20 ∉ q.freeVars)
    (hAll : Prov Γ allRows) (hLe : Prov Γ (.le idx (.succ (.var 0))))
    (hPrem : Prov Γ (.bEx 20 idx (row (.var 20) g)))
    (huse : Prov [row (.var 20) g, .lt (.var 20) (.succ (.var 0)), allRows] q) : Prov Γ q := by
  have hcore : Prov [.bEx 20 idx (row (.var 20) g), .le idx (.succ (.var 0)), allRows] q := by
    refine bExE 20 idx
      (freshInCtx_cons (not_mem_freeVars_bEx (Or.inl rfl))
        (freshInCtx_cons (by simp [Form.le, Form.freeVars, Term.vars, hidx20])
          (freshInCtx_cons (allRows_not_free (by omega)) (freshInCtx_nil _))))
      hq20 assumeHead ?_
    exact cut (ltLeTransCtx (b := idx) assumeHead (weakHead (weakHead (weakHead assumeHead)))) (weakSub (by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
      cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) huse)
  exact cut hAll (cut (weakHead hLe) (cut (weakHead (weakHead hPrem)) (weakSub (by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_self
    rcases List.mem_cons.mp hf with rfl | hf; · exact List.mem_cons_of_mem _ List.mem_cons_self
    cases List.mem_singleton.mp hf; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hcore)))

theorem allRows_premise_gT {Γ : List Form} {a : CExpr}
    (ha : TermBelow 800 (shift 12 a)) (ha20 : 20 ∉ (shift 12 a).vars) (ha21 : 21 ∉ (shift 12 a).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gT a))) : Prov Γ (IsTermO (shift 12 a)) :=
  allRows_bEx20_core (by simp [Term.vars])
    (fun hm => ha20 (hornDerivable_freeVars isTermOBody_valid _ 20 hm))
    hAll (leOfLt hLt) hPrem
    (allRows_slot_isTermO (tbV8 20) (by simp [Term.vars]) ha ha21
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)))

theorem allRows_premise_gF {Γ : List Form} {a : CExpr}
    (ha : TermBelow 800 (shift 12 a)) (ha20 : 20 ∉ (shift 12 a).vars) (ha21 : 21 ∉ (shift 12 a).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gF a))) : Prov Γ (IsFormO (shift 12 a)) :=
  allRows_bEx20_core (by simp [Term.vars])
    (fun hm => ha20 (hornDerivable_freeVars isFormOBody_valid _ 20 hm))
    hAll (leOfLt hLt) hPrem
    (allRows_slot_isFormO (tbV8 20) (by simp [Term.vars]) ha ha21
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)))

theorem allRows_premise_gST_full {Γ : List Form} {x w a b : CExpr}
    (hx : TermBelow 800 (shift 12 x)) (hx20 : 20 ∉ (shift 12 x).vars) (hx21 : 21 ∉ (shift 12 x).vars)
    (hw : TermBelow 800 (shift 12 w)) (hw20 : 20 ∉ (shift 12 w).vars) (hw21 : 21 ∉ (shift 12 w).vars)
    (ha : TermBelow 800 (shift 12 a)) (ha20 : 20 ∉ (shift 12 a).vars) (ha21 : 21 ∉ (shift 12 a).vars)
    (hb : TermBelow 800 (shift 12 b)) (hb20 : 20 ∉ (shift 12 b).vars) (hb21 : 21 ∉ (shift 12 b).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gST x w a b))) :
    Prov Γ (.and (SubstTO (shift 12 x) (shift 12 w) (shift 12 a) (shift 12 b))
      (.and (IsTermO (shift 12 w)) (.and (IsTermO (shift 12 a)) (IsTermO (shift 12 b))))) :=
  allRows_bEx20_core (by simp [Term.vars])
    (not_mem_freeVars_and (fun hm => by
        rcases (pair4T_vars _ _ _ _ 20).mp (hornDerivable_freeVars substTOBody_valid _ 20 hm) with h | h | h | h
        exact hx20 h; exact hw20 h; exact ha20 h; exact hb20 h)
      (not_mem_freeVars_and (fun hm => hw20 (hornDerivable_freeVars isTermOBody_valid _ 20 hm))
        (not_mem_freeVars_and (fun hm => ha20 (hornDerivable_freeVars isTermOBody_valid _ 20 hm))
          (fun hm => hb20 (hornDerivable_freeVars isTermOBody_valid _ 20 hm)))))
    hAll (leOfLt hLt) hPrem
    (allRows_slot_substTO_full (tbV8 20) (by simp [Term.vars]) hx hx21 hw hw21 ha ha21 hb hb21
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead))
      (andEL (andER (andER assumeHead))) (andEL (andER (andER (andER assumeHead)))) (andER (andER (andER (andER assumeHead)))))

theorem allRows_premise_gSF_full {Γ : List Form} {x w a b : CExpr}
    (hx : TermBelow 800 (shift 12 x)) (hx20 : 20 ∉ (shift 12 x).vars) (hx21 : 21 ∉ (shift 12 x).vars)
    (hw : TermBelow 800 (shift 12 w)) (hw20 : 20 ∉ (shift 12 w).vars) (hw21 : 21 ∉ (shift 12 w).vars)
    (ha : TermBelow 800 (shift 12 a)) (ha20 : 20 ∉ (shift 12 a).vars) (ha21 : 21 ∉ (shift 12 a).vars)
    (hb : TermBelow 800 (shift 12 b)) (hb20 : 20 ∉ (shift 12 b).vars) (hb21 : 21 ∉ (shift 12 b).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gSF x w a b))) :
    Prov Γ (.and (SubstFO (shift 12 x) (shift 12 w) (shift 12 a) (shift 12 b))
      (.and (IsTermO (shift 12 w)) (.and (IsFormO (shift 12 a)) (IsFormO (shift 12 b))))) :=
  allRows_bEx20_core (by simp [Term.vars])
    (not_mem_freeVars_and (fun hm => by
        rcases (pair4T_vars _ _ _ _ 20).mp (hornDerivable_freeVars substFOBody_valid _ 20 hm) with h | h | h | h
        exact hx20 h; exact hw20 h; exact ha20 h; exact hb20 h)
      (not_mem_freeVars_and (fun hm => hw20 (hornDerivable_freeVars isTermOBody_valid _ 20 hm))
        (not_mem_freeVars_and (fun hm => ha20 (hornDerivable_freeVars isFormOBody_valid _ 20 hm))
          (fun hm => hb20 (hornDerivable_freeVars isFormOBody_valid _ 20 hm)))))
    hAll (leOfLt hLt) hPrem
    (allRows_slot_substFO_full (tbV8 20) (by simp [Term.vars]) hx hx21 hw hw21 ha ha21 hb hb21
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead))
      (andEL (andER (andER assumeHead))) (andEL (andER (andER (andER assumeHead)))) (andER (andER (andER (andER assumeHead)))))

theorem allRows_premise_gNT_full {Γ : List Form} {x a : CExpr}
    (hx : TermBelow 800 (shift 12 x)) (hx20 : 20 ∉ (shift 12 x).vars) (hx21 : 21 ∉ (shift 12 x).vars)
    (ha : TermBelow 800 (shift 12 a)) (ha20 : 20 ∉ (shift 12 a).vars) (ha21 : 21 ∉ (shift 12 a).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gNT x a))) :
    Prov Γ (.and (NotFreeTO (shift 12 x) (shift 12 a)) (IsTermO (shift 12 a))) :=
  allRows_bEx20_core (by simp [Term.vars])
    (not_mem_freeVars_and (fun hm => by
        rcases (pairT_vars _ _ 20).mp (hornDerivable_freeVars notFreeTOBody_valid _ 20 hm) with h | h
        exact hx20 h; exact ha20 h)
      (fun hm => ha20 (hornDerivable_freeVars isTermOBody_valid _ 20 hm)))
    hAll (leOfLt hLt) hPrem
    (allRows_slot_notFreeTO_full (tbV8 20) (by simp [Term.vars]) hx hx21 ha ha21
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))))

theorem allRows_premise_gNF_full {Γ : List Form} {x a : CExpr}
    (hx : TermBelow 800 (shift 12 x)) (hx20 : 20 ∉ (shift 12 x).vars) (hx21 : 21 ∉ (shift 12 x).vars)
    (ha : TermBelow 800 (shift 12 a)) (ha20 : 20 ∉ (shift 12 a).vars) (ha21 : 21 ∉ (shift 12 a).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gNF x a))) :
    Prov Γ (.and (NotFreeFO (shift 12 x) (shift 12 a)) (IsFormO (shift 12 a))) :=
  allRows_bEx20_core (by simp [Term.vars])
    (not_mem_freeVars_and (fun hm => by
        rcases (pairT_vars _ _ 20).mp (hornDerivable_freeVars notFreeFOBody_valid _ 20 hm) with h | h
        exact hx20 h; exact ha20 h)
      (fun hm => ha20 (hornDerivable_freeVars isFormOBody_valid _ 20 hm)))
    hAll (leOfLt hLt) hPrem
    (allRows_slot_notFreeFO_full (tbV8 20) (by simp [Term.vars]) hx hx21 ha ha21
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead)) (andEL (andER (andER assumeHead))))

theorem allRows_premise_gS_full {Γ : List Form} {x w a : CExpr}
    (hx : TermBelow 800 (shift 12 x)) (hx20 : 20 ∉ (shift 12 x).vars) (hx21 : 21 ∉ (shift 12 x).vars)
    (hw : TermBelow 800 (shift 12 w)) (hw20 : 20 ∉ (shift 12 w).vars) (hw21 : 21 ∉ (shift 12 w).vars)
    (ha : TermBelow 800 (shift 12 a)) (ha20 : 20 ∉ (shift 12 a).vars) (ha21 : 21 ∉ (shift 12 a).vars)
    (hAll : Prov Γ allRows) (hLt : Prov Γ (.lt (.var 11) (.succ (.var 0))))
    (hPrem : Prov Γ (premise (gS x w a))) :
    Prov Γ (.and (SafeSubstO (shift 12 x) (shift 12 w) (shift 12 a)) (.and (IsTermO (shift 12 w)) (IsFormO (shift 12 a)))) :=
  allRows_bEx20_core (by simp [Term.vars])
    (not_mem_freeVars_and (fun hm => by
        have h := (pairT_vars _ _ 20).mp (hornDerivable_freeVars safeSubstOBody_valid _ 20 hm)
        simp only [pairT_vars] at h; rcases h with (h | h) | h
        exact hx20 h; exact hw20 h; exact ha20 h)
      (not_mem_freeVars_and (fun hm => hw20 (hornDerivable_freeVars isTermOBody_valid _ 20 hm))
        (fun hm => ha20 (hornDerivable_freeVars isFormOBody_valid _ 20 hm))))
    hAll (leOfLt hLt) hPrem
    (allRows_slot_safeSubstO_full (tbV8 20) (by simp [Term.vars]) hx hx21 hw hw21 ha ha21
      (weakHead (weakHead assumeHead)) (weakHead assumeHead) (andEL assumeHead) (andEL (andER assumeHead))
      (andEL (andER (andER assumeHead))) (andEL (andER (andER (andER assumeHead)))))

end PAKit.Buchholz
