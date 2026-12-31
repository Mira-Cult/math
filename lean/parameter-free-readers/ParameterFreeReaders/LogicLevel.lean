import ParameterFreeReaders.ObjectRowAxioms
import ParameterFreeReaders.ChronologicalLevel

namespace ParameterFreeReaders
open RowReaders

theorem J_atLevel {m A} (h : AtLevel m A) : AtLevel m (J A) :=
  arrowAtLevel (arrowAtLevel h (natAtLevel m)) (natAtLevel m)
theorem H_atLevel {m B L Y} (b : AtLevel m B) (l : AtLevel m L) (y : AtLevel m Y) :
    AtLevel m (H B L Y) :=
  arrowAtLevel (natAtLevel m) (arrowAtLevel b (arrowAtLevel l y))
theorem C_atLevel {m B L Y} (b : AtLevel m B) (l : AtLevel m L) (y : AtLevel m Y) :
    AtLevel m (C B L Y) :=
  arrowAtLevel (natAtLevel m) (arrowAtLevel b (arrowAtLevel (H_atLevel b l y) y))

theorem stBotLevelTyped (m : Nat) : LevelTyped m [] stBot (.arr (J .nat) .nat) := by
  let hn := natAtLevel m
  exact .lam (J_atLevel hn) (.app (.var rfl (J_atLevel hn))
    (.lam hn (.var rfl hn)))

theorem stJLevelTyped {m A} (a : AtLevel m A) : LevelTyped m [] stJ (.arr (J (J A)) (J A)) := by
  have ja := J_atLevel a
  have ka := arrowAtLevel a (natAtLevel m)
  exact .lam (J_atLevel ja) (.lam ka
    (.app (.var rfl (J_atLevel ja)) (.lam ja (.app (.var rfl ja) (.var rfl ka)))))

theorem stArrowLevelTyped {m A B} (a : AtLevel m A) (b : AtLevel m B) :
    LevelTyped m [] stArrow (.arr (.arr (J B) B) (.arr (J (.arr A B)) (.arr A B))) := by
  have jab := J_atLevel (arrowAtLevel a b)
  have stp := arrowAtLevel (J_atLevel b) b
  have kp := arrowAtLevel b (natAtLevel m)
  exact .lam stp (.lam jab (.lam a
    (.app (.var rfl stp) (.lam kp (.app (.var rfl jab)
      (.lam (arrowAtLevel a b) (.app (.var rfl kp)
        (.app (.var rfl (arrowAtLevel a b)) (.var rfl a)))))))))

namespace ObjectID

theorem Formula.readerTypeAtLevel {m} (atomTy : Nat → Ty)
    (h : ∀ s, AtLevel m (atomTy s)) (p : Formula) : AtLevel m (p.readerType atomTy) := by
  induction p with
  | atom s => exact h s
  | bot => exact natAtLevel m
  | imp p q ip iq => exact arrowAtLevel ip iq
  | all p ih => exact arrowAtLevel (natAtLevel m) ih

theorem Formula.stabilityLevelTyped {m} (baseTy : Nat → Ty)
    (h : ∀ s, AtLevel m (baseTy s)) (p : Formula) :
    LevelTyped m [] p.stabilityTerm
      (.arr (J (p.readerType (fun s => J (baseTy s)))) (p.readerType (fun s => J (baseTy s)))) := by
  have h' : ∀ s, AtLevel m (J (baseTy s)) := fun s => J_atLevel (h s)
  induction p with
  | atom s => exact stJLevelTyped (h s)
  | bot => exact stBotLevelTyped m
  | imp p q ip iq =>
    exact .app (stArrowLevelTyped (p.readerTypeAtLevel _ h') (q.readerTypeAtLevel _ h')) iq
  | all p ih =>
    exact .app (stArrowLevelTyped (natAtLevel m) (p.readerTypeAtLevel _ h')) ih

theorem Proof.compileLevelTyped {m Γ p} (d : Proof Γ p) (atomTy : Nat → Ty)
    (hpf : ∀ i, AtLevel m (atomTy i)) (types : List Ty)
    (numVar proofVar : Nat → Nat) (henv : TypedEnv atomTy Γ types numVar proofVar d.need) :
    LevelTyped m types (d.compile numVar proofVar) (p.readerType atomTy) := by
  induction d generalizing types numVar proofVar with
  | hyp i h => exact .var (henv.2 i _ h) (Formula.readerTypeAtLevel _ hpf _)
  | impI d ih =>
    apply LevelTyped.lam (Formula.readerTypeAtLevel _ hpf _)
    apply ih
    constructor
    · intro i hi; exact henv.1 i hi
    · intro i p hp
      cases i with
      | zero =>
        simp at hp
        subst p
        rfl
      | succ i => exact henv.2 i p hp
  | impE d e ih ie =>
    apply LevelTyped.app
    · apply ih
      exact ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)),henv.2⟩
    · apply ie
      exact ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)),henv.2⟩
  | @allI G p d ih =>
    change LevelTyped m types (.lam (d.compile _ _)) (.arr .nat (p.readerType atomTy))
    apply LevelTyped.lam (natAtLevel m)
    apply ih
    constructor
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        apply henv.1 i
        change i < d.need-1
        omega
    · intro i q hq
      rw [List.getElem?_map] at hq
      cases he : G[i]? with
      | none => simp [he] at hq
      | some p =>
        simp [he] at hq
        subst q
        rw [Formula.shift,Formula.readerTypeRename]
        exact henv.2 i p he
  | @allE G p v d ih =>
    change LevelTyped m types (.app (d.compile numVar proofVar) (.var (numVar v)))
      ((p.inst v).readerType atomTy)
    rw [Formula.inst,Formula.readerTypeRename]
    exact .app (ih _ _ _ ⟨fun i hi => henv.1 i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)),henv.2⟩)
      (.var (henv.1 v (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))) (natAtLevel m))
  | @allENum G p n d ih =>
    change LevelTyped m types (.app (d.compile numVar proofVar) (.num n)) ((p.atNumeral n).readerType atomTy)
    rw [Formula.atNumeral,Formula.readerTypeSubst]
    exact .app (ih _ _ _ henv) .num
  | @shiftVars G p d ih =>
    change LevelTyped m types (d.compile (numVar ∘ Nat.succ) proofVar) (p.shift.readerType atomTy)
    rw [Formula.shift,Formula.readerTypeRename]
    apply ih
    constructor
    · intro i hi; exact henv.1 (i+1) (Nat.succ_lt_succ hi)
    · intro i p hp
      have hq : (G.map Formula.shift)[i]? = some p.shift := by
        rw [List.getElem?_map,hp]; rfl
      simpa [Formula.shift,Formula.readerTypeRename] using henv.2 i p.shift hq
  | weaken h d ih =>
    apply ih
    constructor
    · exact henv.1
    · intro i p hp
      simp only [hp,Option.getD_some]
      exact henv.2 _ _ (findIndexExact (h p (List.mem_of_getElem? hp)))

theorem Proof.compileClosedLevelTyped {m p} (d : Proof [] p) (hn : d.need=0)
    (atomTy : Nat → Ty) (h : ∀ s, AtLevel m (atomTy s)) :
    LevelTyped m [] (d.compile id id) (p.readerType atomTy) := by
  apply d.compileLevelTyped atomTy h [] id id
  constructor
  · intro i hi; rw [hn] at hi; omega
  · intro i p hp; simp at hp

#print axioms Formula.stabilityLevelTyped
#print axioms Proof.compileLevelTyped
#print axioms Proof.compileClosedLevelTyped

end ObjectID
end ParameterFreeReaders
