import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.IteratedOrdinalValues
import OrdinalAnalysisAdaptersOrbitPositions436.CoherentOrbitDemo
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal Aperture.Batch
noncomputable section

/-- The actual zero-observation orbit with one unit segment per stage. -/
abbrev omegaIndex : Index := orbitIndex (fun _=>oneIndex)
def omegaPos : Nat→Nat
  | 0=>encode 0 0+1
  | n+1=>encode n 1+1

def omegaRank (n : Nat) : Nat :=
  if (decode (n-1)).2=0 then 0 else (decode (n-1)).1+1

theorem omegaPos_ne (n : Nat) : omegaPos n≠0 := by cases n <;> simp [omegaPos]
theorem omegaPos_valid (n : Nat) : omegaIndex.valid (omegaPos n)=true := by
  cases n <;> simp [omegaPos,omegaIndex,orbitIndex,decoded,oneIndex]

theorem omegaRank_pos (n : Nat) : omegaRank (omegaPos n)=n := by
  cases n <;> simp [omegaRank,omegaPos,decoded]

theorem omega_validCases (n : Nat) (hn : omegaIndex.valid n=true) :
    n=0 ∨ ∃ k,n=omegaPos k := by
  by_cases h:n=0
  · exact Or.inl h
  · right
    have h1 : (decode (n-1)).2≤1 ∧ ((decode (n-1)).1=0 ∨ (decode (n-1)).2≠0) := by
      change (if n=0 then true else
        decide ((decode (n-1)).2≤1) &&
          (decide ((decode (n-1)).1=0) || decide ((decode (n-1)).2≠0)))=true at hn
      rw [ite_eq_right h] at hn
      simpa only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using hn
    by_cases h2 : (decode (n-1)).2=0
    · refine ⟨0,?_⟩
      have h0 := h1.2.resolve_right (by simp [h2])
      have e:=encoded (n-1)
      rw [h0,h2] at e
      simp [omegaPos]
      omega
    · have h3 : (decode (n-1)).2=1 := by omega
      refine ⟨(decode (n-1)).1+1,?_⟩
      have e:=encoded (n-1)
      rw [h3] at e
      simp [omegaPos]
      omega

theorem omega_before_pos (n m : Nat) :
    omegaIndex.before (omegaPos n) (omegaPos m)=true ↔ n<m := by
  cases n <;> cases m <;> simp [omegaPos,omegaIndex,orbitIndex,decoded,oneIndex]; omega

theorem omega_pos_top (n : Nat) : omegaIndex.before (omegaPos n) 0=true := by
  simp [omegaIndex,orbitIndex,omegaPos_ne]
theorem omega_top_false (n : Nat) : omegaIndex.before 0 n=false := rfl

def omegaKind (n : Nat) : TagCase :=
  if n=0 then .limit omegaPos else
    match omegaRank n with
    | 0=>.zero
    | k+1=>.succ (omegaPos k)

theorem omegaKind_pos (n : Nat) :
    omegaKind (omegaPos n)=match n with | 0=>.zero | k+1=>.succ (omegaPos k) := by
  simp [omegaKind,omegaPos_ne,omegaRank_pos]

def omegaTags : CoherentTags omegaIndex where
  kind:=omegaKind
  bottomValid:=omegaPos_valid 0
  bottomZero:=omegaKind_pos 0
  zeroExact:=by
    intro n hn h
    rcases omega_validCases n hn with rfl|⟨k,rfl⟩
    · simp [omegaKind] at h
    · rw [omegaKind_pos] at h
      cases k with | zero=>rfl | succ k=>cases h
  min:=by
    intro n hn
    rcases omega_validCases n hn with rfl|⟨k,rfl⟩
    · exact Or.inr (omega_pos_top 0)
    · cases k with
      | zero=>exact Or.inl rfl
      | succ k=>
        right
        change omegaIndex.before (omegaPos 0) (omegaPos (k+1))=true
        exact (omega_before_pos 0 (k+1)).mpr (by omega)
  succValid:=by
    intro n j hn h
    rcases omega_validCases n hn with rfl|⟨k,rfl⟩
    · simp [omegaKind] at h
    · rw [omegaKind_pos] at h
      cases k with
      | zero=>cases h
      | succ k=>
        cases h
        exact ⟨omegaPos_valid _,(omega_before_pos _ _).mpr (by omega)⟩
  limitValid:=by
    intro n f hn h k
    rcases omega_validCases n hn with rfl|⟨j,rfl⟩
    · change TagCase.limit omegaPos=.limit f at h
      cases h
      exact ⟨omegaPos_valid k,omega_pos_top k⟩
    · rw [omegaKind_pos] at h
      cases j <;> cases h
  limitCover:=by
    intro n f hn h j hj hlt
    rcases omega_validCases n hn with rfl|⟨k,rfl⟩
    · change TagCase.limit omegaPos=.limit f at h
      cases h
      rcases omega_validCases j hj with rfl|⟨m,rfl⟩
      · cases hlt
      · exact ⟨m+1,(omega_before_pos _ _).mpr (by omega)⟩
    · rw [omegaKind_pos] at h
      cases k <;> cases h

theorem omegaImmediate : ImmediateSuccessors omegaTags where
  cover:=by
    intro n j hn h a ha hlt
    change omegaKind n=.succ j at h
    rcases omega_validCases n hn with rfl|⟨k,rfl⟩
    · simp [omegaKind] at h
    · rw [omegaKind_pos] at h
      cases k with
      | zero=>cases h
      | succ k=>
        cases h
        rcases omega_validCases a ha with rfl|⟨m,rfl⟩
        · cases hlt
        · have he := (omega_before_pos _ _).mp hlt
          by_cases q:m=k
          · exact Or.inl (by rw [q])
          · exact Or.inr ((omega_before_pos _ _).mpr (by omega))

theorem omegaGreatest : GreatestTag omegaIndex where
  valid:=rfl
  max:=by
    intro n hn
    rcases omega_validCases n hn with rfl|⟨k,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (omega_pos_top k)

theorem omegaPosComp : Computable omegaPos := by
  apply (ifComp (boolEqComp Computable.id (Computable.const 0))
    (Computable.const (omegaPos 0))
    (succComp.comp (encComp.comp predComp (Computable.const 1)))).of_eq
  intro n
  cases n <;> simp [omegaPos,enc]

theorem omegaRecursiveChildren : RecursiveTagChildren omegaTags where
  limitComp:=by
    intro n f h
    change omegaKind n=.limit f at h
    by_cases hn:n=0
    · subst n;change TagCase.limit omegaPos=.limit f at h;cases h
      exact omegaPosComp
    · unfold omegaKind at h
      rw [ite_eq_right hn] at h
      cases e : omegaRank n <;> simp [e] at h

def omegaEffectiveIndex : EffectiveIndex :=
  EffectiveIndex.orbit (fun _=>EffectiveIndex.one)
    (oneRecursive.validComp.comp Computable.snd).to₂
    (oneRecursive.beforeComp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))
    (Computable.const 0)
    (oneEffective.decodeComp.comp Computable.snd).to₂
    (oneEffective.encodeComp.comp Computable.snd).to₂

def omegaCoherent : CoherentEffectiveIndex where
  effective := omegaEffectiveIndex
  tags := omegaTags
  immediate := omegaImmediate
  greatest := omegaGreatest
  recursiveChildren := omegaRecursiveChildren

#print axioms omegaCoherent
end
end NativeLongAsk.OrderSemantic.OrbitPosition
