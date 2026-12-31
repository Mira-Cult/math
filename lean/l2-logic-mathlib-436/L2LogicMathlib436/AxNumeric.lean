import L2LogicMathlib436.AxNumericRows
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0
open L2Logic.CodedOmega PALogic.Spec.PA ArithmeticCodingMathlib Aperture.KB
private theorem numFree_false_code (x : Nat) (p : L2.Form) : numFree x (formCode p)=false ↔ x∉p.freeNumVars := by
  rw [← Bool.not_eq_true,numFree_code]
private theorem setFree_false_code (X : Nat) (p : L2.Form) : setFree X (formCode p)=false ↔ X∉p.freeSetVars := by
  rw [← Bool.not_eq_true,setFree_code]
private theorem safeNum_val (x : Nat) (s : Term) (p : L2.Form) : safeNum (x,termCode s) (formCode p)=safe0 x s p :=
  Bool.eq_iff_iff.mpr (safeNum_code x s p)

private theorem sub0_zero (x : Nat) (p : L2.Form) : sub0Raw (x,pair 1 0) (formCode p)=formCode (p.subst0 x .zero) := sub0Raw_code x .zero p
private theorem sub0_succ_var (x : Nat) (p : L2.Form) : sub0Raw (x,pair 2 (pair 0 x)) (formCode p)=formCode (p.subst0 x (.succ (.var x))) := sub0Raw_code x (.succ (.var x)) p
private theorem safe0_zero (x : Nat) (p : L2.Form) : safeNum (x,pair 1 0) (formCode p)=safe0 x .zero p := safeNum_val x .zero p
private theorem safe0_succ_var (x : Nat) (p : L2.Form) : safeNum (x,pair 2 (pair 0 x)) (formCode p)=safe0 x (.succ (.var x)) p := safeNum_val x (.succ (.var x)) p

theorem sameGuard {P Q : Prop} [Decidable P] [Decidable Q] (eq : P↔Q)
    (yes no : RawInfo) : (if P then yes else no)=(if Q then yes else no) := by
  by_cases h:P
  · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun q=>h (eq.mpr q))]
set_option linter.unusedSimpArgs false in
theorem axRaw_code (a : AxCertificate) :
    axRaw a.code = if a.validb then some (a.height,formCode a.conclusion) else none := by
  cases a <;> simp [axRaw,runRows,axRows,AxRow.run,AxCertificate.code,AxCertificate.height,
    AxCertificate.validb,AxCertificate.conclusion,unpack_pack,arg,
    row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,
    eqC,ltC,memC,impC,negC,all0C,all1C,iffC,orC,ex1C,varC,zeroC,succC,addC,mulC,s0,s1,safe0C,safe1C,arithC,
    termHeightCode_code,formHeightCode_code,termHeight_pos,formHeight_pos,formCode,termCode,
    numFree_false_code,setFree_false_code,safeNum_val,safeSet_code,arithRaw_code,sub0Raw_code,sub1Raw_code,
    L2Logic.L2.inductionAx,arithCA,L2Logic.L2.Form.iff,L2Logic.L2.Form.and,L2Logic.L2.Form.or,L2Logic.L2.Form.ex1,
    Nat.max_comm,Nat.max_left_comm,Nat.max_assoc]
  all_goals simp [termHeightCode_code,formHeightCode_code,termHeight_pos,formHeight_pos,
    sub0_zero,sub0_succ_var]
  all_goals
    apply sameGuard
    simp [termHeightCode_code,formHeightCode_code,termHeight_pos,formHeight_pos,
      safeNum_val,safeSet_code,arithRaw_code,safe0_zero,safe0_succ_var,setFree_false_code]

#print axioms axRaw_code

private theorem runRows_oob (rs : List AxRow) (i : Nat) (l : List Nat)
    (h : rs.length≤i) : runRows rs i l=none := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      exact ih i (by simpa using h)

private theorem len1 (ls : List Nat) (h : ls.length=1) : ∃ v0 : Nat, ls=[v0] := by
  cases ls with
  | nil => simp at h
  | cons v0 l0 =>
    cases l0 with
    | nil => exact ⟨v0,rfl⟩
    | cons a l => simp at h
private theorem len2 (ls : List Nat) (h : ls.length=2) : ∃ v0 v1 : Nat, ls=[v0,v1] := by
  cases ls with
  | nil => simp at h
  | cons v0 l0 =>
    cases l0 with
    | nil => simp at h
    | cons v1 l1 =>
      cases l1 with
      | nil => exact ⟨v0,v1,rfl⟩
      | cons a l => simp at h
private theorem len3 (ls : List Nat) (h : ls.length=3) : ∃ v0 v1 v2 : Nat, ls=[v0,v1,v2] := by
  cases ls with
  | nil => simp at h
  | cons v0 l0 =>
    cases l0 with
    | nil => simp at h
    | cons v1 l1 =>
      cases l1 with
      | nil => simp at h
      | cons v2 l2 =>
        cases l2 with
        | nil => exact ⟨v0,v1,v2,rfl⟩
        | cons a l => simp at h
private theorem len4 (ls : List Nat) (h : ls.length=4) : ∃ v0 v1 v2 v3 : Nat, ls=[v0,v1,v2,v3] := by
  cases ls with
  | nil => simp at h
  | cons v0 l0 =>
    cases l0 with
    | nil => simp at h
    | cons v1 l1 =>
      cases l1 with
      | nil => simp at h
      | cons v2 l2 =>
        cases l2 with
        | nil => simp at h
        | cons v3 l3 =>
          cases l3 with
          | nil => exact ⟨v0,v1,v2,v3,rfl⟩
          | cons a l => simp at h

theorem axRaw_inv (n : Nat) (z : Nat × Nat) (h : axRaw n=some z) :
    ∃ a : AxCertificate, a.code=n ∧ a.validb=true ∧ z=(a.height,formCode a.conclusion) := by
  cases e : unpair n with
  | mk tag b =>
    have en : pair tag b=n := by
      have hh:=Aperture.Batch.encoded n
      rw [show Aperture.Batch.decode n=(tag,b) from e] at hh
      exact hh
    have hh : runRows axRows tag (unpack b)=some z := by simpa only [axRaw,e] using h
    have ht : tag<21 := by
      by_contra no
      rw [runRows_oob _ _ _ (by simpa [axRows] using Nat.le_of_not_gt no : axRows.length≤tag)] at hh
      contradiction
    generalize el : unpack b=ls at hh
    have eb : pack ls=b := el ▸ pack_unpack b
    have finish (a : AxCertificate) (ha : a.code=n) :
        ∃ a : AxCertificate, a.code=n ∧ a.validb=true ∧ z=(a.height,formCode a.conclusion) := by
      have hi := ha ▸ axRaw_code a
      rw [h] at hi
      cases ev : a.validb
      · simp [ev] at hi
      · exact ⟨a,ha,ev,by simpa [ev] using hi⟩
    have ht' : tag=0 ∨ tag=1 ∨ tag=2 ∨ tag=3 ∨ tag=4 ∨ tag=5 ∨ tag=6 ∨ tag=7 ∨ tag=8 ∨ tag=9 ∨ tag=10 ∨ tag=11 ∨ tag=12 ∨ tag=13 ∨ tag=14 ∨ tag=15 ∨ tag=16 ∨ tag=17 ∨ tag=18 ∨ tag=19 ∨ tag=20 := by omega
    rcases ht' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change row0.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row0,arg] at hs
        obtain ⟨u0,e0⟩:=(formHeightCode_valid v0).mp (by omega)
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        apply finish (.k1 u0 u1)
        simp only [AxCertificate.code,e0,e1]
        rw [eb,en]
      next => contradiction
    · change row1.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,v2,rfl⟩ := len3 ls ok.1
        have hs := ok.2.1
        simp [row1,arg] at hs
        obtain ⟨u0,e0⟩:=(formHeightCode_valid v0).mp (by omega)
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        obtain ⟨u2,e2⟩:=(formHeightCode_valid v2).mp (by omega)
        apply finish (.k2 u0 u1 u2)
        simp only [AxCertificate.code,e0,e1,e2]
        rw [eb,en]
      next => contradiction
    · change row2.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row2,arg] at hs
        obtain ⟨u0,e0⟩:=(formHeightCode_valid v0).mp (by omega)
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        apply finish (.k3 u0 u1)
        simp only [AxCertificate.code,e0,e1]
        rw [eb,en]
      next => contradiction
    · change row3.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,v2,rfl⟩ := len3 ls ok.1
        have hs := ok.2.1
        simp [row3,arg] at hs
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        obtain ⟨u2,e2⟩:=(formHeightCode_valid v2).mp (by omega)
        apply finish (.all0Dist v0 u1 u2)
        simp only [AxCertificate.code,e1,e2]
        rw [eb,en]
      next => contradiction
    · change row4.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row4,arg] at hs
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        apply finish (.all0Vacuous v0 u1)
        simp only [AxCertificate.code,e1]
        rw [eb,en]
      next => contradiction
    · change row5.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,v2,rfl⟩ := len3 ls ok.1
        have hs := ok.2.1
        simp [row5,arg] at hs
        obtain ⟨u1,e1⟩:=(termHeightCode_valid v1).mp (by omega)
        obtain ⟨u2,e2⟩:=(formHeightCode_valid v2).mp (by omega)
        apply finish (.all0Elim v0 u1 u2)
        simp only [AxCertificate.code,e1,e2]
        rw [eb,en]
      next => contradiction
    · change row6.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,v2,rfl⟩ := len3 ls ok.1
        have hs := ok.2.1
        simp [row6,arg] at hs
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        obtain ⟨u2,e2⟩:=(formHeightCode_valid v2).mp (by omega)
        apply finish (.all1Dist v0 u1 u2)
        simp only [AxCertificate.code,e1,e2]
        rw [eb,en]
      next => contradiction
    · change row7.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row7,arg] at hs
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        apply finish (.all1Vacuous v0 u1)
        simp only [AxCertificate.code,e1]
        rw [eb,en]
      next => contradiction
    · change row8.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,v2,rfl⟩ := len3 ls ok.1
        have hs := ok.2.1
        simp [row8,arg] at hs
        obtain ⟨u2,e2⟩:=(formHeightCode_valid v2).mp (by omega)
        apply finish (.all1Elim v0 v1 u2)
        simp only [AxCertificate.code,e2]
        rw [eb,en]
      next => contradiction
    · change row9.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,rfl⟩ := len1 ls ok.1
        have hs := ok.2.1
        simp [row9,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        apply finish (.eqRefl u0)
        simp only [AxCertificate.code,e0]
        rw [eb,en]
      next => contradiction
    · change row10.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,v2,v3,rfl⟩ := len4 ls ok.1
        have hs := ok.2.1
        simp [row10,arg] at hs
        obtain ⟨u1,e1⟩:=(termHeightCode_valid v1).mp (by omega)
        obtain ⟨u2,e2⟩:=(termHeightCode_valid v2).mp (by omega)
        obtain ⟨u3,e3⟩:=(formHeightCode_valid v3).mp (by omega)
        apply finish (.eqSubst v0 u1 u2 u3)
        simp only [AxCertificate.code,e1,e2,e3]
        rw [eb,en]
      next => contradiction
    · change row11.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,rfl⟩ := len1 ls ok.1
        have hs := ok.2.1
        simp [row11,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        apply finish (.pa1 u0)
        simp only [AxCertificate.code,e0]
        rw [eb,en]
      next => contradiction
    · change row12.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row12,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        obtain ⟨u1,e1⟩:=(termHeightCode_valid v1).mp (by omega)
        apply finish (.pa2 u0 u1)
        simp only [AxCertificate.code,e0,e1]
        rw [eb,en]
      next => contradiction
    · change row13.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,rfl⟩ := len1 ls ok.1
        have hs := ok.2.1
        simp [row13,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        apply finish (.pa3 u0)
        simp only [AxCertificate.code,e0]
        rw [eb,en]
      next => contradiction
    · change row14.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row14,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        obtain ⟨u1,e1⟩:=(termHeightCode_valid v1).mp (by omega)
        apply finish (.pa4 u0 u1)
        simp only [AxCertificate.code,e0,e1]
        rw [eb,en]
      next => contradiction
    · change row15.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,rfl⟩ := len1 ls ok.1
        have hs := ok.2.1
        simp [row15,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        apply finish (.pa5 u0)
        simp only [AxCertificate.code,e0]
        rw [eb,en]
      next => contradiction
    · change row16.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row16,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        obtain ⟨u1,e1⟩:=(termHeightCode_valid v1).mp (by omega)
        apply finish (.pa6 u0 u1)
        simp only [AxCertificate.code,e0,e1]
        rw [eb,en]
      next => contradiction
    · change row17.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,rfl⟩ := len1 ls ok.1
        have hs := ok.2.1
        simp [row17,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        apply finish (.ltZero u0)
        simp only [AxCertificate.code,e0]
        rw [eb,en]
      next => contradiction
    · change row18.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row18,arg] at hs
        obtain ⟨u0,e0⟩:=(termHeightCode_valid v0).mp (by omega)
        obtain ⟨u1,e1⟩:=(termHeightCode_valid v1).mp (by omega)
        apply finish (.ltSucc u0 u1)
        simp only [AxCertificate.code,e0,e1]
        rw [eb,en]
      next => contradiction
    · change row19.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,rfl⟩ := len2 ls ok.1
        have hs := ok.2.1
        simp [row19,arg] at hs
        obtain ⟨u1,e1⟩:=(formHeightCode_valid v1).mp (by omega)
        apply finish (.ind v0 u1)
        simp only [AxCertificate.code,e1]
        rw [eb,en]
      next => contradiction
    · change row20.run ls=some z at hh
      unfold AxRow.run at hh
      split at hh
      next ok =>
        obtain ⟨v0,v1,v2,rfl⟩ := len3 ls ok.1
        have hs := ok.2.1
        simp [row20,arg] at hs
        obtain ⟨u2,e2⟩:=(formHeightCode_valid v2).mp (by omega)
        apply finish (.arithComp v0 v1 u2)
        simp only [AxCertificate.code,e2]
        rw [eb,en]
      next => contradiction
#print axioms axRaw_inv
end L2Logic.ACA0
