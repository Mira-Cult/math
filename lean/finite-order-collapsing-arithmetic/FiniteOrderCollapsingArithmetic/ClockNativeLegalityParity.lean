import FiniteOrderCollapsingArithmetic.ClockNativeParity

namespace FiniteTrace.ClockNative.Parity
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
open Coding Raw FiniteTrace.PRCourse
open StagedBH

def adjGood {A : Type} (p : A → A → Bool) : List A → Bool
  | [] | [_] => true
  | a::b::xs => p a b && adjGood p (b::xs)

theorem adjGood_index {A : Type} (p : A → A → Bool) (xs : List A) :
    adjGood p xs = true ↔ ∀ i : Nat, ∀ hi : i+1<xs.length, p xs[i] xs[i+1] = true := by
  induction xs with
  | nil => simp [adjGood]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjGood]
    | cons b ys =>
      simp only [adjGood,Bool.and_eq_true,ih]
      constructor
      · rintro ⟨h,rest⟩ i hi
        cases i with
        | zero => exact h
        | succ j => exact rest j (by simpa using hi)
      · intro h
        exact ⟨h 0 (by simp),fun i hi => h (i+1) (by simpa using hi)⟩

theorem adj_strictInc (xs : List (Term Trace)) :
    adjGood (fun a b => compare spec a b == .lt) xs = strictInc spec xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys => simp only [adjGood,strictInc,ih]

theorem adj_strictNat (xs : List Nat) :
    adjGood (fun a b => a < b) xs = strictNat xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      simp only [adjGood,strictNat,ih]
      have h : (decide (a<b) : Bool) = (natCmp a b == .lt) := by
        by_cases h : a<b
        · simp [h,natCmp_lt h]
        · by_cases he : a=b
          · subst b; simp
          · have hgt : b<a := by omega
            simp [h,natCmp_gt hgt]
      rw [h]

theorem scan_zero_iff (f : PR 2) (x n : Nat) :
    at2 (firstNonzero f) n x = 0 ↔ ∀ i<n, at2 f i x=0 := by
  constructor
  · intro h i hi
    by_cases hn : at2 f i x=0
    · exact hn
    · exact False.elim (firstNonzero_some n i x ((lt_nat i n).mpr hi) hn h)
  · intro h
    apply firstNonzero_all
    intro i hi
    exact h i ((lt_nat i n).mp hi)

theorem badInc_zero (u : List Nat) (n : Nat) :
    badIncM (packN u) n = 0 ↔ strictNat u = true ∧ u.all (·<n) = true := by
  unfold badIncM
  rw [pack_width,scan_zero_iff,←adj_strictNat,adjGood_index,List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro i hi
      have hu : i<u.length := by omega
      have e := h i hu
      rw [badIncEntry_eval,pack_slot _ _ hu,pack_width,less_nat,less_nat] at e
      change (if u[i]<n then (if i+1<u.length then less u[i] (Rows.slot (S i) (packN u)) Z O else Z) else O) = 0 at e
      rw [ite_eq_left hi,show S i=i+1 from rfl,pack_slot _ _ hi,less_nat] at e
      by_cases hu' : u[i]<n <;> by_cases hcmp : u[i]<u[i+1] <;> simp [hu',hcmp] at e ⊢
      all_goals contradiction
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
      have e := h i hi
      rw [badIncEntry_eval,pack_slot _ _ hi,less_nat] at e
      by_cases h' : u[i]<n
      · simp [h']
      · rw [ite_eq_right h'] at e
        contradiction
  · rintro ⟨hadj,hbound⟩ i hi
    rw [badIncEntry_eval,pack_slot _ _ hi,pack_width,less_nat,less_nat]
    have hb : u[i]<n := of_decide_eq_true (hbound _ (List.getElem_mem hi))
    rw [ite_eq_left hb]
    by_cases h : i+1<u.length
    · change (if i+1<u.length then less u[i] (Rows.slot (i+1) (packN u)) Z O else Z) = 0
      rw [ite_eq_left h,pack_slot _ _ h,less_nat,ite_eq_left (of_decide_eq_true (hadj i h))]
      rfl
    · change (if i+1<u.length then _ else Z) = 0
      rw [ite_eq_right h]
      rfl


theorem badWord_zero (w : List (List Nat)) (n : Nat) :
    badWordM (packN (w.map packN)) n = 0 ↔
      w.all (fun u => strictNat u && u.all (·<n)) = true := by
  unfold badWordM
  rw [pack_width,List.length_map,scan_zero_iff,List.all_eq_true]
  constructor
  · intro h u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    have e := h i hi
    rw [badWordEntry_eval,pack_slot _ _ (by simpa using hi),List.getElem_map,badInc_zero] at e
    simpa only [Bool.and_eq_true] using e
  · intro h i hi
    rw [badWordEntry_eval,pack_slot _ _ (by simpa using hi),List.getElem_map,badInc_zero]
    simpa only [Bool.and_eq_true] using h _ (List.getElem_mem hi)

theorem hitInc_exact (u : List Nat) (j : Nat) :
    hitIncM (packN u) j = if u.contains j then 1 else 0 := by
  unfold hitIncM
  rw [pack_width,scan_any _ _ _ (fun i => if h : i<u.length then u[i]==j else false)]
  · congr 1
    apply propext
    simp only [List.any_eq_true,List.mem_range,List.contains_iff_mem]
    constructor
    · rintro ⟨i,hi,h⟩
      have e : u[i]=j := by simpa [hi] using h
      exact e ▸ List.getElem_mem hi
    · intro h
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
      exact ⟨i,hi,by simp [hi,he]⟩
  · intro i hi
    rw [hitIncEntry_eval,pack_slot _ _ hi,eqv_nat]
    simp [hi]
    rfl

theorem hitWord_exact (w : List (List Nat)) (j : Nat) :
    hitWordM (packN (w.map packN)) j = if w.any (fun u => u.contains j) then 1 else 0 := by
  unfold hitWordM
  rw [pack_width,List.length_map,scan_any _ _ _ (fun i => if h : i<w.length then w[i].contains j else false)]
  · congr 1
    apply propext
    simp only [List.any_eq_true,List.mem_range]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨w[i],List.getElem_mem hi,by simpa [hi] using h⟩
    · rintro ⟨u,hu,h⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
      exact ⟨i,hi,by simpa [hi] using h⟩
  · intro i hi
    rw [hitWordEntry_eval,pack_slot _ _ (by simpa using hi),List.getElem_map,hitInc_exact]
    simp [hi]

theorem missing_zero (w : List (List Nat)) (n : Nat) :
    missingM (packN (w.map packN)) n = 0 ↔
      (List.range n).all (fun i => w.any (fun u => u.contains i)) = true := by
  unfold missingM
  rw [scan_zero_iff,List.all_eq_true]
  constructor
  · intro h i hi
    have e := h i (List.mem_range.mp hi)
    rw [missingEntry_eval,hitWord_exact,cond_nat] at e
    by_cases p : (w.any (fun u => u.contains i))=true
    · exact p
    · rw [ite_eq_right p] at e
      exact False.elim (Nat.noConfusion e)
  · intro h i hi
    rw [missingEntry_eval,hitWord_exact,cond_nat,ite_eq_left (h i (List.mem_range.mpr hi))]
    rfl


theorem badSupport_zero (l : Nat) (xs : List (Term Trace))
    (g : Nat)
    (hz : ∀ x ∈ xs,zeroStage x)
    (ih : ∀ x ∈ xs, at1 legalCode (encode x)=1 ↔ legal spec g x=true) :
    let X := packN (xs.map encode)
    let t := collapseM l X
    badSupportM X (pairN t (tableM legalStep t))=0 ↔
       xs.all (legal spec g) = true ∧ strictInc spec xs = true := by
  dsimp only
  unfold badSupportM
  rw [pack_width,List.length_map,scan_zero_iff,List.all_eq_true,←adj_strictInc,adjGood_index]
  have entry (i : Nat) (hi : i<xs.length) :
      at2 badSupportEntry i (pairN (packN (xs.map encode))
        (pairN (collapseM l (packN (xs.map encode))) (tableM legalStep (collapseM l (packN (xs.map encode))))))=0 ↔
      legal spec g xs[i]=true ∧
      ∀ h : i+1<xs.length, compare spec xs[i] xs[i+1]=.lt := by
    rw [badSupportEntry_eval,pack_slot _ _ (by simpa using hi),List.getElem_map,
      lookup_correct_for _ _ _ (encode_support_lt l xs _ (List.getElem_mem hi)),←legal_at,
      pack_width,eqv_nat,less_nat]
    simp only [List.length_map]
    change (if at1 legalCode (encode xs[i])=1 then (if i+1<xs.length then _ else Z) else O)=0 ↔ _
    by_cases ha : legal spec g xs[i]=true
    · rw [ite_eq_left ((ih _ (List.getElem_mem hi)).mpr ha)]
      by_cases hb : i+1<xs.length
      · rw [ite_eq_left hb,show S i=i+1 from rfl,pack_slot _ _ (by simpa using hb),List.getElem_map,
          compare_parity _ _ (hz _ (List.getElem_mem hi)) (hz _ (List.getElem_mem hb)),eqv_nat]
        rw [show legal spec g xs[i]=true from ha]
        cases hc : compare spec xs[i] xs[i+1] <;> simp [ordCode,hb,hc,show (O:Nat)=1 from rfl,show (Z:Nat)=0 from rfl]
      · rw [ite_eq_right hb]
        simp [ha,hb]
        rfl
    · rw [ite_eq_right (fun h => ha ((ih _ (List.getElem_mem hi)).mp h))]
      simp [ha,show (O:Nat)=1 from rfl]
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      exact ((entry i hi).mp (h i hi)).1
    · intro i hi
      have hj : i<xs.length := by omega
      exact beq_iff_eq.mpr (((entry i hj).mp (h i hj)).2 hi)
  · rintro ⟨ha,hb⟩ i hi
    exact (entry i hi).mpr ⟨ha _ (List.getElem_mem hi),fun h => beq_iff_eq.mp (hb i h)⟩


theorem tri_nat (n : Nat) : tri n = Aperture.Batch.tri n := by
  induction n with
  | zero => exact triZ (M:=Nat)
  | succ n ih =>
    change tri (S n) = Aperture.Batch.tri (n+1)
    rw [triS,add_nat,ih]
    rfl

theorem pair_nat (a b : Nat) : pairN a b = Aperture.Batch.encode a b := by
  unfold pairN Aperture.Batch.encode
  rw [add_nat,tri_nat,add_nat]

theorem pack_nat (xs : List Nat) : packN xs = Aperture.KB.pack xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [packN,Aperture.KB.pack,consN,pair_nat,ih]
    rfl

theorem lengths_pack (w : List (List Nat)) :
    at1 lengthsCode (packN (w.map packN)) = packN (w.map List.length) := by
  apply wordExt
  · rw [lengths_width,pack_width,List.length_map,pack_width,List.length_map]
  · intro i hi
    have hw : i<w.length := by
      rw [lengths_width,pack_width,List.length_map,lt_nat] at hi
      exact hi
    have hh : i<ₚ Rows.width (packN (w.map packN)) := by
      rw [pack_width,List.length_map,lt_nat]
      exact hw
    rw [lengths_slot hh,pack_slot _ _ (by simpa using hw),List.getElem_map,pack_width,
      pack_slot _ _ (by simpa using hw),List.getElem_map]

theorem decode_history (g d : Nat) (w : List (List Nat)) (X : Nat) :
    at1 decodeSeat (collapseM (rawLabel (.history g d w)) X) =
      seat g d (packN (w.map List.length)) := by
  unfold rawLabel at1 decodeSeat seat
  simp only [labelsGD,labelsWord,labelPayload,labelPR,pra_eval,push,Fin.cases_zero,
    predS,fstPair,sndPair,consN,O]
  change pairN g (consN d (at1 lengthsCode (packN (w.map packN)))) = _
  rw [lengths_pack]
  rfl

theorem literalAccepted (g d : Nat) (w : List Nat) :
    at1 Aperture.Graded.Wide.literalValid (seat g d (packN w)) ≠ 0 ↔ accepted g d w=true := by
  change Aperture.Code.unary Aperture.Graded.Wide.literalValid (seat g d (packN w)) ≠ 0 ↔ _
  rw [Aperture.Graded.Wide.literalValidEq]
  have e : seat g d (packN w) + 1 = Aperture.KB.pack (g::d::w) := by
    change packN (g::d::w) = Aperture.KB.pack (g::d::w)
    exact pack_nat _
  rw [e,Aperture.KB.unpack_pack,accepted_exact]
  change (if Aperture.KB.valid (Aperture.Graded.cap g d true) w then (1:Nat) else 0) ≠ 0 ↔ _
  cases Aperture.KB.valid (Aperture.Graded.cap g d true) w <;> simp


def bounded (g : Nat) : Term Trace → Prop
  | .omega _ _ => True
  | .psi _ t xs => t.weight≤g ∧ ∀ x∈xs,bounded g x
termination_by a => a.size
decreasing_by exact Term.supportSmaller _ _ (by assumption)

theorem zeroStage_root (x : Term Trace) (h : zeroStage x) : x.stage=0 := by
  cases x with
  | omega s i => simpa [zeroStage,Term.stage] using h
  | psi s t xs => exact (show s=0 ∧ ∀ y∈xs,zeroStage y from by simpa [zeroStage] using h).1

theorem legalStep_endpoint (g d : Nat) (X tab : Nat) :
    at2 legalStep (collapseM (rawLabel (.endpoint g d)) X) tab =
      cond (badSupportM X (pairN (collapseM (rawLabel (.endpoint g d)) X) tab))
        (cond X O Z) Z := by
  unfold at2 legalStep Raw.tag payload f1 f2 labelPR supportPR rawLabel
  simp only [badSupport_eval,badWord_eval,missing_eval,width_eval,Exec.eqvE,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,predS,
    fstPair,sndPair]
  rfl

theorem pack_zero (xs : List Nat) : packN xs=0 ↔ xs=[] := by
  cases xs with
  | nil => simp [packN]
  | cons a xs => simp [packN,consN,show ∀ n:Nat, S n = n+1 from fun _ => rfl]

theorem check_flags (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    ((if A then if B then if C then if D then (0:Nat) else 1 else 0 else 0 else 0)=1) ↔
      A ∧ B ∧ C ∧ ¬D := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    simp [a,b,c,d]

theorem check_endpoint (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then if B then (1:Nat) else 0 else 0)=1) ↔ A∧B := by
  by_cases a : A <;> by_cases b : B <;> simp [a,b]

theorem legal_parity (g : Nat) (a : Term Trace) (az : zeroStage a) (bd : bounded g a) :
    at1 legalCode (encode a)=1 ↔ StagedBH.legal spec g a=true := by
  induction h : a.size using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases a with
    | omega s i =>
      rw [encode,legal_constant,omegaLegal]
      simp [show (O:Nat)=1 from rfl]
    | psi s t xs =>
      obtain ⟨rfl,hz⟩ : s=0 ∧ ∀ x∈xs,zeroStage x := by simpa [zeroStage] using az
      obtain ⟨hbd,hx⟩ : t.weight≤g ∧ ∀ x∈xs,bounded g x := by simpa [bounded] using bd
      have hi : ∀ x∈xs, at1 legalCode (encode x)=1 ↔ legal spec g x=true := by
        intro x hmem
        have hs := Term.supportSmaller (.psi 0 t xs) x hmem
        exact ih _ (by omega) x (hz x hmem) (hx x hmem) rfl
      have hs : xs.all (fun x => (x.stage≤0) && legal spec g x) = xs.all (legal spec g) := by
        apply StagedBH.listAllCongr
        intro x hm
        simp [zeroStage_root x (hz x hm)]
      rw [psiLegalEquation,hs,encode,legal_at,courseEqM]
      cases t with
      | history r d w =>
        rw [rawLabel,legalStep_history,cond_nat,cond_nat,cond_nat,cond_nat]
        rw [show (S (pairN Z (pairN (pairN r d) (packN (w.map packN))))) = rawLabel (.history r d w) from rfl]
        have hb := badSupport_zero (rawLabel (.history r d w)) xs g hz hi
        dsimp only at hb
        simp only [hb,badWord_zero,missing_zero,pack_width,List.length_map,decode_history]
        have hgd : r+d≤g := hbd
        simp only [spec,traceLegal,Trace.weight,Trace.grade,Trace.width,hgd,decide_true,Bool.true_and,Bool.and_eq_true,
          show (O:Nat)=1 from rfl,show (Z:Nat)=0 from rfl]
        have hacc := literalAccepted r d (w.map List.length)
        rw [←hacc,check_flags]
        simp only [incidenceOK,Bool.and_eq_true,and_assoc,and_left_comm,and_comm]
      | endpoint r d =>
        rw [legalStep_endpoint,cond_nat,cond_nat]
        have hb := badSupport_zero (rawLabel (.endpoint r d)) xs g hz hi
        dsimp only at hb
        simp only [hb,pack_zero]
        have hgd : r+d≤g := hbd
        simp only [spec,traceLegal,Trace.weight,Trace.grade,Trace.width,hgd,decide_true,Bool.true_and,Bool.and_eq_true,
          show (O:Nat)=1 from rfl,show (Z:Nat)=0 from rfl]
        rw [check_endpoint]
        simp only [beq_iff_eq,List.length_eq_zero_iff,List.map_eq_nil_iff,and_assoc,and_comm]


theorem legal_bound (g : Nat) (a : Term Trace) (ha : legal spec g a=true) :
    bounded g a := by
  induction h : a.size using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases a with
    | omega s i => simp [bounded]
    | psi s t xs =>
      have ht : spec.legal g s t xs.length=true := by
        rw [psiLegalEquation] at ha
        simp only [Bool.and_eq_true] at ha
        exact ha.1.1
      rw [bounded]
      refine ⟨?_,?_⟩
      · cases t <;> simp [spec,traceLegal] at ht ⊢ <;> exact ht.1
      · intro x hx
        have hs := Term.supportSmaller (.psi s t xs) x hx
        exact ih _ (by omega) x (legalSupport spec ha hx).2 rfl

theorem legal_zeroStage (g : Nat) (a : Term Trace) (ha : legal spec g a=true)
    (hs : a.stage=0) : zeroStage a := by
  induction h : a.size using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases a with
    | omega s i => simpa [zeroStage,Term.stage] using hs
    | psi s t xs =>
      rw [zeroStage]
      refine ⟨hs,?_⟩
      intro x hx
      have hb := legalSupport spec ha hx
      have hsize := Term.supportSmaller (.psi s t xs) x hx
      have hs' : x.stage=0 := by
        change s=0 at hs
        exact Nat.eq_zero_of_le_zero (hs ▸ hb.1)
      exact ih _ (by omega) x hb.2 hs' rfl

theorem legal_forward (g : Nat) (a : Term Trace)
    (ha : legal spec g a=true) (hs : a.stage=0) :
    at1 legalCode (encode a)=1 :=
  (legal_parity g a (legal_zeroStage g a ha hs) (legal_bound g a ha)).mpr ha

theorem bounded_mono (g h : Nat) (a : Term Trace) (le : g≤h) (bd : bounded g a) :
    bounded h a := by
  induction hsize : a.size using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases a with
    | omega s i => simp [bounded]
    | psi s t xs =>
      rw [bounded] at bd ⊢
      refine ⟨Nat.le_trans bd.1 le,?_⟩
      intro x hx
      have hs := Term.supportSmaller (.psi s t xs) x hx
      exact ih _ (by omega) x (bd.2 x hx) rfl

theorem bounded_exists (a : Term Trace) : ∃ g, bounded g a := by
  induction h : a.size using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases a with
    | omega s i => exact ⟨0,by simp [bounded]⟩
    | psi s t xs =>
      have hh : ∀ x∈xs, ∃ g,bounded g x := by
        intro x hx
        have hs := Term.supportSmaller (.psi s t xs) x hx
        exact ih _ (by omega) x rfl
      have aux : ∀ ys : List (Term Trace), (∀ x∈ys, ∃ g,bounded g x) → ∃ g, ∀ x∈ys,bounded g x := by
        intro ys
        induction ys with
        | nil => intro _; exact ⟨0,by simp⟩
        | cons y ys ih' =>
          intro e
          obtain ⟨g,hg⟩ := e y (by simp)
          obtain ⟨k,hk⟩ := ih' (fun x h => e x (List.mem_cons_of_mem y h))
          refine ⟨max g k,?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact bounded_mono _ _ _ (Nat.le_max_left _ _) hg
          · exact bounded_mono _ _ _ (Nat.le_max_right _ _) (hk x hx)
      obtain ⟨g,hg⟩ := aux xs hh
      refine ⟨max t.weight g,?_⟩
      rw [bounded]
      exact ⟨Nat.le_max_left _ _,fun x hx => bounded_mono _ _ _ (Nat.le_max_right _ _) (hg x hx)⟩

theorem legal_full_parity (a : Term Trace) (az : zeroStage a) :
    at1 legalCode (encode a)=1 ↔ ∃ g, legal spec g a=true := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := bounded_exists a
    exact ⟨g,(legal_parity g a az hg).mp h⟩
  · rintro ⟨g,hg⟩
    exact (legal_parity g a az (legal_bound g a hg)).mpr hg

#print axioms compare_parity
#print axioms legal_parity
#print axioms legal_full_parity
end FiniteTrace.ClockNative.Parity
