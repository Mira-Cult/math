import FiniteOrderCollapsing.ClockNative
import FiniteOrderCollapsingArithmetic.ClockNativeRawLegal

namespace FiniteTrace.ClockNative.Parity
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
open Coding Raw FiniteTrace.PRCourse
open StagedBH

def packN : List Nat → Nat
  | [] => 0
  | x::xs => consN x (packN xs)

theorem pack_width (xs : List Nat) : Rows.width (packN xs) = xs.length := by
  induction xs with
  | nil => exact widthNil
  | cons x xs ih => rw [packN,widthCons,ih]; rfl

theorem pack_slot (xs : List Nat) (i : Nat) (hi : i<xs.length) :
    Rows.slot i (packN xs) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact slotZ _ _
    | succ i =>
      have h : i<xs.length := by simpa using hi
      change Rows.slot (S i) (consN x (packN xs)) = xs[i]
      rw [slotS,ih i h]

def rawLabel : Trace → Nat
  | .history g d w => S (pairN Z (pairN (pairN g d) (packN (w.map packN))))
  | .endpoint g d => S (pairN O (pairN g d))

def encode : StagedBH.Term Trace → Nat
  | .omega _ i => constantM i
  | .psi _ l xs => collapseM (rawLabel l) (packN (xs.map encode))
termination_by a => a.size
decreasing_by exact Term.supportSmaller _ _ (by assumption)

def zeroStage : StagedBH.Term Trace → Prop
  | .omega s _ => s=0
  | .psi s _ xs => s=0 ∧ ∀ x ∈ xs, zeroStage x
termination_by a => a.size
decreasing_by exact Term.supportSmaller _ _ (by assumption)

def ordCode : Ordering → Nat
  | .eq => 0
  | .lt => 1
  | .gt => 2

theorem sub_nat (a b : Nat) : a ⊖ₚ b = a-b := by
  induction b with
  | zero => exact subZ _
  | succ b ih =>
    change a ⊖ₚ (S b) = a-(b+1)
    rw [subS,ih]
    have e : ∀ x : Nat, P x = x.pred := by
      intro x
      cases x with
      | zero => exact predZ
      | succ n => exact predS n
    rw [e,Nat.pred_eq_sub_one]
    omega

theorem lt_nat (a b : Nat) : a <ₚ b ↔ a<b := by
  unfold LTh LEq
  rw [sub_nat]
  change a+1-b=0 ↔ _
  omega

theorem cmpNat (a b : Nat) : numCmpM a b = ordCode (natCmp a b) := by
  unfold numCmpM natCmp compareOfLessAndEq
  rw [propext (lt_nat a b)]
  by_cases ha : a<b <;> by_cases he : a=b <;> simp [ha,he,ordCode] <;> rfl


def firstHit : List Nat → Nat
  | [] => 0
  | a::as => if a=0 then firstHit as else a

theorem firstHit_append (xs ys : List Nat) :
    firstHit (xs++ys) = if firstHit xs=0 then firstHit ys else firstHit xs := by
  induction xs with
  | nil => simp [firstHit]
  | cons a xs ih => by_cases h : a=0 <;> simp [firstHit,h,ih]

theorem scan_prefix (f : PR 2) (x n : Nat) :
    at2 (firstNonzero f) n x =
      firstHit ((List.range n).map (fun i => at2 f i x)) := by
  induction n with
  | zero => exact firstNonzero_zero f x
  | succ n ih =>
    change at2 (firstNonzero f) (S n) x = _
    rw [firstNonzero_succ,ih,List.range_succ,List.map_append,firstHit_append]
    by_cases hz : firstHit (List.map (fun i => at2 f i x) (List.range n))=0
    · rw [hz]; change cond Z (at2 f n x) Z = _; rw [condZ]; simp [firstHit]
    · rw [condNZ hz,ite_eq_right hz]


theorem firstHit_map_any (xs : List Nat) (p : Nat → Bool) :
    firstHit (xs.map (fun a => if p a then 1 else 0)) =
      (if xs.any p then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [firstHit,h,ih]

theorem scan_any (f : PR 2) (x n : Nat) (p : Nat → Bool)
    (he : ∀ i<n, at2 f i x = if p i then 1 else 0) :
    at2 (firstNonzero f) n x = if (List.range n).any p then 1 else 0 := by
  rw [scan_prefix,←firstHit_map_any]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact he i (List.mem_range.mp hi)

theorem cross_scan_parity (root q : Nat) (ys : List (Term Trace))
    (p : Term Trace → Ordering)
    (sm : ∀ y ∈ ys, pairN root (encode y)<ₚ q)
    (ih : ∀ y ∈ ys, at2 compareCode root (encode y) = ordCode (p y)) :
    crossM root (packN (ys.map encode)) (pairN q (tableM compareStep q)) =
      if ys.any (fun y => p y != .gt) then 1 else 0 := by
  unfold crossM
  rw [pack_width,List.length_map]
  rw [scan_any _ _ _ (fun i => if h : i<ys.length then p ys[i] != .gt else false)]
  · congr 1
    apply propext
    simp only [List.any_eq_true,List.mem_range]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨ys[i],List.getElem_mem hi,by simpa [hi] using h⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
      exact ⟨i,hi,by simpa [hi] using h⟩
  · intro i hi
    rw [crossEntry_eval,pack_slot _ _ (by simpa using hi),List.getElem_map,
      lookup_correct _ _ (sm _ (List.getElem_mem hi)),←compareCode_at,ih _ (List.getElem_mem hi)]
    simp only [dite_eq_left hi]
    cases p ys[i] <;> simp [ordCode,show (Z:Nat)=0 from rfl,show (O:Nat)=1 from rfl,show (lit 2:Nat)=2 from rfl]

theorem encode_support_lt (l : Nat) (xs : List (Term Trace)) (x : Term Trace) (hx : x∈xs) :
    encode x <ₚ collapseM l (packN (xs.map encode)) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have hn : i <ₚ Rows.width (packN (xs.map encode)) := by
    rw [pack_width,List.length_map,lt_nat]
    exact hi
  have h := support_child_lt l _ i hn
  rw [pack_slot _ _ (by simpa using hi),List.getElem_map] at h
  exact h

theorem less_nat (a b u v : Nat) :
    less a b u v = (if a<b then u else v) := by
  by_cases h : a<b
  · rw [Exec.small ((lt_nat a b).mpr h),ite_eq_left h]
  · have hb : b≤ₚ a := by
      unfold LEq
      rw [sub_nat]
      change b-a=0
      omega
    rw [Exec.large hb,ite_eq_right h]

theorem eqv_nat (a b u v : Nat) :
    eqv a b u v = (if a=b then u else v) := by
  by_cases h : a=b
  · rw [Exec.eqvHit _ _ h,ite_eq_left h]
  · rw [Exec.eqvMiss _ _ h,ite_eq_right h]

theorem cond_nat (a u v : Nat) :
    cond a u v = (if a=0 then u else v) := by
  by_cases h : a=0
  · subst a
    change cond (Z:Nat) u v = _
    rw [condZ]
    rfl
  · rw [condNZ h,ite_eq_right h]

theorem ordCode_eq_zero (o : Ordering) : ordCode o=0 ↔ o=.eq := by cases o <;> decide

theorem firstHit_lex (p : Nat → Nat → Ordering) (u v : List Nat) (he : u.length=v.length) :
    firstHit (List.zipWith (fun a b => ordCode (p a b)) u v) =
      ordCode (ClockNative.lexCmp p u v) := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons b v => simp at he
  | cons a u ih =>
    cases v with
    | nil => simp at he
    | cons b v =>
      have hh : u.length=v.length := by simpa using he
      simp only [List.zipWith_cons_cons,firstHit,ClockNative.lexCmp]
      rw [ih v hh]
      simp only [ordCode_eq_zero]
      by_cases h : p a b=.eq <;> simp [h]

theorem incidence_entry (l m : Nat) (xs ys : List (Term Trace))
    (p : Term Trace → Term Trace → Ordering)
    (ih : ∀ a ∈ xs, ∀ b ∈ ys, at2 compareCode (encode a) (encode b) = ordCode (p a b))
    (u v : List Nat) (i : Nat) (hu : i<u.length) (hv : i<v.length) :
    let X := packN (xs.map encode)
    let Y := packN (ys.map encode)
    let q := pairN (collapseM l X) (collapseM m Y)
    let e := pairN q (tableM compareStep q)
    at2 incEntry i (pairN (packN u) (pairN (packN v) (pairN X (pairN Y e)))) =
      ordCode (StagedBH.incidenceCmp p xs ys u[i] v[i]) := by
  dsimp only
  rw [incEntry_eval,pack_slot u i hu,pack_slot v i hv,pack_width,List.length_map,pack_width,List.length_map,less_nat,less_nat,cmpNat]
  by_cases hx : u[i]<xs.length
  · by_cases hy : v[i]<ys.length
    · rw [ite_eq_left hx,ite_eq_left hy]
      have hpx : u[i]<ₚ Rows.width (packN (xs.map encode)) := by
        rw [pack_width,List.length_map,lt_nat]; exact hx
      have hpy : v[i]<ₚ Rows.width (packN (ys.map encode)) := by
        rw [pack_width,List.length_map,lt_nat]; exact hy
      rw [lookup_correct _ _ (pair_both_lt (support_child_lt l _ _ hpx) (support_child_lt m _ _ hpy)),
        ←compareCode_at,pack_slot _ _ (by simpa using hx),pack_slot _ _ (by simpa using hy),
        List.getElem_map,List.getElem_map,ih _ (List.getElem_mem hx) _ (List.getElem_mem hy)]
      simp [StagedBH.incidenceCmp,hx,hy]
    · rw [ite_eq_left hx,ite_eq_right hy]
      simp [StagedBH.incidenceCmp,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hy)]
  · rw [ite_eq_right hx]
    simp [StagedBH.incidenceCmp,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hx)]

theorem inc_parity (l m : Nat) (xs ys : List (Term Trace))
    (p : Term Trace → Term Trace → Ordering)
    (ih : ∀ a ∈ xs, ∀ b ∈ ys, at2 compareCode (encode a) (encode b) = ordCode (p a b))
    (u v : List Nat) :
    let X := packN (xs.map encode)
    let Y := packN (ys.map encode)
    let q := pairN (collapseM l X) (collapseM m Y)
    let e := pairN q (tableM compareStep q)
    incM (packN u) (packN v) X Y e =
      ordCode (ClockNative.listCmp (StagedBH.incidenceCmp p xs ys) u v) := by
  dsimp only
  unfold incM ClockNative.listCmp
  rw [pack_width,pack_width,eqv_nat,cmpNat]
  by_cases he : u.length=v.length
  · rw [ite_eq_left he,he,natCmp_same]
    rw [scan_prefix]
    rw [←firstHit_lex _ u v he]
    congr 1
    apply List.ext_getElem
    · simp [he]
    · intro i hi hj
      have hu : i<u.length := by simpa [he] using hi
      have hv : i<v.length := by omega
      simp only [List.getElem_map,List.getElem_range,List.getElem_zipWith]
      exact incidence_entry l m xs ys p ih u v i hu hv
  · rw [ite_eq_right he]
    cases h : natCmp u.length v.length with
    | lt => rfl
    | gt => rfl
    | eq =>
      unfold natCmp compareOfLessAndEq at h
      by_cases hlt : u.length<v.length <;> simp [hlt,he] at h


def historyScan (p : Nat → Nat → Ordering) (u v : List (List Nat)) : Nat :=
  let a := firstHit ((List.range u.length).map (fun i =>
    match u[i]?,v[i]? with
    | some x,some y => ordCode (ClockNative.listCmp p x y)
    | _,_ => 1))
  if a=0 then (if u.length<v.length then 2 else 0) else a

theorem historyScan_cons (p : Nat → Nat → Ordering) (a b : List Nat) (u v : List (List Nat)) :
    historyScan p (a::u) (b::v) =
      if ClockNative.listCmp p a b=.eq then historyScan p u v else ordCode (ClockNative.listCmp p a b) := by
  unfold historyScan
  simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    List.getElem?_cons_zero,List.getElem?_cons_succ,firstHit,ordCode_eq_zero,Nat.add_lt_add_iff_right]
  by_cases h : ClockNative.listCmp p a b=.eq
  · simp [h]
  · simp [h,ordCode_eq_zero]

theorem historyScan_exact (p : Nat → Nat → Ordering) (u v : List (List Nat)) :
    historyScan p u v = ordCode (ClockNative.historyCmp p u v) := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil =>
      unfold historyScan
      simp [List.range_succ_eq_map,firstHit,ClockNative.historyCmp,ordCode]
    | cons b v =>
      rw [historyScan_cons,ih]
      simp only [ClockNative.historyCmp]
      by_cases h : ClockNative.listCmp p a b=.eq <;> simp [h]

theorem hist_parity (l m : Nat) (xs ys : List (Term Trace))
    (p : Term Trace → Term Trace → Ordering)
    (ih : ∀ a ∈ xs, ∀ b ∈ ys, at2 compareCode (encode a) (encode b) = ordCode (p a b))
    (u v : List (List Nat)) :
    let X := packN (xs.map encode)
    let Y := packN (ys.map encode)
    let q := pairN (collapseM l X) (collapseM m Y)
    let e := pairN q (tableM compareStep q)
    histM (packN (u.map packN)) (packN (v.map packN)) X Y e =
      ordCode (ClockNative.historyCmp (StagedBH.incidenceCmp p xs ys) u v) := by
  dsimp only
  unfold histM
  rw [pack_width,List.length_map,pack_width,List.length_map,less_nat,cond_nat,scan_prefix]
  rw [←historyScan_exact]
  unfold historyScan
  have h : (List.range u.length).map (fun i => at2 historyEntry i
      (pairN (packN (u.map packN)) (pairN (packN (v.map packN))
        (pairN (packN (xs.map encode)) (pairN (packN (ys.map encode))
        (pairN (pairN (collapseM l (packN (xs.map encode))) (collapseM m (packN (ys.map encode))))
          (tableM compareStep (pairN (collapseM l (packN (xs.map encode))) (collapseM m (packN (ys.map encode))))))))))) =
       (List.range u.length).map (fun i =>
          match u[i]?,v[i]? with
          | some x,some y => ordCode (ClockNative.listCmp (StagedBH.incidenceCmp p xs ys) x y)
          | _,_ => 1) := by
    apply List.map_congr_left
    intro i hi
    have hu : i<u.length := List.mem_range.mp hi
    rw [historyEntry_eval,pack_width,List.length_map,less_nat]
    by_cases hv : i<v.length
    · rw [ite_eq_left hv,pack_slot _ _ (by simpa using hu),pack_slot _ _ (by simpa using hv),
        List.getElem_map,List.getElem_map,inc_parity l m xs ys p ih]
      simp [hu,hv]
    · rw [ite_eq_right hv]
      simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hv)]
      rfl
  rw [h]
  rfl


theorem add_nat (a b : Nat) : a ⊕ₚ b = a+b := by
  induction b with
  | zero => exact addZ _
  | succ b ih => change a ⊕ₚ (S b) = a+(b+1); rw [addS,ih]; rfl

theorem splitCmp (a b c d : Nat) (o : Ordering) :
    (if a=b then (if c=d then ordCode o else ordCode (natCmp c d)) else ordCode (natCmp a b)) =
      ordCode (match natCmp a b with
      | .eq => match natCmp c d with | .eq => o | z => z
      | z => z) := by
  by_cases he : a=b <;> by_cases hlt : a<b <;>
    by_cases hf : c=d <;> by_cases hlt' : c<d <;>
    simp [natCmp,compareOfLessAndEq,he,hlt,hf,hlt']

theorem cross_result (b c : Bool) (o : Ordering) :
    (if (if b then (1:Nat) else 0)=0 then
      (if (if c then (1:Nat) else 0)=0 then ordCode o else lit 2) else O) =
      ordCode (if b then .lt else if c then .gt else o) := by
  cases b <;> cases c <;> rfl

theorem trace_parity (t u : Trace) (xs ys : List (Term Trace))
    (p : Term Trace → Term Trace → Ordering)
    (ih : ∀ a ∈ xs, ∀ b ∈ ys, at2 compareCode (encode a) (encode b) = ordCode (p a b)) :
    let X := packN (xs.map encode)
    let Y := packN (ys.map encode)
    let q := pairN (collapseM (rawLabel t) X) (collapseM (rawLabel u) Y)
    let e := pairN q (tableM compareStep q)
    traceM (rawLabel t) (rawLabel u) X Y e =
      ordCode (ClockNative.traceCmp t u (StagedBH.incidenceCmp p xs ys)) := by
  dsimp only
  cases t <;> cases u <;>
    simp only [rawLabel,traceM,gdM,labelTagM,labelDataM,predS,fstPair,sndPair,condZ,
      condNZ (show (O:Nat)≠Z from by decide),eqv_nat,cmpNat,add_nat,ClockNative.traceCmp,
      Trace.weight,Trace.grade,Trace.width]
  · rw [hist_parity _ _ xs ys p ih]
    exact splitCmp _ _ _ _ _
  · exact splitCmp _ _ _ _ .lt
  · exact splitCmp _ _ _ _ .gt
  · exact splitCmp _ _ _ _ .eq

theorem compare_parity (a b : Term Trace)
    (az : zeroStage a) (bz : zeroStage b) :
    at2 compareCode (encode a) (encode b) = ordCode (StagedBH.compare spec a b) := by
  induction h : a.size + b.size using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    cases a with
    | omega s i =>
      have hs : s=0 := by simpa [zeroStage] using az
      subst s
      cases b with
      | omega t j =>
        have ht : t=0 := by simpa [zeroStage] using bz
        subst t
        rw [encode,encode,compare_constants,cmpNat,StagedBH.omegaCompare]
      | psi t l ys =>
        obtain ⟨rfl,_⟩ : t=0 ∧ ∀ y∈ys,zeroStage y := by simpa [zeroStage] using bz
        rw [encode,encode,compare_constant_collapse,StagedBH.omegaBelowPsi']
        rfl
    | psi s t xs =>
      obtain ⟨rfl,hx⟩ : s=0 ∧ ∀ x∈xs,zeroStage x := by simpa [zeroStage] using az
      cases b with
      | omega j k =>
        have ht : j=0 := by simpa [zeroStage] using bz
        subst j
        rw [encode,encode,compare_collapse_constant,StagedBH.psiAboveOmega]
        rfl
      | psi s u ys =>
        obtain ⟨rfl,hy⟩ : s=0 ∧ ∀ y∈ys,zeroStage y := by simpa [zeroStage] using bz
        have hxsize : ∀ x∈xs, x.size < (Term.psi 0 t xs).size := fun x h => Term.supportSmaller _ _ h
        have hysize : ∀ y∈ys, y.size < (Term.psi 0 u ys).size := fun y h => Term.supportSmaller _ _ h
        have hxcmp : ∀ x∈xs, at2 compareCode (encode (.psi 0 u ys)) (encode x) =
            ordCode (compare spec (.psi 0 u ys) x) := by
          intro x hmem
          have hh := hxsize x hmem
          exact ih _ (by omega) _ _ bz (hx x hmem) rfl
        have hycmp : ∀ y∈ys, at2 compareCode (encode (.psi 0 t xs)) (encode y) =
            ordCode (compare spec (.psi 0 t xs) y) := by
          intro y hmem
          have hh := hysize y hmem
          exact ih _ (by omega) _ _ az (hy y hmem) rfl
        have hxy : ∀ x∈xs, ∀ y∈ys, at2 compareCode (encode x) (encode y) =
            ordCode (compare spec x y) := by
          intro x hxm y hym
          have h₁ := hxsize x hxm
          have h₂ := hysize y hym
          exact ih _ (by omega) _ _ (hx x hxm) (hy y hym) rfl
        rw [StagedBH.psiEquation,encode,encode,compare_collapses]
        dsimp only
        rw [cross_scan_parity _ _ ys _ ?_ (by simpa only [encode] using hycmp)]
        · rw [cross_scan_parity _ _ xs _ ?_ (by simpa only [encode] using hxcmp)]
          · rw [trace_parity t u xs ys _ hxy]
            rw [cond_nat,cond_nat]
            exact cross_result _ _ _
          · intro x hmem
            apply pair_sum_lt
            rw [addComm (collapseM (rawLabel t) (packN (xs.map encode)))]
            exact leAddLeft _ (encode_support_lt (rawLabel t) xs x hmem)
        · intro y hmem
          apply pair_sum_lt
          exact leAddLeft _ (encode_support_lt (rawLabel u) ys y hmem)

end FiniteTrace.ClockNative.Parity
