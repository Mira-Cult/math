import NearTrailingXR

namespace NearTrailingXR
open Z2LexicalBM4Shadow NearPackedCut

private theorem traceR (col gap n : Nat) :
    parentTrace col gap (List.replicate n 3) = List.replicate n (col-gap) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [parentTrace,List.replicate_succ,ih]

theorem parentRowsEnd {A : Matrix} {z r : Nat} {body : List Nat}
    (atCol : A[z]?=some body) (endRow : body.length≤r) : parent A r z=none := by
  cases eq : parent A r z with
  | none => rfl
  | some q =>
    obtain ⟨c,v,hc,hr⟩ := Z2LexicalBM4ShadowTotal.parent_row_exists eq
    have e : c=body := Option.some.inj (hc.symm.trans atCol)
    subst c
    rw [List.getElem?_eq_none endRow] at hr
    cases hr

def nearWords (H : Nat) (i : Nat) : List Nat :=
  if i=1 then 2::List.replicate H 3 else if i=2 then [2,3,2] else []

def restartWords (H : Nat) (i : Nat) : List Nat :=
  if i=1 then 2::List.replicate H 3 else if i=2 then 2::2::List.replicate H 3 else []

private theorem matrixSecond (H p w r : Nat) :
    (parentTrace 1 0 (2::List.replicate H 3))[r]? =
      parent (NearParent.matrix H p w) r 1 := by
  simp only [parentTrace,traceR]
  by_cases hr : r<H
  · rw [NearParent.p1 H p w r hr]
    simp [hr]
  · rw [parentRowsEnd (A:=NearParent.matrix H p w) (z:=1)
      (body:=List.replicate H 1) (by simp [NearParent.matrix]) (by simpa using hr)]
    simp [hr]

theorem nearEncoded (H : Nat) (positive : 0<H) :
    Encodes (NearGeneratedRoute.near H) (nearWords H) := by
  have eq : NearGeneratedRoute.near H=NearParent.matrix H 1 0 := by
    simp [NearGeneratedRoute.near,NearParent.matrix,NearParent.lastCol]
  rw [eq]
  intro i hi r
  have ii : i<3 := by simpa [NearParent.matrix] using hi
  have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl|rfl|rfl
  · simp [nearWords,parentTrace,NearParent.p0]
  · simpa [nearWords] using matrixSecond H 1 0 r
  · have trace : parentTrace 2 0 (nearWords H 2)=[1] := rfl
    rw [trace]
    by_cases rH : r<H
    · rw [NearParent.p2 H 1 0 r rH]
      cases r <;> simp
    · rw [parentRowsEnd (A:=NearParent.matrix H 1 0) (z:=2)
        (body:=NearParent.lastCol H 1 0) (by simp [NearParent.matrix])
        (by rw [NearParent.lastLength H 1 0 (by omega)]; omega)]
      exact List.getElem?_eq_none (by simp; omega)

theorem restartEncoded (H : Nat) (positive : 0<H) :
    Encodes (expand (NearGeneratedRoute.near H) 1) (restartWords H) := by
  have eq : expand (NearGeneratedRoute.near H) 1=NearParent.matrix H 0 H := by
    rw [NearPackedCut.nearRestart H positive]
    simp [NearParent.matrix,NearParent.lastCol]
  rw [eq]
  intro i hi r
  have ii : i<3 := by simpa [NearParent.matrix] using hi
  have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl|rfl|rfl
  · simp [restartWords,parentTrace,NearParent.p0]
  · simpa [restartWords] using matrixSecond H 0 H r
  · have trace : parentTrace 2 0 (restartWords H 2)=List.replicate H 0 := by
      simp [restartWords,parentTrace,traceR]
    rw [trace]
    by_cases rH : r<H
    · rw [NearParent.p2 H 0 H r rH]
      simp [rH]
    · rw [parentRowsEnd (A:=NearParent.matrix H 0 H) (z:=2)
        (body:=NearParent.lastCol H 0 H) (by simp [NearParent.matrix])
        (by rw [NearParent.lastLength H 0 H (by omega)]; omega)]
      simp [rH]

#print axioms restartEncoded
end NearTrailingXR
