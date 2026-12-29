import SourceProofTransport.Indexed.StockIndexedEigenRows

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedFormulaIncidence
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalBase (Origin Side physical older)
open StockCanonicalArc (RowsAt formIndex incidence Wanted)
open StockIndexedEigenRows (guardsAreOrderedKeys olderFormula)
open StockNominalShells (bracket guardsAt push)

theorem guardsLen (ν : Names) (c : Ctx) :
    (guardsAt ν c).length = (freeGuards c).length := by
  change (guardsAt ν c).length = (guardsAt names c).length
  rw [← guardsAreOrderedKeys ν,← guardsAreOrderedKeys names]
  simp

private theorem headAppend {α : Type} {xs ys : List α} {i : Nat} {a : α}
    (hit : xs[i]? = some a) : (xs++ys)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  exact hit

private theorem tailAppend {α : Type} {xs ys : List α} {i : Nat} {a : α}
    (hit : ys[i]? = some a) : (xs++ys)[xs.length+i]? = some a := by
  rw [List.getElem?_append_right (by omega)]
  simpa using hit

private theorem addOldLeft (ν : Names) (c : Ctx) (q : Seq) (frontRows : Br)
    {i : Nat} {a : Fm} (h : q.ant[i]? = some a) :
    (frontRows ++ bracket ν c q)[physical c q frontRows.length (.old .left i)]? = some (pos (form ν a)) := by
  unfold physical bracket
  rw [← guardsLen ν]
  have hit : (q.ant.map (fun u => pos (form ν u)))[i]? = some (pos (form ν a)) := by simp [h]
  simpa [List.append_assoc,List.length_append,Nat.add_assoc] using
    (tailAppend (xs:=frontRows++guardsAt ν c)
       (headAppend (ys:=q.suc.map (fun u => neg (form ν u))) hit))

private theorem addOldRight (ν : Names) (c : Ctx) (q : Seq) (frontRows : Br)
    {i : Nat} {a : Fm} (h : q.suc[i]? = some a) :
    (frontRows ++ bracket ν c q)[physical c q frontRows.length (.old .right i)]? = some (neg (form ν a)) := by
  unfold physical bracket
  rw [← guardsLen ν]
  have hit : (q.suc.map (fun u => neg (form ν u)))[i]? = some (neg (form ν a)) := by simp [h]
  simpa [List.append_assoc,List.length_append,Nat.add_assoc] using
    (tailAppend (xs:=frontRows++guardsAt ν c++q.ant.map (fun u => pos (form ν u))) hit)

inductive Match {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : Match P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      P a b → Match P as bs → Match P (a::as) (b::bs)

theorem matchByIndex {α β : Type} (P : α → β → Prop) (xs : List α) (ys : List β)
    (same : xs.length = ys.length)
    (point : ∀ i, ∀ h : i < xs.length, ∀ j : i < ys.length, P xs[i] ys[i]) :
    Match P xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp only [List.length_nil,List.length_cons] at same
    · exact .nil
    · omega
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      apply Match.cons (point 0 (by simp) (by simp))
      apply ih ys (by simpa using same)
      intro i h j
      exact point (i+1) (by simpa using h) (by simpa using j)

def AtFormula (c : Ctx) (q : Seq) (n : Nat) (roof : Br) (r : Origin) (a : Signed) : Prop :=
  ∃ i, formIndex c q n r = some i ∧ roof[i]? = some a

theorem formRows {c : Ctx} {q : Seq} {n : Nat} {roof : Br} {routes : List Origin} {rows : Br}
    (point : Match (AtFormula c q n roof) routes rows) :
    ∃ is, routes.mapM (formIndex c q n) = some is ∧ RowsAt roof is rows := by
  induction point with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons site prior ih =>
    obtain ⟨i,h,j⟩ := site
    obtain ⟨is,all,good⟩ := ih
    exact ⟨i::is,by simp [List.mapM_cons,h,all],.cons j good⟩

theorem oldLeft {ν ν' : Names} (c : Ctx) (q : Seq) (frontRows : Br) (start : Nat) (child : List Fm)
    (relevant : ∀ j a, child[j]? = some a →
      ∃ b, q.ant[start+j]? = some b ∧ form ν' a = form ν b) :
    Match (AtFormula c q frontRows.length (frontRows ++ bracket ν c q))
      (older .left start child.length) (child.map fun u => pos (form ν' u)) := by
  apply matchByIndex
  · simp [older]
  · intro i h j
    have ih : i < child.length := by simpa [older] using h
    obtain ⟨b,hb,eq⟩ := relevant i child[i] (List.getElem?_eq_getElem ih)
    have le := (List.getElem?_eq_some_iff.mp hb).choose
    refine ⟨physical c q frontRows.length (.old .left (start+i)),?_ ,?_⟩
    · simp [formIndex,older,le]
    · simpa [older,eq] using addOldLeft ν c q frontRows hb

theorem oldRight {ν ν' : Names} (c : Ctx) (q : Seq) (frontRows : Br) (start : Nat) (child : List Fm)
    (relevant : ∀ j a, child[j]? = some a →
      ∃ b, q.suc[start+j]? = some b ∧ form ν' a = form ν b) :
    Match (AtFormula c q frontRows.length (frontRows ++ bracket ν c q))
      (older .right start child.length) (child.map fun u => neg (form ν' u)) := by
  apply matchByIndex
  · simp [older]
  · intro i h j
    have ih : i < child.length := by simpa [older] using h
    obtain ⟨b,hb,eq⟩ := relevant i child[i] (List.getElem?_eq_getElem ih)
    have le := (List.getElem?_eq_some_iff.mp hb).choose
    refine ⟨physical c q frontRows.length (.old .right (start+i)),?_ ,?_⟩
    · simp [formIndex,older,le]
    · simpa [older,eq] using addOldRight ν c q frontRows hb

theorem introduced {ν : Names} (c : Ctx) (q : Seq) (frontRows : Br) {i : Nat} {m : Signed}
    (h : frontRows[i]? = some m) :
    AtFormula c q frontRows.length (frontRows ++ bracket ν c q) (.introduced i) m :=
  ⟨i,by simp [formIndex,physical,(List.getElem?_eq_some_iff.mp h).choose],headAppend h⟩

theorem appendRows {C : Br} {is js : List Nat} {as bs : Br}
    (u : RowsAt C is as) (v : RowsAt C js bs) :
    RowsAt C (is++js) (as++bs) := by
  induction u with
  | nil => exact v
  | cons e _ ih => exact .cons e ih

theorem combine {W : Wanted} {C : Br}
    (_roof : C = bracket W.parent.names W.context W.endQ)
    (guards : ∃ gs, W.arc.guards.mapM (fun x => StockCanonicalArc.guardIndex W.context
       W.arc.formArc.added.length x.origin) = some gs ∧
      RowsAt (W.arc.formArc.added ++ C) gs (guardsAt W.inner.names W.innerCtx))
    (left : Match (AtFormula W.context W.endQ W.arc.formArc.added.length (W.arc.formArc.added ++ C))
      W.arc.formArc.lhs (W.innerQ.ant.map (fun q => pos (form W.inner.names q))))
    (right : Match (AtFormula W.context W.endQ W.arc.formArc.added.length (W.arc.formArc.added ++ C))
      W.arc.formArc.rhs (W.innerQ.suc.map (fun q => neg (form W.inner.names q)))) :
    ∃ is, incidence W.context W.endQ W.arc = some is ∧
      RowsAt (W.arc.formArc.added ++ C) is (bracket W.inner.names W.innerCtx W.innerQ) := by
  obtain ⟨gs,g,hg⟩ := guards
  obtain ⟨ls,l,hl⟩ := formRows left
  obtain ⟨rs,r,hr⟩ := formRows right
  exact ⟨gs++ls++rs,by simp [incidence,g,l,r],appendRows (appendRows hg hl) hr⟩

#print axioms oldLeft
#print axioms oldRight
#print axioms combine
end StockIndexedFormulaIncidence
