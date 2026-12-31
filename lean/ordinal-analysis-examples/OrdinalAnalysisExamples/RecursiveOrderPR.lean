import OrdinalAnalysisExamples.RecursivePresentation
import OrdinalAnalysisExamples.RelativeSearch
import OrdinalAnalysis.RankDiagonal

/-! Canonical PR copy of any computable numerical target order,
with an actual computable embedding into the copy. Each code
contains its index and the unique first successful bounded table
record, not a call to an unbounded interpreter. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RecursivePresentation
open OrdinalProperties.RelativeSearch
open OrdinalProperties.Diagonal
open Aperture Bridge Aperture.ComputabilityBridge

def testTable (A : Target) (k : Nat) : Nat :=
  bif k % 2 == 0 then (bif A.legal (k/2) then 1 else 0) else
  bif A.less (Nat.unpair (k/2)).1 (Nat.unpair (k/2)).2 then 1 else 0

theorem testTableComputable (A : Target) (lc : Computable A.legal)
    (bc : Computable₂ A.less) : Computable (testTable A) := by
  unfold testTable
  let half := (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  exact Computable.cond (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).to_comp
    (Computable.cond (lc.comp half) (Computable.const 1) (Computable.const 0))
    (Computable.cond (bc.comp (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp half))
      (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp half))) (Computable.const 1) (Computable.const 0))

def tableBound (n : Nat) : Nat := 2*((n+1)*(n+1))+2
theorem tableBoundPR : Primrec tableBound :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_mul.comp Primrec.succ Primrec.succ)) (Primrec.const 2)

theorem boundLegal (n : Nat) : 2*n < tableBound n := by
  unfold tableBound
  have : n ≤ (n+1)*(n+1) := by
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  omega

theorem boundCompare (n m : Nat) : 2*Nat.pair n m+1 < tableBound (max n m) := by
  have lt := Nat.pair_lt_max_add_one_sq n m
  rw [pow_two] at lt
  unfold tableBound
  omega

structure TableCode (A : Target) where
  valid : Nat → Nat → Bool
  lookup : Nat → Nat → Nat
  unique : ∀ n, ∃! t, valid n t = true
  read : ∀ n t i, valid n t = true → i<n → lookup (Nat.pair n t) i = testTable A i
  validPR : Primrec₂ valid
  lookupPR : Primrec₂ lookup

theorem tableExists (A : Target) (lc : Computable A.legal)
    (bc : Computable₂ A.less) : Nonempty (TableCode A) := by
  obtain ⟨c,unq,rd,vp,lp⟩ := canonicalRecords (testTable A) (testTableComputable A lc bc)
  exact ⟨⟨recordValid c,recordLookup c,unq,rd,vp,lp⟩⟩

def idx (raw : Nat) : Nat := (Nat.unpair raw).1
def time (raw : Nat) : Nat := (Nat.unpair raw).2

def tableRecord (raw : Nat) : Nat := Nat.pair (tableBound (idx raw)) (time raw)

def rawLegal {A : Target} (T : TableCode A) (raw : Nat) : Bool :=
  T.valid (tableBound (idx raw)) (time raw) && (T.lookup (tableRecord raw) (2*idx raw) == 1)

def rawLess {A : Target} (T : TableCode A) (x y : Nat) : Bool :=
  rawLegal T x && rawLegal T y &&
  (T.lookup (tableRecord (if idx x ≤ idx y then y else x)) (2*Nat.pair (idx x) (idx y)+1) == 1)

theorem indexPR : Primrec idx := Primrec.fst.comp Primrec.unpair
theorem timePR : Primrec time := Primrec.snd.comp Primrec.unpair
theorem tableRecordPR : Primrec tableRecord :=
  Primrec₂.natPair.comp (tableBoundPR.comp indexPR) timePR

theorem rawLegalPR {A : Target} (T : TableCode A) : Primrec (rawLegal T) := by
  unfold rawLegal
  exact Primrec.and.comp (T.validPR.comp (tableBoundPR.comp indexPR) timePR)
    (Primrec.beq.comp (T.lookupPR.comp tableRecordPR (Primrec.nat_mul.comp (Primrec.const 2) indexPR)) (Primrec.const 1))

theorem rawLessPR {A : Target} (T : TableCode A) : Primrec₂ (rawLess T) := by
  unfold Primrec₂ rawLess
  let x : Primrec (Prod.fst : Nat × Nat → Nat) := Primrec.fst
  let y : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let ix := indexPR.comp x
  let iy := indexPR.comp y
  let leP : Primrec₂ (fun a b : Nat => decide (a ≤ b)) := Primrec.nat_le.decide
  let big := Primrec.cond (leP.comp ix iy) y x
  let qry := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp ix iy))
  apply Primrec.of_eq (Primrec.and.comp (Primrec.and.comp ((rawLegalPR T).comp x) ((rawLegalPR T).comp y))
    (Primrec.beq.comp (T.lookupPR.comp (tableRecordPR.comp big) qry) (Primrec.const 1)))
  intro ⟨i,j⟩
  by_cases e : idx i ≤ idx j <;> simp [e]

theorem rawLegalExact {A : Target} (T : TableCode A) (x : Nat) :
    rawLegal T x = true ↔ T.valid (tableBound (idx x)) (time x) = true ∧ A.legal (idx x) = true := by
  simp only [rawLegal,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨v,l⟩
    have rd := T.read _ _ _ v (boundLegal (idx x))
    unfold tableRecord at l
    rw [rd] at l
    simp [testTable] at l
    exact ⟨v,l⟩
  · rintro ⟨v,l⟩
    refine ⟨v,?_⟩
    unfold tableRecord
    rw [T.read _ _ _ v (boundLegal (idx x))]
    simp [testTable,l]

theorem rawLessExact {A : Target} (T : TableCode A) (x y : Nat) :
    rawLess T x y = true ↔ rawLegal T x = true ∧ rawLegal T y = true ∧ A.less (idx x) (idx y) = true := by
  simp only [rawLess,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨hx,hy⟩,cmp⟩
    refine ⟨hx,hy,?_⟩
    by_cases e : idx x ≤ idx y
    · rw [ite_eq_left e] at cmp
      unfold tableRecord at cmp
      have lt := boundCompare (idx x) (idx y)
      rw [Nat.max_eq_right e] at lt
      rw [T.read _ _ _ ((rawLegalExact T y).mp hy).1 lt] at cmp
      simpa [testTable,show (2*Nat.pair (idx x) (idx y)+1)/2 = Nat.pair (idx x) (idx y) by omega] using cmp
    · rw [ite_eq_right e] at cmp
      unfold tableRecord at cmp
      have lt := boundCompare (idx x) (idx y)
      rw [Nat.max_eq_left (by omega : idx y ≤ idx x)] at lt
      rw [T.read _ _ _ ((rawLegalExact T x).mp hx).1 lt] at cmp
      simpa [testTable,show (2*Nat.pair (idx x) (idx y)+1)/2 = Nat.pair (idx x) (idx y) by omega] using cmp
  · rintro ⟨hx,hy,cmp⟩
    refine ⟨⟨hx,hy⟩,?_⟩
    by_cases e : idx x ≤ idx y
    · rw [ite_eq_left e]
      unfold tableRecord
      have lt := boundCompare (idx x) (idx y)
      rw [Nat.max_eq_right e] at lt
      rw [T.read _ _ _ ((rawLegalExact T y).mp hy).1 lt]
      simp [testTable,cmp,show (2*Nat.pair (idx x) (idx y)+1)/2 = Nat.pair (idx x) (idx y) by omega]
    · rw [ite_eq_right e]
      unfold tableRecord
      have lt := boundCompare (idx x) (idx y)
      rw [Nat.max_eq_left (by omega : idx y ≤ idx x)] at lt
      rw [T.read _ _ _ ((rawLegalExact T x).mp hx).1 lt]
      simp [testTable,cmp,show (2*Nat.pair (idx x) (idx y)+1)/2 = Nat.pair (idx x) (idx y) by omega]

def PRCopy {A : Target} (T : TableCode A) : Target where
  legal := rawLegal T
  less := rawLess T
  wf := Subrelation.wf (fun {x y} h => by
    obtain ⟨hx,_,cmp⟩ := (rawLessExact T x y).mp h.2
    exact ⟨((rawLegalExact T x).mp hx).2,cmp⟩) (InvImage.wf idx A.wf)

theorem computableInsertion {A : Target} (T : TableCode A) :
    ∃ f : Nat → Nat, Computable f ∧ (∀ n, idx (f n)=n) ∧
      (∀ n, A.legal n = true ↔ rawLegal T (f n)=true) ∧
      ∀ n m, A.legal n=true → A.legal m=true → A.less n m=true → rawLess T (f n) (f m)=true := by
  let p := fun n t : Nat => bif T.valid (tableBound n) t then 0 else 1
  have pp : Primrec₂ p :=
    Primrec.cond (T.validPR.comp (tableBoundPR.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0) (Primrec.const 1)
  have e : ∀ n, ∃ t, p n t = 0 := by
    intro n
    obtain ⟨t,ht,_⟩ := T.unique (tableBound n)
    exact ⟨t,by simp [p,ht]⟩
  obtain ⟨t,ct,correct,_⟩ := least (O := ∅) pp e
  have tc : Computable t := by
    apply Partrec.nat_iff.mpr
    exact Nat.RecursiveIn.partrec_of_oracle (fun _ h => False.elim h) ct
  let f := fun n => Nat.pair n (t n)
  refine ⟨f,Primrec₂.natPair.to_comp.comp Computable.id tc,fun n => by simp [f,idx],?_,?_⟩
  · intro n
    rw [rawLegalExact]
    have ok := correct n
    simp [p] at ok
    simp [f,idx,time,ok]
  · intro n m hn hm hlt
    apply (rawLessExact T _ _).mpr
    have okn := correct n
    have okm := correct m
    simp [p] at okn okm
    refine ⟨(rawLegalExact T _).mpr ?_,(rawLegalExact T _).mpr ?_,?_⟩
    · simp [f,idx,time,okn,hn]
    · simp [f,idx,time,okm,hm]
    · simpa [f,idx] using hlt

theorem exactCopy {A : Target} (T : TableCode A) :
    ∃ f : Nat → Nat, Computable f ∧ (∀ n, idx (f n)=n) ∧
      (∀ n, A.legal n = true ↔ rawLegal T (f n)=true) ∧
      (∀ n m, A.legal n=true → A.legal m=true →
        (A.less n m=true ↔ rawLess T (f n) (f m)=true)) ∧
      (∀ y, rawLegal T y=true → f (idx y)=y) := by
  obtain ⟨f,fc,ix,domains,forward⟩ := computableInsertion T
  refine ⟨f,fc,ix,domains,?_,?_⟩
  · intro n m hn hm
    exact ⟨forward n m hn hm,fun e => by simpa [ix] using ((rawLessExact T _ _).mp e).2.2⟩
  · intro y hy
    have va := ((rawLegalExact T y).mp hy)
    have hb := (domains (idx y)).mp va.2
    have vb := ((rawLegalExact T (f (idx y))).mp hb).1
    rw [ix] at vb
    obtain ⟨t,_,uniq⟩ := T.unique (tableBound (idx y))
    have eq := (uniq _ vb).trans (uniq _ va.1).symm
    have p := Nat.pair_unpair (f (idx y))
    have q := Nat.pair_unpair y
    change Nat.pair (idx (f (idx y))) (time (f (idx y))) = f (idx y) at p
    change Nat.pair (idx y) (time y) = y at q
    rw [ix,eq] at p
    exact p.symm.trans q

theorem literalCopy {A : Target} (T : TableCode A) :
    ∃ dom : PR 1, ∃ cmp : PR 2,
      (∀ x, dom.eval (cons x Fin.elim0) = (bif rawLegal T x then 1 else 0)) ∧
      ∀ x y, test cmp x y = (bif rawLess T x y then 1 else 0) := by
  have dp : Primrec (fun x => bif rawLegal T x then 1 else 0) :=
    Primrec.cond (rawLegalPR T) (Primrec.const 1) (Primrec.const 0)
  have cp : Primrec₂ (fun x y => bif rawLess T x y then 1 else 0) :=
    Primrec.cond (rawLessPR T) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨d,hd⟩ := literalPR (Nat.Primrec'.prim_iff₁.mpr dp)
  obtain ⟨c,hc⟩ := literalPR₂ cp
  exact ⟨d,c,fun x => hd _,hc⟩

#print axioms exactCopy
#print axioms literalCopy
#print axioms rawLegalPR
#print axioms rawLessPR
#print axioms computableInsertion
end OrdinalProperties.RecursivePresentation
