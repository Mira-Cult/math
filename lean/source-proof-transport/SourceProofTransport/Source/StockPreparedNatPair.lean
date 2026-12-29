import SourceProofTransport.Source.StockKnownNumberTotal
import SourceProofTransport.Source.StockNatMatrixCov

/-! Proof checker completeness for one actual prepared NatPair. Only
the two typed, position-checked Number challenges and the current signed
equality port are assumed; no completed literal or successful solve. -/
namespace StockPreparedNatPair
open Z3Source RichGentzen RichGentzen.Signed
open StockNatMatrixCov
open StockScopedLinkedNumber (guarded Basis prepareNumber)
open StockLinkedNumberTotal StockLocalNumberCheck StockTesterGoodGuards

def Base (k : Nat) (p : NumPlan) (C : Br) : Prop :=
  ∀ i ∈ StockScopedNumber.uses p.term, ∃ b,
    p.layout[i]? = some b ∧
    C[b.port]? = some (pos (.number b.atSource)) ∧
    b.toTarget.check k C = true ∧ b.toTarget.ends = (b.atSource,p.decode .nat i) ∧
    OK k [] b.atSource (.obj 0) ∧ OK k [] (p.decode .nat i) (.obj 0)

theorem hereOrOld {α : Type} (S C : List α) (i : Nat) :
    (S ++ C)[S.length+i]? = C[i]? := by
  induction S with
  | nil => simp
  | cons x S ih =>
    change (x :: (S ++ C))[(S.length+1)+i]? = C[i]?
    rw [show S.length+1+i = (S.length+i)+1 by omega]
    exact ih

theorem layoutShift (p : NumPlan) (n i : Nat) :
    (p.layoutAt n)[i]? = (p.layout[i]?).map (fun b : StockScopedLinkedNumber.Basis => {b with port := n+b.port}) := by
  simp [NumPlan.layoutAt,List.getElem?_map]

theorem shifted (k : Nat) (p : NumPlan) (S C : Br)
    (h : Base k p C) :
    guarded k p.decode (p.layoutAt S.length) (S++C) p.term = true ∧
    (∀ i ∈ StockScopedNumber.uses p.term, ∀ b, (p.layoutAt S.length)[i]? = some b →
      OK k [] b.atSource (.obj 0) ∧ OK k [] (p.decode .nat i) (.obj 0)) := by
  have at' (i : Nat) (hi : i ∈ StockScopedNumber.uses p.term) :
      ∃ b, (p.layoutAt S.length)[i]? = some b ∧
        (S++C)[b.port]? = some (pos (.number b.atSource)) ∧
        b.toTarget.check k (S++C) = true ∧ b.toTarget.ends = (b.atSource,p.decode .nat i) ∧
        OK k [] b.atSource (.obj 0) ∧ OK k [] (p.decode .nat i) (.obj 0) := by
    obtain ⟨b,e,row,line,ends,ty,ty'⟩ := h i hi
    refine ⟨{b with port := S.length+b.port}, ?_,?_,?_,ends,ty,ty'⟩
    · simp [layoutShift,e]
    · simpa only [hereOrOld] using row
    · exact lineMono b.toTarget (fun x hx => List.mem_append_right S hx) line
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨b,e,row,line,ends,_,_⟩ := at' i hi
    simp [StockScopedLinkedNumber.usable,e,row,line,ends]
  · intro i hi b look
    obtain ⟨b',e,_,_,_,ty,ty'⟩ := at' i hi
    rw [look] at e
    have same : b = b' := Option.some.inj e
    subst b'
    exact ⟨ty,ty'⟩

theorem wellNeg {k : Nat} {C : Br} {x : E}
    (h : well k C = true) (hx : OK k [] x .fm) : well k (neg x::C) = true := by
  have ex := hx.check
  change (decide (x.kind k [] = some .fm) && well k C) = true
  simp [ex,h]

theorem atFormula {k : Nat} {C : Br} {x : E}
    (h : well k C = true) (hx : neg x ∈ C) : OK k [] x .fm := by
  exact (well_iff.mp h) _ hx

theorem conjInv {k : Nat} {a b : E} (h : OK k [] (.conj a b) .fm) :
    OK k [] a .fm ∧ OK k [] b .fm := by
  cases h with
  | conj l r => exact ⟨l,r⟩

/-- Both source-authored lower plans have their own support layout. Two
Number challenges are constructed, then an oriented equality clash.
The positive inherited roof and head equality have not been changed. -/
theorem solveSome (k : Nat) (p : NatPair) (hk : 1 < k)
    (wellC : well k p.roof = true)
    (port : neg (.equality .nat p.l.value p.r.value) ∈ p.roof)
    (line : p.line.check k p.roof = true) (ends : p.line.ends = (p.l.value,p.r.value))
    (left : Base k p.l p.roof) (right : Base k p.r p.roof) :
    ∃ t, p.solve k = some t ∧ t.audit k p.roof = true := by
  let a := p.l.value
  let b := p.r.value
  let n := E.number a
  let m := E.number b
  let e := E.eq a b
  let I := E.conj m e
  let C := p.roof
  have hE : OK k [] (.conj n I) .fm := atFormula wellC port
  obtain ⟨hN,hI⟩ := conjInv hE
  have hI' : OK k [] (.conj m e) .fm := hI
  obtain ⟨hM,_⟩ := conjInv hI'
  have hL := shifted k p.l [neg n] C left
  have hR := shifted k p.r [neg m,neg I] C right
  obtain ⟨l,el,al⟩ := prepareNumberSome hk (wellNeg wellC hN) hL.1
    (List.Mem.head _) hL.2
  obtain ⟨r,er,ar⟩ := prepareNumberSome hk (wellNeg (wellNeg wellC hI) hM) hR.1
    (List.Mem.head _) hR.2
  let S := neg e :: neg I :: C
  have c : p.line.check k S = true :=
    lineMono p.line (fun x hx => List.Mem.tail _ (List.Mem.tail _ hx)) line
  have edge : (Tree.clashE p.line).check k S = true := by
    simp only [Tree.check,c,Bool.true_and,ends]
    exact decide_eq_true (show neg e ∈ S from List.Mem.head _)
  have rightOK : (Tree.andF m e r (.clashE p.line)).check k (neg I :: C) = true :=
    andFChecked (List.Mem.head _) (Bool.and_eq_true_iff.mp ar).2 edge
  have ok : (Tree.andF n I l (.andF m e r (.clashE p.line))).check k C = true :=
    andFChecked port (Bool.and_eq_true_iff.mp al).2 rightOK
  let out := Tree.andF n I l (.andF m e r (.clashE p.line))
  have audit : out.audit k C = true := Bool.and_eq_true_iff.mpr ⟨wellC,ok⟩
  refine ⟨out,?_ ,audit⟩
  have el' : prepareNumber k p.l.decode (p.l.layoutAt 1) p.l.term (neg n::C) = some l := el
  have er' : prepareNumber k p.r.decode (p.r.layoutAt 2) p.r.term (neg m::neg I::C) = some r := er
  simp [NatPair.solve,← show a = p.l.value from rfl,← show b = p.r.value from rfl,
    ends, n, m, e, I, C, el', er', out, audit]

end StockPreparedNatPair
