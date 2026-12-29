import SourceProofTransport.Source.StockPreparedNatPair

/-! Primitive finite header reflection for the actual prepared
NatMatrixCov.NatPair. The test never evaluates a proof Tree. -/
namespace StockNatPairLicensed
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov
open StockPreparedNatPair StockLinkedNumberTotal

def basisOK (k : Nat) (C : Br) (p : NumPlan) (i : Nat) : Bool :=
  match p.layout[i]? with
  | none => false
  | some b =>
    decide (C[b.port]? = some (pos (.number b.atSource)) ∧
      b.toTarget.check k C = true ∧
      b.toTarget.ends = (b.atSource,p.decode .nat i) ∧
      b.atSource.kind k [] = some (.obj 0) ∧
      (p.decode .nat i).kind k [] = some (.obj 0))

def bases (k : Nat) (C : Br) (p : NumPlan) : Bool :=
  (StockScopedNumber.uses p.term).all (basisOK k C p)

def accepts (k : Nat) (q : NatPair) : Bool :=
  decide (well k q.roof = true ∧
    q.roof[0]? = some (neg (.equality .nat q.l.value q.r.value)) ∧
    q.line.check k q.roof = true ∧
    q.line.ends = (q.l.value,q.r.value) ∧
    bases k q.roof q.l = true ∧ bases k q.roof q.r = true)

theorem basesSound {k : Nat} {C : Br} {p : NumPlan} (h : bases k C p = true) : Base k p C := by
  intro i mem
  have at' := List.all_eq_true.mp h i mem
  unfold basisOK at at'
  cases e : p.layout[i]? with
  | none => simp [e] at at'
  | some b =>
    rw [e] at at'
    obtain ⟨row,line,ends,ty,oc⟩ := of_decide_eq_true at'
    exact ⟨b,rfl,row,line,ends,OK.ofCheck ty,OK.ofCheck oc⟩

theorem sound {k : Nat} {q : NatPair} (hk : 1 < k) (h : accepts k q = true) :
    ∃ t, q.solve k = some t ∧ t.audit k q.roof = true := by
  obtain ⟨roof,row,line,ends,left,right⟩ := of_decide_eq_true h
  exact solveSome k q hk roof (memAt row) line ends (basesSound left) (basesSound right)

end StockNatPairLicensed
