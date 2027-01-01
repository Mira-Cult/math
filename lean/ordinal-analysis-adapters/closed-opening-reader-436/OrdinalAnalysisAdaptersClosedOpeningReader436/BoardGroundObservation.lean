import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLogicalRelation
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardSimulationRank
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem atomGuardZero {x : Cell} {l : Link} {r : Bool} {h j : Nat} {u : Cell}
    (e : atom (.guard h l r x)=some (0,j,u)) :
    ∃ i,atom x=some (0,i,u) ∧ l.get r 0 i=some j := by
  simp only [atom] at e
  cases ex : atom x with
  | none => simp [ex] at e
  | some w =>
    obtain ⟨c,i,v⟩:=w
    cases c with
    | zero =>
      cases eg : l.get r 0 i with
      | none => simp [ex,eg] at e
      | some a =>
        simp [ex,eg] at e
        rcases e with ⟨rfl,rfl⟩
        exact ⟨i,rfl,eg⟩
    | succ c =>
      cases eg : l.get r (c+1) i <;> simp [ex,eg] at e

theorem wrapZero (d : Nat) (x : Cell) (i : Nat) (u : Cell) :
    atom (wrap d x)=some (0,i,u) ↔ atom x=some (0,i,u) := by
  constructor
  · intro h
    obtain ⟨j,hj,hg⟩:=atomGuardZero h
    have e : j=i := by simpa [Link.get] using hg
    simpa [e] using hj
  · intro h
    simp [wrap,atom,h,Link.get]

theorem askAccChange {m d : Nat} {x f : Cell}
    (h : Acc (Edge (board m d)) (.run x [.ask f])) (y : Cell) :
    Acc (Edge (board m d)) (.run y [.ask f]) := by
  constructor
  intro t ht
  cases ht
  exact h.inv (.move x [] (.ask f) _)

theorem askTreeChange {m d : Nat} {x y f : Cell}
    (h : Acc (Edge (board m d)) (.run x [.ask f]))
    (h' : Acc (Edge (board m d)) (.run y [.ask f])) :
    physicalTree m d (.run x [.ask f]) h=physicalTree m d (.run y [.ask f]) h' := by
  rw [physicalTreeNext,physicalTreeNext]
  rfl

def observerRaw : Term := .app (.lam ((Term.app (.var 0) (.num 0)).weaken)) .draw

theorem observerRawExact {Γ : List Ty} (hv : Γ[0]?=some O) :
    (observe (var 0 hv (valueTypePF .out 0 (by decide)))).term=observerRaw := rfl

theorem observerTail (op : ParameterFreeReaders.Op) (n : Nat) (v : Value) :
    QuietPath op (.eval (Term.app (.var 1) (.num 0)) [.num n,v] .done)
      (.call v (.num 0) .done) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

theorem observeTree (op : ParameterFreeReaders.Op) (v : Value)
    (h : Acc (Step op) (.eval observerRaw [v] .done)) :
    ∃ hc : Acc (Step op) (.call v (.num 0) .done),
      readerTree op (.eval observerRaw [v] .done) h=.node (fun _ =>readerTree op _ hc) := by
  have ht (n : Nat) : Acc (Step op) (.eval (Term.app (.var 1) (.num 0)) [.num n,v] .done) :=
    (((((h.inv .app).inv .lam).inv .argument).inv (.draw (n:=n))).inv .function).inv .beta
  have hc := (observerTail op 0 v).acc (ht 0)
  refine ⟨hc,?_⟩
  change readerTree op (.eval (.app (.lam ((Term.app (.var 0) (.num 0)).weaken)) .draw) [v] .done) h=_
  rw [tickTree op (Term.app (.var 0) (.num 0)) [v] h]
  apply congrArg ReturnTree.node
  funext n
  change totalReader op (.eval (Term.app (.var 1) (.num 0)) [.num n,v] .done)=_
  rw [totalReaderAcc (ht n)]
  exact (observerTail op n v).treeEq (ht n)

/-- The real ground observation step is paid by the real target draw.
A matching gate follows the actual Ask relation; all other terminal
observations have no remaining rank. -/
theorem relatedObserve (m d : Nat) (op : ParameterFreeReaders.Op) (Q : SlotBank)
    (x : Cell) (v : Value) (hr : Related m d op .out 0 Q x v) :
    LocalEndSim m d op (.run x [.observe]) (.eval observerRaw [v] .done) := by
  intro hp hc
  obtain ⟨ht,he⟩:=observeTree op v hc
  rw [he,physicalTreeNext]
  change Sim (fun _ _=>True) (.node _) (.node _)
  apply Sim.pay id
  intro a
  change Sim (fun _ _=>True) (terminalize (physicalTree m d (step (board m d) x [] a .observe) _)) _
  cases ex : atom (wrap d x) with
  | none =>
    have es : step (board m d) x [] a .observe=.blocked := by simp [step,board,ex]
    have hs : Acc (Edge (board m d)) .blocked := es ▸ hp.inv (.move x [] .observe a)
    rw [physicalTreeCongr es _ hs,physicalTreeBlocked]
    trivial
  | some w =>
    obtain ⟨c,i,u⟩:=w
    by_cases e : c=0 ∧ i=0
    · obtain ⟨rfl,rfl⟩:=e
      have h := hr u ((wrapZero d x 0 u).mp ex)
      rcases h with rfl|⟨f,rfl,hf⟩
      · have es : step (board m d) x [] a .observe=.run x [] := by simp [step,board,ex]
        have hs : Acc (Edge (board m d)) (.run x []) := es ▸ hp.inv (.move x [] .observe a)
        rw [physicalTreeCongr es _ hs,physicalTreeReturn]
        trivial
      · have es : step (board m d) x [] a .observe=.run x [.ask f] := by simp [step,board,ex]
        have hx : Acc (Edge (board m d)) (.run x [.ask f]) := es ▸ hp.inv (.move x [] .observe a)
        have hd := askAccChange hx .dot
        have eq := askTreeChange hx hd
        have hm := hf hd ht
        rw [physicalTreeCongr es _ hx,eq]
        exact hm
    · have es : step (board m d) x [] a .observe=.blocked := by
        cases c <;> cases i <;> simp_all [step,board]
      have hs : Acc (Edge (board m d)) .blocked := es ▸ hp.inv (.move x [] .observe a)
      rw [physicalTreeCongr es _ hs,physicalTreeBlocked]
      trivial

#print axioms relatedObserve
end Aperture.Graded.Port.DirectReader
