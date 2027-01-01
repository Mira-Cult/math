import PASigmaReceiptModel436.ReceiptEnvInverse

/-! Exact inversion of every accepted truth-mode receipt. This does not
assume the formula code or receipt is standard. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard Aperture.PRA.Packed.WordIndex
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard SigmaWitness
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n
attribute [local instance] Classical.propDecidable

def atomM (k : Nat) (a b : M) := pairN (lit k) (pairN a b)
def negM (a : M) := pairN (lit 4) a
def impM (a b : M) := pairN (lit 3) (pairN a b)
def allM (x a : M) := pairN (lit 5) (pairN x a)
def andM (a b : M) := negM (impM a (negM b))
def orM (a b : M) := impM (negM a) b
def exM (x a : M) := negM (allM x (negM a))
def boundedM (x b a : M) := allM x (impM (atomM 1 (pairN Z x) b) a)

def envRel (x v e f : M) : Prop :=
  ∀ i : M, at2 wordGetDPR i f=if i=x then v else at2 wordGetDPR i e

def TrueChild (r e : M) : Prop := acceptedM r ∧ ⟦mode I,r⟧=O ∧ ⟦env I,r⟧=e

inductive TruthView (f e : M) : Prop where
  | atom (l n : Bool) (a b : M)
      (hf : f=if n then negM (atomM (if l then 1 else 0) a b) else atomM (if l then 1 else 0) a b)
      (truth : atomTruth l n (at2 termEvalPR a e) (at2 termEvalPR b e)) : TruthView f e
  | binary (disj : Bool) (a b : M)
      (hf : f=if disj then orM ⟦form I,a⟧ ⟦form I,b⟧ else andM ⟦form I,a⟧ ⟦form I,b⟧)
      (ha : acceptedM a) (hb : acceptedM b)
      (truth : if disj then TrueChild a e ∨ TrueChild b e else TrueChild a e ∧ TrueChild b e) : TruthView f e
  | existential (x v a : M)
      (hf : f=exM x ⟦form I,a⟧)
      (ha : acceptedM a) (mode : ⟦mode I,a⟧=O) (upd : envRel x v e ⟦env I,a⟧) : TruthView f e
  | universal (x b a rows : M)
      (hf : f=boundedM x b ⟦form I,a⟧)
      (child : ∀ i, i<ₚ at2 termEvalPR b e→
          let c:=at2 wordGetDPR i rows
          acceptedM c ∧ ⟦mode I,c⟧=O ∧ ⟦form I,c⟧=⟦form I,a⟧ ∧ envRel x i e ⟦env I,c⟧) : TruthView f e

private theorem noSyntax {r : M} (h : ⟦mode I,r⟧=O) : ⟦mode I,r⟧≠Z := by rw [h];exact Equations.nz _

private theorem atomView (r : M) (k : Nat) (l n : Bool) (hm : ⟦mode I,r⟧=O)
    (h : holdsM acceptedM I r (atomic k l n)) : TruthView ⟦form I,r⟧ ⟦env I,r⟧ := by
  cases l <;> cases n <;>
    simp only [atomic,both,holdsM,unlessSyntax,runCM,runIM,termOK,runHeightM,runValueM,atom,neg,runPM,runIncM,runFM,runTM,
      Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true] at h
  all_goals
    obtain ⟨_,hf,_,_,truth⟩:=h
  · exact TruthView.atom false false _ _ hf (truth.resolve_left (noSyntax hm))
  · exact TruthView.atom false true _ _ hf (truth.resolve_left (noSyntax hm))
  · exact TruthView.atom true false _ _ hf (truth.resolve_left (noSyntax hm))
  · exact TruthView.atom true true _ _ hf (truth.resolve_left (noSyntax hm))

private theorem binaryView (r : M) (k : Nat) (d : Bool) (hm : ⟦mode I,r⟧=O)
    (h : holdsM acceptedM I r (binary k d)) : TruthView ⟦form I,r⟧ ⟦env I,r⟧ := by
  let a:=Aperture.PRA.Packed.F ⟦payload I,r⟧
  let b:=Aperture.PRA.Packed.G ⟦payload I,r⟧
  cases d <;>
    simp only [binary,both,holdsM,unlessSyntax,truth,runCM,runIM,runPM,runFM,runTM,fieldMode,fieldForm,fieldEnv,
      Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true,andE,orE,implies,neg] at h
  all_goals
    simp only [runIM] at h
    obtain ⟨_,ha,hb,hf,ht⟩:=h
    have ta:=ha.2
    have tb:=hb.2
    have hh:=ht.resolve_left (noSyntax hm)
  · apply TruthView.binary false a b hf ta tb
    exact ⟨⟨ta,hh.1⟩,⟨tb,hh.2⟩⟩
  · apply TruthView.binary true a b hf ta tb
    exact hh.imp (fun x=>⟨ta,x⟩) (fun x=>⟨tb,x⟩)

private theorem exView (r : M) (hm : ⟦mode I,r⟧=O)
    (h : holdsM acceptedM I r existential) : TruthView ⟦form I,r⟧ ⟦env I,r⟧ := by
  let x:=Aperture.PRA.Packed.F ⟦payload I,r⟧
  let v:=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G ⟦payload I,r⟧)
  let a:=Aperture.PRA.Packed.G (Aperture.PRA.Packed.G ⟦payload I,r⟧)
  simp only [existential,both,holdsM,unlessSyntax,runCM,runIM,runPM,runFM,runTM,fieldForm,fieldMode,existsE,forallE,neg,true_and,and_true] at h
  simp only [runIM] at h
  obtain ⟨_,ha,hf,ht⟩:=h
  have hh:=ht.resolve_left (noSyntax hm)
  apply TruthView.existential x v a hf ha.2 hh.1
  simpa only [envRel,x,v,a,fieldEnv,runFM,runTM,runIM] using envCheckModelOut _ _ _ _ _ _ _ hh.2

private theorem allView (r : M) (hm : ⟦mode I,r⟧=O)
    (h : holdsM acceptedM I r universal) : TruthView ⟦form I,r⟧ ⟦env I,r⟧ := by
  let x:=Aperture.PRA.Packed.F ⟦payload I,r⟧
  let b:=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G ⟦payload I,r⟧)
  let a:=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G ⟦payload I,r⟧))
  let rows:=Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G ⟦payload I,r⟧))
  simp only [universal,both,holdsM,unlessSyntax,termOK,runHeightM,runValueM,runFM,runTM,runPM,runIM,runCM,runLenM,runGetM,
    boundedE,forallE,implies,atom,fieldForm,true_and,and_true] at h
  simp only [runIM] at h
  obtain ⟨_,_,_,_,hf,ht⟩:=h
  have hh:=ht.resolve_left (noSyntax hm)
  apply TruthView.universal x b a rows hf
  intro i hi
  have hc := hh.2 i hi
  simp only [runFM,runTM,runIM,fstPair,sndPair,runUpM,runGetM,fieldMode,fieldForm] at hc
  simp only [runIM] at hc
  refine ⟨hc.1.2,hc.2.1,hc.2.2.1,?_⟩
  simpa only [envRel,x,b,a,rows,fieldEnv,runFM,runTM,runIM,runUpM,runGetM,fstPair,sndPair] using envCheckModelOut _ _ _ _ _ _ _ hc.2.2.2

/-- The guard itself chooses exactly one of these real local truth
rules. The result gives all child receipts without selecting a branch
of an unused disjunction. -/
theorem truthView (r : M) (ha : acceptedM r) (hm : ⟦mode I,r⟧=O) :
    TruthView ⟦form I,r⟧ ⟦env I,r⟧ := by
  have h:holdsM acceptedM I r guard := (acceptsLocalModel guard r).mp ha
  have hh := (holdsEither _ _ _ _).mp h.2
  obtain ⟨g,hg,ht⟩:=hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact atomView r 0 false false hm ht
  · exact atomView r 1 true false hm ht
  · exact atomView r 2 false true hm ht
  · exact atomView r 3 true true hm ht
  · exact binaryView r 4 false hm ht
  · exact binaryView r 5 true hm ht
  · exact exView r hm ht
  · exact allView r hm ht

#print axioms truthView
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
