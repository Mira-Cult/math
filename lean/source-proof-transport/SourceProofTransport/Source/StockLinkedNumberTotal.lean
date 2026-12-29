import SourceProofTransport.Source.StockTesterGoodGuards
import SourceProofTransport.Source.StockScopedLinkedNumber

/-! Private unrun exact proof candidate for the actual linked Number
program on every written NumTm. No numeral expansion, no evaluator
outside the authored syntax, no incoming proof normalization. -/
namespace StockLinkedNumberTotal
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget StockLocalNumberCheck StockTesterGoodCore StockTesterGoodGuards
open StockScopedLinkedNumber (Basis Layout program guarded usable prepareNumber)
open StockPALeavesSymbolicThree (impF rightF testBody stepBody)
open StockPALeavesSymbolicSix (base shift scale fromOldNumber close)

structure BasisGood (k : Nat) (C : Br) (dest : E) (b : Basis) : Prop where
  anchorOK : OK k [] b.atSource (.obj 0)
  destOK : OK k [] dest (.obj 0)
  positive : pos (.number b.atSource) ∈ C
  checked : b.toTarget.check k C = true
  ends : b.toTarget.ends = (b.atSource,dest)

/-- Layout entries themselves are selected by authored source var index.
The exact positional Boolean gate is proved/checked independently, before
admitting this typed family to the program proof. -/
def LayoutGood (k : Nat) (ν : Names) (L : Layout) (C : Br) (t : NumTm) : Prop :=
  ∀ i ∈ StockScopedNumber.uses t, ∃ b, L[i]? = some b ∧ BasisGood k C (ν .nat i) b

theorem BasisGood.later {k C D dest b} (h : BasisGood k C dest b) (p : Above C D) :
    BasisGood k D dest b :=
  ⟨h.anchorOK,h.destOK,retain p _ h.positive,lineMono _ (retain p) h.checked,h.ends⟩

theorem numTyped {k : Nat} {ν : Names} (hk : 0 < k) (t : NumTm)
    (h : ∀ i ∈ StockScopedNumber.uses t, OK k [] (ν .nat i) (.obj 0)) :
    OK k [] (num ν t) (.obj 0) := by
  induction t with
  | var i => exact h i (by simp [StockScopedNumber.uses])
  | zero => exact .zero hk
  | succ a ih => exact .succ (ih (by simpa [StockScopedNumber.uses] using h))
  | add a b ih jh =>
    exact .add (ih (fun i m => h i (by simp [StockScopedNumber.uses,m])))
      (jh (fun i m => h i (by simp [StockScopedNumber.uses,m])))
  | mul a b ih jh =>
    exact .mul (ih (fun i m => h i (by simp [StockScopedNumber.uses,m])))
      (jh (fun i m => h i (by simp [StockScopedNumber.uses,m])))

theorem layoutTyped {k ν L Γ t} (h : LayoutGood k ν L Γ t) (hk : 0 < k) :
    OK k [] (num ν t) (.obj 0) :=
  numTyped hk t (fun i m => by
    obtain ⟨b,_,p⟩ := h i m
    exact p.destOK)

theorem programGood {k : Nat} {ν : Names} {L : Layout} {Γ : Br}
    (hk : 1 < k) (t : NumTm) (good : LayoutGood k ν L Γ t) :
    RecipeGood k Γ (num ν t) (program ν L t) := by
  have hk0 : 0 < k := by omega
  induction t with
  | var i =>
    obtain ⟨b,look,hb⟩ := good i (by simp [StockScopedNumber.uses])
    intro Δ q hΔ hq C K hC tail
    have hc := hb.later (chain hΔ hC)
    simp only [program,look]
    by_cases e : b.atSource = ν .nat i
    · simp only [ite_eq_left e]
      have tail' : Continues k C (q.view b.atSource) K := by simpa [e,num] using tail
      exact fromOldChecked hq hk hC hc.anchorOK hc.positive tail'
    · simp only [ite_eq_right e]
      apply fromOldChecked hq hk hC hc.anchorOK hc.positive
      intro D hD hm
      have hbD := hc.later hD
      exact hq.moveOK (chain hC hD) hbD.anchorOK hbD.destOK hm hbD.checked hbD.ends
        (continuesLater hD tail)
  | zero =>
    intro Δ q _ hq C K hC tail
    exact hq.startOK hC tail
  | succ a ih =>
    have aa : LayoutGood k ν L Γ a := by simpa [LayoutGood,StockScopedNumber.uses] using good
    have aOK := layoutTyped aa hk0
    intro Δ q hΔ hq C K hC tail
    simp only [program]
    apply ih aa hΔ hq hC
    intro D hD hp
    exact hq.stepOK (chain hC hD) aOK hp (continuesLater hD tail)
  | add a b ih jh =>
    have aa : LayoutGood k ν L Γ a := fun i m => good i (by simp [StockScopedNumber.uses,m])
    have bb : LayoutGood k ν L Γ b := fun i m => good i (by simp [StockScopedNumber.uses,m])
    have aOK := layoutTyped aa hk0
    intro Δ q hΔ hq C K hC tail
    simp only [program]
    have Q := shiftGood hq aOK (ih aa hΔ hq) hk0
    exact jh bb hΔ Q hC tail
  | mul a b ih jh =>
    have aa : LayoutGood k ν L Γ a := fun i m => good i (by simp [StockScopedNumber.uses,m])
    have bb : LayoutGood k ν L Γ b := fun i m => good i (by simp [StockScopedNumber.uses,m])
    have aOK := layoutTyped aa hk0
    intro Δ q hΔ hq C K hC tail
    simp only [program]
    have aa' : RecipeGood k Δ (num ν a) (program ν L a) := by
      intro E e p h
      exact ih aa (chain hΔ p) h
    have Q := scaleGood hq aOK aa' hk0
    exact jh bb hΔ Q hC tail

theorem memAt {α : Type} {C : List α} {i : Nat} {x : α} (e : C[i]? = some x) :
    x ∈ C := by
  induction C generalizing i with
  | nil => simp at e
  | cons a C ih =>
    cases i with
    | zero =>
      have h : a = x := by simpa using e
      subst x
      exact .head _
    | succ i => exact .tail _ (ih (by simpa using e))

/-- Transfer the actual positional gate to the typed support predicate.
The anchor and destination sort certificates are independent obligations
of the source scope; a mere successful Eq-Line Boolean is not their proof. -/
theorem layoutOfGuarded {k ν L C t}
    (gate : guarded k ν L C t = true)
    (typed : ∀ i ∈ StockScopedNumber.uses t, ∀ b, L[i]? = some b →
      OK k [] b.atSource (.obj 0) ∧ OK k [] (ν .nat i) (.obj 0)) :
    LayoutGood k ν L C t := by
  intro i hi
  have u : usable k ν L C i = true := List.all_eq_true.mp gate i hi
  cases e : L[i]? with
  | none => simp [usable,e] at u
  | some b =>
    simp only [usable,e,Bool.and_eq_true,decide_eq_true_eq] at u
    obtain ⟨bOK,tOK⟩ := typed i hi b e
    exact ⟨b,rfl,⟨bOK,tOK,memAt u.1.1,u.2,u.1.2⟩⟩

/-- No-refusal of the exact Number recipe at its original signed guard
branch, independent of whether this branch belongs to a theory leaf
or a logical AllL/ExR witness. -/
theorem prepareNumberSome {k ν L C t}
    (hk : 1 < k) (hC : well k C = true)
    (gate : guarded k ν L C t = true)
    (m : neg (E.number (num ν t)) ∈ C)
    (typed : ∀ i ∈ StockScopedNumber.uses t, ∀ b, L[i]? = some b →
      OK k [] b.atSource (.obj 0) ∧ OK k [] (ν .nat i) (.obj 0)) :
    ∃ p, prepareNumber k ν L t C = some p ∧ p.audit k C = true := by
  let v := num ν t
  let w := E.p 1 (bound C)
  let i := E.invariant w
  let j := E.induct w
  let G := E.conj i j
  let z := E.ap w .zero
  let M := E.ap w v
  let D := neg (E.arr G M)::C
  let H := rightF G M D
  let F := [pos z,pos (stepBody w),pos i,pos j] ++ H
  let q := base w
  have good := layoutOfGuarded gate typed
  have hF : Above C F := chain (chain (more C [neg (E.arr G M)]) (rightFAbove G M D))
    (more H [pos z,pos (stepBody w),pos i,pos j])
  have wOK : OK k [] w (.obj 1) := .p hk
  have tq : TesterGood k F q := baseGood wOK (by simp [F,i])
    (by simp [F]) (by simp [F,z])
  have go : (program ν L t q F (fun _ => close q v)).check k F = true :=
    programGood hk t good hF tq (same F) (fun E hE hp =>
      closeChecked hp (retain hE _ (by simp [F,H,rightF,q,base,StockPALeavesSymbolicSix.Tester.view,M])))
  have stepDone :
      (Tree.andT z (stepBody w) (program ν L t q F (fun _ => close q v))).check k
        (pos i::pos j::H) = true :=
    andTChecked (by simp [j,E.induct,z,stepBody]) go
  have both :
      (Tree.andT i j (.andT z (stepBody w) (program ν L t q F (fun _ => close q v)))).check k
        H = true :=
    andTChecked (by simp [H,rightF,G]) stepDone
  let core := impF G M (.andT i j (.andT z (stepBody w) (program ν L t q F (fun _ => close q v))))
  have hcore : core.check k D = true := StockCanonicalSpec.impF_check (List.Mem.head _) both
  have vOK := layoutTyped good (show 0 < k by omega)
  let out := Tree.fresh 1 (testBody v) (bound C) core
  have verified : out.check k C = true := by
    unfold out
    apply freshChecked m (Nat.le_refl _)
    change core.check k (neg (E.plug w 0 (testBody v)) :: C) = true
    rw [openedTest (closedOfOK wOK) (closedOfOK vOK)]
    exact hcore
  have audit : out.audit k C = true := by simp [Tree.audit,hC,verified]
  refine ⟨out,?_ ,audit⟩
  change (if !(guarded k ν L C t) then none else
    if out.audit k C then some out else none) = some out
  simp [gate,audit]

end StockLinkedNumberTotal
