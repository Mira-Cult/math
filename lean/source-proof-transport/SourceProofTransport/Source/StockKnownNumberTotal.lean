import SourceProofTransport.Source.StockLinkedNumberTotal
import SourceProofTransport.Source.StockTheoryNatCovKits

/-! Private unrun no-refusal bridge for the exact all29 compound Number
policy once its independently replayed source rows are supplied. -/
namespace StockKnownNumberTotal
open Z3Source RichGentzen RichGentzen.Signed
open StockLogicalInput23 (GuardRequest variableKey)
open StockTheoryLeafEnvelope (nominal)
open StockScopedLinkedNumber (Basis Layout guarded usable)
open StockLinkedNumberTotal

theorem usedInScope (c : Ctx) (t : NumTm) (wt : t.wf c = true) :
    ∀ i ∈ StockScopedNumber.uses t, i < c.depth .nat := by
  induction t with
  | var j =>
    intro i hm
    have e : i = j := by simpa [StockScopedNumber.uses] using hm
    subst i
    have v : decide (j < c.depth .nat) = true :=
      (Bool.and_eq_true_iff.mp wt).2
    exact of_decide_eq_true v
  | zero => simp [StockScopedNumber.uses]
  | succ a ih => exact ih wt
  | add a b ih jh | mul a b ih jh =>
    intro i hi
    have w : a.wf c = true ∧ b.wf c = true := Bool.and_eq_true_iff.mp wt
    rw [StockScopedNumber.uses,List.mem_append] at hi
    exact hi.elim (ih w.1 i) (jh w.2 i)

def GroundNames (ν : Names) : Prop := ∀ s i, ∃ n, ν s i = .p s.level n

theorem pushGround {ν : Names} (h : GroundNames ν) (s : SortTy) (n : Nat) :
    GroundNames (StockNominalShells.push ν s (.p s.level n)) := by
  intro t i
  by_cases e : t = s
  · subst t
    cases i with
    | zero => exact ⟨n,by simp [StockNominalShells.push]⟩
    | succ i =>
      obtain ⟨j,hj⟩ := h s i
      exact ⟨j,by simpa [StockNominalShells.push] using hj⟩
  · obtain ⟨j,hj⟩ := h t i
    exact ⟨j,by simpa [StockNominalShells.push,e] using hj⟩

theorem foldGround (bs : List StockTheoryLeafEnvelope.Binder) (ν : Names)
    (h : GroundNames ν) :
    GroundNames (bs.foldl (fun ν b =>
      StockNominalShells.push ν b.sort (.p b.sort.level b.nominal)) ν) := by
  induction bs generalizing ν with
  | nil => exact h
  | cons b bs ih =>
    rw [List.foldl_cons]
    exact ih _ (pushGround h b.sort b.nominal)

theorem nominalGround (bs : List StockTheoryLeafEnvelope.Binder) :
    GroundNames (nominal bs) :=
  foldGround bs names (fun _ i => ⟨i,rfl⟩)

theorem natOK {k : Nat} {ν : Names} (h : GroundNames ν) (hk : 1 < k) (i : Nat) :
    OK k [] (ν .nat i) (.obj 0) := by
  obtain ⟨n,e⟩ := h .nat i
  rw [e]
  exact .p (by simpa [SortTy.level] using (show 0 < k by omega))

theorem layoutAt (ν : Names) (c : Ctx) (p i : Nat) (hi : i < c.depth .nat) :
    (StockTheoryNatCovKits.selfLayout ν c p)[i]? =
      some ⟨ν .nat i,p+i,.refl (ν .nat i)⟩ := by
  simp [StockTheoryNatCovKits.selfLayout,List.getElem?_map,List.getElem?_range hi]

/-- Original sidecar fact: every used authored variable has its real old
Number guard at the predeclared inherited offset. No membership search
selects an equal-printed guard at a different position. -/
def OriginalRows (r : GuardRequest) (ν : Names) (t : NumTm) : Prop :=
  ∀ i ∈ StockScopedNumber.uses t,
    r.goal[r.prefixLen+i]? = some (pos (.number (ν .nat i)))

theorem knownNumbersSome (r : GuardRequest) (t : NumTm)
    (hwit : r.witness = .num t) (nonvar : variableKey (.num t) = none)
    (kind : r.sort = .nat) (hk : 1 < r.context.length)
    (wt : t.wf r.context = true) (hC : well r.context.length r.goal = true)
    (h : let ν := nominal (r.current.map (fun x => ⟨x.issuer,x.sort,x.label⟩))
         let a := num ν t
         r.object = a ∧ r.negative = .number a ∧
           r.goal[0]? = some (neg r.negative) ∧ OriginalRows r ν t) :
    ∃ p, StockTheoryNatCovKits.knownNumbers r = some (StockLogicalBase.embed p) ∧
      p.audit r.context.length r.goal = true := by
  let bs : List StockTheoryLeafEnvelope.Binder :=
    r.current.map (fun x => ⟨x.issuer,x.sort,x.label⟩)
  let ν := nominal bs
  let k := r.context.length
  let L := StockTheoryNatCovKits.selfLayout ν r.context r.prefixLen
  obtain ⟨obj,negE,row,rows⟩ := h
  change OriginalRows r ν t at rows
  have gate : guarded k ν L r.goal t = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hd := usedInScope r.context t wt i hi
    have ty : OK k [] (ν .nat i) (.obj 0) := natOK (nominalGround bs) hk i
    have e : L[i]? = some ⟨ν .nat i,r.prefixLen+i,.refl (ν .nat i)⟩ :=
      layoutAt ν r.context r.prefixLen i hd
    simp [usable,e,rows i hi,Line.ends,Line.check,ty.check]
  have typed (i : Nat) (hi : i ∈ StockScopedNumber.uses t) (b : Basis)
      (e : L[i]? = some b) : OK k [] b.atSource (.obj 0) ∧ OK k [] (ν .nat i) (.obj 0) := by
    have hd := usedInScope r.context t wt i hi
    have q := layoutAt ν r.context r.prefixLen i hd
    change L[i]? = _ at q
    rw [e] at q
    have bEq := Option.some.inj q
    subst b
    exact ⟨natOK (nominalGround bs) hk i,natOK (nominalGround bs) hk i⟩
  have negAt : neg (.number (num ν t)) ∈ r.goal := by
    apply memAt (i := 0)
    simpa only [negE] using row
  obtain ⟨p,hp,ha⟩ := prepareNumberSome hk hC gate negAt typed
  have hfields : r.sort = .nat ∧ 1 < r.context.length ∧ r.object = num ν t ∧
      r.negative = .number (num ν t) ∧ r.goal[0]? = some (neg r.negative) :=
    ⟨kind,hk,obj,negE,row⟩
  refine ⟨p,?_ ,ha⟩
  simp [StockTheoryNatCovKits.knownNumbers,hwit,nonvar,ν,bs,L,hfields,wt,hp]

end StockKnownNumberTotal
