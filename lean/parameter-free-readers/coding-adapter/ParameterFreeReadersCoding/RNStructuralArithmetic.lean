import ParameterFreeReadersCoding.RNProgramTools

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code Buchholz RowRealizability

/-- Finite numerical disjunction of the exact principal pair graphs. -/
def pairCover (a p : Argument) : Nat → Formula
  | 0 => .bot
  | n+1 => unionFormula (pairCover a p n) (principalPairAtom n a p)

theorem rowMemberTruth (p t : Nat) :
    rowPrefixTruth 0 [11,p,t] ↔ principalDecode p∈letters (uncode t) := by
  change prefixTruth 0 [11,p,t] ↔ _
  exact memberTruth _ _

theorem rowLegalTruth (t : Nat) : rowPrefixTruth 0 [t] ↔ Legal (uncode t) :=
  legalPRExact _

theorem rowLTTruth (u t : Nat) : rowPrefixTruth 3 [u,t] ↔ LT (uncode u) (uncode t) := by
  change test comparePR u t=1 ↔ _
  simpa only [code_uncode] using comparePRTerm (uncode u) (uncode t)

theorem rowFTruth (i t u : Nat) :
    rowPrefixTruth 2 [i,t,u] ↔ uncode u∈F i (uncode t) := by
  change eval3 firstGeneratorPR t i u=1 ↔ _
  rw [firstGeneratorPRExact]
  by_cases h : uncode u∈F i (uncode t) <;> simp [h]

theorem rowOTruth (i t : Nat) :
    rowPrefixTruth 1 [i,t] ↔ O i (uncode t) := by
  change test OPR i t=1 ↔ _
  rw [OPRExact]
  by_cases h : O i (uncode t) <;> simp [h]

theorem pairCoverTruth (ν : Nat → Nat) (a p : Argument) (n i : Nat) (hi : i<n)
    (h : rowPrefixTruth 0 [12,i,argNat ν a,argNat ν p]) :
    formulaTruth rowPrefixTruth ν (pairCover a p n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    by_cases hlt : i<n
    · exact False.elim (hn (ih hlt))
    · have he : i=n := by omega
      subst i
      exact h

theorem pairCoverQF (a p : Argument) (n : Nat) : (pairCover a p n).qf := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨⟨ih,True.intro⟩,True.intro⟩

theorem pairCoverAvoid (a p : Argument) (n : Nat) : AvoidFrom 0 (pairCover a p n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨⟨ih,True.intro⟩,by simp [principalPairAtom,AvoidFrom,rowSymbol]⟩

theorem pairCoverVars (a p : Argument) (n : Nat) :
    ∀ v∈(pairCover a p n).vars,v∈a.vars++p.vars := by
  induction n with
  | zero => simp [pairCover,Formula.vars]
  | succ n ih =>
    intro v hv
    simp [pairCover,unionFormula,principalPairAtom,Formula.vars,Argument.vars] at hv
    rcases hv with hv|hv
    · exact ih v hv
    · exact List.mem_append.mpr hv

def rnTagCoverMatrix (m k : Nat) : Formula :=
  .imp (legalAtom (.var 2)) (.imp (ltAtom (.var 2) (.lit (code (B m (k+1)))))
    (.imp (memberAtom (.var 1) (.var 2)) (pairCover (.var 0) (.var 1) (m+1))))
def rnTagCoverStatement (m k : Nat) : Formula := .all (.all (existsF (rnTagCoverMatrix m k)))

theorem rnTagCoverCorrect (m k : Nat) (ν : Nat → Nat)
    (ha : ν 0=(Aperture.Batch.decode (ν 1)).2) :
    formulaTruth rowPrefixTruth ν (rnTagCoverMatrix m k) := by
  intro hL hlt hm
  change rowPrefixTruth 0 [ν 2] at hL
  change rowPrefixTruth 3 [ν 2,code (B m (k+1))] at hlt
  change rowPrefixTruth 0 [11,ν 1,ν 2] at hm
  have hleg := (rowLegalTruth _).mp hL
  have hlt' : LT (uncode (ν 2)) (B m (k+1)) := by
    simpa only [uncode_code] using (rowLTTruth _ _).mp hlt
  have hmem := (rowMemberTruth _ _).mp hm
  let p := principalDecode (ν 1)
  have htag := letter_below_single hleg hlt' hmem
  have hi : p.1<m+1 := by
    rcases htag with h|⟨h,_⟩
    · change p.1<m at h
      omega
    · change p.1=m at h
      omega
  apply pairCoverTruth ν (.var 0) (.var 1) (m+1) p.1 hi
  apply (rowPrincipalPairTruth _ _ _).mpr
  apply (principalPairGraphExact _ _ _).mpr
  change encode (Aperture.Batch.decode (ν 1)).1 (ν 0)=ν 1
  rw [ha]
  exact Aperture.Batch.encoded _

theorem principalBodySlot (p : Nat) : rowPrefixOp 8 p 0=(Aperture.Batch.decode p).2 := by
  unfold rowPrefixOp
  rw [Numeric.dispatcherExact]
  change test (one second (.proj 0)) p 0=_
  simp only [test,runOne,runSecond]
  rfl

def rnTagCoverWitness (m k : Nat) : QFWitnessGenerator rowPrefixOp rowPrefixTruth (rnTagCoverMatrix m k) where
  term ρ := .prim 8 (.var (ρ 0)) (.num 0)
  witness ν := (Aperture.Batch.decode (ν 0)).2
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 0 (by simp [rnTagCoverMatrix,Formula.vars,Argument.vars,legalAtom,ltAtom,memberAtom])) (natAtLevel 0)) .num
  eval := by
    intro ρ ν E h
    rw [← principalBodySlot]
    exact .prim (.var (h 0 (by simp [rnTagCoverMatrix,Formula.vars,Argument.vars,legalAtom,ltAtom,memberAtom]))) .num
  correct := fun ν => rnTagCoverCorrect m k (numExtend _ ν) rfl

def rnTagCoverPlan (m k : Nat) : WitnessPlan rowPrefixOp rowPrefixTruth (rnTagCoverStatement m k) :=
  .all (.all (.exists (by exact ⟨True.intro,True.intro,True.intro,pairCoverQF _ _ _⟩)
    (rnTagCoverWitness m k)))

theorem varsBoundAll (P : Formula) (k : Nat) (h : ∀ v∈P.vars,v<k+1) :
    ∀ v∈(Formula.all P).vars,v<k := by
  intro v hv
  simp only [Formula.vars,List.mem_map,List.mem_filter] at hv
  obtain ⟨w,⟨hw,hne⟩,rfl⟩ := hv
  have hh := h w hw
  simp at hne
  omega

theorem rnTagCoverClosed (m k : Nat) : (rnTagCoverStatement m k).vars=[] := by
  have hm : ∀ v∈(rnTagCoverMatrix m k).vars,v<3 := by
    intro v hv
    change v∈[2,2,1,2]++(pairCover (.var 0) (.var 1) (m+1)).vars at hv
    rcases List.mem_append.mp hv with h|h
    · simp at h; omega
    · have hh := pairCoverVars (.var 0) (.var 1) (m+1) v h
      simp [Argument.vars] at hh
      omega
  have he : ∀ v∈(existsF (rnTagCoverMatrix m k)).vars,v<2 := by
    rw [existsVars]
    exact varsBoundAll _ 2 hm
  have ha := varsBoundAll _ 1 he
  have hb := varsBoundAll _ 0 ha
  change (Formula.all (.all (existsF (rnTagCoverMatrix m k)))).vars=[]
  cases h : (Formula.all (.all (existsF (rnTagCoverMatrix m k)))).vars with
  | nil => rfl
  | cons v vs =>
    have hv := hb v (by rw [h]; simp)
    omega

theorem rnTagCoverAvoid (m k : Nat) : AvoidFrom 0 (rnTagCoverStatement m k) := by
  simp [rnTagCoverStatement,existsF,AvoidFrom,rnTagCoverMatrix,legalAtom,ltAtom,memberAtom,rowSymbol,
    pairCoverAvoid]

def rnTagCoverAxiom (grade m k : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .witnessed (rnTagCoverStatement m k) (rnTagCoverClosed m k) (rnTagCoverAvoid m k) (rnTagCoverPlan m k)

theorem principalDecodedOfGraph (i a p : Nat) (hp : rowPrefixTruth 0 [12,i,a,p]) :
    principalDecode p=(i,uncode a) := by
  have he := (principalPairGraphExact _ _ _).mp ((rowPrincipalPairTruth _ _ _).mp hp)
  have hc : principalCode (i,uncode a)=p := by
    simpa [principalCode,code_uncode] using he
  rw [← hc,decodePrincipalCode]

def lowFMatrix (i : Nat) : Formula :=
  .imp (memberAtom (.var 1) (.var 2))
    (.imp (principalPairAtom i (.var 0) (.var 1)) (FAtom i (.var 2) (.var 0)))
def lowFStatement (i : Nat) : Formula := allClose 3 (lowFMatrix i)

theorem lowFTruth (i : Nat) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (lowFStatement i) := by
  intro t p a hm hp
  change rowPrefixTruth 0 [11,p,t] at hm
  change rowPrefixTruth 0 [12,i,a,p] at hp
  change rowPrefixTruth 2 [i,t,a]
  have h := (rowMemberTruth _ _).mp hm
  rw [principalDecodedOfGraph _ _ _ hp] at h
  exact (rowFTruth _ _ _).mpr (letter_F h)

def lowFAxiom (grade i : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (lowFStatement i)
    (by simp [lowFStatement,allClose,lowFMatrix,Formula.universalQF,Formula.qf,memberAtom,principalPairAtom,FAtom])
    (by simp [lowFStatement,allClose,lowFMatrix,Formula.vars,Argument.vars,memberAtom,principalPairAtom,FAtom])
    (by simp [lowFStatement,allClose,lowFMatrix,AvoidFrom,rowSymbol,memberAtom,principalPairAtom,FAtom])
    (lowFTruth i)

def highLegalMatrix (m k : Nat) : Formula :=
  .imp (legalAtom (.var 2)) (.imp (ltAtom (.var 2) (.lit (code (B m (k+1)))))
    (.imp (memberAtom (.var 1) (.var 2))
      (.imp (principalPairAtom m (.var 0) (.var 1))
        ((legalAtom (.var 0)).conj ((OAtom m (.var 0)).conj
          (ltAtom (.var 0) (.lit (code (B m k)))))))))
def highLegalStatement (m k : Nat) : Formula := allClose 3 (highLegalMatrix m k)

theorem highLegalTruth (m k : Nat) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (highLegalStatement m k) := by
  intro t p a hL hlt hm hp hn
  change rowPrefixTruth 0 [t] at hL
  change rowPrefixTruth 3 [t,code (B m (k+1))] at hlt
  change rowPrefixTruth 0 [11,p,t] at hm
  change rowPrefixTruth 0 [12,m,a,p] at hp
  have hleg := (rowLegalTruth _).mp hL
  have hmem := (rowMemberTruth _ _).mp hm
  rw [principalDecodedOfGraph _ _ _ hp] at hmem
  have harg := letterLegal hleg hmem
  have hb : LT (uncode t) (B m (k+1)) := by
    simpa only [uncode_code] using (rowLTTruth _ _).mp hlt
  have ht := letter_below_single hleg hb hmem
  have ha := (ht.resolve_left (Nat.lt_irrefl _)).2
  apply hn
  · exact (rowLegalTruth _).mpr harg.1
  · intro hneg
    have ho : rowPrefixTruth 1 [m,a] := (rowOTruth _ _).mpr harg.2
    have hl : rowPrefixTruth 3 [a,code (B m k)] := (rowLTTruth _ _).mpr (by simpa only [uncode_code] using ha)
    exact hneg ho hl

def highLegalAxiom (grade m k : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (highLegalStatement m k)
    (by simp [highLegalStatement,allClose,highLegalMatrix,Formula.conj,Formula.neg,Formula.universalQF,
      Formula.qf,legalAtom,ltAtom,memberAtom,principalPairAtom,OAtom])
    (by simp [highLegalStatement,allClose,highLegalMatrix,Formula.conj,Formula.neg,Formula.vars,
      Argument.vars,legalAtom,ltAtom,memberAtom,principalPairAtom,OAtom])
    (by simp [highLegalStatement,allClose,highLegalMatrix,Formula.conj,Formula.neg,AvoidFrom,rowSymbol,
      legalAtom,ltAtom,memberAtom,principalPairAtom,OAtom])
    (highLegalTruth m k)

def highFMatrix (j m : Nat) : Formula :=
  .imp (memberAtom (.var 2) (.var 3)) (.imp (principalPairAtom m (.var 1) (.var 2))
    (.imp (FAtom j (.var 1) (.var 0)) (FAtom j (.var 3) (.var 0))))
def highFStatement (j m : Nat) : Formula := allClose 4 (highFMatrix j m)

theorem highFTruth (j m : Nat) (hj : j<m) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (highFStatement j m) := by
  intro t p a u hm hp hf
  change rowPrefixTruth 0 [11,p,t] at hm
  change rowPrefixTruth 0 [12,m,a,p] at hp
  change rowPrefixTruth 2 [j,a,u] at hf
  change rowPrefixTruth 2 [j,t,u]
  have hmem := (rowMemberTruth _ _).mp hm
  rw [principalDecodedOfGraph _ _ _ hp] at hmem
  exact (rowFTruth _ _ _).mpr (letter_F_high hj hmem ((rowFTruth _ _ _).mp hf))

def highFAxiom (grade j m : Nat) (hj : j<m) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (highFStatement j m)
    (by simp [highFStatement,allClose,highFMatrix,Formula.universalQF,Formula.qf,memberAtom,principalPairAtom,FAtom])
    (by simp [highFStatement,allClose,highFMatrix,Formula.vars,Argument.vars,memberAtom,principalPairAtom,FAtom])
    (by simp [highFStatement,allClose,highFMatrix,AvoidFrom,rowSymbol,memberAtom,principalPairAtom,FAtom])
    (highFTruth j m hj)

#print axioms lowFTruth
#print axioms highLegalTruth
#print axioms highFTruth
#print axioms rnTagCoverCorrect
#print axioms rnTagCoverPlan
#print axioms rnTagCoverAxiom

end ParameterFreeReaders.ObjectID
