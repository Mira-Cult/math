import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCollapseHostPayload
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.NumericBlocksHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open FiniteTrace.OperatorCertificate StructuralMajorant LazyMajorant
open StructuralTrace (Tag)
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open FiniteOrderAnalysis.HenkinCostAccessibility (certSourceCode)
open Aperture.PRA (at1 at2 at3)
noncomputable section

def rawPayload (xs : List Nat) : Label→Nat
  | .endpoint _=>0
  | .position t=>normalizedPath xs t.path

theorem rawAccepted {g : Nat} {l : Label} {n : Nat} (h : legal g 0 l n=true) :
    AcceptedAt g (operator l) := by
  have h' : OperatorCertificate.admitted (min g (weight l)) (weight l) (operator l)=true := by
    cases l <;> simp only [legal,Bool.and_eq_true] at h <;> exact (by first | exact h.1 | exact h.1.1)
  have a:=admittedLater h' (Nat.min_le_left _ _) (Nat.le_refl _)
  simp only [OperatorCertificate.admitted,Bool.and_eq_true,decide_eq_true_eq] at a
  exact Option.isSome_iff_exists.mp a.2

theorem payloadValid {g : Nat} {xs : List Nat} {l : Label} (h : legal g 0 l xs.length=true) (q : Nat) :
    at2 (costValidPR (certSourceCode (operator l))) q (rawPayload xs l)=1 := by
  cases l with
  | endpoint=>exact endpointCostValid _ _
  | position t=>
    simp only [legal,Bool.and_eq_true] at h
    exact normalizedValid xs h.1.2 q

theorem payloadSupport {g : Nat} {xs : List Nat} {l : Label} (h : legal g 0 l xs.length=true) (a : Nat) :
    at2 costSupportPR a (rawPayload xs l)=1↔a∈xs := by
  cases l with
  | endpoint e=>
    simp only [legal,Bool.and_eq_true,beq_iff_eq] at h
    have eq:=List.length_eq_zero_iff.mp h.2
    subst xs
    simpa [rawPayload,normalizedPath] using (normalizedSupport [] [] a)
  | position t=>
    simp only [legal,Bool.and_eq_true] at h
    exact payloadCoverage xs h.1.2 h.2 a

theorem pathEqNormalized {r : PR 3} {par : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r par xs ys cross)
    {c : CostD} {p q : Path} {rp rq : Receipt}
    (hp : check xs.length c p rp=true) (hq : check ys.length c q rq=true)
    (he : StructuralTrace.pathCmp cross (erase p) (erase q)=.eq) :
    normalizedPath xs p=normalizedPath ys q := by
  induction p generalizing c q with
  | nil=>cases q <;> simp_all [erase,StructuralTrace.pathCmp,normalizedPath]
  | cons a p ih=>
    cases q with
    | nil=>contradiction
    | cons b q=>
      simp only [check] at hp hq
      cases ea:child xs.length c a with
      | none=>simp [ea] at hp
      | some d=>
        cases eb:child ys.length c b with
        | none=>simp [eb] at hq
        | some e=>
          simp only [ea] at hp
          simp only [eb] at hq
          simp only [erase,List.map_cons,StructuralTrace.pathCmp] at he
          cases te:StructuralTrace.tagCmp cross a.tag b.tag <;> simp [te] at he
          obtain ⟨ht,hi⟩:=normalizeTagEq h (childIndices ea) (childIndices eb) te
          have na:=nextOfChild ea
          rw [hi] at na
          obtain ⟨hr,hd⟩:=nextUnique na (nextOfChild eb)
          subst e
          have eq : normalizedMark xs a=normalizedMark ys b := by
            unfold normalizedMark;rw [ht,hr]
          simp only [normalizedPath,List.map_cons,eq]
          have htail:=ih hp hq he
          unfold normalizedPath at htail
          rw [packConsNat,packConsNat,htail]

theorem argumentOperatorEq {l k : Label} {cross : Nat→Nat→Ordering} (h : cmp l k cross=.eq) :
    operator l=operator k := by
  unfold cmp at h
  cases e:StagedBH.natCmp (weight l) (weight k) <;> simp [e] at h
  cases f:pathCmp (tokens (operator l)) (tokens (operator k)) <;> simp [f] at h
  exact tokensInjective ((pathCmpEq _ _).mp f)

theorem argumentOperatorLT {l k : Label} {cross : Nat→Nat→Ordering} (h : cmp l k cross=.lt) :
    operatorLT (operator l) (operator k)∨operator l=operator k := by
  unfold cmp at h
  have hl : weight l=certWeight (operator l):=rfl
  have hk : weight k=certWeight (operator k):=rfl
  rw [hl,hk] at h
  rcases Nat.lt_trichotomy (certWeight (operator l)) (certWeight (operator k)) with lt|eq|gt
  · exact .inl (.inl lt)
  · rw [eq,StagedBH.natCmp_same] at h
    cases e:pathCmp (tokens (operator l)) (tokens (operator k)) with
    | lt=>exact .inl (.inr ⟨eq,e⟩)
    | eq=>exact .inr (tokensInjective ((pathCmpEq _ _).mp e))
    | gt=>simp [e] at h
  · rw [StagedBH.natCmp_gt gt] at h
    contradiction

theorem payloadEq {r : PR 3} {par g : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r par xs ys cross) {l k : Label}
    (hl : legal g 0 l xs.length=true) (hk : legal g 0 k ys.length=true)
    (eq : operator l=operator k) (hc : cmp l k cross=.eq) :
    rawPayload xs l=rawPayload ys k := by
  simp only [cmp,weight,eq,StagedBH.natCmp_same,show pathCmp (tokens (operator k)) (tokens (operator k))=.eq from (pathCmpEq _ _).mpr rfl] at hc
  cases l <;> cases k <;> try contradiction
  · rename_i a b
    simp only [legal,Bool.and_eq_true] at hl hk
    change a.operator=b.operator at eq
    have hla:=hl.1.2
    rw [eq] at hla
    exact pathEqNormalized h hla hk.1.2 hc
  · rfl

theorem payloadStrict {r : PR 3} {par g : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r par xs ys cross) (irr : ∀ a,at3 r par a a≠1) {l k : Label}
    (hl : legal g 0 l xs.length=true) (hk : legal g 0 k ys.length=true)
    (eq : operator l=operator k) (hc : cmp l k cross=.lt) :
    at3 (costHistoryPR r) par (rawPayload xs l) (rawPayload ys k)=1 := by
  simp only [cmp,weight,eq,StagedBH.natCmp_same,show pathCmp (tokens (operator k)) (tokens (operator k))=.eq from (pathCmpEq _ _).mpr rfl] at hc
  cases l <;> cases k <;> try contradiction
  · rename_i a b
    simp only [legal,Bool.and_eq_true] at hl hk
    change a.operator=b.operator at eq
    have hla:=hl.1.2
    rw [eq] at hla
    exact normalizedPathStrict h irr hla hk.1.2 hc
  · rename_i a b
    simp only [legal,Bool.and_eq_true] at hl
    change ModelSyntax.lex true (costMarkPR r) par (normalizedPath xs a.path) (Aperture.PRA.Z:Nat)=Aperture.PRA.O
    rw [ModelSyntax.lexZeroRight]
    exact ite_eq_left ⟨rfl,rootNotEmpty hl.1.2⟩

/-- Actual numerical finite-roster constructor uses the same two
branch tags as the verified source BH parameter's sums. -/
def rosterCode (c : Cert) (v : Nat) : List Cert→Nat
  | []=>0
  | e::es=>if c=e then encode 0 v else encode 2 (rosterCode c v es)

theorem rosterValid (r : PR 3) (q : Nat) (cs : List Cert) (c : Cert) (v : Nat)
    (hc : c∈cs) (h : at2 (costValidPR (certSourceCode c)) q v=1) :
    at2 ((Codes.costBlocks (cs.map certSourceCode)).valid r) q (rosterCode c v cs)=1 := by
  induction cs with
  | nil=>contradiction
  | cons e es ih=>
    by_cases eq:c=e
    · subst e
      simp only [rosterCode,Codes.costBlocks,List.map_cons,ite_true,ite_eq_left rfl,Codes.sum,Codes.costBlock]
      rw [cutValidNat,validSumNat]
      simpa using h
    · have hm:c∈es := by simpa [eq] using hc
      simp only [rosterCode,ite_eq_right eq,List.map_cons,Codes.costBlocks,Codes.sum,cutValidNat,validSumNat]
      simpa using ih hm

theorem rosterSupport (cs : List Cert) (c : Cert) (v a : Nat) (hc : c∈cs) :
    at2 (Codes.costBlocks (cs.map certSourceCode)).support a (rosterCode c v cs)=at2 costSupportPR a v := by
  induction cs with
  | nil=>contradiction
  | cons e es ih=>
    by_cases eq:c=e
    · subst e
      simp [rosterCode,Codes.costBlocks,Codes.sum,Codes.costBlock,supportSumNat]
    · have hm:c∈es := by simpa [eq] using hc
      simp [rosterCode,eq,Codes.costBlocks,Codes.sum,supportSumNat,ih hm]

theorem rosterSame (r : PR 3) (q : Nat) (cs : List Cert) (c : Cert) (v w : Nat) (hc : c∈cs)
    (h : at3 (costHistoryPR r) q v w=1) :
    at3 ((Codes.costBlocks (cs.map certSourceCode)).before r) q (rosterCode c v cs) (rosterCode c w cs)=1 := by
  induction cs with
  | nil=>contradiction
  | cons e es ih=>
    by_cases eq:c=e
    · subst e
      simp only [rosterCode,Codes.costBlocks,List.map_cons,ite_true,ite_eq_left rfl,Codes.sum,Codes.costBlock]
      rw [beforeSumNat]
      simpa using h
    · have hm:c∈es := by simpa [eq] using hc
      simp only [rosterCode,ite_eq_right eq,List.map_cons,Codes.costBlocks,Codes.sum,beforeSumNat]
      simpa using ih hm

theorem rosterStrict (r : PR 3) (q : Nat) (cs : List Cert) (c d : Cert) (v w : Nat)
    (sorted : cs.Pairwise (fun e f=>operatorLT e f∨e=f))
    (hc : c∈cs) (hd : d∈cs) (lt : operatorLT c d) :
    at3 ((Codes.costBlocks (cs.map certSourceCode)).before r) q (rosterCode c v cs) (rosterCode d w cs)=1 := by
  induction cs with
  | nil=>contradiction
  | cons e es ih=>
    rw [List.pairwise_cons] at sorted
    by_cases ec:c=e
    · subst e
      have ne:d≠c := fun e=>operatorIrrefl c (e ▸ lt)
      simp [rosterCode,ne,Codes.costBlocks,Codes.sum,beforeSumNat]
    · have hm:c∈es := by simpa [ec] using hc
      by_cases ed:d=e
      · subst d
        rcases sorted.1 c hm with h|h
        · exact False.elim (operatorIrrefl c (operatorTrans lt h))
        · exact False.elim (ec h.symm)
      · have hn:d∈es := by simpa [ed] using hd
        simp only [rosterCode,ite_eq_right ec,ite_eq_right ed,List.map_cons,Codes.costBlocks,Codes.sum,beforeSumNat]
        simpa using ih sorted.2 hm hn

def costArg (g N : Nat) (xs : List Nat) (l : Label) : Nat :=
  encode 2 (encode 2 (rosterCode (operator l) (rawPayload xs l) (sortedRosterAt g N)))

def naturalArg (n : Nat) := encode 2 (encode 0 n)

theorem costArgValid (r : PR 3) (q g N : Nat) {xs : List Nat} {l : Label}
    (h : legal g 0 l xs.length=true) (w : weight l≤N) :
    at2 ((Codes.costCombined g N).valid r) q (costArg g N xs l)=1 := by
  have hc:=sortedRosterCompleteAt g N w (rawAccepted h)
  have hv:=rosterValid r q _ _ _ hc (payloadValid h q)
  simpa [costArg,Codes.costCombined,Codes.prefixed,Codes.costCut,Codes.sum,cutValidNat,validSumNat] using hv

theorem costArgSupport (g N : Nat) {xs : List Nat} {l : Label}
    (h : legal g 0 l xs.length=true) (w : weight l≤N) (a : Nat) :
    at2 (Codes.costCombined g N).support a (costArg g N xs l)=1↔a∈xs := by
  have hc:=sortedRosterCompleteAt g N w (rawAccepted h)
  simp only [costArg,Codes.costCombined,Codes.prefixed,Codes.costCut,Codes.sum,supportSumNat]
  simp only [Nat.reduceEqDiff,ite_false,ite_true]
  rw [rosterSupport _ _ _ _ hc]
  exact payloadSupport h a

theorem naturalArgValid (r : PR 3) (q g N n : Nat) :
    at2 ((Codes.costCombined g N).valid r) q (naturalArg n)=1 := by
  simp [naturalArg,Codes.costCombined,Codes.prefixed,Codes.costCut,Codes.sum,cutValidNat,validSumNat,omegaValid]

theorem naturalArgSupport (g N n a : Nat) :
    at2 (Codes.costCombined g N).support a (naturalArg n)=0 := by
  simp [naturalArg,Codes.costCombined,Codes.prefixed,Codes.costCut,Codes.sum,supportSumNat,omegaSupport]

theorem naturalArgLT (r : PR 3) (q g N n m : Nat) (h : n<m) :
    at3 ((Codes.costCombined g N).before r) q (naturalArg n) (naturalArg m)=1 := by
  simp [naturalArg,Codes.costCombined,Codes.prefixed,Codes.costCut,Codes.sum,beforeSumNat,omegaBefore,h]

theorem naturalCostLT (r : PR 3) (q g N n : Nat) (xs : List Nat) (l : Label) :
    at3 ((Codes.costCombined g N).before r) q (naturalArg n) (costArg g N xs l)=1 := by
  simp [naturalArg,costArg,Codes.costCombined,Codes.prefixed,Codes.costCut,Codes.sum,beforeSumNat]

theorem costArgEq {r : PR 3} {q g N : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r q xs ys cross) {l k : Label}
    (hl : legal g 0 l xs.length=true) (hk : legal g 0 k ys.length=true)
    (hc : cmp l k cross=.eq) : costArg g N xs l=costArg g N ys k := by
  have e:=argumentOperatorEq hc
  simp only [costArg,e,payloadEq h hl hk e hc]

theorem costArgLT {r : PR 3} {q g N : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r q xs ys cross) (irr : ∀ a,at3 r q a a≠1) {l k : Label}
    (hl : legal g 0 l xs.length=true) (hk : legal g 0 k ys.length=true)
    (wl : weight l≤N) (wk : weight k≤N)
    (hc : cmp l k cross=.lt) :
    at3 ((Codes.costCombined g N).before r) q (costArg g N xs l) (costArg g N ys k)=1 := by
  have ha:=sortedRosterCompleteAt g N wl (rawAccepted hl)
  have hb:=sortedRosterCompleteAt g N wk (rawAccepted hk)
  simp only [costArg,Codes.costCombined,Codes.prefixed,Codes.costCut,Codes.sum,beforeSumNat]
  simp only [Nat.lt_irrefl,Nat.reduceEqDiff,ite_false,ite_true]
  rcases argumentOperatorLT hc with lt|eq
  · exact rosterStrict r q _ _ _ _ _ (sortedRosterPairwiseAt g N) ha hb lt
  · have hp:=payloadStrict h irr hl hk eq hc
    rw [←eq]
    exact rosterSame r q _ _ _ _ ha hp

#print axioms costArgValid
#print axioms costArgSupport
#print axioms costArgLT
end
end FiniteTrace.LazyFlat
