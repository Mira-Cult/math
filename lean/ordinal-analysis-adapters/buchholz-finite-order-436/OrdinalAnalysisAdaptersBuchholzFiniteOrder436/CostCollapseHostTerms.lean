import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCollapseHostSwap
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.Batch
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.PRA (at2 at3)
noncomputable section

def costTermCode (g N : Nat) : Term→Nat
  | .omega _ n=>naturalArg n
  | .psi _ l xs=>costArg g N (codeList g N xs) l
where
  codeList (g N : Nat) : List Term→List Nat
    | []=>[]
    | x::xs=>costTermCode g N x::codeList g N xs

theorem termListCode (g N : Nat) (xs : List Term) :
    costTermCode.codeList g N xs=xs.map (costTermCode g N) := by
  induction xs <;> simp_all [costTermCode.codeList]

theorem termCodePsi (g N s : Nat) (l : Label) (xs : List Term) :
    costTermCode g N (.psi s l xs)=costArg g N (xs.map (costTermCode g N)) l := by
  simp only [costTermCode,termListCode]

def TermGood (g N : Nat) (t : Term) := valid g t=true ∧ bounded N t

theorem termGoodSupport {g N : Nat} {t x : Term} (h : TermGood g N t) (hx : x∈t.supports) :
    TermGood g N x := by
  have hvalid : config.valid g t=true := h.1
  have hv:=config.validSupport hvalid hx
  refine ⟨hv,?_⟩
  cases t with
  | omega=>simp [StagedBH.Term.supports] at hx
  | psi s l xs=>exact ((SingleBH.Config.boundedPsi config N s l xs).mp h.2).2 x hx

theorem termStage {g N : Nat} {t : Term} (h : TermGood g N t) : t.stage=0 := by
  have hv : config.valid g t=true := h.1
  exact config.validStage hv

theorem termPsiData {g N s : Nat} {l : Label} {xs : List Term}
    (h : TermGood g N (.psi s l xs)) : legal g 0 l xs.length=true ∧ weight l≤N := by
  have e : s=0 := termStage h
  subst s
  have hv:=h.1
  simp only [valid,StagedBH.Term.stage,beq_self_eq_true,true_and,StagedBH.psiLegalEquation,Bool.and_eq_true] at hv
  exact ⟨hv.1.1,(SingleBH.Config.boundedPsi config N 0 l xs).mp h.2 |>.1⟩

def termTarget (g N : Nat) := Codes.costCombined g N

abbrev targetBase (g N : Nat) := liftBase (finalPR (termTarget g N).rule)

theorem targetBaseExact (g N a b : Nat) :
    at3 (targetBase g N) 0 a b=1↔before (termTarget g N) a b := by
  unfold targetBase liftBase before at3
  rw [Aperture.PRA.twoE,Aperture.PRA.Equations.proj,Aperture.PRA.Equations.proj]
  rfl

theorem targetArgExact (g N a b : Nat) :
    at3 ((termTarget g N).before (targetBase g N)) 0 a b=1↔arg (termTarget g N) a b := by
  rfl

theorem termCodeValid (g N : Nat) {t : Term} (h : TermGood g N t) :
    Host.valid (termTarget g N) (costTermCode g N t) := by
  change at2 ((termTarget g N).valid (targetBase g N)) 0 (costTermCode g N t)=1
  cases t with
  | omega s n=>exact naturalArgValid _ _ _ _ _
  | psi s l xs=>
    have d:=termPsiData h
    rw [termCodePsi]
    exact costArgValid _ _ _ _ (by simpa using d.1) d.2

theorem termCodeSupport (g N : Nat) {t : Term} (h : TermGood g N t) (a : Nat) :
    support (termTarget g N) a (costTermCode g N t)↔∃ x∈t.supports,costTermCode g N x=a := by
  change at2 (termTarget g N).support a (costTermCode g N t)=1↔_
  cases t with
  | omega s n=>
    change at2 (Codes.costCombined g N).support a (naturalArg n)=1↔_
    rw [naturalArgSupport]
    simp [StagedBH.Term.supports]
  | psi s l xs=>
    rw [termCodePsi]
    have d:=termPsiData h
    have hs:=costArgSupport g N (xs:=xs.map (costTermCode g N)) (l:=l) (by simpa using d.1) d.2 a
    change at2 (Codes.costCombined g N).support a (costArg g N (xs.map (costTermCode g N)) l)=1↔_
    rw [hs,List.mem_map]
    rfl

theorem termCodeAdmitted (g N : Nat) (t : Term) (h : TermGood g N t) :
    admitted (termTarget g N) (costTermCode g N t) := by
  let G := typedCombinedGrammar g N
  apply (G.formation _).mpr
  refine ⟨termCodeValid g N h,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩:=(termCodeSupport g N h a).mp ha
  exact termCodeAdmitted g N x (termGoodSupport h hx)
termination_by t.size
decreasing_by exact StagedBH.Term.supportSmaller _ _ hx

def Sound (g N : Nat) (a b : Term) : Ordering→Prop
  | .lt=>before (termTarget g N) (costTermCode g N a) (costTermCode g N b)
  | .eq=>costTermCode g N a=costTermCode g N b
  | .gt=>before (termTarget g N) (costTermCode g N b) (costTermCode g N a)

theorem soundFlip (g N : Nat) {a b : Term} {o p : Ordering}
    (h : Sound g N a b o) (h' : Sound g N b a p) : flip o=p := by
  let G := typedCombinedGrammar g N
  cases o <;> cases p <;> simp only [flip,Sound] at * <;> try rfl
  all_goals
    exfalso
    first
    | exact G.irrefl _ (G.trans _ _ _ h h')
    | exact G.irrefl _ (G.trans _ _ _ h' h)
    | exact G.irrefl _ (h ▸ h')
    | exact G.irrefl _ (h.symm ▸ h')
    | exact G.irrefl _ (h' ▸ h)
    | exact G.irrefl _ (h'.symm ▸ h)

theorem termCompareSound (g N : Nat) (a b : Term) (ha : TermGood g N a) (hb : TermGood g N b) :
    Sound g N a b (compare a b) := by
  generalize eq:a.size+b.size=n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih=>
    let K := termTarget g N
    let G := typedCombinedGrammar g N
    have av:=termCodeAdmitted g N a ha
    have bv:=termCodeAdmitted g N b hb
    have as0:=termStage ha
    have bs0:=termStage hb
    cases a with
    | omega sa i=>
      change sa=0 at as0;subst sa
      cases b with
      | omega sb j=>
        change sb=0 at bs0;subst sb
        change Sound g N (.omega 0 i) (.omega 0 j) (StagedBH.compare spec (.omega 0 i) (.omega 0 j))
        rw [StagedBH.omegaCompare]
        rcases Nat.lt_trichotomy i j with h|rfl|h
        · rw [StagedBH.natCmp_lt h]
          exact (G.comparison _ _ av bv).mpr (.inl ⟨(targetArgExact g N _ _).mp (naturalArgLT _ _ _ _ _ _ h),by
            intro x hx
            obtain ⟨y,hy,_⟩:=(termCodeSupport g N ha x).mp hx
            contradiction⟩)
        · rw [StagedBH.natCmp_same];rfl
        · rw [StagedBH.natCmp_gt h]
          exact (G.comparison _ _ bv av).mpr (.inl ⟨(targetArgExact g N _ _).mp (naturalArgLT _ _ _ _ _ _ h),by
            intro x hx
            obtain ⟨y,hy,_⟩:=(termCodeSupport g N hb x).mp hx
            contradiction⟩)
      | psi sb l ys=>
        change sb=0 at bs0;subst sb
        change Sound g N (.omega 0 i) (.psi 0 l ys) (StagedBH.compare spec (.omega 0 i) (.psi 0 l ys))
        rw [StagedBH.omegaBelowPsi']
        change before K (naturalArg i) (costTermCode g N (.psi 0 l ys))
        apply (G.comparison _ _ av bv).mpr
        refine .inl ⟨?_,?_⟩
        · rw [termCodePsi]
          exact (targetArgExact g N _ _).mp (naturalCostLT _ _ _ _ _ _ _)
        · intro s hs
          obtain ⟨x,hx,_⟩:=(termCodeSupport g N ha s).mp hs
          contradiction
    | psi sa l xs=>
      change sa=0 at as0;subst sa
      cases b with
      | omega sb j=>
        change sb=0 at bs0;subst sb
        change Sound g N (.psi 0 l xs) (.omega 0 j) (StagedBH.compare spec (.psi 0 l xs) (.omega 0 j))
        rw [StagedBH.psiAboveOmega]
        change before K (naturalArg j) (costTermCode g N (.psi 0 l xs))
        apply (G.comparison _ _ bv av).mpr
        refine .inl ⟨?_,?_⟩
        · rw [termCodePsi]
          exact (targetArgExact g N _ _).mp (naturalCostLT _ _ _ _ _ _ _)
        · intro s hs
          obtain ⟨x,hx,_⟩:=(termCodeSupport g N hb s).mp hs
          contradiction
      | psi sb k ys=>
        change sb=0 at bs0;subst sb
        let a : Term:=.psi 0 l xs
        let b : Term:=.psi 0 k ys
        have ax (x : Term) (h : x∈xs) : x.size<a.size := StagedBH.Term.supportSmaller _ _ h
        have by' (y : Term) (h : y∈ys) : y.size<b.size := StagedBH.Term.supportSmaller _ _ h
        change a.size+b.size=n at eq
        have gax (x : Term) (h : x∈xs) := termGoodSupport ha h
        have gby (y : Term) (h : y∈ys) := termGoodSupport hb h
        change Sound g N a b (compare a b)
        change Sound g N a b (StagedBH.compare spec (.psi 0 l xs) (.psi 0 k ys))
        rw [StagedBH.psiEquation]
        change Sound g N a b (if ys.any (fun y=>compare a y != .gt) then .lt else if xs.any (fun x=>compare b x != .gt) then .gt else cmp l k (StagedBH.incidenceCmp compare xs ys))
        by_cases one : ys.any (fun y=>compare a y != .gt)=true
        · rw [ite_eq_left one]
          obtain ⟨y,hy,hneq⟩:=List.any_eq_true.mp one
          have sm:=by' y hy
          have hs:=ih (a.size+y.size) (by omega) a y ha (gby y hy) rfl
          have hm : support K (costTermCode g N y) (costTermCode g N b) :=
            (termCodeSupport g N hb _).mpr ⟨y,hy,rfl⟩
          apply (G.comparison _ _ av bv).mpr
          apply Or.inr
          refine ⟨_,hm,?_⟩
          cases e:compare a y <;> simp [e,Sound] at hs hneq ⊢
          · exact .inr hs
          · exact .inl hs
        · rw [ite_eq_right one]
          by_cases two : xs.any (fun x=>compare b x != .gt)=true
          · rw [ite_eq_left two]
            obtain ⟨x,hx,hneq⟩:=List.any_eq_true.mp two
            have sm:=ax x hx
            have hs:=ih (b.size+x.size) (by omega) b x hb (gax x hx) rfl
            have hm : support K (costTermCode g N x) (costTermCode g N a) :=
              (termCodeSupport g N ha _).mpr ⟨x,hx,rfl⟩
            apply (G.comparison _ _ bv av).mpr
            apply Or.inr
            refine ⟨_,hm,?_⟩
            cases e:compare b x <;> simp [e,Sound] at hs hneq ⊢
            · exact .inr hs
            · exact .inl hs
          · rw [ite_eq_right two]
            have sA : ∀ s,support K s (costTermCode g N a)→before K s (costTermCode g N b) := by
              intro s hs
              obtain ⟨x,hx,rfl⟩:=(termCodeSupport g N ha s).mp hs
              have ne := List.any_eq_false.mp (Bool.eq_false_iff.mpr two) x hx
              have ec : compare b x=.gt := by simpa using ne
              have sm:=ax x hx
              have hs:=ih (b.size+x.size) (by omega) b x hb (gax x hx) rfl
              simpa [ec,Sound] using hs
            have sB : ∀ s,support K s (costTermCode g N b)→before K s (costTermCode g N a) := by
              intro s hs
              obtain ⟨y,hy,rfl⟩:=(termCodeSupport g N hb s).mp hs
              have ne := List.any_eq_false.mp (Bool.eq_false_iff.mpr one) y hy
              have ec : compare a y=.gt := by simpa using ne
              have sm:=by' y hy
              have hs:=ih (a.size+y.size) (by omega) a y ha (gby y hy) rfl
              simpa [ec,Sound] using hs
            have cross (x y : Term) (hx : x∈xs) (hy : y∈ys) : Sound g N x y (compare x y) := by
              have u:=ax x hx
              have v:=by' y hy
              exact ih (x.size+y.size) (by omega) x y (gax x hx) (gby y hy) rfl
            have back (x y : Term) (hx : x∈xs) (hy : y∈ys) : Sound g N y x (compare y x) := by
              have u:=ax x hx
              have v:=by' y hy
              exact ih (y.size+x.size) (by omega) y x (gby y hy) (gax x hx) rfl
            let us:=xs.map (costTermCode g N)
            let vs:=ys.map (costTermCode g N)
            let cx:=StagedBH.incidenceCmp compare xs ys
            let cy:=StagedBH.incidenceCmp compare ys xs
            have hc : CrossGood (targetBase g N) 0 us vs cx := by
              constructor
              · intro i j hi hj h
                have hi':i<xs.length:=by simpa [us] using hi
                have hj':j<ys.length:=by simpa [vs] using hj
                have hs:=cross xs[i] ys[j] (List.getElem_mem _) (List.getElem_mem _)
                simp only [cx,StagedBH.incidenceCmp,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at h
                simp only [h,Sound] at hs
                apply (targetBaseExact g N _ _).mpr
                simpa [readSupport,us,vs,List.getElem?_map,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] using hs
              · intro i j hi hj h
                have hi':i<xs.length:=by simpa [us] using hi
                have hj':j<ys.length:=by simpa [vs] using hj
                have hs:=cross xs[i] ys[j] (List.getElem_mem _) (List.getElem_mem _)
                simp only [cx,StagedBH.incidenceCmp,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at h
                simp only [h,Sound] at hs
                simpa [readSupport,us,vs,List.getElem?_map,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] using hs
            have hd : CrossGood (targetBase g N) 0 vs us cy := by
              constructor
              · intro i j hi hj h
                have hi':i<ys.length:=by simpa [vs] using hi
                have hj':j<xs.length:=by simpa [us] using hj
                have hs:=back xs[j] ys[i] (List.getElem_mem _) (List.getElem_mem _)
                simp only [cy,StagedBH.incidenceCmp,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at h
                simp only [h,Sound] at hs
                apply (targetBaseExact g N _ _).mpr
                simpa [readSupport,us,vs,List.getElem?_map,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] using hs
              · intro i j hi hj h
                have hi':i<ys.length:=by simpa [vs] using hi
                have hj':j<xs.length:=by simpa [us] using hj
                have hs:=back xs[j] ys[i] (List.getElem_mem _) (List.getElem_mem _)
                simp only [cy,StagedBH.incidenceCmp,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at h
                simp only [h,Sound] at hs
                simpa [readSupport,us,vs,List.getElem?_map,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] using hs
            have hs : ∀ i j,flip (cx i j)=cy j i := by
              intro i j
              unfold cx cy StagedBH.incidenceCmp
              cases ex:xs[i]? <;> cases ey:ys[j]? <;> simp
              all_goals try exact flipNatCmp _ _
              exact soundFlip g N (cross _ _ (List.mem_of_getElem? ex) (List.mem_of_getElem? ey))
                (back _ _ (List.mem_of_getElem? ex) (List.mem_of_getElem? ey))
            have dl:=termPsiData ha
            have dk:=termPsiData hb
            have hl : legal g 0 l us.length=true:=by simpa [us] using dl.1
            have hk : legal g 0 k vs.length=true:=by simpa [vs] using dk.1
            have ir : ∀ i,at3 (targetBase g N) 0 i i≠1 :=
              fun i h=>G.irrefl _ ((targetBaseExact g N i i).mp h)
            change Sound g N a b (cmp l k cx)
            cases e:cmp l k cx
            · apply (G.comparison _ _ av bv).mpr
              refine .inl ⟨?_,sA⟩
              change arg K (costTermCode g N (.psi 0 l xs)) (costTermCode g N (.psi 0 k ys))
              rw [termCodePsi,termCodePsi]
              exact (targetArgExact g N _ _).mp (costArgLT hc ir hl hk dl.2 dk.2 e)
            · change costTermCode g N (.psi 0 l xs)=costTermCode g N (.psi 0 k ys)
              rw [termCodePsi,termCodePsi]
              exact costArgEq hc hl hk e
            · apply (G.comparison _ _ bv av).mpr
              refine .inl ⟨?_,sB⟩
              change arg K (costTermCode g N (.psi 0 k ys)) (costTermCode g N (.psi 0 l xs))
              rw [termCodePsi,termCodePsi]
              have ec:=flipArgument hs l k
              rw [e] at ec
              exact (targetArgExact g N _ _).mp (costArgLT hd ir hk hl dk.2 dl.2 ec.symm)

theorem termCodeStrict (g N : Nat) {a b : Term} (ha : TermGood g N a) (hb : TermGood g N b)
    (h : compare a b=.lt) : before (termTarget g N) (costTermCode g N a) (costTermCode g N b) := by
  have e:=termCompareSound g N a b ha hb
  rw [h] at e
  exact e

theorem originalTypedCutWF (g N : Nat) :
    WellFounded (fun a b : {t : Term // TermGood g N t}=>compare a.val b.val=.lt) :=
  Subrelation.wf (fun {a b} h=>termCodeStrict g N a.property b.property h)
    (InvImage.wf (fun t : {t : Term // TermGood g N t}=>costTermCode g N t.val) (typedCombinedWF g N))

#print axioms termCodeStrict
#print axioms originalTypedCutWF
end
end FiniteTrace.LazyFlat
