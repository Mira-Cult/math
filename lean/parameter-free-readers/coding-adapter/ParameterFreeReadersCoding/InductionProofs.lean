import ParameterFreeReadersCoding.FiniteIDCompiler

namespace ParameterFreeReaders.ObjectID

def transfinite (M L Q : Formula) : Formula :=
  .imp (progress M L Q) (subset M Q)

namespace ProofData

/-- Literal restriction of a universal implication through an
included domain. No extra arithmetic or well-foundedness axiom. -/
def subsetRestrict (A B P : Formula) :
    Proof [subset A B,subset B (.imp A P)] (subset A P) := by
  apply Proof.allI
  apply Proof.impI
  let Γ := A::[subset A B,subset B (.imp A P)].map Formula.shift
  change Proof Γ P
  have ha : Proof Γ A := .hypMem (by simp [Γ])
  have hab : Proof Γ (.imp A B) := openedIn (.hypMem (by simp [Γ,subset]))
  have hbp : Proof Γ (.imp B (.imp A P)) := openedIn (.hypMem (by simp [Γ,subset]))
  exact .impE (.impE hbp (.impE hab ha)) ha

/-- A literal proof transformation for transfinite induction on
a restricted domain. The only larger-domain induction instance
used is the formula A→P. This is the transfer used repeatedly in
the conventional finite-cut proof. -/
def restrictTI (A B L P : Formula) :
    Proof [subset A B,transfinite B L (.imp A P)] (transfinite A L P) := by
  apply Proof.impI
  let Γ := [progress A L P,subset A B,transfinite B L (.imp A P)]
  change Proof Γ (subset A P)
  have hsub : Proof Γ (subset A B) := .hypMem (by simp [Γ])
  have hp : Proof Γ (progress B L (.imp A P)) := by
    have aux := Proof.impI (rowProgress B L A P)
    exact .impE (.weaken (by simp [Γ]) aux) hsub
  have hti : Proof Γ (.imp (progress B L (.imp A P)) (subset B (.imp A P))) :=
    .hypMem (by simp [Γ,transfinite])
  have hb := Proof.impE hti hp
  have aux := Proof.impI (Proof.impI (subsetRestrict A B P))
  exact .impE (.impE (.weaken (by simp) aux) hb) hsub

end ProofData

theorem restrictTIDerives (A B L P : Formula) :
    Derives [subset A B,transfinite B L (.imp A P)] (transfinite A L P) :=
  (ProofData.restrictTI A B L P).derives

theorem subsetRestrictNeed (A B P : Formula) :
    (ProofData.subsetRestrict A B P).need=0 := by
  simp only [ProofData.subsetRestrict,Proof.hypMem,Proof.need,id]
  apply Nat.sub_eq_zero_of_le
  apply Nat.max_le.mpr
  constructor
  · apply Nat.max_le.mpr
    constructor
    · exact Nat.le_of_eq (openedInNeed (p:=.imp B (.imp A P)) _)
    · apply Nat.max_le.mpr
      constructor
      · exact Nat.le_of_eq (openedInNeed (p:=.imp A B) _)
      · decide
  · decide

theorem restrictTINeed (A B L P : Formula) :
    (ProofData.restrictTI A B L P).need=0 := by
  unfold ProofData.restrictTI
  simp only [Proof.need,Proof.hypMem,id]
  change max (max (ProofData.subsetRestrict A B P).need
    (max 0 (max (ProofData.rowProgress B L A P).need 0))) 0=0
  rw [subsetRestrictNeed,rowProgressNeed]
  rfl

#print axioms restrictTIDerives
#print axioms restrictTINeed

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

def Initial (A U L : Formula) : Formula := .all (.imp A (predecessors U L A))
def cover (A B U : Formula) : Formula := subset U (.imp (.imp A .bot) B)
def dneAll (P : Formula) : Formula := .all (dneStatement P)

namespace ProofData

def progressInitial (A U L P : Formula) :
    Proof [subset A U,Initial A U L,progress U L P] (progress A L P) := by
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  let Γx := [predecessors A L P,A,(subset A U).shift,(Initial A U L).shift,(progress U L P).shift]
  change Proof Γx P
  have hA : Proof Γx A := .hypMem (by simp [Γx])
  have hU : Proof Γx U := .impE
    (openedIn (show Proof Γx (Formula.all (.imp A U)).shift from .hypMem (by simp [Γx,subset]))) hA
  have hprog : Proof Γx (.imp U (.imp (predecessors U L P) P)) :=
    openedIn (.hypMem (by simp [Γx,progress]))
  apply Proof.impE (Proof.impE hprog hU)
  unfold predecessors
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  let Γy := underY U::L::Γx.map Formula.shift
  change Proof Γy (underY P)
  have hsep : Proof Γy (.imp L (.imp (underY U) (underY A))) := by
    have hs : Proof Γx (.imp A (predecessors U L A)) :=
      openedIn (.hypMem (by simp [Γx,Initial]))
    have hsa := Proof.impE hs hA
    exact openedIn (weakenLeft (weakenLeft (shift hsa)))
  have hpA : Proof Γy (.imp L (.imp (underY A) (underY P))) :=
    openedIn (.hypMem (by simp [Γy,Γx,predecessors]))
  have hL : Proof Γy L := .hypMem (by simp [Γy])
  have hUy : Proof Γy (underY U) := .hypMem (by simp [Γy])
  exact .impE (.impE hpA hL) (.impE (.impE hsep hL) hUy)

/-- Classical two-case elimination with explicit DNE for the
conclusion. This uses the actual implication encoding of disjunction. -/
def coverElim (A B P : Formula) (Γ : List Formula)
    (hd : Proof Γ (dneStatement P))
    (ha : Proof Γ (.imp A P)) (hb : Proof Γ (.imp B P))
    (hc : Proof Γ (.imp (.imp A .bot) B)) : Proof Γ P := by
  apply Proof.impE hd
  apply Proof.impI
  let Γ' := (.imp P .bot)::Γ
  have hn : Proof Γ' (.imp P .bot) := .hypMem (by simp [Γ'])
  apply Proof.impE hn
  apply Proof.impE (weakenLeft hb)
  apply Proof.impE (weakenLeft hc)
  apply Proof.impI
  exact .impE (weakenLeft hn) (.impE (weakenLeft (weakenLeft ha)) (.hypMem (by simp)))

/-- Once the first block has been proved, ordinary progress in the
second block follows from the union's progress and its two-block
cover. All uses of classical logic are explicit formula premises. -/
def progressSecond (A B U L P : Formula) :
    Proof [subset B U,cover A B U,subset A P,dneAll P,progress U L P] (progress B L P) := by
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  let Γx := [predecessors B L P,B,(subset B U).shift,(cover A B U).shift,
    (subset A P).shift,(dneAll P).shift,(progress U L P).shift]
  change Proof Γx P
  have hB : Proof Γx B := .hypMem (by simp [Γx])
  have hU : Proof Γx U := .impE
    (openedIn (show Proof Γx (Formula.all (.imp B U)).shift from .hypMem (by simp [Γx,subset]))) hB
  have hprog : Proof Γx (.imp U (.imp (predecessors U L P) P)) :=
    openedIn (.hypMem (by simp [Γx,progress]))
  apply Proof.impE (Proof.impE hprog hU)
  unfold predecessors
  apply Proof.allI
  apply Proof.impI
  apply Proof.impI
  let Γy := underY U::L::Γx.map Formula.shift
  change Proof Γy (underY P)
  have hc : Proof Γy (.imp (underY U) (.imp (.imp (underY A) .bot) (underY B))) :=
    openedTwiceIn (show Proof Γy (Formula.all (.imp U (.imp (.imp A .bot) B))).shift.shift from
      .hypMem (by simp [Γy,Γx,cover,subset]))
  have ha : Proof Γy (.imp (underY A) (underY P)) :=
    openedTwiceIn (show Proof Γy (Formula.all (.imp A P)).shift.shift from
      .hypMem (by simp [Γy,Γx,subset]))
  have hd : Proof Γy (dneStatement (underY P)) :=
    openedTwiceIn (show Proof Γy (Formula.all (dneStatement P)).shift.shift from
      .hypMem (by simp [Γy,Γx,dneAll]))
  have hpB : Proof Γy (.imp L (.imp (underY B) (underY P))) :=
    openedIn (show Proof Γy (predecessors B L P).shift from .hypMem (by simp [Γy,Γx]))
  have hL : Proof Γy L := .hypMem (by simp [Γy])
  have hUy : Proof Γy (underY U) := .hypMem (by simp [Γy])
  exact coverElim _ _ _ Γy hd ha (.impE hpB hL) (.impE hc hUy)

def subsetUnion (A B U P : Formula) :
    Proof [cover A B U,subset A P,subset B P,dneAll P] (subset U P) := by
  apply Proof.allI
  apply Proof.impI
  let Γ := U::[cover A B U,subset A P,subset B P,dneAll P].map Formula.shift
  change Proof Γ P
  have hU : Proof Γ U := .hypMem (by simp [Γ])
  have hc : Proof Γ (.imp U (.imp (.imp A .bot) B)) :=
    openedIn (.hypMem (by simp [Γ,cover,subset]))
  have ha : Proof Γ (.imp A P) := openedIn (.hypMem (by simp [Γ,subset]))
  have hb : Proof Γ (.imp B P) := openedIn (.hypMem (by simp [Γ,subset]))
  have hd : Proof Γ (dneStatement P) := openedIn (.hypMem (by simp [Γ,dneAll]))
  exact coverElim A B P Γ hd ha hb (.impE hc hU)

/-- Materialized two-block induction proof. For a finite sum, apply
this recursively to the successive principal-tag blocks. -/
def finiteSumTI (A B U L P : Formula) :
    Proof [subset A U,subset B U,Initial A U L,cover A B U,dneAll P,
      transfinite A L P,transfinite B L P] (transfinite U L P) := by
  apply Proof.impI
  let Γ := [progress U L P,subset A U,subset B U,Initial A U L,cover A B U,dneAll P,
    transfinite A L P,transfinite B L P]
  change Proof Γ (subset U P)
  have hpart1 : Proof Γ (progress A L P) :=
    .weaken (by simp [Γ]) (progressInitial A U L P)
  have hA : Proof Γ (subset A P) :=
    .impE (show Proof Γ (transfinite A L P) from .hypMem (by simp [Γ])) hpart1
  have hpart2 : Proof Γ (progress B L P) := by
    have h := Proof.impI (Proof.impI (Proof.impI (progressSecond A B U L P)))
    have h' : Proof Γ (.imp (subset A P) (.imp (cover A B U) (.imp (subset B U) (progress B L P)))) :=
      .weaken (by simp [Γ]) h
    exact .impE (.impE (.impE h' hA) (.hypMem (by simp [Γ]))) (.hypMem (by simp [Γ]))
  have hB : Proof Γ (subset B P) :=
    .impE (show Proof Γ (transfinite B L P) from .hypMem (by simp [Γ])) hpart2
  have h := Proof.impI (Proof.impI (Proof.impI (subsetUnion A B U P)))
  have h' : Proof Γ (.imp (subset B P) (.imp (subset A P) (.imp (cover A B U) (subset U P)))) :=
    .weaken (by simp [Γ]) h
  exact .impE (.impE (.impE h' hB) hA) (.hypMem (by simp [Γ]))

end ProofData

#print axioms ProofData.finiteSumTI

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

theorem coverElimNeed {Γ A B P} (hd : Proof Γ (dneStatement P))
    (ha : Proof Γ (.imp A P)) (hb : Proof Γ (.imp B P))
    (hc : Proof Γ (.imp (.imp A .bot) B)) :
    (ProofData.coverElim A B P Γ hd ha hb hc).need ≤
      max hd.need (max ha.need (max hb.need hc.need)) := by
  simp only [ProofData.coverElim,ProofData.weakenLeft,Proof.hypMem,Proof.need,Nat.zero_max,Nat.max_zero]
  apply Nat.le_of_eq
  rw [Nat.max_comm hc.need ha.need,Nat.max_left_comm hb.need ha.need]
  rfl

theorem progressInitialNeed (A U L P : Formula) :
    (ProofData.progressInitial A U L P).need=0 := by
  simp only [ProofData.progressInitial,ProofData.shift,ProofData.weakenLeft,Proof.hypMem,Proof.need,id]
  apply Nat.sub_eq_zero_of_le
  apply Nat.max_le.mpr
  constructor
  · apply Nat.max_le.mpr
    constructor
    · change (ProofData.openedIn (p:=.imp U (.imp (predecessors U L P) P)) _).need ≤ 1
      exact Nat.le_of_eq (openedInNeed _)
    · apply Nat.max_le.mpr
      constructor
      · change (ProofData.openedIn (p:=.imp A U) _).need≤1
        exact Nat.le_of_eq (openedInNeed _)
      · decide
  · apply Nat.sub_le_sub_right (m:=2) (k:=1)
    apply Nat.max_le.mpr
    constructor
    · apply Nat.max_le.mpr
      constructor
      · change (ProofData.openedIn (p:=.imp L (.imp (underY A) (underY P))) _).need≤2
        exact Nat.le_trans (Nat.le_of_eq (openedInNeed _)) (by change 1≤2; decide)
      · decide
    · apply Nat.max_le.mpr
      constructor
      · apply Nat.max_le.mpr
        constructor
        · apply Nat.le_trans (Nat.le_of_eq (openedInNeed _))
          simp only [Proof.need]
          apply Nat.max_le.mpr
          constructor
          · apply Nat.succ_le_succ
            apply Nat.max_le.mpr
            constructor
            · change (ProofData.openedIn (p:=.imp A (predecessors U L A)) _).need≤1
              exact Nat.le_of_eq (openedInNeed _)
            · decide
          · decide
        · decide
      · decide

#print axioms progressInitialNeed

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

theorem progressSecondNeed (A B U L P : Formula) :
    (ProofData.progressSecond A B U L P).need=0 := by
  simp only [ProofData.progressSecond,Proof.hypMem,Proof.need,id]
  apply Nat.sub_eq_zero_of_le
  apply Nat.max_le.mpr
  constructor
  · apply Nat.max_le.mpr
    constructor
    · change (ProofData.openedIn (p:=.imp U (.imp (predecessors U L P) P)) _).need≤1
      exact Nat.le_of_eq (openedInNeed _)
    · apply Nat.max_le.mpr
      constructor
      · change (ProofData.openedIn (p:=.imp B U) _).need≤1
        exact Nat.le_of_eq (openedInNeed _)
      · decide
  · apply Nat.sub_le_sub_right (m:=2) (k:=1)
    apply Nat.le_trans (coverElimNeed _ _ _ _)
    apply Nat.max_le.mpr
    constructor
    · change (ProofData.openedTwiceIn (p:=dneStatement P) _).need≤2
      exact Nat.le_trans (Nat.le_of_eq (openedTwiceNeed _)) (by change 1≤2; decide)
    · apply Nat.max_le.mpr
      constructor
      · change (ProofData.openedTwiceIn (p:=.imp A P) _).need≤2
        exact Nat.le_trans (Nat.le_of_eq (openedTwiceNeed _)) (by change 1≤2; decide)
      · apply Nat.max_le.mpr
        constructor
        · apply Nat.max_le.mpr
          constructor
          · change (ProofData.openedIn (p:=.imp L (.imp (underY B) (underY P))) _).need≤2
            exact Nat.le_trans (Nat.le_of_eq (openedInNeed _)) (by change 1≤2; decide)
          · change 0≤2; decide
        · apply Nat.max_le.mpr
          constructor
          · change (ProofData.openedTwiceIn (p:=.imp U (.imp (.imp A .bot) B)) _).need≤2
            exact Nat.le_trans (Nat.le_of_eq (openedTwiceNeed _)) (by change 1≤2; decide)
          · change 0≤2; decide

theorem subsetUnionNeed (A B U P : Formula) :
    (ProofData.subsetUnion A B U P).need=0 := by
  simp only [ProofData.subsetUnion,Proof.hypMem,Proof.need,id]
  apply Nat.sub_eq_zero_of_le
  apply Nat.le_trans (coverElimNeed _ _ _ _)
  apply Nat.max_le.mpr
  constructor
  · change (ProofData.openedIn (p:=dneStatement P) _).need≤1
    exact Nat.le_of_eq (openedInNeed _)
  · apply Nat.max_le.mpr
    constructor
    · change (ProofData.openedIn (p:=.imp A P) _).need≤1
      exact Nat.le_of_eq (openedInNeed _)
    · apply Nat.max_le.mpr
      constructor
      · change (ProofData.openedIn (p:=.imp B P) _).need≤1
        exact Nat.le_of_eq (openedInNeed _)
      · apply Nat.max_le.mpr
        constructor
        · change (ProofData.openedIn (p:=.imp U (.imp (.imp A .bot) B)) _).need≤1
          exact Nat.le_of_eq (openedInNeed _)
        · change 0≤1; decide

theorem finiteSumTINeed (A B U L P : Formula) :
    (ProofData.finiteSumTI A B U L P).need=0 := by
  simp only [ProofData.finiteSumTI,Proof.hypMem,Proof.need,id]
  rw [progressInitialNeed,progressSecondNeed,subsetUnionNeed]
  rfl

#print axioms finiteSumTINeed

end ParameterFreeReaders.ObjectID
