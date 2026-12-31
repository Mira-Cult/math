import NativeQueryComputability.SourceWalkLeaves
/-! The numerical event walk is the original source proof compiler,
not merely a separate sound interpreter of Stock derivations. -/
namespace NativeQuery.SourceWalkExact
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open NativeQuery.SourceLogicalEvents NativeQuery.SourceWalkState NativeQuery.SourceCheckEvents
open NativeQuery.SourceWalkFinish NativeQuery.SourceWalkStack
open NativeQuery.ComputableSourceWalk NativeQuery.SourcePortMachine
open NativeQuery.FrameAddressMachine (History Represents)
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceAxiomEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents NativeQuery.SourceStabilityEvents
open NativeQuery.SourceExchangePlanCode NativeQuery.SourceStableMachine
open Aperture.Tier (Ty)
local infixr:67 " +: " => Frame.push

theorem optionCaseSome {α : Type} {β : Sort u} {o : Option α} {v : α}
    (h : o = some v) (n : o = none → β) (s : (v : α) → o = some v → β) :
    Option.rec (motive := fun x => o=x→β) n s o rfl = s v h := by subst o; rfl
theorem eqRecApply {α : Sort u} {β : Sort v} {a b c : α} (h : b=c)
    (f : a=b→β) (p : a=c) :
    Eq.rec (motive := fun x _ => a=x→β) f h p = f (p.trans h.symm) := by subst c; rfl

/-- Changing the index witness of the original proof kit does not change
its supplied rule objects. -/
theorem supplyKitCanonical {n : Nat} (c : Ctx) (h : c.length=n) (p : Pf) :
    supply (kit n) c h p = supply (kit c.length) c rfl p := by subst n; rfl

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 2000000 in
theorem deriveExact (p : Pf) (c : Ctx) (q : Seq) (check : infer c p=some q)
    (h : History) (Δ : Frame c) (R : Represents h Δ) (l : Ls Δ q.ant) (k : Rs Δ q.suc) :
    W complexLeaf (envAt h l k) p=emitProof (derive c p check) Δ l k := by
  induction p generalizing c q h with
  | id a=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases Option.some.inj check
    erw [WIdent]
    simp [derive,fold,good]
  | botL=>
    simp only [infer] at check
    cases Option.some.inj check
    erw [WBottom]
    rfl
  | wkL a p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases Option.some.inj check
      erw [WWkL,ih c _ hp h Δ R l.tail k]
      simp [derive,fold,hp,good,supply,wkLExact]
      all_goals try rw [optionCaseSome hp]
      all_goals try simp only [eqRecApply]
      all_goals try dsimp only
      all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
      all_goals try dsimp only
      all_goals try erw [wkLExact]
  | wkR a p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases Option.some.inj check
      erw [WWkR,ih c _ hp h Δ R l k.tail]
      simp [derive,fold,hp,good,supply,wkRExact]
      all_goals try rw [optionCaseSome hp]
      all_goals try simp only [eqRecApply]
      all_goals try dsimp only
      all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
      all_goals try dsimp only
      all_goals try erw [wkRExact]
  | ctrL p ih=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases L with
      | nil=>contradiction
      | cons a T=>
        cases T with
        | nil=>contradiction
        | cons b U=>
          simp only at check
          split at check
          case isFalse=>contradiction
          rename_i e
          subst b
          cases Option.some.inj check
          erw [WCtrL,ih c _ hp h Δ R (.add l.top l.typed l) k]
          simp [derive,fold,hp,supply,ctrLExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [ctrLExact]
  | ctrR p ih=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases K with
      | nil=>contradiction
      | cons a T=>
        cases T with
        | nil=>contradiction
        | cons b U=>
          simp only at check
          split at check
          case isFalse=>contradiction
          rename_i e
          subst b
          cases Option.some.inj check
          erw [WCtrR,ih c _ hp h Δ R l (.add k.top k.typed k)]
          simp [derive,fold,hp,supply,ctrRExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [ctrRExact]
  | unfocusL n p ih=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases L with
      | nil=>contradiction
      | cons a T=>
        cases y:insertAt? n a T with
        | none=>simp [y] at check
        | some U=>
          simp only [y,Option.map] at check
          cases Option.some.inj check
          erw [WUnfocusL complexLeaf h a n y,ih c _ hp h Δ R ((Ports.select n a T y).val l) k]
          simp [derive,fold,hp,y,supply,unfocusLExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try rw [optionCaseSome y]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [unfocusLExact]
  | unfocusR n p ih=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases K with
      | nil=>contradiction
      | cons a T=>
        cases y:insertAt? n a T with
        | none=>simp [y] at check
        | some U=>
          simp only [y,Option.map] at check
          cases Option.some.inj check
          erw [WUnfocusR complexLeaf h a n y,ih c _ hp h Δ R l ((Ports.select n a T y).val k)]
          simp [derive,fold,hp,y,supply,unfocusRExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try rw [optionCaseSome y]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [unfocusRExact]
  | negL p ih=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases K with
      | nil=>contradiction
      | cons a D=>
        cases Option.some.inj check
        erw [WNegL,ih c _ hp h Δ R l.tail (.add l.top l.typed k)]
        simp [derive,fold,hp,supply,negLExact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [negLExact]
  | negR p ih=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases L with
      | nil=>contradiction
      | cons a G'=>
        cases Option.some.inj check
        erw [WNegR complexLeaf h hp,ih c _ hp ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (ty a))]
        simp [derive,fold,hp,supply,negRExact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [negRExact]
  | cut a p t ip it=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases ht:infer c t with
      | none=>simp [ht] at check
      | some qp=>
        obtain ⟨J,I⟩:=qp
        simp only [ht] at check
        cases K with
        | nil=>contradiction
        | cons x T=>
          cases J with
          | nil=>contradiction
          | cons y U=>
            simp only at check
            split at check
            case isFalse=>contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
            cases Option.some.inj check
            erw [WCut,it c _ ht ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (ty y)),
              ip c _ hp ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (dual y))]
            simp [derive,fold,hp,ht,good,supply,cutExact]
            all_goals try rw [optionCaseSome hp]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try rw [optionCaseSome ht]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
            all_goals try dsimp only
            all_goals try erw [cutExact]
  | impL p t ip it=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases ht:infer c t with
      | none=>simp [ht] at check
      | some qp=>
        obtain ⟨J,I⟩:=qp
        simp only [ht] at check
        cases K with
        | nil=>contradiction
        | cons a T=>
          cases J with
          | nil=>contradiction
          | cons b U=>
            simp only at check
            split at check
            case isFalse=>contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨rfl,rfl⟩
            cases Option.some.inj check
            erw [WImpL complexLeaf h hp ht,it c _ ht ((0,0)::(0,0)::h) _
              (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty a)) (ty b)),
              ip c _ hp ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (dual a))]
            simp [derive,fold,hp,ht,supply,impLExact]
            all_goals try rw [optionCaseSome hp]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try rw [optionCaseSome ht]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
            all_goals try dsimp only
            all_goals try erw [impLExact]
  | impR p ih=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases L with
      | nil=>contradiction
      | cons a A=>
        cases K with
        | nil=>contradiction
        | cons b B=>
          cases Option.some.inj check
          have ok:=inScope (c:=c) (b:=b) ⟨a,A,B,p,hp⟩
          erw [WImpR complexLeaf h hp,ih c _ hp ((0,0)::(0,0)::h) _
            (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty a)) (dual b)),
            stableCodeFrame (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty a)) (jt (ty b))) b ok]
          simp [derive,fold,hp,supply,kit,actions,impRExact,realizeExact,realizeE]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [impRExact, realizeExact]
          all_goals try erw [realizeExact]
          all_goals try rfl
  | andL1 b p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases L with
      | nil=>contradiction
      | cons a T=>
        cases Option.some.inj check
        erw [WAndL1 complexLeaf h hp,ih c _ hp ((0,0)::(0,0)::h) _
          (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty a)) (ty b))]
        simp [derive,fold,hp,good,supply,andL1Exact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [andL1Exact]
  | andL2 a p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases L with
      | nil=>contradiction
      | cons b T=>
        cases Option.some.inj check
        erw [WAndL2 complexLeaf h hp,ih c _ hp ((0,0)::(0,0)::h) _
          (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty a)) (ty b))]
        simp [derive,fold,hp,good,supply,andL2Exact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [andL2Exact]
  | andR p t ip it=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases ht:infer c t with
      | none=>simp [ht] at check
      | some qp=>
        obtain ⟨J,I⟩:=qp
        simp only [ht] at check
        cases K with
        | nil=>contradiction
        | cons a T=>
          cases I with
          | nil=>contradiction
          | cons b U=>
            simp only at check
            split at check
            case isFalse=>contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨rfl,rfl⟩
            cases Option.some.inj check
            erw [WAndR complexLeaf h hp ht,it c _ ht ((0,0)::(0,0)::h) _
              (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty a)) (dual b)),
              ip c _ hp ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (dual a))]
            simp [derive,fold,hp,ht,supply,andRExact]
            all_goals try rw [optionCaseSome hp]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try rw [optionCaseSome ht]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
            all_goals try dsimp only
            all_goals try erw [andRExact]
  | orL p t ip it=>
    simp only [infer] at check
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases ht:infer c t with
      | none=>simp [ht] at check
      | some qp=>
        obtain ⟨J,I⟩:=qp
        simp only [ht] at check
        cases L with
        | nil=>contradiction
        | cons a T=>
          cases J with
          | nil=>contradiction
          | cons b U=>
            simp only at check
            split at check
            case isFalse=>contradiction
            rename_i e
            simp only [Bool.and_eq_true,decide_eq_true_eq] at e
            rcases e with ⟨rfl,rfl⟩
            cases Option.some.inj check
            erw [WOrL complexLeaf h hp ht,it c _ ht ((0,0)::(0,0)::h) _
              (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (dual a)) (ty b)),
              ip c _ hp ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (ty a))]
            simp [derive,fold,hp,ht,supply,orLExact]
            all_goals try rw [optionCaseSome hp]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try rw [optionCaseSome ht]
            all_goals try simp only [eqRecApply]
            all_goals try dsimp only
            all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
            all_goals try dsimp only
            all_goals try erw [orLExact]
  | orR1 b p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases K with
      | nil=>contradiction
      | cons a T=>
        cases Option.some.inj check
        erw [WOrR1 complexLeaf h hp,ih c _ hp ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (dual a))]
        simp [derive,fold,hp,good,supply,orR1Exact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [orR1Exact]
  | orR2 a p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i good
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases K with
      | nil=>contradiction
      | cons b T=>
        cases Option.some.inj check
        erw [WOrR2 complexLeaf h hp,ih c _ hp ((0,0)::h) _ (NativeQuery.FrameAddressMachine.push R (dual b))]
        simp [derive,fold,hp,good,supply,orR2Exact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [orR2Exact]
  | allL s a w p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases L with
      | nil=>contradiction
      | cons x T=>
        simp only at check
        split at check
        case isFalse=>contradiction
        rename_i e
        subst x
        cases Option.some.inj check
        cases s with
        | nat=>
          obtain ⟨num,rfl,ok⟩:=numericCell c w ((Bool.and_eq_true _ _).mp allow).2
          erw [WNumAllL complexLeaf h a num hp,ih c _ hp ((0,0)::(0,0)::h) _
            (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R G) (ty (a.subst .nat 0 (.num num))))]
          have nn:actualNumber h (Aperture.Graded.PrimitiveDescent.Walk.num num)=events (numberTyped num Δ ok).typing := by
            rw [actualNumber,templateExact,←numberEventsFrame R num ok];rfl
          rw [nn]
          simp [derive,fold,hp,allow,supply,kit,actions,numAllL,numericAllLExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [numericAllLExact]
          all_goals try erw [realizeExact]
          all_goals try rfl
        | set t=>
          obtain ⟨i,rfl,ok⟩:=namedCell c t w ((Bool.and_eq_true _ _).mp allow).2
          erw [WSetAllL complexLeaf h t a i hp,ih c _ hp ((0,0)::h) _
            (NativeQuery.FrameAddressMachine.push R (ty (a.subst (.set t) 0 (.setVar t i))))]
          rw [NativeQuery.FrameAddressMachine.lookupExact,R.st,NativeQuery.FrameAddressMachine.lookupExact,R.gd]
          simp [derive,fold,hp,allow,supply,kit,actions,setAllL,setAllLExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [setAllLExact]
          all_goals try erw [realizeExact]
          all_goals try rfl
  | exR s a w p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases hp : infer c p with
    | none=>simp [hp] at check
    | some qp=>
      obtain ⟨L,K⟩:=qp
      simp only [hp] at check
      cases K with
      | nil=>contradiction
      | cons x T=>
        simp only at check
        split at check
        case isFalse=>contradiction
        rename_i e
        subst x
        cases Option.some.inj check
        cases s with
        | nat=>
          obtain ⟨num,rfl,ok⟩:=numericCell c w ((Bool.and_eq_true _ _).mp allow).2
          erw [WNumExR complexLeaf h a num hp,ih c _ hp ((0,0)::h) _
            (NativeQuery.FrameAddressMachine.push R (dual (a.subst .nat 0 (.num num))))]
          have nn:actualNumber ((0,0)::(0,0)::h) (Aperture.Graded.PrimitiveDescent.Walk.num num)=
            events (numberTyped num (fn G (dual a)+:ty a+:Δ) ok).typing := by
            rw [actualNumber,templateExact,←numberEventsFrame
              (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.push R (ty a)) (fn G (dual a))) num ok];rfl
          rw [nn]
          simp [derive,fold,hp,allow,supply,kit,actions,numExR,numericExRExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [numericExRExact]
          all_goals try erw [realizeExact]
          all_goals try rfl
        | set t=>
          obtain ⟨i,rfl,ok⟩:=namedCell c t w ((Bool.and_eq_true _ _).mp allow).2
          erw [WSetExR complexLeaf h t a i hp,ih c _ hp ((0,0)::h) _
            (NativeQuery.FrameAddressMachine.push R (dual (a.subst (.set t) 0 (.setVar t i))))]
          rw [NativeQuery.FrameAddressMachine.lookupExact,R.st,NativeQuery.FrameAddressMachine.lookupExact,R.gd]
          simp [derive,fold,hp,allow,supply,kit,actions,setExR,setExRExact]
          all_goals try rw [optionCaseSome hp]
          all_goals try simp only [eqRecApply]
          all_goals try dsimp only
          all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
          all_goals try dsimp only
          all_goals try erw [setExRExact]
          all_goals try erw [realizeExact]
          all_goals try rfl
  | allR s a side p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases hp : infer (c.push s) p with
    | none=>simp [hp] at check
    | some qp=>
      simp only [hp] at check
      split at check
      case isFalse=>contradiction
      rename_i e
      subst qp
      cases Option.some.inj check
      obtain ⟨L,K⟩:=side
      have E := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp allow).1
      have ee : c.allows s=true := E.1
      have ha : a.wf (c.push s)=true := E.2
      cases s with
      | nat=>
        let R' := NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.pushNum R ee) (dual a)
        erw [WNumAllR complexLeaf h a ee,ih (c.push .nat) _ hp ((0,0)::(1,0)::h) _ R',
          stableCodeFrame (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.pushNum R ee) (jt (ty a))) a ha]
        simp [derive,fold,hp,allow,supply,kit,actions,numAllR,numericAllRExact,numAllRBody,realizeExact,realizeE]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [numericAllRExact, realizeExact]
        all_goals try simp only [supplyKitCanonical]
        all_goals try erw [realizeExact]
        all_goals try rfl
      | set t=>
        let R' := NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.enter R t ee) (dual a)
        erw [WSetAllR complexLeaf h t a ee,ih (c.push (.set t)) _ hp ((0,0)::(2,t.level)::h) _ R',
          stableCodeFrame (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.enter R t ee) (jt (ty a))) a ha]
        simp [derive,fold,hp,allow,supply,kit,actions,setAllR,setAllRExact,setAllRBody,realizeExact,realizeE]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [setAllRExact, realizeExact]
        all_goals try simp only [supplyKitCanonical]
        all_goals try erw [realizeExact]
        all_goals try rfl
  | exL s a side p ih=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases hp : infer (c.push s) p with
    | none=>simp [hp] at check
    | some qp=>
      simp only [hp] at check
      split at check
      case isFalse=>contradiction
      rename_i e
      subst qp
      cases Option.some.inj check
      obtain ⟨L,K⟩:=side
      have ee : c.allows s=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp allow).1).1
      cases s with
      | nat=>
        erw [WNumExL complexLeaf h a ee,ih (c.push .nat) _ hp ((0,0)::(1,0)::h) _
          (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.pushNum R ee) (ty a))]
        simp [derive,fold,hp,allow,supply,kit,actions,numExL,numericExLExact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [numericExLExact]
        all_goals try simp only [supplyKitCanonical]
        all_goals try erw [realizeExact]
        all_goals try rfl
      | set t=>
        erw [WSetExL complexLeaf h t a ee,ih (c.push (.set t)) _ hp ((0,0)::(2,t.level)::h) _
          (NativeQuery.FrameAddressMachine.push (NativeQuery.FrameAddressMachine.enter R t ee) (ty a))]
        simp [derive,fold,hp,allow,supply,kit,actions,setExL,setExLExact]
        all_goals try rw [optionCaseSome hp]
        all_goals try simp only [eqRecApply]
        all_goals try dsimp only
        all_goals try simp only [true_and,and_self,eq_self_iff_true,dite_eq_left True.intro,eqRecApply]
        all_goals try dsimp only
        all_goals try erw [setExLExact]
        all_goals try simp only [supplyKitCanonical]
        all_goals try erw [realizeExact]
        all_goals try rfl
  | comp s a=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases Option.some.inj check
    erw [WComprehension R s a allow]
    simp [derive,fold,supply,kit,actions,allow]
  | ext s=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases Option.some.inj check
    erw [WExt h s allow]
    simp [derive,fold,supply,kit,actions,allow]
  | ind a=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases Option.some.inj check
    -- The checked induction leaf is independent of its scope witness.
    erw [WInd h a allow]
    simp [derive,fold,supply,kit,actions,allow]
  | eqRefl s t=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases Option.some.inj check
    cases s with
    | nat=>
      obtain ⟨n,rfl,_⟩:=numericCell c t (Bool.and_eq_true_iff.mp allow).2
      erw [WEqN h]
      simp [derive,fold,supply,kit,actions,allow,reflexive]
      rfl
    | set u=>
      obtain ⟨i,rfl,_⟩:=namedCell c u t (Bool.and_eq_true_iff.mp allow).2
      cases u with
      | nat=>erw [WEqX h];simp [derive,fold,supply,kit,actions,allow,reflexive]
      | set t=>erw [WEqF h];simp [derive,fold,supply,kit,actions,allow,reflexive]
  | eqSubst s t u a=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases Option.some.inj check
    have hx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allow).1).1).2
    have hy := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allow).1).2
    cases s with
    | nat=>
      obtain ⟨x,rfl,_⟩:=numericCell c t hx
      obtain ⟨y,rfl,_⟩:=numericCell c u hy
      erw [WMoveN h]
      simp [derive,fold,supply,kit,actions,allow,numericTransport]
      rfl
    | set t0=>
      obtain ⟨i,rfl,_⟩:=namedCell c t0 t hx
      obtain ⟨j,rfl,_⟩:=namedCell c t0 u hy
      erw [WMoveSet R t0 a i j allow]
      simp [derive,fold,supply,kit,actions,allow]
  | pa ax=>
    simp only [infer] at check
    split at check
    case isFalse=>contradiction
    rename_i allow
    cases Option.some.inj check
    erw [WPA h ax allow]
    simp [derive,fold,supply,kit,actions,allow]
#print axioms deriveExact
end NativeQuery.SourceWalkExact
