import NativeAnnotatedProofRoster
import NativeRawTypeReductionComputable

namespace NativeQuery.NativeAnnotatedProofComputable
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeAnnotatedProofRoster NativeQuery.NativeRawTypeReductionComputable
open NativeQuery.NativeSyntaxNumbers NativeQuery.NativeRawShifts NativeQuery.NativeRawTypePlugComputable
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable
set_option linter.unusedSimpArgs false

/-- Primitive constructors in the original historical syntax coding. -/
theorem tyVarC : Computable Ty.var := Computable.encode_iff.mp
  (varPR.to_comp.of_eq fun n=>by change var n=tyCode (.var n); rw [varExact,termCode_var,tyCode_var])
theorem tyArrC : Computable₂ Ty.arr := Computable.encode_iff.mp
  ((tyArrPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>tyArrExact p.1 p.2))
theorem tyAllC : Computable₂ Ty.all := Computable.encode_iff.mp
  ((tyAllPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>tyAllExact p.1 p.2))
theorem tyLamC : Computable₂ Ty.lam := Computable.encode_iff.mp
  ((tyLamPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>tyLamExact p.1 p.2))
theorem tyAppC : Computable₂ Ty.app := Computable.encode_iff.mp
  ((tyAppPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>tyAppExact p.1 p.2))
theorem termVarC : Computable Term.var := Computable.encode_iff.mp (varPR.to_comp.of_eq varExact)
theorem termLamC : Computable₂ Term.lam := Computable.encode_iff.mp
  ((lamPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>lamExact p.1 p.2))
theorem termAppC : Computable₂ Term.app := Computable.encode_iff.mp
  ((appPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>appExact p.1 p.2))
theorem termGenC : Computable₂ Term.gen := Computable.encode_iff.mp
  ((genPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>genExact p.1 p.2))
theorem termSpecC : Computable₂ Term.spec := Computable.encode_iff.mp
  ((specPR.to_comp.comp (Computable.encode.comp Computable.fst) (Computable.encode.comp Computable.snd)).of_eq
    (fun p=>specExact p.1 p.2))
theorem termAskC : Computable Term.ask := Computable.encode_iff.mp
  ((unNodePR.to_comp.comp (Computable.const 5) Computable.encode).of_eq fun t=>by
    change unNode 5 (termCode t)=termCode (.ask t)
    unfold unNode NativeSyntaxNumbers.atom fork
    rw [termCode_ask,atomPR_correct])

theorem kindArrC : Computable₂ Kind.arr := Computable.encode_iff.mp
  ((binNodePR.to_comp.comp ((Computable.const 1).pair
    ((Computable.encode.comp Computable.fst).pair (Computable.encode.comp Computable.snd)))).of_eq fun p=>by
    change binNode 1 (kindCode p.1) (kindCode p.2)=kindCode (.arr p.1 p.2)
    simp [binNode,NativeSyntaxNumbers.atom,fork,kindCode,encKind,NativeLongAsk.treeCode_fork_tag,NativeLongAsk.treeCode_atom_tag,atomPR_correct])

theorem levelKindC : Computable levelKind := by
  have h := Computable.nat_rec (Computable.id : Computable (fun n : Nat=>n))
    (Computable.const Kind.star)
    ((kindArrC.comp (Computable.snd.comp Computable.snd) (Computable.const Kind.star)).to₂)
  refine h.of_eq ?_
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (fun k=>Kind.arr k Kind.star) ih

theorem shiftCtxC : Computable (fun Γ : List Ty=>Γ.map (fun a=>a.ren (·+1))) := by
  have h := Computable.listFoldl (fun Γ : List Ty=>Γ) (fun _=>[]) (fun _ l a=>l++[a.ren (·+1)])
    Computable.id (Computable.const ([] : List Ty))
    (Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (Computable.list_cons.comp (tyRenComputable.comp (Computable.snd.comp Computable.snd)) (Computable.const [])))
  refine h.of_eq ?_
  intro Γ
  have e : ∀ (l : List Ty), Γ.foldl (fun l a=>l++[a.ren (·+1)]) l=l++Γ.map (fun a=>a.ren (·+1)) := by
    induction Γ with
    | nil=>simp
    | cons a Γ ih=>intro l; simp [List.foldl_cons,ih,List.append_assoc]
  simpa using e []

section
variable {X A : Type} [Primcodable X] [Primcodable A]
theorem eqC {f g : X→A} [DecidableEq A] (hf : Computable f) (hg : Computable g) :
    Computable (fun x=>decide (f x=g x)) := Primrec.eq.decide.to_comp.comp hf hg
theorem andC {p q : X→Prop} [DecidablePred p] [DecidablePred q]
    (hp : Computable (fun x=>decide (p x))) (hq : Computable (fun x=>decide (q x))) :
    Computable (fun x=>decide (p x∧q x)) :=
  (Primrec.and.to_comp.comp hp hq).of_eq (fun x=>by simp)
theorem ltC {f g : X→Nat} (hf : Computable f) (hg : Computable g) :
    Computable (fun x=>decide (f x<g x)) := Primrec.nat_lt.decide.to_comp.comp hf hg
theorem leC {f g : X→Nat} (hf : Computable f) (hg : Computable g) :
    Computable (fun x=>decide (f x≤g x)) := Primrec.nat_le.decide.to_comp.comp hf hg
theorem succC {f : X→Nat} (h : Computable f) : Computable (fun x=>f x+1) := Computable.succ.comp h
theorem twoC {f : X→Nat} (h : Computable f) : Computable (fun x=>f x+2) := succC (succC h)
theorem consC {f : X→A} {g : X→List A} (hf : Computable f) (hg : Computable g) :
    Computable (fun x=>f x::g x) := Computable.list_cons.comp hf hg
theorem someC {f : X→A} (hf : Computable f) : Computable (fun x=>some (f x)) := Computable.option_some.comp hf
end

theorem getKC : Computable₂ getK := by
  apply Computable₂.mk
  exact ((Primrec.list_getD ([],Ty.var 0,0)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
theorem getTC : Computable₂ getT := by
  apply Computable₂.mk
  exact ((Primrec.list_getD ([],[],Term.var 0,Ty.var 0)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
theorem ctxOfC : Computable₂ ctxOf := (Primrec.list_getD 0).to_comp

theorem kAcceptC : Computable (fun p : Nat×State×KInstruction=>kAccept p.1 p.2.1 p.2.2) := by
  let X := Nat×State×KInstruction
  have hg : Computable (fun p : X=>p.1) := Computable.fst
  have hs : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun p : X=>p.2.2) := Computable.snd.comp Computable.snd
  have htag := Computable.fst.comp hi
  have hj := Computable.fst.comp (Computable.snd.comp hi)
  have ctx := Computable.fst.comp hj
  have ht := Computable.fst.comp (Computable.snd.comp hj)
  have hl := Computable.snd.comp (Computable.snd.comp hj)
  have hn := Computable.snd.comp (Computable.snd.comp hi)
  have hA := getKC.comp hs (Computable.const 0)
  have hB := getKC.comp hs (Computable.const 1)
  have ca := Computable.fst.comp hA
  have cb := Computable.fst.comp hB
  have ha := Computable.fst.comp (Computable.snd.comp hA)
  have hb := Computable.fst.comp (Computable.snd.comp hB)
  have la := Computable.snd.comp (Computable.snd.comp hA)
  have lb := Computable.snd.comp (Computable.snd.comp hB)
  have c0 := andC (eqC ht (tyVarC.comp hn)) (andC (eqC (ctxOfC.comp ctx hn) hl) (ltC (succC hl) hg))
  have c1 := andC (eqC ca ctx) (andC (eqC cb ctx) (andC (eqC la (Computable.const 0))
    (andC (eqC lb (Computable.const 0)) (andC (eqC ht (tyArrC.comp hb ha)) (eqC hl (Computable.const 0))))))
  have c2 := andC (eqC ca (consC hn ctx)) (andC (eqC la (Computable.const 0))
    (andC (eqC ht (tyAllC.comp (levelKindC.comp hn) ha)) (andC (eqC hl (Computable.const 0)) (ltC (succC hn) hg))))
  have c3 := andC (eqC ca (consC hn ctx)) (andC (eqC la (Computable.const 0))
    (andC (eqC ht (tyLamC.comp (levelKindC.comp hn) ha)) (andC (eqC hl (succC hn)) (ltC (twoC hn) hg))))
  have c4 := andC (eqC ca ctx) (andC (eqC cb ctx) (andC (eqC la hn)
    (andC (eqC lb (succC hn)) (andC (eqC ht (tyAppC.comp hb ha))
      (andC (eqC hl (Computable.const 0)) (ltC (twoC hn) hg))))))
  let tagEq (n : Nat) := eqC htag (Computable.const n)
  refine (Computable.cond (tagEq 0) c0 (Computable.cond (tagEq 1) c1 (Computable.cond (tagEq 2) c2
    (Computable.cond (tagEq 3) c3 (Computable.cond (tagEq 4) c4 (Computable.const false)))))).of_eq ?_
  intro p
  obtain ⟨g,s,tag,⟨ctx,t,l⟩,n⟩:=p
  cases ea : getK s 0 with | mk ca r =>
    obtain ⟨a,la⟩:=r
    cases eb : getK s 1 with | mk cb r =>
      obtain ⟨b,lb⟩:=r
      by_cases h0 : tag=0
      · simp [kAccept,ea,eb,h0]
      by_cases h1 : tag=1
      · simp [kAccept,ea,eb,h0,h1]
      by_cases h2 : tag=2
      · simp [kAccept,ea,eb,h0,h1,h2]
      by_cases h3 : tag=3
      · simp [kAccept,ea,eb,h0,h1,h2,h3]
      by_cases h4 : tag=4 <;> simp [kAccept,ea,eb,h0,h1,h2,h3,h4]

theorem tAcceptC : Computable (fun p : Nat×State×TInstruction=>tAccept p.1 p.2.1 p.2.2) := by
  let X := Nat×State×TInstruction
  have hg : Computable (fun p : X=>p.1) := Computable.fst
  have hs : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun p : X=>p.2.2) := Computable.snd.comp Computable.snd
  have htag := Computable.fst.comp hi
  have hj := Computable.fst.comp (Computable.snd.comp hi)
  have ctx := Computable.fst.comp hj
  have hΓ := Computable.fst.comp (Computable.snd.comp hj)
  have ht := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hj))
  have ha := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hj))
  have haux := Computable.snd.comp (Computable.snd.comp hi)
  have hn := Computable.fst.comp haux
  have body := Computable.fst.comp (Computable.snd.comp haux)
  have conv := Computable.snd.comp (Computable.snd.comp haux)
  have hK := getKC.comp hs (Computable.const 0)
  have ck := Computable.fst.comp hK
  have hk := Computable.fst.comp (Computable.snd.comp hK)
  have hl := Computable.snd.comp (Computable.snd.comp hK)
  have hA := getTC.comp hs (Computable.const 0)
  have hB := getTC.comp hs (Computable.const 1)
  have ca := Computable.fst.comp hA
  have Γa := Computable.fst.comp (Computable.snd.comp hA)
  have hu := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hA))
  have hb := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hA))
  have cb := Computable.fst.comp hB
  have Γb := Computable.fst.comp (Computable.snd.comp hB)
  have hv := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hB))
  have hd := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hB))
  have c0 := andC (eqC ht (termVarC.comp hn)) (eqC (Computable.list_getElem?.comp hΓ hn) (someC ha))
  have c1 := andC (eqC ck ctx) (andC (eqC hl (Computable.const 0)) (andC (eqC ca ctx)
    (andC (eqC Γa (consC hk hΓ)) (andC (eqC ht (termLamC.comp hk hu)) (eqC ha (tyArrC.comp hk hb))))))
  have c2 := andC (eqC ca ctx) (andC (eqC cb ctx) (andC (eqC Γa hΓ) (andC (eqC Γb hΓ)
    (andC (eqC hd (tyArrC.comp hb ha)) (eqC ht (termAppC.comp hv hu))))))
  have c3 := andC (eqC ca (consC hn ctx)) (andC (eqC Γa (shiftCtxC.comp hΓ))
    (andC (eqC ht (termGenC.comp (levelKindC.comp hn) hu))
      (andC (eqC ha (tyAllC.comp (levelKindC.comp hn) hb)) (ltC (succC hn) hg))))
  have c4 := andC (eqC ck ctx) (andC (eqC ca ctx) (andC (eqC Γa hΓ) (andC (eqC hl hn)
    (andC (eqC hb (tyAllC.comp (levelKindC.comp hn) body)) (andC (eqC ht (termSpecC.comp hu hk))
      (eqC ha (plugComputable.comp body hk)))))))
  have c5 := andC (eqC ca ctx) (andC (eqC Γa hΓ)
    (andC (eqC hb (tyArrC.comp (Computable.const CN) ha)) (eqC ht (termAskC.comp hu))))
  have c6 := andC (eqC ca ctx) (andC (eqC Γa hΓ) (andC (eqC ht hu)
    (eqC (conversionComputable.comp hb conv) (someC ha))))
  let tagEq (n : Nat) := eqC htag (Computable.const n)
  refine (Computable.cond (tagEq 0) c0 (Computable.cond (tagEq 1) c1 (Computable.cond (tagEq 2) c2
    (Computable.cond (tagEq 3) c3 (Computable.cond (tagEq 4) c4 (Computable.cond (tagEq 5) c5
      (Computable.cond (tagEq 6) c6 (Computable.const false)))))))).of_eq ?_
  intro p
  obtain ⟨g,s,tag,⟨ctx,Γ,t,a⟩,n,body,conv⟩:=p
  cases ek : getK s 0 with | mk ck r =>
    obtain ⟨k,l⟩:=r
    cases ea : getT s 0 with | mk ca r =>
      obtain ⟨Γa,u,b⟩:=r
      cases eb : getT s 1 with | mk cb r =>
        obtain ⟨Γb,v,d⟩:=r
        by_cases h0 : tag=0
        · simp [tAccept,ek,ea,eb,h0]
        by_cases h1 : tag=1
        · simp [tAccept,ek,ea,eb,h0,h1]
        by_cases h2 : tag=2
        · simp [tAccept,ek,ea,eb,h0,h1,h2]
        by_cases h3 : tag=3
        · simp [tAccept,ek,ea,eb,h0,h1,h2,h3]
        by_cases h4 : tag=4
        · simp [tAccept,ek,ea,eb,h0,h1,h2,h3,h4]
        by_cases h5 : tag=5
        · simp [tAccept,ek,ea,eb,h0,h1,h2,h3,h4,h5]
        by_cases h6 : tag=6 <;> simp [tAccept,ek,ea,eb,h0,h1,h2,h3,h4,h5,h6]

theorem kCountC : Computable kCount := by
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite ((Primrec.eq.comp Primrec.id (Primrec.const 1)).or
      (Primrec.eq.comp Primrec.id (Primrec.const 4))) (Primrec.const 2) (Primrec.const 1))).to_comp

theorem tKCountC : Computable tKCount :=
  (Primrec.ite ((Primrec.eq.comp Primrec.id (Primrec.const 1)).or
    (Primrec.eq.comp Primrec.id (Primrec.const 4))) (Primrec.const 1) (Primrec.const 0)).to_comp

theorem tCountC : Computable tCount :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const 2) (Primrec.const 1))).to_comp

theorem kReadyC : Computable (fun p : Nat×State×KInstruction=>kReady p.1 p.2.1 p.2.2) := by
  have hs : Computable (fun p : Nat×State×KInstruction=>p.2.1.1) := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hi : Computable (fun p : Nat×State×KInstruction=>p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  exact Primrec.and.to_comp.comp (leC (kCountC.comp hi) (Computable.list_length.comp hs)) kAcceptC

theorem tReadyC : Computable (fun p : Nat×State×TInstruction=>tReady p.1 p.2.1 p.2.2) := by
  have hs : Computable (fun p : Nat×State×TInstruction=>p.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun p : Nat×State×TInstruction=>p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  exact Primrec.and.to_comp.comp
    (andC (leC (tKCountC.comp hi) (Computable.list_length.comp (Computable.fst.comp hs)))
      (leC (tCountC.comp hi) (Computable.list_length.comp (Computable.snd.comp hs)))) tAcceptC

theorem performKC : Computable (fun p : Nat×State×KInstruction=>perform p.1 p.2.1 (.inl p.2.2)) := by
  let X := Nat×State×KInstruction
  have hs : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun p : X=>p.2.2) := Computable.snd.comp Computable.snd
  have hj := Computable.fst.comp (Computable.snd.comp hi)
  have hc := kCountC.comp (Computable.fst.comp hi)
  have hd := Primrec.list_drop.to_comp.comp hc (Computable.fst.comp hs)
  exact (Computable.cond kReadyC (someC ((consC hj hd).pair (Computable.snd.comp hs))) (Computable.const none)).of_eq
    (fun p=>by simp [perform])

theorem performTC : Computable (fun p : Nat×State×TInstruction=>perform p.1 p.2.1 (.inr p.2.2)) := by
  let X := Nat×State×TInstruction
  have hs : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun p : X=>p.2.2) := Computable.snd.comp Computable.snd
  have hj := Computable.fst.comp (Computable.snd.comp hi)
  have hk := tKCountC.comp (Computable.fst.comp hi)
  have ht := tCountC.comp (Computable.fst.comp hi)
  have hdK := Primrec.list_drop.to_comp.comp hk (Computable.fst.comp hs)
  have hdT := Primrec.list_drop.to_comp.comp ht (Computable.snd.comp hs)
  exact (Computable.cond tReadyC (someC (hdK.pair (consC hj hdT))) (Computable.const none)).of_eq
    (fun p=>by simp [perform])

theorem performC : Computable (fun p : Nat×State×Instruction=>perform p.1 p.2.1 p.2.2) := by
  let X := Nat×State×Instruction
  have hi : Computable (fun p : X=>p.2.2) := Computable.snd.comp Computable.snd
  have h1 : Computable₂ (fun (p : X) (i : KInstruction)=>perform p.1 p.2.1 (.inl i)) :=
    (performKC.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂
  have h2 : Computable₂ (fun (p : X) (i : TInstruction)=>perform p.1 p.2.1 (.inr i)) :=
    (performTC.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂
  exact (Computable.sumCasesOn hi h1 h2).of_eq (fun p=>by cases p.2.2 <;> rfl)

theorem advanceC : Computable (fun p : Nat×Option State×Instruction=>advance p.1 p.2.1 p.2.2) := by
  let X := Nat×Option State×Instruction
  have hs : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  have h : Computable₂ (fun (p : X) (s : State)=>perform p.1 s p.2.2) :=
    (performC.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂
  exact (Computable.option_bind hs h).of_eq (fun _=>rfl)

/-- Generic exact finite stack execution with an explicit parameter and a
total recursive local transition. Kept polymorphic so Lean checks the
list combinator once rather than elaborating the nested syntax ABI. -/
theorem genericRunC {G S I : Type} [Primcodable G] [Primcodable S] [Primcodable I]
    (step : G→Option S→I→Option S)
    (hstep : Computable (fun p : G×Option S×I=>step p.1 p.2.1 p.2.2)) :
    Computable (fun p : G×S×List I=>p.2.2.foldl (step p.1) (some p.2.1)) := by
  let X := G×S×List I
  have hs : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  have hp : Computable (fun p : X=>p.2.2) := Computable.snd.comp Computable.snd
  exact Computable.listFoldl (fun p : X=>p.2.2) (fun p=>some p.2.1) (fun p s i=>step p.1 s i)
    hp (someC hs) (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))

set_option maxHeartbeats 1000000 in
theorem runC : Computable (fun p : Nat×State×List Instruction=>run p.1 p.2.1 p.2.2) :=
  genericRunC advance advanceC

#print axioms runC
#print axioms tAcceptC
#print axioms kAcceptC
#print axioms levelKindC
#print axioms shiftCtxC
#print axioms getKC
end NativeQuery.NativeAnnotatedProofComputable
