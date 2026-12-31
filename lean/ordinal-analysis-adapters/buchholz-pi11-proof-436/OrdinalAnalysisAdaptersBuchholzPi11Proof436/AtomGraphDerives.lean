import OrdinalAnalysisAdaptersBuchholzPi11Proof436.TagGraphDerives
import OrdinalAnalysisAdaptersBuchholzPi11436.TaggedLeaves
import OrdinalAnalysisAdaptersBuchholzPRA436.WordPRA
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyClosing
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.NatTagGraphDerives

/-! Literal parity of each actual finite-ID numerical atom. -/
set_option autoImplicit false
set_option warningAsError true
namespace ParameterFreeReaders.ObjectID.Named
open ParameterFreeReaders.ObjectID.PRAModel
open ParameterFreeReaders.ObjectID
open L2Logic.ACA0.Context L2Logic.L2
open Aperture.Bridge Aperture.Code
open Aperture.PRA (push)
open Aperture.PRA.Object (Tm Fm)
open LogicCommon.Hilbert
variable {T : F→Prop} {Γ : List F}

private theorem argGraph (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm)
    (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) (a : Argument) :
    D T Γ (termGraph (argTm σ a) ρ (atArg a e)) := by
  cases a with
  | var i=>exact vals i
  | lit n=>exact litTmGraph ρ n

private theorem inputEven (ts : List NTerm) (ge : good ts) :
    ∀ i v,v∈(inputTerms ts i).vars→v%2=0 := by
  intro i v h
  unfold inputTerms at h
  cases he:ts[i/2]? with
  | none=>simp [he,PALogic.Spec.PA.Term.vars] at h
  | some t=>exact ge t (List.mem_of_getElem? he) _ (by simpa [he] using h)

private theorem numClosed (n : Nat) : ∀ v,v∉(PALogic.Spec.PA.Term.num n).vars := by
  induction n with
  | zero=>simp [PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars]
  | succ n ih=>exact ih

private theorem oddInput (ts : List NTerm) (i : Nat) :
    inputTerms ts (2*i+1)=ts[i]?.getD .zero := by
  unfold inputTerms
  rw [show (2*i+1)/2=i by omega]

private theorem atomGraph {k : Nat} (g : PR k) (ids : Fin k→Nat) (ts : List NTerm) (ge : good ts) :
    D T Γ (plug (inputTerms ts) (oddify (graph g (fun i=>.var (ids i)) (.num 1)))) ↔
      D T Γ (graph g (fun i=>ts[ids i]?.getD .zero) (.num 1)) := by
  have d:=graphOddPlugDerives (T:=T) (Γ:=Γ) g ids (.num 1) (inputTerms ts) (inputEven ts ge) (numClosed 1)
  simp only [oddInput] at d
  exact d

private theorem argumentEq (ρ : Nat→NTerm) (a b : Tm) (u v : NTerm)
    (da : D T Γ (termGraph a ρ u)) (db : D T Γ (termGraph b ρ v)) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (.eq a b)) ↔ D T Γ (.eq u v) :=
  ⟨fun d=>eqElim a b ρ u v d da db,fun d=>eqIntro a b ρ u v da db d⟩

private theorem litNe (m n : Nat) (hne : m≠n) :
    D T Γ (.neg (.eq (.num m) (.num n))) := by
  induction m generalizing n with
  | zero=>
    cases n with
    | zero=>exact False.elim (hne rfl)
    | succ n=>
      have imp : D T Γ (.imp (.eq .zero (.num (n+1))) (.eq (.num (n+1)) .zero)) := introImp (eqSymm (hyp (by simp)))
      exact (under T Γ).mp ((under T Γ).contrapos imp) (lift (.ax (.pa1 (.num n))))
  | succ m ih=>
    cases n with
    | zero=>exact lift (.ax (.pa1 (.num m)))
    | succ n=>
      have ne : m≠n:=fun e=>hne (congrArg Nat.succ e)
      have imp : D T Γ (.imp (.eq (.num (m+1)) (.num (n+1))) (.eq (.num m) (.num n))) :=
        introImp (succInject (hyp (p:=.eq (.num (m+1)) (.num (n+1))) (by simp)))
      exact (under T Γ).mp ((under T Γ).contrapos imp) (ih n ne)

private theorem tagShapeMany (tag : Nat) (a b : NTerm) (rest : List NTerm) :
    atomFormula prefixOtherPR 0 (.num tag::a::b::rest)=
      .or (.and (.eq (.num tag) .zero) (.eq a b))
        (.and (.neg (.eq (.num tag) .zero))
          (.or (.and (.eq (.num tag) (.num 13)) (.lt a b))
            (.and (.neg (.eq (.num tag) (.num 13)))
              (plug (inputTerms (.num tag::a::b::rest)) (oddify (tagGraphTemplate prefixOtherPR rest.length)))))) := by
  simp [atomFormula,template,extendedTemplate,oddify,renameForm,renameTerm,termPlug,plug,Form.or,Form.and,inputTerms]
  rfl

private theorem tagSelect (tag : Nat) (a b : NTerm) (rest : List NTerm) (h0 : tag≠0) (h13 : tag≠13) :
    D T Γ (atomFormula prefixOtherPR 0 (.num tag::a::b::rest)) ↔
      D T Γ (plug (inputTerms (.num tag::a::b::rest)) (oddify (tagGraphTemplate prefixOtherPR rest.length))) := by
  rw [tagShapeMany]
  let P:=plug (inputTerms (.num tag::a::b::rest)) (oddify (tagGraphTemplate prefixOtherPR rest.length))
  let A:=L2Logic.L2.Form.eq (.num tag) .zero
  let B:=L2Logic.L2.Form.eq (.num tag) (.num 13)
  let H:=under T Γ
  have na : D T Γ (.neg A):=litNe tag 0 h0
  have nb : D T Γ (.neg B):=litNe tag 13 h13
  constructor
  · intro d
    apply H.mp (H.or_elim ?_ ?_) d
    · apply introImp
      let Δ:=Γ++[.and A (.eq a b)]
      let K:=under T Δ
      have ha : D T Δ A:=K.mp (K.and_left _ _) (hyp (p:=.and A (.eq a b)) (by simp [Δ]))
      exact K.mp (K.mp (K.ex_falso A P) (weaken na (fun q h=>List.mem_append_left _ h))) ha
    · apply introImp
      let Δ:=Γ++[.and (.neg A) (.or (.and B (.lt a b)) (.and (.neg B) P))]
      let K:=under T Δ
      have h : D T Δ (.or (.and B (.lt a b)) (.and (.neg B) P)):=K.mp (K.and_right _ _) (hyp (p:=.and (.neg A) (.or (.and B (.lt a b)) (.and (.neg B) P))) (by simp [Δ]))
      apply K.mp (K.or_elim ?_ (K.and_right _ _)) h
      apply introImp
      let Φ:=Δ++[.and B (.lt a b)]
      let J:=under T Φ
      have hb : D T Φ B:=J.mp (J.and_left _ _) (hyp (p:=.and B (.lt a b)) (by simp [Φ]))
      exact J.mp (J.mp (J.ex_falso B P) (weaken nb (fun q h=>List.mem_append_left _ (List.mem_append_left _ h)))) hb
  · intro d
    exact H.or_inr (H.and_intro na (H.or_inr (H.and_intro nb d)))

private theorem tagReadbackMany (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (tag : Nat) (a b : Argument) (rest : List Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (tagFm tag ((a::b::rest).map (argTm σ)))) ↔
      D T Γ (plug (inputTerms (.num tag::atArg a e::atArg b e::rest.map (fun a=>atArg a e)))
        (oddify (tagGraphTemplate prefixOtherPR rest.length))) := by
  let l:=a::b::rest
  let A:=Argument.lit tag::l
  let n:=rest.length+3
  let args : Fin n→Tm:=fun i=>argTm σ (A[i.val]?.getD (.lit 0))
  let ts : Fin n→NTerm:=fun i=>atArg (A[i.val]?.getD (.lit 0)) e
  let js : List (Fin n):=(List.finRange (rest.length+2)).map Fin.succ
  have head : ts 0=.num tag:=rfl
  have ds : ∀ i,D T Γ (termGraph (args i) ρ (ts i)) := fun i=>argGraph e ρ σ vals _
  have el : js.map args=l.map (argTm σ) := by
    unfold js
    rw [List.map_map,List.finRange,List.map_ofFn]
    change List.ofFn (fun i : Fin l.length=>argTm σ (l[i.val]?.getD (.lit 0)))=l.map (argTm σ)
    change List.ofFn ((argTm σ) ∘ (fun i : Fin l.length=>l[i.val]?.getD (.lit 0)))=l.map (argTm σ)
    rw [← List.map_ofFn]
    congr 1
    have h : (fun i : Fin l.length=>l[i.val]?.getD (.lit 0))=(fun i : Fin l.length=>l[i.val]) := by
      funext i
      simp
    rw [h,List.ofFn_getElem]
  have eq := tagGraphReadback (T:=T) (Γ:=Γ) 0 js tag args ρ ts head ds
  rw [el] at eq
  let L:=A.map (fun a=>atArg a e)
  have goodL : good L:=by
    intro t ht
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ht
    exact atArgGood e ge a
  have d := atomGraph (T:=T) (Γ:=Γ) (two (extendedCheckPR prefixOtherPR) (.proj 0) (packArgs js))
    (fun i=>i.val) L goodL
  have ets : (fun i : Fin n=>L[i.val]?.getD .zero)=ts:=by
    funext i
    have hi : i.val<A.length:=i.isLt
    simp [L,ts,List.getElem?_map,List.getElem?_eq_getElem hi]
  rw [ets] at d
  exact eq.trans d.symm

private theorem tag13Args (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a b : Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (tagFm 13 [argTm σ a,argTm σ b])) ↔
      D T Γ (.lt (atArg a e) (atArg b e)) := by
  let e' := [atArg a e,atArg b e]
  let ν : Nat→NTerm:=fun i=>atArg (.var i) e'
  have ge' : good e':=by
    intro t ht
    simp [e'] at ht
    rcases ht with rfl|rfl <;> exact atArgGood e ge _
  have v' (i : Nat) : D T Γ (termGraph (.var i) ν (atArg (.var i) e')) :=
    (termVar i ν _ Γ).mpr (eqRefl _)
  have l := tagReadbackMany (T:=T) (Γ:=Γ) e ρ σ 13 a b [] ge vals
  have r := tagReadbackMany (T:=T) (Γ:=Γ) e' ν Tm.var 13 (.var 0) (.var 1) [] ge' v'
  exact l.trans (r.symm.trans (tag13VarsGraph ν))

private theorem directLegal (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a : Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 0 [a])) ↔
      D T Γ (atomFormula prefixOtherPR 0 [atArg a e]) := by
  let ts : List NTerm:=[atArg a e]
  have gt : good ts:=by intro t h; simp [ts] at h; subst t; exact atArgGood e ge a
  have d:=atomGraph (T:=T) (Γ:=Γ) Buchholz.legalPR (fun _=>0) ts gt
  have q:=translateOpEqValues Buchholz.legalPR (push (argTm σ a) Fin.elim0) Tm.zero.succ ρ
    (push (atArg a e) Fin.elim0) (.num 1)
    (fun i=>Fin.cases (argGraph e ρ σ vals a) (fun j=>Fin.elim0 j) i) (litTmGraph ρ 1)
  have eq : (fun _ : Fin 1=>atArg a e)=push (atArg a e) Fin.elim0:=by funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  change _ ↔ _
  change D T Γ (plug (inputTerms ts) (oddify (graph Buchholz.legalPR (fun _=>.var 0) (.num 1)))) ↔
    D T Γ (graph Buchholz.legalPR (fun _=>atArg a e) (.num 1)) at d
  rw [eq] at d
  exact q.trans d.symm

private theorem directSucc (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a b : Argument)
    (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 0 [a,b])) ↔ D T Γ (atomFormula prefixOtherPR 0 [atArg a e,atArg b e]) := by
  change _ ↔ D T Γ (.eq (.succ (atArg a e)) (atArg b e))
  exact argumentEq ρ (argTm σ a).succ (argTm σ b) (.succ (atArg a e)) (atArg b e)
    (termSuccGraph ρ _ _ (argGraph e ρ σ vals a)) (argGraph e ρ σ vals b)

private theorem directOPR (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a b : Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 1 [a,b])) ↔
      D T Γ (atomFormula prefixOtherPR 1 [atArg a e,atArg b e]) := by
  let ts : List NTerm:=[atArg a e,atArg b e]
  have gt : good ts:=by
    intro t ht; simp [ts] at ht; rcases ht with rfl|rfl <;> exact atArgGood e ge _
  have d:=atomGraph (T:=T) (Γ:=Γ) Buchholz.OPR (fun i=>i.val) ts gt
  have q:=translateOpEqValues Buchholz.OPR (push (argTm σ a) (push (argTm σ b) Fin.elim0)) Tm.zero.succ ρ
    (push (atArg a e) (push (atArg b e) Fin.elim0)) (.num 1)
    (fun i=>Fin.cases (argGraph e ρ σ vals a) (fun j=>Fin.cases (argGraph e ρ σ vals b) (fun z=>Fin.elim0 z) j) i) (litTmGraph ρ 1)
  have eq : (fun i : Fin 2=>ts[i.val]?.getD .zero)=push (atArg a e) (push (atArg b e) Fin.elim0):=by
    funext i; refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [eq] at d
  exact q.trans d.symm

private theorem directGen (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a b c : Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 2 [a,b,c])) ↔
      D T Γ (atomFormula prefixOtherPR 2 [atArg a e,atArg b e,atArg c e]) := by
  let ts : List NTerm:=[atArg a e,atArg b e,atArg c e]
  let ids : Fin 3→Nat:=fun i=>if i.val=0 then 1 else if i.val=1 then 0 else 2
  have gt : good ts:=by
    intro t ht; simp [ts] at ht; rcases ht with rfl|rfl|rfl <;> exact atArgGood e ge _
  have d:=atomGraph (T:=T) (Γ:=Γ) Buchholz.firstGeneratorPR ids ts gt
  have q:=translateOpEqValues Buchholz.firstGeneratorPR (push (argTm σ b) (push (argTm σ a) (push (argTm σ c) Fin.elim0))) Tm.zero.succ ρ
    (push (atArg b e) (push (atArg a e) (push (atArg c e) Fin.elim0))) (.num 1)
    (fun i=>Fin.cases (argGraph e ρ σ vals b) (fun j=>Fin.cases (argGraph e ρ σ vals a) (fun z=>Fin.cases (argGraph e ρ σ vals c) (fun w=>Fin.elim0 w) z) j) i) (litTmGraph ρ 1)
  have eq : (fun i : Fin 3=>ts[ids i]?.getD .zero)=push (atArg b e) (push (atArg a e) (push (atArg c e) Fin.elim0)):=by
    funext i; refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.cases rfl (fun w=>Fin.elim0 w) z) j) i
  rw [eq] at d
  exact q.trans d.symm

private theorem directCompare (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a b : Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 3 [a,b])) ↔
      D T Γ (atomFormula prefixOtherPR 3 [atArg a e,atArg b e]) := by
  let ts : List NTerm:=[atArg a e,atArg b e]
  have gt : good ts:=by
    intro t ht; simp [ts] at ht; rcases ht with rfl|rfl <;> exact atArgGood e ge _
  have d:=atomGraph (T:=T) (Γ:=Γ) Buchholz.comparePR (fun i=>i.val) ts gt
  have q:=translateOpEqValues Buchholz.comparePR (push (argTm σ a) (push (argTm σ b) Fin.elim0)) Tm.zero.succ ρ
    (push (atArg a e) (push (atArg b e) Fin.elim0)) (.num 1)
    (fun i=>Fin.cases (argGraph e ρ σ vals a) (fun j=>Fin.cases (argGraph e ρ σ vals b) (fun z=>Fin.elim0 z) j) i) (litTmGraph ρ 1)
  have eq : (fun i : Fin 2=>ts[i.val]?.getD .zero)=push (atArg a e) (push (atArg b e) Fin.elim0):=by
    funext i; refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rw [eq] at d
  exact q.trans d.symm

private theorem matrixAtomTagNonzero (σ : Nat→Tm) (tag : Nat) (a b : Argument) (rest : List Argument) (h0 : tag≠0) :
    matrixAtom σ 0 (.lit tag::a::b::rest)=tagFm tag ((a::b::rest).map (argTm σ)) := by
  cases tag with
  | zero=>exact False.elim (h0 rfl)
  | succ tag=>cases rest <;> rfl

private theorem directTag (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (tag : Nat) (a b : Argument) (rest : List Argument)
    (h0 : tag≠0) (h13 : tag≠13) (ge : good e)
    (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 0 (.lit tag::a::b::rest))) ↔
      D T Γ (atomFormula prefixOtherPR 0 ((.lit tag::a::b::rest).map (fun a=>atArg a e))) := by
  rw [matrixAtomTagNonzero σ tag a b rest h0]
  have sel:=tagSelect (T:=T) (Γ:=Γ) tag (atArg a e) (atArg b e) (rest.map (fun a=>atArg a e)) h0 h13
  rw [List.length_map] at sel
  exact (tagReadbackMany e ρ σ tag a b rest ge vals).trans sel.symm

private theorem directTag0 (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a b : Argument)
    (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 0 [.lit 0,a,b])) ↔
      D T Γ (atomFormula prefixOtherPR 0 [.zero,atArg a e,atArg b e]) := by
  have eq := argumentEq ρ (argTm σ a) (argTm σ b) (atArg a e) (atArg b e)
    (argGraph e ρ σ vals a) (argGraph e ρ σ vals b)
  exact eq.trans ⟨fun d=>mp (eqTagBack _ _ _) d,fun d=>mp (eqTagForward _ _ _) d⟩

private theorem directTag13 (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (a b : Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 0 [.lit 13,a,b])) ↔
      D T Γ (atomFormula prefixOtherPR 0 [.num 13,atArg a e,atArg b e]) :=
  (tag13Args e ρ σ a b ge vals).trans ⟨fun d=>mp (natTagBack _ _ _) d,fun d=>mp (natTagForward _ _ _) d⟩

private theorem directTagTwo (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (tag : Nat) (a b : Argument)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ 0 [.lit tag,a,b])) ↔
      D T Γ (atomFormula prefixOtherPR 0 [.num tag,atArg a e,atArg b e]) := by
  by_cases h0 : tag=0
  · subst tag; exact directTag0 e ρ σ a b vals
  by_cases h13 : tag=13
  · subst tag; exact directTag13 e ρ σ a b ge vals
  exact directTag e ρ σ tag a b [] h0 h13 ge vals

theorem matrixAtomGraphDerives (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm)
    (ge : good e) (vals : ∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) :
    ∀ j xs,AtomShape j xs→
    (D T Γ (L2Logic.ACA0.Context.translate ρ (matrixAtom σ j xs)) ↔
      D T Γ (atomFormula prefixOtherPR j (xs.map (fun a=>atArg a e))))
  := by
  intro j xs h
  unfold AtomShape at h
  split at h
  · exact directLegal e ρ σ _ ge vals
  · exact directSucc e ρ σ _ _ vals
  · exact directTagTwo e ρ σ _ _ _ ge vals
  · exact directTag e ρ σ _ _ _ [_] h.1 h.2 ge vals
  · exact directTag e ρ σ _ _ _ [_,_] h.1 h.2 ge vals
  · exact directOPR e ρ σ _ _ ge vals
  · exact directGen e ρ σ _ _ _ ge vals
  · exact directCompare e ρ σ _ _ ge vals
  · exact False.elim h

theorem allAtomBridge : AllAtomBridge := by
  intro j xs shape T Γ e ρ σ P ge h vals
  cases h
  exact matrixAtomGraphDerives e ρ σ ge vals j xs shape

#print axioms allAtomBridge
#print axioms tagReadbackMany
#print axioms tag13Args
#print axioms directGen
#print axioms tagSelect
end ParameterFreeReaders.ObjectID.Named
