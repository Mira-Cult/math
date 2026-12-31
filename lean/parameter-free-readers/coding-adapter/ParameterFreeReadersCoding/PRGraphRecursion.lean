import ParameterFreeReadersCoding.PRGraphComposition

namespace ParameterFreeReaders.Buchholz.ID.PRSource
open Aperture.Bridge

def valuation (xs : List NTerm) (env : Nat → Nat) (n : Nat) : Fin n → Nat :=
  fun i=>(xs.map (NTerm.eval env))[i.val]?.getD 0

theorem valuationCons (x : NTerm) (xs : List NTerm) (env : Nat → Nat) (n : Nat) :
    valuation (x::xs) env (n+1)=cons (x.eval env) (valuation xs env n) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · rfl

theorem recEvalZero {n} (b : PR n) (s : PR (n+2)) (xs : Fin n → Nat) :
    (PR.recN b s).eval (cons 0 xs)=b.eval xs := rfl

theorem recEvalSucc {n} (b : PR n) (s : PR (n+2)) (xs : Fin n → Nat) (k : Nat) :
    (PR.recN b s).eval (cons (k+1) xs)=
      s.eval (cons ((PR.recN b s).eval (cons k xs)) (cons k xs)) := rfl

def recZeroClause {B truth n} (parity : GraphParity truth)
    (b : PR n) (s : PR (n+2)) (xs : List NTerm) (hxs : xs.length=n) (y : NTerm) :
    StandardProof B truth [graphAtom (.recN b s) (.num 0::xs) y,(graphAtom b xs y).neg] :=
  .arithmeticClause _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl <;> trivial)
    (by
      intro env
      cases h : truth (graphSymbol b) (y.eval env::xs.map (NTerm.eval env))
      · exact ⟨graphSymbol b,y::xs,false,by simp [graphAtom,Formula.neg],h⟩
      · refine ⟨graphSymbol (.recN b s),y::.num 0::xs,true,by simp [graphAtom],?_⟩
        apply (parity (.recN b s) _ _ (by simp [hxs])).mpr
        change y.eval env = (PR.recN b s).eval (valuation (.num 0::xs) env (n+1))
        rw [valuationCons,show NTerm.eval env (.num 0)=0 from rfl,recEvalZero]
        exact (parity b _ _ (by simpa using hxs)).mp h)

def recSuccClause {B truth n} (parity : GraphParity truth)
    (b : PR n) (s : PR (n+2)) (xs : List NTerm) (hxs : xs.length=n)
    (k r y : NTerm) :
    StandardProof B truth [graphAtom (.recN b s) (k.succ::xs) y,
      (graphAtom (.recN b s) (k::xs) r).neg,(graphAtom s (r::k::xs) y).neg] :=
  .arithmeticClause _ (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl|rfl|rfl <;> trivial)
    (by
      intro env
      cases h : truth (graphSymbol (.recN b s)) (r.eval env::k.eval env::xs.map (NTerm.eval env))
      · exact ⟨graphSymbol (.recN b s),r::k::xs,false,by simp [graphAtom,Formula.neg],h⟩
      · cases hs : truth (graphSymbol s) (y.eval env::r.eval env::k.eval env::xs.map (NTerm.eval env))
        · exact ⟨graphSymbol s,y::r::k::xs,false,by simp [graphAtom,Formula.neg],hs⟩
        · refine ⟨graphSymbol (.recN b s),y::k.succ::xs,true,by simp [graphAtom],?_⟩
          apply (parity (.recN b s) _ _ (by simp [hxs])).mpr
          have hr := (parity (.recN b s) _ (k.eval env::xs.map (NTerm.eval env)) (by simp [hxs])).mp h
          have he := (parity s _ (r.eval env::k.eval env::xs.map (NTerm.eval env)) (by simp [hxs])).mp hs
          change r.eval env = (PR.recN b s).eval (valuation (k::xs) env (n+1)) at hr
          change y.eval env = s.eval (valuation (r::k::xs) env (n+2)) at he
          change y.eval env = (PR.recN b s).eval (valuation (k.succ::xs) env (n+1))
          rw [valuationCons] at hr
          rw [valuationCons,valuationCons,hr] at he
          rw [valuationCons,NTerm.succ,NTerm.eval_add,recEvalSucc]
          exact he)

/-- Induction on the graph totality formula is an actual source rule. -/
def inductionTotal {B truth} (F : Formula) (t : NTerm)
    (base : StandardProof B truth [F.at (.num 0)])
    (step : StandardProof B truth [F.neg,F.shiftParams.at (.succ (.var 0))]) :
    StandardProof B truth [F.at t] :=
  let noFailure : StandardProof B truth [F.inductionFailure.neg] :=
    by
      simpa [Formula.inductionFailure,Formula.neg,Formula.neg_neg] using
        (StandardProof.all [] (.disj F.neg (F.shiftParams.at (.succ (.var 0))))
          (StandardProof.disjunction [] F.neg (F.shiftParams.at (.succ (.var 0))) step))
  let d₁ := StandardProof.cut [F.inductionFailure,F.at t] (F.at (.num 0))
    (.weaken (fun p h=>by simp_all [List.mem_cons]) base) (.ind F t)
  StandardProof.cut [F.at t] F.inductionFailure d₁
    (.weaken (fun p h=>by simp_all [List.mem_cons]) noFailure)

def recBaseTotal {B truth n} (parity : GraphParity truth)
    (b : PR n) (s : PR (n+2)) (xs : List NTerm) (hxs : xs.length=n)
    (hb : ∀ z : List NTerm,z.length=n → StandardProof B truth [total b z]) :
    StandardProof B truth [total (.recN b s) (.num 0::xs)] :=
  let Γ := [total (.recN b s) (.num 0::xs)]
  let xs' := shiftTerms xs 1
  let C := (graphAtom b xs' (.var 0)).neg
  let q := introGraph (.recN b s) (.num 0::xs') (.var 0) [C]
    (recZeroClause parity b s xs' (by simpa [xs',shiftTerms] using hxs) (.var 0))
  bindGraphClosed b xs Γ (hb xs hxs) (q.weaken (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · apply List.mem_cons.mpr
      right
      simp [Γ,totalRename,xs',shiftTerms,NTerm.rename]
    · exact List.mem_cons.mpr (Or.inl rfl)))

def recStepTotal {B truth n} (parity : GraphParity truth)
    (b : PR n) (s : PR (n+2)) (xs : List NTerm) (hxs : xs.length=n) (k : NTerm)
    (hs : ∀ z : List NTerm,z.length=n+2 → StandardProof B truth [total s z]) :
    StandardProof B truth [(total (.recN b s) (k::xs)).neg,total (.recN b s) (k.succ::xs)] :=
  let rprog := PR.recN b s
  let Γ := [(total rprog (k::xs)).neg,total rprog (k.succ::xs)]
  let xs' := shiftTerms xs 1
  let k' := k.rename Nat.succ
  let C := (graphAtom rprog (k'::xs') (.var 0)).neg
  let Δ := C::Γ.map (Formula.rename Nat.succ)
  let args := NTerm.var 0::k'::xs'
  let xs'' := shiftTerms xs 2
  let k'' := k.rename (fun i=>i+2)
  let c := (graphAtom rprog (k''::xs'') (.var 1)).neg
  let d := (graphAtom s (.var 1::k''::xs'') (.var 0)).neg
  let q := introGraph rprog (k''.succ::xs'') (.var 0) [c,d]
    (recSuccClause parity b s xs'' (by simpa [xs'',shiftTerms] using hxs) k'' (.var 1) (.var 0))
  have hshift : shiftTerms xs' 1=xs'' := shiftTermsAdd xs 1 1
  have hk : k'.rename Nat.succ=k'' := by cases k <;> rfl
  have hargs : args.map (NTerm.rename Nat.succ)=.var 1::k''::xs'' := by
    simp only [args,List.map_cons,hk]
    change NTerm.var 1::k''::shiftTerms xs' 1=_
    rw [hshift]
  have hC : C.rename Nat.succ=c := by
    rw [Formula.neg_rename,graphRename]
    simp only [List.map_cons,hk]
    change (graphAtom rprog (k''::shiftTerms xs' 1) (.var 1)).neg=_
    rw [hshift]
  have hsucc : (k.succ.rename Nat.succ).rename Nat.succ=k''.succ := by cases k <;> rfl
  let q' := q.weaken (Δ:=(graphAtom s (args.map (NTerm.rename Nat.succ)) (.var 0)).neg ::
      Δ.map (Formula.rename Nat.succ)) (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · apply List.mem_cons.mpr
      right
      apply List.mem_map.mpr
      refine ⟨(total rprog (k.succ::xs)).rename Nat.succ,?_,?_⟩
      · simp [Δ,Γ]
      · rw [totalRename,totalRename]
        simp only [List.map_cons,hsucc]
        change total rprog (k''.succ::shiftTerms xs' 1)=_
        rw [hshift]
    · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨C,by simp [Δ],hC⟩))
    · exact List.mem_cons.mpr (Or.inl (by rw [hargs])))
  let kproof := bindGraphClosed s args Δ (hs args (by simp [args,xs',shiftTerms,hxs])) q'
  bindGraph rprog (k::xs) Γ
    ((StandardProof.identity (B:=B) (truth:=truth) (total rprog (k::xs))).weaken (by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl <;> simp [Γ]))
    kproof

def recTemplate {n} (b : PR n) (s : PR (n+2)) (xs : List NTerm) : Formula :=
  total (.recN b s) (.var 0::shiftTerms xs 1)

theorem recTemplateAt {n} (b : PR n) (s : PR (n+2)) (xs : List NTerm) (k : NTerm) :
    (recTemplate b s xs).at k=total (.recN b s) (k::xs) := by
  simp only [recTemplate,Formula.at,totalSubst,List.map_cons]
  congr 1
  change k::(shiftTerms xs 1).map (NTerm.subst (argSub k))=k::xs
  congr 1
  rw [shiftTerms,List.map_map]
  calc
    xs.map (NTerm.subst (argSub k) ∘ NTerm.rename (fun i=>i+1)) = xs.map id := by
      apply List.map_congr_left
      intro t ht
      exact NTerm.shiftAt t k
    _=xs := List.map_id _

theorem recTemplateSucc {n} (b : PR n) (s : PR (n+2)) (xs : List NTerm) :
    (recTemplate b s xs).shiftParams.at (.succ (.var 0)) =
      total (.recN b s) ((NTerm.var 0).succ::shiftTerms xs 1) := by
  simp only [recTemplate,Formula.shiftParams,Formula.at,totalRename,totalSubst,List.map_cons]
  congr 1
  change (NTerm.var 0).succ :: _ = (NTerm.var 0).succ :: _
  congr 1
  simp only [shiftTerms,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t ht
  cases t <;> rfl

def recTotal {B truth n} (parity : GraphParity truth)
    (b : PR n) (s : PR (n+2)) (xs : List NTerm) (hxs : xs.length=n+1)
    (hb : ∀ z : List NTerm,z.length=n → StandardProof B truth [total b z])
    (hs : ∀ z : List NTerm,z.length=n+2 → StandardProof B truth [total s z]) :
    StandardProof B truth [total (.recN b s) xs] :=
  match xs with
  | [] => False.elim (by simp at hxs)
  | k::xs =>
    let F := recTemplate b s xs
    have hx : xs.length=n := by simpa using hxs
    let d := inductionTotal F k
      (by change StandardProof B truth [(recTemplate b s xs).at (.num 0)]; rw [recTemplateAt]; exact recBaseTotal parity b s xs hx hb)
      (by
        change StandardProof B truth [F.neg,F.shiftParams.at (.succ (.var 0))]
        rw [show F=recTemplate b s xs from rfl,recTemplateSucc]
        exact recStepTotal parity b s (shiftTerms xs 1) (by simpa [shiftTerms] using hx) (.var 0) hs)
    by
      change StandardProof B truth [total (.recN b s) (k::xs)]
      simpa only [F,recTemplateAt] using d

/-- Actual finite ordinary derivation of totality of every literal PR graph,
uniformly in its syntax. Recursion is the numerical induction axiom, not
semantic existential truth or an imported totality assumption. -/
def prGraphTotal {B truth} (parity : GraphParity truth) {n} (p : PR n)
    (xs : List NTerm) (hxs : xs.length=n) : StandardProof B truth [total p xs] :=
  match p with
  | .zero => zeroTotal parity xs hxs
  | .succ => succTotal parity xs hxs
  | .proj i => projTotal parity i xs hxs
  | .comp f args => compTotal parity f args xs hxs
      (fun z hz=>prGraphTotal parity f z hz)
      (fun i z hz=>prGraphTotal parity (args i) z hz)
  | .recN b s => recTotal parity b s xs hxs
      (fun z hz=>prGraphTotal parity b z hz)
      (fun z hz=>prGraphTotal parity s z hz)

#print axioms recBaseTotal
#print axioms recStepTotal
#print axioms recTotal
#print axioms prGraphTotal

#print axioms recZeroClause
#print axioms recSuccClause
#print axioms inductionTotal

end ParameterFreeReaders.Buchholz.ID.PRSource
