import GradedClocks.Internal.AperturePositiveBundle

/-! Supply the positive evidence for the literal impredicative graph
of primitive recursion. The accumulator has *actual* type X, not a
numeral. Its paired index is recomputed by a structural PR expression. -/
namespace Aperture.Bridge.Positive
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N Slots NatFlow Values)
open Counter (Comp Arr)
open Syntax (Proper)
variable {n m : Nat} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env}

def mul : PR 2 := .recN .zero (Code.add (.proj 0) (.proj 2))

theorem runMul (x y : Nat) : test mul x y = x*y := by
  induction x with
  | zero => rw [Nat.zero_mul]; rfl
  | succ x ih =>
    change (Code.add (.proj 0) (.proj 2) : PR 3).eval
      (cons (test mul x y) (cons x (cons y Fin.elim0))) = _
    rw [Code.runAdd,Nat.succ_mul]
    change test mul x y + y = _
    rw [ih]

def key : PR 2 :=
  let z := Code.add (PR.proj (n := 2) 0) (.proj 1)
  Code.add (Code.two mul z z) (.proj 0)

theorem runKey (i z : Nat) : test key i z = Formula.pair i z := by
  unfold test key
  rw [Code.runAdd,Code.runTwo,runMul,Code.runAdd]
  rfl

def pointer (q : PR (n+1)) := Code.two key (.proj 0) q

theorem pointerAt (q : PR (n+1)) (v : Slots (n+1)) :
    (pointer q).eval v = Formula.pair (v 0) (q.eval v) := by
  rw [pointer,Code.runTwo,runKey]
  rfl

variable {b : PR n} {f : PR (n+2)} {X : Real}
abbrev BaseRel (g : Stream) (R : PRel) (b : PR n) (xs : Slots n) (X : Real) :=
  base g X (fun z => image g R b xs z)
abbrev StepRel (g : Stream) (R : PRel) (f : PR (n+2)) (xs : Slots n) (X : Real) :=
  step g R X (fun i r z => image g R f (cons r (cons i xs)) z)
abbrev Accum (b : PR n) (f : PR (n+2)) (xs : Slots n) (X : Real) (i : Nat) :=
  X (Formula.pair i ((PR.recN b f).eval (cons i xs)))

-- Before: step, base, continuation, ... . Evaluate b, proof b, base b (proof b).
def startProof (B : Forward b) (v : Slots n) : E :=
  .bind (Arith.emit b v)
    (.bind (B.term (up 1 v)) (.bind (.call 3 1) (.call 0 1)))

def startTyped (B : Forward b) (v : Slots n) {Γ : List Proper}
    (hb : Γ[1]? = some (baseT (imageTy b))) (hv : NatFlow Γ v) :
    Check Γ (startProof B v) X0 :=
  .bind (Arith.checked b Γ v hv)
    (.bind (B.checked _ (up 1 v) (fun i => hv i))
      (.bind (a := fn (imageTy b) X0) (.call (a := N) hb rfl)
        (.call (a := imageTy b) rfl rfl)))

theorem startSound (B : Forward b) (v xs : Slots n)
    (hb : BaseRel g R b xs X (ρ 1)) (hv : Values ρ v xs) :
    Comp g (Accum b f xs X 0) (.run (startProof B v) ρ) := by
  obtain ⟨w,hw,ok⟩ :=
    B.sound g R (extend (.num (b.eval xs)) ρ) (up 1 v) xs (fun i => hv i)
  obtain ⟨u,hu,go⟩ := hb (b.eval xs)
  obtain ⟨x,hx,good⟩ := go w ok
  exact ⟨x,.bind (Arith.run g b _ _ _ hv) (.bind hw (.bind (.call hu) (.call hx))),good⟩

-- Before: previous X, index, initial X, step, base, continuation, ... .
def curr (v : Slots n) := cons 1 v
def args (v : Slots n) := cons 0 (cons 2 (up 1 v))

def stepProof (b : PR n) (F : Forward f) (v : Slots n) : E :=
  .bind (Arith.emit (.recN b f) (curr v))
    (.bind (Arith.emit f (args v))
      (.bind (F.term (up 1 (args v)))
        (.bind (.call 6 4) (.bind (.call 0 3) (.bind (.call 0 3)
          (.bind (.lam (pairBody 6 3)) (.call 1 0)))))))

def stepTyped (b : PR n) (F : Forward f) (v : Slots n) {Γ : List Proper}
    (h0 : Γ[0]? = some X0) (h1 : Γ[1]? = some N)
    (h3 : Γ[3]? = some (stepT (imageTy f))) (hv : NatFlow Γ v) :
    Check Γ (stepProof b F v) X0 := by
  have hc : NatFlow Γ (curr v) := fun i => Fin.cases h1 hv i
  have ha : NatFlow (N::Γ) (args v) := by
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases h1 hv j
  apply Check.bind (Arith.checked (.recN b f) Γ (curr v) hc)
  apply Check.bind (Arith.checked f _ (args v) ha)
  apply Check.bind (F.checked _ (up 1 (args v)) (fun i => ha i))
  let endT := fn (andT X0 (imageTy f)) X0
  exact .bind (a := fn N (fn N endT)) (.call (a := N) h3 h1)
    (.bind (a := fn N endT) (.call (a := N) rfl rfl)
      (.bind (a := endT) (.call (a := N) rfl rfl)
        (.bind (a := andT X0 (imageTy f)) (pairTyped h0 rfl)
          (.call (a := andT X0 (imageTy f)) rfl rfl))))

theorem stepSound (b : PR n) (F : Forward f) (v xs : Slots n) (i : Nat)
    (h0 : Accum b f xs X i (ρ 0)) (h1 : ρ 1 = .num i)
    (h3 : StepRel g R f xs X (ρ 3)) (hv : Values ρ v xs) :
    Comp g (Accum b f xs X (i+1)) (.run (stepProof b F v) ρ) := by
  let r := (PR.recN b f).eval (cons i xs)
  let ys := cons r (cons i xs)
  let z := f.eval ys
  have hc : Values ρ (curr v) (cons i xs) := fun j => Fin.cases h1 hv j
  have ha : Values (extend (.num r) ρ) (args v) ys := by
    intro j
    refine Fin.cases rfl (fun l => ?_) j
    exact Fin.cases h1 hv l
  obtain ⟨w,hw,ok⟩ := F.sound g R (extend (.num z) (extend (.num r) ρ))
    (up 1 (args v)) ys (fun j => ha j)
  obtain ⟨a,hu,H⟩ := h3 i
  obtain ⟨d,hd,D⟩ := H r
  obtain ⟨u,he,U⟩ := D z
  let σ := extend u (extend d (extend a (extend w
    (extend (.num z) (extend (.num r) ρ)))))
  obtain ⟨x,hx,good⟩ := U (.clos (pairBody 6 3) σ) (pairProof h0 ok)
  rw [← h1] at hu
  exact ⟨x,.bind (Arith.run g (.recN b f) _ _ _ hc)
    (.bind (Arith.run g f _ _ _ ha) (.bind hw
      (.bind (.call hu) (.bind (.call hd) (.bind (.call he)
        (.bind .lam (.call hx))))))),good⟩

theorem iterSound (b : PR n) (F : Forward f) (v xs : Slots n) (z : Data) (i : Nat)
    (hz : Accum b f xs X 0 z) (hs : StepRel g R f xs X (ρ 0))
    (hv : Values ρ v xs) :
    Comp g (Accum b f xs X i)
      (.iter z (.clos (.lam (stepProof b F (up 3 v))) (extend z ρ)) i) := by
  induction i with
  | zero => exact ⟨z,.base,hz⟩
  | succ i ih =>
    obtain ⟨prev,hp,prevOk⟩ := ih
    obtain ⟨x,hx,ok⟩ := stepSound (g := g) (R := R) (X := X)
      (ρ := extend prev (extend (.num i) (extend z ρ)))
      b F (up 3 v) xs i prevOk rfl hs (fun j => hv j)
    exact ⟨x,.step hp (.advance (.beta .lam) (.beta hx)),ok⟩

-- Before: step, base, continuation, ... . Pass the final X to k.
def goProof (B : Forward b) (F : Forward f) (v : Slots (n+1)) :=
  E.bind (startProof B (Arith.params v))
    (.bind (.lam (.lam (stepProof b F (up 3 (Arith.params v)))))
      (.bind (.recN 1 0 (v 0+2)) (.call 5 0)))

def goTyped (B : Forward b) (F : Forward f) (v : Slots (n+1)) {Γ : List Proper}
    (hs : Γ[0]? = some (stepT (imageTy f))) (hb : Γ[1]? = some (baseT (imageTy b)))
    (hk : Γ[2]? = some (fn X0 N)) (hv : NatFlow Γ v) :
    Check Γ (goProof B F v) N :=
  .bind (startTyped B (Arith.params v) hb (fun i => hv i.succ))
    (.bind (a := fn N (fn X0 X0))
      (.lam (.lam (stepTyped b F (up 3 (Arith.params v)) rfl rfl hs (fun i => hv i.succ))))
      (.bind (a := X0) (.recN rfl rfl (hv 0)) (.call (a := X0) hk rfl)))

theorem goSound (B : Forward b) (F : Forward f) (v xs : Slots (n+1))
    (hs : StepRel g R f (Arith.params xs) X (ρ 0))
    (hb : BaseRel g R b (Arith.params xs) X (ρ 1))
    (hk : Arr g (X (Formula.pair (xs 0) ((PR.recN b f).eval xs))) R (ρ 2))
    (hv : Values ρ v xs) : Comp g R (.run (goProof B F v) ρ) := by
  have hp : Values ρ (Arith.params v) (Arith.params xs) := fun i => hv i.succ
  obtain ⟨z,hz,zOk⟩ := startSound (f := f) B _ _ hb hp
  obtain ⟨x,hx,xOk⟩ := iterSound b F _ _ z (xs 0) zOk hs hp
  unfold Accum at xOk
  rw [eta] at xOk
  obtain ⟨u,hu,ok⟩ := hk x xOk
  exact ⟨u,.bind hz (.bind .lam (.bind (.recN (hv 0) hx) (.call hu))),ok⟩

-- Before: both, guard, stabilizer, ... . Apply s_X at the exact key,
-- retaining the supplied conjunction as a delayed eliminator.
def recBody (B : Forward b) (F : Forward f) (v : Slots (n+1)) :=
  E.bind (Arith.emit (pointer (.recN b f)) v)
    (.bind (.call 3 0)
      (.bind (.lam (.bind (.lam (.lam (goProof B F (up 5 v)))) (.call 4 0)))
        (.call 1 0)))

abbrev RuleT (b : PR n) (f : PR (n+2)) := andT (baseT (imageTy b)) (stepT (imageTy f))
abbrev Rules (g : Stream) (R : PRel) (b : PR n) (f : PR (n+2)) (xs : Slots n) (X : Real) :=
  Both g R (BaseRel g R b xs X) (StepRel g R f xs X)

def recTyped (B : Forward b) (F : Forward f) (v : Slots (n+1)) {Γ : List Proper}
    (hr : Γ[0]? = some (RuleT b f)) (hs : Γ[2]? = some (stT X0)) (hv : NatFlow Γ v) :
    Check Γ (recBody B F v) X0 :=
  let kT := fn (baseT (imageTy b)) (fn (stepT (imageTy f)) N)
  .bind (Arith.checked (pointer (.recN b f)) Γ v hv)
    (.bind (a := fn (jt X0) X0) (.call (a := N) hs rfl)
      (.bind (a := jt X0)
        (.lam (.bind (a := kT)
          (.lam (.lam (goTyped B F (up 5 v) rfl rfl rfl (fun i => hv i))))
          (.call (a := kT) hr rfl)))
        (.call (a := jt X0) rfl rfl)))

theorem recSound (B : Forward b) (F : Forward f) (v xs : Slots (n+1))
    (hr : Rules g R b f (Arith.params xs) X (ρ 0))
    (hs : St g R X (ρ 2)) (hv : Values ρ v xs) :
    Comp g (X (Formula.pair (xs 0) ((PR.recN b f).eval xs))) (.run (recBody B F v) ρ) := by
  let t := Formula.pair (xs 0) ((PR.recN b f).eval xs)
  have ht : Run g (.run (Arith.emit (pointer (.recN b f)) v) ρ) (.num t) := by
    unfold t
    rw [← pointerAt]
    exact Arith.run g _ _ _ _ hv
  obtain ⟨u,hu,fwd⟩ := hs t
  let bdy := goProof B F (up 5 v)
  let σ := extend u (extend (.num t) ρ)
  have hw : J g R (X t) (.clos (.bind (.lam (.lam bdy)) (.call 4 0)) σ) := by
    intro k hk
    have method : Arr g (BaseRel g R b (Arith.params xs) X)
        (Arr g (StepRel g R f (Arith.params xs) X) R) (.clos (.lam bdy) (extend k σ)) := by
      intro a ha
      refine ⟨_,.beta .lam,?_⟩
      intro d hd
      obtain ⟨x,hx,ok⟩ := goSound (g := g) (R := R) (X := X)
        (ρ := extend d (extend a (extend k σ))) B F (up 5 v) xs hd ha hk (fun i => hv i)
      exact ⟨x,.beta hx,ok⟩
    obtain ⟨x,hx,ok⟩ := hr _ method
    exact ⟨x,.beta (.bind .lam (.call hx)),ok⟩
  obtain ⟨x,hx,ok⟩ := fwd _ hw
  exact ⟨x,.bind ht (.bind (.call hu) (.bind .lam (.call hx))),ok⟩

def recursion (b : PR n) (f : PR (n+2)) (B : Forward b) (F : Forward f) :
    Forward (.recN b f) where
  term := fun v => .lam (.lam (.lam (recBody B F (up 3 v))))
  checked := by
    intro Γ v h
    rw [imageTy]
    refine .gen (by trivial) (.lam (.lam (.lam (recTyped B F (up 3 v) rfl rfl ?_))))
    intro i
    change (List.map (Pure.bump false) Γ)[v i]? = some N
    rw [List.getElem?_map,h]
    rfl
  sound := by
    intro g R ρ v xs h
    rw [image]
    refine ⟨_,.lam,?_⟩
    intro X s hs
    refine ⟨_,.beta .lam,?_⟩
    intro d _
    refine ⟨_,.beta .lam,?_⟩
    intro p hp
    obtain ⟨x,hx,ok⟩ := recSound (g := g) (R := R) (X := X)
      (ρ := extend p (extend d (extend s ρ))) B F (up 3 v) xs hp hs (fun i => h i)
    exact ⟨x,.beta hx,ok⟩

def compile : {n : Nat} → (p : PR n) → Forward p
  | _, .zero => atom .zero rfl (fun _ _ _ => rfl)
  | _, .succ => atom .succ rfl (fun _ _ _ => rfl)
  | _, .proj i => atom (.proj i) rfl (fun _ _ _ => rfl)
  | _, .comp f ps => combine f ps (compile f) (fun i => compile (ps i))
  | _, .recN b f => recursion b f (compile b) (compile f)

def checked (p : PR n) (xs : Formula.Terms n) (y : Z3Source.NumTm)
    (Γ v) (h : NatFlow Γ v) :
    Check Γ ((compile p).term v) (ty (Formula.represent p xs y)) := by
  rw [matchesTy]
  exact (compile p).checked _ _ h

theorem realize (p : PR n) (xs : Formula.Terms n) (y : Z3Source.NumTm)
    (val : Formula.Val) (σ : Reals) (v) (h : Values ρ v (Formula.vals val xs))
    (e : Formula.num val y = p.eval (Formula.vals val xs)) :
    Comp g (sem g R val σ (Formula.represent p xs y)) (.run ((compile p).term v) ρ) := by
  rw [matchesSem,e]
  exact (compile p).sound _ _ _ _ _ h

theorem edge (p : PR 2) (val : Formula.Val) (σ : Reals) (v)
    (h : Values ρ v (cons (val 0) (cons (val 1) Fin.elim0)))
    (e : test p (val 0) (val 1) = 1) :
    Comp g (sem g R val σ (Formula.formula p)) (.run ((compile p).term v) ρ) := by
  unfold Formula.formula
  have empty : Formula.vals val (n := 0) Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
  refine realize p _ _ val σ v ?_ ?_
  · rw [Formula.valsTerms,Formula.valsTerms,empty]
    exact h
  · rw [Formula.valsTerms,Formula.valsTerms,empty]
    exact e.symm

end Aperture.Bridge.Positive
