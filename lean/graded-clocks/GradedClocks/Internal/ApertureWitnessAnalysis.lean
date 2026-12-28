import GradedClocks.Internal.ApertureReflectGuard
import GradedClocks.Internal.AperturePositiveTrack
import GradedClocks.Internal.AperturePositiveCost
import GradedClocks.Internal.ApertureWitnessScan

/-! Apply a represented-edge guard to the two actual graph
memberships delivered by a typed realizer of the WO formula. -/
namespace Aperture.Bridge.Analysis
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt stT gdT exT andT imageTy PRel Real Atom J Both Ex St Gd
  Reals ty Offers At GuardT RelT)
open Formula (Val pair)
open Z3Source
variable {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env} {u : E}
  {Γ : List Proper} {a : Proper} {i : Nat}

def failure (p : PR 2) : Fm := .ex .nat (.ex .nat (.ex .nat
  (.and (graph (.var 2) (.var 1))
    (.and (graph (.succ (.var 2)) (.var 0)) (.neg (Formula.formula p))))))

abbrev T := jt N
abbrev Result (p : PR 2) :=
  exT (exT (exT (andT T (andT T (fn (imageTy p) N)))))

theorem failsType (p : PR 2) :
    Syntax.insert T 0 0 (ty (failure p)) = Result p := by
  unfold failure Formula.formula
  simp only [ty,graph,Fm.memN,exT,andT,fn,Positive.matchesTy,Syntax.insert,Reflect.closed]
  rfl

theorem atValues (p : PR 2) (g : Stream) (i : Nat) (v : Val) (σ : Reals)
    (y : v 0 = g (i+1)) (x : v 1 = g i) :
    Positive.sem g (Counter.R p g) v σ (Formula.formula p) = At p g i := by
  have empty (w : Val) : Formula.vals w (n := 0) Fin.elim0 = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  simp only [At,Formula.formula,Positive.matchesSem,Formula.valsTerms,empty,
    Formula.num,y,x]
  rfl

def take (i : Nat) (b : E) := E.bind (.lam (.lam b)) (.call (i+1) 0)
def takeTyped (hp : Γ[i]? = some (exT a)) (hb : Check (a::N::Γ) u N) :
    Check Γ (take i u) N :=
  .bind (.lam (.lam hb)) (.call (a := fn N (fn a N)) hp rfl)

theorem takeSound {A : Nat → PRel} (hp : Ex g R A (ρ i))
    (cont : ∀ n x, A n x → Comp g R (.run u (extend x (extend (.num n) ρ)))) :
    Comp g R (.run (take i u) ρ) := by
  have typed : Positive.All g (fun n => Arr g (A n) R) (.clos (.lam u) ρ) := by
    intro n
    refine ⟨_,.beta .lam,?_⟩
    intro x hx
    obtain ⟨z,hz,ok⟩ := cont n x hx
    exact ⟨z,.beta hz,ok⟩
  obtain ⟨z,hz,ok⟩ := hp _ typed
  exact ⟨z,.bind .lam (.call hz),ok⟩

-- After 3 existential and 2 pair eliminations:
-- negated relation, right membership, right pair, left membership, ...,
-- supplied witnesses at slots 5, 7, 9, guard at 18. Reaching the guard
-- requires both callbacks. Either membership may instead return an answer.
def sync := E.bind (.lam (.bind (.lam (.bind (.call 20 11) (.call 0 3)))
  (.call 3 0))) (.call 4 0)
def consume := take 0 (take 0 (take 0 (Reflect.openBoth 0 (Reflect.openBoth 0 sync))))

def syncTyped (p : PR 2) (hn : Γ[0]? = some (fn (imageTy p) N))
    (hr : Γ[1]? = some T) (hl : Γ[3]? = some T)
    (hi : Γ[9]? = some N) (hk : Γ[18]? = some (GuardT p)) : Check Γ sync N := by
  unfold GuardT RelT Formula.formula at hk
  rw [Positive.matchesTy] at hk
  exact .bind (a := fn N N)
    (.lam (.bind (a := fn N N)
      (.lam (.bind (a := jt (imageTy p)) (.call (a := N) hk hi)
        (.call (a := fn (imageTy p) N) rfl hn)))
      (.call (a := fn N N) hr rfl))) (.call (a := fn N N) hl rfl)

def consumeTyped (p : PR 2) (hp : Γ[0]? = some (Result p))
    (hk : Γ[8]? = some (GuardT p)) : Check Γ consume N :=
  takeTyped hp (takeTyped (a := exT (andT T (andT T (fn (imageTy p) N)))) rfl
    (takeTyped (a := andT T (andT T (fn (imageTy p) N))) rfl
      (Reflect.openTyped (a := T) (b := andT T (fn (imageTy p) N)) rfl
        (Reflect.openTyped (a := T) (b := fn (imageTy p) N) rfl
          (syncTyped p rfl rfl rfl rfl hk)))))

variable (p : PR 2) (g : Stream)
abbrev bad := Counter.R p g
abbrev G := Track.relation g (bad p g)

theorem syncSound (i x y : Nat) (v : Val) (σ : Reals) (hy : v 0 = y) (hx : v 1 = x)
    (hn : Arr g (Positive.sem g (bad p g) v σ (Formula.formula p)) (bad p g) (ρ 0))
    (hr : G p g (pair (i+1) y) (ρ 1)) (hl : G p g (pair i x) (ρ 3))
    (hi : ρ 9 = .num i) (hk : Offers p g (ρ 18)) :
    Comp g (bad p g) (.run sync ρ) := by
  let next := E.bind (.lam (.bind (.call 20 11) (.call 0 3))) (.call 3 0)
  have left : Arr g (Track.DGraph g (pair i x)) (bad p g) (.clos next ρ) := by
    intro d hd
    have right : Arr g (Track.DGraph g (pair (i+1) y)) (bad p g)
        (.clos (.bind (.call 20 11) (.call 0 3)) (extend d ρ)) := by
      intro e he
      obtain ⟨k,hk',ok⟩ := hk i
      rw [atValues p g i v σ (hy.trans (Track.atPair g _ _ he))
        (hx.trans (Track.atPair g _ _ hd))] at hn
      obtain ⟨z,hz,done⟩ := ok _ hn
      rw [← hi] at hk'
      exact ⟨z,.beta (.bind (.call hk') (.call hz)),done⟩
    obtain ⟨z,hz,ok⟩ := hr _ right
    exact ⟨z,.beta (.bind .lam (.call hz)),ok⟩
  obtain ⟨z,hz,ok⟩ := hl _ left
  exact ⟨z,.bind .lam (.call hz),ok⟩

theorem consumeSound (v : Val) (σ : Reals)
    (hp : Positive.sem g (bad p g) v (Formula.push (G p g) σ) (failure p) (ρ 0))
    (hk : Offers p g (ρ 8)) :
    Comp g (bad p g) (.run consume ρ) := by
  unfold consume
  unfold failure at hp
  simp only [Positive.sem] at hp
  refine takeSound hp (fun i hi ui => ?_)
  refine takeSound ui (fun x hx ux => ?_)
  refine takeSound ux (fun y hy uy => ?_)
  refine Reflect.openSound uy (fun l u hl hu => ?_)
  refine Reflect.openSound hu (fun r w hr hn => ?_)
  exact syncSound p g i x y (Formula.push y (Formula.push x (Formula.push i v))) (Formula.push (G p g) σ)
    rfl rfl hn hr hl rfl hk

abbrev sentence := WO (Formula.formula p)
abbrev openedT := fn (stT T) (fn (gdT T) (fn Track.typ (Result p)))

def specialize (h : Γ[i]? = some (ty (sentence p))) :
    Check Γ (.ret i) (openedT p) := by
  change Γ[i]? = some (Positive.realT (fn (ty Track.pack) (ty (failure p)))) at h
  have d := Check.spec (.proper T) (by trivial : IsValue (.ret i)) (Check.ret h)
  change Check Γ (.ret i) (Syntax.insert T 0 0 (fn (stT Positive.X0)
    (fn (gdT Positive.X0) (fn (ty Track.pack) (ty (failure p)))))) at d
  simp only [Syntax.insert,failsType] at d
  exact d

-- k, closed WO realizer, oracle. Open at the actual stream graph
-- with the typed stabilizer and the two proof fields.
def body := E.bind (.ret 1)
  (.bind (.lam Stable.join) (.bind Stable.guard (.bind (.call 0 1)
    (.bind (.call 3 2) (.bind (.call 0 1) (.bind (Track.proof 8)
      (.bind (.call 1 0) consume)))))))

def bodyTyped : Check [GuardT p,ty (sentence p),Counter.Op] body N :=
  .bind (specialize p (i := 1) rfl) (.bind (.lam (Stable.joinTyped _ N))
    (.bind (Stable.guardTyped _ T) (.bind (a := gdT T) (.call (a := stT T) rfl rfl)
      (.bind (a := fn (gdT T) (fn Track.typ (Result p))) (.call (a := stT T) rfl rfl)
        (.bind (a := fn Track.typ (Result p)) (.call (a := gdT T) rfl rfl)
          (.bind (Track.checked (q := 8) rfl)
            (.bind (a := Result p) (.call (a := Track.typ) rfl rfl)
              (consumeTyped p rfl rfl))))))))

theorem bodySound (v : Val) (σ : Reals) (hk : Offers p g (ρ 0))
    (hw : Positive.sem g (bad p g) v σ (sentence p) (ρ 1)) (hq : ρ 2 = .oracle) :
    Comp g (bad p g) (.run body ρ) := by
  let A := G p g
  let env := extend (ρ 1) ρ
  obtain ⟨s,hs,st⟩ := Stable.realIntroSound (g := g) (R := bad p g) (X := A)
    (ρ := env) (child := Stable.join)
    (fun t => Stable.joinSound g (bad p g) (Track.DGraph g t) _)
  obtain ⟨c,hc,mk⟩ := Stable.guardSound g (bad p g) A (extend s env)
  obtain ⟨d,hd,gd⟩ := mk _ st
  obtain ⟨a,ha,fa⟩ := hw A _ st
  obtain ⟨b,hb,fb⟩ := fa _ gd
  let τ := extend b (extend a (extend d (extend c (extend s env))))
  obtain ⟨r,hr,rules⟩ := Track.sound g (bad p g) v σ (ρ := τ) (q := 8) hq
  obtain ⟨w,hw',good⟩ := fb _ rules
  obtain ⟨z,hz,ok⟩ := consumeSound p g (ρ := extend w (extend r τ)) v σ good hk
  exact ⟨z,.bind .ret (.bind hs (.bind hc (.bind (.call hd)
    (.bind (.call ha) (.bind (.call hb) (.bind hr (.bind (.call hw') hz))))))),ok⟩

theorem later {Γ : List Proper} {i : Nat} {a : Proper} (h : Γ[i]? = some a)
    (Δ : List Proper) : (Γ++Δ)[i]? = some a := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left lt]
  exact h

def weaken {Γ m a} : Check Γ m a → (Δ : List Proper) → Check (Γ++Δ) m a
  | .ret h, Δ => .ret (later h Δ)
  | .lam d, Δ => .lam (weaken d Δ)
  | .zero, _ => .zero
  | .succ h, Δ => .succ (later h Δ)
  | .call h k, Δ => .call (later h Δ) (later k Δ)
  | .bind l r, Δ => .bind (weaken l Δ) (weaken r Δ)
  | .recN h k q, Δ => .recN (later h Δ) (later k Δ) (later q Δ)
  | .gen (op := op) h d, Δ => .gen h (by
      rw [List.map_append]; exact weaken d (Δ.map (Pure.bump op)))
  | .spec x h d, Δ => .spec x h (weaken d Δ)

structure Witness where
  term : E
  typed : Check [] term (ty (sentence p))
  sound : ∀ g R ρ, Comp g (Positive.sem g R (fun _ => 0) (fun _ _ _ => False)
    (sentence p)) (.run term ρ)

def lower (w : Witness p) : Positive.GraphNegative p where
  term := .bind w.term (.lam body)
  typed := .bind (weaken w.typed [Counter.Op]) (.lam (bodyTyped p))
  sound g := by
    obtain ⟨t,ht,ok⟩ := w.sound g (bad p g) initial
    refine ⟨_,.bind ht .lam,?_⟩
    intro k hk
    obtain ⟨z,hz,good⟩ := bodySound p g (ρ := extend k (extend t initial))
      (fun _ => 0) (fun _ _ _ => False) hk ok rfl
    exact ⟨z,.beta hz,good⟩

abbrev Realization := (i : Input Formula.formula) → Witness i.code
def front (r : Realization) : Positive.Front := fun i => lower i.code (r i)
def stages (back : Backend) (r : Realization) : Stages Formula.formula :=
  Positive.stages back (front r)

-- The statements below require a realizer for just this p.
-- No lowering function on other checked proofs is needed.
def extracted (w : Witness p) : Source :=
  Counter.discharge p (Positive.convert p (lower p w))

theorem computes (w : Witness p) :
    ∃ i, Run g (.run (extracted p w).term initial) (.num i) ∧
      test p (g (i+1)) (g i) ≠ 1 :=
  Counter.computes p g (Positive.convert p (lower p w))

theorem bodySize : Arith.nodes body = 113 := by decide +kernel

theorem size (w : Witness p) :
    Arith.nodes (extracted p w).term =
      Arith.nodes w.term + Positive.cost p + 2*Arith.budget p + 224 := by
  rw [extracted,Positive.emitted]
  change Arith.nodes (.bind w.term (.lam body)) + _ + _ + _ = _
  rw [Arith.nodes,Arith.nodes,bodySize]
  omega

def index (w : Witness p) := witnessIndex p (extracted p w)
def typed (w : Witness p) := Pure.typedSeed (witnessTyped p (extracted p w))
theorem fits (w : Witness p) :
    (Factor.program (typed p w)).width ≤ index p w :=
  witnessFits _ _

theorem first (w : Witness p) :
    ∃ m, (∀ j, j < m → test p (g (j+1)) (g j) = 1) ∧
      test p (g (m+1)) (g m) ≠ 1 ∧
      reads (Cache.reader (test p) (extracted p w).tree []) g = m+2 :=
  Cache.firstInvalid _ _ _ (Positive.correct p (lower p w) g _ ((extracted p w).runOn g))

theorem funded (back : Backend) (w : Witness p) :
    let d := typed p w
    let ok := Width.fits (Factor.allSeals d)
    let t := Cache.reader (test p) (extracted p w).tree []
    Clean (Raw.rules (Raw.annotate (Factor.program d) ok)) start ∧
    Raw.runTree (Factor.program d) ok false = t ∧
    Tree.Below t (cap (index p w) false) := by
  let a := extracted p w
  let e : Program a.tree := ⟨a.term,a.typed,a.evaluates⟩
  have h := back.transfer (typed p w)
    (Pure.unpulsed (Pure.Online.runs (Pure.Online.library p) e.online))
  unfold typed at h
  rw [Pure.Scan.heightEq] at h
  exact h

end Aperture.Bridge.Analysis
