import ParameterFreeReaders.BuchholzIDDegreeSource

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

/-- Ordinary finite source derivations before the added J/S/E/D
constructors. R is the stored ordinary cut constructor. -/
def Proof.initial : Proof → Prop
  | .ax _ | .ind .. | .least .. => True
  | .conj _ _ x y | .R _ x y => x.initial ∧ y.initial
  | .disj _ _ _ h | .all _ h | .ex _ _ h | .closure _ _ h => h.initial
  | _ => False

theorem Proof.initialSubst (h : Proof) (f : Nat → NTerm) (hh : h.initial) :
    (h.subst f).initial := by
  induction h generalizing f with
  | ax | ind | least => trivial
  | conj A C x y ix iy | R A x y ix iy => exact ⟨ix _ hh.1,iy _ hh.2⟩
  | disj A C r h ih | all A h ih | ex A t h ih | closure i t h ih => exact ih _ hh
  | _ => cases hh

def stockWord (ν k : Nat) : Term := rawRepeat ν (D ν .zero) k

theorem stockWordAppend (ν k l : Nat) :
    rawConcat (stockWord ν k) (stockWord ν l)=stockWord ν (k+l) := by
  induction k with
  | zero => simp [stockWord,rawRepeat,rawConcat]
  | succ k ih =>
    rw [Nat.succ_add]
    change Term.cons ν (D ν .zero) (rawConcat (stockWord ν k) (stockWord ν l))=Term.cons ν (D ν .zero) (stockWord ν (k+l))
    rw [ih]

theorem stockWordNonzero {ν k : Nat} (hk : 0<k) : stockWord ν k≠.zero := by
  cases k with
  | zero => omega
  | succ k => intro h; cases h

theorem copiesPositive (n : Nat) : 0<2^n := Nat.pow_pos (by decide)

def RestrictedPath.castStart {a b c : Term} (h : a=b) (p : RestrictedPath a c) :
    RestrictedPath b c := h ▸ p

def stockDown (ν k l : Nat) (h : l≤k) : RestrictedPath (stockWord ν k) (stockWord ν l) :=
  let p := leftDelete (stockWord ν l) (stockWord ν (k-l))
  RestrictedPath.castStart (by rw [stockWordAppend]; congr 1; omega) p

def widen {H : Type} {head : H → SourceHead H} {a b : Term} {h : H}
    (p : RestrictedPath a b) (w : Majorizer H head b h) : Majorizer H head a h :=
  if hp : p.indices=[] then
    p.emptyEq hp ▸ w
  else majorizerWeaken p hp w

def stockPad {H : Type} {head : H → SourceHead H} {ν k l : Nat} {h : H}
    (hl : l≤k) (w : Majorizer H head (stockWord ν l) h) :
    Majorizer H head (stockWord ν k) h :=
  widen (stockDown ν k l hl) w

def stockToOrdinary (ν : Nat) (hν : 0<ν) (k : Nat) :
    RestrictedPath (stockWord ν (k+1)) (successorTerm (stockWord ν k)) :=
  repetitionMajorizerPath ν hν k 1

def stockOrdinary {H : Type} {head : H → SourceHead H} {ν k l : Nat}
    (hν : 0<ν) (hk : 0<k) (hl : k+1≤l)
    (h : H) (p : Nat → Option H) (he : head h=.ordinary p) (ne : ∃ n q,p n=some q)
    (children : ∀ n q,p n=some q → Majorizer H head (stockWord ν k) q) :
    Majorizer H head (stockWord ν l) h :=
  stockPad hl (widen (stockToOrdinary ν hν k)
    (majorizerBuild (.ordinary _ p he _ (stockWordNonzero hk) rfl ne children)))

theorem highLeafDefault (j : Nat) (hj : 0<j) :
    defaultStep (D (j+1) .zero)=D j .zero := by
  cases j with
  | zero => omega
  | succ j => rfl

def highTagDown (base : Nat) (hb : 0<base) :
    (n : Nat) → RestrictedPath (D (base+n) .zero) (D base .zero)
  | 0 => .same _
  | n+1 =>
    let step := defaultRestricted (t:=D (base+n+1) .zero) (by intro h; cases h)
    let path : RestrictedPath (D (base+n+1) .zero) (defaultStep (D (base+n+1) .zero)) :=
      .step step (.same _)
    (path.castEnd (highLeafDefault (base+n) (by omega))).join (highTagDown base hb n)

def stockToLeast (ν μ : Nat) (h : μ<ν) :
    RestrictedPath (stockWord ν 1) (D ν (D (μ+1) .zero)) :=
  let p := highTagDown (μ+1) (by omega) (ν-(μ+1))
  (RestrictedPath.castStart (by congr 2; omega) p).wrap ν

theorem leastDomain (ν μ : Nat) (h : μ<ν) :
    fundDomain (D ν (D (μ+1) .zero))=.high μ :=
  retainedHighDomain rfl h

theorem leastBranch (ν μ : Nat) (h : μ<ν) (u : Term) :
    fundBranch (D ν (D (μ+1) .zero)) (.high u)=D ν u := by
  rw [retainedHighBranch (a:=D (μ+1) .zero) rfl h]
  simp [D,fundBranch,FundIndex.principal]

/-- Actual leastness source raw witness. The special child is the
complementary atom axiom; the genuine child is the actual S constructor
on the supplied outer-Dμ source proof and its materialized witness. -/
def leastWitness (B : Bank) (truth : Nat → List Nat → Bool) (ν μ : Nat) (hν : 0<ν)
    (hμ : μ<ν) (F : Formula) (t : NTerm) :
    Majorizer Proof (Proof.head B truth) (stockWord ν 1) (.least μ F t) := by
  let c : ReplaceContext := ⟨μ,F,[.row μ t true]⟩
  let a := D ν (D (μ+1) .zero)
  let w : Majorizer Proof (Proof.head B truth) a (.least μ F t) :=
    majorizerBuild (.high _ μ (.ax [.row μ t false,.row μ t true])
      (RawIndex μ) c.wrap rfl (leastDomain ν μ hμ)
      (fun u hu=>by
        rw [leastBranch ν μ hμ]
        exact majorizerBuild (.axiom _ rfl (by intro h; cases h)))
      (fun u hu q hq qw=>by
        rw [leastBranch ν μ hμ]
        exact substitutionMajorizer hν (substitutionSource B truth ν) u c q
          ⟨Nat.le_of_lt hμ,hq⟩ qw))
  exact widen (stockToLeast ν μ hμ) w

def numericIndWitness (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat)
    (hν : 0<ν) (F : Formula) (t : NTerm) :
    Majorizer Proof (Proof.head B truth) (stockWord ν 1) (.ind F t) :=
  let w := inductionWitness B truth F (t.eval (fun _=>0))
  majorizerBuild (.repetition _ _ rfl _ (highToNumeral ν hν (D ν .zero) w.1)
    (highToNumeralNonempty ν hν (D ν .zero) w.1) w.2)

/-- The actual raw finite-source compiler. Its primitive fuel is a finite
stored proof depth; copy count is 2^k, uniform over every numerical
universal premise. The source is not searched for or selected by rank. -/
def initialWitness (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν) :
    (k : Nat) → (h : Proof) → h.initial → h.depth≤k → h.grade≤ν →
      Majorizer Proof (Proof.head B truth) (stockWord ν (2^k)) h
  | k,.ax Γ,_,_,_ => majorizerBuild (.axiom _ rfl (stockWordNonzero (copiesPositive k)))
  | k,.ind F t,_,_,_ =>
    stockPad (copiesPositive k) (numericIndWitness B truth ν hν F t)
  | k,.least μ F t,_,_,hg =>
    stockPad (copiesPositive k) (leastWitness B truth ν μ hν (by change μ+1≤ν at hg; omega) F t)
  | 0,.conj A C x y,_,hd,_ | 0,.R A x y,_,hd,_ =>
    False.elim (by change max x.depth y.depth+1≤0 at hd; omega)
  | 0,.disj A C r h,_,hd,_ | 0,.all A h,_,hd,_ | 0,.ex A t h,_,hd,_ | 0,.closure i t h,_,hd,_ =>
    False.elim (by change h.depth+1≤0 at hd; omega)
  | k+1,.conj A C x y,hh,hd,hg => by
    have hdx : x.depth≤k := by change max x.depth y.depth+1≤k+1 at hd; omega
    have hdy : y.depth≤k := by change max x.depth y.depth+1≤k+1 at hd; omega
    have hgx : x.grade≤ν := Nat.le_trans (Nat.le_max_left _ _) hg
    have hgy : y.grade≤ν := Nat.le_trans (Nat.le_max_right _ _) hg
    refine stockOrdinary hν (copiesPositive k) (by rw [Nat.pow_succ]; have := copiesPositive k; omega)
      _ (twoChildren x y) rfl ⟨0,x,rfl⟩ ?_
    intro n q hq
    cases n with
    | zero =>
      have e : x=q := Option.some.inj hq
      subst q; exact initialWitness B truth ν hν k x hh.1 hdx hgx
    | succ n =>
      cases n with
      | zero =>
        have e : y=q := Option.some.inj hq
        subst q; exact initialWitness B truth ν hν k y hh.2 hdy hgy
      | succ n => cases hq
  | k+1,.R C x y,hh,hd,hg => by
    have hdx : x.depth≤k := by change max x.depth y.depth+1≤k+1 at hd; omega
    have hdy : y.depth≤k := by change max x.depth y.depth+1≤k+1 at hd; omega
    have hgx : x.grade≤ν := Nat.le_trans (Nat.le_max_left _ _) hg
    have hgy : y.grade≤ν := Nat.le_trans (Nat.le_max_right _ _) hg
    let l := initialWitness B truth ν hν k x hh.1 hdx hgx
    let r := initialWitness B truth ν hν k y hh.2 hdy hgy
    cases hc : C.isArithmetic with
    | true =>
      refine stockOrdinary hν (copiesPositive k) (by rw [Nat.pow_succ]; have := copiesPositive k; omega)
        _ (twoChildren x y) (by simp [Proof.head,Proof.expose,hc,Exposure.head]) ⟨0,x,rfl⟩ ?_
      intro n q hq
      cases n with
      | zero =>
        have e : x=q := Option.some.inj hq
        subst q; exact l
      | succ n =>
        cases n with
        | zero =>
          have e : y=q := Option.some.inj hq
          subst q; exact r
        | succ n => cases hq
    | false =>
      have w := reductionMajorizer (reductionSource B truth C) _ x l _ y hc r
      have eq : rawConcat (stockWord ν (2^k)) (stockWord ν (2^k))=stockWord ν (2^(k+1)) := by
        rw [stockWordAppend,Nat.pow_succ]
        congr 1
        omega
      exact eq ▸ w
  | k+1,.disj A C r h,hh,hd,hg | k+1,.ex A t h,hh,hd,hg | k+1,.closure i t h,hh,hd,hg => by
    have hd' : h.depth≤k := by change h.depth+1≤k+1 at hd; omega
    refine stockOrdinary hν (copiesPositive k) (by rw [Nat.pow_succ]; have := copiesPositive k; omega)
      _ (oneChild h) rfl ⟨0,h,rfl⟩ ?_
    intro n q hq
    cases n with
    | zero =>
      have e : h=q := Option.some.inj hq
      subst q; exact initialWitness B truth ν hν k h hh hd' hg
    | succ n => cases hq
  | k+1,.all A h,hh,hd,hg => by
    have hd' : h.depth≤k := by change h.depth+1≤k+1 at hd; omega
    refine stockOrdinary hν (copiesPositive k) (by rw [Nat.pow_succ]; have := copiesPositive k; omega)
      _ (fun n=>some (h.subst (argSub (.num n)))) rfl ⟨0,_,rfl⟩ ?_
    intro n q hq
    have e : h.subst (argSub (.num n))=q := Option.some.inj hq
    subst q
    exact initialWitness B truth ν hν k _ (Proof.initialSubst _ _ hh)
      (by rw [Proof.depthSubst]; exact hd') (by rw [Proof.gradeSubst]; exact hg)
  | _,.J ..,hh,_,_ | _,.S ..,hh,_,_ | _,.E ..,hh,_,_ | _,.D ..,hh,_,_ => False.elim hh
termination_by k _ _ _ _ => k

#print axioms initialWitness

end ParameterFreeReaders.Buchholz.ID
