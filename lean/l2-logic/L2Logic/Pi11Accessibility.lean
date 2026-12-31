import L2Logic.Pi11CA0
import L2Logic.ACA0Context

/-! Literal positive accessibility row in Π¹₁-CA₀. The least closed set
is formed by one Π¹₁ comprehension instance; the closure and leastness
laws are derived in the actual Hilbert calculus, not axiomatized. -/
set_option autoImplicit false
namespace L2Logic.Pi11CA0.Accessibility
open L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.Context
open LogicCommon.Hilbert

abbrev T := Pi11CA0.Extra

/-- M has the distinguished number variable x, L has predecessor y
and target x; the set names W,X are reserved for the accessibility
row and a quantified candidate. Other parameters are allowed. -/
structure Data where
  x : Nat
  y : Nat
  numDistinct : x ≠ y
  W : Nat
  X : Nat
  distinct : W ≠ X
  M : Form
  L : Form
  arithM : IsArith M
  arithL : IsArith L
  safeY : SafeSubst0 x (.var y) M
  freshY : y∉M.freeNumVars
  freshW_M : W∉M.freeSetVars
  freshW_L : W∉L.freeSetVars
  freshX_M : X∉M.freeSetVars
  freshX_L : X∉L.freeSetVars

def my (d : Data) : Form := d.M.subst0 d.x (.var d.y)

def mem (x X : Nat) : Form := .mem (.var x) X

def pred (d : Data) (X : Nat) : Form :=
  .all0 d.y (.imp d.L (.imp (my d) (mem d.y X)))

def prog (d : Data) (X : Nat) : Form :=
  .all0 d.x (.imp d.M (.imp (pred d X) (mem d.x X)))

def psi (d : Data) : Form := .all1 d.X (.imp (prog d d.X) (mem d.x d.X))

def definition (d : Data) : Form :=
  .all0 d.x (.iff (mem d.x d.W) (psi d))

def least (d : Data) : Form :=
  .all1 d.X (.imp (prog d d.X) (.all0 d.x (.imp (mem d.x d.W) (mem d.x d.X))))

def rowSpec (d : Data) : Form := .and (prog d d.W) (least d)

def rowExists (d : Data) : Form := .ex1 d.W (rowSpec d)

private theorem arith_subst (p : Form) (x : Nat) (s : Term) :
    IsArith p→IsArith (p.subst0 x s) := by
  induction p <;> simp_all [Form.subst0,IsArith]
  split <;> simp_all [IsArith]

private theorem freeSets_subst (p : Form) (x : Nat) (s : Term) :
    (p.subst0 x s).freeSetVars=p.freeSetVars := by
  induction p <;> simp_all [Form.subst0,Form.freeSetVars]
  split <;> simp_all [Form.freeSetVars]

private theorem progArith (d : Data) (X : Nat) : IsArith (prog d X) := by
  simp [prog,pred,my,mem,IsArith,d.arithM,d.arithL,arith_subst _ _ _ d.arithM]

private theorem def_fresh0 (d : Data) : d.x∉(definition d).freeNumVars := by
  simp [definition,Form.freeNumVars]

private theorem def_fresh1 (d : Data) : d.y∉(definition d).freeNumVars := by
  simp [definition,psi,prog,pred,my,mem,Form.iff,Form.and,Form.freeNumVars,d.freshY,Term.vars,Ne.symm d.numDistinct]

private theorem def_fresh3 (d : Data) : d.X∉(definition d).freeSetVars := by
  simp [definition,psi,mem,Form.iff,Form.and,Form.freeSetVars,Ne.symm d.distinct]

private theorem pred_fresh1 (d : Data) (X : Nat) : d.y∉(pred d X).freeNumVars := by
  simp [pred,Form.freeNumVars]

private theorem prog_fresh0 (d : Data) (X : Nat) : d.x∉(prog d X).freeNumVars := by
  simp [prog,Form.freeNumVars]

private theorem prog_fresh1 (d : Data) (X : Nat) : d.y∉(prog d X).freeNumVars := by
  simp [prog,pred,mem,Form.freeNumVars,d.freshY,Term.vars,Ne.symm d.numDistinct]

private theorem predW_fresh3 (d : Data) : d.X∉(pred d d.W).freeSetVars := by
  simp [pred,my,mem,Form.freeSetVars,d.freshX_M,d.freshX_L,freeSets_subst,Ne.symm d.distinct]

theorem definitionDerives (d : Data) : Pi11CA0.Derives (.ex1 d.W (definition d)) := by
  let data : Pi11CA0.Data := ⟨d.x,d.W,psi d⟩
  have h : data.Valid := by
    constructor
    · exact ⟨progArith d 3,trivial⟩
    · simp [data,psi,prog,pred,my,mem,Form.freeSetVars,freeSets_subst,d.freshW_M,d.freshW_L,d.distinct]
  exact .extra ⟨data,h,rfl⟩

private theorem definition_at1 (d : Data) {Γ : List Form}
    (h : D T Γ (definition d)) :
    D T Γ (.iff (mem d.y d.W) (.all1 d.X (.imp (prog d d.X) (mem d.y d.X)))) := by
  have safe : SafeSubst0 d.x (.var d.y) (.iff (mem d.x d.W) (psi d)) := by
    simp [SafeSubst0,Form.iff,Form.and,mem,psi,prog]
  have inst := all0Elim h (.var d.y) safe
  simpa [Form.iff,Form.and,mem,psi,prog,Form.subst0,Term.subst] using inst

theorem closure (d : Data) : D T [definition d] (prog d d.W) := by
  let Γx := [definition d,d.M,pred d d.W]
  let ΓX := Γx++[prog d d.X]
  let Γy := ΓX++[d.L,my d]
  have memY : D T Γy (mem d.y d.X) := by
    have hpW : D T Γy (pred d d.W) := hyp (by simp [Γy,ΓX,Γx])
    have wY : D T Γy (mem d.y d.W) :=
      mp (mp (all0Self hpW) (hyp (by simp [Γy]))) (hyp (by simp [Γy]))
    have defY := definition_at1 d (hyp (Γ:=Γy) (T:=T) (by simp [Γy,ΓX,Γx]))
    have allX : D T Γy (.all1 d.X (.imp (prog d d.X) (mem d.y d.X))) :=
      mp ((under T Γy).iff_mp defY) wY
    exact mp (all1Self allX) (hyp (by simp [Γy,ΓX]))
  have predX : D T ΓX (pred d d.X) := by
    apply gen0 (x:=d.y) (introImp (introImp memY))
    intro f hf
    simp [ΓX,Γx] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact def_fresh1 d
    · exact d.freshY
    · exact pred_fresh1 d d.W
    · exact prog_fresh1 d d.X
  have memX : D T ΓX (mem d.x d.X) := by
    have pX : D T ΓX (prog d d.X) := hyp (by simp [ΓX])
    exact mp (mp (all0Self pX) (hyp (by simp [ΓX,Γx]))) predX
  have psiX : D T Γx (psi d) := by
    apply gen1 (X:=d.X) (introImp memX)
    intro f hf
    simp [Γx] at hf
    rcases hf with rfl|rfl|rfl
    · exact def_fresh3 d
    · exact d.freshX_M
    · exact predW_fresh3 d
  have w0 : D T Γx (mem d.x d.W) := by
    have hd : D T Γx (definition d) := hyp (by simp [Γx])
    exact mp ((under T Γx).iff_mpr (all0Self hd)) psiX
  apply gen0 (x:=d.x) (introImp (introImp w0))
  intro f hf
  simp at hf
  subst f
  exact def_fresh0 d

theorem leastness (d : Data) : D T [definition d] (least d) := by
  let ΓX := [definition d,prog d d.X]
  let Γx := ΓX++[mem d.x d.W]
  have memX : D T Γx (mem d.x d.X) := by
    have hd : D T Γx (definition d) := hyp (by simp [Γx,ΓX])
    have w0 : D T Γx (mem d.x d.W) := hyp (by simp [Γx])
    have hp : D T Γx (psi d) := mp ((under T Γx).iff_mp (all0Self hd)) w0
    exact mp (all1Self hp) (hyp (by simp [Γx,ΓX]))
  have sub : D T ΓX (.all0 d.x (.imp (mem d.x d.W) (mem d.x d.X))) := by
    apply gen0 (introImp memX)
    intro f hf
    simp [ΓX] at hf
    rcases hf with rfl|rfl
    · exact def_fresh0 d
    · exact prog_fresh0 d d.X
  apply gen1 (X:=d.X) (introImp sub)
  intro f hf
  simp at hf
  subst f
  exact def_fresh3 d

theorem rowExistsDerives (d : Data) : Pi11CA0.Derives (rowExists d) := by
  have comp : D T [] (.ex1 d.W (definition d)) := lift (definitionDerives d)
  have branch : D T [definition d] (rowSpec d) :=
    (under T [definition d]).and_intro (closure d) (leastness d)
  have result : D T [definition d] (rowExists d) := by
    apply ex1Intro (X:=d.W) (Y:=d.W) (p:=rowSpec d) (safeSetSelf d.W (rowSpec d))
    rwa [substSetSelf]
  apply ex1Elim comp (by exact result) (by simp)
  simp [Form.ex1,Form.freeSetVars]

/-- Arithmetic predicate induction follows from the literal least-set
law, using arithmetic comprehension, even when the predicate mentions W. -/
structure Predicate (d : Data) where
  Q : Form
  arith : IsArith Q
  freshY : d.y∉Q.freeNumVars
  freshX : d.X∉Q.freeSetVars
  safeY : SafeSubst0 d.x (.var d.y) Q

def qy {d : Data} (q : Predicate d) : Form := q.Q.subst0 d.x (.var d.y)
def qpred (d : Data) (q : Predicate d) : Form :=
  .all0 d.y (.imp d.L (.imp (my d) (qy q)))
def qprog (d : Data) (q : Predicate d) : Form :=
  .all0 d.x (.imp d.M (.imp (qpred d q) q.Q))
def qdef {d : Data} (q : Predicate d) : Form := .all0 d.x (.iff (mem d.x d.X) q.Q)
def qresult {d : Data} (q : Predicate d) : Form := .all0 d.x (.imp (mem d.x d.W) q.Q)

private theorem qdef_at1 {d : Data} (q : Predicate d) {Γ : List Form}
    (h : D T Γ (qdef q)) : D T Γ (.iff (mem d.y d.X) (qy q)) := by
  have safe : SafeSubst0 d.x (.var d.y) (.iff (mem d.x d.X) q.Q) := by
    simp [SafeSubst0,Form.iff,Form.and,mem,q.safeY]
  simpa [Form.iff,Form.and,mem,qy,Form.subst0,Term.subst] using all0Elim h (.var d.y) safe

theorem arithmeticLeastness (d : Data) (q : Predicate d) :
    D T [rowSpec d] (.imp (qprog d q) (qresult q)) := by
  let Γ := [rowSpec d,qprog d q]
  let Δ := Γ++[qdef q]
  let Δx := Δ++[d.M,pred d d.X]
  let Δy := Δx++[d.L,my d]
  have Qy : D T Δy (qy q) := by
    have hX : D T Δy (pred d d.X) := hyp (by simp [Δy,Δx])
    have Xy : D T Δy (mem d.y d.X) :=
      mp (mp (all0Self hX) (hyp (by simp [Δy]))) (hyp (by simp [Δy]))
    have eqY := qdef_at1 q (hyp (T:=T) (Γ:=Δy) (by simp [Δy,Δx,Δ]))
    exact mp ((under T Δy).iff_mp eqY) Xy
  have hq : D T Δx (qpred d q) := by
    apply gen0 (x:=d.y) (introImp (introImp Qy))
    intro f hf
    simp [Δx,Δ,Γ] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · simp [rowSpec,least,prog,pred,mem,Form.and,Form.freeNumVars,Term.vars,d.freshY,Ne.symm d.numDistinct]
    · simp [qprog,qpred,Form.freeNumVars,d.freshY,q.freshY]
    · simp [qdef,Form.iff,Form.and,mem,Form.freeNumVars,Term.vars,q.freshY,Ne.symm d.numDistinct]
    · exact d.freshY
    · exact pred_fresh1 d d.X
  have X0 : D T Δx (mem d.x d.X) := by
    have qpr : D T Δx (qprog d q) := hyp (by simp [Δx,Δ,Γ])
    have Q0 := mp (mp (all0Self qpr) (hyp (by simp [Δx]))) hq
    have eq0 : D T Δx (qdef q) := hyp (by simp [Δx,Δ])
    exact mp ((under T Δx).iff_mpr (all0Self eq0)) Q0
  have Xprog : D T Δ (prog d d.X) := by
    apply gen0 (x:=d.x) (introImp (introImp X0))
    intro f hf
    simp [Δ,Γ] at hf
    rcases hf with rfl|rfl|rfl
    · simp [rowSpec,least,prog,Form.and,Form.freeNumVars]
    · simp [qprog,Form.freeNumVars]
    · simp [qdef,Form.freeNumVars]
  have sub : D T Δ (.all0 d.x (.imp (mem d.x d.W) (mem d.x d.X))) := by
    have rs : D T Δ (rowSpec d) := hyp (by simp [Δ,Γ])
    have l : D T Δ (least d) := mp ((under T Δ).and_right (prog d d.W) (least d)) rs
    exact mp (all1Self l) Xprog
  let Δw := Δ++[mem d.x d.W]
  have Q0 : D T Δw q.Q := by
    have s : D T Δw (.all0 d.x (.imp (mem d.x d.W) (mem d.x d.X))) :=
      weaken sub (fun a ha=>List.mem_append_left _ ha)
    have X0 := mp (all0Self s) (hyp (by simp [Δw]))
    have eq0 : D T Δw (qdef q) := hyp (by simp [Δw,Δ])
    exact mp ((under T Δw).iff_mp (all0Self eq0)) X0
  have result : D T Δ (qresult q) := by
    apply gen0 (x:=d.x) (introImp Q0)
    intro f hf
    simp [Δ,Γ] at hf
    rcases hf with rfl|rfl|rfl
    · simp [rowSpec,least,prog,Form.and,Form.freeNumVars]
    · simp [qprog,Form.freeNumVars]
    · simp [qdef,Form.freeNumVars]
  have existsX : D T Γ (.ex1 d.X (qdef q)) :=
    lift (.ax (.arithComp d.x d.X q.Q q.arith q.freshX))
  apply introImp
  apply ex1Elim existsX (by exact result)
  · intro f hf
    simp [Γ] at hf
    rcases hf with rfl|rfl
    · simp [rowSpec,least,prog,pred,my,mem,Form.and,Form.freeSetVars,
        freeSets_subst,d.freshX_M,d.freshX_L,Ne.symm d.distinct]
    · simp [qprog,qpred,qy,my,Form.freeSetVars,freeSets_subst,
        d.freshX_M,d.freshX_L,q.freshX]
  · simp [qresult,mem,Form.freeSetVars,q.freshX,Ne.symm d.distinct]

/-- A finite ordered bank of rows may use earlier row variables as
parameters. Each row witness must be fresh in the context of earlier
rows; this is the only cross-row eigenvariable requirement. -/
def BankFresh (Γ : List Form) : List Data → Prop
  | [] => True
  | d::ds => (∀ f∈Γ,d.W∉f.freeSetVars) ∧ BankFresh (Γ++[rowSpec d]) ds

/-- Existential closure of the explicitly chosen row variables. -/
def existsBank : List Data → Form → Form
  | [], q => q
  | d::ds, q => .ex1 d.W (existsBank ds q)

/-- Existential bank introduction with a literal proof under all row
assumptions. This is finite metatheoretic iteration of comprehension,
not an object-level uniform quantification over arbitrarily many rows. -/
theorem bankDerives (Γ : List Form) (ds : List Data) (q : Form)
    (fresh : BankFresh Γ ds) (body : D T (Γ++ds.map rowSpec) q) :
    D T Γ (existsBank ds q) := by
  induction ds generalizing Γ with
  | nil => simpa [existsBank] using body
  | cons d ds ih =>
    have branch : D T (Γ++[rowSpec d]) (existsBank ds q) :=
      ih (Γ++[rowSpec d]) fresh.2 (by simpa [List.append_assoc] using body)
    have intro : D T (Γ++[rowSpec d]) (existsBank (d::ds) q) := by
      apply ex1Intro (X:=d.W) (Y:=d.W) (p:=existsBank ds q)
        (safeSetSelf d.W (existsBank ds q))
      rwa [substSetSelf]
    apply ex1Elim (lift (rowExistsDerives d)) intro fresh.1
    simp [existsBank,Form.ex1,Form.freeSetVars]

/-- Combine all row laws by conjunction, with a harmless closed final
tautology. -/
def allRows : List Data → Form
  | [] => .imp (.eq .zero .zero) (.eq .zero .zero)
  | d::ds => .and (rowSpec d) (allRows ds)

private theorem allRowsProof (Γ : List Form) (ds : List Data)
    (inc : ∀ f∈ds.map rowSpec,f∈Γ) : D T Γ (allRows ds) := by
  induction ds with
  | nil =>
    apply introImp
    exact hyp (by simp)
  | cons d ds ih =>
    exact (under T Γ).and_intro (hyp (inc _ (by simp)))
      (ih (fun f hf=>inc f (by simp [hf])))

theorem finiteBankDerives (ds : List Data) (fresh : BankFresh [] ds) :
    Pi11CA0.Derives (existsBank ds (allRows ds)) := by
  apply bankDerives [] ds _ fresh
  apply allRowsProof
  simp

/-- Discharge a proof using a finite accessibility bank when its result
does not mention any newly introduced witness. -/
theorem dischargeBank (Γ : List Form) (ds : List Data) (q : Form)
    (fresh : BankFresh Γ ds) (qFresh : ∀ d∈ds,d.W∉q.freeSetVars)
    (body : D T (Γ++ds.map rowSpec) q) : D T Γ q := by
  induction ds generalizing Γ with
  | nil => simpa using body
  | cons d ds ih =>
    have branch : D T (Γ++[rowSpec d]) q :=
      ih (Γ++[rowSpec d]) fresh.2 (fun e he=>qFresh e (by simp [he]))
        (by simpa [List.append_assoc] using body)
    exact ex1Elim (lift (rowExistsDerives d)) branch fresh.1 (qFresh d (by simp))

#print axioms dischargeBank
#print axioms finiteBankDerives
#print axioms arithmeticLeastness
#print axioms definitionDerives
#print axioms closure
#print axioms leastness
#print axioms rowExistsDerives
end L2Logic.Pi11CA0.Accessibility
