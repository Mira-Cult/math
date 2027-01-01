import ParameterFreeReadersPhysicalRank.CPS.DispatcherAnnotatedIR
import ParameterFreeReadersPhysicalRank.DirectIR

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Pure Aperture.Pure.LazyCPS
open ParameterFreeReaders.VeblenWitness.DirectIR (pureErase)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixl:65 " @@" => IR.app
local infixl:65 " ⊙ " => T.app
local infixr:55 " ⇒ " => Form.arr

def NameRel (ns ms : List Nat) (τ : Nat→Nat) : Prop :=
  ∀ i j, findName i ns=some j → findName i ms=some (τ j)

def Below (ns : List Nat) (b : Nat) : Prop := ∀ i∈ns, i<b

theorem Below.cons {ns : List Nat} {b i : Nat} (h : Below ns b) (hi : i<b) :
    Below (i::ns) b := by intro j hj; cases List.mem_cons.mp hj with | inl e=>simpa [e] using hi | inr e=>exact h j e

theorem Below.mono {ns : List Nat} {b c : Nat} (h : Below ns b) (e : b≤c) :
    Below ns c := fun i hi=>Nat.lt_of_lt_of_le (h i hi) e

theorem NameRel.bind {ns ms : List Nat} {τ : Nat→Nat} (h : NameRel ns ms τ) (i : Nat) :
    NameRel (i::ns) (i::ms) (liftRen τ) := by
  intro j k hk
  by_cases e : j=i
  · subst j; simp [findName] at hk; subst k; simp [findName,liftRen,Aperture.Pure.extend]
  · simp only [findName,e,ite_false] at hk
    cases he:findName j ns with
    | none=>simp [he] at hk
    | some l=>simp [he] at hk; subst k; simp [findName,e,h _ _ he,liftRen,Aperture.Pure.extend]

theorem NameRel.shift {ns ms : List Nat} {τ : Nat→Nat} {b : Nat} (h : NameRel ns ms τ)
    (hm : Below ms b) : NameRel ns (b::ms) (Nat.succ∘τ) := by
  intro i j hj
  have hi:=h i j hj
  have hlt:=hm i (findNameMem hi)
  have ne : i≠b := by omega
  simp [findName,ne,hi]

theorem NameRel.id (ns : List Nat) : NameRel ns ns id := fun _ _ h=>h

theorem pureEraseRen (t : IR) {ns ms : List Nat} {τ : Nat→Nat} {u : T}
    (h : NameRel ns ms τ) (he : pureErase ns t=some u) :
    pureErase ms t=some (ren τ u) := by
  induction t generalizing ns ms τ u with
  | var i a=>
    cases e : findName i ns with
    | none=>simp [pureErase,e] at he
    | some j=>simp [pureErase,e] at he; subst u; simp [pureErase,h i j e,ren]
  | lam i a t ih=>
    cases e : pureErase (i::ns) t <;> simp [pureErase,e] at he
    subst u
    simp [pureErase,ren,ih (h.bind i) e]
  | app f x ihf ihx=>
    cases ef : pureErase ns f <;> cases ex:pureErase ns x <;> simp [pureErase,ef,ex] at he
    subst u
    simp [pureErase,ren,ihf h ef,ihx h ex]
  | gen _ t ih | spec t _ ih => exact ih h he
  | port t ih=>
    cases e:pureErase ns t <;> simp [pureErase,e] at he
    subst u; simp [pureErase,ren,ih h e]
  | endMark=>simp [pureErase] at he; subst u; rfl
  | num | draw | recur | prim => simp [pureErase] at he

theorem pureEraseShift {t : IR} {ns : List Nat} {b : Nat} {u : T}
    (h : Below ns b) (he : pureErase ns t=some u) :
    pureErase (b::ns) t=some (shift u) :=
  pureEraseRen t ((NameRel.id ns).shift h) he

/-- A source de Bruijn position is represented by the same named
variable in the target context. -/
def CPSNameRel (ns ms : List Nat) (ρ : Env) : Prop :=
  ∀ i j, findName i ns=some j → ∃ k, findName i ms=some k ∧ ρ j=.var k

theorem CPSNameRel.shift {ns ms : List Nat} {ρ : Env} {b : Nat} (h : CPSNameRel ns ms ρ)
    (hm : Below ms b) : CPSNameRel ns (b::ms) (shift∘ρ) := by
  intro i j hj
  obtain ⟨k,hk,he⟩:=h i j hj
  have hlt:=hm i (findNameMem hk)
  have ne : i≠b := by omega
  exact ⟨k+1,by simp [findName,ne,hk],by simp [he,Aperture.Pure.shift,ren]⟩

theorem CPSNameRel.bind {ns ms : List Nat} {ρ : Env} {i b : Nat}
    (h : CPSNameRel ns ms ρ) (hi : i<b) (hm : Below ms b) :
    CPSNameRel (i::ns) (b::i::ms) (Aperture.Pure.extend (.var 1) (shift2∘ρ)) := by
  intro j k hk
  have ne : i≠b := by omega
  by_cases e : j=i
  · subst j; simp [findName] at hk; subst k
    exact ⟨1,by simp [findName,ne],rfl⟩
  · simp only [findName,e,ite_false] at hk
    cases he:findName j ns with
    | none=>simp [he] at hk
    | some l=>
      simp [he] at hk; subst k
      obtain ⟨v,hv,hr⟩:=h j l he
      have hj:=hm j (findNameMem hv)
      have nb : j≠b := by omega
      exact ⟨v+2,by simp [findName,e,nb,hv],by simp [Aperture.Pure.extend,shift2,Aperture.Pure.shift,ren,hr]⟩

/-- Literal StateM equations, retaining fresh allocation. -/
theorem namedLamMRun (a : Form) (f : IR→Build IR) (b : Nat) :
    (lamM a f).run b = let (t,s):=(f (.var b a)).run (b+1); (.lam b a t,s) := rfl

theorem namedCpsLamRun (i : Nat) (a : Form) (t k : IR) (b : Nat) :
    (cps (.lam i a t) k).run b =
      let (v,s):=(cps t (.var b (V t.form⇒.out))).run (b+1)
      (k@@.lam i (V a) (.lam b (V t.form⇒.out) v),s) := rfl

theorem namedCpsGenRun (stored : Bool) (t k : IR) (b : Nat) :
    (cps (.gen stored t) k).run b =
      let (v,s):=(cps t (.var b (V t.form⇒.out))).run (b+1)
      (k@@.gen stored (.lam b (V t.form⇒.out) v),s) := rfl

local infixr:55 " ⇒ " => Form.arr
theorem namedCpsAppRun (f x k : IR) (b : Nat) :
    (cps (.app f x) k).run b =
      let h' := .lam (b+1) (V x.form) (.var b (V f.form)@@.var (b+1) (V x.form)@@k)
      let (v,s):=(cps x h').run (b+2)
      (cps f (.lam b (V f.form) v)).run s := rfl

theorem namedCpsSpecRun (t k : IR) (a : Form) (b : Nat)
    (h : ∀ i f, t≠.var i f) :
    (cps (.spec t a) k).run b =
      (cps t (.lam b (V t.form) (.spec (.var b (V t.form)) (V a)@@k))).run (b+1) := by
  cases t <;> first | rfl | exact False.elim (h _ _ rfl)

#print axioms pureEraseRen
#print axioms CPSNameRel.bind
#print axioms namedCpsAppRun
end ParameterFreeReaders.PhysicalPlacement
