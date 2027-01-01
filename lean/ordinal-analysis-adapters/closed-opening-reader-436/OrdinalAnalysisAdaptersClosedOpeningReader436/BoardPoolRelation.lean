import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardInvoke
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderCapture
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

/-- Exact correspondence of physical pool positions to live reader
components. Dead slots consume a physical cell but no target value;
ports consume two representations of the same cell. -/
inductive PoolRel (m d : Nat) (op : ParameterFreeReaders.Op) (r : Nat) (Q : SlotBank) :
    List Entry→List Cell→List Value→Prop
 | nil : PoolRel m d op r Q [] [] []
 | dead {es xs vs} (x : Cell) : PoolRel m d op r Q es xs vs →
    PoolRel m d op r Q (.dead::es) (x::xs) vs
 | port {es xs vs x v f} :
    Related m d op .out r Q x v→Related m d op Form.request r Q x f→
    PoolRel m d op r Q es xs vs→PoolRel m d op r Q (.port::es) (x::xs) (v::f::vs)
 | val {es xs vs x v A} : Related m d op A r Q x v→
    PoolRel m d op r Q es xs vs→PoolRel m d op r Q (.val A::es) (x::xs) (v::vs)

theorem PoolRel.lengths {m d op r Q es xs vs} (h : PoolRel m d op r Q es xs vs) :
    xs.length=es.length ∧ vs.length=(poolTypes es).length := by
  induction h <;> simp_all [poolTypes,entryTypes]

def EnvPool (m d : Nat) (op : ParameterFreeReaders.Op) (q : Plan) (Q : SlotBank) (xs : List Cell) (e : List Value) : Prop :=
  ∃ vs defs,e=vs++defs ∧ PoolRel m d op q.depth Q q.pool xs vs ∧ defs.length=q.depth

def ReadQuiet {Γ Δ : List Ty} (read : Read Γ Δ) (op : ParameterFreeReaders.Op) (e vs : List Value) : Prop :=
  ∀ i A (h : Δ[i]?=some A) v,vs[i]?=some v→
    QuietPath op (.eval (read i A h).term e .done) (.ret v .done)

theorem argsReadQuiet {Γ Δ : List Ty} (read : Read Γ Δ) (op : ParameterFreeReaders.Op)
    (e vs : List Value) (h : ReadQuiet read op e vs) (hlen : vs.length=Δ.length) :
    ArgsQuiet op e (argsRead Δ read) vs := by
  induction Δ generalizing vs with
  | nil => cases vs <;> simp_all [argsRead]; exact .nil
  | cons A Δ ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      exact .cons (h 0 A rfl v rfl) (ih (fun i a he=>read (i+1) a he) vs
        (fun i A ha v hv=>h (i+1) A ha v hv) (by simpa using hlen))

theorem poolReadQuiet {Γ : List Ty} (es : List Entry) (read : Read Γ (poolTypes es))
    (op : ParameterFreeReaders.Op) (e vs : List Value)
    (h : ReadQuiet read op e vs) (hlen : vs.length=(poolTypes es).length) :
    ArgsQuiet op e (poolRead es read).args vs := by
  induction es generalizing vs with
  | nil => cases vs <;> simp_all [poolTypes,poolRead]; exact .nil
  | cons a es ih =>
    cases a with
    | dead =>
      exact ih _ vs (fun i A ha v hv=>h i A ha v hv) hlen
    | val A =>
      cases vs with
      | nil => simp [poolTypes,entryTypes] at hlen
      | cons v vs =>
        exact .cons (h 0 _ rfl v rfl) (ih _ vs
          (fun i A ha v hv=>h (i+1) A ha v hv) (by simpa [poolTypes,entryTypes] using hlen))
    | port =>
      cases vs with
      | nil => simp [poolTypes,entryTypes] at hlen
      | cons v vs =>
        cases vs with
        | nil => simp [poolTypes,entryTypes] at hlen
        | cons f vs =>
          exact .cons (h 0 _ rfl v rfl) (.cons (h 1 _ rfl f rfl) (ih _ vs
            (fun i A ha v hv=>h (i+2) A ha v hv) (by simpa [poolTypes,entryTypes] using hlen)))

theorem quietVariable {op : ParameterFreeReaders.Op} {e : List Value} {i : Nat} {v : Value}
    (h : e[i]?=some v) : QuietPath op (.eval (.var i) e .done) (.ret v .done) := by
  exact .step (by simp [head,privateNext,h]) (.refl _)

theorem canonicalPoolQuiet {q : Plan} {m d : Nat} (h : q.valid m d)
    (op : ParameterFreeReaders.Op) (vs defs : List Value) (hlen : vs.length=(poolTypes q.pool).length) :
    ArgsQuiet op (vs++defs) (canonicalPool h).args vs := by
  apply poolReadQuiet
  · intro i A hi v hv
    have hlt : i<vs.length := (List.getElem?_eq_some_iff.mp hv).choose
    change QuietPath op (.eval (.var i) (vs++defs) .done) (.ret v .done)
    exact quietVariable (by rw [List.getElem?_append_left hlt]; exact hv)
  · exact hlen

theorem poolPickSound {m d op r Q es xs vs Γ e} {p : PoolArgs Γ es}
    (hp : PoolRel m d op r Q es xs vs) (hq : ArgsQuiet op e p.args vs)
    (i : Nat) (A : Form) (h : (es[i]?).any (Entry.offers A)=true) :
    ∃ x v t,xs[i]?=some x ∧ p.pick i A=some t ∧
      QuietPath op (.eval t.term e .done) (.ret v .done) ∧ Related m d op A r Q x v := by
  induction hp generalizing i with
  | nil => simp at h
  | dead x hp ih =>
    cases p with
    | dead p =>
      cases i with
      | zero => simp [Entry.offers] at h
      | succ i =>
        obtain ⟨x,v,t,he,hp,hq,hr⟩:=ih hq i h
        exact ⟨x,v,t,he,hp,hq,hr⟩
  | @port es xs vs x v f hx hf hp ih =>
    cases p with
    | port t u p =>
      cases hq with
      | cons htv hq =>
        cases hq with
        | cons htf hq =>
          cases i with
          | zero =>
            have h : A=.out ∨ A=Form.request := by simpa [Entry.offers] using h
            rcases h with rfl|rfl
            · exact ⟨x,v,t,rfl,rfl,htv,hx⟩
            · exact ⟨x,f,u,rfl,rfl,htf,hf⟩
          | succ i =>
            obtain ⟨x,v,t,he,hp,hq,hr⟩:=ih hq i h
            exact ⟨x,v,t,he,hp,hq,hr⟩
  | @val es xs vs x v A' hv hp ih =>
    cases p with
    | val t p =>
      cases hq with
      | cons ht hq =>
        cases i with
        | zero =>
          have h : A=A' := by simpa [Entry.offers] using h
          subst A
          exact ⟨x,v,t,rfl,by simp [PoolArgs.pick,Checked.castType],ht,hv⟩
        | succ i =>
          obtain ⟨x,v,t,he,hp,hq,hr⟩:=ih hq i h
          exact ⟨x,v,t,he,hp,hq,hr⟩

#print axioms poolPickSound
end Aperture.Graded.Port.DirectReader
