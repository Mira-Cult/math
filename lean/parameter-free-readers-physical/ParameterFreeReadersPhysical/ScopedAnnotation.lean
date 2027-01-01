import ParameterFreeReadersPhysical.Compiler
import ParameterFreeReaders.ScopedLevel

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- Numeric source type becomes the distinguished stored Church fold.
Ordinary source universals remain ordinary closed interfaces. -/
def sourceForm : Ty→Form
  | .nat=>Form.numeral
  | .var i=>.slot i
  | .arr a b=>.arr (sourceForm a) (sourceForm b)
  | .all b=>.closed (sourceForm b)

theorem sourceFormLevel (a : Ty) : (sourceForm a).level=a.level := by
  induction a <;> simp_all [sourceForm,Form.level,Ty.level,Form.numeral]

theorem sourceFormFits {n : Nat} {a : Ty} (hc : a.closedAt n) (hp : a.parameterFree) :
    (sourceForm a).fits n=true := by
  induction a generalizing n with
  | nat => rfl
  | var i => simpa [sourceForm,Form.fits,Ty.closedAt] using hc
  | arr a b ia ib =>
    simp only [sourceForm,Form.fits,Bool.and_eq_true]
    exact ⟨ia hc.1 hp.1,ib hc.2 hp.2⟩
  | all b ih=>exact ih hp.1 hp.2

theorem sourceFormRaise {a : Ty} (hp : a.parameterFree) :
    sourceForm (a.rename Nat.succ)=(sourceForm a).raise := by
  induction a with
  | nat | var=>rfl
  | arr a b ia ib=>simp only [Ty.rename,sourceForm,Form.raise,ia hp.1,ib hp.2]
  | all b ih=>
    have hc : (Ty.all b).closedAt 0 := hp.1
    rw [Ty.rename_closed _ hc]
    rfl

theorem sourceFormPlug {b a : Ty} (hc : b.closedAt 1) (hp : b.parameterFree) :
    sourceForm (b.instantiate a)=Form.plug (sourceForm a) (sourceForm b) := by
  induction b with
  | nat=>rfl
  | var i=>
    have h : i=0 := by change i<1 at hc; omega
    subst i; rfl
  | arr b c ib ic=>
    change Form.arr (sourceForm (b.instantiate a)) (sourceForm (c.instantiate a)) =
      Form.arr (Form.plug (sourceForm a) (sourceForm b)) (Form.plug (sourceForm a) (sourceForm c))
    rw [ib hc.1 hp.1,ic hc.2 hp.2]
  | all b ih=>
    have h : (Ty.all b).closedAt 0 := hp.1
    unfold Ty.instantiate
    rw [Ty.subst_closed _ h]
    rfl

/-- Deterministic stack of distinct names used for the source
annotation. A lambda uses the current context depth. -/
def namesAt : Nat→List Nat
  | 0=>[]
  | n+1=>n::namesAt n

theorem nameBelow {n i : Nat} (h : i∈namesAt n) : i<n := by
  induction n with
  | zero=>contradiction
  | succ n ih=>
    cases (List.mem_cons.mp h) with
    | inl h=>omega
    | inr h=>have hm:=ih h; omega

theorem findAbsent {i : Nat} {ns : List Nat} (h : i∉ns) : findName i ns=none := by
  induction ns with
  | nil=>rfl
  | cons j js ih=>
    have hn : i≠j := by intro e; apply h; simp [e]
    simp only [findName,hn,ite_false]
    rw [ih (fun hn=>h (List.mem_cons_of_mem _ hn))]
    rfl

theorem namesAtFind {n i : Nat} (h : i<n) :
    findName (n-1-i) (namesAt n)=some i := by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    cases i with
    | zero=>simp [namesAt,findName]
    | succ i=>
      have hi : i<n := by omega
      have he : n+1-1-(i+1)=n-1-i := by omega
      rw [namesAt,he,findName]
      have hn : n-1-i≠n := by omega
      simp only [hn,ite_false,ih hi]
      rfl

def FormLocal (m n : Nat) (a : Form) : Prop := a.fits n ∧ a.level≤m

theorem sourceFormLocal {m n : Nat} {a : Ty} (h : ScopedAtLevel n m a) :
    FormLocal m n (sourceForm a) :=
  ⟨sourceFormFits h.2 h.1.1,(sourceFormLevel a).symm ▸ h.1.2⟩

/-- A literal source-stage IR certificate. Every annotated interface is
scoped at its actual type-binder age and has level at most m.
Applications, opening, recursion and primitive dispatch record
their exact local source typing equations. -/
def IR.sourceChecked (m n : Nat) (Γ : List Form) (ir : IR) : Prop :=
  FormLocal m n ir.form ∧
  match ir with
  | .var i a=>∃ j, findName i (namesAt Γ.length)=some j ∧ Γ[j]?=some a
  | .lam i a t=>i=Γ.length ∧ FormLocal m n a ∧ t.sourceChecked m n (a::Γ)
  | .app f t=>f.sourceChecked m n Γ ∧ t.sourceChecked m n Γ ∧ f.form=.arr t.form ir.form
  | .gen stored t=>stored=false ∧ t.form.fits 1 ∧ t.sourceChecked m (n+1) (Γ.map Form.raise)
  | .spec t a=>FormLocal m n a ∧ t.sourceChecked m n Γ ∧ ∃ b, t.form=.closed b
  | .num _ | .draw=>True
  | .recur c z s=>c.sourceChecked m n Γ ∧ z.sourceChecked m n Γ ∧ s.sourceChecked m n Γ ∧
      c.form=Form.numeral ∧ s.form=.arr Form.numeral (.arr z.form z.form)
  | .prim _ x y=>x.sourceChecked m n Γ ∧ y.sourceChecked m n Γ ∧ x.form=Form.numeral ∧ y.form=Form.numeral
  | .port _ | .endMark=>False

theorem sourceMapRaise {Γ : List Ty} (ctx : ∀ a∈Γ, a.parameterFree) :
    (Γ.map (Ty.rename Nat.succ)).map sourceForm = (Γ.map sourceForm).map Form.raise := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a ha
  exact sourceFormRaise (ctx a ha)

theorem annotateScoped {m n : Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : ScopedLevelTyped m n Γ t a) (ctx : ∀ a∈Γ, a.parameterFree) :
    ∃ ir : IR, ir.erase (namesAt Γ.length)=some t ∧ ir.form=sourceForm a ∧
      ir.sourceChecked m n (Γ.map sourceForm) := by
  have loc := sourceFormLocal h.atLevel
  induction h with
  | @var n Γ i a lookup hl=>
    have hi : i<Γ.length := List.getElem?_eq_some_iff.mp lookup |>.choose
    refine ⟨.var (Γ.length-1-i) (sourceForm a),by simp [IR.erase,namesAtFind hi],rfl,loc,?_⟩
    exact ⟨i,by simpa [List.length_map] using namesAtFind hi,by simp [List.getElem?_map,lookup]⟩
  | num=>exact ⟨.num _,rfl,rfl,loc,True.intro⟩
  | @lam n Γ a b t ha ht ih=>
    obtain ⟨ir,he,hf,hc⟩:=ih (by
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e=>exact e.symm ▸ ha.1.1
      | inr e=>exact ctx x e) (sourceFormLocal ht.atLevel)
    simp only [List.length_cons,namesAt] at he
    refine ⟨.lam Γ.length (sourceForm a) ir,by simp [IR.erase,he],?_,?_,?_,?_,?_⟩
    · simp [IR.form,sourceForm,hf]
    · simpa [IR.form,sourceForm,hf] using loc
    · simp
    · exact sourceFormLocal ha
    · exact hc
  | @app n Γ a b f x hF hX ihf ihx=>
    obtain ⟨ir,he,hf,hc⟩:=ihf ctx (sourceFormLocal hF.atLevel)
    obtain ⟨ix,hx,fx,cx⟩:=ihx ctx (sourceFormLocal hX.atLevel)
    refine ⟨.app ir ix,by simp [IR.erase,he,hx],?_,?_,hc,cx,?_⟩
    · simp [IR.form,hf,sourceForm]
    · simpa [IR.form,hf,sourceForm] using loc
    · simp [IR.form,hf,fx,sourceForm]
  | @gen n Γ a t hc hl ht ih=>
    obtain ⟨ir,he,hf,ck⟩:=ih
      (by intro b hb; obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hb; exact Ty.renameFree (ctx x hx) _)
      (sourceFormLocal ht.atLevel)
    simp only [List.length_map] at he
    refine ⟨.gen false ir,by simp [IR.erase,he],?_,?_,rfl,?_,?_⟩
    · simp [IR.form,hf,sourceForm]
    · simpa [IR.form,hf,sourceForm] using loc
    · rw [hf]; exact sourceFormFits hc ht.atLevel.1.1
    · rw [sourceMapRaise ctx] at ck; exact ck
  | @spec n Γ a b t ha hb ht ih=>
    obtain ⟨ir,he,hf,hc⟩:=ih ctx (sourceFormLocal ht.atLevel)
    have pf:=ht.atLevel.1.1
    have eq : (IR.spec ir (sourceForm a)).form=sourceForm (b.instantiate a) := by
      simpa [IR.form,hf,sourceForm,Form.body] using (sourceFormPlug pf.1 pf.2 (a:=a)).symm
    refine ⟨.spec ir (sourceForm a),by simp [IR.erase,he],eq,?_,sourceFormLocal ha,hc,?_⟩
    · rw [eq]; exact loc
    · exact ⟨sourceForm b,hf⟩
  | draw=>exact ⟨.draw,rfl,rfl,loc,True.intro⟩
  | @recur n Γ a c z s hn hz hs ihn ihz ihs=>
    obtain ⟨ir,he,hf,hc⟩:=ihn ctx (sourceFormLocal hn.atLevel)
    obtain ⟨iz,hz',fz,cz⟩:=ihz ctx (sourceFormLocal hz.atLevel)
    obtain ⟨is,hs',fs,cs⟩:=ihs ctx (sourceFormLocal hs.atLevel)
    refine ⟨.recur ir iz is,by simp [IR.erase,he,hz',hs'],fz,?_,hc,cz,cs,hf,?_⟩
    · simpa [IR.form,fz] using loc
    · rw [fs,fz]; rfl
  | @prim n Γ c t u ht hu ihx ihy=>
    obtain ⟨ix,hx,fx,cx⟩:=ihx ctx (sourceFormLocal ht.atLevel)
    obtain ⟨iy,hy,fy,cy⟩:=ihy ctx (sourceFormLocal hu.atLevel)
    exact ⟨.prim c ix iy,by simp [IR.erase,hx,hy],rfl,loc,cx,cy,fx,fy⟩

theorem annotateClosedNumeric {m : Nat} {t : Term} (h : LevelTyped m [] t .nat) :
    ∃ ir : IR, ir.erase []=some t ∧ ir.form=Form.numeral ∧ ir.sourceChecked m 0 [] :=
  annotateScoped h.closedScoped (by simp)

#print axioms sourceFormLevel
#print axioms sourceFormFits
#print axioms sourceFormRaise
#print axioms sourceFormPlug
#print axioms annotateScoped
#print axioms annotateClosedNumeric
end ParameterFreeReaders.PhysicalPlacement
