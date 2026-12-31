import OrdinalAnalysisAdaptersBuchholzPi11436.NamedProof
import L2Logic.RelationScope
import ParameterFreeReadersCoding.ExtendedArithmeticDispatch
import ParameterFreeReadersCoding.LiteralRows

/-! Concrete atom templates for the finite-ID arithmetic ABI. Internal
number binders are renamed to odd names; a single capture-avoiding
simultaneous substitution fills their numerical argument places with
even-named terms. This is syntactic, not a truth oracle. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term.vars)

def termPlug (f : Nat→NTerm) : NTerm→NTerm
  | .var v => f v
  | .zero => .zero
  | .succ t => .succ (termPlug f t)
  | .add t u => .add (termPlug f t) (termPlug f u)
  | .mul t u => .mul (termPlug f t) (termPlug f u)

def keep (f : Nat→NTerm) (x : Nat) : Nat→NTerm :=
  fun j=>if j=x then .var x else f j

def plug (f : Nat→NTerm) : F→F
  | .eq t u=>.eq (termPlug f t) (termPlug f u)
  | .lt t u=>.lt (termPlug f t) (termPlug f u)
  | .mem t X=>.mem (termPlug f t) X
  | .imp p q=>.imp (plug f p) (plug f q)
  | .neg p=>.neg (plug f p)
  | .all0 x p=>.all0 x (plug (keep f x) p)
  | .all1 X p=>.all1 X (plug f p)

def renameTerm (r : Nat→Nat) (t : NTerm) : NTerm := termPlug (fun x=>.var (r x)) t

def renameForm (r : Nat→Nat) : F→F
  | .eq t u=>.eq (renameTerm r t) (renameTerm r u)
  | .lt t u=>.lt (renameTerm r t) (renameTerm r u)
  | .mem t X=>.mem (renameTerm r t) X
  | .imp p q=>.imp (renameForm r p) (renameForm r q)
  | .neg p=>.neg (renameForm r p)
  | .all0 x p=>.all0 (r x) (renameForm r p)
  | .all1 X p=>.all1 X (renameForm r p)

def oddify (p : F) : F := renameForm (fun x=>2*x+1) p

theorem boundRename (r : Nat→Nat) (p : F) :
    boundNames (renameForm r p)=(boundNames p).map r := by
  induction p <;> simp_all [renameForm,boundNames]

theorem boundPlug (f : Nat→NTerm) (p : F) :
    boundNames (plug f p)=boundNames p := by
  induction p generalizing f <;> simp_all [plug,boundNames]

private theorem termPlugFree (f : Nat→NTerm) (t : NTerm) :
    ∀ v∈(termPlug f t).vars,∃ x∈t.vars,v∈(f x).vars := by
  induction t with
  | var x => intro v hv; exact ⟨x,by simp [PALogic.Spec.PA.Term.vars],hv⟩
  | zero => simp [termPlug,PALogic.Spec.PA.Term.vars]
  | succ t ih => exact ih
  | add t u ih jh | mul t u ih jh =>
    intro v hv
    simp only [termPlug,PALogic.Spec.PA.Term.vars,List.mem_append] at hv ⊢
    rcases hv with h|h
    · obtain ⟨x,hx,hv⟩:=ih v h; exact ⟨x,.inl hx,hv⟩
    · obtain ⟨x,hx,hv⟩:=jh v h; exact ⟨x,.inr hx,hv⟩

theorem plugFree (f : Nat→NTerm) (p : F) :
    ∀ v∈(plug f p).freeNumVars,∃ x∈p.freeNumVars,v∈(f x).vars := by
  induction p generalizing f with
  | eq t u | lt t u =>
    intro v hv
    simp only [plug,Form.freeNumVars,List.mem_append] at hv ⊢
    rcases hv with h|h
    · obtain ⟨x,hx,hv⟩:=termPlugFree f t v h; exact ⟨x,.inl hx,hv⟩
    · obtain ⟨x,hx,hv⟩:=termPlugFree f u v h; exact ⟨x,.inr hx,hv⟩
  | mem t X => exact termPlugFree f t
  | imp p q ih jh =>
    intro v hv
    simp only [plug,Form.freeNumVars,List.mem_append] at hv ⊢
    rcases hv with h|h
    · obtain ⟨x,hx,hv⟩:=ih f v h; exact ⟨x,.inl hx,hv⟩
    · obtain ⟨x,hx,hv⟩:=jh f v h; exact ⟨x,.inr hx,hv⟩
  | neg p ih => exact ih f
  | all0 x p ih =>
    intro v hv
    simp only [plug,Form.freeNumVars,List.mem_filter,bne_iff_ne] at hv ⊢
    obtain ⟨y,hy,hv'⟩:=ih (keep f x) v hv.1
    by_cases h : y=x
    · simp [keep,h,PALogic.Spec.PA.Term.vars] at hv'
      exact False.elim (hv.2 hv')
    · exact ⟨y,⟨hy,h⟩,by simpa [keep,h] using hv'⟩
  | all1 X p ih => exact ih f

private theorem termPlugSub (f : Nat→NTerm) (t : NTerm) (x : Nat) (s : NTerm) :
    (termPlug f t).subst x s=termPlug (fun j=>(f j).subst x s) t := by
  induction t <;> simp_all [termPlug,PALogic.Spec.PA.Term.subst]

theorem plugSub (f : Nat→NTerm) (p : F) (x : Nat) (s : NTerm)
    (h : x∉boundNames p) :
    (plug f p).subst0 x s=plug (fun j=>(f j).subst x s) p := by
  induction p generalizing f with
  | eq t u | lt t u | mem t _ => simp [plug,Form.subst0,termPlugSub]
  | imp p q ih jh =>
    simp only [boundNames,List.mem_append,not_or] at h
    simp [plug,Form.subst0,ih f h.1,jh f h.2]
  | neg p ih => simp [plug,Form.subst0,ih f h]
  | all0 y p ih =>
    simp only [boundNames,List.mem_cons,not_or] at h
    have he : (fun j=>((keep f y) j).subst x s)=keep (fun j=>(f j).subst x s) y := by
      funext j
      by_cases e : j=y <;> simp [keep,e,PALogic.Spec.PA.Term.subst,Ne.symm h.1]
    simp [plug,Form.subst0,Ne.symm h.1,ih (keep f y) h.2,he]
  | all1 X p ih => simp [plug,Form.subst0,ih f h]

theorem plugSet (f : Nat→NTerm) (p : F) : (plug f p).freeSetVars=p.freeSetVars := by
  induction p generalizing f <;> simp_all [plug,Form.freeSetVars]

theorem renameSet (r : Nat→Nat) (p : F) : (renameForm r p).freeSetVars=p.freeSetVars := by
  induction p <;> simp_all [renameForm,Form.freeSetVars]

def inputTerms (ts : List NTerm) (k : Nat) : NTerm := ts[k/2]?.getD .zero

/-- Literal packing used by the extended arithmetic source ABI. -/
def packArgs {n : Nat} : List (Fin n) → PR n
  | [] => .zero
  | j::js => inc (pair (.proj j) (packArgs js))

def tagGraphTemplate (other : PR 2) (n : Nat) : F :=
  let f : PR (n+3) := two (extendedCheckPR other) (.proj 0)
    (packArgs ((List.finRange (n+2)).map Fin.succ))
  L2Logic.L2.ofPA (PALogic.PRRepresentation.compile f (fun j=>.var j.val) (.num 1))

def extendedTemplate (other : PR 2) (n : Nat) : F :=
  let eq0 : F := .eq (.var 0) .zero
  -- The distinguished equality branch has a direct object-language
  -- equality rather than a second graph representation of equality.
  let eq13 : F := .eq (.var 0) (.num 13)
  .or (.and eq0 (.eq (.var 1) (.var 2)))
    (.and (.neg eq0)
      (.or (.and eq13 (.lt (.var 1) (.var 2)))
        (.and (.neg eq13) (tagGraphTemplate other n))))

def template (other : PR 2) (i n : Nat) : F :=
  match i,n with
  | 0,1 => L2Logic.L2.ofPA (PALogic.PRRepresentation.compile Buchholz.legalPR
      (fun _=>.var 0) (.num 1))
  | 0,2 => .eq (.succ (.var 0)) (.var 1)
  | 0,n+3 => extendedTemplate other n
  | 1,2 => L2Logic.L2.ofPA (PALogic.PRRepresentation.compile Buchholz.OPR
      (fun j=>.var j.val) (.num 1))
  | 2,3 => L2Logic.L2.ofPA (PALogic.PRRepresentation.compile Buchholz.firstGeneratorPR
      (fun j=>.var (if j.val=0 then 1 else if j.val=1 then 0 else 2)) (.num 1))
  | 3,2 => L2Logic.L2.ofPA (PALogic.PRRepresentation.compile Buchholz.comparePR
      (fun j=>.var j.val) (.num 1))
  | i+4,1 => .mem (.var 0) (i+1)
  | _,_ => .neg (.eq .zero .zero)

def atomFormula (other : PR 2) (i : Nat) (ts : List NTerm) : F :=
  plug (inputTerms ts) (oddify (template other i ts.length))

private theorem noEvenOddify (p : F) (x : Nat) (hx : x%2=0) :
    x∉boundNames (oddify p) := by
  unfold oddify
  rw [boundRename]
  intro h
  obtain ⟨y,hy,he⟩:=List.mem_map.mp h
  omega

private theorem inputScope (ts : List NTerm) (k : Nat) :
    ∀ v∈(inputTerms ts k).vars,v∈names ts := by
  intro v hv
  unfold inputTerms at hv
  cases h:ts[k/2]? with
  | none => simp [h,PALogic.Spec.PA.Term.vars] at hv
  | some t => exact List.mem_flatMap.mpr ⟨t,List.mem_of_getElem? h,by simpa [h] using hv⟩

private theorem inputSub (ts : List NTerm) (x : Nat) (s : NTerm) :
    (fun j=>(inputTerms ts j).subst x s)=inputTerms (ts.map (fun t=>t.subst x s)) := by
  funext j
  simp only [inputTerms,List.getElem?_map]
  cases h:ts[j/2]? <;> rfl

private theorem safeNoBinders (p : F) (x : Nat) (s : NTerm)
    (h : ∀ v∈s.vars,v∉boundNames p) : SafeSubst0 x s p := by
  induction p with
  | eq | lt | mem => trivial
  | imp p q ih jh =>
    exact ⟨ih (fun v hv hP=>h v hv (List.mem_append_left _ hP)),
      jh (fun v hv hQ=>h v hv (List.mem_append_right _ hQ))⟩
  | neg p ih => exact ih h
  | all0 y p ih =>
    exact .inr ⟨fun hy=>h y hy (by simp [boundNames]),ih (fun v hv hP=>h v hv (List.mem_cons_of_mem _ hP))⟩
  | all1 X p ih => exact ih h

/-- Actual arithmetic source ABI, with hygienic number substitution
proved once for every atom. -/
def buchholzAtoms (other : PR 2) : AtomFamily where
  atom := atomFormula other
  oddBinders := by
    intro i ts v hv
    rw [atomFormula,boundPlug]
    exact noEvenOddify _ _ hv
  scope := by
    intro i ts v hv
    obtain ⟨j,_,hj⟩:=plugFree _ _ v hv
    exact inputScope ts j v hj
  safe := by
    intro i ts x s hx hs ht
    apply safeNoBinders
    intro v hv
    rw [atomFormula,boundPlug]
    exact noEvenOddify _ _ (hs v hv)
  subst := by
    intro i ts x s hx hs ht
    unfold atomFormula
    rw [List.length_map,plugSub _ _ _ _ (noEvenOddify _ _ hx),inputSub]

private theorem renameArith (r : Nat→Nat) (p : F) : IsArith p→IsArith (renameForm r p) := by
  induction p <;> simp_all [renameForm,IsArith]

private theorem plugArith (f : Nat→NTerm) (p : F) : IsArith p→IsArith (plug f p) := by
  induction p generalizing f <;> simp_all [plug,IsArith]

attribute [local irreducible] PALogic.PRRepresentation.compile extendedTemplate
theorem templateArith (other : PR 2) (i n : Nat) : IsArith (template other i n) := by
  unfold template
  split <;> first | apply L2Logic.CodedOmega.Arithmetic.ofPA_arith | skip
  all_goals try trivial
  unfold extendedTemplate
  simp only [Form.or,Form.and,IsArith]
  exact ⟨⟨trivial,trivial⟩,trivial,⟨trivial,trivial⟩,trivial,L2Logic.CodedOmega.Arithmetic.ofPA_arith _⟩

theorem atomArith (other : PR 2) (i : Nat) (ts : List NTerm) :
    IsArith (atomFormula other i ts) :=
  plugArith _ _ (renameArith _ _ (templateArith other i ts.length))

theorem Tr.arith {other : PR 2} {e p P} (h : Tr (buchholzAtoms other) e p P) : IsArith P := by
  induction h with
  | atom => exact atomArith _ _ _
  | bot => trivial
  | imp h k ih jh => exact ⟨ih,jh⟩
  | all h k l ih => exact ih

/-- Any set parameter used in a concrete atom is a positive row name. -/
theorem atomSetName (other : PR 2) (i : Nat) (ts : List NTerm) (X : Nat)
    (h : X∈(atomFormula other i ts).freeSetVars) : ∃ j,i=j+4 ∧ X=j+1 := by
  unfold atomFormula at h
  rw [plugSet,oddify,renameSet] at h
  unfold template at h
  split at h <;> try simp [L2Logic.ofPA_freeSetVars_nil,Form.freeSetVars] at h
  · unfold extendedTemplate at h
    simp [tagGraphTemplate,Form.or,Form.and,Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil] at h
  · exact ⟨_,rfl,h⟩

theorem Tr.setNonzero {other : PR 2} {e p P} (h : Tr (buchholzAtoms other) e p P) :
    0∉P.freeSetVars := by
  induction h with
  | atom =>
    intro hm
    obtain ⟨j,_,he⟩:=atomSetName _ _ _ 0 hm
    omega
  | bot => simp [Form.freeSetVars]
  | imp h k ih jh => simp [Form.freeSetVars,ih,jh]
  | all h k l ih => exact ih

theorem Tr.setBound {other : PR 2} {e p P} (h : Tr (buchholzAtoms other) e p P)
    (n : Nat) (ha : AvoidFrom n p) :
    ∀ X∈P.freeSetVars,X≤n := by
  induction h with
  | atom =>
    intro X hX
    obtain ⟨j,hi,hj⟩:=atomSetName _ _ _ X hX
    change _ < rowSymbol n at ha
    unfold rowSymbol at ha
    omega
  | bot => simp [Form.freeSetVars]
  | imp h k ih jh =>
    intro X hX
    rcases List.mem_append.mp hX with hX|hX
    · exact ih ha.1 X hX
    · exact jh ha.2 X hX
  | all h k l ih => exact ih ha

theorem rowAtomExact (other : PR 2) (i : Nat) (e : E) (a : Argument) :
    Tr (buchholzAtoms other) e (rowAtom i a) (.mem (atArg a e) (i+1)) := by
  exact Tr.atom

def tagGraph (other : PR 2) (tag : Nat) (t u : NTerm) : F :=
  plug (inputTerms [.num tag,t,u]) (oddify (tagGraphTemplate other 0))

theorem tagShape (other : PR 2) (tag : Nat) (t u : NTerm) :
    atomFormula other 0 [.num tag,t,u] =
      .or (.and (.eq (.num tag) .zero) (.eq t u))
        (.and (.neg (.eq (.num tag) .zero))
          (.or (.and (.eq (.num tag) (.num 13)) (.lt t u))
            (.and (.neg (.eq (.num tag) (.num 13))) (tagGraph other tag t u)))) := by
  simp [atomFormula,template,extendedTemplate,oddify,renameForm,renameTerm,termPlug,plug,Form.or,Form.and,inputTerms,tagGraph]
  rfl

theorem eqAtomTr (other : PR 2) (e : E) (a b : Argument) :
    Tr (buchholzAtoms other) e (eqGraph 0 0 a b)
      (atomFormula other 0 [.zero,atArg a e,atArg b e]) := by
  exact .atom

#print axioms tagShape
#print axioms Tr.arith
#print axioms Tr.setBound
#print axioms Tr.setNonzero
#print axioms rowAtomExact
#print axioms buchholzAtoms
end ParameterFreeReaders.ObjectID.Named
