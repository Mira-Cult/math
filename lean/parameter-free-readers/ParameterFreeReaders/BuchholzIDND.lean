import ParameterFreeReaders.ObjectIDCompiler
import ParameterFreeReaders.BuchholzIDStandard

/-! Exact proof-data bridge from the existing de Bruijn ND formulas
to the ordinary finite one-sided ID source calculus. In particular
all source quantifier instantiations retain actual numerical terms. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND

abbrev OF := ParameterFreeReaders.ObjectID.Formula
abbrev OA := ParameterFreeReaders.ObjectID.Argument
abbrev OP := ParameterFreeReaders.ObjectID.Proof

inductive AtomKind where
  | arith (i : Nat)
  | row (i : Nat)

def atom (k : AtomKind) (xs : List NTerm) : Formula :=
  match k with
  | .arith i=>.arith i xs true
  | .row i=>.row i (xs.headD (.num 0)) true

def arg (ρ : Nat→NTerm) : OA→NTerm
  | .var i=>ρ i
  | .lit n=>.num n

def interp (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) : OF→Formula
  | .atom i xs=>atom (A i) (xs.map (arg ρ))
  | .bot=>.arith bot [] true
  | .imp p q=>.disj (interp A bot ρ p).neg (interp A bot ρ q)
  | .all p=>.all (interp A bot (subLift ρ) p)

def context (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (Γ : List OF) : Sequent :=
  Γ.map (fun p=>(interp A bot ρ p).neg)

theorem atomSub (k : AtomKind) (xs : List NTerm) (f : Nat→NTerm) :
    (atom k xs).subst f=atom k (xs.map (NTerm.subst f)) := by
  cases k <;> cases xs <;> rfl

theorem interpRename (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (r : Nat→Nat) (p : OF) :
    interp A bot ρ (p.rename r)=interp A bot (ρ ∘ r) p := by
  induction p generalizing ρ r with
  | atom i xs =>
    have h : arg ρ ∘ ParameterFreeReaders.ObjectID.Argument.rename r=arg (ρ ∘ r):=by
      funext a; cases a <;> rfl
    simp [ParameterFreeReaders.ObjectID.Formula.rename,interp,List.map_map,h]
  | bot=>rfl
  | imp p q ip iq=>simp [ParameterFreeReaders.ObjectID.Formula.rename,interp,ip,iq]
  | all p ih=>
    simp only [ParameterFreeReaders.ObjectID.Formula.rename,interp,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem interpSub (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (f : Nat→NTerm) (p : OF) :
    (interp A bot ρ p).subst f=interp A bot (fun i=>(ρ i).subst f) p := by
  induction p generalizing ρ f with
  | atom i xs=>
    have h : NTerm.subst f ∘ arg ρ=arg (fun i=>(ρ i).subst f):=by
      funext a; cases a <;> rfl
    simp [interp,atomSub,List.map_map,h]
  | bot=>rfl
  | imp p q ip iq=>simp [interp,Formula.subst,Formula.neg_subst,ip,iq]
  | all p ih=>
    simp only [interp,Formula.subst,ih]
    rw [←subLiftComp]

theorem interpSourceSub (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (f : Nat→OA) (p : OF) :
    interp A bot ρ (p.subst f)=interp A bot (fun i=>arg ρ (f i)) p := by
  induction p generalizing ρ f with
  | atom i xs=>
    have h : arg ρ ∘ ParameterFreeReaders.ObjectID.Argument.subst f=arg (fun i=>arg ρ (f i)):=by
      funext a; cases a <;> rfl
    simp [ParameterFreeReaders.ObjectID.Formula.subst,interp,List.map_map,h]
  | bot=>rfl
  | imp p q ip iq=>simp [ParameterFreeReaders.ObjectID.Formula.subst,interp,ip,iq]
  | all p ih=>
    simp only [ParameterFreeReaders.ObjectID.Formula.subst,interp,ih]
    congr 2
    funext i
    cases i with
    | zero=>rfl
    | succ i=>cases e:f i <;> simp [ParameterFreeReaders.ObjectID.liftArgSub,e,arg,subLift,ParameterFreeReaders.ObjectID.Argument.rename,NTerm.rename]

theorem interpShift (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (p : OF) :
    interp A bot (subLift ρ) p.shift=(interp A bot ρ p).rename Nat.succ := by
  rw [ParameterFreeReaders.ObjectID.Formula.shift,interpRename,Formula.rename_as_subst,interpSub]
  congr 1
theorem contextShift (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (Γ : List OF) :
    context A bot (subLift ρ) (Γ.map ParameterFreeReaders.ObjectID.Formula.shift) =
    (context A bot ρ Γ).map (Formula.rename Nat.succ) := by
  induction Γ with
  | nil=>rfl
  | cons p Γ ih=>
    simp only [List.map_cons,context,List.cons.injEq] at ih ⊢
    exact ⟨by rw [interpShift,Formula.neg_rename],ih⟩

theorem subLiftAt (ρ : Nat→NTerm) (t : NTerm) :
    (fun i=>(subLift ρ i).subst (argSub t)) =
      (fun i=>match i with | 0=>t | j+1=>ρ j) := by
  funext i
  cases i with
  | zero=>rfl
  | succ i=>cases e:ρ i <;> simp [subLift,e,NTerm.rename,NTerm.subst,argSub,NTerm.add]

theorem interpInst (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (p : OF) (v : Nat) :
    interp A bot ρ (p.inst v)=(interp A bot (subLift ρ) p).at (ρ v) := by
  rw [ParameterFreeReaders.ObjectID.Formula.inst,interpRename,Formula.at,interpSub,subLiftAt]
  congr 1
  funext i
  cases i <;> rfl

theorem interpAtNum (A : Nat→AtomKind) (bot : Nat) (ρ : Nat→NTerm) (p : OF) (n : Nat) :
    interp A bot ρ (p.atNumeral n)=(interp A bot (subLift ρ) p).at (.num n) := by
  rw [ParameterFreeReaders.ObjectID.Formula.atNumeral,interpSourceSub,Formula.at,interpSub,subLiftAt]
  congr 1
  funext i
  cases i <;> rfl

variable {B : Bank} {truth : Nat→List Nat→Bool}

def mergeDisj (Γ : Sequent) (p q : Formula)
    (d : StandardProof B truth (q::p::Γ)) : StandardProof B truth (.disj p q::Γ) :=
  let h:=StandardProof.disj (p::Γ) p q true d
  let h':StandardProof B truth (p::.disj p q::Γ):=.weaken (by
    intro a ha
    simp only [List.mem_cons] at ha ⊢
    rcases ha with e|e|e <;> simp_all) h
  let h'':=StandardProof.disj (.disj p q::Γ) p q false h'
  .weaken (by simp [Sequent.Sub]) h''

theorem insertContext {Γ : Sequent} {p q : Formula} :
    Sequent.Sub (p::Γ) (p::q::Γ) := by
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

def implicationApply (Γ : Sequent) (p q : Formula)
    (f : StandardProof B truth (.disj p.neg q::Γ))
    (a : StandardProof B truth (p::Γ)) : StandardProof B truth (q::Γ) := by
  apply StandardProof.cut (q::Γ) (.disj p.neg q)
  · exact .weaken insertContext f
  · change StandardProof B truth (.conj p.neg.neg q.neg::q::Γ)
    rw [Formula.neg_neg]
    apply StandardProof.conj
    · exact .weaken insertContext a
    · apply StandardProof.weaken _ (.identity q)
      intro x h
      simp at h
      rcases h with rfl|rfl <;> simp

def universalApply (Γ : Sequent) (p : Formula) (v : NTerm)
    (f : StandardProof B truth (.all p::Γ)) : StandardProof B truth (p.at v::Γ) := by
  apply StandardProof.cut (p.at v::Γ) (.all p)
  · exact .weaken insertContext f
  · change StandardProof B truth (.ex p.neg::p.at v::Γ)
    apply StandardProof.ex _ _ v
    rw [Formula.at,Formula.neg_subst,←Formula.at]
    apply StandardProof.weaken _ (.identity (p.at v))
    intro x h
    simp at h
    rcases h with rfl|rfl <;> simp

def translate (A : Nat→AtomKind) (bot : Nat) {Γ : List OF} {p : OF}
    (d : OP Γ p) (ρ : Nat→NTerm) : StandardProof B truth (interp A bot ρ p::context A bot ρ Γ) :=
  match d with
  | .hyp i h=>.weaken (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_of_getElem? h,rfl⟩))
      (.identity (interp A bot ρ _))
  | .impI d=>mergeDisj _ _ _ (translate A bot d ρ)
  | .impE f a=>implicationApply _ _ _ (translate A bot f ρ) (translate A bot a ρ)
  | .allI d=>.all _ _ (by
      rw [←contextShift]
      exact translate A bot d (subLift ρ))
  | .allE v d=>by
      rw [interpInst]
      exact universalApply _ _ _ (translate A bot d ρ)
  | .allENum n d=>by
      rw [interpAtNum]
      exact universalApply _ _ _ (translate A bot d ρ)
  | .shiftVars d=>by
      simp only [ParameterFreeReaders.ObjectID.Formula.shift,interpRename,context,List.map_map,Function.comp_def]
      exact translate A bot d (ρ ∘ Nat.succ)
  | .weaken h d=>.weaken (by
      intro q hq
      simp only [List.mem_cons,context] at hq ⊢
      rcases hq with rfl|hq
      · exact Or.inl rfl
      · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hq
        exact Or.inr (List.mem_map.mpr ⟨s,h s hs,rfl⟩))
      (translate A bot d ρ)

#print axioms translate
end ParameterFreeReaders.Buchholz.ID.ND
