import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalEquality
/-! The complete syntax-directed logical Dialectica pass over literal
negative derivations of the original RCA0/WKL0 proof language.
Nonlogical axioms are resolved by an explicit typed leaf compiler.
This is a functional proof interpretation, not theorem enumeration;
the remaining theory-specific task is to supply its leaf realization. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2
open Ground.Negative

abbrev LeafCompiler (Leaf : Form→Type) :=
  (Γ : List Ty)→Env Γ→(p : Form)→Leaf p→SequentCode Γ [] p
def LeafSound {Leaf : Form→Type} (c : LeafCompiler Leaf) : Prop :=
  ∀ Γ e p (l : Leaf p), (c Γ e p l).Valid e
variable {Leaf : Form→Type}

def compileProof (leaf : LeafCompiler Leaf) {ps p} (d : ND Leaf ps p) :
    (Γ : List Ty)→Env Γ→SequentCode Γ ps p :=
  match d with
  | .hypothesis h=>fun _ _=>SequentCode.hyp (Position.ofMem p ps h)
  | .leaf l=>fun Γ e=>(leaf Γ e p l).weaken e (fun _ h=>False.elim (List.not_mem_nil h))
  | .weakening inc a=>fun Γ e=>(compileProof leaf a Γ e).weaken e inc
  | .impI a=>fun Γ e=>(compileProof leaf a Γ e).impI
  | .impE a b=>fun Γ e=>SequentCode.impE e (compileProof leaf a Γ e) (compileProof leaf b Γ e)
  | .negI a=>fun Γ e=>(compileProof leaf a Γ e).negI
  | .negE a b=>fun Γ e=>SequentCode.negE e (compileProof leaf a Γ e) (compileProof leaf b Γ e)
  | .abort a=>fun Γ e=>(compileProof leaf a Γ e).abort
  | .atomStable _=>fun _ e=>SequentCode.atomicStable.weaken e (fun _ h=>False.elim (List.not_mem_nil h))
  | @ND.all0I _ _ x _ _ a=>fun Γ e=>SequentCode.all0I x (compileProof leaf a (.nat::Γ) (body0 e x))
  | @ND.all0E _ _ x _ t _ a=>fun Γ e=>SequentCode.all0E e x t (compileProof leaf a Γ e)
  | @ND.all1I _ _ X _ _ a=>fun Γ e=>SequentCode.all1I X (compileProof leaf a (FTy::Γ) (body1 e X))
  | @ND.all1E _ _ X _ Y _ a=>fun Γ e=>SequentCode.all1E e X Y (compileProof leaf a Γ e)
  | .eqRefl t=>fun _ e=>(SequentCode.eqRefl t).weaken e (fun _ h=>False.elim (List.not_mem_nil h))
  | .eqSubst _ _ a b=>fun Γ e=>SequentCode.eqSubst e (compileProof leaf a Γ e) (compileProof leaf b Γ e)

theorem compileProof_valid (leaf : LeafCompiler Leaf) (sound : LeafSound leaf)
    {ps p} (d : ND Leaf ps p) (Γ : List Ty) (e : Env Γ) :
    (compileProof leaf d Γ e).Valid e := by
  induction d generalizing Γ with
  | hypothesis h=>exact SequentCode.hyp_valid _ e
  | leaf l=>exact SequentCode.weaken_valid _ _ _ (sound _ _ _ l)
  | weakening h a ih=>exact SequentCode.weaken_valid _ _ _ (ih _ _)
  | impI a ih=>exact SequentCode.impI_valid _ _ (ih _ _)
  | impE a b ih jh=>exact SequentCode.impE_valid _ _ _ (ih _ _) (jh _ _)
  | negI a ih=>exact SequentCode.negI_valid _ _ (ih _ _)
  | negE a b ih jh=>exact SequentCode.negE_valid _ _ _ (ih _ _) (jh _ _)
  | abort a ih=>exact SequentCode.abort_valid _ _ (ih _ _)
  | atomStable a=>exact SequentCode.weaken_valid _ _ _ (SequentCode.atomicStable_valid _ a)
  | all0I fresh a ih=>exact SequentCode.all0I_valid _ _ _ (ih _ _) fresh
  | all0E t safe a ih=>exact SequentCode.all0E_valid _ _ _ _ safe (ih _ _)
  | all1I fresh a ih=>exact SequentCode.all1I_valid _ _ _ (ih _ _) fresh
  | all1E Y safe a ih=>exact SequentCode.all1E_valid _ _ _ _ safe (ih _ _)
  | eqRefl t=>exact SequentCode.weaken_valid _ _ _ (SequentCode.eqRefl_valid t e)
  | eqSubst s r a b ih jh=>exact SequentCode.eqSubst_valid _ _ _ s r (ih _ _) (jh _ _)

/-- Exactly the actual original checked source tree is translated.
The output is elementary term data with explicit leaf obligations,
not a meta-level proof-existence search. -/
def checkedSource (wkl : Bool) (leaf : LeafCompiler (Obligation wkl))
    (c : ACA0.Certificate) (p : Form) (h : RCA0.check wkl c p=true)
    (Γ : List Ty) (e : Env Γ) : SequentCode Γ [] p :=
  compileProof leaf (Ground.Negative.checked wkl c p h) Γ e

theorem checkedSource_valid (wkl : Bool) (leaf : LeafCompiler (Obligation wkl)) (sound : LeafSound leaf)
    (c : ACA0.Certificate) (p : Form) (h : RCA0.check wkl c p=true) (Γ : List Ty) (e : Env Γ) :
    (checkedSource wkl leaf c p h Γ e).Valid e :=
  compileProof_valid _ sound _ _ _

#print axioms compileProof
#print axioms compileProof_valid
#print axioms checkedSource
#print axioms checkedSource_valid
end Ground.Elementary.Functional
