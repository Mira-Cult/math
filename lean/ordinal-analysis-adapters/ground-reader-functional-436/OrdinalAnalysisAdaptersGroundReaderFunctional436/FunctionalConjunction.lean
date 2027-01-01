import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalProofCompiler
/-! Derived conjunction rules for the original negative encoding,
compiled by the already verified logical pass. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Negative
open L2Logic.L2
variable {Leaf : Form→Type}

def andLeft (p q : Form) : ND Leaf [Form.and p q] p := by
  apply ND.impE (stable p).closed
  apply ND.negI
  apply ND.negE (p:=.imp p (.neg q)) (ND.hypothesis (by simp [Form.and]))
  apply ND.impI
  apply ND.negI
  exact ND.negE (p:=p) (ND.hypothesis (by simp)) (ND.hypothesis (by simp))

def andRight (p q : Form) : ND Leaf [Form.and p q] q := by
  apply ND.impE (stable q).closed
  apply ND.negI
  apply ND.negE (p:=.imp p (.neg q)) (ND.hypothesis (by simp [Form.and]))
  apply ND.impI
  exact ND.hypothesis (by simp)

def andIntro (p q : Form) : ND Leaf [p,q] (Form.and p q) := by
  apply ND.negI
  apply ND.negE (p:=q) ?_ (ND.hypothesis (by simp))
  exact ND.impE (p:=p) (ND.hypothesis (by simp)) (ND.hypothesis (by simp))

def allAndLeft (x : Nat) (p q : Form) : ND Leaf [.all0 x (Form.and p q)] (.all0 x p) := by
  apply ND.all0I (x:=x)
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    simp [Form.freeNumVars]
  · apply ND.impE (ND.impI (andLeft p q)).closed
    exact ND.all0Self (x:=x) (ND.hypothesis (by simp))

def allAndRight (x : Nat) (p q : Form) : ND Leaf [.all0 x (Form.and p q)] (.all0 x q) := by
  apply ND.all0I (x:=x)
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    simp [Form.freeNumVars]
  · apply ND.impE (ND.impI (andRight p q)).closed
    exact ND.all0Self (x:=x) (ND.hypothesis (by simp))

end Ground.Negative

namespace Ground.Elementary.Functional
open L2Logic.L2 Ground.Negative

abbrev NoLeaf (_ : Form) := Empty
def noLeafCompiler : LeafCompiler NoLeaf := fun _ _ _ e=>nomatch e
theorem noLeafSound : LeafSound noLeafCompiler := fun _ _ _ e=>nomatch e

def andLeftCode {Γ} (e : Env Γ) (p q : Form) : SequentCode Γ [Form.and p q] p :=
  compileProof noLeafCompiler (andLeft p q) Γ e
def andRightCode {Γ} (e : Env Γ) (p q : Form) : SequentCode Γ [Form.and p q] q :=
  compileProof noLeafCompiler (andRight p q) Γ e
def andIntroCode {Γ} (e : Env Γ) (p q : Form) : SequentCode Γ [p,q] (Form.and p q) :=
  compileProof noLeafCompiler (andIntro p q) Γ e
def allAndLeftCode {Γ} (e : Env Γ) (x : Nat) (p q : Form) :
    SequentCode Γ [.all0 x (Form.and p q)] (.all0 x p) :=
  compileProof noLeafCompiler (allAndLeft x p q) Γ e
def allAndRightCode {Γ} (e : Env Γ) (x : Nat) (p q : Form) :
    SequentCode Γ [.all0 x (Form.and p q)] (.all0 x q) :=
  compileProof noLeafCompiler (allAndRight x p q) Γ e

theorem andIntroCode_valid {Γ} (e : Env Γ) (p q : Form) : (andIntroCode e p q).Valid e :=
  compileProof_valid _ noLeafSound _ _ _
theorem allAndLeftCode_valid {Γ} (e : Env Γ) (x : Nat) (p q : Form) : (allAndLeftCode e x p q).Valid e :=
  compileProof_valid _ noLeafSound _ _ _
theorem allAndRightCode_valid {Γ} (e : Env Γ) (x : Nat) (p q : Form) : (allAndRightCode e x p q).Valid e :=
  compileProof_valid _ noLeafSound _ _ _

#print axioms andIntroCode_valid
#print axioms allAndLeftCode_valid
#print axioms allAndRightCode_valid
end Ground.Elementary.Functional
