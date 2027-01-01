import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLPremise
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Negative
open L2Logic L2Logic.L2
open PALogic.Spec.PA (Term)
variable {Leaf : Form→Type}

def ND.left {Γ p q} (h : ND Leaf Γ (.and p q)) : ND Leaf Γ p :=
  .impE (ND.impI (andLeft p q)).closed h
def ND.right {Γ p q} (h : ND Leaf Γ (.and p q)) : ND Leaf Γ q :=
  .impE (ND.impI (andRight p q)).closed h
def ND.pair {Γ p q} (a : ND Leaf Γ p) (b : ND Leaf Γ q) : ND Leaf Γ (.and p q) :=
  ND.impE (ND.impE (ND.impI (ND.impI (andIntro p q))).closed b) a

def ND.ex0Self {Γ x p} (d : ND Leaf Γ p) : ND Leaf Γ (.ex0 x p) := by
  apply ND.negI
  exact ND.negE (ND.all0Self (x:=x) (ND.hypothesis (by simp))) d.push

def ND.ex1Self {Γ X p} (d : ND Leaf Γ p) : ND Leaf Γ (.ex1 X p) := by
  apply ND.negI
  exact ND.negE (ND.all1Self (X:=X) (ND.hypothesis (by simp))) d.push

def ND.ex0Elim {Γ x p q} (d : ND Leaf Γ (.ex0 x p))
    (k : ND Leaf (p::Γ) q) (fresh : ∀ r,r∈Γ→x∉r.freeNumVars)
    (fq : x∉q.freeNumVars) : ND Leaf Γ q := by
  apply ND.impE (stable q).closed
  apply ND.negI
  apply ND.negE d.push
  apply ND.all0I
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact fq
    · exact fresh r hr
  · apply ND.negI
    apply ND.negE (p:=q) (ND.hypothesis (by simp))
    exact ND.weakening (fun r hr=>by
      rcases List.mem_cons.mp hr with rfl|hr
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) k

def ND.ex1Elim {Γ X p q} (d : ND Leaf Γ (.ex1 X p))
    (k : ND Leaf (p::Γ) q) (fresh : ∀ r,r∈Γ→X∉r.freeSetVars)
    (fq : X∉q.freeSetVars) : ND Leaf Γ q := by
  apply ND.impE (stable q).closed
  apply ND.negI
  apply ND.negE d.push
  apply ND.all1I
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact fq
    · exact fresh r hr
  · apply ND.negI
    apply ND.negE (p:=q) (ND.hypothesis (by simp))
    exact ND.weakening (fun r hr=>by
      rcases List.mem_cons.mp hr with rfl|hr
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) k

#print axioms ND.ex0Elim
#print axioms ND.ex1Elim
end Ground.Negative
