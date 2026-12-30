import FiniteOrderCollapsing.PRA.LazyPRAModelFold
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}

def nextM (c i r : M) := at3 nextPR c i r
def leafM (c r : M) := at2 leafPR c r
def callChildM (f x i : M) := at3 callChildPR f x i
def appChildM (e env i : M) := at3 appChildPR e env i
def followM (c p : M) := at2 followPR c p
def checkM (c p r : M) := at3 checkPR c p r
def oneCostM : M := S (nodeM 0 [])
def rootCostM (e : M) := nodeM 1 [e]
def evalCostM (e env : M) := S (nodeM 2 [e,env])
def callCostM (f x : M) := S (nodeM 3 [f,x])
def familyCostM (h x : M) := S (nodeM 4 [h,x])
def halfM (n : M) := at1 halfPR n
def modTwoM (n : M) := n⊖ₚ (halfM n⊕ₚ halfM n)

theorem fourE (f : PR 4) (a b c d : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (four f a b c d) xs = Aperture.PRA.eval f (push (Aperture.PRA.eval a xs) (push (Aperture.PRA.eval b xs)
      (push (Aperture.PRA.eval c xs) (push (Aperture.PRA.eval d xs) Fin.elim0)))) := by
  unfold four
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.elim0 m) l) k) j) i

theorem fiveE (f : PR 5) (a b c d e : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (five f a b c d e) xs = Aperture.PRA.eval f (push (Aperture.PRA.eval a xs) (push (Aperture.PRA.eval b xs)
      (push (Aperture.PRA.eval c xs) (push (Aperture.PRA.eval d xs) (push (Aperture.PRA.eval e xs) Fin.elim0))))) := by
  unfold five
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.cases rfl (fun n => Fin.elim0 n) m) l) k) j) i

theorem halfZeroM : halfM (Z:M)=Z := by unfold halfM at1 halfPR;rw [Equations.recZ,Equations.zero]
theorem halfSuccM (n : M) : halfM (S n)=
    if n=S (halfM n⊕ₚ halfM n) then S (halfM n) else halfM n := by
  unfold halfM at1 halfPR
  rw [Equations.recS]
  simp only [eqIfE',incE,addE,doublePR,Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]

theorem halfEvenOddM (n : M) : halfM (n⊕ₚ n)=n ∧ halfM (S (n⊕ₚ n))=n := by
  refine Model.induction (fun n => halfM (n⊕ₚ n)=n ∧ halfM (S (n⊕ₚ n))=n) (by unfold halfM;pra_matrix) ?_ ?_ n
  · rw [addZ,halfZeroM,halfSuccM,halfZeroM,addZ]
    exact ⟨rfl,by simp only [show (Z:M)≠S Z from fun h => Equations.nz _ h.symm,ite_false]⟩
  · intro i ih
    have he : halfM (S (S (i⊕ₚ i)))=S i := by rw [halfSuccM,ih.2,eq_self,ite_true]
    rw [addS,addSucc]
    refine ⟨he,?_⟩
    rw [halfSuccM,he]
    have h : S (S (i⊕ₚ i)) ≠ S (S (S (i⊕ₚ i))) := by
      intro e;have hh := Equations.inj _ _ e
      have h' := Equations.inj _ _ hh
      exact ltNe (show i⊕ₚ i<ₚ S (i⊕ₚ i) from leR _) h'
    rw [addS,addSucc]
    simp only [h,ite_false]
theorem oneCostE (xs : Fin k → M) :
    Aperture.PRA.eval oneCostPR xs=oneCostM := by rw [oneCostPR,incE,mkPRE,List.map_nil];rfl
theorem evalCostE (e env : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (evalCostPR e env) xs=evalCostM (Aperture.PRA.eval e xs) (Aperture.PRA.eval env xs) := by
  rw [evalCostPR,incE,mkPRE,List.map_cons,List.map_cons,List.map_nil];rfl
theorem callCostE (f x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (callCostPR f x) xs=callCostM (Aperture.PRA.eval f xs) (Aperture.PRA.eval x xs) := by
  rw [callCostPR,incE,mkPRE,List.map_cons,List.map_cons,List.map_nil];rfl
theorem familyCostE (f x : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (familyCostPR f x) xs=familyCostM (Aperture.PRA.eval f xs) (Aperture.PRA.eval x xs) := by
  rw [familyCostPR,incE,mkPRE,List.map_cons,List.map_cons,List.map_nil];rfl

def iteratorChildM (n f x i : M) :=
  if i<ₚ S (S (n⊕ₚ n)) then
    if i=S (n⊕ₚ n) then oneCostM
    else if modTwoM i=Z then oneCostM
    else callCostM (nodeM 0 [f]) (nodeM 4 [n⊖ₚ halfM (S i),f,nodeM 0 [x]])
  else Z
theorem iteratorChildE (n f x i : M) :
    Aperture.PRA.eval iteratorChildPR (push n (push f (push x (push i Fin.elim0))))=iteratorChildM n f x i := by
  unfold iteratorChildPR iteratorChildM modTwoPR doublePR modTwoM
  simp only [ltIfE',eqIfE',chooseE,condIf,oneCostE,callCostE,mkPRE,List.map_cons,List.map_nil,
    addE,subE,incE,Equations.zero,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,Fin.cases_succ,oneE]
  rfl

theorem callChildE (f x i : M) : callChildM f x i=
  selectM (fieldM 0 f) 0 [
    selectM i 0 [evalCostM (fieldM 1 f) (consN x (fieldM 2 f)),oneCostM],
    Z,iteratorChildM (fieldM 1 f) (fieldM 2 f) x i,
    selectM i 0 [familyCostM (fieldM 1 f) x,oneCostM]] := by
  unfold callChildM at3 callChildPR
  simp only [dispatchAllE,evalCostE,consPRE,oneCostE,familyCostE,fourE,iteratorChildE,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,List.map_cons,List.map_nil]

theorem appChildE (e env i : M) : appChildM e env i=
  if fieldM 0 e=lit 2 then selectM i 0 [
    callCostM (nodeM 1 [fieldM 1 e,env]) (nodeM 1 [fieldM 2 e,env]),oneCostM,
    evalCostM (fieldM 2 e) env,oneCostM,evalCostM (fieldM 1 e) env,oneCostM] else Z := by
  unfold appChildM at3 appChildPR
  simp only [eqIfE',dispatchAllE,callCostE,evalCostE,oneCostE,numPRE,mkPRE,List.map_cons,List.map_nil,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]

theorem checkedCallE (f x i l r : M) :
    Aperture.PRA.eval checkedCallPR (push f (push x (push i (push l (push r Fin.elim0)))))=
    if verifyM l f=Z then Z else if verifyM r x=Z then Z else callChildM (P (verifyM l f)) (P (verifyM r x)) i := by
  unfold checkedCallPR
  simp only [chooseE,condIf,twoE,threeE,oneE,predE,Equations.proj,Equations.zero,push,Fin.cases_zero,
    show (1:Fin 5)=Fin.succ 0 by rfl,show (2:Fin 5)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 5)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,
    show (4:Fin 5)=Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) by rfl,Fin.cases_succ]
  rfl

theorem nextE (c i r : M) : nextM c i r=
  let empty := fieldM 1 r⊕ₚ fieldM 2 r=Z
  let vf := verifyM (fieldM 1 r) (fieldM 1 c)
  let vx := verifyM (fieldM 2 r) (fieldM 2 c)
  selectM (fieldM 0 c) 0 [
    Z,if empty then selectM i 0 [oneCostM,evalCostM (fieldM 1 c) Z] else Z,
    if empty then appChildM (fieldM 1 c) (fieldM 2 c) i else Z,
    if vf=Z then Z else if vx=Z then Z else callChildM (P vf) (P vx) i,
    if empty then callCostM (nodeM 5 [fieldM 1 c,i]) (nodeM 0 [fieldM 2 c]) else Z] := by
  unfold nextM at3 nextPR
  simp only [dispatchAllE,chooseE,condIf,oneCostE,evalCostE,callCostE,addE,threeE,fiveE,checkedCallE,mkPRE,
    List.map_cons,List.map_nil,fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem checkedLeafE (f x l r : M) :
    Aperture.PRA.eval checkedLeafPR (push f (push x (push l (push r Fin.elim0))))=
      if verifyM l f=Z then Z else if verifyM r x=Z then Z else if fieldM 0 (P (verifyM l f))=lit 1 then O else Z := by
  unfold checkedLeafPR
  simp only [chooseE,condIf,twoE,oneE,predE,eqIfE',numPRE,fieldE',Equations.zero,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,Fin.cases_succ]
  rfl
theorem leafE (c r : M) : leafM c r=
  let empty := fieldM 1 r⊕ₚ fieldM 2 r=Z
  let vf := verifyM (fieldM 1 r) (fieldM 1 c)
  let vx := verifyM (fieldM 2 r) (fieldM 2 c)
  selectM (fieldM 0 c) 0 [if empty then O else Z,Z,
    if fieldM 0 (fieldM 1 c)=lit 2 then Z else if empty then O else Z,
    if vf=Z then Z else if vx=Z then Z else if fieldM 0 (P vf)=lit 1 then O else Z,
    Z] := by
  unfold leafM at2 leafPR
  simp only [dispatchAllE,chooseE,condIf,eqIfE',numPRE,addE,fourE,checkedLeafE,List.map_cons,List.map_nil,
    fieldE',Equations.proj,Equations.zero,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rfl

#print axioms halfEvenOddM
#print axioms nextE
#print axioms leafE
end
end FiniteTrace.LazyNumeric

