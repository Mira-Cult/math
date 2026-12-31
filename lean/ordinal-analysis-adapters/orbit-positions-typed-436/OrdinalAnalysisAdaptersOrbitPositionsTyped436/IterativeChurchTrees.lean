import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTermBuilders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def JHandlers (R : Ty) : List Ty :=
  [.arr CN R, arrows [CN,R] R, arrows [CN,.arr CN CN,.arr CN R] R]
def LHandlers (R : Ty) : List Ty :=
  [R,.arr R R,.arr (.arr CN R) R,arrows [CN,.arr W R] R]

theorem jHandlersG {R : Ty} (hR : Graded g Δ R .star) : ∀ a ∈ JHandlers R, Graded g Δ a .star := by
  intro a ha
  simp only [JHandlers,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact .arr (cnGraded _ _) hR
  · exact .arr (cnGraded _ _) (.arr hR hR)
  · exact .arr (cnGraded _ _) (.arr (.arr (cnGraded _ _) (cnGraded _ _)) (.arr (.arr (cnGraded _ _) hR) hR))
theorem lHandlersG {R : Ty} (hR : Graded g Δ R .star) : ∀ a ∈ LHandlers R, Graded g Δ a .star := by
  intro a ha
  simp only [LHandlers,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact hR
  · exact .arr hR hR
  · exact .arr (.arr (cnGraded _ _) hR) hR
  · exact .arr (cnGraded _ _) (.arr (.arr (WG _ _) hR) hR)

def jFold {R : Ty} (t : Tm g Δ Γ J) (hR : Graded g Δ R .star)
    (handlers : Values g Δ Γ (JHandlers R)) : Tm g Δ Γ R :=
  handlers.apply (t.spec R hR : Tm g Δ Γ (arrows (JHandlers R) R))
def lFold {R : Ty} (t : Tm g Δ Γ L) (hR : Graded g Δ R .star)
    (handlers : Values g Δ Γ (LHandlers R)) : Tm g Δ Γ R :=
  handlers.apply (t.spec R hR : Tm g Δ Γ (arrows (LHandlers R) R))

-- The binder lists are reversed in the local term environment.
def JCtx (Γ : List Ty) : List Ty := (JHandlers (.var 0)).reverse ++ Γ.map (fun a => a.ren (·+1))
def LCtx (Γ : List Ty) : List Ty := (LHandlers (.var 0)).reverse ++ Γ.map (fun a => a.ren (·+1))

def jAbstract (body : Tm g (.star::Δ) (JCtx Γ) (.var 0)) : Tm g Δ Γ J := by
  have v := varZeroG g Δ
  have n := cnGraded g (.star::Δ)
  exact Tm.gen (Tm.lam (.arr n v) (Tm.lam (.arr n (.arr v v))
    (Tm.lam (.arr n (.arr (.arr n n) (.arr (.arr n v) v))) body)))
def lAbstract (body : Tm g (.star::Δ) (LCtx Γ) (.var 0)) : Tm g Δ Γ L := by
  have v := varZeroG g Δ
  have n := cnGraded g (.star::Δ)
  exact Tm.gen (Tm.lam v (Tm.lam (.arr v v) (Tm.lam (.arr (.arr n v) v)
    (Tm.lam (.arr n (.arr (.arr (WG _ _) v) v)) body))))

def jInsert {a : Ty} (t : Tm g Δ Γ a) : Tm g (.star::Δ) (JCtx Γ) (a.ren (·+1)) :=
  (t.weakType .star).rename (·+3) (fun i A h => by exact h)
def lInsert {a : Ty} (t : Tm g Δ Γ a) : Tm g (.star::Δ) (LCtx Γ) (a.ren (·+1)) :=
  (t.weakType .star).rename (·+4) (fun i A h => by exact h)

def jHandlersIn : Values g (.star::Δ) (JCtx Γ) (JHandlers (.var 0)) :=
  let n := cnGraded g (.star::Δ); let v := varZeroG g Δ
  .cons (Tm.var 2 rfl (.arr n v)) (.cons (Tm.var 1 rfl (.arr n (.arr v v)))
    (.cons (Tm.var 0 rfl (.arr n (.arr (.arr n n) (.arr (.arr n v) v)))) .nil))
def lHandlersIn : Values g (.star::Δ) (LCtx Γ) (LHandlers (.var 0)) :=
  let n := cnGraded g (.star::Δ); let v := varZeroG g Δ
  .cons (Tm.var 3 rfl v) (.cons (Tm.var 2 rfl (.arr v v))
    (.cons (Tm.var 1 rfl (.arr (.arr n v) v))
      (.cons (Tm.var 0 rfl (.arr n (.arr (.arr (WG _ _) v) v))) .nil)))

def jLeaf (tag : Tm g Δ Γ CN) : Tm g Δ Γ J :=
  jAbstract ((Tm.var 2 rfl (.arr (cnGraded _ _) (varZeroG _ _))).app (jInsert tag))
def jSucc (tag : Tm g Δ Γ CN) (child : Tm g Δ Γ J) : Tm g Δ Γ J :=
  jAbstract (((Tm.var 1 rfl (.arr (cnGraded _ _) (.arr (varZeroG _ _) (varZeroG _ _)))).app (jInsert tag)).app
    (jFold (jInsert child) (varZeroG _ _) jHandlersIn))
def jLimit (tag : Tm g Δ Γ CN) (cover : Tm g Δ Γ (.arr CN CN))
    (children : Tm g Δ Γ (.arr CN J)) : Tm g Δ Γ J := by
  have n := cnGraded g (.star::Δ)
  have v := varZeroG g Δ
  let branch : Tm g (.star::Δ) (JCtx Γ) (.arr CN (.var 0)) := Tm.lam n
    (jFold (((jInsert children).weak CN).app (Tm.var 0 rfl n)) v (jHandlersIn.weak CN))
  exact jAbstract (((Tm.var 0 rfl (.arr n (.arr (.arr n n) (.arr (.arr n v) v)))).app (jInsert tag)).app (jInsert cover) |>.app branch)

def lZero : Tm g Δ Γ L := lAbstract (Tm.var 3 rfl (varZeroG _ _))
def lSucc (child : Tm g Δ Γ L) : Tm g Δ Γ L :=
  lAbstract ((Tm.var 2 rfl (.arr (varZeroG _ _) (varZeroG _ _))).app
    (lFold (lInsert child) (varZeroG _ _) lHandlersIn))
def lNum (children : Tm g Δ Γ (.arr CN L)) : Tm g Δ Γ L := by
  have n := cnGraded g (.star::Δ)
  have v := varZeroG g Δ
  let branch : Tm g (.star::Δ) (LCtx Γ) (.arr CN (.var 0)) := Tm.lam n
    (lFold (((lInsert children).weak CN).app (Tm.var 0 rfl n)) v (lHandlersIn.weak CN))
  exact lAbstract ((Tm.var 1 rfl (.arr (.arr n v) v)).app branch)
def lHigh (tag : Tm g Δ Γ CN) (children : Tm g Δ Γ (.arr W L)) : Tm g Δ Γ L := by
  have v := varZeroG g Δ
  have w := WG g (.star::Δ)
  let branch : Tm g (.star::Δ) (LCtx Γ) (.arr W (.var 0)) := Tm.lam w
    (lFold (((lInsert children).weak W).app (Tm.var 0 rfl w)) v (lHandlersIn.weak W))
  exact lAbstract (((Tm.var 0 rfl (.arr (cnGraded _ _) (.arr (.arr w v) v))).app (lInsert tag)).app branch)

#print axioms jFold
#print axioms jLeaf
#print axioms jSucc
#print axioms jLimit
#print axioms lFold
#print axioms lZero
#print axioms lSucc
#print axioms lNum
#print axioms lHigh
end NativeLongAsk.IterativeCollapseTerms
