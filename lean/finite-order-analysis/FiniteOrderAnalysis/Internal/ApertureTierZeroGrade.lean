import FiniteOrderAnalysis.Internal.ApertureTierLibrary
import FiniteOrderAnalysis.Internal.ApertureTierEnvelope
import FiniteOrderAnalysis.Internal.ApertureTierPrice

/-! The consumer, embedded at grade one, actually requests no positive
    specialization. The launch grade is exactly the largest request of
    the proof component, including at two sorts. Width is still charged. -/
namespace Aperture.Tier.Native.Ask.Static
open Aperture.Syntax (Proper Argument)
open Pure.Oracle (E)
open Bridge
def bound : {Γ : List Proper} → {m : E} → {a : Proper} → Pure.Oracle.Check Γ m a → Nat
  | _, _, _, .lam p | _, _, _, .gen _ p => bound p
  | _, _, _, .bind p q => max (bound p) (bound q)
  | _, _, _, .spec x _ p => max (F3.level x.operator) (bound p)
  | _, _, _, _ => 0

section
variable {Γ Δ : List Ty} {m : E} {g : Nat} {a b : Ty}
private theorem castContext (e : Δ = Γ) (d : Check g Γ m a) :
    requests (g := g) (Γ := Δ) (t := m) (a := a) (by rw [e]; exact d) = requests d := by
  cases e; rfl

private theorem castType (e : a = b) (d : Check g Γ m a)
    (eq : Check g Γ m b = Check g Γ m a) :
    requests (eq.mpr d) = requests d := by cases e; rfl

theorem adapted (one : 1 ≤ g) {env : List Proper} {x} (d : Pure.Oracle.Check env m x) :
    requests (legacy one d) = bound d := by
  induction d with
  | ret | zero | succ | call | recN => rfl
  | lam _ ih => exact ih
  | bind p q l r => exact congr (congrArg max l) r
  | @gen Γ op t a w d ih =>
    exact (castContext (F3.context Γ op).symm (legacy one d)).trans ih
  | @spec Γ t a x w d ih =>
    rw [legacy,castType (F3.specialized x a)]
    exact congrArg (max (F3.level x.operator)) ih
end

open Arith (N Slots NatFlow)
open Positive
theorem recast {Γ : List Proper} {m : E} {a b : Proper}
    (e : Pure.Oracle.Check Γ m a = Pure.Oracle.Check Γ m b) (d : Pure.Oracle.Check Γ m b)
    (t : a = b) : bound (Eq.mpr e d) = bound d := by cases t; rfl

variable {q : Nat}
theorem fill (n : Nat) (ps : Fin n → Slots q → E) (Γ v b) (hv : NatFlow Γ v)
    (hp : ∀ i Γ' v', NatFlow Γ' v' → Pure.Oracle.Check Γ' (ps i v') Arith.N)
    (hb : Pure.Oracle.Check (List.replicate n Arith.N ++ Γ) b Arith.N)
    (u : ∀ i Γ' v' e, bound (hp i Γ' v' e) = 0) (w : bound hb = 0) :
    bound (Arith.fillChecked n ps Γ v b hv hp hb) = 0 := by
  induction n generalizing b with
  | zero => exact w
  | succ n ih =>
    refine ih (fun i => ps i.succ) _ (fun i => hp i.succ)
      (.bind (hp 0 _ (fun i => v i + n) (fun i => (Arith.oldTy n _ _).trans (hv i))) hb)
      (fun i => u i.succ) ?_
    rw [bound,u,w]; rfl

theorem eval (p : PR q) (Γ v) (h : NatFlow Γ v) : bound (Arith.checked p Γ v h) = 0 := by
  induction p generalizing Γ with
  | zero | succ | proj => rfl
  | comp f gs i j => rw [Arith.checked]; exact fill _ _ _ _ _ _ _ _ j (i _ _ _)
  | recN b f i j => simp only [Arith.checked,bound,j,Nat.max_zero]; exact i _ _ _

theorem response (p : PR 2) : bound (Counter.respondTyped p) = 0 := by
  simp only [Counter.respondTyped,Counter.probeTyped,bound,eval,Nat.max_zero]

theorem tail (p : PR 2) : bound (Analysis.bodyTyped p) = 0 := by
  unfold Analysis.bodyTyped Analysis.specialize
  simp only [bound]
  erw [recast]
  · rfl
  all_goals
    have h : Analysis.openedT p = Syntax.insert Analysis.T 0 0
        (fn (stT Positive.X0) (fn (gdT Positive.X0)
         (fn (ty Track.pack) (ty (Analysis.failure p))))) := by
      simp only [Syntax.insert,Analysis.failsType]
      rfl
    first | exact h | exact congrArg (Pure.Oracle.Check _ _) h

/-- No operator-specialization event in a generated graph witness. -/
def Clear {p : PR q} (x : Forward p) :=
  ∀ Γ v h, bound (x.checked Γ v h) = 0

theorem named (p : PR q) (t h) : Clear (Positive.atom p t h) := by
  intro Γ v e
  simp only [Positive.atom]
  erw [recast]
  · rfl
  all_goals first | exact t | exact congrArg (Pure.Oracle.Check _ _) t

theorem merge {Γ A B a b} (ha : Pure.Oracle.Check Γ a A) (hb : Pure.Oracle.Check (A::Γ) b B) :
    bound (joinTyped ha hb) = max (bound ha) (bound hb) := by
  simp only [joinTyped,Positive.pairTyped,bound,Nat.max_zero]

theorem block (m : Nat) (ps : Fin m → PR q) (cs : ∀ i, Forward (ps i)) (Γ v)
    (h : NatFlow Γ v) (old : ∀ i, Clear (cs i)) :
    bound (manyTyped m ps cs Γ v h) = 0 := by
  induction m generalizing Γ v with
  | zero => rfl
  | succ m ih =>
    refine (merge ((cs 0).checked Γ v h) (manyTyped m (fun i => ps i.succ)
      (fun i => cs i.succ) _ (Positive.up 1 v) (fun i => h i))).trans ?_
    erw [old 0,ih _ _ _ _ _ (fun i => old i.succ)]; rfl

theorem wrappers (m : Nat) (v : Slots m) {Γ A a}
    (h : NatFlow Γ v) (ha : Pure.Oracle.Check Γ a A) :
    bound (nestTyped m v h ha) = bound ha := by
  induction m generalizing a A with
  | zero => rfl
  | succ m ih =>
    refine (ih (fun i => v i.succ) (fun i => h i.succ) (offerTyped (h 0) ha)).trans ?_
    simp only [offerTyped,bound,Nat.max_zero]

theorem terms (m) (ps : Fin m → PR q) (Γ) (v : Slots q) (b) {A}
    (hv : NatFlow Γ v)
    (hb : Pure.Oracle.Check (List.replicate m Arith.N ++ Γ) b A) :
    bound (fillTyped m (fun i => Arith.emit (ps i)) Γ v b hv (fun i => Arith.checked (ps i)) hb) =
    bound hb := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    refine (ih (fun i => ps i.succ) _
      (.bind (Arith.checked (ps 0) _ (Positive.up m v) (fun i => (Arith.oldTy m _ _).trans (hv i))) hb)).trans ?_
    erw [bound,eval,Nat.zero_max]

theorem composition {m} (p : PR m) (ps : Fin m → PR q)
    (c : Forward p) (cs : ∀ i, Forward (ps i))
    (old : Clear c) (items : ∀ i, Clear (cs i)) :
    Clear (combine p ps c cs) := by
  intro Γ v h
  simp only [combine]
  erw [recast]
  · erw [terms m ps,wrappers,merge,block _ ps cs _ _ _ items,old]; rfl
  all_goals
    first | rw [imageTy] | exact congrArg (Pure.Oracle.Check _ _) (by rw [imageTy])

theorem iterate (b : PR q) (f : PR (q+2)) (B : Forward b) (F : Forward f)
    (zero : Clear B) (succ : Clear F) : Clear (recursion b f B F) := by
  intro Γ v h
  simp only [recursion]
  erw [recast]
  · simp only [bound,Positive.recTyped,Positive.goTyped,Positive.startTyped,Positive.stepTyped,Positive.pairTyped]
    erw [eval,eval,zero,eval,eval,succ]; rfl
  all_goals first | rw [imageTy] | exact congrArg (Pure.Oracle.Check _ _) (by rw [imageTy])

theorem clean (p : PR q) : Clear (Positive.compile p) := by
  induction p with
  | zero | succ | proj => rw [Positive.compile]; exact named _ _ _
  | comp f gs ih jh => rw [Positive.compile]; exact composition _ _ _ _ ih jh
  | recN b f ih jh => rw [Positive.compile]; exact iterate _ _ _ _ ih jh

theorem handler (p : PR 2) : bound (Positive.handlerTyped p) = 0 := by
  simp only [handlerTyped,onEdgeTyped,presentTyped,bound]
  erw [recast]
  · erw [clean p]; rfl
  all_goals
    have h : RelT p = imageTy p := by unfold RelT Formula.formula; rw [matchesTy]
    first | exact h | exact congrArg (Pure.Oracle.Check _ _) h

open Source.Target
open F3 (annotation)
section
variable {Γ Δ : List Ty} {g : Nat} {a b : Ty} {t : E}

theorem weakenCount (d : Check g Γ t a) (Δ : List Ty) :
    requests (weaken d Δ) = requests d := by
  induction d generalizing Δ with
  | ret | zero | succ | call | recN => rfl
  | lam _ ih | spec _ _ _ _ ih =>
    rw [weaken,requests,requests,ih]
  | bind _ _ ih jh => rw [weaken,requests,requests,ih,jh]
  | gen _ _ ih => erw [weaken,requests,requests,castContext (List.map_append ..),ih]

private def align (e : a = b) (d : Check g Γ t a) : Check g Γ t b := by rw [e] at d; exact d
private theorem countAlign (e : a = b) (d : Check g Γ t a) :
    requests (align e d) = requests d := by cases e; rfl
end

variable {n : Nat} (i : Source.Target.Input n)

theorem fromProof :
    requests (oracle i).typed = requests (proofTerm i).typed := by
  simp only [oracle,liftedTyped,requests,Nat.max_zero]
  erw [adapted,adapted,handler,response,Nat.max_zero,Nat.max_zero]
  change max (requests (align (agreesTy (OpenLK.Model.Shared.target i.code))
    (weaken (proofTerm i).typed [annotation Counter.Op])))
    (requests (legacy (one n) (Analysis.bodyTyped i.code))) = _
  erw [countAlign,weakenCount,adapted,tail,Nat.max_zero]

/-- The comparator and proof-consuming continuations contribute no positive grade.
    Width is independent and still charged in full. -/
theorem grade :
    (Source.Target.budget i).1 = requests (proofTerm i).typed := by
  rw [← Source.Target.gradeEq,Source.Target.typed,actual,exactLibrary,fromProof]
  exact Nat.zero_max _

theorem gradeLimit : (Source.Target.budget i).1 ≤ n-2 := by
  rw [grade]; exact usedLe _

/-- The literal WO target itself quantifies over a real. In
    particular a syntactic grade zero is not a one-sort PA result. -/
theorem twoSorts (w : Source.Target.Input n) : 2 ≤ n := by
  have ok := Z3Source.OpenWf.checked w.checked
  have form : Z3Source.Fm.wf (Z3Source.Ctx.empty n) (Bridge.WO (Formula.formula w.code)) = true :=
    (Bool.and_eq_true_iff.mp ((Bool.and_eq_true _ _).mp ok).2).1
  unfold Bridge.WO at form
  dsimp only at form
  rw [Z3Source.Fm.wf] at form
  have h : 1 < (Z3Source.Ctx.empty n).length :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp form).1
  simp only [Z3Source.Ctx.empty,List.length_replicate] at h
  exact Nat.succ_le_of_lt h

theorem acceptedGrade {p : PR 2} {d : Z3Source.Pf} {k b : Nat}
    (h : price? n p d = some (k,b)) : 2 ≤ n ∧ k ≤ n-2 := by
  rw [priceSpec] at h
  obtain ⟨w,_,_,e,_⟩ := certified n p d k b h
  have z := gradeLimit w
  rw [e] at z
  exact ⟨twoSorts w,z⟩

theorem oneSortRejected (p : PR 2) (d : Z3Source.Pf) : price? 1 p d = none := by
  rw [priceSpec,Source.Target.rejected]
  exact fun e => Nat.not_succ_le_self 1 (twoSorts (n := 1) ⟨p,d,e⟩)

theorem fixedAll (pulse : Bool) :
    Tree.Below (Source.Target.tree i pulse) (Graded.cap (n-2) (Source.Target.budget i).2 pulse) :=
  Tree.trans ((Source.Target.funded i).2.2 pulse) (Graded.gradeMono (gradeLimit i) _ _)

theorem orderAll (E : Descent.Order) (e : ∀ y x, test i.code y x = 1 ↔ E.lt y x) :
    Tree.Below (Descent.descent E) (Graded.Q (n-2) false (Source.Target.budget i).2) ∧
    ¬Tree.Below (Graded.Q (n-2) false ((Source.Target.budget i).2+1)) (Descent.descent E) := by
  have h := Tree.trans (fixedAll i false) (Graded.capQ _ _ _)
  rw [(Source.Target.orderCap i E e).1] at h
  exact ⟨h,fun bad => (Graded.increasing _ _ _).2 (Tree.trans bad h)⟩

-- Expose the price's three private wrapper fees with symbolic mode
-- first, so the kernel never has to evaluate a particular PR body.
open Quick (ht pad)
private def pick {Γ t g a} (c : Bool) (d : Check g Γ t a) :=
  if c then requests d else Quick.width d false
private def chargeAt (c : Bool) (a b : Ty) (x y : Nat) :=
  max (if c then 0 else max (ht a + 6) (pad b + 12)) (max x y)
private theorem reveal (c : Bool) (p : PR 2) : relationCost c p =
    let a := annotation (Positive.ty (Analysis.sentence p))
    let b := annotation (Positive.PreT p)
    let t := annotation Counter.Pre
    max (libraryCost c (Pure.Online.library p))
      (chargeAt c t .ground
        (chargeAt c b t (chargeAt c a b 0 (pick c (graphTail 3 p))) (pick c (guardTail 3 p)))
        (pick c (answerTail 3 p))) := rfl

theorem relationZero (p : PR 2) : relationCost true p = 0 := by
  have g : requests (graphTail 3 p) = 0 := by
    unfold graphTail
    erw [requests,adapted,tail]
  have u : requests (guardTail 3 p) = 0 := by
    simp only [guardTail,requests,Nat.max_zero]
    erw [adapted,handler]
  have a : requests (answerTail 3 p) = 0 := by
    simp only [answerTail,requests,Nat.max_zero]
    erw [adapted,response]
  simp only [reveal,chargeAt,pick,ite_true,g,u,a,exactLibrary,quota,Nat.max_zero]

theorem separated :
    (requests (proofTerm i).typed,
       3 * max (relationCost false i.code) (Quick.score (proofTerm i).typed) + 6) =
      Source.Target.budget i := by
  rw [← priceEq,price,relationZero,Nat.zero_max]
  rfl

/-- The wider envelope also works at m = 2. At an increased width
we use reader agreement for the unpulsed comparison only. -/
theorem familyAll {m H : Nat} (levels : n ≤ m) (h : fieldHeight i ≤ H) :
    Tree.Below (Source.Target.tree i false) (Graded.cap (m-2) (24*H+111) false) := by
  have g : Factor.used (Source.Target.typed i).proof ≤ m-2 := by
    rw [Source.Target.gradeEq]
    exact Nat.le_trans (gradeLimit i) (Nat.sub_le_sub_right levels 2)
  have d : guardFor (Source.Target.typed i).proof ≤ 24*H+111 := by
    rw [Source.Target.widthEq]
    exact Nat.le_trans (Source.Target.range i).2 (Nat.add_le_add_right (Nat.mul_le_mul_left 24 h) 111)
  rw [Source.Target.reader,← Native.Ask.reader (Pure.Online.library i.code) (oracle i) d]
  exact (Tier.bounded (Source.Target.typed i).proof g d).2.2.2.1

end Aperture.Tier.Native.Ask.Static
