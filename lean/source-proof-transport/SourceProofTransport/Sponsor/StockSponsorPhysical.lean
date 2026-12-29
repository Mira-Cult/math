import SourceProofTransport.Sponsor.StockSponsorPortPR

/-!
**Search terms** · first visible port | retained physical controls |
exact anchored query | real graph replay | online reply-parametric split

Refine Graded.Raw.embedTrace. Each private digit is fixed *before*
the reply by the current raw instruction. At a visible boundary we
can split the entire residual tree at once for every natural reply.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Graph

open Aperture (Tree Event)
open Aperture.KB (Word)
open Aperture.Graded
open Aperture.Graded.Realize (Shows)

variable {g d : Nat} {b : Raw.Body g d} {h w v : Word}
  {s t z : Raw.Config g d} {a c : List Nat}


/-- The chronological physical word and its actual replies. In the
private case use zero on Raw and the required control digit on clock. -/
inductive Route (b : Raw.Body g d) : Raw.Config g d → Word → Raw.Config g d →
    List Nat → Prop where
  | nil (s : Raw.Config g d) : Route b s [] s []
  | hidden {x k op w t a} : Raw.visible op = false →
      Route b (step (Raw.rules b) x k 0 op) w t a →
      Route b (.run x (op::k)) ((Raw.control b op).getD 0 :: w) t a
  | ask {x k f w t a} (n : Nat) : Route b (step (Raw.rules b) x k n (.ask f)) w t a →
      Route b (.run x (.ask f::k)) (n::w) t (n::a)

namespace Route

theorem append (e : Route b s w t a) (r : Route b t v z c) :
    Route b s (w ++ v) z (a ++ c) := by
  induction e with
  | nil => exact r
  | hidden q _ ih => exact .hidden q (ih r)
  | ask n _ ih => exact .ask n (ih r)

theorem replay (e : Route b s w t a) :
    follow g d (Raw.project s) w = some (Raw.project t) := by
  induction e with
  | nil => rfl
  | @hidden x k op _ _ _ _ _ ih =>
    rw [Raw.stepMap] at ih
    exact ih
  | @ask x k f w _ _ n _ ih =>
    rw [Raw.stepMap] at ih
    exact ih

theorem traced (e : Route b s w t a) :
    ∃ es xs, Trace (Raw.rules b) Raw.sourceLabel s es t ∧
      Trace (clock g d) clockLabel (Raw.project s) xs (Raw.project t) ∧
      xs.map Event.external = es ∧ xs.length = w.length ∧
      es.flatMap Event.answers = a ∧ xs.flatMap Event.answers = a := by
  induction e with
  | nil => exact ⟨[],[],.nil _,.nil _,rfl,rfl,rfl,rfl⟩
  | @hidden x k op w t a priv _ ih =>
    obtain ⟨es,xs,r,j,he,hl,ha,hx⟩ := ih
    rw [Raw.stepMap] at j
    refine ⟨_,_,.cons (a:=0) r,.cons j,?_,congrArg Nat.succ hl,?_,?_⟩
    · rw [List.map_cons,he,Raw.retained]
    · simp [Raw.sourceLabel,priv,Event.answers,ha]
    · cases op <;> simp_all only [Raw.visible,Bool.true_eq_false,List.flatMap_cons,
        Raw.instr,clockLabel,Event.answers,List.nil_append]
  | @ask x k f w t a n _ ih =>
    obtain ⟨es,xs,r,j,he,hl,ha,hx⟩ := ih
    rw [Raw.stepMap] at j
    refine ⟨_,_,.cons (a:=n) r,.cons j,?_,congrArg Nat.succ hl,?_,?_⟩
    · rw [List.map_cons,he,Raw.retained]
    · simp only [List.flatMap_cons,ha]; rfl
    · simp only [List.flatMap_cons,hx]; rfl

theorem delivered {x} (e : Route b start w (.run x []) a) :
    Delivered d x ∧ Delivered d (Raw.erase x) := by
  obtain ⟨_,_,r,j,_⟩ := e.traced
  exact ⟨traceDelivery r (by trivial),traceDelivery j (by trivial)⟩

end Route

/-- No stream, future reply or chosen delivery is needed to expose the
boundary. The whole family uses one and the same raw stack and closure. -/
theorem pause {f : Nat → Tree Nat} (run : Shows b s (.node f)) :
    ∃ w x y k, Route b s w (.run x (.ask y::k)) [] ∧
      ∀ n, Shows b (step (Raw.rules b) x k n (.ask y)) (f n) := by
  generalize eq : Tree.node f = tree at run
  induction run with
  | done => contradiction
  | @privateStep x k op t priv _ ih =>
    obtain ⟨w,u,v,l,e,all⟩ := ih eq
    exact ⟨_,u,v,l,.hidden priv e,all⟩
  | @ask x k y u all _ =>
    cases eq
    exact ⟨[],x,y,k,.nil _,all⟩

theorem finish (run : Shows b s .leaf) :
    ∃ w x, Route b s w (.run x []) [] := by
  generalize eq : (Tree.leaf : Tree Nat) = tree at run
  induction run with
  | @done x => exact ⟨[],x,.nil _⟩
  | privateStep priv _ ih =>
    obtain ⟨w,x,e⟩ := ih eq
    exact ⟨_,x,.hidden priv e⟩
  | ask => contradiction

theorem portAt {x y k} (e : Route b start h (.run x (.ask y :: k)) a) :
    follow g d start h =
      some (.run (Raw.erase x) (.ask (Raw.erase y) :: k.map Raw.instr)) := e.replay

def port {x y k} (e : Route b start h (.run x (.ask y :: k)) a) : Port g d h :=
  ⟨_,_,_,portAt e⟩

theorem branch_exact {x y k} (e : Route b start h (.run x (.ask y :: k)) a) (n : Nat) :
    (port e).resume n = Raw.project (step (Raw.rules b) x k n (.ask y)) :=
  (Raw.stepMap b (.ask y) x k n).symm

#print axioms Route.traced
#print axioms pause
#print axioms branch_exact

end StockSponsor.Graph
