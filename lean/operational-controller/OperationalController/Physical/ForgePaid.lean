import OperationalController.Physical.ForgeAssembly
/-! Original physically metered output assembly and exact tree readout. -/


/-!
**Search terms** · exact calibrated interval below the former terminal
mark | one legal descending mark per guarded assembler instruction.
The third input to the width-zero graph is a genuine live transition.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Forge
open RichGentzen
open Aperture.Descent (Stream)
variable {g k n j : Nat}

def place (g n : Nat) : Mark g :=
  ⟨0,[0,0,n],(Graph.index_legal ..).mpr rfl⟩

theorem beneath (g n : Nat) : (place g n).Lower (Finish.floor g) := by
  rw [Mark.external]
  exact Aperture.KB.earlierExtension [g,0,0,0] n

theorem earlier : (place g j).Lower (place g n) ↔ j < n := by
  rw [Mark.external]
  simp [Aperture.KB.before,place]

inductive Event (k : Nat) where
  | core (a : Op k)
  | begin (steps : Nat)
  | instruction (s : Option State) (a : Step)

def finish : Option State → Option Tree
  | some (none,[t]) => some t
  | _ => none

def machine (k : Nat) (t : Tree) :
    (l : List Step) → Option State → Script (k-2) (Event k) Output (place (k-2) l.length)
  | [],s => .stop (t,finish s)
  | a::l,s => .tick (.instruction s a) (earlier.mpr (Nat.lt_succ_self l.length))
      (fun _ => machine k t l (s.bind a.apply))

def execute (k : Nat) (t : Tree) (v : Plan) :
    Script (k-2) (Event k) Output (Finish.floor (k-2)) :=
  .tick (.begin (script v).length) (beneath _ _) (fun _ => machine k t (script v) (some start))

def record (k : Nat) : List Step → Option State → List (Event k)
  | [],_ => []
  | a::l,s => .instruction s a :: record k l (s.bind a.apply)

theorem steps (k : Nat) (l : List Step) (s : Option State) :
    (record k l s).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

theorem acts (k : Nat) (t : Tree) (l : List Step) (s : Option State) :
    Script.Front (machine k t l s) (record k l s)
      (.stop (m:=place _ 0) (t,finish (run l s))) := by
  induction l generalizing s with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (ih _)

def trace (k : Nat) (v : Plan) :=
  Event.begin (k:=k) (script v).length :: record k (script v) (some start)

theorem issued (k : Nat) (t : Tree) (v : Plan) :
    Script.Front (execute k t v) (trace k v)
      (.stop (m:=place _ 0) (t,finish (run (script v) (some start)))) :=
  .cons (acts ..)

theorem Builds.issued {v : Plan} {u : Tree} (a : Builds v u) (k : Nat) (t : Tree) :
    Script.Front (execute k t v) (trace k v) (.stop (m:=place _ 0) (t,some u)) := by
  have h := Forge.issued k t v
  rw [a.correct] at h
  exact h

theorem Builds.count {v : Plan} {u : Tree} (a : Builds v u) (k : Nat) :
    (trace k v).length = 2*rules u + renamings v + 1 := by
  rw [trace,List.length_cons,steps,cost,length a]

#print axioms place
#print axioms earlier
#print axioms beneath
#print axioms machine
#print axioms Builds.issued
#print axioms Builds.count
end StockSponsor.Live.Gentzen.Forge



/-!
**Search terms** · paid readout of an arbitrary completed guarded
proof | generate stack instructions directly from the retained cut
tree, adding every pending weakening to every affected instruction.
Only the zero-cut case is used for delivery.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Forge
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k : Nat} {C : Br} {t : CutTree}

def sheet (C : Br) : CutTree → Plan
  | .bot => one .bot
  | .clash a b => one (.clash a b)
  | .clashE l => one (.clashE l)
  | .impossible a l => one (.impossible a l)
  | .notT a t => sheet (neg a::C) t ++ one (.notT a)
  | .notF a t => sheet (pos a::C) t ++ one (.notF a)
  | .andT a b t => sheet (pos a::pos b::C) t ++ one (.andT a b)
  | .andF a b t u => pair a b (sheet (neg a::C) t) (sheet (neg b::C) u)
  | .allT s a w t => sheet (pos (E.plug w 0 a)::C) t ++ one (.allT s a w)
  | .fresh s a n t => sheet (neg (E.plug (.p s n) 0 a)::C) t ++ one (.fresh s a n)
  | .betaT s a w t => sheet (pos (E.plug w 0 a)::C) t ++ one (.betaT s a w)
  | .betaF s a w t => sheet (neg (E.plug w 0 a)::C) t ++ one (.betaF s a w)
  | .thin D t => under D C (sheet D t)
  | .cut .. => []

theorem readout (C : Br) (h : cuts t = 0) : Builds (sheet C t) (press C t) := by
  induction t generalizing C with
  | thin D t ih => exact (ih D h).under D C
  | andF a b t u ih jh =>
    obtain ⟨p,q⟩ := Nat.add_eq_zero_iff.mp h
    exact (ih _ p).pair (jh _ q) a b
  | cut => simp [cuts] at h
  | bot | clash | clashE | impossible => rfl
  | notT a t ih | notF a t ih | andT _ a t ih | allT _ a _ t ih | fresh _ a _ t ih
    | betaT _ a _ t ih | betaF _ a _ t ih =>
    simp only [Builds,sheet,press,instructions,List.map_append]
    rw [show ∀ D, (sheet D t).map Job.read = instructions (press D t) from fun D => ih D h]
    rfl

theorem delivered (h : t.audit k C = true) (q : cuts t = 0) (main : Tree) :
    Script.Front (execute k main (sheet C t)) (trace k (sheet C t))
      (.stop (m:=place _ 0) (main,some (press C t))) ∧
    (press C t).audit k C = true ∧
    (trace k (sheet C t)).length = 2*rules (press C t) + renamings (sheet C t) + 1 :=
  ⟨(readout C q).issued k main,Printed.normal h q,(readout C q).count k⟩

#print axioms readout
#print axioms delivered
end StockSponsor.Live.Gentzen.Forge
