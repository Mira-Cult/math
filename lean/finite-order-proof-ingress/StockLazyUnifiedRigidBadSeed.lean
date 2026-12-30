
import StockLazyUnifiedRigidBadPair
import StockLazyUnifiedRigidReader

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job compile)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)
open StockArithmeticTerminal (bad badRoof badCons)

def selectedType (a b : Form) (right : Bool) : Ty :=
  if right then V b else V a

def choosePairCode (G : List Ty) (a b : Form) (right : Bool) :
    HCode (Pair (V a) (V b)::N (selectedType a b right)::G) (choosePairBody right) .ground := by
  cases right
  · exact .bind (.lam (.lam (.call (a:=N (V a)) rfl rfl)))
      (.call (a:=Ty.arr (P (V a)) (.arr (P (V b)) .ground)) rfl rfl)
  · exact .bind (.lam (.lam (.call (a:=N (V b)) rfl rfl)))
      (.call (a:=Ty.arr (P (V a)) (.arr (P (V b)) .ground)) rfl rfl)

def badTerm : Form → Pgm
  | .conj a b =>
      if bad b then .bind (badTerm b) (.lam (choosePairBody true))
      else .bind (badTerm a) (.lam (choosePairBody false))
  | _ => .lam (.ret 0)

def preseedCost : Form → Nat
  | .conj a b => (if bad b then preseedCost b else preseedCost a)+2
  | _ => 1

theorem badLeftWhen {a b : Form} (h : bad (.conj a b) = true) (er : ¬ bad b = true) :
    bad a = true := by
  have z : bad b = false := Bool.eq_false_iff.mpr er
  simpa [bad,z] using h

def badTermCode (G : List Ty) (a : Form) (h : bad a = true) : HCode G (badTerm a) (N (V a)) := by
  cases a
  case bot => exact .lam (.ret rfl)
  case eq x y => exact .lam (.ret rfl)
  case conj a b =>
    by_cases picked : bad b = true
    · simp only [badTerm,V,picked,ite_true]
      exact .bind (badTermCode G b picked) (.lam (choosePairCode G a b true))
    · have z := badLeftWhen h picked
      simp only [badTerm,V,picked]
      exact .bind (badTermCode G a z) (.lam (choosePairCode G a b false))
  all_goals contradiction
termination_by structural a

theorem badTermQuiet (a : Form) : QuietCode (badTerm a) := by
  cases a
  case conj a b =>
    by_cases picked : bad b = true
    · simp only [badTerm,picked,ite_true]
      exact .bind (badTermQuiet b) (.lam (.bind (.lam (.lam (.call _ _))) (.call _ _)))
    · simp only [badTerm,picked]
      exact .bind (badTermQuiet a) (.lam (.bind (.lam (.lam (.call _ _))) (.call _ _)))
  all_goals exact .lam (.ret _)
termination_by structural a

theorem badTermActual (a : Form) (ρ : Env) (g : Aperture.Descent.Stream) :
    Actual g (.run (badTerm a) ρ) (badSeat a ρ) (List.replicate (preseedCost a) .tick) := by
  cases a
  case conj a b =>
    by_cases picked : bad b = true
    · simp only [badTerm,preseedCost,badSeat,picked,ite_true,forkSeat]
      have stop := Actual.bind (badTermActual b ρ g)
        (Actual.lam (b:=choosePairBody true) (ρ:=extend (badSeat b ρ) ρ))
      change Actual g _ _ (List.replicate 1 .tick ++ List.replicate (preseedCost b) .tick ++ List.replicate 1 .tick) at stop
      simpa only [List.replicate_append_replicate,Nat.add_comm 1 (preseedCost b),Nat.add_assoc] using stop
    · simp only [badTerm,preseedCost,badSeat,picked,Bool.false_eq_true,ite_false,forkSeat]
      have stop := Actual.bind (badTermActual a ρ g)
        (Actual.lam (b:=choosePairBody false) (ρ:=extend (badSeat a ρ) ρ))
      change Actual g _ _ (List.replicate 1 .tick ++ List.replicate (preseedCost a) .tick ++ List.replicate 1 .tick) at stop
      simpa only [List.replicate_append_replicate,Nat.add_comm 1 (preseedCost a),Nat.add_assoc] using stop
  all_goals exact .lam
termination_by structural a

def closeSeed : Frame → Pgm → Pgm
  | [],e => e
  | r::F,e =>
    match r.sign with
    | .pos _ => e -- not admitted as a bad roof
    | .neg a => closeSeed F (.bind (badTerm a) e)

def closeSeedCode (F : Frame) (ok : badRoof (bracket F) = true)
    {e : Pgm} {a : Ty} (d : HCode (layout F) e a) : HCode [] (closeSeed F e) a := by
  cases F with
  | nil => exact d
  | cons row rest =>
    rcases row with ⟨r,s⟩
    cases s with
    | pos a =>
      have refused := StockArithmeticTerminal.badPositive ok a (by simp [StockIndexedCutTree.ITree.bracket_cons])
      exact False.elim refused
    | neg a =>
      have fit : bad a = true ∧ badRoof (bracket rest) = true := by
        simpa [StockIndexedCutTree.ITree.bracket_cons,badRoof,StockArithmeticTerminal.badRow] using ok
      exact closeSeedCode rest fit.2 (.bind (badTermCode (layout rest) a fit.1) d)
termination_by structural F

theorem closeSeedQuiet (F : Frame) (e : Pgm) (q : QuietCode e) : QuietCode (closeSeed F e) := by
  induction F generalizing e with
  | nil => exact q
  | cons row rest ih =>
    rcases row with ⟨r,s⟩
    cases s with
    | pos a => exact q
    | neg a => exact ih _ (.bind (badTermQuiet a) q)

def pureBadS {F : Frame} (ok : badRoof (bracket F) = true) (p : Body F) (q : QuietCode p.1) :
    Reader.Typed [] (.app (.app (compile (closeSeed F p.1)) Aperture.Pure.Online.zero)
      (.lam (.lam (.var 1)))) Reader.J := by
  exact .app (.app (Reader.retype Reader.J Reader.J (closeSeedCode F ok p.2) (closeSeedQuiet F p.1 q))
    Reader.churchZero) (.lam (.lam (.var rfl)))


def seedCap : Frame → Env → Env
  | [],ρ => ρ
  | r::F,ρ =>
    let older := seedCap F ρ
    match r.sign with
    | .neg a => extend (badSeat a older) older
    | .pos _ => older

def seedTicks : Frame → Nat
  | [] => 0
  | r::F =>
    match r.sign with
    | .neg a => seedTicks F+(preseedCost a+1)
    | .pos _ => seedTicks F

theorem seedExec (F : Frame) (h : badRoof (bracket F) = true) (e : Pgm) (ρ : Env) :
    Ingress (seedTicks F) (.run (closeSeed F e) ρ) (.run e (seedCap F ρ)) := by
  induction F generalizing e with
  | nil => intro g r m p; exact p
  | cons row rest ih =>
    rcases row with ⟨r,s⟩
    cases s with
    | pos a =>
      exact False.elim (StockArithmeticTerminal.badPositive h a (by simp [StockIndexedCutTree.ITree.bracket_cons]))
    | neg a =>
      have good : bad a = true ∧ badRoof (bracket rest) = true := by
        simpa [StockIndexedCutTree.ITree.bracket_cons,badRoof,StockArithmeticTerminal.badRow] using h
      let env := seedCap rest ρ
      have head := ih good.2 (.bind (badTerm a) e)
      have body : Ingress (preseedCost a+1) (.run (.bind (badTerm a) e) env)
          (.run e (extend (badSeat a env) env)) := by
        intro stream result marks tail
        have replay := Actual.bind (badTermActual a env stream) tail
        change Actual stream _ _ (List.replicate 1 .tick ++ List.replicate (preseedCost a) .tick ++ marks) at replay
        simpa only [← List.append_assoc,List.replicate_append_replicate,Nat.add_comm 1 (preseedCost a)] using replay
      exact head.thenDo body

theorem readSeedCap (F : Frame) (h : badRoof (bracket F) = true) (ρ : Env)
    {r : Role} {a : Form} (read : Read F r (neg a)) :
    ∃ earlier : Env, seedCap F ρ read.slot = badSeat a earlier := by
  induction F generalizing r a with
  | nil => have impossible := read.hit; simp at impossible
  | cons row rest ih =>
    rcases row with ⟨r,s⟩
    cases s with
    | pos a =>
      exact False.elim (StockArithmeticTerminal.badPositive h a (by simp [StockIndexedCutTree.ITree.bracket_cons]))
    | neg f =>
      have good : bad f = true ∧ badRoof (bracket rest) = true := by
        simpa [StockIndexedCutTree.ITree.bracket_cons,badRoof,StockArithmeticTerminal.badRow] using h
      rcases read with ⟨i,hit⟩
      cases i with
      | zero =>
        have e : f = a := congrArg (fun x : Row => x.sign) (Option.some.inj hit) |> RichGentzen.Signed.neg.inj
        subst f
        exact ⟨seedCap rest ρ,rfl⟩
      | succ i =>
        exact ih good.2 ⟨i,hit⟩

#print axioms seedExec
#print axioms readSeedCap
#print axioms badTermCode
#print axioms badTermActual
#print axioms closeSeedCode
#print axioms pureBadS
end Aperture.Tier.RigidLazyCompiler
