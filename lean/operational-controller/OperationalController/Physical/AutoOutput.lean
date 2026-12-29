import OperationalController.Physical.AutoCore
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open StockLogicalBase (embed)
open Shift (reserve)
open Online
open Aperture.Descent (Stream)
open Aperture.Bridge (PR)
variable {k n : Nat} {i d : Input k} {o : Stream}
namespace Dock

theorem deliveredOutput (i : Input k) (p : PR 2) (u : CutTree) (j a : Input k)
    (h : cuts u = 0) (o : Stream) :
    let t := put i p u (embed a.result)
    (suffix i p u j (some a)).result o = (j.result,some (press (goal i p u) t)) ∧
    (suffix i p u j (some a)).terminal o = Forge.place _ 0 := by
  dsimp only
  have clear : cuts (put i p u (embed a.result)) = 0 := by
    rw [count,Printed.clear,h]
  have c := (Forge.readout (goal i p u) clear).issued k j.result
  have q := (suffixLog i p u j (some a)).join
    ((secondLog i p u j.result a).join (c.relabeled Event.write))
  exact ⟨q.result o,q.terminal_eq o⟩

#print axioms deliveredOutput
end Dock

namespace Strategy
variable (f : Strategy i) {v : Window d} {r : Receipt v.job.1}

theorem outputChecked (a : v.Executed o n r) :
    (press (Dock.goal i v.job.1.code (f.archive r.tape))
      (Dock.put i v.job.1.code (f.archive r.tape) (embed r.arithmetic.result))).audit k
      (Cover.boundary (reserve i) v.job.1.code (sample o (n+2))) = true := by
  have h : (embed r.arithmetic.result).audit k r.arithmetic.goal = true := by
    rw [CutTree.audit,StockLogicalBase.embed_check]
    exact r.arithmetic.audited
  have q := Dock.checked a (f.saved r.tape) h
  have c : cuts (Dock.put i v.job.1.code (f.archive r.tape) (embed r.arithmetic.result)) = 0 := by
    rw [Dock.count,Printed.clear,(f.saved r.tape).2]
  let t := press (Dock.goal i v.job.1.code (f.archive r.tape))
    (Dock.put i v.job.1.code (f.archive r.tape) (embed r.arithmetic.result))
  have h₃ : t.audit k (Dock.goal i v.job.1.code (f.archive r.tape)) = true :=
    Printed.normal q c
  have e := (Dock.recoverable a (f.saved r.tape)).2.2.2.2
  exact Eq.mp (congrArg (fun C => t.audit k C = true) e) h₃

theorem actualOutput (a : v.Executed o n r) :
    let u := f.archive r.tape
    let j := r.arithmetic
    let w := Dock.put i v.job.1.code u (embed j.result)
    (f.machine v).result o =
      ((v.slot.doneAt r).result,some (press (Dock.goal i v.job.1.code u) w)) ∧
    (f.machine v).terminal o = Forge.place _ 0 ∧
    (press (Dock.goal i v.job.1.code u) w).audit k
      (Cover.boundary (reserve i) v.job.1.code (sample o (n+2))) = true := by
  obtain ⟨_,e,z⟩ := f.assembled a
  have q := Dock.deliveredOutput i v.job.1.code (f.archive r.tape) (v.slot.doneAt r)
    r.arithmetic (f.saved r.tape).2 o
  exact ⟨e.trans q.1,z.trans q.2,f.outputChecked a⟩

#print axioms outputChecked
#print axioms actualOutput
end Strategy

namespace Auto
theorem genuineResult (i : Input k) (o : Stream) :
    ((compile i).code.result o).1.audit k i.goal = true := by
  rw [compile]
  cases Window.select i with
  | none =>
    change ((localOnly i).code.result o).1.audit k i.goal = true
    rw [(unroll i).result o]
    exact i.audited
  | some v =>
    obtain ⟨n,r,a⟩ := v.execute o
    change ((Strategy.revised v).machine v |>.result o).1.audit k i.goal = true
    rw [((Strategy.revised v).actualOutput a).1]
    exact a.answers.2.2.2.2.1
#print axioms genuineResult
end Auto
end StockSponsor.Live.Gentzen.Bare
