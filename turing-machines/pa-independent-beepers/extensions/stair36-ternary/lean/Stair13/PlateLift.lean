import Stair13.Plates

namespace Stair13
open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false

structure Fits (p : Plate) (c : NativeConfig) (base : Int) : Prop where
  state : c.state = some p.q
  head : c.head = base+p.h
  ink : ∀ i : Fin 6, c.tape (base+(i.val:Int)) = p.ink i

def Outside (base : Int) (c d : NativeConfig) : Prop :=
  ∀ x, x < base ∨ base+6 ≤ x → d.tape x = c.tape x

theorem Outside.refl (base : Int) (c : NativeConfig) : Outside base c c :=
  fun _ _ => rfl

theorem Outside.trans {base : Int} {c d e : NativeConfig}
    (cd : Outside base c d) (de : Outside base d e) : Outside base c e :=
  fun x hx => (de x hx).trans (cd x hx)

theorem plateIndex_exact (p : Int) (hp : 0 ≤ p ∧ p < 6) :
    ((plateIndex p).val : Int) = p := by
  have h0 : p.toNat < 6 := by omega
  simp [plateIndex,Fin.ofNat,Nat.mod_eq_of_lt h0,Int.toNat_of_nonneg hp.1]

theorem plateStep_real {p p' : Plate} {c : NativeConfig} {base : Int} {v : Bool}
    (ok : Fits p c base) (s : plateStep p = some (p',v)) :
    Fits p' (native.step c).1 base ∧ Outside base c (native.step c).1 ∧
    (native.step c).2 = .executed v false := by
  by_cases bound : 0 ≤ p.h ∧ p.h < 6
  · cases r : nativeTable p.q (p.ink (plateIndex p.h)) with
    | none => simp [plateStep,bound,r] at s
    | some a =>
      cases nxt : a.next with
      | none => simp [plateStep,bound,r,nxt] at s
      | some q' =>
        let dst : Plate := ⟨q',Geometry.line.move a.move p.h,
          fun k => if k = plateIndex p.h then a.write else p.ink k⟩
        have s0 : (some (dst,a.marked) : Option (Plate × Bool)) = some (p',v) := by
          simpa only [plateStep,if_pos bound,r,nxt,dst] using s
        have w := Option.some.inj s0
        have g0 := congrArg Prod.fst w
        have g1 := congrArg Prod.snd w
        change dst = p' at g0
        change a.marked = v at g1
        subst p'
        subst v
        dsimp only [dst]
        have hidx := plateIndex_exact p.h bound
        have ink : c.tape c.head = p.ink (plateIndex p.h) := by
          rw [ok.head]
          exact (congrArg (fun x : Int => c.tape (base+x)) hidx.symm).trans (ok.ink _)
        have actual : native.step c =
            (⟨some q',Geometry.line.move a.move c.head,c.write a.write⟩,
              .executed a.marked false) := by
          simp [native,Machine.step,ok.state,ink,r,nxt]
        rw [actual]
        refine ⟨⟨rfl,?_,?_⟩,?_,rfl⟩
        · dsimp only
          rw [ok.head]
          cases a.move <;> simp [Geometry.line] <;> omega
        · intro i
          change c.write a.write (base+(i.val:Int)) =
            if i = plateIndex p.h then a.write else p.ink i
          by_cases e : i = plateIndex p.h
          · subst i
            rw [hidx,←ok.head]
            simp [Config.write]
          · have ne : base+(i.val:Int) ≠ c.head := by
              rw [ok.head,←hidx]
              intro z
              apply e
              apply Fin.ext
              omega
            simp [Config.write,ne,e,ok.ink]
        · intro x hx
          change c.write a.write x = c.tape x
          have ne : x ≠ c.head := by
            rw [ok.head]
            omega
          simp [Config.write,ne]
  · simp [plateStep,bound] at s

theorem plateRun_real {n : Nat} {p p' : Plate} {c : NativeConfig}
    {base : Int} {bs : List Bool} (fit : Fits p c base)
    (dat : plateRun n p = some (p',bs)) :
    Fits p' (native.advance n c) base ∧
    Outside base c (native.advance n c) ∧
    ∀ i, i < n → (native.step (native.advance i c)).2.beep = bs[i]?.getD false := by
  induction n generalizing p p' c bs with
  | zero =>
    simp [plateRun] at dat
    obtain ⟨ep,eb⟩ := dat
    subst p'
    exact ⟨fit, Outside.refl _ _, fun i hi => by omega⟩
  | succ n ih =>
    cases r : plateStep p with
    | none => simp [plateRun,r] at dat
    | some x =>
      obtain ⟨d,event⟩ := x
      obtain ⟨fd,out,ev⟩ := plateStep_real fit r
      cases b : plateRun n d with
      | none => simp [plateRun,r,b] at dat
      | some res =>
        obtain ⟨e,marks⟩ := res
        simp [plateRun,r,b] at dat
        obtain ⟨e0,e1⟩ := dat
        subst p'
        subst bs
        obtain ⟨fg,og,mg⟩ := ih fd b
        refine ⟨fg, out.trans og, ?_⟩
        intro i hi
        cases i with
        | zero => simp [Machine.advance,ev,Tick.beep]
        | succ j =>
          have bnd : j < n := by omega
          exact mg j bnd

end Stair13
