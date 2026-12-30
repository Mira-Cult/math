import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope
import PrimitiveDescent.Internal.PRDescentScanCore

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Aperture.KB (pack)
open Z3Source Z3Source.OpenWf
open Aperture.Graded.PrimitiveDescent.Syntax (cost leftTop)
open Aperture.Graded.PrimitiveDescent.Source (rightTop)

theorem topDepth (G : Nat) (a : Fm) :
    (decode (desc G a)).1 = Syntax.depth a := by rw [desc,decoded]

theorem lsEq (x : E) (n : Nat) :
    unary (ls x) n = (decode (decode (unary x n)).2).1 := by simp only [ls,clock_code]
theorem rsEq (x : E) (n : Nat) :
    unary (rs x) n = (decode (decode (unary x n)).2).2 := by simp only [rs,clock_code]

/- The grade-free scan obtains exactly the premise descriptors and
    annotation reserve requested by the typed structural compiler.
    It need not decide whether the input proof is well formed. -/
set_option maxHeartbeats 5000000 in
theorem scanEval (G : Nat) {c : Ctx} {p : Pf} {q : Seq} (e : infer c p = some q) :
    Eval scanner.walk (encode (proof p) 0) (snap G (cost c p) q) (fuel (proof p)) := by
  induction p generalizing c q with
  | id a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine noChild (K:=scanner) (t:=1) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,topDepth,rA]
  | botL =>
    simp only [infer,Option.some.injEq] at e
    subst q
    rw [proof]
    refine noChild (K:=scanner) (t:=2) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rB := botDSpec G N
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,rB]
  | wkL a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine singleChild (K:=scanner) (t:=3) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,rA]
  | wkR a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine singleChild (K:=scanner) (t:=4) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,rA]
  | ctrL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    rw [proof]
    refine singleChild (K:=scanner) (t:=5) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack]
  | ctrR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    subst b
    rw [proof]
    refine singleChild (K:=scanner) (t:=6) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack]
  | unfocusL r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [proof]
    refine singleChild (K:=scanner) (t:=7) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have moved : unary (moveHead D (ls X)) N = row G w :=
      moveSpec D0 (by simp only [ls,clock_code,X0,snap]) f
    simp only [scanAt,stat,cost,snap,row,rsEq,clock_code,X0,List.map_cons,pack,moved]
  | unfocusR r p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h] at e
    obtain ⟨w,f,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [proof]
    refine singleChild (K:=scanner) (t:=8) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have moved : unary (moveHead D (rs X)) N = row G w :=
      moveSpec D0 (by simp only [rs,clock_code,X0,snap]) f
    simp only [scanAt,stat,cost,snap,row,lsEq,clock_code,X0,List.map_cons,pack,moved]
  | cut u p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨wf,g,rfl⟩ := e
    obtain ⟨⟨⟨ga,gb⟩,gu⟩,gv⟩ := g
    subst a b xs ys
    rw [proof]
    refine twoChildren (K:=scanner) (t:=9) (a:=0) (by decide) (by decide) (i h) (j h2) (Aperture.Code.constEq 0 _) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,Y0,List.map_cons,pack,topDepth,rA]
  | negL p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    rw [proof]
    refine singleChild (K:=scanner) (t:=10) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rX : unary (hd (rs X)) N = desc G a := by
      simp only [clock_code,rsEq,snap,row,X0,List.map_cons,pack]
    have newD := negDSpec rX
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,newD]
  | negR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    rw [proof]
    refine singleChild (K:=scanner) (t:=11) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have lX : unary (hd (ls X)) N = desc G a := by
      simp only [clock_code,lsEq,snap,row,X0,List.map_cons,pack]
    have newD := negDSpec lX
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,topDepth,leftTop,List.head?_cons,Option.getD_some,h,lX,newD]
  | impL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs ys
    rw [proof]
    refine twoChildren (K:=scanner) (t:=12) (a:=0) (by decide) (by decide) (i h) (j h2) (Aperture.Code.constEq 0 _) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rX : unary (hd (rs X)) N = desc G a := by
      simp only [clock_code,rsEq,snap,row,X0,List.map_cons,pack]
    have lY : unary (hd (ls Y)) N = desc G b := by
      simp only [clock_code,lsEq,snap,row,Y0,List.map_cons,pack]
    have newD := impDSpec rX lY
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,Y0,List.map_cons,pack,topDepth,leftTop,rightTop,List.head?_cons,Option.getD_some,h,h2,rX,lY,newD]
  | impR p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,Option.some.injEq] at e
    subst q
    rw [proof]
    refine singleChild (K:=scanner) (t:=13) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have lX : unary (hd (ls X)) N = desc G a := by
      simp only [clock_code,lsEq,snap,row,X0,List.map_cons,pack]
    have rX : unary (hd (rs X)) N = desc G b := by
      simp only [clock_code,rsEq,snap,row,X0,List.map_cons,pack]
    have newD := impDSpec lX rX
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,topDepth,leftTop,rightTop,List.head?_cons,Option.getD_some,h,lX,rX,newD]
  | andL1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine singleChild (K:=scanner) (t:=14) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    have lX : unary (hd (ls X)) N = desc G a := by
      simp only [clock_code,lsEq,snap,row,X0,List.map_cons,pack]
    have newD := andDSpec lX rA
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,topDepth,leftTop,List.head?_cons,Option.getD_some,h,rA,lX,newD]
  | andL2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨b,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine singleChild (K:=scanner) (t:=15) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    have lX : unary (hd (ls X)) N = desc G b := by
      simp only [clock_code,lsEq,snap,row,X0,List.map_cons,pack]
    have newD := andDSpec rA lX
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,topDepth,leftTop,List.head?_cons,Option.getD_some,h,rA,lX,newD]
  | andR p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h,h2] at e
    rcases ys2 with _|⟨b,ys2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    rw [proof]
    refine twoChildren (K:=scanner) (t:=16) (a:=0) (by decide) (by decide) (i h) (j h2) (Aperture.Code.constEq 0 _) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rX : unary (hd (rs X)) N = desc G a := by
      simp only [clock_code,rsEq,snap,row,X0,List.map_cons,pack]
    have rY : unary (hd (rs Y)) N = desc G b := by
      simp only [clock_code,rsEq,snap,row,Y0,List.map_cons,pack]
    have newD := andDSpec rX rY
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,Y0,List.map_cons,pack,topDepth,rightTop,List.head?_cons,Option.getD_some,h,h2,rX,rY,newD]
  | orL p l i j =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases inputs (infer c l) with h2|⟨xs2,ys2,h2⟩
    · simp [infer,h2] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h,h2] at e
    rcases xs2 with _|⟨b,xs2⟩
    · simp [infer,h,h2] at e
    simp only [infer,h,h2,needed,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    obtain ⟨gx,gy⟩ := g
    subst xs2 ys2
    rw [proof]
    refine twoChildren (K:=scanner) (t:=17) (a:=0) (by decide) (by decide) (i h) (j h2) (Aperture.Code.constEq 0 _) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have lX : unary (hd (ls X)) N = desc G a := by
      simp only [clock_code,lsEq,snap,row,X0,List.map_cons,pack]
    have lY : unary (hd (ls Y)) N = desc G b := by
      simp only [clock_code,lsEq,snap,row,Y0,List.map_cons,pack]
    have newD := orDSpec lX lY
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,Y0,List.map_cons,pack,topDepth,leftTop,List.head?_cons,Option.getD_some,h,h2,lX,lY,newD]
  | orR1 b p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine singleChild (K:=scanner) (t:=18) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    have rX : unary (hd (rs X)) N = desc G a := by
      simp only [clock_code,rsEq,snap,row,X0,List.map_cons,pack]
    have newD := orDSpec rX rA
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,topDepth,rightTop,List.head?_cons,Option.getD_some,h,rA,rX,newD]
  | orR2 a p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨b,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine singleChild (K:=scanner) (t:=19) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    have rX : unary (hd (rs X)) N = desc G b := by
      simp only [clock_code,rsEq,snap,row,X0,List.map_cons,pack]
    have newD := orDSpec rA rX
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,topDepth,rightTop,List.head?_cons,Option.getD_some,h,rA,rX,newD]
  | allL s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases xs with _|⟨a,xs⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    rw [proof]
    refine singleChild (K:=scanner) (t:=20) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sortEq : unary (left D) N = s.level := by simp only [clock_code,D0]
    have rA : unary (describe (left (right D))) N = desc G z :=
      describeSpec G (by simp only [clock_code,D0])
    have rQ := qDepthSpec sortEq (depthOf rA)
    have rD := allDSpec sortEq rA
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,descSubst,rQ,rD]
  | allR s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    rw [ge] at h
    rw [proof]
    refine singleChild (K:=scanner) (t:=21) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sortEq : unary (left D) N = s.level := by simp only [clock_code,D0]
    have rA : unary (describe (left (right D))) N = desc G z :=
      describeSpec G (by simp only [clock_code,D0])
    have rQ := qDepthSpec sortEq (depthOf rA)
    have rD := allDSpec sortEq rA
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,mapLift,Seq.lift,rQ,rD]
  | exR s z u p i =>
    rcases inputs (infer c p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    rcases ys with _|⟨a,ys⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ga,rfl⟩ := e
    subst a
    rw [proof]
    refine singleChild (K:=scanner) (t:=22) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sortEq : unary (left D) N = s.level := by simp only [clock_code,D0]
    have rA : unary (describe (left (right D))) N = desc G z :=
      describeSpec G (by simp only [clock_code,D0])
    have rQ := qDepthSpec sortEq (depthOf rA)
    have rD := exDSpec sortEq rA
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,descSubst,rQ,rD]
  | exL s z l p i =>
    rcases inputs (infer (c.push s) p) with h|⟨xs,ys,h⟩
    · simp [infer,h] at e
    simp only [infer,h,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,ge,rfl⟩ := e
    rw [ge] at h
    rw [proof]
    refine singleChild (K:=scanner) (t:=23) (a:=0) (by decide) (by decide) (by decide) (i h) (Aperture.Code.constEq 0 _) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sortEq : unary (left D) N = s.level := by simp only [clock_code,D0]
    have rA : unary (describe (left (right D))) N = desc G z :=
      describeSpec G (by simp only [clock_code,D0])
    have rQ := qDepthSpec sortEq (depthOf rA)
    have rD := exDSpec sortEq rA
    simp only [scanAt,stat,cost,snap,row,lsEq,rsEq,clock_code,X0,List.map_cons,pack,mapLift,Seq.lift,rQ,rD]
  | comp s x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine noChild (K:=scanner) (t:=24) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sortEq : unary (left D) N = s.level := by simp only [clock_code,D0]
    have eQ := eqDepthSpec sortEq
    have rA : unary (right D) N = form x := by simp only [clock_code,D0]
    have di := describeSpec G rA
    have dc := compDSpec G sortEq rA
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,topDepth,eQ,di,dc]
  | ext s =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine noChild (K:=scanner) (t:=25) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sQ : unary (inc D) N = (SortTy.set s).level := by rw [Aperture.Code.incEq,D0];rfl
    have eQ := eqDepthSpec sQ
    have de := extDSpec G D0
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,eQ,de]
  | ind x =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine noChild (K:=scanner) (t:=26) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rA := describeSpec G D0
    have di := indDSpec G D0
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,topDepth,rA,di]
  | eqRefl s u =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine noChild (K:=scanner) (t:=27) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sortEq : unary (left D) N = s.level := by simp only [clock_code,D0]
    have eQ := eqDepthSpec sortEq
    have dr := eqDSpec G u u sortEq
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,eQ,dr]
  | eqSubst s u w z =>
    simp only [infer,needed,Bool.and_eq_true,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine noChild (K:=scanner) (t:=28) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have sortEq : unary (left D) N = s.level := by simp only [clock_code,D0]
    have eQ := eqDepthSpec sortEq
    have rA : unary (describe (right (right (right D)))) N = desc G z :=
      describeSpec G (by simp only [clock_code,D0])
    have dr := eqDSpec G u w sortEq
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,topDepth,descSubst,eQ,rA,dr]
  | pa a =>
    simp only [infer,needed,Option.some.injEq] at e
    obtain ⟨g,rfl⟩ := e
    rw [proof]
    refine noChild (K:=scanner) (t:=29) (a:=0) (by decide) (by decide) ?_
    refine finishScan ?_
    intro D X Y N D0 X0 Y0
    have rp := arithmeticDSpec G D0
    simp only [scanAt,stat,singleton,cost,snap,row,clock_code,List.map_cons,List.map_nil,pack,rp]

def scan (x : E) := run scanner.walk (four x) (pair x (constant 0))

theorem scanSpec (G : Nat) {c : Ctx} {p : Pf} {q : Seq} {x : E} {s : Nat}
    (e : infer c p = some q) (h : unary x s = proof p) :
    unary (scan x) s = snap G (cost c p) q :=
  runSpec (scanEval G e) (by simp only [clock_code,h]) (by simp only [clock_code,h])

#print axioms scanSpec

end Aperture.Graded.PrimitiveDescent.Walk