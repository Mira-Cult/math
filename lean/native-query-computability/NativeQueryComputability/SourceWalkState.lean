import NativeQueryComputability.SourceWalkSyntax
import NativeQueryComputability.SourceAxiomEvents

/-! The actual Stock proof traversal's numeric state. Every source
call has a finite syntax context, frame-address history and finite
antecedent/succedent occurrence addresses. -/
namespace NativeQuery.SourceWalkState
open Z3Source Aperture.Tier.Source
open NativeQuery.ComputableSourceWalk
open NativeQuery.FrameAddressMachine (History Represents)
open NativeQuery.SourcePortMachine
open Aperture.ComputabilityBridge.CanonicalStockCoding
open Aperture.ComputabilityBridge
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

abbrev Env := Ctx×History×List Nat×List Nat

def up (n : Nat) (xs : List Nat) := xs.map (fun x=>x+n)
def top (xs : List Nat) := xs.headD 0
def duplicate (xs : List Nat) := top xs::xs
def shift (n : Nat) (h : History) := List.replicate n (0,0)++h
def enterSort (s : Nat) (h : History) := if s=0 then (1,0)::h else (2,s-1)::h
def sortSize (s : Nat) := if s=0 then 1 else 2
def sortCode (s : Nat) : SortTy := (Encodable.decode (α:=SortTy) s).getD .nat

def firstState (p : Env) (n : Nat) : Env :=
  let c:=p.1; let h:=p.2.1; let l:=p.2.2.1; let k:=p.2.2.2
  let t:=rule n; let z:=data n; let s:=(Aperture.Batch.decode z).1
  if t=3 then (c,h,l.tail,k) else
  if t=4 then (c,h,l,k.tail) else
  if t=5 then (c,h,duplicate l,k) else
  if t=6 then (c,h,l,duplicate k) else
  if t=7 then (c,h,moveFront z l,k) else
  if t=8 then (c,h,l,moveFront z k) else
  if t=9 then (c,shift 1 h,up 1 l,0::up 1 k) else
  if t=10 then (c,h,l.tail,top l::k) else
  if t=11 then (c,shift 1 h,0::up 1 l,up 1 k.tail) else
  if t=12 then (c,shift 1 h,up 1 l.tail,0::up 1 k) else
  if t=13 then (c,shift 2 h,1::up 2 l,0::up 2 k.tail) else
  if t=14 then (c,shift 2 h,1::up 2 l.tail,up 2 k) else
  if t=15 then (c,shift 2 h,0::up 2 l.tail,up 2 k) else
  if t=16 then (c,shift 1 h,up 1 l,0::up 1 k.tail) else
  if t=17 then (c,shift 1 h,0::up 1 l.tail,up 1 k) else
  if t=18 ∨ t=19 then (c,shift 1 h,up 1 l,0::up 1 k.tail) else
  if t=20 then let m:=if s=0 then 2 else 1; (c,shift m h,0::up m l.tail,up m k) else
  if t=22 then (c,shift 1 h,up 1 l,0::up 1 k.tail) else
  if t=21 then (c.push (sortCode s),shift 1 (enterSort s h),up (sortSize s+1) l,0::up (sortSize s+1) k.tail) else
  if t=23 then (c.push (sortCode s),shift 1 (enterSort s h),0::up (sortSize s+1) l.tail,up (sortSize s+1) k) else p

def secondState (p : Env) (n : Nat) : Env :=
  let c:=p.1; let h:=p.2.1; let l:=p.2.2.1; let k:=p.2.2.2
  let t:=rule n
  if t=9 then (c,shift 1 h,0::up 1 l,up 1 k) else
  if t=12 then (c,shift 2 h,0::up 2 l.tail,up 2 k) else
  if t=16 then (c,shift 2 h,up 2 l,0::up 2 k.tail) else
  if t=17 then (c,shift 2 h,0::up 2 l.tail,up 2 k) else p

theorem upPrim : Primrec₂ up :=
  Primrec₂.mk (Primrec.list_map Primrec.snd ((Primrec.nat_add.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂))
theorem topPrim : Primrec top :=
  ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)).of_eq fun xs=>by cases xs <;> rfl
theorem duplicatePrim : Primrec duplicate := Primrec.list_cons.comp topPrim Primrec.id
theorem shiftPrim : Primrec₂ shift := by
  have hr : Primrec (fun p : Nat×History=>Nat.rec (motive:=fun _=>History) p.2 (fun _ s=>(0,0)::s) p.1) :=
    Primrec.nat_rec' Primrec.fst Primrec.snd ((Primrec.list_cons.comp (Primrec.const (0,0)) (Primrec.snd.comp Primrec.snd)).to₂)
  refine Primrec₂.mk (hr.of_eq fun p=>?_)
  induction p.1 with
  | zero=>rfl
  | succ n ih=>simp [shift,List.replicate_succ,ih]
theorem enterSortPrim : Primrec₂ enterSort :=
  Primrec₂.mk (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.list_cons.comp (Primrec.const (1,0)) Primrec.snd)
    (Primrec.list_cons.comp ((Primrec.const 2).pair (Primrec.pred.comp Primrec.fst)) Primrec.snd))
theorem sortSizePrim : Primrec sortSize := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 2)
theorem sortCodePrim : Primrec sortCode :=
  Primrec.option_casesOn Primrec.decode (Primrec.const .nat) Primrec₂.right

-- Compositional local state actions. All are PR because they only
-- inspect the actual constructor number and its sort payload.
theorem firstStatePrim : Primrec₂ firstState := by
  let X := Env×Nat
  let p : Primrec (fun p:X=>p.1) := Primrec.fst
  let n : Primrec (fun p:X=>p.2) := Primrec.snd
  let c := Primrec.fst.comp p
  let h := Primrec.fst.comp (Primrec.snd.comp p)
  let l := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp p))
  let k := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp p))
  let t := rulePrim.comp n
  let z := dataPrim.comp n
  let s := firstPrim.comp z
  let test (i:Nat) := Primrec.eq.comp t (Primrec.const i)
  let tl {f : X→List Nat} (hf : Primrec f) := Primrec.list_tail.comp hf
  let atTop {f : X→List Nat} (hf : Primrec f) := topPrim.comp hf
  let add {f : X→Nat} {xs : X→List Nat} (hf : Primrec f) (hx : Primrec xs) := Primrec.list_cons.comp hf hx
  let U (i : Nat) {f : X→List Nat} (hf : Primrec f) := upPrim.comp (Primrec.const i) hf
  let H (i : Nat) := shiftPrim.comp (Primrec.const i) h
  let hz0 : Primrec (fun _ : X=>0) := Primrec.const 0
  let hz1 : Primrec (fun _ : X=>1) := Primrec.const 1
  let m := Primrec.ite (Primrec.eq.comp s hz0) (Primrec.const 2) hz1
  have cs := pushPrim.comp c (sortCodePrim.comp s)
  have hs := shiftPrim.comp hz1 (enterSortPrim.comp s h)
  have sz := Primrec.succ.comp (sortSizePrim.comp s)
  let state {c' : X→Ctx} {h' : X→History} {l' k' : X→List Nat}
      (hc : Primrec c') (hh : Primrec h') (hl : Primrec l') (hk : Primrec k') := hc.pair (hh.pair (hl.pair hk))
  exact Primrec₂.mk (Primrec.ite (test 3) (state c h (tl l) k)
    (Primrec.ite (test 4) (state c h l (tl k))
      (Primrec.ite (test 5) (state c h (duplicatePrim.comp l) k)
        (Primrec.ite (test 6) (state c h l (duplicatePrim.comp k))
          (Primrec.ite (test 7) (state c h (moveFrontPrim.comp z l) k)
            (Primrec.ite (test 8) (state c h l (moveFrontPrim.comp z k))
              (Primrec.ite (test 9) (state c (H 1) (U 1 l) (add hz0 (U 1 k)))
                (Primrec.ite (test 10) (state c h (tl l) (add (atTop l) k))
                  (Primrec.ite (test 11) (state c (H 1) (add hz0 (U 1 l)) (U 1 (tl k)))
                    (Primrec.ite (test 12) (state c (H 1) (U 1 (tl l)) (add hz0 (U 1 k)))
                      (Primrec.ite (test 13) (state c (H 2) (add hz1 (U 2 l)) (add hz0 (U 2 (tl k))))
                        (Primrec.ite (test 14) (state c (H 2) (add hz1 (U 2 (tl l))) (U 2 k))
                          (Primrec.ite (test 15) (state c (H 2) (add hz0 (U 2 (tl l))) (U 2 k))
                            (Primrec.ite (test 16) (state c (H 1) (U 1 l) (add hz0 (U 1 (tl k))))
                              (Primrec.ite (test 17) (state c (H 1) (add hz0 (U 1 (tl l))) (U 1 k))
                                (Primrec.ite ((test 18).or (test 19)) (state c (H 1) (U 1 l) (add hz0 (U 1 (tl k))))
                                  (Primrec.ite (test 20) (state c (shiftPrim.comp m h) (add hz0 (upPrim.comp m (tl l))) (upPrim.comp m k))
                                    (Primrec.ite (test 22) (state c (H 1) (U 1 l) (add hz0 (U 1 (tl k))))
                                      (Primrec.ite (test 21) (state cs hs (upPrim.comp sz l) (add hz0 (upPrim.comp sz (tl k))))
                                        (Primrec.ite (test 23) (state cs hs (add hz0 (upPrim.comp sz (tl l))) (upPrim.comp sz k)) p))))))))))))))))))))

theorem secondStatePrim : Primrec₂ secondState := by
  let X := Env×Nat
  let p : Primrec (fun p:X=>p.1) := Primrec.fst
  let n : Primrec (fun p:X=>p.2) := Primrec.snd
  let c := Primrec.fst.comp p
  let h := Primrec.fst.comp (Primrec.snd.comp p)
  let l := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp p))
  let k := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp p))
  let t := rulePrim.comp n
  let test (i:Nat) := Primrec.eq.comp t (Primrec.const i)
  let tl {f : X→List Nat} (hf : Primrec f) := Primrec.list_tail.comp hf
  let add0 {xs : X→List Nat} (hx : Primrec xs) := Primrec.list_cons.comp (Primrec.const 0) hx
  let U (i : Nat) {f : X→List Nat} (hf : Primrec f) := upPrim.comp (Primrec.const i) hf
  let H (i : Nat) := shiftPrim.comp (Primrec.const i) h
  let state (i : Nat) {l' k' : X→List Nat} (hl : Primrec l') (hk : Primrec k') := c.pair ((H i).pair (hl.pair hk))
  exact Primrec₂.mk (Primrec.ite (test 9) (state 1 (add0 (U 1 l)) (U 1 k))
    (Primrec.ite (test 12) (state 2 (add0 (U 2 (tl l))) (U 2 k))
      (Primrec.ite (test 16) (state 2 (U 2 l) (add0 (U 2 (tl k))))
        (Primrec.ite (test 17) (state 2 (add0 (U 2 (tl l))) (U 2 k)) p))))

#print axioms firstStatePrim
#print axioms secondStatePrim
end NativeQuery.SourceWalkState
