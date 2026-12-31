import NativeQueryComputability.SourceStabilityEvents
import NativeQueryComputability.SourceTypeRename

/-! Compositional computability lemmas for source event templates.
Functions of arbitrary primitively-codable input can be composed
without manually building a numerical tuple at each rule. -/
namespace NativeQuery.SourceEventComputable
open Aperture.Tier (Ty)
open Aperture.Tier.Source
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents
open NativeQuery.SourceStabilityEvents NativeQuery.SourceTypeRename
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceSignatureComputable
open NativeQuery.AddressedTypeCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

variable {X : Type} [Primcodable X]

theorem eventC {t : X→Nat} {a b : X→RawOperand} {i j k : X→Nat}
    (ht : Computable t) (ha : Computable a) (hb : Computable b) (hi : Computable i) (hj : Computable j) (hk : Computable k) :
    Computable (fun x=>event (t x) (a x) (b x) (i x) (j x) (k x)) :=
  ht.pair (ha.pair (hb.pair (hi.pair (hj.pair hk))))

theorem directC {a : X→Ty} (ha : Computable a) : Computable (fun x=>direct (a x)) :=
  Computable.option_some.comp (ha.pair (Computable.const none))

theorem specOperandComp : Computable₂ specOperand :=
  Computable₂.mk (((Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.option_some.comp (Primrec.snd.pair (Primrec.const none)))
    (Primrec.option_some.comp (Primrec.snd.pair (Primrec.option_some.comp (Primrec.pred.comp Primrec.fst))))).of_eq fun p=>by cases p.1 <;> rfl).to_comp)

theorem specOperandC {j : X→Nat} {a : X→Ty} (hj : Computable j) (ha : Computable a) :
    Computable (fun x=>specOperand (j x) (a x)) := specOperandComp.comp hj ha

theorem oneC {e : X→Event} (he : Computable e) : Computable (fun x=>[e x]) :=
  Computable.list_cons.comp he (Computable.const [])

theorem callC {i j : X→Nat} (hi : Computable i) (hj : Computable j) : Computable (fun x=>callE (i x) (j x)) :=
  oneC (eventC (Computable.const 4) (Computable.const none) (Computable.const none) hi hj (Computable.const 0))

theorem retC {a : X→Ty} {i : X→Nat} (ha : Computable a) (hi : Computable i) : Computable (fun x=>retE (a x) (i x)) :=
  oneC (eventC (Computable.const 0) (directC ha) (Computable.const none) hi (Computable.const 0) (Computable.const 0))

theorem lamC {a b : X→Ty} {es : X→Events} (ha : Computable a) (hb : Computable b) (he : Computable es) :
    Computable (fun x=>lamE (a x) (b x) (es x)) :=
  Computable.list_concat.comp he (eventC (Computable.const 1) (directC ha) (directC hb) (Computable.const 0) (Computable.const 0) (Computable.const 0))

theorem bindC {a b : X→Ty} {es fs : X→Events} (ha : Computable a) (hb : Computable b) (he : Computable es) (hf : Computable fs) :
    Computable (fun x=>bindE (a x) (b x) (es x) (fs x)) :=
  Computable.list_concat.comp (Computable.list_append.comp he hf)
    (eventC (Computable.const 5) (directC ha) (directC hb) (Computable.const 0) (Computable.const 0) (Computable.const 0))

theorem specC {j : X→Nat} {a b : X→Ty} {es : X→Events}
    (hj : Computable j) (ha : Computable a) (hb : Computable b) (he : Computable es) :
    Computable (fun x=>specE (j x) (a x) (b x) (es x)) :=
  Computable.list_concat.comp he (eventC (Computable.const 8) (directC hb) (specOperandC hj ha)
    (Computable.const 0) (Computable.const 0) (Computable.const 0))

theorem genC {j : X→Nat} {a : X→Ty} {es : X→Events}
    (hj : Computable j) (ha : Computable a) (he : Computable es) :
    Computable (fun x=>genE (j x) (a x) (es x)) := by
  refine (Computable.list_concat.comp (Computable.list_concat.comp (Computable.list_cons.comp
    (eventC (Computable.const 9) (Computable.const none) (Computable.const none) hj (Computable.const 0) (Computable.const 0)) he)
    (eventC (Computable.const 10) (Computable.const none) (Computable.const none) hj (Computable.const 0) (Computable.const 0)))
    (eventC (Computable.const 7) (directC (allPrim.to_comp.comp hj ha)) (Computable.const none) (Computable.const 0) hj (Computable.const 0))).of_eq ?_
  intro x
  simp [genE,List.append_assoc]

theorem fnC {a b : X→Ty} (ha : Computable a) (hb : Computable b) : Computable (fun x=>fn (a x) (b x)) :=
  arrPrim.to_comp.comp ha hb

theorem dualC {a : X→Ty} (ha : Computable a) : Computable (fun x=>fn (a x) G) := fnC ha (Computable.const G)
theorem jtC {a : X→Ty} (ha : Computable a) : Computable (fun x=>jt (a x)) := dualC (dualC ha)
theorem styC {a : X→Ty} (ha : Computable a) : Computable (fun x=>sty (a x)) := fnC (jtC ha) ha

theorem stC {j i : X→Nat} (hj : Computable j) (hi : Computable i) : Computable (fun x=>stT (j x) (i x)) := stTPrim.to_comp.comp hj hi
theorem gdC {j i : X→Nat} (hj : Computable j) (hi : Computable i) : Computable (fun x=>gdT (j x) (i x)) := gdTPrim.to_comp.comp hj hi
theorem allC {j : X→Nat} {a : X→Ty} (hj : Computable j) (ha : Computable a) : Computable (fun x=>allT (j x) (a x)) := allTPrim.to_comp.comp hj ha
theorem methodsC {j i : X→Nat} {a : X→Ty} (hj : Computable j) (hi : Computable i) (ha : Computable a) :
    Computable (fun x=>methods (j x) (i x) (a x)) := fnC (stC hj hi) (fnC (gdC hj hi) ha)

theorem useC {j i f s d : X→Nat} {a b : X→Ty} (hj : Computable j) (hi : Computable i)
    (ha : Computable a) (hb : Computable b) (hf : Computable f) (hs : Computable s) (hd : Computable d) :
    Computable (fun x=>useE (j x) (i x) (a x) (b x) (f x) (s x) (d x)) :=
  bindC (methodsC hj hi hb) hb
    (specC hj (longPrim.to_comp.comp hj hi) (methodsC hj hi hb) (retC (allC hj ha) hf))
    (bindC (fnC (gdC hj hi) hb) hb (callC (Computable.const 0) (Computable.succ.comp hs))
      (callC (Computable.const 0) (Computable.succ.comp (Computable.succ.comp hd))))

theorem applyC {u b : X→Ty} {i : X→Nat} {ch get : X→Events} (hu : Computable u) (hb : Computable b) (hi : Computable i) (hc : Computable ch) (hg : Computable get) :
    Computable (fun x=>applyE (u x) (b x) (i x) (ch x) (get x)) :=
  bindC (styC hb) hb hc (bindC (jtC hb) hb
    (lamC (dualC hb) (Computable.const G)
      (bindC (dualC hu) (Computable.const G) (lamC hu (Computable.const G) (bindC hb (Computable.const G) hg (Computable.const (callE 2 0))))
        (callC (Computable.succ.comp (Computable.succ.comp (Computable.succ.comp hi))) (Computable.const 0))))
    (Computable.const (callE 1 0)))

theorem stepC {a b : X→Ty} {ch : X→Events} (ha : Computable a) (hb : Computable b) (hc : Computable ch) :
    Computable (fun x=>stepE (a x) (b x) (ch x)) :=
  lamC (jtC (fnC ha hb)) (fnC ha hb) (lamC ha hb (applyC (fnC ha hb) hb (Computable.const 1) hc (Computable.const (callE 0 3))))

theorem joinC {a : X→Ty} (ha : Computable a) : Computable (fun x=>joinE (a x)) :=
  lamC (jtC (jtC ha)) (jtC ha) (lamC (dualC ha) (Computable.const G)
    (bindC (dualC (jtC ha)) (Computable.const G) (lamC (jtC ha) (Computable.const G) (Computable.const (callE 0 1))) (Computable.const (callE 2 0))))

theorem everyC {j : X→Nat} {b : X→Ty} {ch : X→Events} (hj : Computable j) (hb : Computable b) (hc : Computable ch) :
    Computable (fun x=>everyE (j x) (b x) (ch x)) := by
  let hz0 : Computable (fun _ : X=>0) := Computable.const 0
  have hu := bumpComputable.comp hj (allC hj hb)
  have hz := methodsC hj hz0 hb
  have hg := bindC hz hb
    (specC hj (longPrim.to_comp.comp hj hz0) hz (retC hu hz0))
    (bindC (fnC (gdC hj hz0) hb) hb (Computable.const (callE 0 5)) (Computable.const (callE 0 5)))
  exact lamC (jtC (allC hj hb)) (allC hj hb)
    (genC hj hz (lamC (stC hj hz0) (fnC (gdC hj hz0) hb)
      (lamC (gdC hj hz0) hb (applyC hu hb (Computable.const 2) hc hg))))

#print axioms everyC
#print axioms useC
end NativeQuery.SourceEventComputable
