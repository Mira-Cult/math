import PAAnalysis.SigmaReceipt.SigmaReceiptBuildBase
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness

def binBody (o : Bool) (p q : Body) : Body := if o then .or p q else .and p q

theorem buildBinary (p q : Body) (o : Bool) (w : Word) (m l n : Nat) (hm : m=0∨m=1)
    (ha : Has p w l) (hb : Has q w n)
    (ht : m=1→ if o then l=1∨n=1 else l=1∧n=1) : Has (binBody o p q) w m := by
  obtain ⟨a,oa,ma,fa,ea⟩ := ha
  obtain ⟨b,ob,mb,fb,eb⟩ := hb
  let k := if o then 5 else 4
  let f := formCode (binBody o p q).form
  let r := node k m f (pack w) (encode a b)
  refine ⟨r,?_,modeN_node ..,formN_node ..,envN_node ..⟩
  have hm' : modeN r<2 := by rw [modeN_node];rcases hm with h|h <;> simp [h]
  have pk : 0<k := by cases o <;> decide
  have aLt : a<r := Nat.lt_of_le_of_lt (encode_leLeft _ _) (payloadStrict _ _ _ _ _ pk)
  have bLt : b<r := Nat.lt_of_le_of_lt (encode_leRight _ _) (payloadStrict _ _ _ _ _ pk)
  apply admit r (binary k o) hm'
  · cases o <;> simp [k]
  · cases o <;>
      simp only [binary,both,holds,unlessSyntax,truth,runC,runI,formEval,modeEval,envEval,
        orE,andE,neg,implies,runP,Bool.false_eq_true,ite_true,ite_false,true_and,and_true,
        r,runTag,runPayload,runF,runT,decoded,modeN_node,formN_node,envN_node,fa,fb,ea,eb,ma,mb]
    · exact ⟨⟨aLt,oa⟩,⟨bLt,ob⟩,rfl,hm.imp id ht⟩
    · exact ⟨⟨aLt,oa⟩,⟨bLt,ob⟩,rfl,hm.imp id ht⟩

theorem buildExists (p : Body) (x v : Nat) (w : Word) (m : Nat) (hm : m=0∨m=1)
    (ha : Has p (setAt w x v) m) : Has (.ex x p) w m := by
  obtain ⟨a,oa,ma,fa,ea⟩ := ha
  let r := node 6 m (formCode (.ex x p.form)) (pack w) (encode x (encode v a))
  refine ⟨r,?_,modeN_node ..,formN_node ..,envN_node ..⟩
  have hm' : modeN r<2 := by rw [modeN_node];rcases hm with h|h <;> simp [h]
  have alt : a<r := Nat.lt_of_le_of_lt (Nat.le_trans (encode_leRight v a) (encode_leRight x (encode v a)))
    (payloadStrict _ _ _ _ _ (by decide))
  apply admit r existential hm'
  · simp
  · simp only [existential,both,holds,unlessSyntax,runC,runI,formEval,modeEval,existsE,forallE,neg,runP,true_and,and_true,
      r,runTag,runPayload,runF,runT,decoded,modeN_node,formN_node,fa,ma]
    refine ⟨⟨alt,oa⟩,rfl,?_⟩
    rcases hm with e|e
    · exact .inl e
    · right
      refine ⟨e,?_⟩
      apply (envCheckExact _ _ _ _ _ _ _).mpr
      simp only [runF,runT,runPayload,decoded,r,envEval,runI,envN_node,ea,unpack_pack]
      exact setAtExact w x v

#print axioms buildBinary
#print axioms buildExists
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
