import PAAnalysis.SigmaReceipt.SigmaReceiptBuildBase
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness

theorem buildAll (p : Body) (x : Nat) (bound : Term) (fresh : x∉bound.vars)
    (w rows : Word) (m : Nat) (hm : m=0∨m=1) (ha : Has p w 0)
    (ht : m=1→ rows.length=bound.eval (termEnv w) ∧ ∀ i<rows.length,
      let j := termEnv rows i
      unary checkPR j=1 ∧ modeN j=1 ∧ formN j=formCode p.form ∧ envN j=pack (setAt w x i)) :
    Has (.bAll x bound p fresh) w m := by
  obtain ⟨a,oa,ma,fa,ea⟩ := ha
  let payloadCode := encode x (encode (termCode bound) (encode a (pack rows)))
  let r := node 7 m (formCode (Form.bAll x bound p.form)) (pack w) payloadCode
  refine ⟨r,?_,modeN_node ..,formN_node ..,envN_node ..⟩
  have hm' : modeN r<2 := by rw [modeN_node];rcases hm with h|h <;> simp [h]
  have pl : payloadCode<r := payloadStrict _ _ _ _ _ (by decide)
  have aLt : a<r := Nat.lt_of_le_of_lt (Nat.le_trans (encode_leLeft a (pack rows))
    (Nat.le_trans (encode_leRight (termCode bound) _) (encode_leRight x _))) pl
  have rowLt : ∀ i<rows.length,termEnv rows i<r := by
    intro i hi
    have hmem : termEnv rows i∈rows := by
      change rows[i]?.getD 0∈rows
      rw [List.getElem?_eq_getElem hi]
      exact List.getElem_mem _
    exact Nat.lt_trans (packMemberLt rows _ hmem)
      (Nat.lt_of_le_of_lt (Nat.le_trans (encode_leRight a (pack rows))
        (Nat.le_trans (encode_leRight (termCode bound) _) (encode_leRight x _))) pl)
  apply admit r universal hm'
  · simp
  · simp only [universal,both,holds,unlessSyntax,runC,runI,termOK,termHeightEval,varEval,
      formEval,modeEval,envEval,boundedE,forallE,implies,atom,runP,valueEval,runLen,true_and,and_true,
      r,payloadCode,runTag,runPayload,runF,runT,decoded,modeN_node,formN_node,envN_node,fa,ma,
      termHeightExact,termEvalExact,unpack_pack]
    refine ⟨?_,(varAbsent _ _).mpr fresh,⟨aLt,oa⟩,rfl,?_⟩
    · cases bound <;> simp [termHeight]
    · rcases hm with e|e
      · exact .inl e
      · obtain ⟨hLen,hRows⟩ := ht e
        right
        refine ⟨hLen,?_⟩
        intro i hi
        have hi' : i<rows.length := hLen.symm ▸ hi
        obtain ⟨oj,mj,fj,ej⟩ := hRows i hi'
        let j := termEnv rows i
        have ho : unary (one I second) (encode i r)=r := runUp I i r
        have childEq : unary (get (F I) (up (T (T (T (payload I)))))) (encode i r)=j := by
          simp [runGet,runF,runI,decoded,runUp,r,payloadCode,unpack_pack,j]
        rw [childEq,ho]
        refine ⟨⟨rowLt i hi',oj⟩,mj,?_,?_⟩
        · simp only [runUp,formEval,runF,runT,runPayload,decoded,r,payloadCode,fa]
          exact fj
        · apply (envCheckExact _ _ _ _ _ _ _).mpr
          simp only [runUp,runF,runT,runI,decoded,envEval,runEnv,runPayload,r,payloadCode,childEq,ej,unpack_pack]
          rw [show envN j=pack (setAt w x i) from ej,envN_node,unpack_pack,unpack_pack]
          exact setAtExact w x i

#print axioms buildAll
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
