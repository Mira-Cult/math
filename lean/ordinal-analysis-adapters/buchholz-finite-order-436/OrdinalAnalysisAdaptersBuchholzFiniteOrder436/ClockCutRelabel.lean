import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockCutRecode
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before

/-- Apply a numerical atom map to the literal packed history. -/
def historyMapCode (f : Nat→Nat) (w : Nat) : Nat :=
  pack ((unpack w).map (fun a=>pack ((unpack a).map f)))

theorem historyMapExact {K L : Codes} {G : Grammar K} {H : Grammar L}
    (E : RelationalEmbedding (A1 K G) (A1 L H)) (f : Nat→Nat)
    (g d : Nat) (w : ((clockHistoryFunctor g d).obj (A1 K G)).Carrier)
    (hf : ∀ a∈DecoratedHistory.support w.val,f a.val=(E.embed a).val) :
    historyMapCode f (encodeHistory K G g d w)=
      encodeHistory L H g d (((clockHistoryFunctor g d).map E).embed w) := by
  let enc1 : DecoratedHistory.Alphabet (A1 K G)→Nat := fun a=>pack (a.val.map Subtype.val)
  let enc2 : DecoratedHistory.Alphabet (A1 L H)→Nat := fun a=>pack (a.val.map Subtype.val)
  let em : DecoratedHistory.Alphabet (A1 K G)→DecoratedHistory.Alphabet (A1 L H) := (OrderFunctor.increasingLists.map E).embed
  have e1 : encodeHistory K G g d w=pack (w.val.map enc1) := by
    change pack ((w.val.map (fun a=>a.val.map Subtype.val)).map pack)=_
    exact congrArg pack List.map_map
  have e2 : encodeHistory L H g d (((clockHistoryFunctor g d).map E).embed w)=pack (w.val.map (enc2∘em)) := by
    change pack (((w.val.map em).map (fun a=>a.val.map Subtype.val)).map pack)=_
    calc
      _=pack ((w.val.map em).map enc2) := congrArg pack List.map_map
      _=_ := congrArg pack List.map_map
  rw [e1,e2,historyMapCode,unpack_pack]
  apply congrArg pack
  apply List.map_map.trans
  apply List.map_congr_left
  intro a ha
  change pack ((unpack (enc1 a)).map f)=enc2 (em a)
  unfold enc1 enc2 em
  rw [unpack_pack]
  apply congrArg pack
  change (a.val.map Subtype.val).map f=(a.val.map E.embed).map Subtype.val
  exact List.map_map.trans ((List.map_congr_left (fun x hx=>hf x (List.mem_flatMap.mpr ⟨a,ha,hx⟩))).trans List.map_map.symm)

def payloadMapCode (f : Nat→Nat) (t : Nat) : Nat :=
  if (decode t).1=0 then encode 0 (historyMapCode f (decode t).2)
  else t

theorem payloadMapExact {K L : Codes} {G : Grammar K} {H : Grammar L}
    (E : RelationalEmbedding (A1 K G) (A1 L H)) (f : Nat→Nat)
    (g d : Nat) (p : Payload K G g d)
    (hf : ∀ a∈(payloadD g d).support.support (A1 K G) p,f a.val=(E.embed a).val) :
    payloadMapCode f (payloadEncode K G g d p)=
      payloadEncode L H g d (((payloadF g d).map E).embed p) := by
  rcases p with ⟨⟨i⟩,p⟩
  cases i with
  | false =>
    change payloadMapCode f (encode 0 (encodeHistory K G g d p))=
      encode 0 (encodeHistory L H g d (((clockHistoryFunctor g d).map E).embed p))
    unfold payloadMapCode
    rw [decoded,ite_eq_left rfl,historyMapExact E f g d p hf]
  | true =>
    change payloadMapCode f (encode 1 0)=encode 1 0
    unfold payloadMapCode
    rw [decoded]
    rfl

def mapFixedCut (n m : Nat) (h : n≤m) (f : Nat→Nat) (t : Nat) : Nat :=
  let i:=(decode t).1
  let w:=(decode t).2
  if i=0 then t else if i=2 then
    match blockDecode n w with
    | none=>0
    | some (d,p)=>encode 2 (blockCode m ⟨d.val,by have :=d.isLt;omega⟩ (payloadMapCode f p))
  else 0

theorem mapFixedCutExact {K L : Codes} {G : Grammar K} {H : Grammar L}
    (E : RelationalEmbedding (A1 K G) (A1 L H)) (f : Nat→Nat)
    (g n m : Nat) (h : n≤m) (w : JLabel K G g n)
    (hf : ∀ a∈(fixedCutoffDilator g n).support.support (A1 K G) w,f a.val=(E.embed a).val) :
    mapFixedCut n m h f (clockEncode K G g n w)=
      clockEncode L H g m (((fixedToFixed g n m h).component (A1 L H)).embed (((fixedCutoff g n).map E).embed w)) := by
  rcases w with ⟨⟨b⟩,w⟩
  cases b with
  | false =>
    change mapFixedCut n m h f (encode 0 w.down)=encode 0 w.down
    unfold mapFixedCut
    rw [decoded];rfl
  | true =>
    rcases w with ⟨d,w⟩
    change mapFixedCut n m h f (encode 2 (blockCode n d.down (payloadEncode K G g d.down.val w)))=
      encode 2 (blockCode m ⟨d.down.val,by have :=d.down.isLt;omega⟩
        (payloadEncode L H g d.down.val (((payloadF g d.down.val).map E).embed w)))
    unfold mapFixedCut
    rw [decoded]
    simp only [Nat.reduceEqDiff,ite_false,ite_true,blockDecodeEncode]
    rw [payloadMapExact E f g d.down.val w hf]

def mapMasterCut (n m : Nat) (h : n≤m) (f : Nat→Nat) (t : Nat) : Nat :=
  let i:=(decode t).1
  let w:=(decode t).2
  if i=0 then t else if i=2 then
    match blockDecode n w with
    | none=>0
    | some (d,z)=>
      match blockDecode d.val z with
      | none=>0
      | some (g,p)=>encode 2 (blockCode m ⟨d.val,by have :=d.isLt;omega⟩ (blockCode d.val g (payloadMapCode f p)))
  else 0

theorem mapMasterCutExact {K L : Codes} {G : Grammar K} {H : Grammar L}
    (E : RelationalEmbedding (A1 K G) (A1 L H)) (f : Nat→Nat)
    (n m : Nat) (h : n≤m) (w : MasterLabel K G n)
    (hf : ∀ a∈(masterCutoffDilator n).support.support (A1 K G) w,f a.val=(E.embed a).val) :
    mapMasterCut n m h f (masterEncode K G n w)=
      masterEncode L H m (((masterToMaster n m h).component (A1 L H)).embed (((masterCutoff n).map E).embed w)) := by
  rcases w with ⟨⟨b⟩,w⟩
  cases b with
  | false =>
    change mapMasterCut n m h f (encode 0 w.down)=encode 0 w.down
    unfold mapMasterCut
    rw [decoded];rfl
  | true =>
    rcases w with ⟨⟨d,i⟩,w⟩
    change mapMasterCut n m h f (encode 2 (blockCode n d.down (blockCode d.down.val i.down
      (payloadEncode K G i.down.val (d.down.val-i.down.val) w))))=
      encode 2 (blockCode m ⟨d.down.val,by have :=d.down.isLt;omega⟩ (blockCode d.down.val i.down
        (payloadEncode L H i.down.val (d.down.val-i.down.val) (((payloadF i.down.val (d.down.val-i.down.val)).map E).embed w))))
    unfold mapMasterCut
    rw [decoded]
    simp only [Nat.reduceEqDiff,ite_false,ite_true,blockDecodeEncode]
    rw [payloadMapExact E f i.down.val (d.down.val-i.down.val) w hf]

#print axioms mapFixedCutExact
#print axioms mapMasterCutExact

#print axioms historyMapExact
#print axioms payloadMapExact
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

