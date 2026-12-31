import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedWordHost
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace ClassicalBuchholz.DecoratedWordNumeric.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.PRA
open FiniteOrderAnalysis.HenkinDecoratedWords
open ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax
open OrdinalAnalysis FiniteTrace.ClockNative
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open scoped Aperture.PRA.Packed
noncomputable section
attribute [local irreducible] FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted
attribute [local irreducible] FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.before

@[reducible] def paddedOrder (K : Codes) (G : FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.Grammar K) : RelationalOrder.{0} where
  Carrier:=Nat
  lt:=FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.before K
  irrefl:=G.irrefl
  trans:=G.trans
  total a b:=by
    rcases G.total a b with h|e|h
    · exact .inr (.inl h)
    · exact .inl e
    · exact .inr (.inr h)
@[reducible] def admittedOrder (K : Codes) (G : FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.Grammar K) : RelationalOrder.{0} :=
  (paddedOrder K G).suborder (FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K)

variable (A : RelationalOrder.{0}) (P : A.Carrier→Prop)
-- Specialize to a predicate on the natural-carrier order.
variable (K : Codes) (G : FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.Grammar K)
abbrev A0 := paddedOrder K G
abbrev A1 := admittedOrder K G

def rawWord (w : DecoratedHistory.Word (A1 K G)) : List (List Nat) :=
  w.map (fun a => a.val.map Subtype.val)
def encodeHistory (g d : Nat) (w : ((clockHistoryFunctor g d).obj (A1 K G)).Carrier) : Nat :=
  pack ((rawWord K G w.val).map pack)

theorem rawDigits (w : DecoratedHistory.Word (A1 K G)) :
    (rawWord K G w).map List.length=DecoratedHistory.digits w := by
  simp only [rawWord,DecoratedHistory.digits,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro a _
  exact List.length_map _

theorem rawSupport (w : DecoratedHistory.Word (A1 K G)) (a : Nat) :
    (∃ l∈rawWord K G w,a∈l)↔∃ x∈DecoratedHistory.support w,x.val=a := by
  constructor
  · rintro ⟨l,hl,ha⟩
    obtain ⟨h,hh,rfl⟩:=List.mem_map.mp hl
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    exact ⟨x,List.mem_flatMap.mpr ⟨h,hh,hx⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,hh,hx⟩:=List.mem_flatMap.mp hx
    exact ⟨_,List.mem_map.mpr ⟨h,hh,rfl⟩,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

def rbase := FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.liftBase (finalPR K.rule)
theorem rbaseExact (p a b : Nat) : at3 (rbase K) p a b=1↔(A0 K G).lt a b := by
  unfold rbase FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.liftBase at3
  rw [twoE,Equations.proj,Equations.proj]
  change test (finalPR K.rule) a b=1↔FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.before K a b
  unfold FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.before
  rfl

theorem historyEncodeValid (g d : Nat) (w : ((clockHistoryFunctor g d).obj (A1 K G)).Carrier) :
    at2 (validPR g d (rbase K)) 0 (encodeHistory K G g d w)=1 := by
  apply (historyValidPack g d (rbase K) 0 (fun a b c h k=>
    (rbaseExact K G _ _ _).mpr (G.trans _ _ _ ((rbaseExact K G _ _ _).mp h) ((rbaseExact K G _ _ _).mp k))) _).mpr
  constructor
  · intro l h
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
    apply List.pairwise_map.mpr
    exact a.property.imp (fun h=>(rbaseExact K G _ _ _).mpr h)
  · exact (rawDigits K G w.val).symm ▸ w.property

theorem liftList (l : List Nat) (h : ∀ a∈l,FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K a) :
    ∃ l' : List (A1 K G).Carrier,l'.map Subtype.val=l := by
  induction l with
  | nil=>exact ⟨[],rfl⟩
  | cons a l ih=>
    obtain ⟨l',hl⟩:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    let z : (A1 K G).Carrier := ⟨a,h a (List.mem_cons_self)⟩
    exact ⟨z::l',congrArg (List.cons a) hl⟩

theorem pairwiseSub {α : Type} {P : α→Prop} {R : α→α→Prop} (l : List (Subtype P))
    (h : (l.map Subtype.val).Pairwise R) : l.Pairwise (fun a b=>R a.val b.val) :=
  List.pairwise_map.mp h

theorem liftAlphabet (l : List Nat) (h : ∀ a∈l,FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K a)
    (hpair : l.Pairwise (A0 K G).lt) :
    ∃ l' : DecoratedHistory.Alphabet (A1 K G),l'.val.map Subtype.val=l := by
  obtain ⟨l',hl⟩:=liftList K G l h
  have h':l'.Pairwise (A1 K G).lt := by
    rw [←hl] at hpair
    exact @pairwiseSub Nat (FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K) (A0 K G).lt l' hpair
  exact ⟨⟨l',h'⟩,hl⟩

theorem liftWord (w : List (List Nat)) (ha : ∀ l∈w,∀ a∈l,FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K a)
    (hp : ∀ l∈w,l.Pairwise (A0 K G).lt) :
    ∃ w' : DecoratedHistory.Word (A1 K G),rawWord K G w'=w := by
  induction w with
  | nil=>exact ⟨[],rfl⟩
  | cons a w ih=>
    obtain ⟨a',ha'⟩:=liftAlphabet K G a (ha a (by simp)) (hp a (by simp))
    obtain ⟨w',hw'⟩:=ih (fun l hl=>ha l (List.mem_cons_of_mem _ hl)) (fun l hl=>hp l (List.mem_cons_of_mem _ hl))
    exact ⟨a'::w',by change a'.val.map Subtype.val::rawWord K G w'=a::w;rw [ha',hw']⟩

theorem historyEncodeSurj (g d c : Nat)
    (hv : at2 (validPR g d (rbase K)) 0 c=1)
    (hs : ∀ a,test ClassicalBuchholz.DecoratedWordNumeric.supportPR a c=1→FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K a) :
    ∃ w : ((clockHistoryFunctor g d).obj (A1 K G)).Carrier, encodeHistory K G g d w=c := by
  let w : List (List Nat):=(unpack c).map unpack
  have e : pack (w.map pack)=c := by simp [w,List.map_map,Function.comp_def,pack_unpack]
  rw [←e] at hv
  obtain ⟨hpair,hlang⟩:=(historyValidPack g d (rbase K) 0 (fun a b c h k=>
    (rbaseExact K G _ _ _).mpr (G.trans _ _ _ ((rbaseExact K G _ _ _).mp h) ((rbaseExact K G _ _ _).mp k))) _).mp hv
  have ha (l : List Nat) (hl:l∈w) (a:Nat) (ha:a∈l) : FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K a := by
    apply hs
    rw [←e]
    change ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax.support a (pack (w.map pack))=1
    exact (supportExact a w).mpr ⟨l,hl,ha⟩
  obtain ⟨w',hw'⟩:=liftWord K G w ha (fun l hl=>(hpair l hl).imp (fun h=>(rbaseExact K G _ _ _).mp h))
  have hlang' : clockLanguage g d (DecoratedHistory.digits w') := by
    rw [←rawDigits K G w',hw'];exact hlang
  exact ⟨⟨w',hlang'⟩,by unfold encodeHistory;rw [hw',e]⟩

theorem alphabetEncodeBefore (a b : DecoratedHistory.Alphabet (A1 K G)) :
    at3 (alphaPR (rbase K)) 0 (pack (a.val.map Subtype.val)) (pack (b.val.map Subtype.val))=1↔
      (OrderFunctor.increasingLists.obj (A1 K G)).lt a b := by
  rw [alphaPack _ _ (fun a h=>G.irrefl a ((rbaseExact K G _ _ _).mp h))]
  have hb := (RelationalOrder.listMap ((A0 K G).subembed (FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K))).exact a.val b.val
  change ((a.val.map Subtype.val).length<(b.val.map Subtype.val).length∨
    (a.val.map Subtype.val).length=(b.val.map Subtype.val).length∧List.Lex (fun a b=>at3 (rbase K) 0 a b=1) (a.val.map Subtype.val) (b.val.map Subtype.val))↔_
  simp only [rbaseExact K G] 
  exact hb

theorem alphabetEncodeInj (a b : DecoratedHistory.Alphabet (A1 K G))
    (h : pack (a.val.map Subtype.val)=pack (b.val.map Subtype.val)) : a=b :=
  Subtype.ext (RelationalOrder.listMap_inj ((A0 K G).subembed (FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted K)) (packInj h))

theorem historyEncodeBefore (g d : Nat) (w v : ((clockHistoryFunctor g d).obj (A1 K G)).Carrier) :
    at3 (historyPR (rbase K)) 0 (encodeHistory K G g d w) (encodeHistory K G g d v)=1↔
    ((clockHistoryFunctor g d).obj (A1 K G)).lt w v := by
  unfold historyPR encodeHistory
  change lex true (alphaPR (rbase K)) 0 (pack ((rawWord K G w.val).map pack)) (pack ((rawWord K G v.val).map pack))=1↔_
  rw [lexTop _ _ (alphaIrr _ _ (fun a h=>G.irrefl a ((rbaseExact K G _ _ _).mp h)))]
  change _ ↔ RelationalOrder.extensionLex (OrderFunctor.increasingLists.obj (A1 K G)) w.val v.val
  generalize w.val = u
  generalize v.val = z
  induction u generalizing z with
  | nil=>cases z <;> rfl
  | cons a u ih=>
    cases z with
    | nil=>rfl
    | cons b z=>
      change (at3 (alphaPR (rbase K)) 0 (pack (a.val.map Subtype.val)) (pack (b.val.map Subtype.val))=1∨
        pack (a.val.map Subtype.val)=pack (b.val.map Subtype.val) ∧ extLex _ ((rawWord K G u).map pack) ((rawWord K G z).map pack))↔_
      exact or_congr (alphabetEncodeBefore K G a b) (and_congr ⟨alphabetEncodeInj K G a b,fun e=>e ▸ rfl⟩ (ih z))

theorem historyEncodeSupport (g d : Nat) (w : ((clockHistoryFunctor g d).obj (A1 K G)).Carrier) (a : Nat) :
    test ClassicalBuchholz.DecoratedWordNumeric.supportPR a (encodeHistory K G g d w)=1↔
    ∃ x∈DecoratedHistory.support w.val,x.val=a := by
  change ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax.support a (pack ((rawWord K G w.val).map pack))=1↔_
  exact (supportExact _ _).trans (rawSupport K G w.val a)
  
theorem historyEncodeInj (g d : Nat) (w v : ((clockHistoryFunctor g d).obj (A1 K G)).Carrier)
    (h : encodeHistory K G g d w=encodeHistory K G g d v) : w=v := by
  rcases ((clockHistoryFunctor g d).obj (A1 K G)).total w v with e|e|e
  · exact e
  · have he := (historyEncodeBefore K G g d w v).mpr e
    rw [h] at he
    exact False.elim (((clockHistoryFunctor g d).obj (A1 K G)).irrefl _ ((historyEncodeBefore K G g d v v).mp he))
  · have he := (historyEncodeBefore K G g d v w).mpr e
    rw [h] at he
    exact False.elim (((clockHistoryFunctor g d).obj (A1 K G)).irrefl _ ((historyEncodeBefore K G g d v v).mp he))

#print axioms historyEncodeBefore

#print axioms historyEncodeSurj

end
end ClassicalBuchholz.DecoratedWordNumeric.Host
