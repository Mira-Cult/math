import ArithmeticCodingMathlib.RecursiveReceiptSyntax
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Aperture.ComputabilityBridge.RecursiveReceipt
open Aperture.Bridge Aperture.Code Nat.Partrec.Code Denumerable Encodable

theorem decodePairCode (f g : Nat) :
    ofNat Machine (4*Nat.pair f g+4)=.pair (ofNat Machine f) (ofNat Machine g) := by
  apply Encodable.encode_injective
  simp only [encode_ofNat]
  change _=2*(2*Nat.pair (Encodable.encode (ofNat Machine f)) (Encodable.encode (ofNat Machine g)))+4
  simp only [encode_ofNat]
  omega

theorem decodeCompCode (f g : Nat) :
    ofNat Machine (4*Nat.pair f g+6)=.comp (ofNat Machine f) (ofNat Machine g) := by
  apply Encodable.encode_injective
  simp only [encode_ofNat]
  change _=2*(2*Nat.pair (Encodable.encode (ofNat Machine f)) (Encodable.encode (ofNat Machine g))+1)+4
  simp only [encode_ofNat]
  omega

theorem decodePrecCode (f g : Nat) :
    ofNat Machine (4*Nat.pair f g+5)=.prec (ofNat Machine f) (ofNat Machine g) := by
  apply Encodable.encode_injective
  simp only [encode_ofNat]
  change _=(2*(2*Nat.pair (Encodable.encode (ofNat Machine f)) (Encodable.encode (ofNat Machine g)))+1)+4
  simp only [encode_ofNat]
  omega

theorem decodeFindCode (f : Nat) :
    ofNat Machine (4*f+7)=.rfind' (ofNat Machine f) := by
  apply Encodable.encode_injective
  simp only [encode_ofNat]
  change _=(2*(2*Encodable.encode (ofNat Machine f)+1)+1)+4
  simp only [encode_ofNat]
  omega

theorem decodeZeroCode : ofNat Machine 0=.zero := by apply Encodable.encode_injective; simp only [encode_ofNat];rfl
theorem decodeSuccCode : ofNat Machine 1=.succ := by apply Encodable.encode_injective; simp only [encode_ofNat];rfl
theorem decodeLeftCode : ofNat Machine 2=.left := by apply Encodable.encode_injective; simp only [encode_ofNat];rfl
theorem decodeRightCode : ofNat Machine 3=.right := by apply Encodable.encode_injective; simp only [encode_ofNat];rfl

def findPred (f : Machine) (a m n : Nat) : Part Bool :=
  (f.eval (Nat.pair a (n+m))).map (fun y=>decide (y=0))

theorem findEval (f : Machine) (a m : Nat) :
    (Nat.Partrec.Code.rfind' f).eval (Nat.pair a m)=(Nat.rfind (findPred f a m)).map (·+m) := by
  simp only [Nat.Partrec.Code.eval,Nat.unpaired,Nat.unpair_pair]
  rfl

theorem evalFindStop {f : Machine} {a m : Nat}
    (h : 0∈f.eval (Nat.pair a m)) : m∈(Nat.Partrec.Code.rfind' f).eval (Nat.pair a m) := by
  rw [findEval]
  have e : 0∈Nat.rfind (findPred f a m) := Nat.mem_rfind.mpr ⟨by
    unfold findPred
    simpa using Part.mem_map (fun y : Nat=>decide (y=0)) h,by intro i hi;omega⟩
  simpa using Part.mem_map (fun n : Nat=>n+m) e

theorem evalFindContinue {f : Machine} {a m u v : Nat}
    (h : u∈f.eval (Nat.pair a m)) (hu : u≠0)
    (hr : v∈(Nat.Partrec.Code.rfind' f).eval (Nat.pair a (m+1))) :
    v∈(Nat.Partrec.Code.rfind' f).eval (Nat.pair a m) := by
  rw [findEval] at hr ⊢
  obtain ⟨j,hj,ej⟩ := (Part.mem_map_iff _).mp hr
  obtain ⟨ht,hf⟩ := Nat.mem_rfind.mp hj
  have hnext : j+1∈Nat.rfind (findPred f a m) := by
    apply Nat.mem_rfind.mpr
    constructor
    · unfold findPred at ht ⊢
      have eq : j+1+m=j+(m+1) := by omega
      rw [eq]
      exact ht
    · intro i hi
      cases i with
      | zero=>
        unfold findPred
        simpa [hu] using Part.mem_map (fun y : Nat=>decide (y=0)) h
      | succ i=>
        have hi' : i<j := by omega
        have he := hf hi'
        unfold findPred at he ⊢
        have eq : i+1+m=i+(m+1) := by omega
        rw [eq]
        exact he
  apply (Part.mem_map_iff _).mpr
  exact ⟨j+1,hnext,by omega⟩

/-- Exact semantic soundness of a finite accepted evaluation receipt.
Only smaller actual child receipts enter the induction. -/
theorem evalReceiptSound (r : Nat) (h : unary evalValidPR r=1) :
    valueH r∈(ofNat Machine (codeH r)).eval (inputH r) := by
  induction r using Nat.strongRecOn with
  | ind r ih=>
    have ch {x c n : Nat} (h : ChildH r x c n) : valueH x∈(ofNat Machine c).eval n := by
      obtain ⟨h₁,h₂,h₃,h₄⟩:=h
      have e := ih x h₁ h₂
      rw [h₃,h₄] at e
      exact e
    have hr := (evalGuardExact r).mp h
    simp only [LocalRule] at hr
    obtain ⟨_,hr⟩:=hr
    rcases hr with ⟨hc,hv⟩|⟨hc,hv⟩|⟨hc,hu,hv⟩|⟨hc,hu,hv⟩|
      ⟨hc,hx,hy,hv⟩|⟨hc,hx,hy,hv⟩|⟨hc,hu,hr⟩|⟨hc,hu,hx,hr⟩
    · rw [hc,hv,decodeZeroCode];exact Part.mem_some _
    · rw [hc,hv,decodeSuccCode];exact Part.mem_some _
    · rw [hc,hv,←hu,decodeLeftCode];change aaH r∈Part.some (Nat.unpair (Nat.pair (aaH r) (mmH r))).1
      simp
    · rw [hc,hv,←hu,decodeRightCode];change mmH r∈Part.some (Nat.unpair (Nat.pair (aaH r) (mmH r))).2
      simp
    · rw [hc,decodePairCode,hv]
      change Nat.pair (valueH (child₀H r)) (valueH (child₁H r))∈
        (((ofNat Machine (fnH r)).eval (inputH r)).map Nat.pair).bind
          (fun f=>((ofNat Machine (gnH r)).eval (inputH r)).map f)
      exact Part.mem_bind (Part.mem_map Nat.pair (ch hx)) (Part.mem_map _ (ch hy))
    · rw [hc,decodeCompCode,hv]
      exact Part.mem_bind (ch hx) (ch hy)
    · rcases hr with ⟨hm,hx,hv⟩|⟨hm,hx,hy,hv⟩
      · rw [hc,decodePrecCode,hv,←hu,hm,eval_prec_zero]
        exact ch hx
      · have e : mmH r=(mmH r-1)+1 := by omega
        have hx' := ch hx
        rw [hc,decodePrecCode] at hx'
        rw [hc,decodePrecCode,hv,←hu,e,eval_prec_succ]
        exact Part.mem_bind hx' (ch hy)
    · have hx' := ch hx
      rw [←hu] at hx'
      rw [hc,decodeFindCode,←hu]
      rcases hr with ⟨hzero,hv⟩|⟨hpos,hy,hv⟩
      · rw [hzero] at hx'
        rw [hv]
        exact evalFindStop hx'
      · have hy' := ch hy
        rw [hc,decodeFindCode] at hy'
        rw [hv]
        exact evalFindContinue hx' (by omega) hy'

#print axioms evalFindStop
#print axioms evalFindContinue
#print axioms evalReceiptSound
end Aperture.ComputabilityBridge.RecursiveReceipt
