import OrdinalAnalysisAdaptersPAClockReflection436.RawMacroFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
theorem nonzeroLit (a:Nat)(h:0<a):(lit a:M)≠Z:=litNe a 0 (by omega)

theorem k2Tag (p i:M)(n:Nat)(hn:n<6)(hs:stage p=lit n):k2.tagM p i=if n<3 then lit 8 else O:=by
  change F (K2.rule p i)=_
  rw [K2.ruleRead,viewTag]
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have pe:K2.principal p=rawPos (K2.root p):=K2.principalRead p 0 (by decide) hs
    rw [pe,K2.root,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:K2.principal p=rawPos (impN (K2.Bm p) (K2.Cm p)):=K2.principalRead p 1 (by decide) hs
    rw [pe,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:K2.principal p=rawPos (K2.Cm p):=K2.principalRead p 2 (by decide) hs
    rw [pe,K2.Cm,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:K2.principal p=rawNeg (K2.Am p):=K2.principalRead p 3 (by decide) hs
    rw [pe,K2.Am,principalImpNeg,pv,fstPair,ite_eq_right (litNe 1 2 (by decide))];rfl
  · have pe:K2.principal p=rawNeg (impN (argB p) (argC p)):=K2.principalRead p 4 (by decide) hs
    rw [pe,principalImpNeg,pv,fstPair,ite_eq_right (litNe 1 2 (by decide))];rfl
  · have pe:K2.principal p=rawNeg (K2.Bm p):=K2.principalRead p 5 (by decide) hs
    rw [pe,K2.Bm,principalImpNeg,pv,fstPair,ite_eq_right (litNe 1 2 (by decide))];rfl

theorem k2ExitZero (p i:M)(h:k2.valid p)(ht:F (k2.stepM p i)=O):Identity.phM (G (k2.stepM p i))=Z∧Identity.replyM (G (k2.stepM p i))=Z:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((K2.guardExact p).mp h).1
  change F (K2.advance p i)=O at ht
  change Identity.phM (G (K2.advance p i))=Z∧Identity.replyM (G (K2.advance p i))=Z
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have e:K2.advance p i=pairN Z (K2.cont p 1):=K2.advanceRead p i 0 (by decide) hs
    rw [e,fstPair] at ht
    exact False.elim (Equations.nz _ ht.symm)
  · have e:K2.advance p i=pairN Z (K2.cont p 2):=K2.advanceRead p i 1 (by decide) hs
    rw [e,fstPair] at ht
    exact False.elim (Equations.nz _ ht.symm)
  · have e:K2.advance p i=pairN Z (K2.cont p 3):=K2.advanceRead p i 2 (by decide) hs
    rw [e,fstPair] at ht
    exact False.elim (Equations.nz _ ht.symm)
  · have e:K2.advance p i=(if i=Z then pairN O (K2.exit p i (argA p)) else pairN Z (K2.cont p 4)):=K2.advanceRead p i 3 (by decide) hs
    by_cases z:i=Z
    · rw [e,ite_eq_left z,sndPair,K2.exit];exact ⟨(nodeFields _ _ _ _).1,(nodeFields _ _ _ _).2.2.2⟩
    · rw [e,ite_eq_right z,fstPair] at ht;exact False.elim (Equations.nz _ ht.symm)
  · have e:K2.advance p i=(if i=Z then pairN Z (K2.cont p 5) else pairN O (K2.exit p i (argC p))):=K2.advanceRead p i 4 (by decide) hs
    by_cases z:i=Z
    · rw [e,ite_eq_left z,fstPair] at ht;exact False.elim (Equations.nz _ ht.symm)
    · rw [e,ite_eq_right z,sndPair,K2.exit];exact ⟨(nodeFields _ _ _ _).1,(nodeFields _ _ _ _).2.2.2⟩
  · have e:K2.advance p i=pairN O (K2.exit p i (if i=Z then argA p else argB p)):=K2.advanceRead p i 5 (by decide) hs
    rw [e,sndPair,K2.exit];exact ⟨(nodeFields _ _ _ _).1,(nodeFields _ _ _ _).2.2.2⟩

private theorem k2Tags (p i:M)(h:k2.valid p):k2.tagM p i=O∨k2.tagM p i=lit 8:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((K2.guardExact p).mp h).1
  rw [k2Tag p i n hn hs];split;exact .inr rfl;exact .inl rfl

theorem k2Law :Law k2 M where
  localRule:=by intro p i h;have r:=K2.localRule p i h;change MacroLocal K2.Valid K2.endWord K2.count K2.rule K2.advance (K2.principal p) (at2 PR.zero p i) p i;unfold at2;rw [Equations.zero];exact r
  tags:=by intro p i h;rcases k2Tags p i h with z|z;exact .inl z;exact .inr (.inr (.inr (.inr z)))
  allWitness:=by intro p i h t;rcases k2Tags p i h with z|z
                 · rw [z] at t;exact False.elim (litNe 1 3 (by decide) t)
                 · rw [z] at t;exact False.elim (litNe 8 3 (by decide) t)
  exMarker:=by intro p i r h _ t;rcases k2Tags p i h with z|z
               · rw [z] at t;exact False.elim (litNe 1 4 (by decide) t)
               · rw [z] at t;exact False.elim (litNe 8 4 (by decide) t)
  nextMarker:=by intro p i r _ _ _;exact constantMarked _ rfl _ _
  exitZero:=k2ExitZero
  countRoom:=by intro p h;change (lit 2:M)≤ₚK2.count p;rw [K2.countRead];exact macroCountRoom _ _ ((K2.guardExact p).mp h).1

theorem k3Tag (p i:M)(n:Nat)(hn:n<4)(hs:stage p=lit n):k3.tagM p i=match n with |0|1=>lit 8 |2=>O |_=>lit 5:=by
  change F (K3.rule p i)=_
  rw [K3.ruleRead,viewTag]
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · have pe:K3.principal p=rawPos (K3.root p):=K3.principalRead p 0 (by decide) hs
    rw [pe,K3.root,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:K3.principal p=rawPos (K3.Bm p):=K3.principalRead p 1 (by decide) hs
    rw [pe,K3.Bm,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:K3.principal p=rawNeg (K3.Am p):=K3.principalRead p 2 (by decide) hs
    rw [pe,K3.Am,principalImpNeg,pv,fstPair,ite_eq_right (litNe 1 2 (by decide))];rfl
  · have pe:K3.principal p=K3.lastPrincipal p:=K3.principalRead p 3 (by decide) hs
    rw [pe,K3.lastPrincipal]
    split
    · rw [principalNegPos,pv,fstPair,ite_eq_right (litNe 5 2 (by decide))];rfl
    · rw [principalNegNeg,pv,fstPair,ite_eq_right (litNe 5 2 (by decide))];rfl

private theorem k3Tags (p i:M)(h:k3.valid p):k3.tagM p i=O∨k3.tagM p i=lit 5∨k3.tagM p i=lit 8:=by
  obtain ⟨n,hn,hs⟩:=belowLit 4 _ ((K3.guardExact p).mp h).1
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · exact .inr (.inr (k3Tag p i 0 (by decide) hs))
  · exact .inr (.inr (k3Tag p i 1 (by decide) hs))
  · exact .inl (k3Tag p i 2 (by decide) hs)
  · exact .inr (.inl (k3Tag p i 3 (by decide) hs))

theorem k3ExitZero (p i:M)(h:k3.valid p)(ht:F (k3.stepM p i)=O):Identity.phM (G (k3.stepM p i))=Z∧Identity.replyM (G (k3.stepM p i))=Z:=by
  obtain ⟨n,hn,hs⟩:=belowLit 4 _ ((K3.guardExact p).mp h).1
  change F (K3.advance p i)=O at ht
  change Identity.phM (G (K3.advance p i))=Z∧Identity.replyM (G (K3.advance p i))=Z
  have H:n=0∨n=1∨n=2∨n=3:=by omega
  rcases H with rfl|rfl|rfl|rfl
  · have e:K3.advance p i=pairN Z (K3.cont p 1 Z):=K3.advanceRead p i 0 (by decide) hs
    rw [e,fstPair] at ht;exact False.elim (Equations.nz _ ht.symm)
  · have e:K3.advance p i=pairN Z (K3.cont p 2 Z):=K3.advanceRead p i 1 (by decide) hs
    rw [e,fstPair] at ht;exact False.elim (Equations.nz _ ht.symm)
  · have e:K3.advance p i=pairN Z (K3.cont p 3 i):=K3.advanceRead p i 2 (by decide) hs
    rw [e,fstPair] at ht;exact False.elim (Equations.nz _ ht.symm)
  · have e:K3.advance p i=pairN O (K3.exit p i (if saved p=Z then argB p else argA p)):=K3.advanceRead p i 3 (by decide) hs
    rw [e,sndPair,K3.exit];exact ⟨(nodeFields _ _ _ _).1,(nodeFields _ _ _ _).2.2.2⟩

theorem k3Law :Law k3 M where
  localRule:=by intro p i h;have r:=K3.localRule p i h;change MacroLocal K3.Valid K3.endWord K3.count K3.rule K3.advance (K3.principal p) (at2 PR.zero p i) p i;unfold at2;rw [Equations.zero];exact r
  tags:=by intro p i h;rcases k3Tags p i h with z|z|z;exact .inl z;exact .inr (.inr (.inr (.inl z)));exact .inr (.inr (.inr (.inr z)))
  allWitness:=by intro p i h t;rcases k3Tags p i h with z|z|z
                 · rw [z] at t;exact False.elim (litNe 1 3 (by decide) t)
                 · rw [z] at t;exact False.elim (litNe 5 3 (by decide) t)
                 · rw [z] at t;exact False.elim (litNe 8 3 (by decide) t)
  exMarker:=by intro p i r h _ t;rcases k3Tags p i h with z|z|z
               · rw [z] at t;exact False.elim (litNe 1 4 (by decide) t)
               · rw [z] at t;exact False.elim (litNe 5 4 (by decide) t)
               · rw [z] at t;exact False.elim (litNe 8 4 (by decide) t)
  nextMarker:=by intro p i r _ _ _;exact constantMarked _ rfl _ _
  exitZero:=k3ExitZero
  countRoom:=by intro p h;change (lit 2:M)≤ₚK3.count p;rw [K3.countRead];exact macroCountRoom _ _ (leTrans ((K3.guardExact p).mp h).1 (macroLitLe 4 6 (by decide)))
#print axioms k2Law
#print axioms k3Law
end PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
