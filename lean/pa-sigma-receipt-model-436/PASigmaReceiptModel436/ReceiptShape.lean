import PASigmaReceiptModel436.UniformConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard
open Aperture.Code Aperture.Bridge Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

/-- Structural information read from the actual accepted receipt code.
The truth-request bit is irrelevant. Every recursive child is both
accepted and strictly smaller in the actual numerical receipt coding. -/
inductive ReceiptShape (r:M) : Prop
  | atom (l n:Bool) (t u:M) :
      ⟦tag I,r⟧=lit (atomTag l n) → ⟦payload I,r⟧=pairN t u →
      ⟦form I,r⟧=atomRawM l n t u → Z<ₚ at1 termHeightPR t → Z<ₚ at1 termHeightPR u → ReceiptShape r
  | binary (disj:Bool)(a b:M) :
      ⟦tag I,r⟧=lit (if disj then 5 else 4) → ⟦payload I,r⟧=pairN a b →
      ⟦form I,r⟧=binRawM disj ⟦form I,a⟧ ⟦form I,b⟧ → a<ₚ r → acceptedM a → b<ₚ r → acceptedM b → ReceiptShape r
  | existential (x v a:M) :
      ⟦tag I,r⟧=lit 6 → ⟦payload I,r⟧=pairN x (pairN v a) →
      ⟦form I,r⟧=pairN (lit 4) (pairN (lit 5) (pairN x (pairN (lit 4) ⟦form I,a⟧))) →
      a<ₚ r → acceptedM a → ReceiptShape r
  | universal (x b a rows:M) :
      ⟦tag I,r⟧=lit 7 → ⟦payload I,r⟧=pairN x (pairN b (pairN a rows)) →
      ⟦form I,r⟧=allRawM x b ⟦form I,a⟧ → Z<ₚ at1 termHeightPR b → at2 varPR b x=Z →
      a<ₚ r → acceptedM a → ReceiptShape r

theorem atomShape (r:M)(l n:Bool)(h:holdsM acceptedM I r (atomic (atomTag l n) l n)) : ReceiptShape r := by
  let t:=Aperture.PRA.Packed.F ⟦payload I,r⟧
  let u:=Aperture.PRA.Packed.G ⟦payload I,r⟧
  have ep:⟦payload I,r⟧=pairN t u := (decodePair _).symm
  apply ReceiptShape.atom l n t u
  · cases l <;> cases n <;> simpa only [holdsM,runCM] using h.1
  · exact ep
  · cases l <;> cases n <;>
      simp only [atomic,both,holdsM,unlessSyntax,runCM,runIM,atom,neg,runPM,runFM,runTM,atomRawM,atomTag,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,true_and,and_true,t,u] at h ⊢ <;> exact h.2.1
  · cases l <;> cases n <;> simpa only [termOK,holdsM,runCM,show (lit 0:M)=Z from rfl,runHeightM,runFM,t] using h.2.2.1
  · cases l <;> cases n <;> simpa only [termOK,holdsM,runCM,show (lit 0:M)=Z from rfl,runHeightM,runTM,u] using h.2.2.2.1

theorem binaryShape (r:M)(d:Bool)(h:holdsM acceptedM I r (binary (if d then 5 else 4) d)) : ReceiptShape r := by
  let a:=Aperture.PRA.Packed.F ⟦payload I,r⟧
  let b:=Aperture.PRA.Packed.G ⟦payload I,r⟧
  have ep:⟦payload I,r⟧=pairN a b := (decodePair _).symm
  apply ReceiptShape.binary d a b
  · cases d <;> simpa only [holdsM,runCM] using h.1
  · exact ep
  · cases d <;>
      simp only [binary,both,holdsM,unlessSyntax,runCM,runIM,orE,andE,implies,neg,runPM,runFM,runTM,binRawM,
        Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,fieldForm,a,b,true_and,and_true] at h ⊢ <;> exact h.2.2.2.1
  · simpa only [runFM,runTM,runIM,a,b] using h.2.1.1
  · simpa only [runFM,runTM,runIM,a,b] using h.2.1.2
  · simpa only [runFM,runTM,runIM,b] using h.2.2.1.1
  · simpa only [runFM,runTM,runIM,b] using h.2.2.1.2

theorem exShape (r:M)(h:holdsM acceptedM I r existential) : ReceiptShape r := by
  let p:=⟦payload I,r⟧
  let x:=Aperture.PRA.Packed.F p
  let v:=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G p)
  let a:=Aperture.PRA.Packed.G (Aperture.PRA.Packed.G p)
  have ep:p=pairN x (pairN v a):=by
    unfold x v a
    rw [decodePair,decodePair]
  apply ReceiptShape.existential x v a (by simpa only [holdsM,runCM] using h.1) ep
  · simp only [existential,both,holdsM,runCM,runIM,existsE,forallE,neg,runPM,runFM,runTM,fieldForm,p,x,v,a,true_and,and_true] at h ⊢
    exact h.2.2.1
  · simpa only [runFM,runTM,runIM,p,a] using h.2.1.1
  · simpa only [runFM,runTM,runIM,p,a] using h.2.1.2

theorem allShape (r:M)(h:holdsM acceptedM I r universal) : ReceiptShape r := by
  let p:=⟦payload I,r⟧
  let x:=Aperture.PRA.Packed.F p
  let b:=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G p)
  let a:=Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G p))
  let rows:=Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G p))
  have ep:p=pairN x (pairN b (pairN a rows)):=by
    unfold x b a rows
    rw [decodePair,decodePair,decodePair]
  apply ReceiptShape.universal x b a rows (by simpa only [holdsM,runCM] using h.1) ep
  · simp only [universal,both,holdsM,runCM,runIM,boundedE,forallE,implies,atom,runPM,runFM,runTM,allRawM,fieldForm,p,x,b,a,true_and,and_true,show (lit 0:M)=Z from rfl] at h ⊢
    exact h.2.2.2.2.1
  · simpa only [termOK,holdsM,runCM,show (lit 0:M)=Z from rfl,runHeightM,runFM,runTM,b,p] using h.2.1
  · have hv:=h.2.2.1
    simp only [holdsM,runCM] at hv
    change eval (two varPR (F (T (payload I))) (F (payload I))) (push r Fin.elim0)=lit 0 at hv
    rw [twoE] at hv
    change at2 varPR ⟦F (T (payload I)),r⟧ ⟦F (payload I),r⟧=lit 0 at hv
    simpa only [runFM,runTM,b,p,x,show (lit 0:M)=Z from rfl] using hv
  · simpa only [runFM,runTM,runIM,a,p] using h.2.2.2.1.1
  · simpa only [runFM,runTM,runIM,a,p] using h.2.2.2.1.2

/-- Actual guard inversion, not an assumed abstract syntax tree predicate.
Works even for nonstandard receipt codes. -/
theorem acceptedShape (r:M)(h:acceptedM r) : ReceiptShape r := by
  have ok:= (acceptsLocalModel guard r).mp h
  change holdsM acceptedM I r guard at ok
  obtain ⟨_,h⟩:=ok
  obtain ⟨g,hg,hr⟩:=(holdsEither _ _ _ _).mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact atomShape r false false hr
  · exact atomShape r true false hr
  · exact atomShape r false true hr
  · exact atomShape r true true hr
  · exact binaryShape r false hr
  · exact binaryShape r true hr
  · exact exShape r hr
  · exact allShape r hr
#print axioms acceptedShape
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
