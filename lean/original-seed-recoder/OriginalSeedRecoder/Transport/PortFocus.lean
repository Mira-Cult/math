import OriginalSeedRecoder.Transport.PortRows

/-! Moving a counted occurrence to the front. The changing induction parameter carries its index and the corresponding remaining names; no search over proof codes. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Checker (insertM updateM base updateZ updateS updateT slotT widthT)

def portVarTest {a b c d e : M → M}
    (f : Num a) (v : Num b) (g : Num c) (i : Num d) (x : Num e) :
    Test fun u => Var (c u) (d u) (port (a u) (b u) (e u)) := by
  refine ⟨knowsN g.code i.code (port f.code v.code x.code),?_⟩
  intro u;rw [qSourceknowsN,qPort,f.eval,v.eval,g.eval,i.eval,x.eval,varIff]

def Focus (xs i ns a f e g : M) :=
  i ≤ₚ width xs → Ports f e g (insertM i a xs) ns →
    Var g (slot i ns) (port f e a) ∧ Ports f e g xs (updateM Z i ns)
def FocusArg (xs r : M) :=
  Focus xs (F r) (F (G r)) (F (G (G r))) (F (G (G (G r))))
    (F (G (G (G (G r))))) (G (G (G (G (G r)))))

def focusTest : Test (M:=M) fun u => FocusArg (F u) (G u) :=
  let l := (Num.arg (M:=M)).fst
  let r := (Num.arg (M:=M)).snd
  let i := r.fst
  let ns := r.snd.fst
  let a := r.snd.snd.fst
  let f := r.snd.snd.snd.fst
  let e := r.snd.snd.snd.snd.fst
  let g := r.snd.snd.snd.snd.snd
  (Test.le i (widthT l)).imp ((portsTest f e g (updateT a.succ i l) ns).imp
    ((portVarTest f e g (slotT i ns) a).and (portsTest f e g l (updateT Num.zero i ns))))

theorem focusZero (xs ns a f e g : M) : Focus xs Z ns a f e g := by
  intro _ p
  rw [insertM,updateZ,Checker.base,condS,predS] at p
  rw [updateZ,Checker.base,condZ]
  have s : slot Z ns = head ns := by change head (Rows.drop Z ns) = _;rw [dropZ]
  rw [s]
  exact ⟨p.head,p.tail⟩

theorem focusNext (b xs i ns a f e g : M)
    (ih : Focus xs i (tail ns) a f e g) : Focus (consN b xs) (S i) ns a f e g := by
  intro h v
  rw [widthCons] at h
  rw [insertM,updateS] at v
  rcases splitCons ns with rfl|⟨j,t,rfl⟩
  · exact False.elim (v.ne rfl)
  · rw [tailCons] at ih
    have p := v.tail;rw [tailCons] at p
    have q := ih (lePred h) p
    have z := v.head
    rw [headCons] at z
    rw [slotS,updateS]
    exact ⟨q.1,.cons z q.2⟩

theorem focusAll (xs i ns a f e g : M) : Focus xs i ns a f e g := by
  have q := Checker.byLists FocusArg focusTest
    (fun _ u => pairN (P (F u)) (pairN (tail (F (G u))) (G (G u))))
    (Num.arg.snd.fst.predecessor.pairCode
      (Num.arg.snd.snd.fst.tlN.pairCode Num.arg.snd.snd.snd))
    (by intro u;unfold FocusArg
        rcases Checker.peel (F u) with k|⟨m,k⟩
        · rw [k];exact focusZero _ _ _ _ _ _
        · rw [k];intro h;rw [widthNil] at h;exact False.elim (noSuccZ _ h))
    (by intro b l u ih;unfold FocusArg at ih ⊢
        simp only [fstPair,sndPair] at ih
        rcases Checker.peel (F u) with k|⟨m,k⟩
        · rw [k];exact focusZero _ _ _ _ _ _
        · rw [k,predS] at ih;rw [k];exact focusNext _ _ _ _ _ _ _ _ ih)
    xs (pairN i (pairN ns (pairN a (pairN f (pairN e g)))))
  simp only [FocusArg,fstPair,sndPair] at q
  exact q

variable {f e g i a xs ns : M}

theorem Ports.erase (v : Ports f e g (insertM i a xs) ns) (h : i ≤ₚ width xs) :
    Var g (slot i ns) (port f e a) ∧ Ports f e g xs (updateM Z i ns) :=
  focusAll _ _ _ _ _ _ _ h v

theorem Ports.moved (v : Ports f e g (insertM i a xs) ns) (h : i ≤ₚ width xs) :
    Ports f e g (consN a xs) (picked i ns) :=
  .cons (v.erase h).1 (v.erase h).2

theorem Ports.exchange
    (v : Ports f e g (insertM i (Aperture.PRA.head xs) (Aperture.PRA.tail xs)) ns)
    (k : xs ≠ Z) (h : i ≤ₚ Checker.count (Aperture.PRA.tail xs)) :
    Ports f e g xs (picked i ns) := by
  rw [Checker.countE] at h
  have t := v.moved h
  rw [cons_decode k] at t;exact t

#print axioms Ports.exchange
end Aperture.PRA.Finite.Expr.Plain
