import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalPiBridge
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.Bridge Aperture.Code Aperture.Batch

def piTest {Γ p} (d : PiBridge (.nat::Γ) p) : Term Γ FTy :=
  .lam (
    let n:=unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)
    let m:=unary Aperture.Code.second (.var (Γ:=.nat::Γ) .here)
    let r : Ren (.nat::Γ) (.nat::.nat::Γ):=Ren.under (fun {_} i=>.there i)
    let row:=(d.rename r).subst (Sub.single n)
    .app row.test m)

def piExtract {Γ p} (d : PiBridge (.nat::Γ) p) : Term Γ (arrows (.nat::(shape p).counter) .nat) :=
  let C:=.nat::(shape p).counter
  let r : Ren Γ (bindCtx C Γ):=liftRen C Γ
  let args:=Pack.args C Γ
  let n:=headPack args
  let c:=tailPack args
  let row:=(d.rename r.under).subst (Sub.single n)
  Term.abstract C Γ (bin (pair (.proj 0) (.proj 1)) n (Pack.callOne (shape p).counter row.extract c))

def piRefute {Γ p} (d : PiBridge (.nat::Γ) p) :
    Pack Γ ((.nat::(shape p).counter).map (arrows (.nat::((shape p).witness.map (arrows [.nat]))))) :=
  let V:=(shape p).witness.map (arrows [.nat])
  let W:=.nat::V
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let args:=Pack.args W Γ
  let k:=headPack args
  let s:=tailPack args
  let n:=unary Aperture.Code.first k
  let m:=unary Aperture.Code.second k
  let row:=(d.rename r.under).subst (Sub.single n)
  let w:=Pack.call [.nat] (shape p).witness s (Pack.one n)
  .abstract W Γ (.cons n (Pack.call (.nat::(shape p).witness) (shape p).counter row.refute (.cons m w)))

def PiBridge.all0 {Γ p} (x : Nat) (d : PiBridge (.nat::Γ) p) : PiBridge Γ (.all0 x p) :=
  ⟨piTest d,Pack.abstract [.nat] Γ d.canonical,piExtract d,piRefute d⟩

theorem piTestExact {Γ p} (d : PiBridge (.nat::Γ) p) (f : Nat→Nat) (ρ : DEnv Γ) (z : Nat) :
    (piTest d).den f ρ z=d.test.den f (extendD ρ (decode z).1) (decode z).2 := by
  let n:=unary Aperture.Code.first (.var (Γ:=.nat::Γ) .here)
  let m:=unary Aperture.Code.second (.var (Γ:=.nat::Γ) .here)
  let r : Ren (.nat::Γ) (.nat::.nat::Γ):=Ren.under (fun {_} i=>.there i)
  let δ : DEnv (.nat::Γ):=extendD ρ z
  have ne : n.den f δ=(decode z).1:=by unfold n; rw [unary_den,runFirst]; rfl
  have me : m.den f δ=(decode z).2:=by unfold m; rw [unary_den,runSecond]; rfl
  have a:=(d.rename r).subst_exact (Sub.single n) f (extendD δ (n.den f δ)) δ (fun {_} i=>Sub.single_den n f δ i)
  have b:=d.rename_exact r f (extendD ρ (n.den f δ)) (extendD δ (n.den f δ))
    (by intro A i; cases i <;> rfl)
  change ((d.rename r).subst (Sub.single n)).test.den f δ (m.den f δ)=_
  rw [a.1,b.1,ne,me]

theorem piExtractExact {Γ p} (d : PiBridge (.nat::Γ) p) (x : Nat) (f : Nat→Nat) (ρ : DEnv Γ)
    (n : Nat) (c : Values (shape p).counter) :
    (d.all0 x).answer f ρ (.cons n c)=encode n (d.answer f (extendD ρ n) c) := by
  let C:=.nat::(shape p).counter
  let r : Ren Γ (bindCtx C Γ):=liftRen C Γ
  let δ : DEnv (bindCtx C Γ):=bindEnv C ρ (.cons n c)
  let args:=Pack.args C Γ
  let nt:=headPack args
  let ct:=tailPack args
  let row:=(d.rename r.under).subst (Sub.single nt)
  change Values.callOne C ((Term.abstract C Γ
    (bin (pair (.proj 0) (.proj 1)) nt (Pack.callOne (shape p).counter row.extract ct))).den f ρ) (.cons n c)=_
  rw [Term.abstract_den,bin_den,Pack.den_callOne]
  have ntE: (nt.den f δ)=n := (headPackExact args f δ).trans (congrArg headVal (Pack.args_den C Γ f ρ (.cons n c)))
  have ctE: (ct.den f δ)=c := (tailPackExact args f δ).trans (congrArg tailVal (Pack.args_den C Γ f ρ (.cons n c)))
  have a:=(d.rename r.under).subst_exact (Sub.single nt) f (extendD δ (nt.den f δ)) δ (fun {_} i=>Sub.single_den nt f δ i)
  have b:=d.rename_exact r.under f (extendD ρ (nt.den f δ)) (extendD δ (nt.den f δ))
    (by intro A i; cases i with | here=>rfl | there j=>exact liftRen_den C Γ ρ (.cons n c) j)
  unfold row
  rw [a.2.2.1,b.2.2.1,ntE,ctE]
  change (pair (.proj 0) (.proj 1) : PR 2).eval (cons _ (cons _ Fin.elim0))=_
  rw [runPair]
  rfl

#print axioms piTestExact
#print axioms piExtractExact
end Ground.Elementary.Functional
