import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroGoodModel
import OriginalSeedRecoder.Transport.ZeroPayloadRead

/-! Transport along a represented wire. A nonzero direction need not
itself be one, even though a newly installed guard uses the literal one.
The two hit branches therefore separately check direction and colour. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvLit put out guardBox pin)
variable {γ d root x k y j a b v s h w z r c t p q : M}

def receiveCert (d c z t v : M) := guardCert d (pin c z) Z t (payload v)
def sendCert (d c z t v : M) := protectedCert d
  (tagCert c z (lo t) (guardCert d (pin c z) O (reveal (lo t)) v))

def wireNext (d w z r b v s : M) :=
  ready b
    (eqv (wt w) (lit 0) (guardCert d (Exec.gapAt z) (Exec.flip r) b v)
      (eqv (wt w) (lit 1) (cond r (receiveCert d (wd w) z b v) (sendCert d (wd w) z b v))
        (eqv (wt w) (lit 2) (protectedCert d (arrCert w z r b v))
          (protectedCert d (uniCert w z r b v))))) s


declare_model_quote qZWireNext for wireNext [a, b, c, d, e, f, g] unfolding [wireNext, receiveCert, sendCert]


theorem sendAt (ok : c = Z ∨ z ≠ Z) (cg : c ≤ₚ γ) (rn : r ≠ Z)
    (d root x k y j h : M) :
    Exec.Rule d γ root x k y j 7 (pairN (hitTicket h c) (pairN z r)) (pairN h (pairN z r))
      (out (Exec.protect d (Exec.tagged c z (guardBox d (pin c z) O x))) k)
      (out (Exec.protect d (Exec.tagged c z (guardBox d (pin c z) O y))) j)
      (Exec.wireDigit (hitTicket h c)) := by
  have v := Exec.wireRule d γ root x k y j (Exec.ticket h 1 c) h z r
  have e : Exec.ticketWire d x k (Exec.ticket h 1 c) z r = Exec.hit d c x k z r := by
    simp (config := {decide := true}) only
      [Exec.ticketWire,Exec.ticket,fstPair,sndPair,Exec.condLit,eqvLit,ite_false,ite_true]
  rw [e,Exec.hitChoice _ _ _ _ _ _ _ _ cg,Exec.hitAllowed _ _ _ _ ok,condNZ rn,
    Exec.hitAllowed _ _ _ _ ok,condNZ rn] at v
  exact v

theorem receiveStep (root h : M) (v0 : Holds actual W γ d x y a v) (cg : c ≤ₚ γ)
    (p0 : pull d c z a b) (kn : Kont actual runTime γ d k j b s) :
    Adv γ d root x (put 7 (pairN (hitTicket h c) (pairN z Z)) k)
      y (put 7 (pairN h (pairN z Z)) j) (ready b (receiveCert d c z b v) s) := by
  obtain ⟨ta,ok,rd,mv⟩ := pullIff.mp p0
  rw [ta] at v0
  obtain ⟨ea,eb,body⟩ := v0.atomic rd
  exact advances (ea.receiveRule eb ok cg d root k j h)
    (Good.ready root (Holds.guard (leR d) mv body) kn)

theorem sendStep (root h : M) (v0 : Holds actual W γ d x y a v) (cg : c ≤ₚ γ)
    (rn : r ≠ Z) (p0 : pull d c z b a) (kn : Kont actual runTime γ d k j b s) :
    Adv γ d root x (put 7 (pairN (hitTicket h c) (pairN z r)) k)
      y (put 7 (pairN h (pairN z r)) j) (ready b (sendCert d c z b v) s) := by
  obtain ⟨tb,ok,rd,mv⟩ := pullIff.mp p0
  have flip := movingFlip mv
  rw [Exec.flip,condZ] at flip
  have held := Holds.guard (leR d) flip v0
  have boxed := (Holds.tag c z held rd (Exec.Saved.guard ..) (Exec.Saved.guard ..)).install
  have wanted : Holds actual W γ d
      (Exec.protect d (Exec.tagged c z (guardBox d (pin c z) O x)))
      (Exec.protect d (Exec.tagged c z (guardBox d (pin c z) O y))) b (sendCert d c z b v) := by
    exact Eq.mp (congrArg (fun t => Holds actual W γ d _ _ t (sendCert d c z b v)) tb.symm) boxed
  exact advances (sendAt ok cg rn d root x k y j h) (Good.ready root wanted kn)

theorem onWire (root : M) (v0 : Holds actual W γ d x y a v)
    (wr : actual.Wires d w z r a b) (ww : Runtime.WellWire runTime γ w)
    (kn : Kont actual runTime γ d k j b s) :
    Adv γ d root x (put 7 (pairN w (pairN z r)) k)
      y (put 7 (pairN (F w) (pairN z r)) j) (wireNext d w z r b v s) := by
  have card0 := actualWires.mp wr
  have w0 : wellWire γ w := WIff.mp ww
  rcases ticketShape card0 with hb|hh|ha|hu
  · rw [hb] at card0 ⊢
    have mv := (cardBlank ..).mp card0
    simp only [wireNext,wt,blankTicket,fstPair,sndPair,Exec.eqvHit _ _ (show (Z:M) = lit 0 from rfl)]
    exact advances (Exec.applyBlank d γ root x k y j (F w) z r)
      (Good.ready root (Holds.guard (leR d) mv v0) kn)
  · rw [hh] at card0 w0 ⊢
    have cg := wellWire_hit w0
    simp only [wireNext,wt,wd,hitTicket,fstPair,sndPair,Exec.eqvMiss _ _ (show (O:M) ≠ lit 0 from Equations.nz _),
      Exec.eqvHit _ _ (show (O:M) = lit 1 from rfl)]
    rcases (cardHit ..).mp card0 with ⟨rfl,h⟩|⟨nz,h⟩
    · rw [condZ];exact receiveStep root _ v0 cg h kn
    · rw [condNZ nz];exact sendStep root _ v0 cg nz h kn
  · rw [ha] at card0 ww ⊢
    have posi := pos ((cardArr ..).mp card0).1
    have held := Holds.wrapA (by simp only [wt,arrTicket,sndPair,fstPair]) v0 card0 ww
    have act := Exec.applyArr d γ root x k y j (P (F w)) (F (wd w)) (G (wd w)) z r
    rw [posi] at act
    simp (config := {decide := true}) only [wireNext,wt,wd,arrTicket,fstPair,sndPair,eqvLit,↓reduceIte]
    simp only [wd,arrTicket,fstPair,sndPair] at held
    exact advances act (Good.ready root held.install kn)
  · rw [hu] at card0 ww ⊢
    have posi := pos ((cardBox ..).mp card0).1
    have held := Holds.wrapU (by simp only [wt,boxTicket,sndPair,fstPair]) v0 card0 ww
    have act := Exec.applyBox d γ root x k y j (P (F w)) (wd w) z r
    rw [posi] at act
    simp (config := {decide := true}) only [wireNext,wt,wd,boxTicket,fstPair,sndPair,eqvLit,↓reduceIte]
    simp only [wd,boxTicket,fstPair,sndPair] at held
    exact advances act (Good.ready root held.install kn)

#print axioms onWire
end Aperture.PRA.Finite.Expr.Data
