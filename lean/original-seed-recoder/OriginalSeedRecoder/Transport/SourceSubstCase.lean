import OriginalSeedRecoder.Transport.SourceReflexive
import OriginalSeedRecoder.Transport.PortNat
import OriginalSeedRecoder.Transport.SourcePermit

/-! Both equality-substitution leaves use the very same two incoming
ports. For positive sorts the formula is checked under a freshly added
placeholder. The arithmetic lookup table survives that extension
unchanged, by depthMiss. No recheck under the unextended context is
assumed. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
variable {M : Type} [Ops M] [Model M]

open Relay
open View (equal interp tm Normal depth)
open Checker (substM)
variable {s i e g a v d n z x y D c : M}
open Checker (wfM pushM hasM)

abbrev Operation := ∀ {M : Type} [Ops M], M → M → M → M → M → M → M → M → M → M → M

def ReadsOperation (T : Operation) (M : Type) [Ops M] :=
  ∀ a b c d e f g h i j : PR 1, ∀ u : M,
    at1 (T a b c d e f g h i j) u =
      T (at1 a u) (at1 b u) (at1 c u) (at1 d u) (at1 e u) (at1 f u)
        (at1 g u) (at1 h u) (at1 i u) (at1 j u)

def SetCase (T : Operation) (M : Type) [Ops M] :=
  ∀ {v d D g e c s j k n a i z : M},
    Clean g → Normal e → View.eH (S s) ⊕ₚ lit 12 ≤ₚ d → s ≤ₚ v →
    Nums c e D g n → Checker.ContextOK c → wfM c a ≠ Z → Checker.normF a = a →
    depth a ⊕ₚ lit 3 ≤ₚ d → Var g i (relation e s j k) → Var g z (Relay.side e s Z j a) →
    Proves nativeB v d D g (T v g e n s j k a i z)
      (substN v (S s) a n (width g) i z) (Relay.side e s Z k a)

def transportCert (T : Operation) (v g e n s x y a i z : M) :=
  cond s (transportNatCert v e g n x y a i z) (T v g e n (P s) (G x) (G y) a i z)

theorem checkedTransport (T : Operation) (hs : SetCase T M)
    (ok : Clean g) (en : Normal e)
    (bound : supN (View.eH s) (depth a) ⊕ₚ lit 16 ≤ₚ d)
    (nums : Nums c e D g n) (hc : Checker.ContextOK c) (level : F c = S (S v))
    (t : s <ₚ F c) (hx : hasM c s x ≠ Z) (hy : hasM c s y ≠ Z)
    (wf : wfM (pushM c s) a ≠ Z) (can : Checker.normF a = a)
    (u : Var g i (interp e (Checker.equality s x y)))
    (f : Var g z (interp e (substM s Z x a))) :
    Proves nativeB v d D g (transportCert T v g e n s x y a i z)
      (substN v s a n (width g) i z) (interp e (substM s Z y a)) := by
  change Var g i (interp e (pairN O (pairN s (pairN x y)))) at u
  rw [View.interpEq] at u
  have b := supLe.mp (leR (supN (View.eH s) (depth a)))
  have ka := leTrans (leAddRight b.2 _) bound
  rcases Checker.peel s with rfl|⟨j,rfl⟩
  · rw [transportCert,condZ]
    exact transportNatT ok en ka nums hx hy u f
  have lim : j ≤ₚ v := by rw [level] at t;exact lePred (lePred t)
  have raised : Nums (pushM c (S j)) e D g n := by
    rw [Nums,Checker.depthMiss hc (Equations.nz _)]
    exact nums
  have m := leTrans (leAddLeft _ (leLiteral (show 12 ≤ 16 by decide))) (leTrans (leAddRight b.1 _) bound)
  have r := leTrans (leAddLeft _ (leLiteral (show 3 ≤ 16 by decide))) ka
  have ex : pairN (S j) (G x) = x := by rw [←Checker.typeOf hx,pair_decode]
  have ey : pairN (S j) (G y) = y := by rw [←Checker.typeOf hy,pair_decode]
  have xt : tm e x = col e j (G x) := by rw [←ex,View.tmSet,sndPair];rfl
  have yt : tm e y = col e j (G y) := by rw [←ey,View.tmSet,sndPair];rfl
  rw [xt,yt] at u
  rw [←ex] at f
  rw [transportCert,condS,predS]
  have z := hs ok en m lim raised (Checker.ctxOK hc _) wf can r u f
  rw [Relay.side,ey] at z
  exact z

theorem canon28 {h : M} (e : Checker.dataN 28 h = h) :
    Checker.normF (G (G (G h))) = G (G (G h)) := by
  have u := congrArg G (congrArg G (congrArg G e))
  rw [Checker.dataN,sndPair,sndPair,sndPair] at u;exact u

theorem slot1 (a : M) : slot O a = head (tail a) := by
  change head (Rows.drop (S Z) a) = _
  rw [Rows.dropS,Rows.dropZ]

def part28 (T : Operation) : Slice where
  glue := joint (fun _ _ _ h _ _ v _ e _ g n a b =>
    appAt (fetchAt g (head b)) (transportCert T v g e n (F h) (F (G h)) (F (G (G h)))
      (G (G (G h))) (head a) (slot O a)))

theorem step28via (T : Operation) (M : Type) [Ops M] [Model M]
    (qT : ReadsOperation T M) (sT : SetCase T M) : Step M 28 (part28 T) := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good _ _ ready
  obtain ⟨ctx,level,bound,ok,en,_,nums,ant,suc⟩ := ready
  obtain ⟨⟨⟨⟨hs,hx⟩,hy⟩,wf⟩,r⟩ := (Checker.rule28 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan28 h p q),descHeight] at bound
  have norm := canon28 ((Checker.shape (t:=28) (by decide) (by decide) h p q).mp good.1).1
  rw [Done,emit28]
  unfold ReadsOperation at qT
  simp only [part28,joint,readReq,premise,taskN,nodeN,requestN,transportCert,qT,omega_quote,fstPair,sndPair]
  refine Proves.app suc.topR.get ?_ (interpGood en _).1 botGood.1
  rw [slot1]
  exact checkedTransport T sT ok en bound nums ctx level hs hx hy wf norm ant.topL ant.tail.topL

#print axioms checkedTransport
#print axioms step28via
end Aperture.PRA.Finite.Expr.Plain
