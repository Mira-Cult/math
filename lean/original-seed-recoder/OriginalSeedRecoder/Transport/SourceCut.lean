import OriginalSeedRecoder.Transport.SourceConnectBind

/-! Binary cut. Its two inherited children receive a fresh port of
    opposite polarity, both at the same absolute allocation slot. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


theorem splitReserve {x y d : M} (k : supN x y ⊕ₚ lit 16 ≤ₚ d) :
    x ⊕ₚ lit 16 ≤ₚ d ∧ y ⊕ₚ lit 16 ≤ₚ d := by
  obtain ⟨a,b⟩ := supLe.mp (leR (supN x y))
  exact ⟨leTrans (leAddRight a _) k,leTrans (leAddRight b _) k⟩

def part9 : Slice where
  fst := inherited (fun _ h _ _ v d e D g n a b => addR v d e D g n a b h)
  snd := inherited (fun _ h _ _ v d e D g n a b => addL v d e D g n a b h)
  glue := joint (fun u w _ h _ _ _ _ e _ _ _ _ _ => appAt (childR e h u) (childL e h w))

theorem step9 (M : Type) [Ops M] [Model M] : Step M 9 part9 := by
  intro c h p q v d e D g n a b u w
  dsimp only
  intro good left right ready
  obtain ⟨ctx,k,bound,ok,en,tok,num,ant,suc⟩ := ready
  obtain ⟨_,_,_,np,nq,hp,hq,lp,rq,r⟩ := (Checker.rule9 c h p q _).mp (pos good.2).symm
  rw [restrictL r] at ant
  rw [restrictR r] at suc
  rw [costEq (scan9 h p q),descHeight] at bound
  obtain ⟨h16,hrest⟩ := splitReserve bound
  obtain ⟨hp16,hq16⟩ := splitReserve hrest
  have h2 : View.depth h ⊕ₚ lit 2 ≤ₚ d :=
    leTrans (leAddLeft _ (leSucc (leSucc (leZ _)))) h16
  have l := left (by decide)
  have j := right (by decide)
  simp only [part9,inherited,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair] at l j
  have lx := runR l ctx k hp16 ok en tok num ant suc lp
    (by rw [←hp,cons_decode np];rfl) h2
  have ry := runL j ctx k hq16 ok en tok num ant suc
    (by rw [←hq,cons_decode nq]) rq.symm h2
  rw [Done,emit9]
  simp only [part9,joint,readReq,premise,taskN,nodeN,requestN,omega_quote,fstPair,sndPair]
  exact lx.app ry (interpGood en h).neg.1 botGood.1

#print axioms step9
end Aperture.PRA.Finite.Expr.Plain
