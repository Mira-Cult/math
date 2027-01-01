import ClockStageOrdinal
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeQuery.ClockEarlyOrdinal
open Aperture.Graded Aperture.Graded.RoleContext Aperture.Graded.RoleContext.PrivateFrames
open Ordinal
noncomputable section

def Power (h : Nat) : Ordinal.{0} := omega0 ^ (h : Ordinal.{0})

theorem powerPos (h : Nat) : 1≤Power h :=
 Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)

theorem powerMono {h j : Nat} (hh : h≤j) : Power h≤Power j :=
 opow_le_opow_right omega0_pos (by exact_mod_cast hh)

theorem budgetToNextPower (b : Ordinal.{0}) (h n : Nat) :
 Budget b (Power h) n+1≤b+Power (h+1) := by
 unfold Budget Power
 have hcast : (↑(h+1):Ordinal.{0})=↑h+1 := Nat.cast_succ h
 rw [hcast,opow_add_one]
 have hp : 1≤(omega0 : Ordinal.{0}) ^ (h : Ordinal.{0}) := powerPos h
 calc
   b+omega0^(h:Ordinal.{0})*↑(2*n+2)+1 ≤ b+omega0^(h:Ordinal.{0})*↑(2*n+2)+omega0^(h:Ordinal.{0}) :=
     add_le_add_right hp _
   _ = b+omega0^(h:Ordinal.{0})*↑(2*n+3) := by
     have he : (↑(2*n+3) : Ordinal.{0})=↑(2*n+2)+1 := by
       exact_mod_cast (show 2*n+3=(2*n+2)+1 by omega)
     rw [he,mul_add,mul_one,add_assoc]
   _ ≤ b+omega0^(h:Ordinal.{0})*omega0 :=
     add_le_add_right (mul_le_mul_right (natCast_lt_omega0 (2*n+3)).le _) _

/-- Full ordinal rank of an actual gate, charged for all previously
captured actual gate payloads, and bounded by the finite small-input
height of an actual count-normalized representative. -/
theorem gateRankBound {f f' : V} {h : Nat}
 (hf : GateReady f) (hf' : GateReady f')
 (hs : Early.Stops (clock 0 4) (FiniteHeight.askScene f))
 (hm : BoxMatch NormRel f f') (hN : FiniteHeight.Bound h (FiniteHeight.askScene f'))
 (b : Ordinal.{0}) (hstock : Stock (fun g=>gateRank g≤b) f) :
 gateRank f≤b+Power (h+1) := by
 unfold gateRank FiniteHeight.askScene
 change Early.Stops (clock 0 4) (.run (wrap 4 (.tag 0 0 (.gate f))) [.ask f]) at hs
 rw [eRankNext hs]
 apply Ordinal.iSup_le
 intro a
 have hs' := stopNext hs a
 have hs'' : Early.Stops (clock 0 4) (.run (wrap 4 (.num a true)) [.call (wrap 4 f),.observe]) := hs'
 obtain ⟨n,hn⟩:=FiniteHeight.stopsBound hs''
 have hc : BirthCharge (Power h) (wrap 4 (.num a true)) [.call (wrap 4 f)] := by
   intro g j hb hg hgs c hst
   obtain ⟨g',hgb,hg',hmatch⟩:=gateBirthNormalize hf hf' hm ⟨j,hb⟩
   have ha : normCount a≤1 := by unfold normCount; split <;> omega
   obtain ⟨j',hj',hbound⟩:=FiniteHeight.gateBirthDecrease hN ha hgb
   exact (gateRankBound hg hg' hgs hmatch hbound c hst).trans (add_le_add_right (powerMono (show j'+1≤h by omega)) c)
 have hstage := stageRank (n:=n) (b:=b) (p:=Power h) (u:=[.call (wrap 4 f)])
   (powerPos h) (by exact ⟨trivial,trivial⟩) (.askFirst a hf (.nil _) trivial)
   hs'' hn (by exact ⟨trivial,hstock,trivial,trivial⟩) hc
 exact (add_le_add hstage le_rfl).trans (budgetToNextPower b h n)
 termination_by h
 decreasing_by omega

theorem initialRank (p : Nat) :
 eRank (.run .dot [.build p [wrap 4 .dot],.observe])+1≤omega0^omega0 := by
 obtain ⟨h,hN⟩:=FiniteHeight.initialBound p
 have hs := stopNext (Early.clockStops 0 4) p
 have hg := launchGood p
 have hc : BirthCharge (Power h) .dot [.build p [wrap 4 .dot]] := by
   intro f j hb hf hfs c hst
   obtain ⟨f',m,hb',hm⟩:=hb.normalize (k:=[.observe]) (l:=[.observe])
     .dot (.build (.cons (.guard .dot) .nil) .nil) hg hg
   have hf' := hb'.ready (k:=[.observe]) hg
   obtain ⟨j',hj',hbound⟩:=FiniteHeight.initialBirthDecrease hN hb'
   exact (gateRankBound hf hf' hfs hm hbound c hst).trans (add_le_add_right (powerMono (show j'+1≤h by omega)) c)
 have hstage := stageRank (n:=h) (b:=0) (p:=Power h) (u:=[.build p [wrap 4 .dot]])
   (powerPos h) (by exact ⟨trivial,trivial⟩) hg hs hN
   (by exact ⟨trivial,⟨trivial,trivial⟩,trivial,trivial⟩) hc
 have hb := (add_le_add hstage le_rfl).trans (budgetToNextPower 0 h h)
 simp only [zero_add] at hb
 exact hb.trans (opow_le_opow_right omega0_pos (natCast_lt_omega0 (h+1)).le)

theorem earlyRootBound : eRank (Aperture.Graded.start : S)≤omega0^omega0 := by
 change eRank (.run .dot [.launch])≤omega0^omega0
 rw [eRankNext (Early.clockStops 0 4)]
 apply Ordinal.iSup_le
 intro p
 exact initialRank p

#print axioms gateRankBound
#print axioms earlyRootBound
end
end NativeQuery.ClockEarlyOrdinal
