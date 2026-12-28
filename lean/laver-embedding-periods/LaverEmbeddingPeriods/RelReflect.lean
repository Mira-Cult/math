import LaverEmbeddingPeriods.RelJudge
import LaverEmbeddingPeriods.LiftSupply

/-! The two directions of the reflection argument use *different*
facts about the same formula. There is no hypothesis giving a universal
satisfaction quoter, even for all small structures in a fixed model. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces.Binary
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {A B C S D N cap h g z : V} {L o : Index → V} {i : Index}

theorem peel (tr : Transitive m S) (cs : m C S) :
    Sat m S (push g (push C (triple A B h))) (smallBody judge) ↔
    Transitive m C ∧ Sat m S (triple A C h) judge ∧
      Sat m S (triple A C g) judge ∧ Sat m S (triple A B g) records := by
  let σ := push g (push C (triple A B h))
  exact and_congr (trans_code tr σ 1 cs) (and_congr (scoped3 tr σ judge 2 1 4)
    (and_congr (scoped3 tr σ judge 2 1 0) (scoped3 tr σ records 2 3 0)))

/-- Outer direction, where the witnesses are already available. -/
theorem high (s : Ambient m d S) (wf : WellFounded m)
    (as' : m A S) (bs : m B S) (hs : m h S) (ta : Transitive m A)
    (hid : Graph m d A h id) (pa : Paired m d A) (za : m z A)
    (w : Small m d S A B) : Sat m S (triple A B h) (smallForm judge) := by
  obtain ⟨C,g,G,cs,gs,tc,inc,gr,e,rec⟩ := w
  have pc := paired_target s.ext s.dbl ta tc inc pa za
  exact ⟨C,cs,g,gs,(peel s.tr cs).mpr ⟨tc,
    send_judge s wf as' cs hs ta tc pa pc hid inc,
    send_judge s wf as' cs gs ta tc pa pc gr e,
    (records_code s.ext s.dbl s.tr (triple A B g) as' bs gs gr).mpr rec⟩⟩

/-- Source direction after reflection. The accepted formula itself
forces both domains to have the pair closure needed by the compiler. -/
theorem low (W : Layers m d D L) (wf : WellFounded m)
    (aD : m A D) (bD : m B D) (hD : m h D) (ta : Transitive m A)
    (hid : Graph m d A h id) (w : Sat m D (triple A B h) (smallForm judge)) :
    Small m d D A B := by
  obtain ⟨C,cD,g,gD,w'⟩ := w
  obtain ⟨tc,inc,ele,rec⟩ := (peel (A:=A) (B:=B) (h:=h) (g:=g) W.trans cD).mp w'
  obtain ⟨_,gi,ei⟩ := receive_judge W wf aD cD hD ta tc inc
  obtain ⟨G,gr,e⟩ := receive_judge W wf aD cD gD ta tc ele
  exact ⟨C,g,G,cD,gD,tc,graph_transport gi hid ei,gr,e,
    (records_code W.ext W.dbl W.trans (triple A B g) aD bD gD gr).mp rec⟩

theorem reflecting (W : Tower m d D cap L o) (tr : Transitive m N)
    (e : Elementary m D N id) (cut : Elementary m (L i) D id)
    (zi : m z (L i)) (bD : m B D) (inN : Small m d N (L i) B) :
    Small m d D (L i) B := by
  obtain ⟨h,hD,hid⟩ := W.toLayers.idPiece i
  have s : Ambient m d N := ⟨W.ext,W.dbl,tr⟩
  have aD := W.layer i
  have pd : Paired m d D := fun _ _ x y => W.low_pair x y
  have pa := paired_source W.ext W.dbl (W.transL i) W.trans cut pd
  have n := high s W.wf (e.1 _ aD) (e.1 _ bD) (e.1 _ hD) (W.transL i) hid pa zi inN
  have move := e.2 (smallForm judge) _ (triple_in aD bD hD)
  exact low W.toLayers W.wf aD bD hD (W.transL i) hid (move.mpr n)

theorem supplying (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (tr : Transitive m N) (e : Elementary m D N id)
    (cuts : EscapingCuts m d D N cap L) :
    Supply m d D cap L (Real m d D N L) := by
  intro M Q F G c t r s seg _ ne z zD
  obtain ⟨i,zi,cut,esc⟩ := cuts M F c r seg ne z zD
  obtain ⟨B,bD,coded⟩ := W.code i (read m D G)
  have readout : Records m d (L i) B G := by
    intro x y xa ya
    rw [coded x y xa ya]
    exact ⟨fun h => h.2.2,fun h => ⟨W.inside xa,W.inside ya,h⟩⟩
  have bounds := (W.act rank s.tr s.incl s.ele).1.2.2.2.2 i
  have n := s.witness W.toLayers cut bounds readout
  have source := reflecting W tr e cut zi bD n
  obtain ⟨g,small,K,P,h⟩ := r.from_small W rank tr cut esc readout source
  exact ⟨i,g,small,K,P,zi,h⟩

#print axioms high
#print axioms low
#print axioms reflecting
#print axioms supplying

end LaverCopy.Traces.Binary
