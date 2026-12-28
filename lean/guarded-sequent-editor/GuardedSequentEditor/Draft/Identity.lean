import GuardedSequentEditor.Draft.Indexed
set_option autoImplicit false
set_option warningAsError true
namespace StockReadyAll
open RichGentzen RichGentzen.Signed StockIndexedCutTree

def idDepth : E → Nat
  | .neg a | .all _ a => idDepth a + 1
  | .conj a b => max (idDepth a) (idDepth b) + 1
  | _ => 0

theorem idDepth_open {k : Nat} {F : List Nat} {a : E}
    (w : OK k F a .fm) (t : E) (slot : Nat) :
    idDepth (E.plug t slot a) = idDepth a := by
  induction a generalizing F slot with
  | neg a ih =>
      cases w with
      | neg h => simp [E.plug,idDepth,ih h]
  | conj a b ih jh =>
      cases w with
      | conj h v => simp [E.plug,idDepth,ih h,jh v]
  | all s a ih =>
      cases w with
      | all _ h => simp [E.plug,idDepth,ih h]
  | bot | eq | ap => rfl
  | slot | p | zero | succ | add | mul | abs => cases w

def idEmit : Nat → Br → E → Tree
  | 0, _, _ => .bot
  | _+1, _, .bot => .bot
  | _+1, _, .eq x y => .clashE (.hyp x y)
  | _+1, _, .ap x y => .clash x y
  | n+1, C, .neg a =>
      .notT a (.notF a (idEmit n (pos a :: neg a :: C) a))
  | n+1, C, .conj a b =>
      let D := pos a :: pos b :: C
      .andT a b (.andF a b (idEmit n (neg a :: D) a) (idEmit n (neg b :: D) b))
  | n+1, C, .all s a =>
      let i := bound C
      let t := E.p s i
      let x := E.plug t 0 a
      .fresh s a i (.allT s a t (idEmit n (pos x :: neg x :: C) x))
  | _+1, _, _ => .bot

theorem idEmit_checked {k : Nat} {C : Br} {a : E} {n : Nat} (w : OK k [] a .fm)
    (room : idDepth a < n) (p : pos a ∈ C) (q : neg a ∈ C) :
    (idEmit n C a).check k C = true := by
  induction n generalizing C a with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ n ih =>
      cases w with
      | bot => simp [idEmit,Tree.check,p]
      | eq _ _ => simp [idEmit,Tree.check,Line.check,Line.ends,p,q]
      | ap _ _ => simp [idEmit,Tree.check,p,q]
      | @neg _ a w =>
          have hc : idDepth a < n := by simp [idDepth] at room; exact room
          have e := ih (C := pos a :: neg a :: C) w hc (by simp) (by simp)
          simp [idEmit,Tree.check,p,q,e]
      | @conj _ a b wa wb =>
          have aa : idDepth a < n := by
            have h : max (idDepth a) (idDepth b) < n := by simpa [idDepth] using room
            exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h
          have bb : idDepth b < n := by
            have h : max (idDepth a) (idDepth b) < n := by simpa [idDepth] using room
            exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h
          have e := ih (C := neg a :: pos a :: pos b :: C) wa aa (by simp) (by simp)
          have f := ih (C := neg b :: pos a :: pos b :: C) wb bb (by simp) (by simp)
          simp [idEmit,Tree.check,p,q,e,f]
      | @all _ s a h w =>
          let v := E.p s (bound C)
          have vOK : OK k [] v (.obj s) := OK.p h
          have plugOK := RichGentzen.Internal.opened w vOK
          have hc : idDepth (E.plug v 0 a) < n := by
            rw [idDepth_open w]
            simpa [idDepth] using room
          have e := ih (C := pos (E.plug v 0 a) :: neg (E.plug v 0 a) :: C)
            plugOK hc (by simp) (by simp)
          have eq := vOK.check
          simp only [v] at e eq
          simp [idEmit,Tree.check,p,q,eq,e]

def completeId {k : Nat} {C : Frame} {r l : Role} {a : E}
    (p : Read C r (pos a)) (n : Read C l (neg a)) (wc : well k (bracket C) = true) :
    {t : Tree // t.check k (bracket C) = true} :=
  ⟨idEmit (idDepth a+1) (bracket C) a,
    idEmit_checked ((well_iff.mp wc) _ p.mem) (Nat.lt_succ_self _) p.mem n.mem⟩



end StockReadyAll
#print axioms StockReadyAll.completeId
