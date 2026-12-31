import OrderGradedTyping
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
namespace NativeLongAsk.IterativeCollapseTypes
open OrderPotential OrderGradedTyping

def arrows : List Ty→Ty→Ty
 | [],r=>r
 | a::l,r=>.arr a (arrows l r)

theorem arrowsG {g:Nat}{Δ:List Kind}{l:List Ty}{r:Ty}
    (h:∀ a∈l,Graded g Δ a .star)(hr:Graded g Δ r .star):Graded g Δ (arrows l r) .star:=by
  induction l with
  | nil=>exact hr
  | cons a l ih=>exact .arr (h a (by simp)) (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))

/-- The actual kind-zero Church record of a finite proper-field roster. -/
def record (l:List Ty):Ty:=
  .all .star (.arr (arrows (l.map (fun a=>a.ren (·+1))) (.var 0)) (.var 0))
theorem recordG {g:Nat}{Δ:List Kind}{l:List Ty}
    (h:∀ a∈l,Graded g Δ a .star):Graded g Δ (record l) .star:=by
  apply Graded.all (allowedStar g)
  apply Graded.arr
  · apply arrowsG
    · intro a ha
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
      exact (h b hb).weak .star
    · exact .var rfl (allowedStar g)
  · exact .var rfl (allowedStar g)

/-- The decorated index type (3.1), with Church naturals. -/
def J:Ty:=
  .all .star (arrows
    [.arr CN (.var 0),
     arrows [CN,.var 0] (.var 0),
     arrows [CN,.arr CN CN,.arr CN (.var 0)] (.var 0)] (.var 0))
theorem JG (g:Nat)(Δ:List Kind):Graded g Δ J .star:=by
  unfold J arrows
  exact .all (allowedStar g)
    (.arr (.arr (cnGraded _ _) (.var rfl (allowedStar _)))
      (.arr (.arr (cnGraded _ _) (.arr (.var rfl (allowedStar _)) (.var rfl (allowedStar _))))
        (.arr (.arr (cnGraded _ _) (.arr (.arr (cnGraded _ _) (cnGraded _ _))
          (.arr (.arr (cnGraded _ _) (.var rfl (allowedStar _))) (.var rfl (allowedStar _)))))
          (.var rfl (allowedStar _)))))

def foldType (P A:Ty):Ty:=
  .all .star (arrows
    [.var 0,.arr (.var 0) (.var 0),.arr (.arr CN (.var 0)) (.var 0),
     arrows [CN,.arr (P.ren (·+1)) (.var 0)] (.var 0),
     A.ren (·+1)] (.var 0))
theorem foldTypeG {g:Nat}{Δ:List Kind}{P A:Ty}
    (hp:Graded g Δ P .star)(ha:Graded g Δ A .star):Graded g Δ (foldType P A) .star:=by
  unfold foldType arrows
  have v:Graded g (.star::Δ) (.var 0) .star:=.var rfl (allowedStar g)
  exact .all (allowedStar g)
    (.arr v (.arr (.arr v v) (.arr (.arr (.arr (cnGraded _ _) v) v)
      (.arr (.arr (cnGraded _ _) (.arr (.arr (hp.weak .star) v) v))
        (.arr (ha.weak .star) v)))))

/-- Finite package fields M(P,A) from the iterative transformer. No W,
L or U occurs in the record definition. -/
def MFields (P A:Ty):List Ty:=
  [CN,.arr CN CN,.arr CN J,A,.arr A A,.arr (.arr CN A) A,
   arrows [A,A] A,foldType P A,arrows [CN,.arr P A] A,.arr A P,
   arrows [CN,P] A,.arr CN A]
def M (P A:Ty):Ty:=record (MFields P A)
theorem MG {g:Nat}{Δ:List Kind}{P A:Ty}
    (hp:Graded g Δ P .star)(ha:Graded g Δ A .star):Graded g Δ (M P A) .star:=by
  apply recordG
  intro a h
  simp only [MFields,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cnGraded _ _
  · exact .arr (cnGraded _ _) (cnGraded _ _)
  · exact .arr (cnGraded _ _) (JG _ _)
  · exact ha
  · exact .arr ha ha
  · exact .arr (.arr (cnGraded _ _) ha) ha
  · exact .arr ha (.arr ha ha)
  · exact foldTypeG hp ha
  · exact .arr (cnGraded _ _) (.arr (.arr hp ha) ha)
  · exact .arr ha hp
  · exact .arr (cnGraded _ _) (.arr hp ha)
  · exact .arr (cnGraded _ _) ha

/-- Literal finite, nonrecursive proper types W,L,P_L,U. -/
def W:Ty:=.all .star (.all .star (.arr (M (.var 1) (.var 0)) (.var 1)))
def L:Ty:=.all .star (arrows
  [.var 0,.arr (.var 0) (.var 0),.arr (.arr CN (.var 0)) (.var 0),
    arrows [CN,.arr W (.var 0)] (.var 0)] (.var 0))
def PL:Ty:=record [.arr CN W,L]
def U:Ty:=.all .star (.arr (.all .star (.all .star (.arr (M (.var 1) (.var 0)) (.var 2)))) (.var 0))

theorem WG (g:Nat)(Δ:List Kind):Graded g Δ W .star:=by
  have a:=allowedStar g
  exact .all a (.all a (.arr (MG (.var rfl a) (.var rfl a)) (.var rfl a)))
theorem LG (g:Nat)(Δ:List Kind):Graded g Δ L .star:=by
  have v:Graded g (.star::Δ) (.var 0) .star:=.var rfl (allowedStar g)
  exact .all (allowedStar g) (.arr v (.arr (.arr v v)
    (.arr (.arr (.arr (cnGraded _ _) v) v)
      (.arr (.arr (cnGraded _ _) (.arr (.arr (WG _ _) v) v)) v))))
theorem PLG (g:Nat)(Δ:List Kind):Graded g Δ PL .star:=by
  apply recordG
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .arr (cnGraded _ _) (WG _ _)
  · exact LG _ _
theorem UG (g:Nat)(Δ:List Kind):Graded g Δ U .star:=by
  have a:=allowedStar g
  exact .all a (.arr (.all a (.all a (.arr (MG (.var rfl a) (.var rfl a)) (.var rfl a)))) (.var rfl a))

/-- All auxiliary types fit in grade zero, without a recursive type or
any higher-kind binder. This is formation, not a term/evaluator theorem. -/
theorem auxiliaryGradeZero :
    Graded 0 [] J .star∧Graded 0 [] W .star∧Graded 0 [] L .star∧
    Graded 0 [] PL .star∧Graded 0 [] U .star:=
  ⟨JG 0 [],WG 0 [],LG 0 [],PLG 0 [],UG 0 []⟩

#print axioms auxiliaryGradeZero
end NativeLongAsk.IterativeCollapseTypes
