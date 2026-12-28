import GuardedSequentEditor.Draft.Address
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
variable {k : Nat} {C F D : Frame}
variable {H G : Frame → Type}

/-- An independent contextual relation. It does not mention leftmost
selection, update, credits or compilation. Its parameter fixes the
allowed local proof conversions. -/
inductive Contextual (k : Nat) (H : Frame → Type)
    (red : ∀ {D}, H D → Draft k H D → Prop) :
    {C : Frame} → Draft k H C → Address → Sigma H → Draft k H C → Prop where
  | here {C : Frame} {v : H C} {y} :
      red v y → Contextual k H red (.port v) [] ⟨C,v⟩ y
  | under {C D : Frame} (l : Link k C D) {p i z q} : Contextual k H red p i z q →
      Contextual k H red (.wrap l p) (false::i) z (.wrap l q)
  | left {C D F : Frame} (t : Fork C D F) {p i z q} (r : Draft k H F) :
      Contextual k H red p i z q →
      Contextual k H red (.fork t p r) (false::i) z (.fork t q r)
  | right {C D F : Frame} (t : Fork C D F) (l : Draft k H D) {p i z q} :
      Contextual k H red p i z q →
      Contextual k H red (.fork t l p) (true::i) z (.fork t l q)

namespace Draft

variable (f : ∀ {D}, H D → Draft k H D)

theorem location (red : ∀ {D}, H D → Draft k H D → Prop)
    (legal : ∀ {D} (x : H D), red x (f x)) (p : Draft k H C)
    (i : Address) {z : Sigma H} (e : p.localAt i = some z) :
    Contextual k H red p i z (p.put f i) := by
  induction p generalizing i with
  | port u =>
    cases i with
    | nil => cases e; exact .here (legal u)
    | cons => contradiction
  | leaf => cases i <;> contradiction
  | wrap l _ ih =>
    cases i with
    | nil => contradiction
    | cons b i => cases b; exact .under l (ih _ e); contradiction
  | fork t _ _ ih jh =>
    cases i with
    | nil => contradiction
    | cons b i =>
      cases b
      · exact .left t _ (ih _ e)
      · exact .right t _ (jh _ e)

theorem head_tail (p : Draft k H C) (i : Address) (z : Sigma H)
    (e : p.first = some (i,z)) :
    ∃ tail, p.todo = z::tail ∧ (p.put f i).todo = (f z.2).todo ++ tail := by
  induction p generalizing i z with
  | port x =>
    cases e
    exact ⟨[],rfl,(List.append_nil _).symm⟩
  | leaf => contradiction
  | wrap l p ih =>
    rw [first,Option.map_eq_some_iff] at e
    obtain ⟨⟨j,y⟩,h,r⟩ := e
    cases r
    exact ih j y h
  | fork t p q ih jh =>
    rw [first] at e
    cases h : p.first with
    | some z =>
      rcases z with ⟨j,y⟩
      rw [h] at e
      cases e
      obtain ⟨s,u,v⟩ := ih j y h
      exact ⟨s++q.todo,by simp [todo,u],by simp only [put,todo,v,List.append_assoc]⟩
    | none =>
      rw [h] at e
      obtain ⟨⟨j,y⟩,u,r⟩ := Option.map_eq_some_iff.mp e
      cases r
      obtain ⟨s,v,w⟩ := jh j y u
      exact ⟨s,by simp [todo,(closed _).mp h,v],by simp only [put,todo,(closed _).mp h,List.nil_append,w]⟩

theorem typed_at (p : Draft k H C) (w : typed k (bracket C)) (z : Sigma H)
    (m : z ∈ p.todo) : typed k (bracket z.1) := by
  induction p with
  | port => cases List.mem_singleton.mp m; exact w
  | leaf => contradiction
  | wrap l p ih => exact ih (l.down w) m
  | fork t p q ih jh =>
    exact (List.mem_append.mp m).elim (ih (t.down w).1) (jh (t.down w).2)

end Draft


#print axioms Draft.location
#print axioms Draft.head_tail
#print axioms Draft.typed_at
end StockSponsor.Live
