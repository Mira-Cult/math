import SourceProofTransport.Source.StockIndMemberServeLocal

/-! Structural totality of authored arithmetic line preparation for a
changed Nat frame. Variable evidence is indexed by original syntax uses
and the exact stored cross line, not endpoint equality by itself. -/
namespace StockNatMatrixLineTotal
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov
open StockLocalNumberCheck StockLinkedNumberTotal

def UsesHit (k : Nat) (C : Br) (H : Frame) (u : NumTm) : Prop :=
  ∀ i ∈ StockScopedNumber.uses u, ∃ c,
    H.numbers[i]? = some c ∧
    c.across.ends = (H.namesL .nat i,H.namesR .nat i) ∧ c.across.check k C = true

theorem lineSome {k : Nat} {C : Br} {H : Frame} (hk : 0 < k) (u : NumTm)
    (h : UsesHit k C H u) :
    ∃ d, scopedLine H u = some d ∧ d.check k C = true ∧
      d.ends = (num H.namesL u,num H.namesR u) := by
  induction u with
  | var i =>
    obtain ⟨c,hc,he,hcheck⟩ := h i (List.Mem.head _)
    exact ⟨c.across,by simp [scopedLine,hc],hcheck,he⟩
  | zero =>
    have ty : OK k [] .zero (.obj 0) := .zero hk
    exact ⟨.refl .zero,rfl,decide_eq_true ty.check,rfl⟩
  | succ u ih =>
    obtain ⟨d,hd,hc,he⟩ := ih h
    refine ⟨.succ d,by simp [scopedLine,hd],hc,?_⟩
    simp only [Line.ends,he,num]
  | add a b iha ihb =>
    have ha : UsesHit k C H a := fun i hi => h i (List.mem_append_left _ hi)
    have hb : UsesHit k C H b := fun i hi => h i (List.mem_append_right _ hi)
    obtain ⟨x,hx,cx,ex⟩ := iha ha
    obtain ⟨y,hy,cy,ey⟩ := ihb hb
    refine ⟨.add x y,?_,?_,?_⟩
    · change ((scopedLine H a).bind (fun x => (scopedLine H b).bind
        (fun y => some (Line.add x y)))) = _
      rw [hx,Option.bind_some,hy]
      rfl
    · simp only [Line.check,cx,cy,Bool.and_self]
    · simp only [Line.ends,ex,ey,num]
  | mul a b iha ihb =>
    have ha : UsesHit k C H a := fun i hi => h i (List.mem_append_left _ hi)
    have hb : UsesHit k C H b := fun i hi => h i (List.mem_append_right _ hi)
    obtain ⟨x,hx,cx,ex⟩ := iha ha
    obtain ⟨y,hy,cy,ey⟩ := ihb hb
    refine ⟨.mul x y,?_,?_,?_⟩
    · change ((scopedLine H a).bind (fun x => (scopedLine H b).bind
        (fun y => some (Line.mul x y)))) = _
      rw [hx,Option.bind_some,hy]
      rfl
    · simp only [Line.check,cx,cy,Bool.and_self]
    · simp only [Line.ends,ex,ey,num]

end StockNatMatrixLineTotal
