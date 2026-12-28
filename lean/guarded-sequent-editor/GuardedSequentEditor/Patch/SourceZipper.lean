import ArithmeticCalculus.Embedding
namespace LaverNativeSourcePatch
open Z3Source
set_option maxHeartbeats 0

inductive Frame where
  | wkL (a : Fm)
  | wkR (a : Fm)
  | ctrL 
  | ctrR 
  | unfocusL (k : Nat)
  | unfocusR (k : Nat)
  | negL 
  | negR 
  | impR 
  | andL1 (b : Fm)
  | andL2 (a : Fm)
  | orR1 (b : Fm)
  | orR2 (a : Fm)
  | allL (s : SortTy) (body : Fm) (w : Tm)
  | allR (s : SortTy) (body : Fm) (side : Seq)
  | exR (s : SortTy) (body : Fm) (w : Tm)
  | exL (s : SortTy) (body : Fm) (side : Seq)
  | cutLeft (a : Fm) (other : Pf)
  | cutRight (a : Fm) (other : Pf)
  | impLLeft  (other : Pf)
  | impLRight  (other : Pf)
  | andRLeft  (other : Pf)
  | andRRight  (other : Pf)
  | orLLeft  (other : Pf)
  | orLRight  (other : Pf)

def fill (f : Frame) (p : Pf) : Pf := match f with
  | .wkL a => .wkL a p
  | .wkR a => .wkR a p
  | .ctrL  => .ctrL  p
  | .ctrR  => .ctrR  p
  | .unfocusL k => .unfocusL k p
  | .unfocusR k => .unfocusR k p
  | .negL  => .negL  p
  | .negR  => .negR  p
  | .impR  => .impR  p
  | .andL1 b => .andL1 b p
  | .andL2 a => .andL2 a p
  | .orR1 b => .orR1 b p
  | .orR2 a => .orR2 a p
  | .allL s body w => .allL s body w p
  | .allR s body side => .allR s body side p
  | .exR s body w => .exR s body w p
  | .exL s body side => .exL s body side p
  | .cutLeft a other => .cut a p other
  | .cutRight a other => .cut a other p
  | .impLLeft  other => .impL  p other
  | .impLRight  other => .impL  other p
  | .andRLeft  other => .andR  p other
  | .andRRight  other => .andR  other p
  | .orLLeft  other => .orL  p other
  | .orLRight  other => .orL  other p

def childCtx (c : Ctx) : Frame → Ctx
  | .allR s _ _ | .exL s _ _ => c.push s
  | _ => c

def index : Frame → Nat
  | .cutRight _ _ => 1
  | .impLRight _ => 1
  | .andRRight _ => 1
  | .orLRight _ => 1
  | _ => 0

theorem fill_infer {c : Ctx} {f : Frame} {p q : Pf}
    (h : infer (childCtx c f) p = infer (childCtx c f) q) :
    infer c (fill f p) = infer c (fill f q) := by
  cases f <;> simp only [childCtx] at h <;> simp only [fill,infer,h]

def fillPath : List Frame → Pf → Pf
  | [], p => p
  | f::fs, p => fill f (fillPath fs p)

def pathCtx : Ctx → List Frame → Ctx
  | c, [] => c
  | c, f::fs => pathCtx (childCtx c f) fs

def site (fs : List Frame) : Site := fs.map index

theorem fillPath_infer {c : Ctx} {fs : List Frame} {p q : Pf}
    (h : infer (pathCtx c fs) p = infer (pathCtx c fs) q) :
    infer c (fillPath fs p) = infer c (fillPath fs q) := by
  induction fs generalizing c with
  | nil => exact h
  | cons f fs ih => exact fill_infer (ih h)

def split : Pf → Nat → Option (Frame × Pf)
  | .wkL a p, 0 => some (.wkL a, p)
  | .wkR a p, 0 => some (.wkR a, p)
  | .ctrL  p, 0 => some (.ctrL , p)
  | .ctrR  p, 0 => some (.ctrR , p)
  | .unfocusL k p, 0 => some (.unfocusL k, p)
  | .unfocusR k p, 0 => some (.unfocusR k, p)
  | .negL  p, 0 => some (.negL , p)
  | .negR  p, 0 => some (.negR , p)
  | .impR  p, 0 => some (.impR , p)
  | .andL1 b p, 0 => some (.andL1 b, p)
  | .andL2 a p, 0 => some (.andL2 a, p)
  | .orR1 b p, 0 => some (.orR1 b, p)
  | .orR2 a p, 0 => some (.orR2 a, p)
  | .allL s body w p, 0 => some (.allL s body w, p)
  | .allR s body side p, 0 => some (.allR s body side, p)
  | .exR s body w p, 0 => some (.exR s body w, p)
  | .exL s body side p, 0 => some (.exL s body side, p)
  | .cut a p q, 0 => some (.cutLeft a q, p)
  | .cut a p q, 1 => some (.cutRight a p, q)
  | .impL  p q, 0 => some (.impLLeft  q, p)
  | .impL  p q, 1 => some (.impLRight  p, q)
  | .andR  p q, 0 => some (.andRLeft  q, p)
  | .andR  p q, 1 => some (.andRRight  p, q)
  | .orL  p q, 0 => some (.orLLeft  q, p)
  | .orL  p q, 1 => some (.orLRight  p, q)
  | _, _ => none

theorem split_sound {p q : Pf} {i : Nat} {f : Frame} (h : split p i = some (f,q)) :
    fill f q = p ∧ index f = i := by
  cases p <;> cases i with
  | zero => simp [split] at h <;> rcases h with ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩ | succ i => cases i <;> simp [split] at h <;> rcases h with ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem split_fill (f : Frame) (p : Pf) : split (fill f p) (index f) = some (f,p) := by cases f <;> rfl

def extractPath (p : Pf) : Site → Option (List Frame × Pf)
  | [] => some ([],p)
  | i::is => do
    let (f,q) ← split p i
    let (fs,r) ← extractPath q is
    pure (f::fs,r)

theorem extract_sound {p q : Pf} {is : Site} {fs : List Frame} (h : extractPath p is = some (fs,q)) :
    fillPath fs q = p ∧ site fs = is := by
  induction is generalizing p fs q with
  | nil => simp [extractPath] at h; rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  | cons i is ih =>
    cases e : split p i with
    | none => simp [extractPath,e] at h
    | some pair =>
      rcases pair with ⟨f,r⟩
      cases d : extractPath r is with
      | none => simp [extractPath,e,d] at h
      | some pair =>
        rcases pair with ⟨gs,t⟩
        simp [extractPath,e,d] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨hf,hi⟩ := split_sound e
        obtain ⟨hg,hj⟩ := ih d
        simp [fillPath,site,hg,hf,hi,←hj]

/-- Every actual selected source path can be replaced at its precise binder context without changing the root's checked sequent. -/
theorem selected_patch {c : Ctx} {p q r : Pf} {is : Site} {fs : List Frame}
    (h : extractPath p is = some (fs,q))
    (same : infer (pathCtx c fs) q = infer (pathCtx c fs) r) :
    infer c (fillPath fs r) = infer c p := by
  rw [← (extract_sound h).1]
  exact (fillPath_infer same).symm

#print axioms selected_patch
end LaverNativeSourcePatch
