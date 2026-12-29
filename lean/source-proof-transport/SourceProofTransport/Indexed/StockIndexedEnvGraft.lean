import SourceProofTransport.Indexed.StockIndexedContextGraft

/-! Ordered receipt environments for the actual selected reads in the
full indexed proof machine. Receipt identity is separate from its signed
view; a scoped logical rename is not a new receipt issuance. -/
namespace StockIndexedCutTree.Full.Graft.Env

open RichGentzen RichGentzen.Internal RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap bracket)
open StockIndexedCutTree.AndGate (Reindex Pick readParent readParent_commutes read_ext)
open StockIndexedCutForkGate (focusedFull inspectCut underHead)

abbrev Store (V : Role → Type) (C : Frame) := ∀ {r s}, Read C r s → V r

def pull {V : Role → Type} {C D : Frame} (m : ThinMap C D) (e : Store V C) : Store V D :=
  fun d => e (readParent m d)

def pullback {V : Role → Type} {C D : Frame} (m : Reindex C D) (e : Store V D) : Store V C :=
  fun d => e (m.read d)

theorem pull_commutes {V : Role → Type} {C D F : Frame}
    (m : Reindex C D) (t : ThinMap C F) (e : Store V D) {r s} (d : Read F r s) :
    pull (m.thin t) e d = pull t (pullback m e) d := by
  unfold pull pullback
  rw [readParent_commutes]

def push {V : Role → Type} {C : Frame} (a : Row) (v : V a.role) (e : Store V C) :
    Store V (a::C) :=
  fun {r s} d =>
    match h : d.slot with
    | 0 =>
      let eq : a = ⟨r,s⟩ := Option.some.inj (by simpa [h] using d.hit)
      cast (congrArg V (congrArg Row.role eq)) v
    | n+1 =>
      e ⟨n,by simpa [h] using d.hit⟩

theorem push_head {V : Role → Type} {C : Frame} (a : Row) (v : V a.role) (e : Store V C) :
    push a v e (⟨0,rfl⟩ : Read (a::C) a.role a.sign) = v := by
  cases a
  rfl

def Agree {V : Role → Type} {C D : Frame} (m : Reindex C D) (x : Store V C) (y : Store V D) : Prop :=
  ∀ {r s} (d : Read C r s), x d = y (m.read d)

theorem push_succ {V : Role → Type} {C : Frame} (a : Row) (v : V a.role) (e : Store V C)
    {r s} (d : Read C r s) :
    push a v e (⟨d.slot+1,d.hit⟩ : Read (a::C) r s) = e d := rfl

theorem push_agree {V : Role → Type} {C D : Frame} {m : Reindex C D}
    {x : Store V C} {y : Store V D} (h : Agree m x y) (a : Row) (v : V a.role) :
    Agree (underHead a m) (push a v x) (push a v y) := by
  intro r s d
  change push a v x d = push a v y ((underHead a m).read d)
  cases hs : d.slot with
  | zero =>
    have ds : a = ⟨r,s⟩ := Option.some.inj (by simpa [hs] using d.hit)
    cases ds
    have eq₁ : d = (⟨0,rfl⟩ : Read (⟨r,s⟩::C) r s) := read_ext _ _ hs
    have eq₂ : (underHead ⟨r,s⟩ m).read d = (⟨0,rfl⟩ : Read (⟨r,s⟩::D) r s) := by
      apply read_ext
      simp [Reindex.read,underHead,hs]
    rw [eq₂,eq₁]
    exact (push_head ⟨r,s⟩ v x).trans (push_head ⟨r,s⟩ v y).symm
  | succ n =>
    let tail : Read C r s := ⟨n,by simpa [hs] using d.hit⟩
    have eq₁ : d = (⟨tail.slot+1,tail.hit⟩ : Read (a::C) r s) := read_ext _ _ hs
    have eq₂ : (underHead a m).read d =
        (⟨(m.read tail).slot+1,(m.read tail).hit⟩ : Read (a::D) r s) := by
      apply read_ext
      simp [Reindex.read,underHead,hs,tail]
    rw [eq₂,eq₁]
    exact h tail

abbrev Selected (V : Role → Type) := Σ r, V r

def resolve {V : Role → Type} {C : Frame} (e : Store V C) (p : Pick C) : Selected V :=
  ⟨p.role,e p.selection⟩

theorem resolve_move {V : Role → Type} {C D : Frame} {m : Reindex C D}
    {x : Store V C} {y : Store V D} (h : Agree m x y) (p : Pick C) :
    resolve y (p.rehost m) = resolve x p := by
  unfold resolve Pick.rehost
  rw [h p.selection]

structure Pending (V : Role → Type) (k : Nat) (S : Shape) (C : Frame) where
  program : Context k S C
  capture : Store V C

def Pending.observe {V : Role → Type} {k S C} (p : Pending V k S C)
    (b : Slots (ITree k) S) : Option (Selected V) :=
  (focusedFull (fill p.program b)).map (resolve p.capture)

theorem Pending.observe_graft {V : Role → Type} {k S C} (p : Pending V k S C) (f : Subst k S)
    (b : Slots (ITree k) (residual S f)) :
    Pending.observe ⟨graft p.program f,p.capture⟩ b = p.observe (subFill S f b) := by
  unfold Pending.observe
  rw [fill_graft]

theorem Pending.observe_move {V : Role → Type} {k S C D} (p : Pending V k S C)
    (m : RoofMap C D) (e : Store V D) (h : Agree m.indices p.capture e)
    (b : Slots (ITree k) S) :
    let next := relocate p.program (.shift m)
    Pending.observe ⟨next.shifted,e⟩ (next.holes.fill b) = p.observe b := by
  dsimp only
  unfold Pending.observe
  rw [filled_focus_move]
  cases h' : focusedFull (fill p.program b) with
  | none => rfl
  | some q => simp [resolve_move h q]

/-- Read the actual right-hand receiver of a filled Cut. Its captured
environment is exactly the original ordered frame extended with this
argument; it cannot recover it from a same-print older row. -/
def cutRead {V : Role → Type} {k C} (e : Store V C) (a : E) (l r : Role)
    (_ok : a.kind k [] = some .fm) (argument : V r)
    (_p : ITree k (⟨l,neg a⟩::C)) (q : ITree k (⟨r,pos a⟩::C)) :
    Option (Selected V) :=
  (focusedFull q).map (resolve (push ⟨r,pos a⟩ argument e))

theorem cutRead_actual {k C} (a : E) (l r : Role) (ok : a.kind k [] = some .fm)
    (p : ITree k (⟨l,neg a⟩::C)) (q : ITree k (⟨r,pos a⟩::C)) :
    (inspectCut (ITree.cut a l r ok p q)).map (fun z => (z.receiver.role,z.receiver.selection.slot)) =
      (focusedFull q).map (fun z => (z.role,z.selection.slot)) := by
  simp [inspectCut,Option.map_map,Function.comp_def]

theorem cutRead_graft {V : Role → Type} {k S T C} (e : Store V C) (a : E) (l r : Role)
    (ok : a.kind k [] = some .fm) (argument : V r)
    (p : Context k S (⟨l,neg a⟩::C)) (q : Context k T (⟨r,pos a⟩::C))
    (fs : Subst k S) (ft : Subst k T)
    (bs : Slots (ITree k) (residual S fs)) (bt : Slots (ITree k) (residual T ft)) :
    cutRead e a l r ok argument (fill (graft p fs) bs) (fill (graft q ft) bt) =
      cutRead e a l r ok argument (fill p (subFill S fs bs)) (fill q (subFill T ft bt)) := by
  rw [fill_graft,fill_graft]

theorem cutRead_move {V : Role → Type} {k C D} (m : RoofMap C D)
    {e : Store V C} {e' : Store V D} (h : Agree m.indices e e')
    (a : E) (l r : Role) (ok : a.kind k [] = some .fm) (argument : V r)
    (p : ITree k (⟨l,neg a⟩::C)) (q : ITree k (⟨r,pos a⟩::C)) :
    cutRead e' a l r ok argument (treeMove (m.cons ⟨l,neg a⟩) p) (treeMove (m.cons ⟨r,pos a⟩) q) =
      cutRead e a l r ok argument p q := by
  simp only [cutRead]
  rw [focused_move]
  cases eQ : focusedFull q with
  | none => rfl
  | some z => simpa [RoofMap.cons] using resolve_move (push_agree h ⟨r,pos a⟩ argument) z

namespace Alpha

def renameOne (s before after : Nat) : Ren := fun u n =>
  if u = s ∧ n = before then .p s after else .p u n

theorem paint_plug (ρ : Ren) (h : ∀ s n w d, E.plug w d (ρ s n) = ρ s n)
    (t a : E) (d : Nat) : paint ρ (E.plug t d a) = E.plug (paint ρ t) d (paint ρ a) := by
  induction a generalizing d with
  | slot j => by_cases e : j = d <;> simp [E.plug,paint,e]
  | p s n => simpa [E.plug,paint] using (h s n (paint ρ t) d).symm
  | zero | bot => rfl
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => simp [E.plug,paint,ih]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.plug,paint,ih,jh]

theorem untouched (s before after : Nat) (a : E) (h : a.roof ≤ before) :
    paint (renameOne s before after) a = a := by
  calc
    paint (renameOne s before after) a = paint E.p a := by
      apply paint_congr
      intro u i hi
      have ne : i ≠ before := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi h)
      simp [renameOne,ne]
    _ = a := paint_id a

theorem fresh_plug (s before after : Nat) (a : E) (h : a.roof ≤ before) :
    paint (renameOne s before after) (E.plug (.p s before) 0 a) = E.plug (.p s after) 0 a := by
  rw [paint_plug]
  · rw [untouched s before after a h]
    simp [paint,renameOne]
  · intro u i w d
    by_cases b : u = s ∧ i = before <;> simp [renameOne,b,E.plug]

def signRoof : Signed → Nat
  | .pos a | .neg a => a.roof

theorem roof_of_mem {C : Br} {s : Signed} (h : s ∈ C) : signRoof s ≤ bound C := by
  induction C with
  | nil => simp at h
  | cons a C ih =>
    rcases List.mem_cons.mp h with equal | inTail
    · subst a
      cases s <;> exact Nat.le_max_left _ _
    · cases a <;> exact Nat.le_trans (ih inTail) (Nat.le_max_right _ _)

structure Fresh (C : Frame) (s : Nat) (a : E) (before after : Nat) (issuer : Role) where
  principal : Read C issuer (neg (.all s a))
  oldFresh : bound (bracket C) ≤ before
  newFresh : bound (bracket C) ≤ after

def openRow (s : Nat) (a : E) (n : Nat) (r : Role) : Row := ⟨r,neg (E.plug (.p s n) 0 a)⟩

theorem Fresh.scoped_open {C s a before after issuer} (m : Fresh C s a before after issuer) :
    paint (renameOne s before after) (E.plug (.p s before) 0 a) = E.plug (.p s after) 0 a :=
  fresh_plug s before after a (Nat.le_trans (roof_of_mem m.principal.mem) m.oldFresh)

/-- Alpha rebasing the actual selected Fresh row keeps the same issuer
and exact held receipt. The value family is indexed by receipt role, not
by spellings of its current signed view. No new runtime lifetime is made. -/
theorem Fresh.rebase_selected {V : Role → Type} {C s a before after issuer}
    (m : Fresh C s a before after issuer) (v : V issuer) (e : Store V C) :
    let old := openRow s a before issuer
    let new := openRow s a after issuer
    paint (renameOne s before after) (E.plug (.p s before) 0 a) = E.plug (.p s after) 0 a ∧
    (push old v e (⟨0,rfl⟩ : Read (old::C) issuer old.sign)) =
      (push new v e (⟨0,rfl⟩ : Read (new::C) issuer new.sign)) := by
  exact ⟨m.scoped_open,Eq.trans (@push_head V C (openRow s a before issuer) v e)
    (Eq.symm (@push_head V C (openRow s a after issuer) v e))⟩

def Fresh.atOld {k C s a before after issuer} (m : Fresh C s a before after issuer)
    (body : ITree k (openRow s a before issuer :: C)) : ITree k C :=
  .fresh s a before issuer m.principal m.oldFresh body

def Fresh.atNew {k C s a before after issuer} (m : Fresh C s a before after issuer)
    (body : ITree k (openRow s a after issuer :: C)) : ITree k C :=
  .fresh s a after issuer m.principal m.newFresh body

namespace Smoke

open StockIndexedCutTree.Smoke (old shadow child head)

def a : E := .ap head (.slot 0)
def C : Frame := [⟨old,neg (.all 0 a)⟩,⟨shadow,pos (.all 0 a)⟩]
def freshChange : Fresh C 0 a 1 5 old := ⟨⟨0,rfl⟩,by decide,by decide⟩
def ids : Store (fun _ => Nat) C := fun d => d.slot + 19

def opened (n : Nat) : ITree 2 (openRow 0 a n old :: C) :=
  .allT 0 a (.p 0 n) child (r := shadow) ⟨2,rfl⟩ (by rfl)
    (.ident head (.p 0 n) (r := child) (n := old) ⟨0,rfl⟩ ⟨1,rfl⟩)

-- Both actual instantiated proofs use the selected negative Fresh row.
theorem bothFresh : (freshChange.atOld (opened 1)).erase.audit 2 (bracket C) = true ∧
    (freshChange.atNew (opened 5)).erase.audit 2 (bracket C) = true := by decide

theorem actualNewNameSameReceipt :
    paint (renameOne 0 1 5) (.ap head (.p 0 1)) = .ap head (.p 0 5) ∧
    push (openRow 0 a 1 old) 42 ids (⟨0,rfl⟩ :
      Read (openRow 0 a 1 old :: C) old (neg (.ap head (.p 0 1)))) =
    push (openRow 0 a 5 old) 42 ids (⟨0,rfl⟩ :
      Read (openRow 0 a 5 old :: C) old (neg (.ap head (.p 0 5)))) :=
  freshChange.rebase_selected 42 ids

end Smoke
end Alpha

#print axioms pull_commutes
#print axioms Pending.observe_graft
#print axioms Pending.observe_move
#print axioms cutRead_move
#print axioms Alpha.Fresh.rebase_selected
#print axioms Alpha.Smoke.bothFresh
#print axioms Alpha.Smoke.actualNewNameSameReceipt
end StockIndexedCutTree.Full.Graft.Env

