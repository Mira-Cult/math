import GuardedSequentEditor.Interaction.IndexedFull

/-! A constructive *unprotected* lift of accepted public syntax.
The deterministic selector chooses the first physical occurrence of a sign.
It does not infer which source occurrence a producer meant to select. -/
namespace StockIndexedCutTree.Full.Lift

open RichGentzen RichGentzen.Internal RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame bracket Read readAt ThinMap)

def firstRead (s : Signed) : (C : Frame) → Option (Σ r, Read C r s)
  | [] => none
  | ⟨r,t⟩::C =>
    if h : t = s then some ⟨r,⟨0,by simp [h]⟩⟩
    else (firstRead s C).map fun ⟨key,q⟩ => ⟨key,⟨q.slot+1,q.hit⟩⟩

theorem firstRead_complete (s : Signed) (C : Frame) :
    (firstRead s C).isSome = true ↔ s ∈ bracket C := by
  induction C with
  | nil => simp [firstRead,bracket]
  | cons a C ih =>
    cases a with
    | mk r t =>
      by_cases h : t = s
      · subst t; simp [firstRead]
      · simp [firstRead,h,Ne.symm h,ih]

def chooseRead (C : Frame) (s : Signed) (h : s ∈ bracket C) : Σ r, Read C r s :=
  match e : firstRead s C with
  | some a => a
  | none => False.elim (by
      have yes := (firstRead_complete s C).mpr h
      simp [e] at yes)

structure Pulled (C : Frame) (R : Br) where
  frame : Frame
  route : ThinMap C frame
  exactBracket : bracket frame = R

def chooseThin (C : Frame) (R : Br) (h : R ⊆ bracket C) : Pulled C R :=
  match R with
  | [] => ⟨[],.nil,rfl⟩
  | a::R =>
    let ⟨r,q⟩ := chooseRead C a (h (List.mem_cons_self ..))
    let rest := chooseThin C R (fun _ hx => h (List.mem_cons_of_mem a hx))
    ⟨⟨r,a⟩::rest.frame,.cons q rest.route,by simp [rest.exactBracket]⟩

def rewriteLine {k C x y x' y'} (p : ILine k C x y) (left : x = x') (right : y = y') :
    ILine k C x' y' := left ▸ right ▸ p

@[simp] theorem rewriteLine_erase {k C x y x' y'} (p : ILine k C x y)
    (left : x = x') (right : y = y') : (rewriteLine p left right).erase = p.erase := by
  cases left; cases right; rfl

def annotateLine (k : Nat) (C : Frame) (d : Line) (ok : d.check k (bracket C) = true) :
    { p : ILine k C d.ends.1 d.ends.2 // p.erase = d } := by
  cases d <;> simp only [Line.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  case hyp x y =>
    let ⟨_,q⟩ := chooseRead C (pos (.eq x y)) ok
    exact ⟨.hyp x y q,rfl⟩
  case refl x => exact ⟨.refl x ok,rfl⟩
  case sym d =>
    let p := annotateLine k C d ok
    exact ⟨.sym p.val,by
      change Line.sym p.val.erase = .sym d
      rw [p.property]⟩
  case trans d e =>
    let p := annotateLine k C d ok.1.1
    let q := annotateLine k C e ok.1.2
    exact ⟨.trans p.val (rewriteLine q.val ok.2.symm rfl),by
      change Line.trans p.val.erase (rewriteLine q.val ok.2.symm rfl).erase = .trans d e
      rw [p.property,rewriteLine_erase,q.property]⟩
  case succ d =>
    let p := annotateLine k C d ok
    exact ⟨.succ p.val,by simp [ILine.erase,p.property]⟩
  case add d e =>
    let p := annotateLine k C d ok.1
    let q := annotateLine k C e ok.2
    exact ⟨.add p.val q.val,by simp [ILine.erase,p.property,q.property]⟩
  case mul d e =>
    let p := annotateLine k C d ok.1
    let q := annotateLine k C e ok.2
    exact ⟨.mul p.val q.val,by simp [ILine.erase,p.property,q.property]⟩
  case inj x y d =>
    let p := annotateLine k C d ok.1
    exact ⟨.inj x y (rewriteLine p.val (congrArg Prod.fst ok.2) (congrArg Prod.snd ok.2)),by
      change Line.inj x y (rewriteLine p.val (congrArg Prod.fst ok.2) (congrArg Prod.snd ok.2)).erase = .inj x y d
      rw [rewriteLine_erase,p.property]⟩
  case addZ x => exact ⟨.addZ x ok,rfl⟩
  case addS x y => exact ⟨.addS x y ok.1 ok.2,rfl⟩
  case mulZ x => exact ⟨.mulZ x ok,rfl⟩
  case mulS x y => exact ⟨.mulS x y ok.1 ok.2,rfl⟩
termination_by structural d

/-- Synthetic keys of this lift only. No claim these are original source IDs. -/
def localRole (path : List Nat) (i : Nat) : Role := ⟨1::path,[i]⟩

def annotateTree (k : Nat) (C : Frame) (path : List Nat) (p : CutTree)
    (ok : p.check k (bracket C) = true) : { q : ITree k C // q.erase = p } := by
  cases p <;> simp only [CutTree.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  case bot =>
    let ⟨_,r⟩ := chooseRead C (pos .bot) ok
    exact ⟨.bot r,rfl⟩
  case clash x y =>
    let ⟨_,r⟩ := chooseRead C (pos (.ap x y)) ok.1
    let ⟨_,s⟩ := chooseRead C (neg (.ap x y)) ok.2
    exact ⟨.ident x y r s,rfl⟩
  case clashE d =>
    let l := annotateLine k C d ok.1
    let ⟨_,r⟩ := chooseRead C (neg (.eq d.ends.1 d.ends.2)) ok.2
    exact ⟨.clashE l.val r,by simp [ITree.erase,l.property]⟩
  case impossible x d =>
    let l := annotateLine k C d ok.1
    exact ⟨.impossible x (rewriteLine l.val (congrArg Prod.fst ok.2) (congrArg Prod.snd ok.2)),
      by simp [ITree.erase,l.property]⟩
  case notT a p =>
    let ⟨_,r⟩ := chooseRead C (pos (.neg a)) ok.1
    let b := localRole path 0
    let p' := annotateTree k (⟨b,neg a⟩::C) (path++[0]) p ok.2
    exact ⟨.notT a b r p'.val,by simp [ITree.erase,p'.property]⟩
  case notF a p =>
    let ⟨_,r⟩ := chooseRead C (neg (.neg a)) ok.1
    let b := localRole path 0
    let p' := annotateTree k (⟨b,pos a⟩::C) (path++[0]) p ok.2
    exact ⟨.notF a b r p'.val,by simp [ITree.erase,p'.property]⟩
  case andT a b p =>
    let ⟨_,r⟩ := chooseRead C (pos (.conj a b)) ok.1
    let l := localRole path 0
    let m := localRole path 1
    let p' := annotateTree k (⟨l,pos a⟩::⟨m,pos b⟩::C) (path++[0]) p ok.2
    exact ⟨.andT a b l m r p'.val,by simp [ITree.erase,p'.property]⟩
  case andF a b p q =>
    let ⟨_,r⟩ := chooseRead C (neg (.conj a b)) ok.1.1
    let l := localRole path 0
    let m := localRole path 1
    let p' := annotateTree k (⟨l,neg a⟩::C) (path++[0]) p ok.1.2
    let q' := annotateTree k (⟨m,neg b⟩::C) (path++[1]) q ok.2
    exact ⟨.andF a b l m r p'.val q'.val,by simp [ITree.erase,p'.property,q'.property]⟩
  case allT s a t p =>
    let ⟨_,r⟩ := chooseRead C (pos (.all s a)) ok.1.1
    let b := localRole path 0
    let p' := annotateTree k (⟨b,pos (E.plug t 0 a)⟩::C) (path++[0]) p ok.2
    exact ⟨.allT s a t b r ok.1.2 p'.val,by simp [ITree.erase,p'.property]⟩
  case fresh s a n p =>
    let ⟨_,r⟩ := chooseRead C (neg (.all s a)) ok.1.1
    let b := localRole path 0
    let p' := annotateTree k (⟨b,neg (E.plug (.p s n) 0 a)⟩::C) (path++[0]) p ok.2
    exact ⟨.fresh s a n b r ok.1.2 p'.val,by simp [ITree.erase,p'.property]⟩
  case betaT s a t p =>
    let ⟨_,r⟩ := chooseRead C (pos (.ap (.abs s a) t)) ok.1
    let b := localRole path 0
    let p' := annotateTree k (⟨b,pos (E.plug t 0 a)⟩::C) (path++[0]) p ok.2
    exact ⟨.betaT s a t b r p'.val,by simp [ITree.erase,p'.property]⟩
  case betaF s a t p =>
    let ⟨_,r⟩ := chooseRead C (neg (.ap (.abs s a) t)) ok.1
    let b := localRole path 0
    let p' := annotateTree k (⟨b,neg (E.plug t 0 a)⟩::C) (path++[0]) p ok.2
    exact ⟨.betaF s a t b r p'.val,by simp [ITree.erase,p'.property]⟩
  case thin R p =>
    let pulled := chooseThin C R (fun _ h => of_decide_eq_true ((List.all_eq_true.mp ok.1) _ h))
    let p' := annotateTree k pulled.frame (path++[0]) p (by simpa [pulled.exactBracket] using ok.2)
    exact ⟨.thin pulled.route p'.val,by simp [ITree.erase,pulled.exactBracket,p'.property]⟩
  case cut a l r =>
    let x := localRole path 0
    let y := localRole path 1
    let l' := annotateTree k (⟨x,neg a⟩::C) (path++[0]) l ok.1.2
    let r' := annotateTree k (⟨y,pos a⟩::C) (path++[1]) r ok.2
    exact ⟨.cut a x y ok.1.1 l'.val r'.val,by simp [ITree.erase,l'.property,r'.property]⟩
termination_by structural p

def rootRowsFrom (n : Nat) : Br → Frame
  | [] => []
  | h::t => ⟨⟨[0],[n]⟩,h⟩ :: rootRowsFrom (n+1) t

@[simp] theorem rootRowsFrom_bracket (n : Nat) (C : Br) : bracket (rootRowsFrom n C) = C := by
  induction C generalizing n with
  | nil => rfl
  | cons s C ih => simp [rootRowsFrom,ih]

def annotateAudit (k : Nat) (C : Br) (p : CutTree) (ok : p.audit k C = true) :
    { q : ITree k (rootRowsFrom 0 C) // q.erase = p } :=
  annotateTree k (rootRowsFrom 0 C) [] p (by
    rw [rootRowsFrom_bracket]
    exact (Bool.and_eq_true_iff.mp ok).2)

namespace Smoke

open StockIndexedCutTree.Full.Smoke (equationFrame leftEq rightEq x y)
open StockIndexedCutTree.Smoke (old shadow)

def uncoloured : Line := .hyp x y
theorem checked : uncoloured.check 2 (bracket equationFrame) = true := by decide

def guessed := annotateLine 2 equationFrame uncoloured checked

example : guessed.val.hypotheses = [(old,0)] := by decide
example : guessed.val.erase = rightEq.erase := guessed.property
example : rightEq.hypotheses = [(shadow,1)] := rfl
example : (ILine.hypAt 2 equationFrame shadow x y 0).isNone = true := by decide
example : (ILine.hypAt 2 equationFrame shadow x y 1).isSome = true := by decide

/-- The producer may require the later role. Acceptance of the stripped
line and exact equality of erasures do not certify that protected read. -/
theorem noProtectedReflection :
    guessed.val.erase = rightEq.erase ∧ guessed.val.hypotheses ≠ rightEq.hypotheses := by
  exact ⟨guessed.property,by decide⟩

end Smoke

#print axioms annotateLine
#print axioms annotateTree
#print axioms annotateAudit
#print axioms Smoke.noProtectedReflection
end StockIndexedCutTree.Full.Lift

