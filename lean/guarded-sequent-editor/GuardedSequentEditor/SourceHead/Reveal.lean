import GuardedSequentEditor.SourceHead.Nominal

set_option autoImplicit true
set_option warningAsError true
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor moveWith nominal Binder)
structure SplitFrame (F : Frame) (B D : Br) where
  left : Frame
  right : Frame
  joins : F = left ++ right
  before : bracket left = B
  after : bracket right = D

/-- Splits by the authored lengths, never by search for a printed formula. -/
def splitFrame {F : Frame} (B D : Br) (h : bracket F = B++D) : SplitFrame F B D := by
  cases B with
  | nil => exact ⟨[],F,rfl,rfl,h⟩
  | cons x xs =>
    cases F with
    | nil => simp [bracket] at h
    | cons f fs =>
      simp only [List.cons_append,StockIndexedCutTree.ITree.bracket_cons,List.cons.injEq] at h
      let tail := splitFrame xs D h.2
      exact ⟨f::tail.left,tail.right,congrArg (f::·) tail.joins,
        (congrArg (fun a : Signed => a :: bracket tail.left) h.1).trans
          (congrArg (List.cons x) tail.before),tail.after⟩

def revealCutHeader {root : Root} {k : Nat} {F : Frame} (u : Handle root k F)
    (a : Fm) (L R : Pf) (tag : u.source.cursor.proof = .cut a L R)
    (I : CutInput u.source.cursor.ctx a L R u.source.header) (hk : 1 < k) :
    Shell root k F := by
  rcases u with ⟨s,height,frame,sorted⟩
  have warm : bracket F = sideG s.cursor ++ (sideL s.cursor I.ant ++ sideR s.cursor I.suc) := by
    exact frame.trans ((congrArg (StockNominalShells.bracket (nominal s.cursor.binders) s.cursor.ctx) I.root).trans
      (by simp only [StockNominalShells.bracket,sideG,sideL,sideR,List.append_assoc]))
  obtain ⟨G,M,e,gEq,mEq⟩ := splitFrame _ _ warm
  obtain ⟨P,D,f,pEq,dEq⟩ := splitFrame _ _ mEq
  subst M
  have z : F = G++P++D := e.trans (List.append_assoc G P D).symm
  let via : Handle root k (G++P++D) := ⟨s,height,z ▸ frame,z ▸ sorted⟩
  exact z.symm ▸ revealAuthCut (G:=G) (P:=P) (D:=D) via a L R tag I hk gEq pEq dEq

def revealAndHeader {root : Root} {k : Nat} {F : Frame} (u : Handle root k F)
    (L R : Pf) (tag : u.source.cursor.proof = .andR L R)
    (I : AndInput u.source.cursor.ctx L R u.source.header) :
    Shell root k F := by
  rcases u with ⟨s,height,frame,sorted⟩
  let A := form (nominal s.cursor.binders) I.lhs
  let B := form (nominal s.cursor.binders) I.rhs
  have warm : bracket F = (sideG s.cursor ++ sideL s.cursor I.ant) ++
      neg (E.conj A B) :: sideR s.cursor I.suc :=
    frame.trans (congrArg (StockNominalShells.bracket (nominal s.cursor.binders) s.cursor.ctx) I.root)
  obtain ⟨P,M,e,pEq,mEq⟩ := splitFrame _ _ warm
  cases M with
  | nil => simp [bracket] at mEq
  | cons f D =>
    simp only [StockIndexedCutTree.ITree.bracket_cons,List.cons.injEq] at mEq
    rcases f with ⟨role,print⟩
    rcases mEq with ⟨pe,dEq⟩
    have z : F = P++⟨role,neg (E.conj A B)⟩::D :=
      e.trans (congrArg (fun v : Signed => P++⟨role,v⟩::D) pe)
    let via : Handle root k (P++⟨role,neg (E.conj A B)⟩::D) :=
      ⟨s,height,z ▸ frame,z ▸ sorted⟩
    exact z.symm ▸ revealAuthAnd (P:=P) (D:=D) via L R tag I rfl rfl pEq dEq
inductive HeadCache {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) : Type where
  | cut (a : Fm) (L R : Pf) : u.source.cursor.proof = .cut a L R →
      CutInput u.source.cursor.ctx a L R u.source.header → HeadCache u
  | andR (L R : Pf) : u.source.cursor.proof = .andR L R →
      AndInput u.source.cursor.ctx L R u.source.header → HeadCache u

def reveal {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (h : HeadCache u) (hk : 1 < k) : Shell R k F :=
  match h with
  | .cut a L R tag headers => revealCutHeader u a L R tag headers hk
  | .andR L R tag headers => revealAndHeader u L R tag headers


end StockLazyShellLocal
