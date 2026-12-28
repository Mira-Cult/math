import GuardedSequentEditor.SourceHead.Reveal


set_option warningAsError true

namespace StockLazyTerminal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal

def exactRead {F : Frame} {m : Signed} (i : Nat) (e : (bracket F)[i]? = some m) :
    {p : (r : Role) × Read F r m // p.2.slot = i} := by
  cases hit : F[i]? with
  | none => simp [bracket,hit] at e
  | some row =>
    rcases row with ⟨r,s⟩
    have eq : s = m := by simpa [bracket,hit] using e
    cases eq
    exact ⟨⟨r,⟨i,hit⟩⟩,rfl⟩

inductive Formation (R : Root) (k : Nat) (F : Frame) (u : Handle R k F) where
  | bot {r : Role} : u.source.cursor.proof = .botL → Read F r (pos E.bot) → Formation R k F u
  | ident (a : Fm) {r s : Role} : u.source.cursor.proof = .id a →
    (p : Read F r (pos (form (nominal u.source.cursor.binders) a))) →
    (q : Read F s (neg (form (nominal u.source.cursor.binders) a))) →
    q.slot = p.slot+1 → Formation R k F u

def prepare {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) : Option (Formation R k F u) :=
  let G := sideG u.source.cursor
  match e : u.source.cursor.proof with
  | .botL => by
    have h := u.source.checked
    rw [e] at h
    have q : u.source.header = ⟨[.bot],[]⟩ := (Option.some.inj h).symm
    have slot : (bracket F)[G.length]? = some (pos E.bot) := by
      rw [u.frame]
      simp [hdr,q,StockNominalShells.bracket,G,sideG,form]
    exact some (.bot e (exactRead _ slot).1.2)
  | .id a => by
    have h := u.source.checked
    rw [e] at h
    have q : u.source.header = ⟨[a],[a]⟩ := by
      simp only [infer] at h
      split at h <;> simp_all
    let A := form (nominal u.source.cursor.binders) a
    have left : (bracket F)[G.length]? = some (pos A) := by
      rw [u.frame]
      simp [hdr,q,StockNominalShells.bracket,G,sideG,A]
    have right : (bracket F)[G.length+1]? = some (neg A) := by
      rw [u.frame]
      simp [hdr,q,StockNominalShells.bracket,G,sideG,A]
    let l := exactRead _ left
    let r := exactRead _ right
    exact some (.ident a e l.1.2 r.1.2 (r.2.trans (congrArg (· + 1) l.2.symm)))
  | _ => none


#print axioms prepare
end StockLazyTerminal
