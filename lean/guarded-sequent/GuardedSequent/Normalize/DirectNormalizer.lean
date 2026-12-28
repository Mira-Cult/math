import GuardedSequent.Normalize.DirectBuild
namespace RichGentzen.Direct

theorem Job.agrees {s : Job} {n : Nat} {t : Tree} (h : run n s.C s.cmd = some t) :
    s.build = t := by
  induction n generalizing s t with
  | zero => contradiction
  | succ n ih =>
    rw [Job.build]
    split
    · rename_i e
      simpa [run,e] using h
    · rename_i b e
      apply ih
      simpa [run,e,Job.child] using h
    · rename_i f D b e
      cases j : run n D b with
      | none => simp [run,e,j] at h
      | some z =>
        rw [ih (s:=s.child (Job.one e)) j]
        simpa [run,e,j] using h
    · rename_i f D b G c e
      cases j : run n D b with
      | none => simp [run,e,j] at h
      | some z =>
        cases u : run n G c with
        | none => simp [run,e,j,u] at h
        | some x =>
          rw [ih (s:=s.child (Job.two e).1) j,ih (s:=s.child (Job.two e).2) u]
          simpa [run,e,j,u] using h
    · contradiction

variable {k : Nat} {C : Br} {p : CutTree}

def initial (d : p.audit k C = true) : Job :=
  ⟨C,.exec p E.p neutral,by
    obtain ⟨n,t,_,h⟩ := stabilized d
    exact ⟨n,t,h n (Nat.le_refl _)⟩⟩

/-- Executable, proof-directed cut and thinning elimination, no search or
fuel argument. The input proof of acceptance is erased by Lean. -/
def normalize (d : p.audit k C = true) : Tree := (initial d).build

theorem agrees (d : p.audit k C = true) {n : Nat} {t : Tree} (h : normalizeFor n C p = some t) :
    normalize d = t := Job.agrees (s:=initial d) h

theorem accepted (d : p.audit k C = true) : (normalize d).audit k C = true := by
  obtain ⟨n,t,u,h⟩ := stabilized d
  rw [agrees d (h n (Nat.le_refl _))]
  exact u

def compile (k : Nat) (C : Br) (p : CutTree) : Option Tree :=
  if d : p.audit k C = true then some (normalize d) else none

theorem correct {t : Tree} (h : compile k C p = some t) :
    p.audit k C = true ∧ t.audit k C = true := by
  unfold compile at h
  split at h
  · rename_i d
    injection h with e
    exact ⟨d,e ▸ accepted d⟩
  · contradiction

theorem succeeds : (compile k C p).isSome = p.audit k C := by
  unfold compile
  split <;> simp_all

#print axioms Job.agrees
#print axioms accepted
#print axioms correct
#print axioms succeeds
end RichGentzen.Direct
