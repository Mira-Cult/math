import GuardedSequent.Normalize.DirectRun
/-!
A single pass, with no fuel or retries. The logical relation is used
only to justify well-founded recursion, not to choose any output data.
-/
namespace RichGentzen.Direct

structure Job where
  C : Br
  cmd : Cmd
  live : ∃ n t, run n C cmd = some t

namespace Job

def Down (s : Job) (D : Br) (b : Cmd) := ∀ n t, run n s.C s.cmd = some t →
  ∃ m u, m < n ∧ run m D b = some u

def child (s : Job) {D : Br} {b : Cmd} (d : s.Down D b) : Job :=
  ⟨D,b,by
    obtain ⟨n,t,h⟩ := s.live
    obtain ⟨m,u,_,g⟩ := d n t h
    exact ⟨m,u,g⟩⟩

theorem acc (s : Job) (n : Nat) (t : Tree) (h : run n s.C s.cmd = some t) :
    Acc (fun u v : Job => v.Down u.C u.cmd) s := by
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    apply Acc.intro; intro u d
    obtain ⟨m,z,i,p⟩ := d n t h
    exact ih m i u z p

instance : WellFoundedRelation Job where
  rel u v := v.Down u.C u.cmd
  wf := ⟨fun s => by obtain ⟨n,t,h⟩ := s.live; exact s.acc n t h⟩

variable {s : Job} {D G : Br} {b c : Cmd}

theorem go (e : step s.C s.cmd = .go b) : s.Down s.C b := by
  rintro (_|n) t h
  · contradiction
  · exact ⟨n,t,Nat.lt_succ_self _,by simpa [run,e] using h⟩

theorem one {f : Tree → Tree} (e : step s.C s.cmd = .one f D b) : s.Down D b := by
  rintro (_|n) t h
  · contradiction
  · simp only [run,e] at h
    cases u : run n D b with
    | none => simp [u] at h
    | some z => exact ⟨n,z,Nat.lt_succ_self _,u⟩

theorem two {f : Tree → Tree → Tree} (e : step s.C s.cmd = .two f D b G c) :
    s.Down D b ∧ s.Down G c := by
  constructor <;> rintro (_|n) t h
  · contradiction
  · simp only [run,e] at h
    cases u : run n D b with
    | none => simp [u] at h
    | some z => exact ⟨n,z,Nat.lt_succ_self _,u⟩
  · contradiction
  · simp only [run,e] at h
    cases u : run n G c with
    | none => cases run n D b <;> simp_all
    | some z => exact ⟨n,z,Nat.lt_succ_self _,u⟩

theorem reject (e : step s.C s.cmd = .error) : False := by
  obtain ⟨(_|n),t,h⟩ := s.live
  · contradiction
  · simp [run,e] at h

def build (s : Job) : Tree :=
  match e : step s.C s.cmd with
  | .halt t => t
  | .go _ => build (s.child (go e))
  | .one f _ _ => f (build (s.child (one e)))
  | .two f _ _ _ _ => f (build (s.child (two e).1)) (build (s.child (two e).2))
  | .error => False.elim (reject (s:=s) e)
termination_by s
decreasing_by
  · exact go (s:=s) e
  · exact one (s:=s) e
  · exact (two (s:=s) e).1
  · exact (two (s:=s) e).2

end Job
end RichGentzen.Direct
