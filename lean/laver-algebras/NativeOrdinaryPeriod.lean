import Init
namespace NativeOrdinaryPeriod
set_option maxHeartbeats 200000
/-- Successor-generated row of a conventional table, extended periodically
    over Nat. Only zero/identity and the literal successor recurrence
    are used. -/
structure Row where
  f : Nat → Nat
  next : Nat → Nat
  zero : f 0=0
  succ : ∀ n,f (n+1)=next (f n)

theorem repeatZero (R : Row) (p : Nat) (hp : R.f p=0) : ∀ j,R.f (p+j)=R.f j := by
  intro j
  induction j with
  | zero=>simpa [R.zero] using hp
  | succ j ih=>rw [Nat.add_succ,R.succ,R.succ,ih]

theorem modPeriod (R : Row) (p : Nat) (hp : R.f p=0) (pos : 0<p) : ∀ n,R.f n=R.f (n%p) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lt:n<p
    · rw [Nat.mod_eq_of_lt lt]
    · have le:p≤n:=by omega
      have e:n=p+(n-p):=by omega
      calc
        R.f n = R.f (p+(n-p)) := congrArg R.f e
        _ = R.f (n-p) := repeatZero R p hp _
        _ = R.f ((n-p)%p) := ih (n-p) (by omega)
        _ = R.f (n%p) := by
          have eq : n%p=(n-p)%p := by
            calc
              n%p=(p+(n-p))%p:=congrArg (fun a=>a%p) e
              _=(n-p)%p:=by simp
          rw [eq]


/-- Least positive zero can be selected from a finite initial interval;
    its existence is not inferred from row values at nonstandard indices. -/
theorem leastZero (R : Row) (N : Nat) (pos : 0<N) (hN : R.f N=0) :
    ∃ p,0<p ∧ p≤N ∧ R.f p=0 ∧ ∀ i,0<i→i<p→R.f i≠0 := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h:∃ i,0<i∧i<N∧R.f i=0
    · obtain ⟨i,ipos,ilt,iz⟩:=h
      obtain ⟨p,pp,pl,pz,least⟩:=ih i ilt ipos iz
      exact ⟨p,pp,by omega,pz,least⟩
    · exact ⟨N,pos,by omega,hN,fun i ip il iz=>h ⟨i,ip,il,iz⟩⟩

theorem zeroDvd (R : Row) (p : Nat) (pos : 0<p) (hp : R.f p=0)
    (least : ∀ i,0<i→i<p→R.f i≠0) (n : Nat) (hn : R.f n=0) : p∣n := by
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro h
  have e := modPeriod R p hp pos n
  rw [hn] at e
  exact least (n%p) (by omega) (Nat.mod_lt _ pos) e.symm

theorem squareZeroPeriod (R : Row) (N x : Nat) (pos : 0<N) (hN : R.f N=0) (hx : R.f x=0) :
    ∃ p,0<p ∧ p∣N ∧ p∣x ∧ ∀ n,R.f n=R.f (n%p) := by
  obtain ⟨p,pp,_,hp,least⟩:=leastZero R N pos hN
  exact ⟨p,pp,zeroDvd R p pp hp least N hN,zeroDvd R p pp hp least x hx,modPeriod R p hp pp⟩

#print axioms squareZeroPeriod
end NativeOrdinaryPeriod
namespace NativeOrdinaryPeriod
theorem pow2Divisor (n p : Nat) (h : p∣2^n) : ∃ j≤n,p=2^j := by
  induction n generalizing p with
  | zero=>
    have eq:p=1:=Nat.dvd_one.mp (by simpa using h)
    exact ⟨0,by omega,by simpa using eq⟩
  | succ n ih=>
    obtain ⟨k,hk⟩:=h
    rw [Nat.pow_succ] at hk
    have par : (p*k)%2=0 := by rw [←hk];simp
    rw [Nat.mul_mod p k 2] at par
    by_cases he:p%2=0
    · have pe:p=2*(p/2):=by omega
      rw [pe,Nat.mul_assoc,Nat.mul_comm (2^n) 2] at hk
      have hd:(p/2)∣2^n:=⟨k,Nat.eq_of_mul_eq_mul_left (by decide) hk⟩
      obtain ⟨j,jb,je⟩:=ih _ hd
      exact ⟨j+1,by omega,by rw [pe,je,Nat.pow_succ,Nat.mul_comm]⟩
    · have p1:p%2=1:=by omega
      rw [p1,Nat.one_mul,Nat.mod_mod] at par
      have ke:k=2*(k/2):=by omega
      rw [ke,←Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_assoc,Nat.mul_comm (2^n) 2] at hk
      have hd:p∣2^n:=⟨k/2,Nat.eq_of_mul_eq_mul_left (by decide) hk⟩
      obtain ⟨j,jb,je⟩:=ih _ hd
      exact ⟨j,by omega,je⟩
#print axioms pow2Divisor
end NativeOrdinaryPeriod
