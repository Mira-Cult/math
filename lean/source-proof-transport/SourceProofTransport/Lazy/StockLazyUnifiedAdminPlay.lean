import SourceProofTransport.Lazy.StockLazyUnifiedAdminDebtCore
import SourceProofTransport.Source.StockArithmeticTerminal

set_option warningAsError true

namespace StockLazyUnifiedAdminDebt
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (reverseZig)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (bad badRoof badPositive badNegative noTree)
universe u
variable {Code : Frame → Type u} {k : Nat} {C : Frame}
theorem posOutPays {A B : E} {n : Nat} (q : Cell Code k C (neg B))
    (z : Zig rootBeta A B n) (w : Cell Code k C (neg (.neg A))) :
    play (.deny (.castN (StockReadyAll.reverseZig z) q)) w < play (.posOut w) q := by
  simp only [play,cell]
  omega

theorem negOutPays {A B : E} {n : Nat} (p : Cell Code k C (pos A))
    (z : Zig rootBeta A B n) (w : Cell Code k C (pos (.neg B))) :
    play w (.affirm (.castP z p)) < play p (.negOut w) := by
  simp only [play,cell]
  omega

theorem specOutPays {s : Nat} {a b t : E} {n : Nat}
    (ht : t.kind k [] = some (.obj s)) (q : Cell Code k C (neg b))
    (z : Zig rootBeta (E.plug t 0 a) b n) (w : Cell Code k C (pos (.all s a))) :
    play w (.request t ht (.castN (StockReadyAll.reverseZig z) q)) < play (.specOut t ht w) q := by
  simp only [play,cell]
  omega

theorem polarityPays {A : E} (p : Cell Code k C (pos A)) (q : Cell Code k C (neg A)) :
    play p q < play (.deny q) (.affirm p) := by
  simp only [play,cell]
  omega


theorem posOutActual {A B : E} {n : Nat} (ops : ScopeOps Code k)
    (q : NHead Code k C B) (z : Zig rootBeta A B n) (w : Cell Code k C (neg (.neg A))) :
    heads ops (.posOut w) q z =
      .go (.play (.deny (.castN (StockReadyAll.reverseZig z) q.value)) w (.nil _)) ∧
    play (.deny (.castN (StockReadyAll.reverseZig z) q.value)) w <
      play (.posOut w) q.value :=
  ⟨rfl,posOutPays q.value z w⟩

theorem specOutActual {s : Nat} {a b t : E} {n : Nat} (ops : ScopeOps Code k)
    (ht : t.kind k [] = some (.obj s)) (q : NHead Code k C b)
    (z : Zig rootBeta (E.plug t 0 a) b n) (w : Cell Code k C (pos (.all s a))) :
    heads ops (.specOut t ht w) q z =
      .go (.play w (.request t ht (.castN (StockReadyAll.reverseZig z) q.value)) (.nil _)) ∧
    play w (.request t ht (.castN (StockReadyAll.reverseZig z) q.value)) <
      play (.specOut t ht w) q.value :=
  ⟨rfl,specOutPays ht q.value z w⟩

theorem coreNegOutActual {A B : E} {n : Nat} (ops : ScopeOps Code k)
    (p : PCore Code k C A) (z : Zig rootBeta A B n) (w : Cell Code k C (pos (.neg B))) :
    heads ops (.core p) (.negOut w) z =
      .go (.play w (.affirm (.castP z p.value)) (.nil _)) ∧
    play w (.affirm (.castP z p.value)) < play p.value (.negOut w) :=
  ⟨rfl,negOutPays p.value z w⟩

theorem polarityActual {A : E} (ops : ScopeOps Code k)
    (p : Cell Code k C (pos A)) (q : Cell Code k C (neg A)) :
    coreToCore ops (.deny q) (.affirm p) = .go (.play p q (.nil _)) ∧
      play p q < play (.deny q) (.affirm p) :=
  ⟨rfl,polarityPays p q⟩


section
variable {Code : Frame → Type u}
/-- Exhaustive bad-play local classification. 'enters' concerns exact
captured code (underlying cause recorded in the proof), *not* fresh credit.
'arithmetic' hands off to typed continuation debt. -/
inductive Region {k : Nat} {C : Frame} (massBefore : Nat) : Action Code k C → Prop where
  | peel {a b : E} {n : Nat}
      (p : Cell Code k C (pos a)) (q : Cell Code k C (neg b)) (z : Zig rootBeta a b n) :
      play p q < massBefore → Region massBefore (.go (.play p q z))
  | enters {F : Frame} (p : Code F) (g : Env Code k C F) :
      Region massBefore (.go (.exec p g))
  | arithmetic {a b : E} (d : Full.ILine k C a b) (t : Kont Code k C a b) :
      kont t < massBefore → Region massBefore (.go (.retLine d t))
  | branch {r : Role} {a b : E} {l m : Role} (q : Read C r (neg (.conj a b)))
      (u : Cell Code k C (pos a)) (v : Cell Code k C (pos b)) :
      cell u < massBefore → cell v < massBefore →
      Region massBefore (.andF a b l m q
        (.play (u.lift ⟨l,neg a⟩) (.neutral ⟨0,rfl⟩) (.nil a))
        (.play (v.lift ⟨m,neg b⟩) (.neutral ⟨0,rfl⟩) (.nil b)))

theorem rigidNeutral {k : Nat} {C : Frame} {a : E} {r : Role}
    (ops : ScopeOps Code k) (p : PCore Code k C a) (q : Read C r (neg a))
    (h : badRoof (bracket C) = true) :
    Region (cell p.value) (emitPosCore ops p q) := by
  cases p with
  | pair u v =>
    exact .branch q u v (by simp only [PCore.value,cell]; omega)
      (by simp only [PCore.value,cell]; omega)
  | family _ _ _ _ => have h := badNegative h q.mem; cases h
  | deny _ => have h := badNegative h q.mem; cases h
  | line d =>
    have impossible : (Tree.clashE d.erase).check k (bracket C) = true := by
      simp only [Tree.check,d.erase_check,d.erase_ends,q.mem,decide_true,Bool.true_and]
    exact False.elim (noTree (.clashE d.erase) h impossible)

theorem pricedNeutral {k : Nat} {C : Frame} {a b : E} {n : Nat} {r : Role}
    (ops : ScopeOps Code k) (p : PCore Code k C a) (q : Read C r (neg b))
    (z : Zig rootBeta a b n) (h : badRoof (bracket C) = true) :
    Region (cell p.value) (coreToNeutral ops p q z) := by
  unfold coreToNeutral
  obtain ⟨⟨_,walk⟩,_⟩ := (reverseZig z).toRigid p.rigid
  cases walk with
  | nil => exact rigidNeutral ops p q h
  | cons e _ =>
    obtain ⟨s,body,term,h0,_⟩ := StockReadyAll.betaHead e
    cases h0
    have impossible := badNegative h q.mem
    cases impossible

theorem pricedPrincipal {k : Nat} {C : Frame} {a : E}
    (ops : ScopeOps Code k) (p : PCore Code k C a) (q : NCore Code k C a) :
    Region (play p.value q.value) (coreToCore ops p q) := by
  cases p <;> cases q
  case pair.split =>
    simp only [coreToCore]
    exact .enters _ _
  case family.request =>
    simp only [coreToCore]
    exact .enters _ _
  case deny.affirm q p => exact .peel p q (.nil _) (polarityPays p q)
  case line.takeLine d t =>
    simpa only [coreToCore,E.eq.noConfusion,E.noConfusion,id] using
      (Region.arithmetic (massBefore:=play (PCore.line d).value (NCore.takeLine t).value)
        d t (by simp [play,PCore.value,NCore.value,cell]))

theorem headsPriced {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (ops : ScopeOps Code k) (p : PHead Code k C a) (q : NHead Code k C b)
    (z : Zig rootBeta a b n) (h : badRoof (bracket C) = true) :
    Region (play p.value q.value) (heads ops p q z) := by
  cases p with
  | neutral v => exact False.elim (badPositive h _ v.mem)
  | clos T g => exact .enters T (.cons (.castN (reverseZig z) q.value) g)
  | posOut v => exact .peel _ _ (.nil _) (posOutActual ops q z v).2
  | specOut t ht p => exact .peel _ _ (.nil _) (specOutActual ops ht q z p).2
  | core pc =>
    cases q with
    | neutral q =>
      simpa only [heads,play,PHead.value,NHead.value,cell,Nat.add_zero] using pricedNeutral ops pc q z h
    | negOut q => exact .peel _ _ (.nil _) (coreNegOutActual ops pc z q).2
    | core nc =>
      unfold heads
      have same := StockReadyAll.rigidEq z pc.rigid nc.rigid
      cases same
      exact pricedPrincipal ops pc nc

theorem playPriced {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (ops : ScopeOps Code k) (p : Cell Code k C (pos a)) (q : Cell Code k C (neg b))
    (z : Zig rootBeta a b n) (h : badRoof (bracket C) = true) :
    Region (play p q) (playStep ops p q z) := by
  unfold playStep
  simpa only [play,positiveView,negativeView] using headsPriced ops (signedView p).head
    (signedView q).head (StockReadyAll.appendZig (StockReadyAll.appendZig (signedView p).path z)
      (StockReadyAll.reverseZig (signedView q).path)) h


end
#print axioms playPriced
end StockLazyUnifiedAdminDebt
