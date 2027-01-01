import OrdinalAnalysisAdaptersACA0WOP436.OmegaRunMonotone

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords
open L2Logic.CodedOmega.Literal.L2Transfer
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def classValid : Relation 4 := validWord.project (fun _=>0)
def classPrefix : Relation 4 := prefixEq.project (v3 2 0 1)
def classLong : Relation 4 := .neg (ltR (len (.proj 0)) (.proj 2))
def classHead : Relation 4 := .imp (ltR (.proj 2) (len (.proj 0)))
    (leX (elem (.proj 2) (.proj 0)) (.proj 3))

/-- A class consists of words in A sharing a prefix of length k, with
length at least k and a weak upper bound e on the next exponent if live. -/
def boundedClass (A:Nat):Relation 4 :=
  .and (.mem A (.proj 0)) (.and classValid (.and classPrefix (.and classLong classHead)))

def classDescBody (A:Nat):Relation 5 :=
  .and ((boundedClass A).project (v4 0 2 3 4)) (wordLess.project (v2 0 1))

def classNoLeast (A:Nat):Relation 3 :=
  .all (.imp (boundedClass A) (.ex (classDescBody A)))

def badClass (A:Nat):Relation 3 :=
  .and (.ex (boundedClass A)) (classNoLeast A)

def badBound (A:Nat):Relation 1 :=
  .and (inD (.proj 0)) (.ex (.ex (badClass A)))

theorem classMember (A:Nat)(w p k e:Term)(h:D T Γ ((boundedClass A).compile (v4 w p k e))):
    D T Γ (.mem w A) := by
  have mem:D T Γ ((Relation.mem A (.proj 0)).compile (v4 w p k e)):=mp ((under T Γ).and_left _ _) h
  exact (memCompileValue (.proj 0) (v4 w p k e) A w (eqRefl _)).mp mem

theorem classValidWord (A:Nat)(w p k e:Term)(h:D T Γ ((boundedClass A).compile (v4 w p k e))):
    D T Γ (validWord.compile (fun _=>w)) := by
  have d:D T Γ (classValid.compile (v4 w p k e)) :=mp ((under T Γ).and_left _ _) (mp ((under T Γ).and_right _ _) h)
  exact (projectRead validWord (fun _=>0) (v4 w p k e)).mp d

theorem classPrefixEq (A:Nat)(w p k e:Term)(h:D T Γ ((boundedClass A).compile (v4 w p k e))):
    D T Γ (prefixEq.compile (v3 k w p)) := by
  have d:D T Γ (classPrefix.compile (v4 w p k e)) :=mp ((under T Γ).and_left _ _) (mp ((under T Γ).and_right _ _) (mp ((under T Γ).and_right _ _) h))
  have q:=projectRead (T:=T) (Γ:=Γ) prefixEq (v3 (2:Fin 4) 0 1) (v4 w p k e)
  rw [mapV3] at q
  exact q.mp d

theorem classLengthRead (w p k e n:Term)(lw:D T Γ (graph lengthPR (fun _=>w) n)):
    D T Γ (classLong.compile (v4 w p k e))↔D T Γ (.neg (.lt n k)) := by
  constructor
  · intro h
    apply mp ((under T Γ).contrapos ?_) h
    apply introImp
    let Δ:=Γ++[L2.Form.lt n k]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    exact (ltFlagRead (len (.proj 0)) (.proj 2) (v4 w p k e) n k
      (lengthValue 0 (v4 w p k e) n (weaken lw ext)) (eqRefl _)).mpr (hyp (by simp [Δ]))
  · intro h
    apply mp ((under T Γ).contrapos ?_) h
    apply introImp
    let Δ:=Γ++[(ltR (len (.proj 0)) (.proj 2)).compile (v4 w p k e)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have chk:D T Δ ((ltR (len (.proj 0)) (.proj 2)).compile (v4 w p k e)):=hyp (by simp [Δ])
    exact (ltFlagRead (len (.proj 0)) (.proj 2) (v4 w p k e) n k
      (lengthValue 0 (v4 w p k e) n (weaken lw ext)) (eqRefl _)).mp chk

theorem classLength (A:Nat)(w p k e n:Term)(h:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n)):D T Γ (.neg (.lt n k)) := by
  have d:D T Γ (classLong.compile (v4 w p k e)):=mp ((under T Γ).and_left _ _)
    (mp ((under T Γ).and_right _ _) (mp ((under T Γ).and_right _ _) (mp ((under T Γ).and_right _ _) h)))
  exact (classLengthRead w p k e n lw).mp d

theorem classHeadBound (A:Nat)(w p k e n a:Term)(h:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (ga:D T Γ (graph entryPR (v2 k w) a))(live:D T Γ (.lt k n)):
    D T Γ (.or (.eq a e) (orderedPair a e)) := by
  have d:D T Γ (classHead.compile (v4 w p k e)):=mp ((under T Γ).and_right _ _)
    (mp ((under T Γ).and_right _ _) (mp ((under T Γ).and_right _ _) (mp ((under T Γ).and_right _ _) h)))
  have lt:=(ltFlagRead (.proj 2) (len (.proj 0)) (v4 w p k e) k n (eqRefl _)
    (lengthValue 0 (v4 w p k e) n lw)).mpr live
  exact (weakOrderRead (elem (.proj 2) (.proj 0)) (.proj 3) (v4 w p k e) a e
    (entryProjected 2 0 (v4 w p k e) a ga) (eqRefl _)).mp (mp d lt)

theorem classIntro (A:Nat)(w p k e n:Term)
    (mem:D T Γ (.mem w A))(valid:D T Γ (validWord.compile (fun _=>w)))
    (pref:D T Γ (prefixEq.compile (v3 k w p)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (long:D T Γ (.neg (.lt n k)))
    (head:∀ (Δ:List L2.Form)(a:Term),(∀ f∈Γ,f∈Δ)→D T Δ (.lt k n)→
        D T Δ (graph entryPR (v2 k w) a)→D T Δ (.or (.eq a e) (orderedPair a e))):
    D T Γ ((boundedClass A).compile (v4 w p k e)) := by
  let H:=under T Γ
  have b:=(memCompileValue (.proj 0) (v4 w p k e) A w (eqRefl _)).mpr mem
  have c:=(projectRead validWord (fun _=>0) (v4 w p k e)).mpr valid
  have pr:=projectRead (T:=T) (Γ:=Γ) prefixEq (v3 (2:Fin 4) 0 1) (v4 w p k e)
  rw [mapV3] at pr
  have d:=pr.mpr pref
  have l:=(classLengthRead w p k e n lw).mpr long
  have q:D T Γ (classHead.compile (v4 w p k e)):=by
    apply introImp
    let Δ:=Γ++[(ltR (.proj 2) (len (.proj 0))).compile (v4 w p k e)]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have chk:D T Δ ((ltR (.proj 2) (len (.proj 0))).compile (v4 w p k e)):=hyp (by simp [Δ])
    have live:=(ltFlagRead (.proj 2) (len (.proj 0)) (v4 w p k e) k n (eqRefl _)
      (lengthValue 0 (v4 w p k e) n (weaken lw ex))).mp chk
    let goal:=(leX (elem (.proj 2) (.proj 0)) (.proj 3)).compile (v4 w p k e)
    apply withGraphValue entryPR (v2 k w) goal []
    intro a _ ga
    let Ψ:=Δ++[graph entryPR (v2 k w) (.var a)]
    have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
    have ex3:∀ f∈Γ,f∈Ψ:=fun f hf=>ex2 f (ex f hf)
    exact (weakOrderRead (elem (.proj 2) (.proj 0)) (.proj 3) (v4 w p k e) (.var a) e
      (entryProjected 2 0 (v4 w p k e) (.var a) ga) (eqRefl _)).mpr
      (head Ψ (.var a) ex3 (weaken live ex2) ga)
  exact H.and_intro b (H.and_intro c (H.and_intro d (H.and_intro l q)))

theorem badClassMember (A:Nat)(p k e:Term)(h:D T Γ ((badClass A).compile (v3 p k e))):
    D T Γ ((Relation.ex (boundedClass A)).compile (v3 p k e)) :=
  mp ((under T Γ).and_left _ _) h

theorem badClassSmaller (A:Nat)(w p k e:Term)
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e))):
    D T Γ ((Relation.ex (classDescBody A)).compile (v4 w p k e)) := by
  have all:D T Γ ((classNoLeast A).compile (v3 p k e)):=mp ((under T Γ).and_right _ _) bad
  have h:=allCompileElim (.imp (boundedClass A) (.ex (classDescBody A))) (v3 p k e) w all
  have eq:(Fin.cases w (v3 p k e):Fin 4→Term)=v4 w p k e:=by
    funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) j
  rw [eq] at h
  exact mp h mem

#print axioms classIntro
#print axioms classHeadBound
#print axioms badClassSmaller
end L2Logic.OmegaExponent
