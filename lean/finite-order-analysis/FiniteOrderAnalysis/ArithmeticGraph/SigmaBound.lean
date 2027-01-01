import FiniteOrderAnalysis.ArithmeticGraph.GraphTransfer

namespace Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}

inductive SigmaProof : {n : Nat} → CF n → Type where
  | truth {n} : SigmaProof (.neg (.bot : CF n))
  | eq {n} (t u : CT n) : SigmaProof (.eq t u)
  | conj {n} {f q : CF n} : SigmaProof f → SigmaProof q → SigmaProof (.conj f q)
  | ex {n} {f : CF (n+1)} : SigmaProof f → SigmaProof (.ex f)
  | bAll {n} (t : CT n) {f : CF (n+1)} : SigmaProof f → SigmaProof (CF.bAll t f)

def sigmaLt {n : Nat} (t u : CT n) : SigmaProof (CF.lt t u) :=
  .ex (.eq _ _)

def sigmaBeta {n : Nat} (b c i u : CT n) : SigmaProof (CF.beta b c i u) :=
  .conj (.ex (.eq _ _)) (sigmaLt _ _)

def sigmaMany {n : Nat} : (m : Nat) → (f : CF (n+m)) →
    SigmaProof f → SigmaProof (existsMany m f)
  | 0,_,h=>h
  | m+1,f,h=>sigmaMany m (.ex f) (.ex h)

def sigmaConj {n : Nat} : (m : Nat) → (f : Fin m→CF n) →
    (∀ i, SigmaProof (f i))→SigmaProof (conjunctMany m f)
  | 0,_,_=>.truth
  | m+1,f,h=>.conj (h 0) (sigmaConj m (fun i=>f i.succ) (fun i=>h i.succ))

def SigmaGenerator {n : Nat} (G : Generator n) :=
  ∀ {l : Nat} (ts : Fin n→CT l) (y : CT l), SigmaProof (G ts y)

def sigmaComp {m n : Nat} {f : Generator m} {gs : Fin m→Generator n}
    (h : SigmaGenerator f) (k : ∀ i, SigmaGenerator (gs i)) : SigmaGenerator (graphComp f gs) :=
  fun {_} _ts _out=>sigmaMany m _ (.conj (sigmaConj m _ (fun i=>k i _ _)) (h _ _))

def sigmaRec {n : Nat} {b : Generator n} {s : Generator (n+2)}
    (hb : SigmaGenerator b) (hs : SigmaGenerator s) : SigmaGenerator (graphRec b s) :=
  fun {_} _ts _out=>.ex (.ex (.conj
    (.ex (.conj (sigmaBeta _ _ _ _) (hb _ _)))
    (.conj (.bAll _ (.ex (.ex (.conj (sigmaBeta _ _ _ _)
      (.conj (sigmaBeta _ _ _ _) (hs _ _))))))
      (sigmaBeta _ _ _ _))))

def graphSigma : {n : Nat} → (p : PR n)→SigmaGenerator (graph p)
  | _,.zero=>fun _ _=>.eq _ _
  | _,.succ=>fun _ _=>.eq _ _
  | _,.proj _=>fun _ _=>.eq _ _
  | _,.comp f gs=>sigmaComp (graphSigma f) (fun i=>graphSigma (gs i))
  | _,.recN b s=>sigmaRec (graphSigma b) (graphSigma s)

def upRen {n m : Nat} (r : Fin n→Fin m) : Fin (n+1)→Fin (m+1) :=
  Fin.cases 0 (Fin.succ ∘ r)

def CF.bEx {n : Nat} (t : CT n) (f : CF (n+1)) : CF n :=
  .ex (.conj (CF.lt (.var 0) t.wk) f)

theorem CF.bExHolds {n : Nat} (t : CT n) (f : CF (n+1)) (xs : Args B n) :
    (CF.bEx t f).holds xs ↔ ∃ i, i<t.value xs ∧ f.holds (addArg i xs) := by
  simp only [CF.bEx,CF.holds,CF.ltHolds,CT.value,CT.wkValue,argZero]

/-- The usual bounded grammar, with the standard arithmetic less-than
abbreviation in the bounded-quantifier guard. -/
inductive BoundedShape : {n : Nat}→CF n→Prop where
  | truth {n} : BoundedShape (.neg (.bot : CF n))
  | eq {n} (t u : CT n) : BoundedShape (.eq t u)
  | conj {n} {f q : CF n} : BoundedShape f → BoundedShape q → BoundedShape (.conj f q)
  | bEx {n} (t : CT n) {f : CF (n+1)} : BoundedShape f → BoundedShape (CF.bEx t f)
  | bAll {n} (t : CT n) {f : CF (n+1)} : BoundedShape f → BoundedShape (CF.bAll t f)

/-- Every unbounded existential in the supplied finite Sigma recipe
is replaced by one bounded by a single numerical witness. -/
def SigmaProof.bound {n m : Nat} {f : CF n} (s : SigmaProof f)
    (r : Fin n→Fin m) (cap : CT m) : CF m :=
  match s with
  | .truth=>.neg .bot
  | .eq t u=>.eq (t.ren r) (u.ren r)
  | .conj h k=>.conj (h.bound r cap) (k.bound r cap)
  | .ex h=>CF.bEx cap (h.bound (upRen r) cap.wk)
  | .bAll t h=>CF.bAll (t.ren r) (h.bound (upRen r) cap.wk)

theorem SigmaProof.bounded {n m : Nat} {f : CF n} (s : SigmaProof f)
    (r : Fin n→Fin m) (cap : CT m) : BoundedShape (s.bound r cap) := by
  induction s generalizing m with
  | truth=>exact .truth
  | eq t u=>exact .eq _ _
  | conj _ _ ih jh=>exact .conj (ih _ _) (jh _ _)
  | ex _ ih=>exact .bEx _ (ih _ _)
  | bAll _ _ ih=>exact .bAll _ (ih _ _)

def SigmaProof.bMeaning {n : Nat} {f : CF n} (s : SigmaProof f)
    (xs : Args B n) (cap : Q B) : Prop :=
  match s with
  | .truth=>True
  | .eq t u=>t.value xs=u.value xs
  | .conj h k=>h.bMeaning xs cap ∧ k.bMeaning xs cap
  | .ex h=>∃ i, i<cap ∧ h.bMeaning (addArg i xs) cap
  | .bAll t h=>∀ i, i<t.value xs→h.bMeaning (addArg i xs) cap

theorem upEnv {n m : Nat} (r : Fin n→Fin m) (xs : Args B m) (x : Q B) :
    addArg x xs ∘ upRen r=addArg x (xs ∘ r) := by
  funext i;cases i using Fin.cases <;> rfl

theorem SigmaProof.boundHolds {n m : Nat} {f : CF n} (s : SigmaProof f)
    (r : Fin n→Fin m) (cap : CT m) (xs : Args B m) :
    (s.bound r cap).holds xs ↔ s.bMeaning (xs ∘ r) (cap.value xs) := by
  induction s generalizing m with
  | truth=>simp [SigmaProof.bound,CF.holds,SigmaProof.bMeaning]
  | eq t u=>simp [SigmaProof.bound,CF.holds,SigmaProof.bMeaning,CT.renValue]
  | conj _ _ ih jh=>simp [SigmaProof.bound,CF.holds,SigmaProof.bMeaning,ih,jh]
  | ex _ ih=>simp [SigmaProof.bound,CF.bExHolds,SigmaProof.bMeaning,ih,upEnv,CT.wkValue]
  | bAll _ _ ih=>simp [SigmaProof.bound,CF.bAllHolds,SigmaProof.bMeaning,ih,upEnv,CT.wkValue,CT.renValue]

theorem SigmaProof.mono {n : Nat} {f : CF n} (s : SigmaProof f)
    (xs : Args B n) {a b : Q B} (h : a≤b) : s.bMeaning xs a→s.bMeaning xs b := by
  induction s with
  | truth=>exact id
  | eq=>exact id
  | conj _ _ ih jh=>exact fun ⟨u,v⟩=>⟨ih _ u,jh _ v⟩
  | ex _ ih=>rintro ⟨i,e,g⟩;exact ⟨i,lt_le_trans e h,ih _ g⟩
  | bAll _ _ ih=>intro p i lt;exact ih _ (p i lt)

theorem SigmaProof.sound {n : Nat} {f : CF n} (s : SigmaProof f)
    (xs : Args B n) (cap : Q B) : s.bMeaning xs cap→f.holds xs := by
  induction s with
  | truth=>intro _;exact id
  | eq=>exact id
  | conj _ _ ih jh=>exact fun ⟨u,v⟩=>⟨ih _ u,jh _ v⟩
  | ex _ ih=>rintro ⟨i,_,h⟩;exact ⟨i,ih _ h⟩
  | bAll _ _ ih=>intro h;apply (CF.bAllHolds _ _ _).mpr;intro i lt;exact ih _ (h i lt)

#print axioms graphSigma
#print axioms SigmaProof.bounded
#print axioms SigmaProof.boundHolds
end
end Aperture.Names.Mixed.Numerics.ArithmeticSyntax

