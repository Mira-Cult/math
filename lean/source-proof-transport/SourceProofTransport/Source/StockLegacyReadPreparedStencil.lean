import SourceProofTransport.Source.StockLegacyReadArity

/-! Unrun after reset. Pure exact preparation stencil for the real
legacy Read lane at every positive finite sort: no lower evaluator,
proof output or quote witness is an input. -/
namespace StockLegacyReadPreparedStencil
open RichGentzen RichGentzen.Signed Z3Source StockGroundTarget
open StockSealedRelation StockLegacySetRefute StockLegacyOpening StockLegacyIff
open StockLegacyReadClosure StockLegacyBucketShape

def child (J : CodeRoof) (rev : Bool) : Request :=
  aperture J.z J.sort J.x J.a J.y J.b (J.readPair.raise 2) .relation
    (afterOpen J.sort J.x J.y J.a J.b (if rev then J.R else J.L))

def method (J : CodeRoof) (rev : Bool) : Sketch :=
  if rev then impT' J.gb J.fa (.ready (.clash J.y J.b)) (.ready (.clash J.x J.a))
  else impT' J.fa J.gb (.ready (.clash J.x J.a)) (.ready (.clash J.y J.b))

def arm (J : CodeRoof) (rev : Bool) : Sketch :=
  .allT J.sort.level (.all J.sort.level J.m) J.a
    (.allT J.sort.level J.openA J.b
      (impT' J.z J.I (.hole (child J rev)) (.andT J.f J.g (method J rev))))

def sketch (J : CodeRoof) : Sketch :=
  .fresh J.sort.level (.all J.sort.level J.m) (bound J.C)
    (.fresh J.sort.level J.openA (bound J.D)
      (impF' J.z J.I (.andF J.f J.g
        (impF' J.fa J.gb (arm J false)) (impF' J.gb J.fa (arm J true)))))

theorem lanes (J : CodeRoof) (i : Nat) (r : Request)
    (old : r.d = .read J.x J.y i)
    (left : J.L[J.L.length-J.C.length+i]? = some (pos (.equality (.set J.sort) J.x J.y)))
    (right : J.R[J.R.length-J.C.length+i]? = some (pos (.equality (.set J.sort) J.x J.y))) :
    move J.sort r.d (J.L.length-J.C.length) J.a J.b J.readPair false J.L
      (fun _ => some (.ready (.clash J.y J.b))) = some (arm J false) ∧
    move J.sort r.d (J.R.length-J.C.length) J.a J.b J.readPair true J.R
      (fun _ => some (.ready (.clash J.x J.a))) = some (arm J true) := by
  rw [old]
  constructor
  · have hit : atPort J.L (J.L.length-J.C.length+i) (pos (.equality (.set J.sort) J.x J.y)) = true :=
      decide_eq_true left
    rw [move.eq_1,hit]
    rfl
  · have hit : atPort J.R (J.R.length-J.C.length+i) (pos (.equality (.set J.sort) J.x J.y)) = true :=
      decide_eq_true right
    rw [move.eq_1,hit]
    rfl

theorem exact {k : Nat} {r : Request} {t : SortTy} (h : Read k r) (tag : r.sort = .set t)
    (fit : t.level < k) :
    ∃ x y i, r.d = .read x y i ∧
      let J : CodeRoof := ⟨t,x,y,r.roof⟩
      prepare k r = some (sketch J) ∧
      Shape k (t.level+1) r.roof (sketch J) [child J false,child J true] ∧
      StockRelationBuckets.collect (t.level+1) r.roof (sketch J) = some [child J false,child J true] := by
  obtain ⟨x,y,i,d,m,Tx,Ty,positive,negative⟩ := h.witness
  rw [tag] at Tx Ty positive negative
  let J : CodeRoof := ⟨t,x,y,r.roof⟩
  have left : J.L[J.L.length-J.C.length+i]? = some (pos (.equality (.set t) x y)) := by
    obtain ⟨P,e⟩ := J.leftPrefix
    rw [e,show (P++J.C).length-J.C.length = P.length by simp,StockPreparedNatPair.hereOrOld]
    exact positive
  have right : J.R[J.R.length-J.C.length+i]? = some (pos (.equality (.set t) x y)) := by
    obtain ⟨P,e⟩ := J.rightPrefix
    rw [e,show (P++J.C).length-J.C.length = P.length by simp,StockPreparedNatPair.hereOrOld]
    exact positive
  have phase := lanes J i r d left right
  have ret : setRefute t r x y = some (sketch J) := by
    unfold setRefute
    change (move t r.d (J.L.length-J.C.length) J.a J.b J.readPair false J.L
      (fun _ => some (.ready (.clash y J.b)))).bind _ = _
    rw [phase.1]
    change (move t r.d (J.R.length-J.C.length) J.a J.b J.readPair true J.R
      (fun _ => some (.ready (.clash x J.a)))).bind _ = _
    rw [phase.2]
    rfl
  have picked : atPort r.roof r.negativePort (neg (.equality (.set t) x y)) = true := decide_eq_true negative
  have go : prepare k r = some (sketch J) := by
    simp only [prepare,tag,d,Desc.ends,m,goal,bind,Option.bind,picked,Bool.not_true]
    exact ret
  have aOK : OK k [] J.a (.obj t.level) := .p fit
  have bOK : OK k [] J.b (.obj t.level) := .p fit
  let l := StockLegacyReadMove.read (rank:=t.level+1) (q:=J.readPair) (rev:=false)
    (Nat.lt_succ_self _) (closedOfOK Tx) (closedOfOK Ty) aOK bOK left J.firstLeft
  let r' := StockLegacyReadMove.read (rank:=t.level+1) (q:=J.readPair) (rev:=true)
    (Nat.lt_succ_self _) (closedOfOK Tx) (closedOfOK Ty) aOK bOK right J.firstRight
  let rekey {a b : Desc} (eq : a = b) {off : Nat} {rev : Bool} {C : Br}
      (p : StockLegacyReadMove.Pass k (t.level+1) t b off x y J.a J.b J.readPair rev C) :
      StockLegacyReadMove.Pass k (t.level+1) t a off x y J.a J.b J.readPair rev C := eq.symm ▸ p
  have eraseKey {a b : Desc} (eq : a = b) {off : Nat} {rev : Bool} {C : Br}
      (p : StockLegacyReadMove.Pass k (t.level+1) t b off x y J.a J.b J.readPair rev C) :
      (rekey eq p).jobs = p.jobs := by subst a; rfl
  have rootGoal : goal (.set t) r.mode x y = some (.equality (.set t) x y) := by rw [m]; rfl
  obtain ⟨old,prep,S⟩ := actualShape J rfl tag (by rw [d]; rfl) rootGoal negative
    (closedOfOK Tx) (closedOfOK Ty) fit (rekey d l) (rekey d r')
  have syntactic : old = sketch J := Option.some.inj (prep.symm.trans go)
  subst old
  have lEq : (rekey d l).jobs = [child J false] := eraseKey d l
  have rEq : (rekey d r').jobs = [child J true] := eraseKey d r'
  rw [lEq,rEq] at S
  exact ⟨x,y,i,d,go,S,StockLegacyBucketRoster.collectOfRoster (shapeRoster S)⟩

#print axioms exact
end StockLegacyReadPreparedStencil
