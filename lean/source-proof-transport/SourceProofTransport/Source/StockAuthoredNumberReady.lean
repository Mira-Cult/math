import SourceProofTransport.Source.StockPreparedNatPair

/-! Generate the Number premise from the actual compiler's source frame
and canonical guard block, without taking an original guard port as a
separate premise. The selected logical shell still supplies its literal
typed bracket; this theorem proves the provider and its check. -/
namespace StockAuthoredNumberReady
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalInput23
open StockTheoryLeafEnvelope (Binder nominal)
open StockKnownNumberTotal StockPreparedNatPair

def sealNames (F : Frame) : Prop :=
  F.names = nominal (F.scope.map (fun b => ⟨b.issuer,b.sort,b.label⟩))

theorem rootNames : sealNames StockLogicalInput23.root := rfl

theorem enterNames {F : Frame} (ok : sealNames F) (b : Eigen) :
    sealNames (F.enter b) := by
  have h : F.names = nominal (F.scope.map (fun b => ⟨b.issuer,b.sort,b.label⟩)) := ok
  unfold sealNames StockLogicalInput23.Frame.enter
  simp only [List.map_append,List.map_cons,List.map_nil,nominal,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [h]
  rfl

theorem guardsAtNat (ν : Names) (c : Ctx) (tail : Br) {i : Nat}
    (hc : 0 < c.length) (hi : i < c.depth .nat) :
    (StockNominalShells.guardsAt ν c ++ tail)[i]? = some (pos (.number (ν .nat i))) := by
  cases e : c.length with
  | zero => omega
  | succ m =>
    unfold StockNominalShells.guardsAt
    rw [e,List.range_succ_eq_map,List.flatMap_cons,List.append_assoc]
    rw [List.getElem?_append_left (by simpa [SortTy.ofLevel] using hi)]
    simp [List.getElem?_map,List.getElem?_range hi,SortTy.ofLevel,E.guard]

/-- A genuine compiler guard request for an authored compound witness:
the role aperture and the old Nat support rows are derived from the
exact prefix and original bracket, not furnished as a successful reply. -/
theorem supplied (F : Frame) (c : Ctx) (body : Fm) (t : NumTm)
    (mode : WitnessRule) (path sub : Site) (X : Br) (q : Seq)
    (source : sealNames F)
    (hk : 1 < c.length) (wf : t.wf c = true)
    (nonvar : variableKey (.num t) = none)
    (wellRoof : well c.length
      (neg (.number (RichGentzen.num F.names t)) :: X ++ StockNominalShells.bracket F.names c q) = true) :
    let v := RichGentzen.num F.names t
    let r := numRequest F c path mode .nat body (.num t) v (.number v) sub
      (neg (.number v)::X) (StockNominalShells.bracket F.names c q)
    ∃ p, p.audit c.length r.goal = true ∧
      provideGuard StockTheoryNatCovKits.knownNumbers r =
        some (.finiteNatKit,StockLogicalBase.embed p) := by
  let v := RichGentzen.num F.names t
  let r := numRequest F c path mode .nat body (.num t) v (.number v) sub
    (neg (.number v)::X) (StockNominalShells.bracket F.names c q)
  have hereName : F.names = nominal (F.scope.map (fun b => ⟨b.issuer,b.sort,b.label⟩)) := source
  have head : r.goal[0]? = some (neg r.negative) := rfl
  have good : well r.context.length r.goal = true := wellRoof
  have obj : r.object =
      RichGentzen.num (nominal (r.current.map (fun b => ⟨b.issuer,b.sort,b.label⟩))) t := by
    change RichGentzen.num F.names t = RichGentzen.num (nominal
      (F.scope.map (fun b => ⟨b.issuer,b.sort,b.label⟩))) t
    rw [hereName]
  have negE : r.negative = .number
      (RichGentzen.num (nominal (r.current.map (fun b => ⟨b.issuer,b.sort,b.label⟩))) t) :=
    congrArg E.number obj
  have rows : OriginalRows r (nominal (r.current.map (fun b => ⟨b.issuer,b.sort,b.label⟩))) t := by
    intro i used
    have hi := usedInScope c t wf i used
    change ((neg (.number v)::X) ++ StockNominalShells.bracket F.names c q)[(neg (.number v)::X).length+i]? =
      some (pos (.number (nominal (F.scope.map (fun b => ⟨b.issuer,b.sort,b.label⟩)) .nat i)))
    rw [hereOrOld]
    have old := guardsAtNat F.names c
      (q.ant.map (fun a => pos (form F.names a)) ++ q.suc.map (fun a => neg (form F.names a)))
      (show 0 < c.length from Nat.zero_lt_of_lt hk) hi
    rw [hereName] at old
    simpa only [StockNominalShells.bracket,List.append_assoc,hereName] using old
  obtain ⟨p,serve,ok⟩ := knownNumbersSome r t rfl nonvar rfl hk wf good ⟨obj,negE,head,rows⟩
  have check : (StockLogicalBase.embed p).check r.context.length r.goal = true :=
    (StockLogicalBase.embed_check p _ _).trans (Bool.and_eq_true_iff.mp ok).2
  refine ⟨p,ok,?_⟩
  have eqW : variableKey r.witness = none := nonvar
  have eqS : r.sort = .nat := rfl
  change provideGuard StockTheoryNatCovKits.knownNumbers r =
    some (.finiteNatKit,StockLogicalBase.embed p)
  simp [provideGuard,eqW,eqS,serve,check]

end StockAuthoredNumberReady
