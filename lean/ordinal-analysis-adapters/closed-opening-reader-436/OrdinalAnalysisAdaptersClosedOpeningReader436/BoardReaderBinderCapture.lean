import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderCapture
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

abbrev OpenCtx (q : Plan) := X::(context q).map (Ty.rename Nat.succ)

theorem defaultTypeRaise (z : Nat) :
    defaultTypes (z+1)=X::(defaultTypes z).map (Ty.rename Nat.succ) := by
 simp only [defaultTypes,List.range_succ_eq_map,List.map_cons,List.map_map]
 rfl

def openPoolRead {q : Plan} {m d : Nat} (h : q.valid m d) :
    Read (OpenCtx q) (poolTypes (q.pool.map Entry.raise)) :=
 fun i A hi => var (i+1) (by
   change ((context q).map (Ty.rename Nat.succ))[i]?=some A
   simp only [context,List.map_append]
   have e := poolTypesRaise q.pool q.depth (poolFits h)
   rw [←e]
   have hlt : i < (poolTypes (q.pool.map Entry.raise)).length := by
     by_cases he : i < (poolTypes (q.pool.map Entry.raise)).length
     · exact he
     · simp [List.getElem?_eq_none (Nat.le_of_not_gt he)] at hi
   rw [List.getElem?_append_left hlt]; exact hi)
   (poolPF _ _ (raisedPoolFits (poolFits h)) _ (List.mem_of_getElem? hi))

def openDefaultsRead {q : Plan} {m d : Nat} (_h : q.valid m d) :
    Read (OpenCtx q) (defaultTypes (q.depth+1)) :=
 fun i A hi =>
   if e : i=0 then
     var 0 (by
       subst i
       rw [defaultTypeRaise] at hi
       exact hi)
       (defaultTypesPF _ _ (List.mem_of_getElem? hi))
   else
     var ((poolTypes q.pool).length+i)
      (by
        have hip : 0<i:=Nat.pos_of_ne_zero e
        have eq : (poolTypes q.pool).length+i = ((poolTypes q.pool).length+(i-1))+1 := by omega
        rw [eq]
        change ((context q).map (Ty.rename Nat.succ))[(poolTypes q.pool).length+(i-1)]?=some A
        rw [context,List.map_append,List.getElem?_append_right (by simp)]
        simp only [List.length_map]
        have ee : (poolTypes q.pool).length + (i-1) - (poolTypes q.pool).length=i-1 := by omega
        rw [ee]
        rw [defaultTypeRaise] at hi
        cases i with
        | zero=>omega
        | succ i=>exact hi)
      (defaultTypesPF _ _ (List.mem_of_getElem? hi))

def raisedCapture {q : Plan} {m d : Nat} (h : q.valid m d) (B : Form) :
    Args (OpenCtx q) (context (q.enter B)) :=
 let pp := padPool (poolRead _ (openPoolRead h)) (q.depth+1) (raisedPoolFits (poolFits h))
 pp.args.append (argsRead _ (openDefaultsRead h))

def frozenCapture {q : Plan} {m d : Nat} (h : q.valid m d) (B : Form) :
    Args (OpenCtx q) (context (q.store B)) :=
 let pp := padPool (poolRead _ (openPoolRead h)) (q.depth+1) (raisedPoolFits (poolFits h))
 (freezePool pp).args.append (argsRead _ (openDefaultsRead h))

#print axioms raisedCapture
#print axioms frozenCapture
end Aperture.Graded.Port.DirectReader
