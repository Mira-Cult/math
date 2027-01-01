"""Query a fixed typed ordinal-analysis capability in the installed transfer package."""
from dataclasses import dataclass
from pathlib import Path
import argparse
import subprocess
import json
import os
import tempfile



@dataclass(frozen=True)
class Request:
    profile: str
    atom: str
    namespace: str
    target: str
    key: str
    contract: str
    description: str
    params: str = ""

    def source(self, i):
        # Keep an operator law with trailing implicit binders unapplied.
        # Lean synthesizes the final dictionary in both forms.
        args = f"({self.target}) ({self.key}) ({self.contract})"
        call = (f"@Scoped.read _ _ _ {args} _" if self.atom.startswith("Operator.")
                else f"Scoped.read {args}")
        return f"""section
open {self.namespace}
{confirmation(self)}
noncomputable abbrev query{i} {self.params} :=
  {call}
end"""


def confirmation(r):
    """Pin the profile independently of the request's target and dictionary."""
    p = r.profile
    numeric = r.atom.startswith("Realization.")
    base = "none"
    if r.namespace == "OrdinalAnalysisAdapters.NativeSelection":
        port = r.target.split()[0]
        clock = port in {"fixedNames", "masterNames", "fixedPrograms", "masterPrograms"}
        if p != ("clock" if clock else "laver"):
            raise ValueError(r)
        mode = ".host"
        if port in {"fixedPrograms", "masterPrograms"}:
            mode = ".machine NativeQuery.RecursiveCertificateSearch.machine"
            source = ("FixedRankSelector.rank g" if port == "fixedPrograms" else "GlobalRankSelector.rank")
            extra = f"({r.target}).measurement.rank = OrdinalAnalysisAdapters.LaverConcrete.{source}"
        elif port == "plays":
            extra = f"({r.target}).measurement.rank = NativeConcreteOrdinal.gameOrdinalRank G"
        elif port == "names":
            extra = f"({r.target}).admitted = NativeQuery.NativeAnnotatedChartOrder.Name g"
        elif port in {"fixedNames", "masterNames"}:
            source = ("(NativeQuery.GradeRankSelector.nameOrder g).lt" if port == "fixedNames" else
                      "NativeQuery.LocalMasterSelector.nameOrder.lt")
            extra = f"({r.target}).presentation = {source}"
        else:
            c = "OrdinalAnalysisAdapters.LaverConcrete"
            t = f"({r.target})"
            extra = {
                "classes":f"{t}.presentation = OrdinalAnalysisAdapters.Laver.intrinsicOrder G P",
                "orders":f"{t}.presentation = (histories G q, compiled G q)",
                "via":f"{t}.presentation = ({c}.chartHistoryEmbedding G q).embed",
                "roster":f"{t}.presentation = ({c}.AnnotatedChart.chartNotation g).order",
                "row":f"{t}.presentation.1 = compiled NativeLongAsk.HistoricalQuietGraph.source q"
            }[port]
        return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).realization = {mode} ∧
    ({r.target}).base = none ∧
    {extra} := ⟨rfl, rfl, rfl, rfl⟩"""
    if "OrdinalAnalysisAdapters.Decisions" in r.namespace:
        mode = ".host"
        if r.namespace.endswith(".Raw"):
            cert = "NativeLongAsk.OrderSemantic.AggregateCalibration."
            choice = {"clock":{
                ".literal":"OrdinalAnalysisAdapters.GradedClocks.literalHistories",
                ".padded":"OrdinalAnalysisAdapters.GradedClocks.literalAll",
                ".grade g":"(NativeRankNameNotation.gradeNotation g).order",
                ".master":"NativeRankNameNotation.masterNotation.order"},
                "laver":{".marker M q":"(NativeLaverNotation.markNotation M q).order"},
                "collapse":{
                ".native":"FiniteTrace.ClockNative.Parity.numericOrder",
                ".stage g i":f"({cert}certNotation ({cert}stagePresent i)).order",
                ".cutoff g n":f"({cert}certNotation ({cert}cutoffPresent g n)).order",
                ".trace g n":"(NativeLongAsk.OrderSemantic.OpenAggregate.numericNotation g n).order"}}[p]
            expected = {f"site ({name})":order for name,order in choice.items()}[r.target]
            mode = ".numeric OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.abi"
            pres = f"({r.target}).presentation.1 = {expected}"
            admitted = "Nat"
        elif r.namespace.endswith(".Semantic"):
            if p != "collapse":
                raise ValueError(r)
            sem = "OrdinalAnalysisAdaptersAggregate436.SemanticProfile."
            trace = "NativeLongAsk.OrderSemantic.OpenAggregate."
            order = f"({trace}numericNotation g n).order"
            prof = f"({sem}profile g).target"
            expected, admitted = {
                "Notation.InitialSegmentExhaustion":(prof, prof+".order.Carrier"),
                "Notation.AggregateOperatorGeneration":(prof, sem+"FormationTree g"),
                "Notation.StrictEmbedding":(f"({order}, {trace}ordinaryNotation.{{0}} g n)", order+".Carrier")}[r.atom]
            pres = f"({r.target}).presentation = {expected}"
        else:
            typed = {"clock":"history", "laver":"addresses M q", "pi":"readers p t"}[p]
            if r.target not in {f"unaryTest ({typed})", f"binaryTest ({typed})"}:
                raise ValueError(r)
            d = f"({typed}).data"
            pres = f"({r.target}).presentation = {d}"
            admitted = "Nat" if r.atom.endswith("LegalityProgram") else f"{d}.order.Carrier × {d}.order.Carrier"
        return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    {pres} ∧
    ({r.target}).admitted = ({admitted}) ∧
    ({r.target}).realization = {mode} ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace.startswith("OrdinalAnalysisAdapters.Drivers"):
        if p not in {"clock", "laver", "collapse"}:
            raise ValueError(r)
        subject = ".component OrdinalAnalysisAdapters.StrengthSelection.omegaStock"
        mode = ".host"
        if r.atom.startswith("Realization."):
            mode = ".numeric OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.abi"
            atom = r.atom.removeprefix("Realization.Numerical")
            pres = "(StockDriver.driver, StockDriver.encoding)"
            family = "Nat"
            if atom == "Update":
                family = "Nat × Operational.Label StockDriver.sig"
            if atom in {"Quote", "Compare"}:
                pres = "mark ."+p
                if atom == "Compare":
                    family = "Nat × Nat"
        elif r.atom == "Derivation.SourceAdmissionExact":
            ref = {"Check.paired":"StockDriver.target", "Check.clock":"StockReader.goal",
                   "Check.laver":"NativeCompilation.goal"}[r.target]
            if r.target != "Check.paired" and r.target != "Check."+p:
                raise ValueError(r)
            check = {"Check.paired":"DescentReview.Read.checkRaw",
                     "Check.clock":"StockReader.compile", "Check.laver":"NativeCompilation.compile"}[r.target]
            pres = f"({ref}, fun x => ({check} x).isSome)"
            family = ref+".source"
        elif r.target == "Width.tier g" and p == "clock":
            subject = ".benchmark"
            pres = "fun p => (Aperture.Tier.Factor.program p.2).width"
            family = "fun p => Aperture.Tier.Factor.used p.2 ≤ g"
        elif r.atom == "Resource.StaticWidth":
            pres, family = "Width.observed ."+p, "StockReader.admitted"
        else:
            pres = "Local.rules g ."+p
            family = "OrdinalAnalysisAdapters436.MarkerLaunch.Families.issued g"
        return f"""example {r.params} :
    ({r.target}).subject = {subject} ∧
    ({r.target}).presentation = ({pres}) ∧
    ({r.target}).admitted = ({family}) ∧
    ({r.target}).realization = {mode} ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace == "OrdinalAnalysisAdapters.Battles":
        if p != "bi":
            raise ValueError(r)
        book = "OrdinalAnalysisAdaptersBuchholzProof436."
        ops = book + "Reduction."
        obj = "ArithmeticWitnesses.BarInduction.presentation"
        src = "L2Logic.Pi11CABI.Derives"
        subject = ".benchmark"
        if r.atom.startswith("Derivation."):
            level = "component" if r.target in {"fragment", "positive"} else "theory"
            subject = f".{level} {obj}"
        t = f"({r.target})"
        fields = {
            "fragment": (obj, "ArithmeticWitnesses.truePositive L2Logic.L2.ofPA"),
            "hilbert": (obj, src),
            "tower": (book+"embedResult", src),
            "withoutCuts": (book+"cutFreeResult", src),
            "positive": (book+"collapseResult", book+"collapseAdmitted"),
            "terms": (book+"reductionOrder", book+"reductionOrder.legal"),
            "replacements": (ops+"child", ops+"branching"),
            "tree": (book+"reductionOrder.before", "BuchholzOrdinals.OT"),
            "battle": (ops+"move", ops+"Battle"),
            "costs u": ("List.length", ops+"fromLaunch u")}
        pres, adm = fields[r.target]
        measure = {"tree":ops+"treeRank", "battle":ops+"battleRank", "costs u":ops+"duration u"}.get(
            r.target, ".unmeasured")
        return f"""example {r.params} :
    {t}.subject = {subject} ∧
    {t}.presentation = {pres} ∧ {t}.admitted = {adm} ∧
    {t}.measurement = {measure} ∧
    {t}.realization = .host ∧
    {t}.base = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace == "OrdinalAnalysisAdapters.SourceLaws":
        if r.atom.startswith("Reduction.") and p == "clock":
            subject = ".component (sequents g)"
            pres = "(OrdinalAnalysisAdaptersEditor436.StockEdits.target (k := g+2) (by omega), OrdinalAnalysisAdaptersEditor436.StockEdits.machine (g+2))"
            admitted = ("(OrdinalAnalysisAdaptersEditor436.StockEdits.machine (g+2)).invariant" if r.atom == "Reduction.TerminalJudgmentPreserved"
                        else "OrdinalAnalysisAdaptersEditor436.StockEdits.selected (k := g+2)")
        elif r.atom.startswith("Resource.") and p in {"clock","laver","collapse"}:
            c = "OrdinalAnalysisAdapters.Stock.stock (g+2)"
            subject = f".component (.ofCalculus ({c}))"
            pres = "CertificateCost.typedCost (OrdinalAnalysisAdapters.ProofCost.Source.stockAt g).raw"
            admitted = f"CertificateCost.accepted (C := {c})"
        elif p == "pra" and r.atom == "Derivation.SemanticCompleteness":
            c = "OrdinalAnalysisAdaptersPRA436.Certificates.calculus"
            subject = (".theory ({ JudgmentPresentation.ofCalculus "+c+
                       " with derives := Aperture.PRA.Object.Certificates.Judgment.derivable })")
            pres = "OrdinalAnalysisAdaptersPRA436.TermModels.termSemantics"
            admitted = "(fun _ _ => True)"
        else:
            raise ValueError(r)
        return f"""example {r.params} :
    ({r.target}).subject = {subject} ∧
    ({r.target}).presentation = {pres} ∧
    ({r.target}).admitted = {admitted} ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace == "OrdinalAnalysisAdapters.Ceilings":
        l = "OrdinalAnalysisAdapters.LaverConcrete."
        a = "NativeLongAsk.OrderSemantic.AggregateCalibration."
        n = "NativeLongAsk.OrderSemantic.OpenAggregate."
        u = l+"UnionRoots"
        g = l+"GradeRoots (g+2)"
        profile, family, rank = {
            "site (.query g)": ("clock", g, l+"gradeSourceRanks (g+2)"),
            "site (.chart g)": ("laver", g, l+"gradeChartRanks (g+2)"),
            "site (.physical g)": ("laver", "Nat", l+"Physical.gradeRanks g"),
            "site .queries": ("clock", u, l+"unionSourceRanks"),
            "site .charts": ("laver", u, l+"unionChartRanks"),
            "site .clocks": ("laver", "Nat × Nat", l+"Physical.unionRanks"),
            "site (.stage g)": ("collapse", a+"Stage g", a+"stageType (g:=g)"),
            "site (.segment g)": ("collapse", "Nat", a+"prefixRanks g"),
            "site (.padded g)": ("collapse", "Nat",
                f"(fun i => @Ordinal.type Nat ({a}CutLT g i) ({a}cutWO g i))"),
            "site .orders": ("collapse", "Nat", a+"fullRanks"),
            "site .stages": ("collapse", f"(Σ g, {a}Stage g)", f"(fun i => {a}stageType i.2)"),
            "trace g": ("collapse", "Nat", n+"numericStageType g")}[r.target]
        if profile != p:
            raise ValueError("Wrong rank family")
        if r.target.startswith("site ."):
            theory = "OrdinalAnalysisAdapters.StrengthSelection.omegaStock"
            bound = l+"unionCeiling"
        else:
            theory = "(.ofCalculus (OrdinalAnalysisAdapters.Stock.stock (g+2)))"
            bound = "NativeLongAsk.HistoricalQuietGraph.gradeNorm (g+2)"
        return f"""example {r.params} :
    ({r.target}).subject = .component {theory} ∧
    ({r.target}).admitted = ({family}) ∧
    ({r.target}).measurement = ⟨(· ≤ ·), {rank}, {bound}⟩ ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace.startswith("OrdinalAnalysisAdapters.Attainment."):
        ext = "OrdinalAnalysisAdaptersAnalytical436."
        native = {"pa":"OrdinalAnalysisAdaptersPA436.Certificates.presentation",
                  "aca":"OrdinalAnalysisAdaptersACA0436.Certificates.presentation",
                  "atr":ext+"presentation "+ext+"atr", "pi":ext+"presentation "+ext+"pi11",
                  "pra":"({ JudgmentPresentation.ofCalculus OrdinalAnalysisAdaptersPRA436.Certificates.calculus with derives := Aperture.PRA.Object.Certificates.Judgment.derivable })"}
        if p in {"clock", "laver", "collapse"}:
            pres = "JudgmentPresentation.ofCalculus (OrdinalAnalysisAdapters.Stock.stock (g+2))"
        else:
            pres = native[p]
        if r.namespace.endswith(".Static"):
            task = r.target.split(".")[1]
            if task not in {"pra":["discharge"], "pa":["arithmetic"], "aca":["toATR","toPi"],
                            "atr":["readATR"], "pi":["readPi"]}[p]:
                raise ValueError(r)
            compiler = {"discharge":"OrdinalAnalysisAdaptersPRA436.Discharge.compiler",
                        "arithmetic":"ArithmeticTransfer.compiler",
                        "toATR":"Subsystems.Route.acaAtr.compiler", "toPi":"Subsystems.Route.acaPi.compiler",
                        "readATR":"ArithmeticWitnesses.Encoding.System.atr0.codec.decodeProof",
                        "readPi":"ArithmeticWitnesses.Encoding.System.pi11ca.codec.decodeProof"}[task]
            extra = f"({r.target}).presentation = Task.front {compiler}"
        else:
            if p not in {"pa", "pi", "clock", "laver", "collapse"}:
                raise ValueError(r)
            if r.target != {"pa":"heights","pi":"cuts"}.get(p, "orders g"):
                raise ValueError(r)
            ceiling = {"pa":"Positions.Bounded.top .cnf", "pi":"Positions.Bounded.top .union"}.get(
                p, "OrdinalAnalysisAdapters.StockCeiling.top (g+2)")
            extra = f"({r.target}).measurement.ceiling = {ceiling}"
        return f"""example {r.params} :
    ({r.target}).subject = .component ({pres}) ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none ∧
    {extra} := ⟨rfl, rfl, rfl, rfl⟩"""
    if r.namespace.startswith("OrdinalAnalysisAdapters.Replies"):
        if r.namespace.endswith(".Launch"):
            target = {"pa":"epsilon", "aca":"epsilon", "pi":"dispatched p", "bi":"tower",
                      "clock":"physical", "collapse":"accepted g"}[p]
            if r.target != target or r.key != "rootKey":
                raise ValueError(r)
            return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl⟩"""
        graph = "OrdinalAnalysisAdapters436.GraphReplay."
        gate = "OrdinalAnalysisAdapters436.MarkerLaunch."
        check = p == "laver" and r.atom in {"Reduction.LimitReplyLegal", "Reduction.LimitChildRealized"}
        target = gate+"chartTarget" if check else graph+"target"
        run = gate+"chartMachine" if check else graph+"machine"
        order, label = {
            "clock":("OrdinalAnalysisAdapters.GradedClocks.literalHistories", "StockSponsor.Graph.index"),
            "laver":(graph+"chart", graph+"name"),
            "collapse":("FiniteTrace.ClockNative.fixedMarkerOrder g d", "FiniteTrace.ClockNative.mark")}[p]
        s = f"({r.target})"
        return f"""example {r.params} :
    {s}.subject = .benchmark ∧
    {s}.presentation = ⟨{target} g d, {run} g d, {order}, {label} g d, {graph}limit g d⟩ ∧
    {s}.admitted = (({run} g d).valid, ({run} g d).invariant) ∧
    {s}.realization = .host ∧
    {s}.base = none := ⟨rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace == "OrdinalAnalysisAdapters.Operators":
        clock = "FiniteTrace.ClockNative."
        exp = "OrdinalAnalysisAdapters.ExponentTransfer.stage n"
        op = {"aca":exp, "pi":"OrdinalAnalysis.BuchholzTail.uFunctor",
              "collapse":clock+"clockOperator g"}.get(p)
        t = f"({r.target}).presentation"
        if r.atom == "Operator.GroundBasisExpansion" and p in {"pa", "aca"}:
            cnf = "OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF."
            extra = f"{t}.source = {cnf}doubledBasis ∧ {t}.target = {cnf}conventionalBasis"
        elif r.atom.startswith("Operator.Higher") and p == "collapse":
            op = clock+"clockHigherOrbit g"
            action = f"P ({r.target})" if r.target == "orbit g" else t
            admitted = {"orbit g":"Capability.Operator.FiniteSupport", "action g":"OrderFunctor.{0}",
                        "dilators g":"(fun D => Nonempty (Capability.Operator.DilatorSpec D))"}[r.target]
            extra = f"{action} = {op} ∧ ({r.target}).admitted = {admitted}"
        elif r.atom in {"Operator.FunctorEmbedding", "Operator.NaturalFunctorEmbedding"}:
            source = clock+"fixedCutoff g n" if p == "collapse" else "OrderFunctor.idFunctor"
            extra = f"{t}.target.operator = {op} ∧ {t}.source = {source}"
        else:
            node = "OrdinalAnalysisAdapters.ExponentTransfer.stage "+t if r.target == "powers n" else t+".operator"
            extra = f"{node} = {op} ∧ ({r.target}).admitted = RelationalOrder.{{0}}"
        return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none ∧
    {extra} := ⟨rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace.startswith("OrdinalAnalysisAdapters.StrengthSelection."):
        part = r.namespace.rsplit(".",1)[1]
        omega = "OrdinalAnalysisAdapters.StrengthSelection.omegaStock"
        subject = ".benchmark"
        if part == "Markers":
            name = {"pa":"towers","aca":"towers","rca":"powers","wkl":"powers",
                    "atr":"veblen","pi":"union","kp":"fresh 1"}[p]
            if r.target != "site (NotationStages.System."+name+")":
                raise ValueError(r)
        elif part == "SupportBounds" and p in {"clock","laver","collapse"}:
            subject = (".theory " if r.atom == "Strength.LimitTheoryUnion" else ".component ") + omega
        elif part == "Conjunctions" and p in {"clock","laver","collapse"}:
            if r.target != "finite g":
                raise ValueError(r)
            subject = ".component (.ofCalculus (OrdinalAnalysisAdapters.Stock.stock (g+2)))"
        elif part == "Conjunctions" and p in {"rca","wkl","aca","atr","pi","bi"}:
            if r.target != "second":
                raise ValueError(r)
        elif part == "Growth":
            subject = ".component " + {"pa":"OrdinalAnalysisAdaptersPA436.Certificates.presentation",
                                       "bi":"ArithmeticWitnesses.BarInduction.presentation"}[p]
        elif part == "Threshold" and p == "clock":
            subject = ".theory " + (omega if r.target == "limit" else
                "(OrdinalAnalysisAdapters.ControlledReflection.stockPresentation (g+2))")
        else:
            raise ValueError(r)
        return f"""example {r.params} :
    ({r.target}).subject = {subject} ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl⟩"""
    if r.namespace == "OrdinalAnalysisAdapters.Generation.Example":
        ex = {"pa":"epsilon", "aca":"epsilon", "rca":"powers", "wkl":"powers", "atr":"gamma"}[p]
        if r.key != ex+".key" or not r.target.startswith(ex+"."):
            raise ValueError("Wrong grammar")
        if r.target.endswith(".valuations"):
            field = "comparison"
        elif r.target.endswith(".trees"):
            field = "alphabet"
        else:
            field = "grammar"
        return f"""example :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).presentation = {ex}.{field} ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl⟩"""
    if r.namespace == "OrdinalAnalysisAdapters.Descents":
        if p in {"pa", "aca", "rca", "wkl"}:
            b = "none" if p in {"pa", "aca"} else "(some (BeeperPA.Ordinal.Coding.tower 2))"
            f, sub, l, prog = "cnfFamily "+b, "lowerCone "+b+" k", "power "+b, "powerCode "+b
        else:
            f, sub, l, prog = {
                "bi": ("battles", None, "hydra", None),
                "clock": ("board", "opening", "literal", "literalCode"),
                "laver": ("receipts g", "openingChart", "address", "addressCode"),
                "collapse": ("histories g", "openingMarker", "term g d", "markerCode g d")}[p]
        mode = ".host"
        if r.atom.startswith("Reduction.Family"):
            pres, admitted = f"({f}).rules", f"({f}).rules.legal"
        elif r.atom.startswith("Reduction.Restriction"):
            pres, admitted = f"(({sub}).large, ({sub}).small)", f"({sub}).small.legal"
        elif r.atom.startswith("Reduction."):
            pres, admitted = f"({l}).shape", f"{{s // ({l}).valid s}}"
        else:
            pres = f"({prog}).data"
            admitted = "Nat" if r.atom.endswith("RawNumericalDescentLabel") else pres+".system.S"
            mode = (".machine "+pres+".interpreter" if r.atom.endswith("EffectiveDescentLabel")
                    else ".numeric OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.abi")
        return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).presentation = {pres} ∧
    ({r.target}).admitted = {admitted} ∧
    ({r.target}).realization = {mode} ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl, rfl⟩"""
    if r.namespace == "OrdinalAnalysisAdapters.PrimitivePrograms.Selection":
        b = {"pa":".epsilon", "aca":".epsilon", "rca":".omegaOmega", "wkl":".omegaOmega",
             "atr":".gamma", "pi":"(tower q)", "kp":"(.fresh 1)", "clock":".history",
             "laver":".chart", "collapse":".collapse"}[p]
        ns = "OrdinalAnalysisAdapters.PrimitivePrograms."
        abi = "OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.abi"
        mode, pres = ".numeric "+abi, ns+"programs "+b
        if r.atom == "Realization.ComputationDeterministic":
            mode, pres = ".machine "+ns+"machine", ns+"machine"
        elif r.atom == "Realization.NumericalMachineTranslation":
            mode, pres = ".machine "+ns+"machine", f"({abi}, {ns}machine)"
        return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).presentation = {pres} ∧
    ({r.target}).realization = {mode} ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl⟩"""
    if r.namespace.endswith("PrimitivePrograms.Selection.MapProgram"):
        m = {"pa":"power none", "aca":"power none",
             "rca":"power (some (BeeperPA.Ordinal.Coding.tower 2))",
             "wkl":"power (some (BeeperPA.Ordinal.Coding.tower 2))", "atr":"veblen",
             "pi":"buchholz (n+1)", "kp":"buchholz 1", "clock":"reply a",
             "laver":"address", "collapse":"markerMap g d"}[p]
        pres = f"({m}).data"
        mode = ".numeric OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.abi"
        if r.atom in {"Realization.EffectiveEmbedding", "Realization.GraphFunctionRealization"}:
            mode = ".machine "+pres+".interpreter"
        elif r.atom == "Realization.FunctionRealization" and p == "clock":
            pres = "(fun p => Aperture.Bridge.test StockSponsor.Graph.Numeric.answer p.1 p.2)"
        return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).presentation = {pres} ∧
    ({r.target}).realization = {mode} ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl⟩"""
    if r.namespace.endswith("PrimitivePrograms.Selection.Syntax"):
        b = "(some (BeeperPA.Ordinal.Coding.tower 2))"
        if r.atom == "Realization.NumericalCompareMeaning":
            src = {"pa":"treeLess none", "aca":"treeLess none", "rca":"treeLess "+b,
                   "wkl":"treeLess "+b, "kp":"freshLess 1", "pi":"freshLess (n+1)",
                   "clock":"clockLess", "laver":"chartLess", "collapse":"nativeLess"}[p]
        else:
            src = {"pa":"cnf none", "aca":"cnf none", "rca":"cnf "+b, "wkl":"cnf "+b,
                   "atr":"gamma", "kp":"bh", "collapse":"native"}[p]
        return f"""example {r.params} :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).presentation = ({src}).data ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl⟩"""
    if r.namespace.endswith("PrimitivePrograms.Selection.Physical"):
        order, b = {
            "clock":("OrdinalAnalysisAdapters.GradedClocks.literalHistories", ".history"),
            "laver":("OrdinalAnalysisAdapters.LaverTransfer.chart", ".chart"),
            "collapse":("FiniteTrace.ClockNative.Parity.numericOrder", ".collapse")}[p]
        return f"""example :
    ({r.target}).subject = .benchmark ∧
    ({r.target}).presentation = ({order}, OrdinalAnalysisAdapters.PrimitivePrograms.programs {b}) ∧
    ({r.target}).realization = .numeric OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.abi ∧
    ({r.target}).base = none := ⟨rfl, rfl, rfl, rfl⟩"""
    if r.namespace.startswith("OrdinalAnalysis.Justified."):
        family = r.namespace.rsplit(".", 1)[1]
        if family == "Cuts":
            system = {"rca":"powers", "wkl":"powers", "pa":"towers", "atr":"veblen",
                      "pi":"union", "kp":"fresh 1"}[p]
            if r.target != f"site (NotationStages.System.{system})":
                raise ValueError("Wrong system for relative well-foundedness")
            subject = ".benchmark"
        elif family == "History" and p == "pi":
            b = "ParameterFreeReaders.ObjectID.Named.pi11Base"
            base = f"some {b}"
            subject = f".component (.ofCalculus (.ofNamedBase {b}))"
        elif family == "Prefix" and p == "collapse":
            b = "NativeLongAsk.OrderSemantic.AggregateCalibration.stockNamedBase (g + 2)"
            base = f"some ({b})"
            subject = f".component (.ofCalculus (.ofNamedBase ({b})))"
        elif family == "Literal":
            clock = "OrdinalAnalysisAdapters.ControlledReflection."
            presentation = {
                ("clock","Justification.FormulaMeaning"):clock+"stockPresentation (g + 2)",
                ("clock","Justification.LiteralArithmeticDescent"):clock+"NativePRA.presentation",
                ("collapse","Justification.LiteralArithmeticDescent"):"OrdinalAnalysisAdaptersPRA436.presentation",
            }[p, r.atom]
            subject = f".component ({presentation})"
        elif p in {"clock", "laver", "collapse"}:
            subject = ".component (.ofCalculus (OrdinalAnalysisAdapters.Stock.stock (g + 2)))"
            base = "some (OrdinalAnalysisAdapters.StockStages.base (g + 2))"
        elif p == "bi":
            subject = ".component ArithmeticWitnesses.BarInduction.presentation"
        else:
            b = {"pra":"HilbertJustification.praBase", "pa":"HilbertJustification.paBase",
                 "aca":"OrdinalAnalysisAdaptersACA0436.SuccessorWF.base",
                 "atr":"HilbertJustification.analyticalBase OrdinalAnalysisAdaptersAnalytical436.atr",
                 "pi":"HilbertJustification.analyticalBase OrdinalAnalysisAdaptersAnalytical436.pi11"}[p]
            base = f"some ({b})"
            if p == "aca":
                subject = ".component OrdinalAnalysisAdaptersACA0436.Certificates.presentation"
            elif p in {"atr", "pi"}:
                a = "OrdinalAnalysisAdaptersAnalytical436."
                spec = "atr" if p == "atr" else "pi11"
                subject = f".component ({a}presentation {a}{spec})"
            else:
                subject = f".component (.ofCalculus (.ofNamedBase ({b})))"
        return f"""example {r.params} :
    ({r.target}).subject = {subject} ∧
    ({r.target}).realization = .host ∧
    ({r.target}).base = {base} := ⟨rfl, rfl, rfl⟩"""
    if r.namespace in {"OrdinalAnalysisAdapters.Execution", "OrdinalAnalysisAdapters.Execution.Paired",
                       "OrdinalAnalysisAdapters.Execution.Information"}:
        numeric = False
        reply_law = r.atom.split(".")[1] in {
            "ReplyAtWaitingPort", "ReplyOwnership", "ReplyLegality", "ReplyFreshness",
            "ReplyConsumption", "ConsumptionMonotone", "EveryLegalReply"}
        if p not in {"clock", "laver", "collapse"}:
            raise ValueError(r)
        if r.namespace.endswith(".Information"):
            single = r.atom == "Strategy.RestrictedStrategyOptimality"
            target = "singles g i" if single else "batches g i"
            if p == "collapse" or (r.target, r.key) != (target, "gameKey g"):
                raise ValueError(r)
        elif r.namespace.endswith(".Paired"):
            if (r.target, r.key) != ("request g", "pairedKey g"):
                raise ValueError(r)
        else:
            parser = r.atom in {"Reduction.CompilerExactDomain", "Reduction.CompilerOutputSound"}
            port = "replies" if reply_law else "parsing" if parser else "site"
            if (r.target, r.key) != (f"{port} .{p} g", f"key .{p} g"):
                raise ValueError(r)
        subject = (".benchmark" if p == "collapse" and reply_law else
                   ".component (.ofCalculus (OrdinalAnalysisAdapters.Stock.stock (g + 2)))")
    elif r.namespace == "OrdinalAnalysisAdapters.Stages":
        subject = ".benchmark"
        numeric = False
        labels = {"pa":"System.towers", "aca":"System.towers", "rca":"System.powers",
                  "wkl":"System.powers", "atr":"System.veblen", "pi":"System.union",
                  "kp":"System.fresh 1", "clock":(".clock", ".ports", "HistoryStages.history"),
                  "laver":(".marker", "HistoryStages.marker"),
                  "collapse":(".collapse", "PhysicalStages.widths")}
        expected = labels[p]
        if not any(t in r.target for t in ([expected] if isinstance(expected, str) else expected)):
            raise ValueError("Mislabeled notation or stage")
    elif r.namespace == "ArithmeticWitnesses.Selection":
        numeric = False
        a = "OrdinalAnalysisAdaptersAnalytical436."
        c = "OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.presentation"
        pra = "OrdinalAnalysisAdaptersPRA436.Certificates.calculus"
        native = {"pra": "({ JudgmentPresentation.ofCalculus "+pra+
                  " with derives := Aperture.PRA.Object.Certificates.Judgment.derivable })",
                  "pa": "OrdinalAnalysisAdaptersPA436.Certificates.presentation",
                  "rca": c+" false", "wkl": c+" true",
                  "aca": "OrdinalAnalysisAdaptersACA0436.Certificates.presentation",
                  "atr": a+"presentation "+a+"atr", "pi": a+"presentation "+a+"pi11"}[p]
        level = "theory" if r.target.endswith((".source", ".grammar")) else "component"
        subject = f".{level} ({native})"
        if r.atom.startswith("Justification."):
            b = {"pra":"praBase", "pa":"paBase", "rca":"restrictedBase false",
                 "wkl":"restrictedBase true", "aca":"acaBase", "atr":"analyticalBase "+a+"atr",
                 "pi":"analyticalBase "+a+"pi11"}[p]
            label = f"(HilbertJustification.{b})"
            base = "some "+label
            level = "theory" if r.target.endswith(".laws") else "component"
            subject = f".{level} (.ofCalculus (.ofNamedBase {label}))"
    elif r.namespace == "OrdinalAnalysisAdapters.Conventional":
        subject = ".benchmark"
        numeric = r.target.endswith(".programs")
        system = {"pa":"cnf", "aca":"cnf", "rca":"powers", "wkl":"powers",
                  "atr":"veblen", "pi":"union", "kp":"bh"}[p]
        if not r.target.startswith("System." + system + "."):
            raise ValueError("Mislabeled benchmark")
    elif r.namespace == "OrdinalAnalysisAdapters.Conventional.AllRaw" and p == "atr":
        subject = ".benchmark"
    elif p in {"kp", "benchmark"}:
        subject = ".benchmark"
    elif p == "bi" and not numeric:
        level = "theory" if r.target == "site" else "component"
        subject = f".{level} ArithmeticWitnesses.BarInduction.presentation"
    elif p in {"clock", "laver", "collapse"}:
        port = r.target.split()[0]
        level = "theory" if port in {"closed", "grammar", "raw", "trees"} else "component"
        subject = f".{level} (.ofCalculus (OrdinalAnalysisAdapters.Stock.stock (g + 2)))"
        numeric = port in {"raw", "requests", "derivations", "coded", "trees"}
    elif p == "stock":
        subject = ".theory (.ofCalculus (OrdinalAnalysisAdapters.Stock.stock k))"
    elif r.atom == "Justification.BaseProof" and p == "pra":
        base = "some HilbertJustification.praBase"
        subject = ".theory (.ofCalculus (.ofNamedBase HilbertJustification.praBase))"
    elif numeric:
        a = "OrdinalAnalysisAdaptersAnalytical436"
        c = "OrdinalAnalysisAdaptersRCA0WKL0436.Certificates"
        calculus = {"pra": "OrdinalAnalysisAdaptersPRA436.Certificates.calculus",
                    "pa": "OrdinalAnalysisAdaptersPA436.Certificates.calculus",
                    "rca": c+".calculus false", "wkl": c+".calculus true",
                    "aca": "OrdinalAnalysisAdaptersACA0436.Certificates.calculus",
                    "atr": a+".calculus "+a+".atr", "pi": a+".calculus "+a+".pi11",
                    "bi": "ArithmeticWitnesses.BarInduction.calculus"}[p]
        level = "theory" if r.atom.endswith(".ProofEncoderRealization") else "component"
        subject = f".{level} (.ofCalculus ({calculus}))"
    elif p == "pa":
        subject = ".theory OrdinalAnalysisAdaptersPA436.Certificates.presentation"
    else:
        wkl = {"rca":"false","wkl":"true"}[p]
        level = "theory" if r.atom.startswith("Derivation.") else "component"
        subject = f".{level} (OrdinalAnalysisAdaptersRCA0WKL0436.Certificates.presentation {wkl})"
    mode = ".numeric OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.abi" if numeric else ".host"
    return f"""example {r.params if r.atom != "Justification.FormulaMeaning" else ""} :
    ({r.target}).subject = {subject} ∧
    ({r.target}).realization = {mode} ∧
    ({r.target}).base = {base} := ⟨rfl, rfl, rfl⟩"""


def bar_induction():
    ns = "ArithmeticWitnesses.BarInduction"
    for a, c in [
        ("CheckerExact", "Exact"), ("CheckerAccepts", "Accepting"),
        ("CheckerRecognizes", "Recognizing"), ("CheckerHostSound", "Checked"),
        ("DerivationSound", "Sound"), ("HostCompleteness", "Complete"),
        ("SemanticSoundness", "Semantic"), ("FixedModelSoundness", "ModelSound")]:
        yield Request("bi", "Derivation."+a, ns, "site", "key", c,
                      "Full Hilbert calculus, new guards on ordinary L2 trees. "
                      + ("Standard semantics for all number and set assignments."
                         if "Semantic" in a or "Model" in a else "Original Pi11CABI.Derives."))
    for a, c in [("LiteralProof", "Typed"), ("ObjectProof", "Serialized")]:
        yield Request("bi", "Derivation."+a, ns, "instances", "key", c,
                      "All guarded bar-induction instances, "
                      + ("typed certificate." if c == "Typed" else "two-input raw checker."))


def conventional():
    """Host order and serialized PR obligations for shared mathematical benchmarks."""
    ns = "OrdinalAnalysisAdapters.Conventional"
    for ps, system, label in [
        ("pa aca", "cnf", "CNF below ε₀"),
        ("rca wkl", "powers", "CNF below ω^ω"),
        ("atr", "veblen", "Veblen below Γ₀"),
        ("pi", "union", "Buchholz finite-index union"),
        ("kp", "bh", "Bachmann–Howard cut (2,1)")]:
        b = "System." + system
        partner = ("decoded terms" if system in ("union", "bh") else "serialized PR comparisons")
        for part, target, assignments, detail in [
            ("Notation", "orders",
             "OrderIrreflexive=Irrefl OrderTransitive=Trans OrderComparable=Total WellFoundedSpec=Founded",
             "Host strict order on legal names."),
            ("Notation", "orders",
             "OrderIsomorphism=Isomorphic OrderEmbedding=RawMap StrictEmbedding=Embeds CofinalEmbedding=Cofinal HostEmbeddingExists=ExistsMap",
             "Host isomorphism to " + partner + "."),
            ("Notation", "transport",
             "MapInjective=Injective MapCofinal=Unbounded ComparisonPreserved=Preserves ComparisonReflected=Reflects",
             "Forward map to " + partner + " on legal names."),
            ("Realization", "programs", "PairDecoding=Pairs RawArithmeticDecision=DecisionRaw",
             "Published PR interpreter and pair decoder on all raw inputs."),
            ("Realization", "programs",
             "NumericalLegality=Legal PredicateRealization=Recognize NumericalComparison=Compare",
             "Serialized PR legality on encoded names or comparison on legal pairs."),
            ("Notation", "programs", "LegalCheckExact=Check ComparisonCheckExact=Less",
             "Boolean readout of serialized PR tests."),
            ("Realization", "codec", "CodecRoundTrip=RoundTrip CodecCanonical=Canonical",
             "Host decoder for the legal carrier."),
            ("Notation", "limits",
             "FundamentalSequence=Sequence FundamentalBelow=Earlier FundamentalIncreasing=Increasing FundamentalCofinal=Approaches",
             "Host sequences at the published syntactic limit predicate."),
            ("Calibration", "positions", "RankRecursion=Recursion", "Position among all legal names."),
            ("Notation", "positions",
             "NotationOperation=Successor NotationOperationDomain=Domain NotationOperationValue=Meaning",
             "Host partial successor by ordinal enumeration."),
            ("Calibration", "paired",
             "ExactRankMap=Exact PointwiseRankUpper=UpperBound PointwiseRankLower=LowerBound RankEquivalence=Equivalent",
             "Host predecessor positions preserved by passage to " + partner + "."),
            ("Calibration", "interval", "CutExhaustion=Covered",
             "Host positions of all legal names exhaust the interval."),
            ("Calibration", "interval", "CalibratedUpperBound=Below CalibratedStrictMap=Strict",
             "Host positions on legal names. No program attainment implied.")]:
            for assignment in assignments.split():
                atom, contract = assignment.split("=")
                for p in ps.split():
                    yield Request(p, part+"."+atom, ns, b+"."+target, b+".key", b+"."+contract,
                                  label + " benchmark. " + detail)


def stock():
    ns = "OrdinalAnalysisAdapters.Stock.Selection"
    for target, group, cases, detail in [
        ("closed", "Derivation", "CheckerExact=Exact CheckerAccepts=Accepts CheckerRecognizes=Recognizes",
         "Literal Pf checker on closed well-scoped singleton judgments."),
        ("closed", "Derivation", "CheckerHostSound=Checked DerivationSound=Derives HostCompleteness=Completes "
         "LiteralProofExists=ExistsProof SemanticSoundness=Sound SemanticCompleteness=Complete "
         "FixedModelSoundness=Pointwise ImplicitObjectSoundness=ISound ImplicitObjectCompleteness=IComplete",
         "Term-name Henkin diagrams, all closed singleton judgments."),
        ("closed", "Derivation", "HostReification=Choose",
         "Classical choice from validity in all term-name Henkin diagrams. No program."),
        ("trees", "Realization", "ProofEncoderRealization=Encode",
         "PR recoding from premise lists. The host parser uses the target codec and canonicality."),
        ("grammar", "Realization", "ProofCodec=Proofs CodecRoundTrip=RoundTrip CodecCanonical=Canonical",
         "Stock proof grammar including invalid inferences. Host parser."),
        ("grammar", "Realization", "FormulaCodec=Formulas JudgmentCodec=Judgments",
         "Host decoder for canonical closed sentences within the sort ceiling."),
        ("raw", "Realization", "RawProofCheck=Test", "PR checker on all raw proof and judgment code pairs."),
        ("raw", "Realization", "ProofDecoderRealization=Parse", "PR parser on every raw proof code."),
        ("schema", "Derivation", "UniformProofFamily=Uniform ProofFamily=Proved LiteralProof=Literal "
         "ObjectProof=Object LiteralObjectDerivation=Derivable", "All admitted comprehension instances."),
        ("requests", "Realization", "NumericProofFamily=Generate",
         "PR generation of comprehension proofs from a body and sort level. Invalid requests return zero."),
        ("derivations", "Realization", "NumericReification=Reify",
         "Same PR generator on comprehension data indexed by the actual judgment."),
        ("deduction", "Derivation", "ClosedFormulaMeaning=ClosedMeaning ClosedTranslation=Translates "
         "FormulaSemanticPreservation=FormulaForward FormulaSemanticReflection=FormulaBackward",
         "Single-assumption syntax, ⊤ ⊢ A to ⊢ ⊤ → A. Term-name diagrams."),
        ("deduction", "Derivation", "SyntacticProofTranslation=Translate SyntacticPreservation=Preserves "
         "SyntacticReflection=Reflects FragmentConservation=Conserves ProofTransformation=Cut "
         "DerivationReification=Rebuild MaterializationSound=FromProof MaterializationComplete=ToProof "
         "ProofExistence=Materialize JudgmentSemanticPreservation=JudgmentForward JudgmentSemanticReflection=JudgmentBackward",
         "A ⊢ B and ⊢ A → B on scoped sentences. Reverse proof transformation uses cut."),
        ("coded", "Realization", "NumericProofTranslation=Discharge",
         "PR implication introduction on all encoded proof and assumption-conclusion pairs.")]:
        for case in cases.split():
            atom, c = case.split("=")
            contract = c if c in {"Proofs", "Formulas", "Judgments"} else c+" g"
            for p in ("clock", "laver", "collapse"):
                yield Request(p, group+"."+atom, ns, target+" g", "key g", contract,
                              "Shared Stock source k = g + 2. " + detail, "(g : Nat)")


def hilbert_bases():
    ns = "ArithmeticWitnesses.Selection"
    a = "OrdinalAnalysisAdaptersAnalytical436."
    for p, src, part, b in [
            ("pra", "pra", "praPart", "primitiveBase"),
            ("pa", "pa", "paPart", "firstBase"),
            ("rca", "(small false)", "smallPart false", "(smallBase false)"),
            ("wkl", "(small true)", "smallPart true", "(smallBase true)"),
            ("aca", "comprehension", "comprehensionPart", "arithmeticBase"),
            ("atr", "(extension "+a+"atr)", "extensionPart "+a+"atr", "(strongBase "+a+"atr)"),
            ("pi", "(extension "+a+"pi11)", "extensionPart "+a+"pi11", "(strongBase "+a+"pi11)")]:
        scope = ("PRA consequence in all models." if p == "pra" else
                 "True numeral inequalities." if p in ("rca", "wkl") else
                 "Closed well-scoped positive PA truths, via the PA inclusion where applicable.")
        yield Request(p, "Derivation.ImplicitObjectCompleteness", ns, part,
                      src+".key", "Converse "+src, scope)
        model = ("Standard numbers" if p in ("pra", "pa") else "Supplied coded ω-model")
        for atom, port, case in [
                ("ObjectCheckerSound", "laws", "Accepted"), ("ImplicationSemantics", "laws", "Arrow"),
                ("BaseImplication", "terms", "Implication"), ("BaseProof", "terms", "Proof")]:
            if atom == "BaseProof" and p == "pra":
                continue
            detail = (model+" valuations, empty context." if port == "laws" else
                      "Literal successor injectivity, all terms, empty context.")
            yield Request(p, "Justification."+atom, ns, b+"."+port, b+".key",
                          "ClosedBase."+case, "This theory's own checker as object base. "+detail)


def hilbert():
    ns = "ArithmeticWitnesses.Selection"
    a = "OrdinalAnalysisAdaptersAnalytical436."
    for p, s in [("pra", "pra"), ("pa", "pa"), ("rca", "(small false)"), ("wkl", "(small true)"),
                 ("aca", "comprehension"), ("atr", "(extension "+a+"atr)"), ("pi", "(extension "+a+"pi11)")]:
        family = {"pra": "Projection from any finite list of assumptions, discharged into implications.",
                  "pa": "Equality reflexivity for every PA term."}.get(
                      p, "Every guarded Δ₁ comprehension instance, including the equivalence premise.")
        model = {"pra": "Standard natural numbers. The context implies the conclusion.",
                 "pa": "All valuations in standard arithmetic."}.get(
                     p, "All supplied coded ω-model valuations satisfying the published system guards.")
        for port, group, cases, desc in [
            ("source", "Derivation", "CheckerExact=Exact CheckerAccepts=Accept CheckerRecognizes=Recognize",
             "Original typed proof checker on all proof and judgment pairs."),
            ("source", "Derivation", "CheckerHostSound=Checked DerivationSound=Sound HostCompleteness=Complete "
             "MaterializationSound=ToHost MaterializationComplete=ToProof LiteralProofExists=ExistsProof",
             "Typed proofs against the original inductive derivability relation."),
            ("source", "Derivation", "HostReification=Chosen",
             "Classical choice from inductive derivability. No numerical selection."),
            ("source", "Derivation", "FixedModelSoundness=Pointwise ClosedFormulaMeaning=Meaning "
             "SemanticSoundness=Valid ImplicitObjectSoundness=Interpreted", model),
            ("grammar", "Realization", "ProofCodec=Proofs FormulaCodec=Formulas JudgmentCodec=Judgments "
             "CodecRoundTrip=RoundTrip CodecCanonical=Canonical",
             "Published host codecs. All well-formed proof trees, including invalid inferences."),
            ("supplied", "Derivation", "DerivationReification=Rebuild",
             "Recover the exact supplied proof from its accepted code and typed judgment."),
            ("schema", "Derivation", "UniformProofFamily=Uniform ProofFamily=Proved LiteralProof=Literal "
             "ObjectProof=Serialized LiteralObjectDerivation=Native", family),
            ("costs", "Resource", "LeastWitnessCost=Least FeasibleCostEquivalence=Spectrum",
             "Binary length of accepted proof codes for a fixed judgment. Host minimum via choice."),
            ("code", "Derivation", "ClosedTranslation=Closed SyntacticProofTranslation=Translate "
             "SyntacticPreservation=Preserves SyntacticReflection=Reflects FragmentConservation=Conserves "
             "ProofTransformation=Transform ProofExistence=ExistsCode",
             "Serialization into the same theory's raw checker. Formulas map to closed judgment codes."),
            ("code", "Derivation", "JudgmentSemanticPreservation=JudgmentForward "
             "JudgmentSemanticReflection=JudgmentBackward FormulaSemanticPreservation=FormulaForward "
             "FormulaSemanticReflection=FormulaBackward", "Serialization to judgment codes. " + model)]:
            for assignment in cases.split():
                atom, contract = assignment.split("=")
                if p in ("rca", "wkl") and atom in ("SemanticSoundness", "ImplicitObjectSoundness"):
                    continue  # Already selected for the full set semantics.
                if p != "pra" and atom in ("CodecRoundTrip", "CodecCanonical"):
                    continue  # A notation codec is already selected in these profiles.
                name = "Source."+contract if port == "grammar" else s+"."+contract
                yield Request(p, group+"."+atom, ns, s+"."+port, s+".key", name, desc)


def justifications():
    def query(profile, atom, group, target, contract, desc, params=""):
        key = {"Cuts":"Justified.Cuts.key", "Equality":"Justified.Equality.barKey" if profile == "bi" else None}.get(group)
        if group == "Literal":
            key = f"label ({target})"
        key = key or f"Justified.key ({target}).presentation"
        return Request(profile, "Justification." + atom, "OrdinalAnalysis.Justified." + group,
                       target, key, contract, desc, params)

    for p, system in (("rca","powers"), ("wkl","powers"), ("pa","towers"),
                      ("atr","veblen"), ("pi","union"), ("kp","fresh 1")):
        yield query(p, "RelativeWellFoundedness", "Cuts", f"site (NotationStages.System.{system})",
                    "Relative", f"Host implication from WF of each strict initial cut, {system}.")
    for p in ("clock", "laver", "collapse"):
        for atom, family, law, detail in [
            ("ObjectCheckerSound","diagrams","Checked","closed checker at every Henkin diagram"),
            ("ImplicationSemantics","diagrams","Arrow","implication at every Henkin diagram"),
            ("BaseProof","schema","Comprehension","every closed comprehension instance"),
            ("BaseImplication","pairs","Project","left projection of conjunction"),
            ("ObjectRelativeWF","orders","Explicit","chosen WO implication proof for adjoining a top"),
            ("ImplicitRelativeWF","orders","Implicit","derivability of the WO implication"),
            ("RelativeWellFoundedness","orders","Host","host WF transfer by standard soundness"),
            ("FormulaMeaning","pairs","Conj","conjunction truth at every Henkin diagram"),
            ("ObjectWF","words","Word","chosen proof of the shortlex WO sentence")]:
            if ((atom == "FormulaMeaning" and p != "laver") or
                    (atom == "ObjectWF" and p == "collapse")):
                continue
            yield query(p, atom, "Stock", family + " g", law if law == "Host" else law + " g",
                        "Stock g+2, " + detail + ".", "(g : Nat)")
    for atom, family, site, law, desc in [
        ("ObjectRelativeWF","Second","orders","Explicit","chosen proof for adjoining a top"),
        ("ImplicitRelativeWF","Second","orders","Implicit","derivable WO implication for a top"),
        ("RelativeWellFoundedness","Second","orders","Host","host WF transfer for a top"),
        ("ObjectWF","Width","widths","FixedWidth","arrow histories at each external width"),
        ("FormulaMeaning","Width","widths","Meaning","standard meaning of the arrow WO formula"),
        ("ObjectOperatorPreservation","Exponent","inputs","Preserve","uniform exponentiation WO sentence")]:
        yield query("aca", atom, family, site, law, "ACA₀, " + desc + ".")
    for p, spec in (("atr","atr"), ("pi","pi11")):
        t = " OrdinalAnalysisAdaptersAnalytical436." + spec
        for atom, family, law, desc in [
            ("ObjectRelativeWF","Second","Strong","chosen proof for adjoining a top"),
            ("ImplicitRelativeWF","Second","Derived","derivable WO implication for a top"),
            ("ObjectOperatorPreservation","Exponent","Strong","uniform exponentiation WO sentence"),
            ("ObjectWF","Width","Strong","arrow histories at each external width"),
            ("FormulaMeaning","Second","Meaning","standard meaning of the WO implication")]:
            if p == "pi" and (family == "Width" or law == "Meaning"):
                continue
            yield query(p, atom, family, "extended" + t, law if law == "Meaning" else law + t,
                        "Hilbert " + spec + ", " + desc + ".")
    for p, site, law, desc in [
        ("pa","first","First","PA equality at every number valuation."),
        ("pra","primitive","Primitive","PRA equality for all valuations and operation structures."),
        ("bi","bar","Universal","BI term equality at universal full-model truth.")]:
        yield query(p, "FormulaMeaning", "Equality", site, law, desc)
    yield query("pi", "FormulaMeaning", "History", "allTerms", "Meaning",
                "Full truth for the original padded history order at any term and PR dispatch.")
    yield query("pi", "ObjectWF", "History", "closedTerms", "Certified",
                "Original Π¹₁-CA₀ certificate by choice, closed typed terms only.")
    for atom, law in (("FormulaMeaning","Meaning"), ("ObjectWF","Certified")):
        yield query("collapse", atom, "Prefix", "prefixes g", law + " g",
                    "Aggregate order, each prefix cut n, Stock g+2 and padded PR comparator.",
                    "(g : Nat)")
    yield query("clock", "FormulaMeaning", "Literal", "matrices g", "Meaning",
                "Standard truth of Stock Π₂ sentences for all binary PR matrices.", "(g : Nat)")
    yield query("clock", "LiteralArithmeticDescent", "Literal", "grades", "Clock",
                "Plain PRA at empty context, grade checker, raw local marks and bare comparator.")
    yield query("collapse", "LiteralArithmeticDescent", "Literal", "programs", "Collapse",
                "PRA sequents, every unary PR parameter, raw collapse marks and strict comparator.")


def executions():
    ns = "OrdinalAnalysisAdapters.Execution"
    param = "(g : Nat)"
    op = "OrdinalAnalysis.Capability.Reduction."
    machine = """CompiledTyping CompiledEntry InitialInvariant InitialValidity
                 RuntimeCorrespondence StepSimulationForward StepSimulationComplete RuntimeProgress"""
    replies = """ReplyAtWaitingPort ReplyOwnership ReplyLegality ReplyFreshness
                 ReplyConsumption ConsumptionMonotone EveryLegalReply"""
    for p, desc in [
            ("clock", "Stock WO request and proof, graded raw reader."),
            ("laver", "Stock WO request and proof, selected native reduction."),
            ("collapse", "Stock singleton sequent with proof, lazy CPS runtime modulo CRel.")]:
        suffix = f" .{p} g"
        key = "key" + suffix
        label = desc + " Source ceiling g+2. Tagged runtime laws hold across ceilings."
        for a, c in [(a, "run "+op+a) for a in machine.split()] + [
                ("InvariantPreservation", "run Preserved"),
                ("ValidityPreservation", "run Valid"),
                ("SourceAdmissionPreserved", "Mapped"),
                ("SourceAdmissionReflected", "Reflected"),
                ("SourceInferenceCommutes", "Commutes"),
                ("FragmentPreservingCompilation", "Bounded")]:
            yield Request(p, "Reduction."+a, ns, "site"+suffix, key, c, label, param)
        if p == "laver":
            yield Request(p, "Reduction.RootedAccessibility", ns, "site"+suffix, key,
                          "Accessible", "All admitted native launches, arbitrary update labels.", param)
        for a in replies.split():
            desc_reply = ("Benchmark on all closed typed lazy jobs, including draw. "
                          "No Stock reachability claim." if p == "collapse" else label)
            yield Request(p, "Reduction."+a, ns, "replies"+suffix, key,
                          "reply "+op+a, desc_reply, param)
        for a, c in [("CompilerExactDomain", "Domain"), ("CompilerOutputSound", "Sound")]:
            parse = ("Dependent front end before CPS erasure." if p == "collapse" else
                     "Front end emits the corresponding typed image.")
            yield Request(p, "Reduction."+a, ns, "parsing"+suffix, key, c, desc+" "+parse, param)
        for a, c in [("ContradictionAdmission", "Accepted"), ("DriverInitialization", "Initialize"),
                     ("SourceJudgmentInjective", "Injective"), ("SourceContradictionPreserved", "Preserves")]:
            yield Request(p, "Reduction."+a, ns+".Paired", "request g", "pairedKey g", c+" g",
                          "Paired Stock driver, all sequents at g+2. Contradiction is the false singleton.",
                          param)
    for p in ("clock", "laver"):
        for a, c in [("AllCorrectStrategyTreesWF", "WF"), ("ExactStrategyRankRecursion", "Exact"),
                     ("StrategyRanks", "Ranked"), ("StrategyOptimality", "Best"),
                     ("RestrictedStrategyOptimality", "One"), ("StrategyLowerBound", "Lower"),
                     ("StrategyAnswersCorrectly", "Answers"), ("StrategyTerminates", "Stops")]:
            model, minimum = (("singles", "Singleton requests, minimum ω + (α/ω − 1).")
                              if c == "One" else ("batches", "Finite batches, minimum 1 + α/ω."))
            yield Request(p, "Strategy."+a, ns+".Information", model+" g i", "gameKey g", c+" g i",
                          "Failed-edge game for binary strict linear Stock input of type α. "
                          "Query tree rank. "+minimum, param+" (i : Aperture.Levels.Present (g+2))")


def programs():
    ns = "OrdinalAnalysisAdapters.PrimitivePrograms.Selection"
    for profiles, b, name in [
        ("pa aca", ".epsilon", "Full ε₀ CNF"),
        ("rca wkl", ".omegaOmega", "CNF below ω^ω"),
        ("atr", ".gamma", "Veblen below Γ₀"),
        ("pi", "(tower q)", "Buchholz union or any fresh cut of positive index"),
        ("kp", "(.fresh 1)", "Bachmann–Howard cut (2,1)"),
        ("clock", ".history", "Rootless graph histories"),
        ("laver", ".chart", "Laver chart at interface zero, including padded comparison"),
        ("collapse", ".collapse", "Clock-native numericOrder")]:
        for p in profiles.split():
            for a, c, detail in [
                ("AritySpec", "Unary", "Both indices have arity one in this unary interface."),
                ("PrimitivePredicate", "Truth", "Truth value one on all raw inputs satisfying the predicate and only those."),
                ("PrimitiveFunction", "Bit", "The exact indicator on all raw inputs.")]:
                yield Request(p, "Realization."+a, ns, "port "+b, "key", c,
                              name + ". Serialized PR legality and packed comparison. " + detail,
                              "(q : Option Nat)" if p == "pi" else "")
            yield Request(p, "Realization.ComputationDeterministic", ns, "backend", "key", "Determinate",
                          "Shared Mathlib Nat.Partrec.Code evaluator. Unique output whenever defined.")
            yield Request(p, "Realization.NumericalMachineTranslation", ns, "compiler", "key", "Translate",
                          "Shared PR compiler to Mathlib Nat.Partrec.Code. Halts with the specified output "
                          "on every checked unary program and every input.")

    ns += " OrdinalAnalysisAdapters.PrimitivePrograms.Selection.MapProgram"
    for profiles, m, params, name in [
        ("pa aca", "power none", "", "CNF α ↦ ω^α below ε₀"),
        ("rca wkl", "power (some (BeeperPA.Ordinal.Coding.tower 2))", "",
         "CNF α ↦ ω^α from below ω^ω into ε₀"),
        ("atr", "veblen", "", "Veblen gammaStage on natural indices"),
        ("pi", "buchholz (n+1)", "(n : Nat)", "Buchholz tower at every positive fresh index"),
        ("kp", "buchholz 1", "", "Buchholz tower at fresh index one"),
        ("laver", "address", "", "Laver chart address on legal rootless histories"),
        ("collapse", "markerMap g d", "(g d : Nat)", "Marker on accepted KB histories of grade g and width d"),
        ("clock", "reply a", "(a : Port)", "Reply at a fixed reached physical query into the padded literal order")]:
        for t, cases, detail in [
            ("onNames", "NumericalEmbedding=Embed TypedNumericalRealization=TypedMap FunctionRealization=Compute",
             "Serialized PR on encoded source elements."),
            ("onCodes", "RawNumericalEmbedding=RawEmbed RawFunctionRealization=RawMap",
             "All raw inputs. Zero on rejection, successor on success."),
            ("onGraph", "EffectiveEmbedding=Effective GraphFunctionRealization=Graph",
             "Graph of the serialized PR interpreter.")]:
            for case in cases.split():
                a, c = case.split("=")
                for p in profiles.split():
                    if p == "clock" and a == "FunctionRealization":
                        yield Request(p, "Realization."+a, ns, "answers", "mapKey", "Answer",
                                      "Numeric.answer on all pairs of literal code and reply, with PR pairing.")
                    else:
                        law = ("All natural inputs decode. The result is tagged by successor."
                               if t == "onCodes" and p in {"clock", "atr", "pi", "kp"} else detail)
                        yield Request(p, "Realization."+a, ns, f"({m}).{t}", "mapKey", c, name+". "+law, params)

    ns = "OrdinalAnalysisAdapters.PrimitivePrograms.Selection.Syntax"
    bound = "(some (BeeperPA.Ordinal.Coding.tower 2))"
    for ps, src, raw, label in [
        ("pa aca", "cnf none", "treeLess none", "Full ε₀ CNF"),
        ("rca wkl", "cnf "+bound, "treeLess "+bound, "CNF below ω^ω"),
        ("atr", "gamma", None, "Veblen below Γ₀"),
        ("kp", "bh", "freshLess 1", "Bachmann–Howard cut (2,1)"),
        ("pi", None, "freshLess (n+1)", "Buchholz cuts at every positive fresh index"),
        ("collapse", "native", "nativeLess", "Clock-native numericOrder"),
        ("laver", None, "chartLess", "Laver chart at interface zero, padded comparison"),
        ("clock", None, "clockLess", "Literal clock order with padded invalid prefix")]:
        for p in ps.split():
            if src:
                yield Request(p, "Realization.TypedLegalityProgram", ns, f"unaryTest ({src})",
                              "typedKey", "Legal", label+". Host PR.eval on typed PR 1, all raw names.")
                yield Request(p, "Realization.TypedComparisonProgram", ns, f"binaryTest ({src})",
                              "typedKey", "Compare", label+". Host PR.eval on typed PR 2, legal pairs.")
            if raw:
                yield Request(p, "Realization.NumericalCompareMeaning", ns, f"pairs ({raw})",
                              "boolKey", "Meaning", label+". Host Boolean comparison on all raw pairs.",
                              "(n : Nat)" if p == "pi" else "")

    ns = "OrdinalAnalysisAdapters.PrimitivePrograms.Selection.Physical"
    for p, system, label in [
        ("clock", "history", "Legal rootless physical histories"),
        ("laver", "marker", "Laver chart at interface zero"),
        ("collapse", "native", "Clock-native numericOrder")]:
        for atom, target, c, detail in [
            ("NumericalLegality", "names", "Legal", "Published PR legality on all natural codes."),
            ("NumericalComparison", "legalPairs", "Compare", "Published PR comparison on legal pairs."),
            ("PredicateRealization", "names", "Recognize", "PR legality predicate on all natural codes."),
            ("PairDecoding", "packed", "Decode", "Shared PR input pairing and canonical decoder.")]:
            yield Request(p, "Realization."+atom, ns, target+" ."+system, "checkKey", c, label+". "+detail)


def stages():
    """Host positions, stage norms, Boolean tests and notation transport."""
    ns = "OrdinalAnalysisAdapters.Stages"
    for ps, system, label in [
        ("pa aca", "towers", "CNF towers below ε₀"),
        ("rca wkl", "powers", "Finite powers below ω^ω"),
        ("atr", "veblen", "Veblen stages below Γ₀"),
        ("pi", "union", "Fresh markers in the finite-index Buchholz union"),
        ("kp", "fresh 1", "Approximants to the Buchholz marker (2,1)")]:
        for p in ps.split():
            m = "(NotationStages.System." + system + ")"
            for atom, contract in [("Notation.InitialSegmentExhaustion","Cuts"),
                                   ("Calibration.StrictNormGrowth","Growth")]:
                yield Request(p, atom, ns, "ClassicalStages.stages "+m, "ClassicalStages.key",
                              "ClassicalStages."+contract+" "+m,
                              label+". Strict initial cuts and positions of their endpoints.")

    for p, case, desc in [
        ("clock", "clock", "Legal nonempty literal histories"),
        ("laver", "marker", "Diagonal zero-receipt image of legal nonempty histories"),
        ("collapse", "collapse g d", "Fixed clock-native marker image at grade g and width d")]:
        args = "(g d : Nat)" if p == "collapse" else ""

        def group(b, field, key, spec, detail, params=args, kind="Notation"):
            for assignment in spec.split():
                atom, contract = assignment.split("=")
                yield Request(p, kind+"."+atom, ns, b+"."+field, key, b+"."+contract, detail, params)

        b = "(Site."+case+")"
        key = b+".key"
        if p != "laver":
            yield from group(b,"names",key,
                "OrderIrreflexive=Irrefl OrderTransitive=Trans OrderComparable=Total WellFoundedSpec=Founded",
                desc+". Strict well order on legal names.")
            yield from group(b+".selected","positions",key,"RankRecursion=Recursion",
                             desc+". Host positions among legal predecessors.",kind="Calibration")
        yield from group(b+".selected","positions",key,
            "NotationOperation=Successor NotationOperationDomain=Domain NotationOperationValue=Meaning",
            desc+". Partial successor by host ordinal enumeration.")
        rank = "RankEquivalence=Equivalent"
        if p != "laver":
            rank += " ExactRankMap=Exact PointwiseRankUpper=UpperBound PointwiseRankLower=LowerBound"
        src = {"clock":"physical words","laver":"literal histories","collapse":"fixed histories"}[p]
        yield from group(b+".selected","paired",key,rank,
                         desc+". Predecessor positions via the isomorphism from "+src+".",kind="Calibration")
        yield from group(b+".selected","interval",key,
            "CalibratedUpperBound=Below CalibratedStrictMap=Strict",
            desc+". Host positions for every attainment predicate. No program attainment implied.",kind="Calibration")
        if p == "collapse":
            yield Request(p,"Calibration.StrictNormGrowth",ns,"PhysicalStages.widths g",
                          "PhysicalStages.widthKey","PhysicalStages.Increasing",
                          "Order types of width cutoffs at grade g on the empty input order. "
                          "Ceiling defined as their supremum.","(g : Nat)")
        else:
            prefix = "PhysicalStages."
            N = ("OrdinalAnalysisAdapters436.VerifiedClocks.historyNotation"
                 if p == "clock" else "Positions.diagonal")
            e = "HistoryStages." + ("history" if p == "clock" else "marker")
            for atom, contract in [("Notation.InitialSegmentExhaustion","Cuts"),
                                   ("Calibration.StrictNormGrowth","Growth")]:
                yield Request(p,atom,ns,prefix+"stages "+e,prefix+"key",prefix+contract+" "+N,
                              desc+". Inclusive leading-digit cuts through n. "
                              "Rank is the successor of the singleton's position.")
        if p != "laver":
            c = "(ComparisonAt."+case+")"
            emb = "OrderIsomorphism=Isomorphic OrderEmbedding=RawMap CofinalEmbedding=Cofinal HostEmbeddingExists=ExistsMap"
            if p == "clock":
                emb += " StrictEmbedding=Embeds"
            detail = desc+". Isomorphism from "+src+" on legal names."
            yield from group(c,"orders","ComparisonAt.key",emb,detail)
            yield from group(c,"map","ComparisonAt.key",
                "MapInjective=Injective MapCofinal=Unbounded ComparisonPreserved=Preserves ComparisonReflected=Reflects",detail)

        interface = "(M : Aperture.MarkerAddress.Interface) (q : Nat)"
        chart = "marker M q" if p == "laver" else p
        testdesc = {"clock":desc, "laver":"Full marker order for every interface and state",
                    "collapse":"Clock-native raw numerical terms across grades"}[p]
        yield from group("(Test."+chart+")","tests","Test.key",
            "LegalCheckExact=Legal ComparisonCheckExact=Compare",
            testdesc+". Boolean legality on all inputs and comparison on legal pairs.",
            interface if p == "laver" else "")
        limits = ("FundamentalSequence=Sequence FundamentalBelow=Earlier "
                  "FundamentalIncreasing=Increasing FundamentalCofinal=Approaches")
        limit = chart if p == "laver" else case
        yield from group("(LimitsAt."+limit+")","limits","LimitsAt.key",limits,
            (testdesc if p == "laver" else desc)+". Host choice at all nonzero limits.",
            interface if p == "laver" else args)
        if p == "clock":
            yield from group("(LimitsAt.ports)","limits","LimitsAt.key",limits,
                "Padded literal order at reached physical query ports. Actual PR reply children.")


def descents():
    ns = "OrdinalAnalysisAdapters.Descents"
    cuts = [("pa aca", "none", "ε₀"), ("rca wkl", "(some (BeeperPA.Ordinal.Coding.tower 2))", "ω^ω")]
    for profiles, family, params, desc in [
            *((ps, "cnfFamily "+b, "", "CNF below "+u+", Buchholz–Wainer Step k, index chosen independently per move.")
              for ps, b, u in cuts),
            ("bi", "battles", "", "Single hydra battle from each tower, initial tag zero. T₀ terms with even tags."),
            ("clock", "board", "", "Grade-zero closed-opening board at every interface depth and width."),
            ("laver", "receipts g", "(g : Nat)", "Physical graph chart after grade and width selection. All accepted receipts."),
            ("collapse", "histories g", "(g : Nat)", "Clock-native histories at each grade and width. All accepted digit extensions.")]:
        for p in profiles.split():
            for a, c in [("FamilyRootLegal", "Roots"), ("FamilyMoveClosed", "Closed"), ("FamilyAllStatesWF", "Every")]:
                yield Request(p, "Reduction."+a, ns, f"({family}).site", "key", "Family."+c, desc, params)
    for profiles, restriction, params, desc in [
            *((ps, "lowerCone "+b+" k", "(k : Nat)", "CNF below "+u+", restriction to the root’s lower cone and fixed step index k.")
              for ps, b, u in cuts),
            ("clock", "opening", "", "Grade-zero raw clock restricted by the closed-opening board."),
            ("laver", "openingChart", "", "Grade-zero receipt chart restricted to zero receipts and board-legal suffixes."),
            ("collapse", "openingMarker", "", "Fixed marker image at grade zero restricted by the closed-opening board.")]:
        for p in profiles.split():
            for a, c in [("SameRoot", "Same"), ("LegalSubset", "Subset"), ("StepSubset", "Moves")]:
                yield Request(p, "Reduction.Restriction"+a, ns, f"({restriction}).site", "key", "Restriction."+c, desc, params)
    for profiles, label, params, desc in [
            *((ps, "power "+b, "", "CNF below "+u+", α ↦ ω^α into ε₀ on Buchholz–Wainer steps.")
              for ps, b, u in cuts),
            ("bi", "hydra", "", "Even-tagged T₀ hydra positions. Each successful step projects to a single T₀ edge."),
            ("clock", "literal", "", "One-digit extension between valid nonempty union histories. Literal code."),
            ("laver", "address", "", "One-digit extension between valid nonempty union histories. Diagonal address in chart zero."),
            ("collapse", "term g d", "(g d : Nat)", "One accepted digit at grade g and width d. Actual clock-native marker term.")]:
        for p in profiles.split():
            for a, c in [("HostDescentLabelExists", "ExistsLabel"), ("DescentSpec", "Spec"),
                         ("DescentLegal", "Legal"), ("DescentStrict", "Strict")]:
                yield Request(p, "Reduction."+a, ns, f"({label}).site", "key", "Label."+c, desc, params)
    for profiles, program, params, desc in [
            *((ps, "powerCode "+b, "", "CNF α ↦ ω^α on all normal names. Step domain below "+u+".")
              for ps, b, u in cuts),
            ("clock", "literalCode", "", "Predecessor of packed word, all words. Strict on valid nonempty extensions."),
            ("laver", "addressCode", "", "Diagonal chart address on valid rootless clock histories."),
            ("collapse", "markerCode g d", "(g d : Nat)", "Numeric marker of accepted histories, grade g and width d.")]:
        for p in profiles.split():
            for a, mode, c, detail in [
                    ("Numerical", "onStates", "Typed", "Serialized PR on encoded states."),
                    ("RawNumerical", "onCodes", "Raw", "All naturals. Tagged output, failure on decoding failure."),
                    ("Effective", "onGraph", "Graph", "Graph of the serialized PR interpreter.")]:
                law = ("Every natural decodes. Tagged successor output."
                       if p == "clock" and a == "RawNumerical" else detail)
                yield Request(p, "Realization."+a+"DescentLabel", ns, f"({program}).{mode}", "key", c, desc+" "+law, params)


def generations():
    ns = "OrdinalAnalysisAdapters.Generation.Example"
    for profiles, example, label, generators, comparison, indexed in [
            ("pa aca", "epsilon", "CNF below ε₀", "zero, addition and ω-power",
             "ω + n < ω² for every finite n.",
             "Zero and ω^a+b with ω^a+b < ω^(a+1) and below ε₀."),
            ("rca wkl", "powers", "CNF below ω^ω", "zero, addition and ω-power at finite exponents",
             "ω + n < ω² < ω^ω for every finite n.",
             "Zero and ω^a+b with ω^a+b < ω^(a+1) and below ω^ω."),
            ("atr", "gamma", "Veblen below Γ₀", "zero, addition and binary Veblen",
             "φₓ(y) < φₓ(y+1) for every pair of normal names.",
             "Zero and φₐ(b)+t on raw trees. Equal values can have distinct names.")]:
        for atom, site, contract, detail in [
                ("Notation.IntrinsicOperatorGeneration", "closedTerms", "Normalize",
                 "Closed expressions built from "+generators+". Normalization exactly on the readout domain."),
                ("Notation.FirstOrderOrdinalSemantics", "tuples", "Semantics",
                 "Ground readout on all input tuples for "+generators+"."),
                ("Calibration.FirstOrderLeastClosure", "cuts", "LeastBoundary",
                 "Least strict boundary closed under "+generators+"."),
                ("Notation.SymbolicComparison", "valuations", example+".Symbolic", comparison),
                ("Notation.IndexedOrdinalGeneration", "trees", "Indexed", indexed)]:
            for p in profiles.split():
                yield Request(p, atom, ns, example+"."+site, example+".key", contract,
                              "Host "+label+". "+detail)


def strengths():
    def at(p, atom, ns, target, contract, detail, params=""):
        return Request(p, "Strength."+atom, "OrdinalAnalysisAdapters.StrengthSelection."+ns,
                       target, "key", contract, detail, params)
    shared = ("clock","laver","collapse")
    for a,c in [("StageFeasibility","ExistsAt"),("StageCoherence","Compatible")]:
        for ps,m,label in [("pa aca","towers","ε₀ finite towers"),("rca wkl","powers","ω^ω finite powers"),
                           ("atr","veblen","Γ₀ gammaStage"),("pi","union","countable freshMarker"),
                           ("kp","fresh 1","BH fresh cut at 1")]:
            statement = ("Strictly increasing next markers bound each prefix." if c == "Compatible" else
                         "Each marker prefix has a legal strict upper bound.")
            for p in ps.split():
                yield at(p,a,"Markers","site (NotationStages.System."+m+")",c,label+". "+statement)
        for p in shared:
            choice = ("Online maximum of support requirements" if c == "Compatible" else "Some grade at each stage")
            yield at(p,a,"SupportBounds","streams",c,choice+" reproduces inferOmega on each prefix of any Stock proof stream, including rejection.")
    for p in shared:
        yield at(p,"LimitTheoryUnion","SupportBounds","theories","Union",
                 "Stock derivability of arbitrary sequents at Zω iff derivable at some finite Z_(g+2).")
        yield at(p,"FiniteWFReduction","Conjunctions","finite g","Reduction",
                 "Stock g+2, nonempty conjunction of PR WO sentences. Standard truth only.", "(g : Nat)")
    for p in ("rca","wkl","aca","atr","pi","bi"):
        yield at(p,"FiniteWFReduction","Conjunctions","second","Reduction",
                 "Shared L2 syntax, nonempty conjunction of wfF on PR comparisons. Full-set truth only.")
    yield at("pa","WitnessBound","Growth","pa","Bound",
             "PA-provable ∀x∃y with Σ₁ matrix in variables 0 and 1. Witness ≤ Fα(max(n,1)) for some α below ε₀.")
    yield at("bi","WitnessBound","Growth","bi","Bound",
             "BI proof of arithmetic ∀x∃y with IsBoundedBody 1. Some r,k give 2t+2 < R(cTower r, max(k,2n+2)).")
    yield at("clock","IndependenceSpec","Threshold","finite g","Independent",
             "Stock g+2, fixed controlledFormula g. Standard truth, neither provable nor refutable.", "(g : Nat)")
    yield at("clock","IndependenceSpec","Threshold","limit","Independent",
             "Stock union, sentence unionMatrix. Standard truth, neither provable nor refutable.")


def operators():
    ns = "OrdinalAnalysisAdapters.Operators"
    for profile, family, arrow, params, label, mapping in [
            ("aca", "(.powers n)", "(.singleton n)", "(n : Nat)",
             "Positive iterate n+1 of exponent words, flattened supports.",
             "Singleton words at every iteration."),
            ("pi", ".words", ".atom", "",
             "Buchholz U, positive blocks with separators and low-atom supports.",
             "Singleton low atoms at index one."),
            ("collapse", "(.histories g)", "(.cutoff g n)", "(g : Nat)",
             "Decorated histories at grade g across all widths.",
             "Cutoff through width n into the grade operator.")]:
        label += " Host on all small linear orders."
        for part in ("DilatorSpec=Dilation FiniteSupport=Support WellOrderPreservation=Preserves "
                     "OperatorIdentityLaw=Identity OperatorCompositionLaw=Composition "
                     "OperatorSupportNatural=Natural OperatorSupportExactRange=Range").split():
            atom, contract = part.split("=")
            yield Request(profile, "Operator."+atom, ns, "site "+family, "key", contract, label, params)
        for atom, contract in [("FunctorEmbedding", "Embed"), ("NaturalFunctorEmbedding", "Commutes")]:
            binder = "(g n : Nat)" if profile == "collapse" else params
            yield Request(profile, "Operator."+atom, ns, "arrow "+arrow, "key", contract,
                          label+" "+mapping, binder)
        if profile == "aca":
            yield Request(profile, "Operator.NormalSupportCut", ns, "powers n", "key", "Cut",
                          label+" "+mapping, params)
            yield Request(profile, "Operator.InitialEmbeddingPreservation", ns, "site "+family,
                          "key", "Initial", label, params)

    for atom, target, law, admitted in [
            ("FiniteSupport", "orbit", "Probes", "Input functors equipped with finite supports."),
            ("SupportNatural", "orbit", "ProbeNatural", "Input functors equipped with finite supports."),
            ("SupportExactRange", "orbit", "ProbeRange", "Input functors equipped with finite supports."),
            ("OperatorIdentityLaw", "action", "HIdentity", "All small order functors."),
            ("OperatorCompositionLaw", "action", "HComposition", "All small order functors."),
            ("WellOrderPreservation", "dilators", "HWellOrder", "Inputs admitting a dilator structure.")]:
        yield Request("collapse", "Operator.Higher"+atom, ns, target+" g", "key", law,
                      "Host orbit of iterated left composition from the grade g clock operator. "+admitted,
                      "(g : Nat)")
    for profile in ("pa", "aca"):
        yield Request(profile, "Operator.GroundBasisExpansion", ns, "doubled", "key", "Expansion",
                      "CNF expansion of 0 and α ↦ ω^(α+α) on all partial ground arguments.")


def replies():
    ns = "OrdinalAnalysisAdapters.Replies"
    runtime = [("QuoteLegality", "Legal"), ("StrictMachineDescent", "Descend")]
    answers = [("LimitReplyLegal", "Reply"), ("LimitChildRealized", "Realized")]
    family = [("LimitChildDecreases", "Decrease"), ("LimitChildrenIncreasing", "Grow"),
              ("LimitChildrenCofinal", "Cofinal")]
    for p, board, laws, desc in [
        ("clock", "literal", runtime + answers + family,
         "Physical replay from legal prefixes at grade g, width d. Literal KB addresses. Live gate for d > 0."),
        ("laver", "verified", answers,
         "Chart-checked physical answers at grade g, width d. Every reply extends the diagonal path at interface zero."),
        ("laver", "diagonal", runtime + family,
         "Physical replay at grade g, width d. Diagonal addresses, full padded chart comparator at interface zero."),
        ("collapse", "fixedMarker", runtime,
         "Physical replay at grade g, width d. Accepted clock-native marker image.")]:
        for a, c in laws:
            yield Request(p, "Reduction."+a, ns, board+" g d", "key", c, desc, "(g d : Nat)")
    for ps, target, params, desc in [
        ("pa aca", "epsilon", "", "Every legal ε₀ name. Buchholz–Wainer steps with arbitrary indices."),
        ("pi", "dispatched p", "(p : Aperture.Bridge.PR 3)",
         "Parameter-free reader with PR dispatch. Evaluate any closed typed term in the empty environment."),
        ("bi", "tower", "", "One BI hydra battle from each tower, initial tag zero."),
        ("clock", "physical", "", "All clock grades and widths, every digit choice from the fixed initial state."),
        ("collapse", "accepted g", "(g : Nat)",
         "Every width at grade g, all accepted one-digit extensions from the empty history.")]:
        for p in ps.split():
            yield Request(p, "Reduction.RootedAccessibility", ns+".Launch", target, "rootKey", "Accessible", desc, params)


def attainment():
    ns = "OrdinalAnalysisAdapters.Attainment."
    for profiles, site, args, description in [
            ("pa", "heights", "", "Checked PA tree and formula. Least uniform cut-free height parameter of the conclusion below ε₀."),
            ("pi", "cuts", "", "Checked Π¹₁-CA₀ cutFormula (n+2) 1. Order types of legal freshNotation (n+1) codes below unionBenchmark."),
            ("clock laver collapse", "orders g", "(g : Nat)", "Stock g+2. Order type below gradeNorm on certified binary strict linear PR comparisons of all naturals. Some checked inputs are unranked.")]:
        for p in profiles.split():
            yield Request(p, "Calibration.NoLargerAttainment", ns+"Ranks", site, "key",
                          "Strict", description, args)
            if p != "pa":
                yield Request(p, "Calibration.CofinalAttainment", ns+"Ranks", site, "key",
                              "Cofinal", description+" The attained types omit zero.", args)
    for p, task, description in [
            ("pra", "discharge", "PRA proof and judgment to a proof of its empty-context implication chain."),
            ("pa", "arithmetic", "PA proof and judgment to an ACA₀ proof of the translated formula."),
            ("aca", "toATR", "ACA₀ proof and judgment to an ATR₀ proof of the same formula."),
            ("aca", "toPi", "ACA₀ proof and judgment to a Π¹₁-CA₀ proof of the same formula."),
            ("atr", "readATR", "ATR₀ raw code pair to the precise accepted source proof and judgment."),
            ("pi", "readPi", "Π¹₁-CA₀ raw code pair to the precise accepted source proof and judgment.")]:
        for atom, contract in [("ExactDomain","Domain"), ("OutputSound","Sound")]:
            yield Request(p, "Reduction.Compiler"+atom, ns+"Static", "Task."+task+".site",
                          "Task."+task+".key", "OrdinalAnalysisAdapters.Execution."+contract,
                          "Static host translation. "+description)


def ceilings():
    ns = "OrdinalAnalysisAdapters.Ceilings"
    for p, sample, desc in [
            ("clock", "query", "Native selected-query rank on designated typed quiet roots."),
            ("clock", "queries", "Native selected-query rank on the union of designated typed roots."),
            ("laver", "chart", "Native chart root rank on designated typed quiet roots."),
            ("laver", "charts", "Native chart root rank on the union of designated typed roots."),
            ("laver", "physical", "Physical chart rank at cap g d true, all widths d."),
            ("laver", "clocks", "Physical chart rank at cap g d true, all grade-width pairs."),
            ("collapse", "stage", "Potential order types of successful equal-height and budget syntheses."),
            ("collapse", "segment", "Full aggregate prefix order types over natural cutoffs."),
            ("collapse", "padded", "Order types of literal PR prefix cuts on all naturals, including padding."),
            ("collapse", "orders", "Full aggregate order type at each finite grade."),
            ("collapse", "stages", "Potential order types of successful syntheses at all finite grades.")]:
        union = sample in {"queries", "charts", "clocks", "orders", "stages"}
        target = "site ." + sample if union else "site (." + sample + " g)"
        bound = " Supremum of finite Stock norms." if union else " Stock gradeNorm (g+2)."
        for a, c in [("Calibration","Supremum"), ("UpperBound","Upper"), ("Least","Least")]:
            yield Request(p, "Calibration.Supremum"+a, ns, target, "key", "Scoped."+c,
                          desc+bound, "" if union else "(g : Nat)")
    yield Request("collapse", "Calibration.SupremumLeast", ns, "trace g", "key", "Scoped.Least",
                  "Numerical ordinary trace-stage types. Every upper bound dominates Stock gradeNorm (g+2). "
                  "No reverse inequality supplied.", "(g : Nat)")


def edits():
    ns = "OrdinalAnalysisAdapters.SourceLaws"
    for atom, law, detail in [
            ("ActualSourceEdit", "Actual", "Each selected change installs a checked replacement at the authored site."),
            ("EditJudgmentPreservation", "Preserved", "The actual inferred context and sequent agree across each change."),
            ("EditScope", "Live", "Selected changes begin at reachable live states with the original judgment."),
            ("NonemptyEditHistory", "TraceLaw", "One command with address and replacement witnesses each change."),
            ("TerminalJudgmentPreserved", "Final", "An explicit stop retains the initial judgment. Cuts may remain.")]:
        site = "sessions g" if law == "Final" else "patches g"
        yield Request("clock", "Reduction."+atom, ns, site, "key g", law+" g",
                      "Stock editor, contexts of length g+2, caller commands. "+detail, "(g : Nat)")
    for p in ("clock", "laver", "collapse"):
        for atom, law, detail in [
                ("LeastWitnessCost", "Minimum", "Host minimum by choice, absent iff unprovable."),
                ("FeasibleCostEquivalence", "Widths", "Typed and raw acceptance at every exact width.")]:
            yield Request(p, "Resource."+atom, ns, "costs g", "OrdinalAnalysisAdapters.Stock.Selection.key g",
                          law+" g", "Closed Stock g+2. Bits of Walk.proof at fixed judgment, zero costs one. "+detail,
                          "(g : Nat)")
    yield Request("pra", "Derivation.SemanticCompleteness", ns,
                  "Terms.allTerms", "ArithmeticWitnesses.Selection.pra.key", "Terms.Complete",
                  "All finite PRA contexts. Validity in all quotient term models with all valuations gives proof existence.")


def battles():
    ns = "OrdinalAnalysisAdapters.Battles"
    for atom, scope, contract, text in [
        ("Derivation.ImplicitObjectCompleteness", "fragment", "Complete",
         "BI Hilbert derivability for true closed well-scoped positive PA formulas embedded into L2."),
        ("Derivation.LiteralObjectDerivation", "fragment", "Direct",
         "BI Hilbert derivability in Prop for each true closed well-scoped positive PA input."),
        ("Derivation.ImplicitObjectSoundness", "hilbert", "Truth",
         "All Hilbert BI derivations. Standard truth at every number and set valuation."),
        ("Derivation.ProofExistence", "tower", "ExistsProof",
         "From Hilbert BI derivability, existence of tower bounds for infinitary proofs with EnvGuards for every PA.Env and CodeSetEnv."),
        ("Derivation.ProofExistence", "withoutCuts", "ExistsProof",
         "From Hilbert BI derivability, existence of cut-free tower proofs with EnvGuards for every PA.Env and CodeSetEnv."),
        ("Derivation.ProofExistence", "positive", "ExistsProof",
         "Positive cut-free infinitary sequent at level j, parameter ≥ 2. Collapse to the specified dNat height."),
        ("Notation.WellFoundedSpec", "terms", "WF", "All OT terms under single-step T₀ reduction."),
        ("Notation.OrderIrreflexive", "terms", "Strict", "All OT terms under single-step T₀ reduction."),
        ("Notation.FundamentalBelow", "replacements", "Below", "Numerical replacements at ω-domain terms."),
        ("Notation.FundamentalCofinal", "replacements", "Cover",
         "Every immediate predecessor at an ω-domain term is a replacement. Increase fails."),
        ("Calibration.RankRecursion", "tree", "Recursion",
         "All OT terms. Ordinal rank under T₀ reduction with all numerical replacements."),
        ("Calibration.RankRecursion", "battle", "Recursion",
         "All OT and tag pairs. Ordinal rank of hydraStep without renewal."),
        ("Calibration.PointwiseRankUpper", "battle", "Bound",
         "Single battle bounded by T₀ rank after forgetting tags. Strict at tower zero with zero stock.")]:
        yield Request("bi", atom, ns, scope, "key", contract, text)
    for a, c in [("Upper", "Bounded"), ("Attained", "Attained")]:
        yield Request("bi", "Resource.HistoryCost"+a, ns, "costs u", "key", c,
                      "Single battle from tower r with 2u(r) tags. One unit per move. Host duration equals launch rank.",
                      "(u : Nat → Nat)")


def drivers():
    ns = "OrdinalAnalysisAdapters.Drivers"
    for p, marking, order, family, header in [
        ("clock", "chronological Wide.seat", "Wide.literal", "accepted physical words", "issued raw image"),
        ("laver", "diagonal marker address", "beforeCodePR at interface 0", "diagonal receipt paths", "checked Laver chart header"),
        ("collapse", "clock-native marker", "Raw.strictCode", "fixed clock-native markers", "collapse launch marker")]:
        for atom, target, detail in [
            ("Compile", "inputs Nat", "Total run01 on every raw number. Seed interpretation only for the false singleton."),
            ("Init", "inputs Nat", "Encoded.init after run01, all inputs."),
            ("View", "inputs Nat", "Recover configuration, seed and reverse history from any accumulator."),
            ("Update", "inputs Changes", "Encoded.next with the single internal action. A physical tick requires readiness."),
            ("Quote", f"marked .{p} Nat", f"Recover {marking} from any accumulator. Physical meaning only on ready prefixes."),
            ("Compare", f"marked .{p} (Nat × Nat)", f"Exact Boolean bit of {order}, including malformed input pairs.")]:
            yield Request(p, "Realization.Numerical"+atom, ns+" "+ns+".Paired", target, "key", atom,
                          "Paired Stock driver, serialized PR. "+detail)
        yield Request(p, "Derivation.SourceAdmissionExact", ns, "Check.paired", "key", "Check.Exact",
                      "Paired grade and proof. Read.checkRaw accepts exactly the Stock proofs of some sequent at ceiling g + 2.")
        if p != "collapse":
            algo = "graded raw" if p == "clock" else "native selected"
            yield Request(p, "Derivation.SourceAdmissionExact", ns, "Check."+p, "key", "Check.Exact",
                          f"Stock WO {algo} compiler succeeds exactly at the requested sequent and supplied ceiling.")
        yield Request(p, "Resource.StaticWidth", ns, f"Width.reader .{p}", "launchKey", "Width.Static",
                      f"Stock WO. Width from {header} ≤ 3(8r + 35) + 6, r the maximum of library cost and live scan.")
        for atom, spec, law in [("FamilyLaunchLegal", "Launch", "Legal after the allowance digit."),
                                ("FamilyIncludesSourceSteps", "Includes", "One raw instruction at a reachable state with matching current physical view.")]:
            yield Request(p, "Reduction."+atom, ns, f"Local.localAt g .{p}", "launchKey", "Local."+spec,
                          f"Stock WO, issued grade g and guard width, {family}. "+law, "(g : Nat)")
    yield Request("clock", "Resource.StaticWidth", ns, "Width.tier g", "Width.groundKey", "Width.Cost g",
                  "Closed Tier ground derivations of grade at most g. preGuard on authored height bounds emitted width.", "(g : Nat)")


def decisions():
    ns = "OrdinalAnalysisAdapters.Decisions"
    marker = "(M : Aperture.MarkerAddress.Interface) (q : Nat)"
    for p, tests, params, description in [
            ("clock", "history", "", "Literal histories"),
            ("laver", "addresses M q", marker, "Marker addresses at each interface and query"),
            ("pi", "readers p t", "(p : Aperture.Bridge.PR 3) (t : ParameterFreeReaders.Term)",
             "Parameter-free reader histories at a given ternary PR program and term")]:
        syntax = "OrdinalAnalysisAdapters.PrimitivePrograms.Selection.Syntax " + ns
        yield Request(p, "Realization.TypedLegalityProgram", syntax, f"unaryTest ({tests})",
                      "typedKey", "Legal", description+". Typed PR 1 on every natural.", params)
        yield Request(p, "Realization.TypedComparisonProgram", syntax, f"binaryTest ({tests})",
                      "typedKey", "Compare", description+". Typed PR 2 on legal pairs.", params)
    grade = "(g : Nat)"
    prefix = "(g n : Nat)"
    for p, point, params, description in [
            ("clock", ".literal", "", "Guarded strict comparison on literal histories."),
            ("clock", ".padded", "", "Padded literal order. Every number is a name."),
            ("clock", ".grade g", grade, "Grade rank names including finite padding."),
            ("clock", ".master", "", "Master rank names including finite padding."),
            ("laver", ".marker M q", marker, "Arbitrary marker interface and query. Guards both endpoints."),
            ("collapse", ".native", "", "Clock-native parity notation. Guards both endpoints."),
            ("collapse", ".stage g i", grade+" (i : NativeLongAsk.OrderSemantic.AggregateCalibration.Stage g)",
             "Fixed successful synthesis. Its presentation is chosen classically. No uniform stage compiler."),
            ("collapse", ".cutoff g n", prefix, "Padded prefix order from the actual prefixCutPR."),
            ("collapse", ".trace g n", prefix, "Numerical trace terms. Guards both endpoints.")]:
        yield Request(p, "Realization.RawArithmeticDecision", ns+".Raw", "site ("+point+")",
                      "key", "Decision", description+" Serialized PR on all raw naturals.", params)
    for atom, site, contract, params, description in [
            ("InitialSegmentExhaustion", "positions g", "Cuts g", grade,
             "Semantic aggregate at grade g. Increasing initial cuts by stage budget."),
            ("AggregateOperatorGeneration", "trees g", "Generated g", grade,
             "Semantic aggregate at grade g. Formation trees and host embeddings into synthesized stages."),
            ("StrictEmbedding", "legal g n", "Embeds", prefix,
             "Legal numerical trace terms into the ordinary trace notation. Host embedding.")]:
        yield Request("collapse", "Notation."+atom, ns+".Semantic", site, "key", contract, description, params)


def native():
    ns = "OrdinalAnalysisAdapters.NativeSelection"

    def site(atom, target, contract, desc, params, profile="laver"):
        return Request(profile, atom, ns, target, "key", contract, desc, params)

    data = ("(M : NativeLazyReceipt.Semantic.Carrier) (G : NativeLazyReceipt.Semantic.Good M) "
            "(P : NativeFiniteActorLD.LocalStair G)")
    graph = "(S : Type) (G : NativeLazyReceipt.Semantic.SourceGraph S) (q : S)"
    grade = "(g : Nat)"
    for atom, contract in [("OrderIrreflexive","Irrefl"), ("OrderTransitive","Trans"),
                           ("OrderComparable","Total"), ("WellFoundedSpec","Founded")]:
        yield site("Notation."+atom, "classes G P", contract,
                   "Intrinsic rank classes of every good carrier with a local staircase.", data)
    for atom, contract in [("RankRecursion","Recursion"), ("ExactRankMap","Exact"),
                           ("PointwiseRankUpper","UpperMap"), ("PointwiseRankLower","LowerMap")]:
        yield site("Calibration."+atom, "plays G P", contract,
                   "All paired positions of good carriers with a local staircase. Game ordinal rank and quotient class position below chart type.", data)
    path = "Every source graph and root. Two-point prefix plus path order into compiled seed class order."
    for atom, contract in [("OrderIsomorphism","IsoLaw"), ("OrderEmbedding","Code"),
                           ("StrictEmbedding","Strict"), ("CofinalEmbedding","Cofinal"),
                           ("HostEmbeddingExists","Existence")]:
        yield site("Notation."+atom, "orders G q", contract, path, graph)
    for atom, contract in [("MapInjective","Injects"), ("MapCofinal","Unbounded"),
                           ("ComparisonPreserved","Preserves"), ("ComparisonReflected","Reflects")]:
        yield site("Notation."+atom, "via G q", contract+" G q", path+" Chosen forward map.", graph)
    yield site("Notation.WellFoundedSpec", "roster g", "Founded",
               "Valid names in the annotated chart roster of grade g+2.", grade)
    yield site("Notation.OrderIsomorphism", "row g q h", "IsoLaw",
               "Compiled rank classes of a grade g+2 root onto one chosen row in the annotated roster.",
               grade+" (q : NativeLongAsk.HistoricalQuietGraph.State) "
               "(h : NativeLongAsk.HistoricalQuietGraph.GradeRoot (g+2) q)")
    yield site("Calibration.CutExhaustion", "names g", "Cut",
               "Positions of valid annotated chart names exhaust the grade g+2 cut.", grade)
    for level, tag, args, binder in [("grade g+2", "fixed", " g", grade), ("union", "master", "", "")]:
        yield site("Calibration.CutExhaustion", tag+"Names"+args, "Cut",
                   "All natural rank names. Positions exhaust the "+level+" cut.", binder, "clock")
        yield site("Calibration.ExactRankSelector", tag+"Programs"+args, "Select",
                   "Recursive machine on natural "+level+" names. Exact quiet-root rank of the selected reader.", binder, "clock")


def requests():
    yield from native()
    yield from decisions()
    yield from drivers()
    yield from battles()
    yield from edits()
    yield from ceilings()
    yield from attainment()
    yield from replies()
    yield from operators()
    yield from strengths()
    yield from generations()
    yield from descents()
    yield from stages()
    yield from programs()
    yield from executions()
    yield from justifications()
    yield from hilbert()
    yield from hilbert_bases()
    yield from stock()
    yield from conventional()
    yield Request("atr", "Realization.NumericalCompareMeaning",
                  "OrdinalAnalysisAdapters.Conventional.AllRaw", "programs", "key", "Meaning",
                  "Veblen benchmark. Serialized PR comparison by normalization on every raw expression.")
    yield from bar_induction()
    enc, fam, rei = ("Realization." + v for v in
                     ("ProofEncoderRealization", "NumericProofFamily", "NumericReification"))
    for p, prefix, name, family, decoder, goals in [
        ("pra", "OrdinalAnalysisAdaptersPRA436", "paths", "Chain.family", "Chain.reifier",
         "Nonempty paths of variable equalities. The conclusion identifies their endpoints."),
        ("pa", "OrdinalAnalysisAdaptersPA436", "requests", "family",
         "Scoped.Numerical.reifier OrdinalAnalysisAdaptersPA436.Certificates.calculus family",
         "Addition and multiplication successor instances under arbitrary finite generalization.")]:
        c = prefix + ".Certificates.calculus"
        ns = prefix + ".Numerical"
        syntax = ("Tagged tree and forest encoding." if p == "pra" else
                  "Child-first, height-free encoding. The host parser reuses the published decoder.")
        yield Request(p, enc, ns, "trees", "key", f"Encoding {c}",
                      "Unary PR recoding on all encoded trees including invalid inferences. " + syntax)
        yield Request(p, fam, ns, name, "key", f"Family {c} {family}", goals)
        yield Request(p, rei, ns, "derivations", "key", f"Reification {c} ({decoder})",
                      "Dependent requests for the same program. " + goals)
    for p, s in zip("rca wkl aca atr pi bi".split(), "rca wkl aca atr0 pi11ca bi".split(), strict=True):
        ns = "OrdinalAnalysisAdapters.NumericL2"
        a = "System." + s
        c = a + ".data.target"
        key = a + ".key"
        goal = "Universal closures of successor terms applied to x, plus zero or times zero."
        yield Request(p, enc, ns, a+".trees", key, "Encoding "+c,
                      "Unary PR recoding of all child-first L2 certificate trees, including invalid inferences.")
        yield Request(p, fam, ns, a+".requests", key, "Family "+c+" "+a+".data.family", goal)
        yield Request(p, rei, ns, a+".derivations", key, "Reification "+c+" "+a+".reification",
                      "Dependent requests for the same program. " + goal)
    sup = [("Calibration.SupremumCalibration", "Supremum"),
           ("Calibration.SupremumUpperBound", "Upper"), ("Calibration.SupremumLeast", "Least")]
    for a, c in sup:
        yield Request("bi", a, "OrdinalAnalysisAdapters.ScopedExamples.SingleBattle", "request u",
                      "key", c, "Single deterministic battle, any initial age schedule. Ceiling ω.",
                      "(u : Nat → Nat)")
        yield Request("kp", a, "OrdinalAnalysisAdapters.ScopedExamples.PositionsBH", "request",
                      "key", c, "Successors of positions of legal BH names. No object KP calculus.")
    yield Request("pra", "Justification.BaseProof", "OrdinalAnalysisAdapters.ScopedExamples.Primitive",
                  "request t u", "key", "Literal", "Successor injectivity. Literal object PRA proof.",
                  "(t u : Aperture.PRA.Object.Tm)")
    for p, flag in [("rca", "false"), ("wkl", "true")]:
        for a, s, c, desc in [
            ("Derivation.SemanticSoundness", "proofs", "Explicit", "Full-set semantics, literal checker."),
            ("Derivation.ImplicitObjectSoundness", "proofs", "Implicit", "Full-set semantics, derivability."),
            ("Justification.FormulaMeaning", "statements", "Meaning testCode",
             "Well-order sentence for a binary PR expression. Every stream has a failed edge."),
            ("Strategy.StrategyTerminates", "games", "Terminates", "Chronological reads on every accepted source."),
            ("Strategy.StrategyAnswersCorrectly", "games", "Answers", "First failure on every accepted source.")]:
            yield Request(p, a, "Ground.ReaderScopes", s+" "+flag, "key "+flag, c, desc,
                          "(testCode : Aperture.Bridge.PR 2)" if s == "statements" else "")
        for a, s, c in [("Reduction.CompilerExactDomain", "scope", "Exact"),
                        ("Reduction.CompilerOutputSound", "scope", "Sound"),
                        *((a, "queries", c) for a, c in sup)]:
            yield Request(p, a, "Ground.MeasureCompiler", s+" "+flag, "key "+flag, c,
                          "Literal checked unary-measure comparison syntax only. " +
                          ("Fresh-query rank on successful compilations, ceiling ω." if s == "queries"
                           else "Reconstruct a small induction from the recovered measure."))
        law = "OrdinalAnalysis.Capability.Reduction."
        laws = """CompiledTyping CompiledEntry InitialInvariant InitialValidity
                  RuntimeCorrespondence StepSimulationForward StepSimulationComplete
                  RuntimeProgress ReplyAtWaitingPort ReplyOwnership ReplyLegality ReplyFreshness
                  ReplyConsumption ConsumptionMonotone EveryLegalReply TerminalJudgmentPreserved"""
        for a, c in [(a, law+a) for a in laws.split()] + [
            ("FragmentPreservingCompilation", "(Fragment "+flag+")"),
            ("InvariantPreservation", "Preserved"), ("ValidityPreservation", "Valid"),
            ("RootedAccessibility", "Rooted")]:
            yield Request(p, "Reduction."+a, "Ground.MachineScopes", "scope "+flag, "key "+flag,
                          "onSite "+c, "Scheduled unary-measure machine on the restricted input family.")
        for a, c in [("QuoteLegality", "Legal"), ("StrictMachineDescent", "Decreases"),
                     ("TerminalZero", "AtZero")]:
            yield Request(p, "Reduction."+a, "Ground.MachineScopes", "rates "+flag, "key "+flag,
                          c, "Unary-measure machine. Upper label ω · prompt height + delay on valid states.")
    for a, c, desc in [
        ("ProvablyTotalDominance", "Dominates", "First empty-stack time vs PA-certified total Σ₁ graphs with externally exact meaning."),
        ("NextStageDominance", "Stages", "Iterate max(n+1, time n) from zero."),
        ("IndependenceSpec", "Independent", "PA sentence for the latched stack. One classical choice of a fixed PR code.")]:
        yield Request("pa", "Strength."+a, "OrdinalAnalysis.PAReflection.Selection",
                      "request", "key", c, desc)
    for target, label in [("scripts", "Free prompt scripts"), ("recorded", "Tuple-reader reply logs"),
                          ("scheduled .fresh", "Scheduled tuple fresh queries"),
                          ("scheduled .prompts", "Scheduled tuple prompts"),
                          ("scheduled (.countdown startup)", "Scheduled tuple countdown with finite startup")]:
        yield Request("benchmark", sup[0][0], "Ground.ReaderScopes", target, "benchmarkKey",
                      "Supremum", label + ", ceiling ω^ω.",
                      "(startup : Nat → Nat)" if "startup" in target else "")
    for c, label in [("Calibration (source hk) (fun x y : Ordinal.{0} => x < y)", "Independently fixed source norm"),
                     ("SourceSpectrum (source hk) (fun x y : Ordinal.{0} => x < y) (forget hk)", "Coverage of each certified program")]:
        yield Request("stock", "TheoryNorm."+c.split()[0], "OrdinalAnalysis.TheoryNorm.Stock",
                      "measured hk", "key k", "TheoryNorm."+c,
                      label + " for binary strict linear PR comparisons on ℕ at k ≥ 2.",
                      "(k : Nat) (hk : 2 ≤ k)")



MODULES = "NativeScopes DecisionsScopes DriversScopes BattlesScopes EditsScopes CeilingsScopes AttainmentScopes RepliesScopes OperatorScopes StrengthScopes GenerationScopes DescentScopes StageScopes ProgramScopes ExecutionScopes JustificationScopes HilbertScopes StockForest ConventionalScopes NumericalL2 NumericalPA NumericalPRA ScopedExamples NormExamples ReaderScopes PAReflection MeasureCompiler MachineScopes"

HERE = Path(__file__).resolve().parent
PROFILES = ["pra", "pa", "rca", "wkl", "aca", "atr", "pi", "bi", "kp", "clock", "laver", "collapse", "stock", "benchmark"]

def audit(items):
    if len(set(items)) != len(items):
        raise ValueError("Duplicate typed request")
    with tempfile.TemporaryDirectory(prefix="ordinal-capability-") as temp:
        work = Path(temp)
        requests_file = work / "Requests.lean"
        report = work / "scopes.json"
        aggregate = {"CeilingsScopes", "DecisionsScopes", "JustificationScopes"}
        code = ["import Lean", *("import " + ("OrdinalAnalysisAdaptersTransferAggregate436." if m in aggregate else "OrdinalAnalysisAdaptersTransfer436.") + m for m in MODULES.split()),
                "open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Scoped.Numerical",
                "namespace ScopeChecks", *(r.source(i) for i, r in enumerate(items))]
        checker = (HERE / "scoped_audit.lean.in").read_text()
        checker = checker.replace('"EXPECTED"', json.dumps(" ".join(r.atom for r in items)))
        checker = checker.replace('"scopes.json"', json.dumps(str(report)))
        requests_file.write_text("\n".join(code) + "\n" + checker)
        # Normally check the package using Lake. An isolated reproducible replay
        # may nominate the exact prebuilt object closure and Lean executable.
        replay_path = os.environ.get("ORDINAL_ANALYSIS_REPLAY_LEAN_PATH")
        if replay_path:
            command = [os.environ.get("ORDINAL_ANALYSIS_REPLAY_LEAN", "lean")]
            env = dict(os.environ, LEAN_PATH=replay_path)
        else:
            command = ["lake", "env", "lean"]
            env = None
        subprocess.run(command + ["--trust=0", "-j1", "-DwarningAsError=true",
                                  str(requests_file)], cwd=HERE, env=env, check=True)
        checked = json.loads(report.read_text())
    for r, (key, (instance, (typ, (subject, (realization, base))))) in zip(items, checked, strict=True):
        if key != r.atom or subject not in {"benchmark", "component", "theory"} or realization not in {
                "host", "numeric", "machine"} or base not in {"some", "none"}:
            raise ValueError((r, key, subject, realization, base))
        yield r, instance, typ, subject + " · " + realization + (" · named base" if base == "some" else "")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=PROFILES, nargs="?")
    parser.add_argument("prefix", nargs="?", default="")
    parser.add_argument("--all", action="store_true", help="replay the entire exact request roster")
    parser.add_argument("--json", type=Path, help="write all inferred instances and exact types as JSON")
    args = parser.parse_args()
    if args.all == bool(args.profile):
        parser.error("choose a profile or --all")
    items = list(requests())
    if args.profile:
        items = [r for r in items if r.profile == args.profile and r.atom.startswith(args.prefix)]
    if not items:
        raise SystemExit("No fixed typed request at that scope. See SCOPED.md.")
    if len(set(items)) != len(items):
        raise ValueError("Duplicate typed request")
    # Keep the full audit reproducible without putting all 1,567 queries in
    # one elaboration command. Every batch elaborates the same fixed roster
    # entries independently and checks its selected dictionaries in Lean.
    result = []
    for offset in range(0, len(items), 128):
        for r, instance, typ, scope in audit(items[offset:offset + 128]):
            result.append({"profile": r.profile, "capability": r.atom, "scope": scope,
                           "description": r.description, "instance": instance, "type": typ,
                           "lean": r.source("Selected")})
            if not args.json:
                print(r.atom, "·", scope, "·", r.description)
                print(instance, "\n", r.source("Selected"), "\n", typ, "\n")
    if args.json:
        args.json.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(f"Audited {len(result)} fixed typed requests.")
