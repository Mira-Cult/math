#!/usr/bin/env python3
"""Generate the transposed, individually named capability matrix.

This is an explicit evidence manifest, not an inference from names, imports,
or similar capabilities. It lists contracts even when no instance is supplied.
Run from any directory. The linked adapter declarations are retrieved by
their exact names, so source line links track edits.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
CORE = ROOT.parent / "ordinal-analysis" / "OrdinalAnalysis"
PUBLIC = "https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/"
UNIFIED = "PAPER_EVIDENCE.md#finite-order-calibration"
READING = "PAPER_EVIDENCE.md#reading-strategies"
SELECTOR_BASE = "PAPER_EVIDENCE.md#"
PA = "https://doi.org/10.1007/978-3-642-66473-1"
BIG5 = "https://doi.org/10.1017/CBO9780511581007"
ADAPTER = "granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean"

def declarations(path, kinds):
    pat = re.compile(r"^(?:" + kinds + r") ([\w.]+)", re.M)
    src = path.read_text()
    return {m.group(1): src.count("\n",0,m.start())+1 for m in pat.finditer(src)}

# The manifest is the canonical list of distinct capability identifiers.
# It contains names only, not evidence claims. Every ID must identify
# exactly one actual declaration in its canonical Lean namespace.
import json
ids=json.loads((ROOT/"CAPABILITY_IDS.json").read_text())
assert len(set(ids))==len(ids), "capability ID manifest changed unexpectedly"
found={}
for path in sorted(CORE.rglob("*.lean")):
    for fullname,line in declarations(path,r"structure|abbrev").items():
        if not fullname.startswith("Capability."):
            continue
        k=fullname.removeprefix("Capability.")
        if k in found:
            raise SystemExit(f"duplicate canonical declaration: {k}")
        found[k]=(path.relative_to(CORE).as_posix(),line)
rows=[]
for full in ids:
    if full not in found:
        raise SystemExit(f"missing canonical contract {full}")
    module,line=found[full]
    rows.append((full,full.split(".")[-1],module,line))

def check(url): return f"[✓]({url})"
def paper(url):
    if url.startswith("PAPER_EVIDENCE.md#"): url="#".join(url.split("#")[:2])
    return f"[●]({url})"
def local(name):
    # Names inside namespaces intentionally recur. Resolve namespace and
    # declaration together, obtaining the exact checked instance line.
    group, short = name.split(".")
    lines=(ROOT/ADAPTER).read_text().splitlines()
    start=next(i for i,l in enumerate(lines) if l==f"namespace {group}")
    for i in range(start+1,len(lines)):
        if re.match(r"^(?:theorem|(?:noncomputable )?def) "+re.escape(short)+r"\b",lines[i]):
            return check(f"{ADAPTER}#L{i+1}")
        if lines[i]==f"end {group}": break
    raise SystemExit(f"missing instance {name}")

PUBLIC_ANCHORS = {
    ('graded-clocks-436/OrdinalAnalysisAdapters436/GradedClocks.lean', 'literalHistories_wf'): 34,
    ('graded-clocks-436/OrdinalAnalysisAdapters436/GradedClocks.lean', 'clockRoot'): 12,
    ('laver-436/LaverOrdinalAnalysisAdapter.lean', 'intrinsicWF'): 18,
    ('laver-436/LaverOrdinalAnalysisAdapter.lean', 'typedProofExistence'): 41,
    ('graded-clocks-436/OrdinalAnalysisAdapters436/ArithmeticSource.lean', 'checkedFinite'): 18,
    ('guarded-sequent-436/OrdinalAnalysisAdaptersGuarded436/Guarded.lean', 'admittedNormalization'): 28,
    ('accounting-436/OrdinalAnalysisAdaptersAccounting436.lean', 'fundedRoot'): 41,
    ('paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean', 'markWF'): 20,
    ('paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean', 'dialDescent'): 76,
}

def public_local(path,name):
    # The nominated public pin allows independent regeneration from an incomplete checkout.
    # For existing exact witnesses use the immutable public source.
    candidate=ROOT/path
    if not candidate.exists():
        return check(PUBLIC+"ordinal-analysis-adapters/"+path+f"#L{PUBLIC_ANCHORS[(path,name)]}")
    loc=declarations(candidate,r"theorem|(?:noncomputable )?def").get(name)
    if loc is None or loc != PUBLIC_ANCHORS[(path,name)]: raise SystemExit(f"public pin mismatch {path}:{name}")
    return check(PUBLIC+"ordinal-analysis-adapters/"+path+f"#L{loc}")

clock="graded-clocks-436/OrdinalAnalysisAdapters436/GradedClocks.lean"
source="graded-clocks-436/OrdinalAnalysisAdapters436/ArithmeticSource.lean"
laver="laver-436/LaverOrdinalAnalysisAdapter.lean"
laver_concrete="laver-ordinal-436/LaverConcreteCapabilities.lean"
laver_markers="laver-436/MarkerCapabilities.lean"
def exact_laver(path,name):
    loc=declarations(ROOT/path,r"theorem|(?:noncomputable )?def|(?:noncomputable )?instance|\@\[instance_reducible\] def").get(name)
    if loc is None: raise SystemExit(f"missing Laver witness {name}")
    return check(f"{path}#L{loc}")
def exact_concrete(name): return exact_laver(laver_concrete,name)
def exact_marker(name): return exact_laver(laver_markers,name)
paid="paid-scripts-436/OrdinalAnalysisAdaptersPaidScripts436.lean"
account="accounting-436/OrdinalAnalysisAdaptersAccounting436.lean"
guarded="guarded-sequent-436/OrdinalAnalysisAdaptersGuarded436/Guarded.lean"
# Literal witness or explicitly qualified paper result, keyed by exact ID.
theory={}
reading_evidence={}
def reading(key,val):
    if key not in ids or key in reading_evidence:
        raise SystemExit(f"invalid or duplicate reading capability: {key}")
    reading_evidence[key]=val
def evidence(key,col,val):
    if key not in ids or col not in ("PRA","PA","RCA","WKL","ACA","ATR","PiCA","PiCABI","KP","Clock","Laver","Collapse"):
        raise SystemExit(f"orphan primary evidence: {key}, {col}")
    if (key,col) in theory:
        raise SystemExit(f"duplicate primary evidence: {key}, {col}")
    theory[(key,col)]=val
# Actual PA diagonal ε₀ clock: separate literal quantified PRA and host reflection.
reflection_pa = "pa-clock-reflection-436/OrdinalAnalysisAdaptersPAClockReflection436/FullReflection.lean"
evidence("Justification.ObjectReflectionCalibration","PA",exact_laver(reflection_pa,"objectReflection").replace("[✓]","[✓ PRA (Σ₁)]"))
evidence("Strength.ReflectionCalibration","PA",exact_laver(reflection_pa,"reflection").replace("[✓]","[✓ Σ₁]"))
# Qualified exact selection and spectrum evidence: typed visible readers,
# not all-legal physical clock ranks; pure Orbit expressions without G.
for key in ["Calibration.ExactRankSelector", "Calibration.CutExhaustion"]:
    name = "providesSelector" if key.endswith("ExactRankSelector") else "providesCut"
    # Use the exact fixed/union dictionary declarations; the same file
    # contains distinct namespaces, so expose both through its README.
    selector_path = "laver-ordinal-436/NativeRankSelectorCapabilities.lean"
    selector_lines = [i+1 for i,line in enumerate((ROOT/selector_path).read_text().splitlines()) if line.startswith("instance "+name+" ")]
    assert len(selector_lines) == 2, (name,selector_lines)
    if key.endswith("ExactRankSelector"):
        recursive_path = "laver-ordinal-436/NativeReaderRecursiveCapabilities.lean"
        recursive_lines = [i+1 for i,line in enumerate((ROOT/recursive_path).read_text().splitlines()) if line.startswith("instance providesRecursiveSelector ")]
        assert len(recursive_lines)==2
        evidence(key,"Clock",f"[✓ reader recursive]({recursive_path}#L{recursive_lines[0]}) / [✓ union recursive]({recursive_path}#L{recursive_lines[1]})")
    else:
        evidence(key,"Clock",f"[✓ reader host]({selector_path}#L{selector_lines[0]}) / [✓ union host]({selector_path}#L{selector_lines[1]})")
    evidence(key,"Collapse","[● orbit]("+SELECTOR_BASE+"orbit-selector)")
for key in ["Calibration.SupremumCalibration","Calibration.SupremumUpperBound","Calibration.SupremumLeast"]:
    evidence(key,"PA",paper(PA))
    for col in ["RCA","WKL","ACA","ATR","PiCA"]: evidence(key,col,paper(BIG5))
    calibration = "laver-ordinal-436/NativeGradeCalibrationCapabilities.lean"
    suffix = {"Calibration.SupremumCalibration":"Calibration","Calibration.SupremumUpperBound":"Upper","Calibration.SupremumLeast":"Least"}[key]
    evidence(key,"Clock",exact_laver(calibration,"nativeSource"+suffix).replace("[✓]","[✓ reader]")+" / "+exact_laver(calibration,"nativeSourceUnion"+suffix).replace("[✓]","[✓ union]"))
    physical = "laver-ordinal-436/PhysicalChartCapabilities.lean"
    evidence(key,"Laver",exact_laver(calibration,"nativeChart"+suffix).replace("[✓]","[✓ visible]")+" / "+exact_laver(calibration,"nativeChartUnion"+suffix).replace("[✓]","[✓ union]")+" / "+exact_laver(physical,"grade"+suffix).replace("[✓]","[✓ physical]")+" / "+exact_laver(physical,"union"+suffix).replace("[✓]","[✓ physical union]"))
    evidence(key,"Collapse",paper(UNIFIED+"#L3935"))
    reading(key,paper(READING+"#L443"))
for key, val in {
    "Notation.WellFoundedSpec":public_local(clock,"literalHistories_wf"),
    "Reduction.RootedAccessibility":public_local(clock,"clockRoot"),
    "Notation.LegalCheckExact":local("Clock.legal"),
    "Notation.ComparisonCheckExact":local("Clock.compare"),
    "Notation.OrderTransitive":local("Clock.historyTrans"),
    "Notation.OrderComparable":local("Clock.historyComparable"),
    "Notation.OrderIrreflexive":local("Clock.historyIrreflexive"),
    "Realization.TypedLegalityProgram":local("Clock.typedLegal"),
    "Realization.TypedComparisonProgram":local("Clock.typedCompare"),
}.items(): evidence(key,"Clock",val)
for key,val in {
    "Notation.WellFoundedSpec":public_local(laver,"intrinsicWF"),
    "Derivation.ProofExistence":public_local(laver,"typedProofExistence"),
    "Calibration.RankRecursion":exact_concrete("rankRecursion"),
    "Calibration.ExactRankMap":exact_concrete("exactRankMap"),
    "Notation.OrderIsomorphism":exact_concrete("chartHistoryIso"),
    "Notation.OrderIrreflexive":exact_concrete("classIrrefl"),
    "Notation.OrderTransitive":exact_concrete("classTrans"),
    "Notation.OrderComparable":exact_concrete("classComparable"),
    "Reduction.DescentSpec":exact_concrete("chartDescent"),
    "Reduction.DescentLegal":exact_concrete("chartDescentLegal"),
    "Reduction.DescentStrict":exact_concrete("chartDescentStrict"),
    "Reduction.RootedAccessibility":exact_concrete("chartRootAccessibility"),
    "Calibration.PointwiseRankUpper":exact_concrete("rankUpper"),
    "Calibration.PointwiseRankLower":exact_concrete("rankLower"),
    "Notation.StrictEmbedding":exact_concrete("chartHistoryEmbedding"),
    "Notation.CofinalEmbedding":exact_concrete("chartHistoryCofinal"),
    "Notation.MapInjective":exact_concrete("chartHistoryInjective"),
    "Notation.ComparisonPreserved":exact_concrete("chartHistoryPreserved"),
    "Notation.ComparisonReflected":exact_concrete("chartHistoryReflected"),
    "Notation.MapCofinal":exact_concrete("chartHistoryMapCofinal"),
    "Notation.OrderEmbedding":exact_concrete("chartHistoryCodeEmbedding"),
    "Notation.LegalCheckExact":exact_marker("legal"),
    "Notation.ComparisonCheckExact":exact_marker("compare"),
    "Realization.TypedLegalityProgram":exact_marker("typedLegal"),
    "Realization.TypedComparisonProgram":exact_marker("typedCompare"),
}.items(): evidence(key,"Laver",val)
annotated_chart="laver-ordinal-436/NativeAnnotatedChartCapabilities.lean"
for key,name in {
    "Notation.WellFoundedSpec":"providesWO",
    "Notation.LegalCheckExact":"legalBitExact",
    "Notation.ComparisonCheckExact":"compareBitExact",
}.items():
    theory[(key,"Laver")] += " / "+exact_laver(annotated_chart,name).replace("[✓]","[✓ full recursive block order]")
evidence("Calibration.CutExhaustion","Laver",exact_laver(annotated_chart,"providesCut").replace("[✓]","[✓ full block order]"))
theory[("Notation.OrderIsomorphism","Laver")] += " / "+exact_laver("laver-ordinal-436/NativeAnnotatedChartOrder.lean","intrinsicChartBlock").replace("[✓]","[✓ whole chart block]")
reading_ranks="../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingRanks.lean"
reading_caps="../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ReadingCapabilities.lean"
for key, name in {
    "Strategy.StrategyRanks":"strategyRanks",
    "Strategy.StrategyOptimality":"allInfiniteBatchOptimality",
    "Strategy.AllCorrectStrategyTreesWF":"allCorrectTreesWF",
    "Strategy.ExactStrategyRankRecursion":"exactStrategyRank",
}.items(): reading(key,exact_laver(reading_ranks,name))
for key, name in {
    "Strategy.StrategyLowerBound":"optimalLower",
    "Strategy.StrategyTerminates":"optimalTerminates",
    "Strategy.StrategyAnswersCorrectly":"optimalAnswers",
}.items(): reading(key,exact_laver(reading_caps,name))
single_ranks="../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/SingleRanks.lean"
pf_adapter="parameter-free-436/ReaderCapabilities.lean"
for key,name in {
    "Notation.WellFoundedSpec":"historyWF",
    "Notation.LegalCheckExact":"legal",
    "Notation.ComparisonCheckExact":"comparison",
    "Notation.OrderIrreflexive":"historyIrrefl",
    "Notation.OrderTransitive":"historyTrans",
    "Notation.OrderComparable":"historyComparable",
    "Realization.TypedLegalityProgram":"typedLegal",
    "Realization.TypedComparisonProgram":"typedCompare",
    "Reduction.RootedAccessibility":"rootAcc",
}.items():
    witness=exact_laver(pf_adapter,name)
    evidence(key,"PiCA",witness.replace("[✓]","[✓ PF host]"))
reading("Strategy.RestrictedStrategyOptimality",exact_laver(single_ranks,"allInfiniteSingleOptimality")+" / "+exact_laver("../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/EffectiveOptimality.lean","effectiveBatchDichotomy").replace("[✓]","[✓ ω+1, X]"))
proof_output="../ordinal-analysis-mathlib/OrdinalAnalysisMathlib/ProofOutputRanks.lean"
for key,name in {
    "Strategy.StrategyRanks":"proofRanks",
    "Strategy.StrategyOptimality":"batchProofOptimality",
    "Strategy.RestrictedStrategyOptimality":"singleProofOptimality",
}.items():
    reading_evidence[key] += " / " + exact_laver(proof_output,name).replace("[✓]","[✓ proof output]")
clock_verified = "graded-clocks-436/OrdinalAnalysisAdapters436/VerifiedClockNotation.lean"
evidence("Realization.RawArithmeticDecision","Clock",exact_laver(clock_verified,"historyRawDecision").replace("[✓]","[✓ histories]")+" / "+exact_laver(clock_verified,"paddedRawDecision").replace("[✓]","[✓ padded]"))
marker_adapter = "collapse-436/CollapseMarkerCapabilities.lean"
for key in ["Notation.WellFoundedSpec","Notation.OrderIrreflexive","Notation.OrderTransitive","Notation.OrderComparable"]:
    evidence(key,"Collapse",exact_laver(marker_adapter,"markerProvidesWO").replace("[✓]","[✓ fixed marker]"))
collapse_raw="collapse-arithmetic-436/OrdinalAnalysisAdaptersCollapseArithmetic436/VerifiedCollapseNotation.lean"
evidence("Notation.OrderIsomorphism","Collapse",exact_laver(marker_adapter,"markerProvidesIso").replace("[✓]","[✓ fixed marker]")+" / "+exact_laver(collapse_raw,"collapseProvidesIso").replace("[✓]","[✓ raw/host]"))
evidence("Realization.RawArithmeticDecision","Collapse",exact_laver("collapse-arithmetic-436/OrdinalAnalysisAdaptersCollapseArithmetic436/ClockNativeArithmeticDecision.lean","rawArithmeticDecision").replace("[✓]","[✓ raw/host]"))
rank_names = "laver-charts-436/NativeRankNameNotation.lean"
evidence("Realization.RawArithmeticDecision","Laver",exact_laver("laver-charts-436/NativeLaverEffectiveNotation.lean","markerDecision").replace("[✓]","[✓ fixed chart]"))
theory[("Realization.RawArithmeticDecision","Clock")] += " / "+exact_laver(rank_names,"gradeEffective").replace("[✓]","[✓ reader names]")+" / "+exact_laver(rank_names,"masterEffective").replace("[✓]","[✓ union names]")
semantic_aggregate="aggregate-436/OrdinalAnalysisAdaptersAggregate436/SemanticProfile.lean"
evidence("Notation.IndexedOrdinalGeneration","Collapse",paper(SELECTOR_BASE+"trace-indexed-ordinary-collapse"))
evidence("Notation.InitialSegmentExhaustion","Collapse",exact_laver(semantic_aggregate,"initialCuts").replace("[✓]","[✓ grade host]")+" / [● aggregate]("+SELECTOR_BASE+"aggregate-operator-closure)")

evidence("Notation.AggregateOperatorGeneration","Collapse",exact_laver(semantic_aggregate,"generationDictionary").replace("[✓]","[✓ all finite kinds host]")+" / [● calibration]("+SELECTOR_BASE+"aggregate-operator-closure)")
theory[("Notation.WellFoundedSpec","Collapse")] += " / "+exact_laver(semantic_aggregate,"hostWF").replace("[✓]","[✓ stage union host]")
# The independent pure stages and literal grade-local initial prefixes now
# have their own exact named-theory and rank-calibration dictionaries.
# These refine the collapsing column, not a fourth theory column.
aggregate_caps="aggregate-clock-mathlib-436/AggregateCapabilities.lean"
def aggregate_witness(name,label):
    return exact_laver(aggregate_caps,name).replace("[✓]",f"[✓ {label}]")
aggregate_calibration = " / ".join(
    aggregate_witness(name,label) for name,label in [
        ("aggregateStageCalibration","aggregate stages"),
        ("aggregateFullPrefixCalibration","aggregate cuts"),
        ("aggregatePaddedPrefixCalibration","padded cuts"),
        ("aggregateFullUnionCalibration","aggregate grade union"),
    ])
# SupremumUpperBound and SupremumLeast are the two exact projections
# of each concrete SupremumCalibration in the ordinary ordinal order.
for key in ["Calibration.SupremumCalibration","Calibration.SupremumUpperBound","Calibration.SupremumLeast"]:
    theory[(key,"Collapse")] += " / "+aggregate_calibration
aggregate_object_wf = aggregate_witness("stageObjectWF","fixed-stage Zₖ")+" / "+aggregate_witness("prefixObjectWF","fixed-cut Zₖ")
aggregate_meaning = aggregate_witness("numericalWFMeaning","literal WO")+" / "+aggregate_witness("prefixCutMeaning","pure cut")
aggregate_notation = aggregate_witness("stageEffectiveNotation","stage PR")+" / "+aggregate_witness("cutoffEffectiveNotation","cut PR")
evidence("Justification.ObjectWF","Collapse",aggregate_object_wf)
evidence("Justification.FormulaMeaning","Collapse",aggregate_meaning)
theory[("Notation.InitialSegmentExhaustion","Collapse")] += " / "+aggregate_witness("exactPerGradeCuts","Zₖ cuts")
theory[("Realization.RawArithmeticDecision","Collapse")] += " / "+aggregate_notation
for key in ["Notation.WellFoundedSpec","Notation.OrderIrreflexive","Notation.OrderTransitive","Notation.OrderComparable"]:
    theory[(key,"Collapse")] += " / "+aggregate_notation

# Actual online closed-opening restriction: same physical words, local
# executable checks, and all-legal host well-foundedness. The exact
# classical limit is a separate mathematical result, not a new checked
# calibration cell yet.
closed_board = "graded-clocks-436/OrdinalAnalysisAdapters436/ClosedOpeningCapabilities.lean"
for key,name in {
    "Reduction.RestrictionSameRoot":"restrictionSameRoot",
    "Reduction.RestrictionLegalSubset":"restrictionLegalSubset",
    "Reduction.RestrictionStepSubset":"restrictionStepSubset",
    "Reduction.FamilyRootLegal":"familyRootLegal",
    "Reduction.FamilyMoveClosed":"familyMoveClosed",
    "Reduction.FamilyAllStatesWF":"familyAllStatesWF",
}.items():
    evidence(key,"Clock",exact_laver(closed_board,name).replace("[✓]","[✓ grade-zero closed board]"))

# Actual ordinary numeric trace-cut notation, distinct from the pure
# aggregate receipt prefix. Both raw arguments are checked for legality.
trace_numeric_caps = "aggregate-clock-mathlib-436/NumericAggregateCapabilities.lean"
for key,name in {
    "Calibration.SupremumLeast":"numericSupremumLeast",
    "Notation.OrderIrreflexive":"numericIrrefl",
    "Notation.OrderTransitive":"numericTransitive",
    "Notation.OrderComparable":"numericComparable",
    "Notation.WellFoundedSpec":"numericWellFoundedSpec",
    "Notation.OrderIsomorphism":"numericOrderIsomorphism",
    "Notation.StrictEmbedding":"numericEmbedding",
    "Realization.RawArithmeticDecision":"numericRawDecision",
}.items():
    value=exact_laver(trace_numeric_caps,name).replace("[✓]","[✓ ordinary trace PR cut]" if key=="Realization.RawArithmeticDecision" else "[✓ ordinary trace cut]")
    if (key,"Collapse") in theory:
        theory[(key,"Collapse")] += " / "+value
    else:
        evidence(key,"Collapse",value)

collapse_ops="collapse-436/OperatorCapabilities.lean"
for key,name in {
    "Operator.FiniteSupport":"finiteSupport",
    "Operator.WellOrderPreservation":"preserves",
    "Operator.DilatorSpec":"dilator",
    "Operator.OperatorSupportNatural":"supportNatural",
    "Operator.OperatorSupportExactRange":"supportRange",
    "Operator.OperatorIdentityLaw":"identity",
    "Operator.OperatorCompositionLaw":"composition",
    "Operator.HigherFiniteSupport":"higherSupport",
    "Operator.HigherSupportNatural":"higherSupportNatural",
    "Operator.HigherSupportExactRange":"higherSupportRange",
    "Operator.HigherOperatorIdentityLaw":"higherIdentity",
    "Operator.HigherOperatorCompositionLaw":"higherComposition",
    "Operator.HigherWellOrderPreservation":"higherPreserves",
}.items(): evidence(key,"Collapse",exact_laver(collapse_ops,name))
# Concrete classical notation adapters. These do not add new
# object-theoretical derivation or cofinality claims.
pa_notation = "pa-436/OrdinalAnalysisAdaptersPA436/EpsilonZero.lean"
pa_cut = "pa-436/OrdinalAnalysisAdaptersPA436/Cutoffs.lean"
veblen = "veblen-436/OrdinalAnalysisAdaptersVeblen436/Notation.lean"
for col,where,wo,dec,raw in [
    ("PA",pa_notation,"e0WellOrdered","e0Decision","e0RawDecision"),
    ("ACA",pa_notation,"e0WellOrdered","e0Decision","e0RawDecision"),
    ("RCA",pa_cut,"cutWellOrdered","cutDecision","cutRawDecision"),
    ("WKL",pa_cut,"cutWellOrdered","cutDecision","cutRawDecision")]:
    for key in ["Notation.WellFoundedSpec","Notation.OrderIrreflexive","Notation.OrderTransitive","Notation.OrderComparable"]:
        evidence(key,col,exact_laver(where,wo).replace("[✓]","[✓ CNF]"))
    for key in ["Notation.LegalCheckExact","Notation.ComparisonCheckExact"]:
        evidence(key,col,exact_laver(where,dec).replace("[✓]","[✓ CNF]"))
    evidence("Realization.RawArithmeticDecision",col,exact_laver(where,raw).replace("[✓]","[✓ CNF]"))
for key in ["Notation.WellFoundedSpec","Notation.OrderIrreflexive","Notation.OrderTransitive","Notation.OrderComparable"]:
    evidence(key,"ATR",exact_laver(veblen,"gammaWellOrdered").replace("[✓]","[✓ Veblen]"))
for key in ["Notation.LegalCheckExact","Notation.ComparisonCheckExact"]:
    evidence(key,"ATR",exact_laver(veblen,"gammaDecision").replace("[✓]","[✓ Veblen]"))
evidence("Notation.OrderIsomorphism","ATR",exact_laver(veblen,"gammaIso").replace("[✓]","[✓ Veblen]"))
veblen_fund="veblen-436/OrdinalAnalysisAdaptersVeblen436/Fundamental.lean"
for key in ["Notation.FundamentalSequence","Notation.FundamentalBelow","Notation.FundamentalIncreasing","Notation.FundamentalCofinal"]:
    evidence(key,"ATR",exact_laver(veblen_fund,"gammaProvidesFundamental").replace("[✓]","[✓ Veblen]"))
evidence("Notation.InitialSegmentExhaustion","ATR",exact_laver(veblen_fund,"gammaExhaustion"))
evidence("Notation.NotationOperation","ATR",exact_laver(veblen,"gammaVeblenOperation").replace("[✓]","[✓ Veblen]")+" / "+exact_laver(veblen_fund,"gammaSuccessorOperation").replace("[✓]","[✓ succ]"))
evidence("Realization.RawArithmeticDecision","ATR",exact_laver("veblen-436/OrdinalAnalysisAdaptersVeblen436/Effective.lean","gammaRawDecision").replace("[✓]","[✓ Veblen]"))
textbook_buchholz = "buchholz-proof-theory-436/OrdinalAnalysisAdaptersBuchholzProof436/"
evidence("Notation.WellFoundedSpec","PiCABI",exact_laver(textbook_buchholz+"CutElimination.lean","reductionWellFounded").replace("[✓]","[✓ reduction]"))
evidence("Derivation.ProofExistence","PiCABI",exact_laver(textbook_buchholz+"ProofTheory.lean","embedProofExistence").replace("[✓]","[✓ embed]")+" / "+exact_laver(textbook_buchholz+"ProofTheory.lean","cutFreeProofExistence").replace("[✓]","[✓ cut-free]")+" / "+exact_laver(textbook_buchholz+"CutElimination.lean","collapseProofExistence").replace("[✓]","[✓ collapse]"))
evidence("Strength.WitnessBound","PiCABI",exact_laver(textbook_buchholz+"ProofTheory.lean","pi11CABI_witnessBound"))
evidence("Derivation.ProofExistence","PA",exact_laver("pa-436/OrdinalAnalysisAdaptersPA436/ProofTheory.lean","paCutFreeExistence")+" / "+exact_laver("pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/CutElimination.lean","boundedCutProofExistence").replace("[✓]","[✓ bounded cuts]"))
evidence("Strength.WitnessBound","PA",exact_laver("pa-436/OrdinalAnalysisAdaptersPA436/ProofTheory.lean","paWitnessBound"))
pra_presentation="pra-436/OrdinalAnalysisAdaptersPRA436.lean"
evidence("Derivation.ImplicitObjectSoundness","PRA",exact_laver(pra_presentation,"allModelSoundness")+" / "+exact_laver(pra_presentation,"standardSoundness").replace("[✓]","[✓ standard]"))
evidence("Derivation.ImplicitObjectCompleteness","PRA",exact_laver(pra_presentation,"allModelCompleteness"))
# Actual complete finite proof syntax for the same ordinary PRA calculus.
pra_cert="pra-436/OrdinalAnalysisAdaptersPRA436/Certificates.lean"
for key,name in {
    "Derivation.CheckerAccepts":"checkerAccepts",
    "Derivation.CheckerRecognizes":"checkerRecognizes",
    "Derivation.CheckerExact":"checkerExact",
    "Derivation.CheckerHostSound":"checkerHostSound",
    "Derivation.MaterializationSound":"materializationSound",
    "Derivation.MaterializationComplete":"materializationComplete",
    "Derivation.DerivationSound":"derivationSound",
    "Derivation.HostCompleteness":"hostCompleteness",
    "Derivation.HostReification":"hostReification",
    "Derivation.LiteralProofExists":"literalProofExists",
    "Derivation.ClosedFormulaMeaning":"closedFormulaMeaning",
    "Derivation.SemanticSoundness":"semanticSoundness",
    "Derivation.FixedModelSoundness":"fixedModelSoundness",
    "Realization.ProofCodec":"proofCodec",
    "Realization.FormulaCodec":"formulaCodec",
    "Realization.JudgmentCodec":"judgmentCodec",
}.items():
    evidence(key,"PRA",exact_laver(pra_cert,name).replace("[✓]","[✓ literal PRA]"))
for key,name in [("Derivation.DerivationSound","consequenceSound"),("Derivation.HostCompleteness","consequenceComplete")]:
    theory[(key,"PRA")] += " / "+exact_laver(pra_cert,name).replace("[✓]","[✓ all models]")
pa_cert = "pa-436/OrdinalAnalysisAdaptersPA436/Certificates.lean"
for key,name in {
    "Derivation.CheckerAccepts":"checkerAccepts",
    "Derivation.CheckerRecognizes":"checkerRecognizes",
    "Derivation.CheckerExact":"checkerExact",
    "Derivation.CheckerHostSound":"checkerHostSound",
    "Derivation.MaterializationSound":"materializationSound",
    "Derivation.MaterializationComplete":"materializationComplete",
    "Derivation.DerivationSound":"derivationSound",
    "Derivation.HostCompleteness":"hostCompleteness",
    "Derivation.HostReification":"hostReification",
    "Derivation.LiteralProofExists":"literalProofExists",
    "Derivation.ImplicitObjectSoundness":"implicitObjectSoundness",
    "Derivation.ClosedFormulaMeaning":"closedFormulaMeaning",
    "Derivation.SemanticSoundness":"semanticSoundness",
    "Derivation.FixedModelSoundness":"fixedModelSoundness",
}.items():
    evidence(key,"PA",exact_laver(pa_cert,name).replace("[✓]","[✓ Hilbert]"))

pa_codecs="pa-436/OrdinalAnalysisAdaptersPA436/Codecs.lean"
for key,name in {
    "Realization.ProofCodec":"proofCodec",
    "Realization.FormulaCodec":"formulaCodec",
    "Realization.JudgmentCodec":"judgmentCodec",
}.items(): evidence(key,"PA",exact_laver(pa_codecs,name).replace("[✓]","[✓ numerical]"))
aca_cert="aca0-436/OrdinalAnalysisAdaptersACA0436/Certificates.lean"
for key,name in {
    "Derivation.CheckerAccepts":"checkerAccepts",
    "Derivation.CheckerRecognizes":"checkerRecognizes",
    "Derivation.CheckerExact":"checkerExact",
    "Derivation.CheckerHostSound":"checkerHostSound",
    "Derivation.MaterializationSound":"materializationSound",
    "Derivation.MaterializationComplete":"materializationComplete",
    "Derivation.DerivationSound":"derivationSound",
    "Derivation.HostCompleteness":"hostCompleteness",
    "Derivation.HostReification":"hostReification",
    "Derivation.LiteralProofExists":"literalProofExists",
    "Derivation.ImplicitObjectSoundness":"implicitObjectSoundness",
    "Derivation.ClosedFormulaMeaning":"formulaMeaning",
    "Derivation.SemanticSoundness":"semanticSoundness",
    "Derivation.FixedModelSoundness":"fixedModelSoundness",
}.items(): evidence(key,"ACA",exact_laver(aca_cert,name).replace("[✓]","[✓ Hilbert]"))
aca_successor="aca0-436/OrdinalAnalysisAdaptersACA0436/SuccessorWF.lean"
for key,name in {
    "Justification.FormulaMeaning":"exactMeaning",
    "Justification.BaseImplication":"implication",
    "Justification.ObjectRelativeWF":"relative",
    "Justification.ImplicitRelativeWF":"implicitRelative",
    "Justification.ImplicationSemantics":"implicationSemantics",
    "Justification.RelativeWellFoundedness":"hostRelative",
}.items(): evidence(key,"ACA",exact_laver(aca_successor,name).replace("[✓]","[✓ successor WF]"))
arrow_floor="arrow-floor-aca-436/OrdinalAnalysisAdaptersArrowFloorACA436/FixedWidthWF.lean"
evidence("Justification.ObjectWF","ACA",exact_laver(arrow_floor,"fixedWidthObjectWF").replace("[✓]","[✓ arrow-floor fixed width]"))
theory[("Justification.FormulaMeaning","ACA")] += " / "+exact_laver(arrow_floor,"fixedWidthMeaning").replace("[✓]","[✓ arrow-floor fixed width]")
evidence("Justification.BaseProof","ACA",exact_laver(arrow_floor,"fixedWidthBaseProof").replace("[✓]","[✓ arrow-floor fixed width]"))
aca_codecs="aca0-436/OrdinalAnalysisAdaptersACA0436/Codecs.lean"
for key,name in {
    "Realization.ProofCodec":"proofCodec",
    "Realization.FormulaCodec":"formulaCodec",
    "Realization.JudgmentCodec":"judgmentCodec",
}.items(): evidence(key,"ACA",exact_laver(aca_codecs,name).replace("[✓]","[✓ numerical]"))
rca_cert="rca0-wkl0-436/OrdinalAnalysisAdaptersRCA0WKL0436/Certificates.lean"
rca_codecs="rca0-wkl0-436/OrdinalAnalysisAdaptersRCA0WKL0436/Codecs.lean"
for col in ["RCA","WKL"]:
    for key,name in {
        "Derivation.CheckerAccepts":"checkerAccepts",
        "Derivation.CheckerRecognizes":"checkerRecognizes",
        "Derivation.CheckerExact":"checkerExact",
        "Derivation.CheckerHostSound":"checkerHostSound",
        "Derivation.MaterializationSound":"materializationSound",
        "Derivation.MaterializationComplete":"materializationComplete",
        "Derivation.DerivationSound":"derivationSound",
        "Derivation.HostCompleteness":"hostCompleteness",
        "Derivation.HostReification":"hostReification",
        "Derivation.LiteralProofExists":"literalProofExists",
        "Derivation.ImplicitObjectSoundness":"implicitObjectSoundness",
        "Derivation.ClosedFormulaMeaning":"formulaMeaning",
        "Derivation.SemanticSoundness":"semanticSoundness",
        "Derivation.FixedModelSoundness":"fixedModelSoundness",
    }.items(): evidence(key,col,exact_laver(rca_cert,name).replace("[✓]","[✓ Hilbert]"))
    for key,name in {
        "Realization.ProofCodec":"proofCodec",
        "Realization.FormulaCodec":"formulaCodec",
        "Realization.JudgmentCodec":"judgmentCodec",
    }.items(): evidence(key,col,exact_laver(rca_codecs,name).replace("[✓]","[✓ numerical]"))
analytic_cert="analytical-436/OrdinalAnalysisAdaptersAnalytical436/HilbertExtension.lean"
analytic_systems="analytical-436/OrdinalAnalysisAdaptersAnalytical436/Systems.lean"
for col,prefix in [("ATR","atr"),("PiCA","pi11")]:
    for key,name in {
        "Derivation.CheckerAccepts":"checkerAccepts",
        "Derivation.CheckerRecognizes":"checkerRecognizes",
        "Derivation.CheckerHostSound":"checkerHostSound",
        "Derivation.MaterializationSound":"materializationSound",
        "Derivation.MaterializationComplete":"materializationComplete",
        "Derivation.DerivationSound":"derivationSound",
        "Derivation.HostCompleteness":"hostCompleteness",
        "Derivation.HostReification":"hostReification",
        "Derivation.LiteralProofExists":"literalProofExists",
        "Derivation.ImplicitObjectSoundness":"implicitObjectSoundness",
        "Derivation.ClosedFormulaMeaning":"formulaMeaning",
        "Derivation.FixedModelSoundness":"fixedModelSoundness",
        "Realization.ProofCodec":"proofCodec",
        "Realization.FormulaCodec":"formulaCodec",
        "Realization.JudgmentCodec":"judgmentCodec",
    }.items(): evidence(key,col,exact_laver(analytic_cert,name).replace("[✓]","[✓ Hilbert]"))
    evidence("Derivation.CheckerExact",col,exact_laver(analytic_systems,prefix+"Checker").replace("[✓]","[✓ Hilbert]"))
    evidence("Derivation.SemanticSoundness",col,exact_laver(analytic_systems,prefix+"Sound").replace("[✓]","[✓ coded model]"))
buchholz_union = "parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteUnion.lean"
evidence("Realization.RawArithmeticDecision","PiCA",exact_laver("parameter-free-readers-436/OrdinalAnalysisAdaptersParameterFree436/FiniteCuts.lean","cutEffective").replace("[✓]","[✓ Buchholz cut]")+" / "+exact_laver(buchholz_union,"countableEffective").replace("[✓]","[✓ finite-index union]"))
evidence("Notation.OrderIsomorphism","PiCA",exact_laver(buchholz_union,"countableProvidesIso").replace("[✓]","[✓ finite-index union]"))
pi11_cut_proof="buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/"
evidence("Justification.ObjectWF","PiCA",exact_laver(pi11_cut_proof+"FixedCutTheorem.lean","finiteCutPi11ObjectWF").replace("[✓]","[✓ fixed Buchholz cut]"))
evidence("Justification.FormulaMeaning","PiCA",exact_laver(pi11_cut_proof+"FixedCutCapability.lean","cutActualMeaning").replace("[✓]","[✓ fixed Buchholz cut]"))
theory[("Justification.ObjectWF","PiCA")] += " / "+exact_laver(pi11_cut_proof+"UObjectCapability.lean","generatedUPi11ObjectWF").replace("[✓]","[✓ generated U cut]")
theory[("Justification.FormulaMeaning","PiCA")] += " / "+exact_laver(pi11_cut_proof+"UObjectCapability.lean","generatedUActualMeaning").replace("[✓]","[✓ generated U cut]")
theory[("Realization.RawArithmeticDecision","PiCA")] += " / "+exact_laver(pi11_cut_proof+"UEffective.lean","uEffective").replace("[✓]","[✓ generated U cut]")
original_history_cap = pi11_cut_proof+"ReadyOriginalHistoryCapability.lean"
original_history_family = pi11_cut_proof+"ReadyOriginalHistoryFamily.lean"
for key, name in [("Justification.ObjectWF","originalTypedHistoryObjectWF"),("Justification.FormulaMeaning","originalHistoryMeaning")]:
    theory[(key,"PiCA")] += " / "+exact_laver(original_history_cap,name).replace("[✓]","[✓ PF typed history]")
evidence("Justification.BaseProof","PiCA",exact_laver(original_history_cap,"originalTypedHistoryObjectWF").replace("[✓]","[✓ PF typed history]"))
evidence("Derivation.ProofFamily","PiCA",exact_laver(original_history_family,"originalTypedHistoryProofFamily").replace("[✓]","[✓ PF typed history]"))
bh_fresh="buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/FreshEffective.lean"
bh_union="buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/UnionInterpretation.lean"
theory[("Notation.OrderIsomorphism","PiCA")] += " / "+exact_laver(bh_union,"countableProvidesOrdinaryIso").replace("[✓]","[✓ ordinary ψ sup]")+" / "+exact_laver("buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/OmegaBoundary.lean","union_eq_full").replace("[✓]","[✓ ψ₀(Ωω)]")
for key in ["Notation.WellFoundedSpec","Notation.OrderIrreflexive","Notation.OrderTransitive","Notation.OrderComparable"]:
    evidence(key,"KP",exact_laver(bh_fresh,"kpProvidesWO").replace("[✓]","[✓ BH]"))
evidence("Realization.RawArithmeticDecision","KP",exact_laver(bh_fresh,"kpProvidesEffective").replace("[✓]","[✓ BH]"))
evidence("Notation.OrderIsomorphism","KP",exact_laver(bh_fresh,"freshNumericOrdinalIso").replace("[✓]","[✓ ordinary ψ]"))
for key in ["Notation.FundamentalSequence","Notation.FundamentalBelow","Notation.FundamentalIncreasing","Notation.FundamentalCofinal"]:
    evidence(key,"KP",exact_laver(bh_fresh,"kpProvidesFundamental").replace("[✓]","[✓ BH]"))

for key in ["Notation.FundamentalSequence","Notation.FundamentalBelow","Notation.FundamentalIncreasing","Notation.FundamentalCofinal"]:
    evidence(key,"PiCA",exact_laver(buchholz_union,"countableProvidesFundamental").replace("[✓]","[✓ finite-index union]"))
pa_semantics = "pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Notation.lean"
pa_fund = "pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/Fundamental.lean"
for col,iso,fund in [
    ("PA","e0ProvidesIso","e0ProvidesFundamental"),
    ("ACA","aca0ProvidesIso","aca0ProvidesFundamental"),
    ("RCA","rca0ProvidesIso","rca0ProvidesFundamental"),
    ("WKL","wkl0ProvidesIso","wkl0ProvidesFundamental")]:
    evidence("Notation.OrderIsomorphism",col,exact_laver(pa_semantics,iso).replace("[✓]","[✓ CNF]"))
    for key in ["Notation.FundamentalSequence", "Notation.FundamentalBelow", "Notation.FundamentalIncreasing", "Notation.FundamentalCofinal"]:
        evidence(key,col,exact_laver(pa_fund,fund).replace("[✓]","[✓ CNF]"))

for col in ["PA","ACA"]:
    for key in ["Notation.NotationOperation","Notation.NotationOperationDomain","Notation.NotationOperationValue"]:
        evidence(key,col,exact_laver(pa_semantics,"addOperation").replace("[✓]","[✓ +]")+" / "+exact_laver(pa_semantics,"omegaPowOperation").replace("[✓]","[✓ ω^]"))
# Exact initial segments and operations on the original CNF carrier, independent
# of any proof compilation or object-theoretical well-ordering assertion.
pa_intrinsic="pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/IntrinsicCNF.lean"
for col in ["PA","ACA"]:
    evidence("Notation.IntrinsicOperatorGeneration",col,exact_laver(pa_intrinsic,"intrinsic").replace("[✓]","[✓ CNF grammar]"))
    evidence("Notation.SymbolicComparison",col,exact_laver(pa_intrinsic,"omegaPlusFinite").replace("[✓]","[✓ ω+n<ω²]"))
    theory[("Notation.OrderIsomorphism",col)] += " / "+exact_laver(pa_intrinsic,"canonicalIso").replace("[✓]","[✓ canonical terms]")
evidence("Justification.ObjectOperatorPreservation","ACA",exact_laver("aca0-wop-436/OrdinalAnalysisAdaptersACA0WOP436/Dictionary.lean","preservationDictionary").replace("[✓]","[✓ ω^X]"))
pa_conventional="pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/ConventionalCNF.lean"
for col in ["PA","ACA"]:
    evidence("Notation.FirstOrderOrdinalSemantics",col,exact_laver(pa_conventional,"firstOrderOrdinalSemantics").replace("[✓]","[✓ ordinary 0,+,ω^]"))
    evidence("Calibration.FirstOrderLeastClosure",col,exact_laver(pa_conventional,"epsilonLeastClosure").replace("[✓]","[✓ ε₀]"))
    evidence("Operator.GroundBasisExpansion",col,exact_laver(pa_conventional,"doubledExpansion").replace("[✓]","[✓ derived op]"))
pa_towers="pa-mathlib-436/OrdinalAnalysisAdaptersPAMathlib436/TowerExhaustion.lean"
for col in ["PA","ACA"]:
    evidence("Notation.InitialSegmentExhaustion",col,exact_laver(pa_towers,"e0TowerExhaustion"))
for col in ["RCA","WKL"]:
    evidence("Notation.InitialSegmentExhaustion",col,exact_laver(pa_towers,"omegaOmegaExhaustion"))
    for key in ["Notation.NotationOperation","Notation.NotationOperationDomain","Notation.NotationOperationValue"]:
        evidence(key,col,exact_laver(pa_towers,"omegaOmegaAddOperation").replace("[✓]","[✓ +]")+" / "+exact_laver(pa_towers,"omegaOmegaPowerOperation").replace("[✓]","[✓ ω^n]"))
for key in ["Notation.NotationOperationDomain","Notation.NotationOperationValue"]:
    evidence(key,"ATR",exact_laver(veblen,"gammaVeblenOperation").replace("[✓]","[✓ Veblen]")+" / "+exact_laver(veblen_fund,"gammaSuccessorOperation").replace("[✓]","[✓ succ]"))
evidence("Resource.StaticWidth","Clock",paper(UNIFIED+"#L1683"))
reflection="controlled-reflection-436/ControlledReflectionCapabilities.lean"
evidence("Strength.IndependenceSpec","Clock",exact_laver(reflection,"gradeIndependence").replace("[✓]","[✓ grade]")+" / "+exact_laver(reflection,"unionIndependence").replace("[✓]","[✓ union]"))
evidence("Justification.FormulaMeaning","Clock",exact_laver(reflection,"numericalPi2Meaning").replace("[✓]","[✓ PR numerical]"))
evidence("Derivation.ProofFamily","Clock",exact_laver(reflection,"nextProofFamily").replace("[✓]","[✓ next sort]")+" / "+exact_laver(reflection,"implicationProofFamily").replace("[✓]","[✓ implication]")+" / "+exact_laver(reflection,"widthProofFamily").replace("[✓]","[✓ width]"))
for key in ["Derivation.LiteralObjectDerivation","Justification.LiteralArithmeticDescent"]:
    evidence(key,"Clock",paper("https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/notes/logic/arithmetic-clock-calibration/operational-ordinal-analysis/formalization/original-seed-pra-recoder/StockSponsorPRARecodeFinal.lean#L41"))
    if key=="Derivation.LiteralObjectDerivation":
        theory[(key,"Clock")] += " / "+exact_laver(reflection,"controlledNextSort").replace("[✓]","[✓ next sort]")+" / "+exact_laver(reflection,"controlledConsistencyImplication").replace("[✓]","[✓ consistency implication]")+" / "+exact_laver(reflection,"controlledAbsoluteThreshold").replace("[✓]","[✓ fixed-grade threshold]")+" / "+exact_laver(reflection,"controlledFixedWidth").replace("[✓]","[✓ fixed width]")
    else:
        theory[(key,"Clock")] += " / "+exact_laver(reflection,"arithmeticDescent").replace("[✓]","[✓ canonical PRA]")
    evidence(key,"Laver",paper(PUBLIC+"laver-arithmetic-bridge/GraphMarkerOriginalDirect.lean#L44"))
    if key == "Derivation.LiteralObjectDerivation":
        canonical_collapse = "../finite-order-collapsing-arithmetic/FiniteOrderCollapsingArithmetic/ClockNativeChecker.lean"
        evidence(key,"Collapse",paper(PUBLIC+"finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRAGeometryProtocol.lean#L85")+" / "+exact_laver("../finite-order-collapsing-original/FiniteOrderCollapsingOriginal/Original.lean","originalClockCollapse").replace("[✓]","[✓ original]")+" / "+exact_laver(canonical_collapse,"fixedCollapse").replace("[✓]","[✓ canonical]")+" / "+exact_laver(canonical_collapse,"unionCollapse").replace("[✓]","[✓ union]"))
    else:
        evidence(key,"Collapse",exact_laver("../finite-order-collapsing-original/FiniteOrderCollapsingOriginal/Original.lean","originalClockCollapse").replace("[✓]","[✓ original formula]")+" / "+exact_laver("collapse-arithmetic-436/OrdinalAnalysisAdaptersCollapseArithmetic436/CanonicalPRA.lean","arithmeticDescent").replace("[✓]","[✓ canonical PRA]"))
# All seven are exact projections of the selected real order-isomorphism,
# not extra rank/calibration claims or inferred recursive realizations.
for col, witness in [
    ("PA",exact_laver(pa_semantics,"e0ProvidesIso").replace("[✓]","[✓ CNF interval]")),
    ("ACA",exact_laver(pa_semantics,"aca0ProvidesIso").replace("[✓]","[✓ CNF interval]")),
    ("RCA",exact_laver(pa_semantics,"rca0ProvidesIso").replace("[✓]","[✓ CNF interval]")),
    ("WKL",exact_laver(pa_semantics,"wkl0ProvidesIso").replace("[✓]","[✓ CNF interval]")),
    ("ATR",exact_laver(veblen,"gammaIso").replace("[✓]","[✓ Veblen interval]")),
    ("PiCA",exact_laver(bh_union,"countableProvidesOrdinaryIso").replace("[✓]","[✓ finite-index union]")),
    ("KP",exact_laver(bh_fresh,"freshNumericOrdinalIso").replace("[✓]","[✓ BH interval]")),
    ("Laver",exact_concrete("chartHistoryIso").replace("[✓]","[✓ fixed chart]")),
    ("Collapse",exact_laver(marker_adapter,"markerProvidesIso").replace("[✓]","[✓ fixed marker]")),
]:
    for key in ["Notation.StrictEmbedding","Notation.HostEmbeddingExists","Notation.CofinalEmbedding","Notation.MapInjective","Notation.ComparisonPreserved","Notation.ComparisonReflected","Notation.MapCofinal"]:
        if (key,col) not in theory:
            evidence(key,col,witness)

# Scope-specific components are separate profiles, not extrapolated to the
# entire operational proof controller or used to infer the PRA claims.
components={}
def component(key,col,val):
    if key not in ids or col not in ("Stock","Guarded","Editor","Wallet","Paid","NativeChart","Goodstein","SimpleAggregate","FixedExtraACA","PureAggregate","FullBuchholz","OrbitPositions","ReflectionTower"):
        raise SystemExit(f"orphan component evidence: {key}, {col}")
    if (key,col) in components:
        raise SystemExit(f"duplicate component evidence: {key}, {col}")
    components[(key,col)]=val
for key,val in {
    "Derivation.CheckerAccepts":local("Source.finiteCheckerSound"),
    "Derivation.CheckerRecognizes":local("Source.finiteCheckerComplete"),
    "Derivation.ObjectProof":public_local(source,"checkedFinite"),
}.items(): component(key,"Stock",val)
for key,val in {
    "Reduction.CompilerExactDomain":local("Guarded.stockDomain"),
    "Reduction.CompilerOutputSound":local("Guarded.stockOutput"),
    "Derivation.ProofTransformation":public_local(guarded,"admittedNormalization"),
}.items(): component(key,"Guarded",val)
for key,val in {
    "Reduction.CompilerExactDomain":local("Editor.editDomain"),
    "Reduction.CompilerOutputSound":local("Editor.editOutput"),
}.items(): component(key,"Editor",val)
component("Resource.HistoryCostUpper","Wallet",local("Wallet.historyUpper"))
component("Reduction.RootedAccessibility","Wallet",public_local(account,"fundedRoot"))
for key,val in {
    "Notation.WellFoundedSpec":public_local(paid,"markWF"),
    "Reduction.DescentSpec":public_local(paid,"dialDescent"),
    "Notation.LegalCheckExact":local("Paid.legal"),
    "Notation.ComparisonCheckExact":local("Paid.compare"),
    "Notation.OrderIrreflexive":local("Paid.irrefl"),
    "Realization.TypedLegalityProgram":local("Paid.typedLegal"),
    "Realization.TypedComparisonProgram":local("Paid.typedCompare"),
    "Reduction.DescentLegal":local("Paid.descentLegal"),
    "Reduction.DescentStrict":local("Paid.descentStrict"),
}.items(): component(key,"Paid",val)

component("Calibration.CutExhaustion","NativeChart",exact_concrete("cutExhaustion"))
aggregate_numeric="aggregate-436/OrdinalAnalysisAdaptersAggregate436/NumericReceiptNotation.lean"
for key in ["Realization.RawArithmeticDecision","Notation.WellFoundedSpec","Notation.OrderIrreflexive","Notation.OrderTransitive","Notation.OrderComparable"]:
    component(key,"PureAggregate",exact_laver(aggregate_numeric,"actualStageNumericNotation").replace("[✓]","[✓ emitted stage]"))
    components[(key,"PureAggregate")] += " / "+aggregate_notation
for key in ["Calibration.SupremumCalibration","Calibration.SupremumUpperBound","Calibration.SupremumLeast"]:
    component(key,"PureAggregate",aggregate_calibration)
component("Justification.ObjectWF","PureAggregate",aggregate_object_wf)
component("Justification.FormulaMeaning","PureAggregate",aggregate_meaning)
component("Notation.InitialSegmentExhaustion","PureAggregate",aggregate_witness("exactPerGradeCuts","Zₖ cuts"))
component("Notation.AggregateOperatorGeneration","PureAggregate",exact_laver(semantic_aggregate,"generationDictionary"))

component("Realization.RawProofCheck","FixedExtraACA",exact_laver("aca0-mathlib-436/OrdinalAnalysisAdaptersACA0Mathlib436/FixedChecker.lean","rawProofCheck").replace("[✓]","[✓ literal PR]"))
goodstein="goodstein-mathlib-436/OrdinalAnalysisAdaptersGoodsteinMathlib436/Capabilities.lean"
for key,name in {
    "Reduction.DescentSpec":"providesDescent",
    "Reduction.DescentLegal":"descentLegal",
    "Reduction.DescentStrict":"descentStrict",
    "Reduction.RootedAccessibility":"rootedAccessibility",
}.items(): component(key,"Goodstein",exact_laver(goodstein,name))

simple_aggregate="aggregate-436/OrdinalAnalysisAdaptersAggregate436/SimpleProfile.lean"
for key,name in {
    "Notation.AggregateOperatorGeneration":"generationDictionary",
    "Notation.WellFoundedSpec":"hostWF",
    "Notation.InitialSegmentExhaustion":"initialCuts",
}.items(): component(key,"SimpleAggregate",exact_laver(simple_aggregate,name))

full_buchholz="buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/"
component("Notation.WellFoundedSpec","FullBuchholz",exact_laver(full_buchholz+"FullNumericOrder.lean","fullProvidesWO"))
component("Realization.RawArithmeticDecision","FullBuchholz",exact_laver(full_buchholz+"FullNumericOrder.lean","fullProvidesEffective"))
component("Notation.OrderIsomorphism","FullBuchholz",exact_laver(full_buchholz+"FullPaddedOrder.lean","fullProvidesOrdinaryIso"))
components[("Notation.OrderIsomorphism","FullBuchholz")] += " / "+exact_laver("buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/CombinedOrdinary.lean","fixedOrdinaryIso").replace("[✓]","[✓ U+1+J fixed cut]")
components[("Notation.OrderIsomorphism","FullBuchholz")] += " / "+exact_laver("buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/MasterOrdinary.lean","masterOrdinaryIso").replace("[✓]","[✓ diagonal master cut]")+" / "+exact_laver("buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/FixedSeparatorRank.lean","fixedPrefixIso").replace("[✓]","[✓ exact separator interval]")
components[("Notation.OrderIsomorphism","FullBuchholz")] += " / "+exact_laver("buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/GradeOrdinary.lean","gradeOrdinaryIso").replace("[✓]","[✓ all-width grade]")
full_buchholz_source="buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/FullCapability.lean"
component("Justification.ObjectWF","FullBuchholz",exact_laver(full_buchholz_source,"fullObjectWF").replace("[✓]","[✓ literal Z₂]"))
component("Justification.BaseProof","FullBuchholz",exact_laver(full_buchholz_source,"fullObjectWF").replace("[✓]","[✓ literal Z₂]"))
component("Justification.FormulaMeaning","FullBuchholz",exact_laver(full_buchholz_source,"fullMeaning"))
combined_buchholz_source="buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/HenkinCombinedCapability.lean"
for key,name in [("Justification.ObjectWF","combinedObjectWF"),("Justification.BaseProof","combinedObjectWF"),("Justification.FormulaMeaning","combinedMeaning")]:
    components[(key,"FullBuchholz")] += " / "+exact_laver(combined_buchholz_source,name).replace("[✓]","[✓ U+1+J finite Zₖ cut]")
    components[(key,"FullBuchholz")] += " / "+exact_laver("buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/HenkinMasterCutCapability.lean", "masterObjectWF").replace("[✓]","[✓ diagonal master finite cut]")
    if key in ("Justification.ObjectWF","Justification.BaseProof"):
        components[(key,"FullBuchholz")] += " / "+exact_laver("buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/HenkinWideGradeNumeric.lean", "gradeObjectWF").replace("[✓]","[✓ full grade, one extra sort]")

orbit_positions="orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/PositionCapabilities.lean"
for key in ["Notation.OrderIsomorphism","Notation.StrictEmbedding","Notation.HostEmbeddingExists","Notation.CofinalEmbedding","Notation.MapInjective","Notation.ComparisonPreserved","Notation.ComparisonReflected","Notation.MapCofinal"]:
    component(key,"OrbitPositions",exact_laver(orbit_positions,"EffectiveIndex.positionIsomorphism"))
for key in ["Notation.LegalCheckExact","Notation.ComparisonCheckExact"]:
    component(key,"OrbitPositions",exact_laver(orbit_positions,"EffectiveIndex.positionDecisionOps"))
orbit_fund="orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/CollapseFundamental.lean"
for key in ["Notation.FundamentalSequence","Notation.FundamentalBelow","Notation.FundamentalIncreasing","Notation.FundamentalCofinal"]:
    component(key,"OrbitPositions",exact_laver(orbit_fund,"collapseFundamentalSequences"))
orbit_machine="orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/UniformMachineCapability.lean"
orbit_dict="orbit-positions-436/OrdinalAnalysisAdaptersOrbitPositions436/MachineDictionaries.lean"
component("Realization.ComputationDeterministic","OrbitPositions",exact_laver(orbit_machine,"actualRecursiveMachineDeterministic"))
component("Realization.GraphFunctionRealization","OrbitPositions",exact_laver(orbit_dict,"branchMachineDictionary").replace("[✓]","[✓ branch]")+" / "+exact_laver(orbit_dict,"tagSequenceDictionary").replace("[✓]","[✓ sequence]"))
component("Realization.EffectiveEmbedding","OrbitPositions",exact_laver(orbit_dict,"positionEmbeddingMachine"))
orbit_ord="orbit-positions-buchholz-436/OrdinalAnalysisAdaptersOrbitPositionsBuchholz436/OrdinaryCapabilities.lean"
for key in ["Notation.OrderIsomorphism","Notation.StrictEmbedding","Notation.HostEmbeddingExists","Notation.CofinalEmbedding","Notation.MapInjective","Notation.ComparisonPreserved","Notation.ComparisonReflected","Notation.MapCofinal"]:
    components[(key,"OrbitPositions")] += " / "+exact_laver(orbit_ord,"rawOrdinaryDictionary").replace("[✓]","[✓ ordinary ψ interval]")
for key in ["Notation.WellFoundedSpec","Notation.OrderIrreflexive","Notation.OrderTransitive","Notation.OrderComparable"]:
    component(key,"OrbitPositions",exact_laver(orbit_ord,"rawOrdinaryWellOrdered").replace("[✓]","[✓ ordinal tags]") )
orbit_stage="buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/GeneralIterationCapability.lean"
component("Justification.ObjectWF","OrbitPositions",exact_laver(orbit_stage,"literalStageObjectWF").replace("[✓]","[✓ finite G stages, Z₂]"))
component("Justification.BaseProof","OrbitPositions",exact_laver(orbit_stage,"literalStageObjectWF").replace("[✓]","[✓ finite G stages, Z₂]"))
component("Justification.FormulaMeaning","OrbitPositions",exact_laver(orbit_stage,"literalStageMeaning").replace("[✓]","[✓ finite G stages]"))
component("Strength.ReflectionProgression","ReflectionTower","[✓ actual program-totality reflection](reflection-progression-436/OrdinalAnalysisAdaptersReflectionProgression436/UniversalProgression.lean#L96)")
headers=["PRA","PA","RCA","WKL","ACA","ATR","PiCA","PiCABI","KP","Clock","Laver","Collapse"]

# Source-verified supplemental cells are kept separate from the earlier
# manifest so that later regeneration cannot erase a published witness or
# a typed refutation. A cell may contain distinct positive and negative scopes.
supplement = ROOT / "CAPABILITY_EVIDENCE.tsv"
if supplement.exists():
    seen = set()
    for record in supplement.read_text().splitlines():
        if not record or record.startswith("#"):
            continue
        key, col, mark = record.split("\t", 2)
        assert key in ids and col in headers and (key, col) not in seen, record
        assert any(sign in mark for sign in ("✓", "●", "✗")), record
        theory[key, col] = mark
        seen.add((key, col))

# Each scoped row records the exact named Lean dictionary selected by an
# independently checked typed request. Choose one representative for a previously
# unpopulated cell, preferring theory over component over benchmark. Preserve
# the previous positive and scoped negative marks. The complete index records
# all alternative scopes, not merely the representative displayed here.
scoped_index = ROOT / "SCOPED.md"
if scoped_index.exists():
    profile_names = dict(zip(
        ["PRA", "PA ε₀", "RCA₀", "WKL₀", "ACA₀", "ATR₀", "Π¹₁-CA₀", "Π¹₁-CA+BI",
         "KP (BH)", "Zₖ clock", "Zₖ Laver", "Zₖ collapse"], headers, strict=True))
    candidates = {}
    domain = ""
    for line in scoped_index.read_text().splitlines():
        if line.startswith("## "):
            domain = line[3:]
        if not line.startswith("| ["):
            continue
        parts = line.split(" | ")
        assert len(parts) == 4, line
        atom = re.match(r"^\| \[([^]]+)\]", parts[0])
        subject = re.match(r"^\*\*(benchmark|component|theory) · (host|numeric|machine)( · named base)?\*\*", parts[2])
        link = re.search(r"\]\(([^)]+)\)", parts[3])
        assert atom and subject and link, line
        key = domain + "." + atom[1]
        assert key in ids, key
        path = link[1].split("#")[0]
        assert (ROOT / path).is_file(), path
        for profile in parts[1].split(", "):
            if profile not in profile_names:
                continue
            col = profile_names[profile]
            priority = ({"benchmark": 1, "component": 2, "theory": 3}[subject[1]], bool(subject[3]))
            candidate = (priority, f"[✓ {subject[1]}]({link[1]})")
            if (key, col) not in candidates or candidate[0] > candidates[key, col][0]:
                candidates[key, col] = candidate
    for pair, (_, mark) in candidates.items():
        old = theory.get(pair)
        if old is None:
            theory[pair] = mark
        elif "✓" not in old:
            theory[pair] = old + " / " + mark

out=["# Individually named ordinal-analysis capabilities",
    "",
    f"**{len(rows)} individually listed contracts.** The names below are relative to the common Lean prefix `OrdinalAnalysis.Capability.`; e.g. `Notation.FundamentalSequence` means the actual symbol `OrdinalAnalysis.Capability.Notation.FundamentalSequence`. The headings are navigational, not composite yes/no contracts.",
    "",
    "[✓](#scopes-and-parameters) = exact Lean witness at the linked declaration (either a law/proof or a typed data witness, as specified by its capability). [●](#scopes-and-parameters) = paper-level or directly matching mathematical/source evidence at the stated scope, not a new adapter. — = not assessed or not populated; it is **not** an unsolved-problem mark. N/A = no such protocol has been fixed. **✗** = refuted at the stated parameters; see [scoped obstructions](OBSTRUCTIONS.md). Generic projection lemmas and toy examples are not theory instances.",
    "",
    "**[Complete capability guide](CAPABILITY_GUIDE.md):** purpose, exact parameters and Lean definitions for every individually named contract.",
    "",
    "See [the mathematical / implementation / protocol classification](CAPABILITY_CATEGORIES.md), [proved capability obstructions](OBSTRUCTIONS.md) for requirements that are impossible at specified parameters, and [coverage assessment](COVERAGE_ASSESSMENT.md) for parameter-dependent estimates. Neither is a primary checkmark.",
    "",
    *(["**[Typed scope index](SCOPED.md):** exact benchmark, component and theory requests, with a Lean-backed lookup command.", ""] if scoped_index.exists() else []),
    "## Normalized profile comparison",
    "",
    "Jump to any domain: " + " · ".join(f"[{d}](#{d.lower()})" for d in dict.fromkeys(x.split(".")[0] for x in ids)),
]
previous=None
for full,n,module,line in rows:
    domain=full.split(".")[0]
    if domain!=previous:
        out += ["",f"### {domain}","",
                f"{sum(x.startswith(domain+'.') for x in ids)} independent IDs in this domain.","",
                "| Capability ID | PRA | PA ε₀ | RCA₀ | WKL₀ | ACA₀ | ATR₀ | Π¹₁-CA₀ | Π¹₁-CA+BI | KP (BH) | Zₖ clock | Zₖ Laver | Zₖ collapse |",
                "|---|"+"---:|"*len(headers)]
        previous=domain
    link=f"[{full}](../ordinal-analysis/OrdinalAnalysis/{module}#L{line})"
    cells=[]
    for col in headers:
        mark=theory.get((full,col))
        if mark is None:
            # Bare conventional notations do not specify a live oracle or
            # interactive reduction. Mark only clearly inapplicable protocols.
            inactive=col in ["PRA","PA","RCA","WKL","ACA","ATR","PiCA","PiCABI","KP","Collapse"] and (
                full.startswith("Reduction.LimitChild") or full in ("Reduction.LimitReplyLegal","Strategy.StrategyOptimality","Strategy.StrategyRanks","Strategy.StrategyLowerBound"))
            mark="N/A" if inactive else "—"
        cells.append(mark)
    out.append("| "+link+" | "+" | ".join(cells)+" |")
out += ["","## Cross-cutting reading-strategy evidence",
    "",
    "Article 5 characterizes the intrinsic information cost of finding a failure of descent in a well-order. It is not a fourth ordinal-analysis profile. The following results concern the independently specified reading problem; they are not credited to the three finite-order analyses until a corresponding transfer or exact instance has been proved. Checkmarks below are actual ordinary ordinal rank and optimality instances on arbitrary infinite numerical well-orders, for finite-batch requests and the singleton-query subfamily. The oracle-relative effective-subfamily theorem is still separately scoped.",
    "",
    "| Capability ID | Mathematical evidence |",
    "|---|---|",
]
for full,n,module,line in rows:
    if full not in reading_evidence: continue
    link=f"[{full}](../ordinal-analysis/OrdinalAnalysis/{module}#L{line})"
    out.append("| "+link+" | "+reading_evidence[full]+" |")
out += ["","## Checked component profiles",
    "",
    "These are deliberately separate from the full finite-order analyses. The ACA₀ + fixed extra axiom component has an exact all-raw-input literal PR checker for each fixed extra formula; its chosen checked code uses host choice, not a uniform materialized constant. The pure aggregate stage/cut component has actual emitted-stage and fixed-prefix numerical receipt notations (all natural codes, host WF, exact PR ABI), exact fixed-grade and grade-union rank calibration, and literal named Zₖ proofs for each fixed stage and prefix with the exact WO formula meaning. These are grade-local cuts: the union calibration is an ordinal supremum, not a proof of a single-master initial-grade hierarchy or a uniform object proof of the union. The full ω-index Buchholz component is an actual conventional all-index syntax (including the ω tag), exact ordinary interval, literal PR validity/comparison and same-type all-N padded comparator. The exact all-natural padded comparator now has a literal accepted Stock Z₂ well-ordering proof and its independent ordinary type lies strictly below α₂. The actual combined U+separator+finite clock J width-prefix has its own literal same-sort Zₖ well-ordering proof, original raw formation and strict BH comparison laws, exact formula meaning, and exact host isomorphism to the least ordinary collapse image. Finite diagonal master cuts have the analogous exact dictionary. The full single-grade all-width J comparator has a literal proof with one extra source sort, an exact ordinary least-collapse isomorphism, and [exhaustion by actual coherent numerical width cuts](buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/GradeOrdinary.lean). The [hereditary fixed and master cut recoders](buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/CombinedCutRecode.lean) are actual executable Lean functions on the original numerical syntax, with exact equality to coherent initial embeddings on admitted terms, not yet materialized PR or recursive-machine indices. The F tail remains a separate construction: [literal grade-zero Stock upper](buchholz-finite-order-436/OrdinalAnalysisAdaptersBuchholzFiniteOrder436/HenkinCostStockCut.lean) concerns a safe prefix superset with strict canonical leaf embedding, rather than order equality. The [literal coded omega-model ⇒ native Goodstein termination theorem](goodstein-mathlib-436/OrdinalAnalysisAdaptersGoodsteinMathlib436/LiteralOmegaGoodstein.lean) is checked in ACA₀, not an external uniform well-ordering assertion. This is not a proof of well-foundedness of all higher-grade reader orders. The recursive structural positions component has exact recursive forward/inverse/admissibility maps for zero, one, sums, generalized collapses and orbits with jointly recursive inputs. Its target comparison is literal PR. The actual raw iterative collapse now has coherent, jointly recursive fundamental sequences and a real independent deterministic recursive-machine computation dictionary for branches and exact embeddings. Chosen machine indices are exact witnesses, not a uniform executable compiler from hypotheses of recursive tag families. For an actual ordinal tag isomorphism the raw countable term order has an exact ordinary Buchholz interval and host well-foundedness; For the actual finite iterates of G from the omega seed, the literal padded numerical comparator also has a same-sort Z₂ ObjectWF witness for every fixed stage; its exact original ordinal value strictly increases and lies below α₂ by [omegaGIterate_lt_Z2](orbit-positions-buchholz-finite-order-436/OrdinalAnalysisAdaptersOrbitPositionsBuchholzFiniteOrder436/GeneralIterationCalibration.lean). This is proof existence, not a uniform PR proof printer or a typed G implementation. No arbitrary higher-type evaluator is asserted. The simple aggregate is a genuine simply typed semantic operator grammar with joins and iterated Orbit (host order embeddings and entire stage-union WF), not the full impredicative grammar. E.g. a checked guarded cut-free compiler does not on its own establish all-runtime reduction, arbitrary optimality, or literal PRA descent.",
    "",
    "| Capability ID | Stock source admission | Guarded target | Caller-selected editor | Funded wallet | Paid script/dial | Native chart | Goodstein run | Simple aggregate | ACA₀ + fixed extra axiom | Pure aggregate stage/cut | Full ω-index Buchholz | Structural positions | Canonical ACA₀ reflection tower |",
    "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
]
for full,n,module,line in rows:
    if not any(k[0]==full for k in components): continue
    link=f"[{full}](../ordinal-analysis/OrdinalAnalysis/{module}#L{line})"
    out.append("| "+link+" | "+" | ".join(components.get((full,c),"—") for c in ["Stock","Guarded","Editor","Wallet","Paid","NativeChart","Goodstein","SimpleAggregate","FixedExtraACA","PureAggregate","FullBuchholz","OrbitPositions","ReflectionTower"])+" |")
out += ["","## Operational dictionaries (opt-in)",
    "",
    "The capability itself is a Lean type, not a string or a lookup result. Some capability witnesses supply algorithms or other data; some supply only propositions. The thin [Adapters API](../ordinal-analysis/OrdinalAnalysis/Adapters.lean) uses an explicitly selected, dependent profile and a local typeclass dictionary. The entries below link actual dictionaries and their operation checks; they are not extra capability IDs or global instances.",
    "",
    "| Operation | Selected concrete profile | Actual dictionary | Checked invocation |",
    "|---|---|---|---|",
    "| compare | graded-clock literal rootless numeric order | "+local("Clock.rootlessDictionary")+" | "+local("Clock.compare_dictionary_exact")+" (explicit and local-instance calls both evaluated) |",
    "| compile | guarded signed cut-free source compiler | "+local("Guarded.compilerDictionary")+" | "+local("Guarded.compile_dictionary")+" (explicit and local-instance calls both evaluated) |",
    "| fundamental | PA / ACA₀ CNF, RCA₀ / WKL₀ cuts, conventional Buchholz finite-index union | "+exact_laver(pa_fund,"e0ProvidesFundamental")+" / "+exact_laver(buchholz_union,"countableProvidesFundamental")+" | checked dictionaries |",
    "| translate | no concrete calculus translation dictionary registered through this façade yet | — | typed input contract available |",
    "| produceProof | no concrete uniform proof family registered through this façade yet | — | requires data, not proof existence |",
    "| selectExact | fixed-grade and union native typed reader names | "+theory[("Calibration.ExactRankSelector","Clock")]+" | executable Lean term selection, host rank dictionary |",
    "",
    "The [source-transport mechanism](../ordinal-analysis/TRANSPORT.md) reuses actual machine operations and laws along a supplied source translation and an explicitly retained runtime policy. Eleven new individually listed transport assumptions are unscored for actual theories until a concrete bridge is installed. The checked examples are toy profiles, not PA or higher-order arithmetic witnesses.",
    "",
    "The evaluated rootless numeric comparison has a proved equivalence to the pre-existing mathematical relation; compile uses the admitted proof of 0=0 at source ceiling 2. A Lean Type-valued dictionary can still be noncomputable: the existing clock typedLegal and typedCompare are noncomputable records witnessing actual typed-program data and its laws, not the separately executable rootlessDictionary above. These executions test the actual selected algorithms; they do not automatically confer PR syntax, raw-code correctness, or weak-base proof materialization.",
    "",
]
out += ["","## Scopes and parameters",
    "",
    "- **Theory/profile.** PRA means the free-variable quantifier-free calculus and exact arbitrary-model semantics. Its typed finite proof checker is sound and complete against the original derivability relation, with executable canonical serialization and inverse of proofs, formulas and judgments. The all-natural raw checker rejects malformed codes and its exact agreement with the accepted proof relation is checked; a literal PR ABI program certificate and uniform proof printer remain separate. PA means the ordinary classical first-order theory and conventional ε₀ analysis; the five subsystem ordinals are the usual standard reverse-mathematical conventions, not full induction variants. The ✓ Hilbert PA cells refer to the existing classical PA object calculus and actual finite certificate checker (semantic soundness for the standard arithmetic model under every valuation; host proof reification uses choice, not a PR printer). The corresponding ACA₀ cells use the actual arithmetic-comprehension Hilbert calculus, exact literal proof certificate syntax and coded omega-model soundness, not a claim of completeness for coded-model truth. The qualified ✓ CNF cells are actual primitive-recursive classical CNF notation contracts for PA, ACA₀, RCA₀ and WKL₀, not object-theory calibration theorems. The ✓ Veblen cells concern the exact Γ₀ finite Veblen normal forms with literal PR legality/comparison, PR fundamental sequences and stage tower, and verified initial exhaustion; not ATR₀ object derivability. The qualified ✓ Buchholz cells check the actual finite conventional cuts and their finite-index countable union; the countable union now has an exact independent ordinary interpretation as the supremum of finite ψ benchmarks. The finite-index supremum is now exactly the independently defined full-alphabet ψ₀(Ωω) by [union_eq_full](buchholz-mathlib-436/OrdinalAnalysisAdaptersBuchholzMathlib436/OmegaBoundary.lean); every positive finite conventional cut and every generated finite U cut now have literal Pi11-CA0 ObjectWF certificates, exact formula meaning, and effective notation; the all-reader upper and full object-theory calibration remain separate. The KP (BH) column uses the independently defined ordinary Bachmann–Howard collapse and the proven exact effective interval isomorphism, not a formalized literal KP proof calculus or a new object-KP calibration theorem. The Π¹₁-CA+BI column is the distinct literal Hilbert calculus with bar induction and textbook Buchholz licensed infinitary reductions: the reduction well-foundedness mark concerns the actual T₀ reduction relation, not a linear notation order; proof existence and witness bounds are actual source-theory results, not a blanket Π¹₁-CA₀ calibration. The qualified ✓ PF host cells concern the actual parameter-free reader of Article 6 (ambient WF and exact literal PR numerical presentation). The literal mixed-variance s+1, m+1, and longest-dependency-chain h+1 source banks and strict labels, and [all three associated ordinary rank upper bounds](../parameter-free-readers/rank-adapter/ParameterFreeReadersRank/GroupedRank.lean), are checked. For every closed original parameter-free reader with an actual typing derivation and every primitive-recursive ternary operator, the [literal Π¹₁-CA₀ object-WF dictionary](buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/ReadyOriginalHistoryCapability.lean#L27) proves well-foundedness of its exact padded history comparator on all natural-number codes. The [proof family](buchholz-pi11-proof-436/OrdinalAnalysisAdaptersBuchholzPi11Proof436/ReadyOriginalHistoryFamily.lean#L15) supplies existence of accepted Hilbert certificates, indexed by the program, term, type and actual typing derivation. The dictionary selects proof data noncomputably; neither an executable or primitive-recursive proof printer nor cofinal calibration of the whole theory follows. Zₖ means the stated full finite-order arithmetic with k≥2 and its finite-proof union; the three columns distinguish the graded clock, native Laver quotient, and derived collapsing notation. The physical chart calibration checks the actual finite-width and union ranks using the established fair source/reader spectrum, separately from the independent visible chart calibration. The independent well-ordering demand game is recorded separately as cross-cutting capability evidence.",
    "- **Weak base.** For comparable numerical descent, proof-checking, and consistency reduction the default object base is first-order **PRA**, with exact arities/codes, source acceptance, literal numeric comparator and quantified/free-variable convention fixed. A checked result relative to ZFC, ACA₀, or another base is a differently parameterized instance; it is not credited as PRA. The library itself is fully parameterized by the chosen base and formula/checker. A first-order PRA reduction statement on numbers is not a direct second-order assertion WO(D) about all set-coded descents. For WO or a relative well-ordering principle, record the actual expressive object theory (e.g. RCA₀), formula and interpretation in a separate qualified profile. No new object-WF claim is scored simply because the library now expresses it. The literal arithmetic descent paper/source marks link the existing exact PRA Derives plain [] contradiction-trajectory statements for the original seed recoder and intrinsic graph marker. The collapsing notation has literal object derivability of the continuing-step raw-source/reply-prefix descent monitor (stopped branches pass) and separate [closed-source guard legality](https://github.com/Mira-Cult/math/blob/b2b8e04d29b2feb6ed19c098f61b4e7f83bea706/lean/finite-order-collapsing/FiniteOrderCollapsing/PRA/LazyPRASemanticProtocol.lean#L85), and a separate paper derivation of LiteralArithmeticDescent for the raw clock-native syntax (not typed-cost or computation-record padding). These are Prop-valued object derivability results, not newly instantiated materialized ObjectProof records, nonstopping proofs or direct WO proofs.",
    "- **Presentation.** The Clock order/comparison checks refer to the valid-history subdomain of the public rootless order. Its rooted accessibility is not automatically AllLegalFamily; its typed PR syntax comparator is not automatically RawArithmeticDecision on malformed pair codes. Laver intrinsicWF refers to a fixed good carrier/local staircase, typedProofExistence to admitted typed roots; neither is a literal executable printer of all source proofs. The older Laver arithmetic bridge has existing public source but was not freshly replayed in this pass. The new concrete Laver rank recursion, rank map and chart history isomorphism are kernel-checked for actual good charts and their compiled fair source histories (ordinary Mathlib ordinal interpretation, host-level isomorphism). The exact class-order and descent dictionaries use the actual actors and their intrinsic quotient; the history-embedding instances are host-level and cofinal in a fixed compiled quotient, not a grade-wide cofinality or effective algorithm. The numerical legality/comparison instances use the existing literal marker-address PR syntax on each given interface and root. The exact full-grade intrinsic block order now has recursive legality and comparison on raw natural codes, genuine recursive realization dictionaries, all-cut exhaustion and each independently typed chart as an entire block. These are block-order positions, not the sparse designated-root spectrum. The previously checked fixed-quotient cut-exhaustion remains a separately scoped component. The collapsing column is a distinct notation calibration, not an asserted independent proof-theory construction. Its checked operator dictionaries refer to the actual clock-native decorated history operator at each finite grade and its second-type orbit; the higher finite support laws are parameterized on the predilator admission family. No claim on unsupported input functors, object-theoretical preservation, or all pure action syntax follows from these marks.",
    "- **Scope of paper marks.** The standard ordinals follow the conventional literature (Simpson, chapter IX; Schütte); upper and least-upper-bound clauses are the two halves of the exact supremum statement. The finite-order calibration marks point to the precise combined paper theorems. The reading results for all deterministic finite-batch strategies are checked neutral StrategyRanks and StrategyOptimality instances, with exact ordinal minimum and earliest-failure output. The singleton-query minimum and the oracle-relative effective-subfamily dichotomy have checked RestrictedStrategyOptimality witnesses at their separate scopes. No novel result is inferred from an empty cell.",
    "- **Data vs evidence.** Calculus/JudgmentPresentation/CalculusSemantics/NamedBase/ComputationPresentation/Order/Target/RuleFamily/NumericABI identify theory, syntax, judgment, semantics, numeric model, or rule-family data. They do not by themselves earn a theorem checkmark. Registry.Profile and ProfileEntry group witnesses for one fixed target. HostCompleteness concerns an independently specified host derivability predicate; SemanticCompleteness concerns quantified semantic validity; neither is assumed without an actual proof. LiteralObjectDerivation is the specified object derivability proposition; LiteralProofExists asserts existence of separately checked proof data. HostReification may use noncomputable choice, DerivationReification takes actual host evidence data, and NumericReification describes a checked code in a fixed numerical ABI. Those are different rows.",
    "- **Restricted strategy optimality.** This contract keeps the same independently specified query-tree rank, but quantifies only over correct strategies with a witness in the supplied realization family; the chosen strategy carries its own witness. The checkmark is the exact singleton-query family; the qualified ✓ ω+1, X mark is a separate kernel-checked theorem for computable copies of omega+1 under an auxiliary oracle X, not a calibration for all theories. It characterizes the batch minimum as 2 exactly when X computes a finite-position upper bound, otherwise omega; individual minimum is omega. The unrestricted host family True recovers the ordinary optimum. No extra ID is created for PR or oracle computability.",
    "- **Exact rank selection.** CutExhaustion is an existential spectrum claim and CofinalAttainment a cofinal lower bound. ExactRankSelector supplies an actual typed selection map with independently specified name and program rank maps, equivalence, and a parameterized realization evidence family. Host data (possibly noncomputable), exact code in a deterministic recursive-machine ComputationPresentation, typed numerical ABI (PR only when the ABI is established as PR), and a numerical code with checked object proof are examples of that family, not different selector IDs. A source/output subtype may delimit the legal/admitted domain. Only a concrete interpreted syntax and computation law warrant an effective claim; host data or a freely chosen relation called an evaluator do not. A sparse name domain proves neither spectral exhaustion nor cofinality. The reader and union marks refer to exact selected-query source ranks with fixed-grade and union PR numerical name comparators. The exact selector dictionaries now carry a deterministic total recursive-machine realization of the literal selected native program; the separate spectrum dictionaries are host-level. The ● orbit mark refers to ordinary scalar values of pure Orbit expressions without G. Neither selector is claimed PR, and the clock column does not assert selection of arbitrary physical history ranks. The native Laver designated-root spectrum is sparse (2 and positive powers of omega); the full intrinsic-block order cut-exhaustion mark concerns all positions of the exact-grade ordered sum, not selection of designated-root ranks.",
    "- **Cross-representation comparison.** A scalar rank equality or exact cofinal supremum does not construct an embedding of presentations or decreasing labels. HostEmbeddingExists and HostDescentLabelExists do not supply effective algorithms. EffectiveEmbedding and EffectiveDescentLabel require a fixed deterministic recursive machine semantics with a concrete program index; NumericalEmbedding and NumericalDescentLabel require the chosen total numerical syntax (e.g. PR) with exact denotation. The exact standard-notation and structural-position isomorphisms supply strict embedding, injectivity and comparison preservation/reflection by projection; [cofinal_ofOrderIsomorphism and hostExists_ofOrderIsomorphism](../ordinal-analysis/OrdinalAnalysis/Capability/Notation.lean) supply the remaining host/cofinal witnesses on the same carriers. These are not new effective encodings. Strictness of the underlying map is an independently supplied witness. Raw numerical versions require correctness on malformed inputs as well.",
    "- **Structural benchmark vs proof listing.** StructuralRestriction and RestrictionBenchmark certify specified subrules and benchmark ranks, not a Boolean claim of naturalness. The [checked grade-zero closed-opening restriction](graded-clocks-436/OrdinalAnalysisAdapters436/ClosedOpeningCapabilities.lean) has exactly the same physical digit words as a subset of the original clock, with all legal states well-founded at host level. Its separately proved classical ordinal calibration is not inferred from those host restriction witnesses. The [ordinary numerical trace-cut dictionary](aggregate-clock-mathlib-436/NumericAggregateCapabilities.lean) checks the actual primitive-recursive syntax, guards both raw operands and supplies the verified order-isomorphism; these are cut-specific, not a source-theory WO proof. The generic checked boundedListingCalibration (Examples.lean) demonstrates why a finite proof listing can still satisfy bare exact supremum calibration. No analysis is marked as 'not a proof searcher' from these properties alone. IntrinsicOperatorGeneration, InitialSegmentExhaustion and UniformTheoryHierarchy express the stronger autonomous-notation objective. See [the precise autonomous-calibration contract](../ordinal-analysis/AUTONOMOUS.md); the aggregate theorem now has checked all-grade host semantic generation, stage-union WF and initial exhaustion, and every emitted stage has an exact all-natural PR receipt presentation; the [exact calibration and cutoff adapter](aggregate-clock-mathlib-436/README.md) now proves each grade's actual full ordered sum and its directed initial cuts have the exact norm, with the grade-union supremum too. Its literal same-sort WO derivations are for every fixed stage and fixed initial cutoff; the all-N PR cutoff has precisely an initial ω invalid-code block before the actual pure prefix. Effective history embeddings are distinct witnesses. Stronger canonical bare-term and single-master initial-grade contracts still require their own instances; the checked grade-local PerGradeCuts does not instantiate UniformTheoryHierarchy.",
    "- **Higher operators.** FiniteSupport and WellOrderPreservation, and the optional higher versions, state concrete naturality/range/WOP laws for chosen order functors. ObjectDilatorPreservation binds named-base proof, input functor, higher operator, and formulas. ACA₀ has a literal uniform [ObjectOperatorPreservation witness](aca0-wop-436/OrdinalAnalysisAdaptersACA0WOP436/Dictionary.lean#L23) for ordinary exponentiation ω^X on all coded strict linear orders, using the original Hilbert calculus and independently specified exponent-word functor. Its exact formula meaning transfers the packed code order to the ordinary finite descending exponent lists; the checked proof certificate is obtained by noncomputable reification, not by an executable or PR proof printer. This does not assert ACA₀ preservation for arbitrary dilators or operators. None of the actual finite-order analyses is given an unproved independent ptyx or relative-WF checkbox.",
    "",
    "## Reproduction",
    "",
    "Run `python3 generate-granular-matrix.py` in the adapter directory within the released public repository. The canonical [ID manifest](CAPABILITY_IDS.json) and exact declaration scan generate both the matrix links and the fail-fast Lean audit. Individual source links use stable file names and line anchors. The checked projection adapter is [granular-checks-436](granular-checks-436/OrdinalAnalysisAdaptersGranular436.lean). Older public sources are pinned explicitly. For the integrated source/API/axiom receipt see [the check receipt](../ordinal-analysis/CHECKS.md).",
]
(ROOT/"GRANULAR_MATRIX.md").write_text("\n".join(out)+"\n")
# Keep the compact README snapshot synchronized with the exact manifest.
summary_labels = {
    "PRA":"PRA", "PA":"PA (ε₀)", "RCA":"RCA₀", "WKL":"WKL₀",
    "ACA":"ACA₀", "ATR":"ATR₀", "PiCA":"Π¹₁-CA₀",
    "PiCABI":"Π¹₁-CA + BI", "KP":"KP (BH benchmark)",
    "Clock":"Zₖ / Zω clock", "Laver":"Zₖ / Zω Laver",
    "Collapse":"Zₖ / Zω collapse",
}
summary = [
    f"**{len(rows)} independent capability IDs; {len(theory)} populated theory-profile cells.**",
    "",
    "| Theory and particular analysis | Checked cells | Mathematical evidence only | Refuted only | Total populated |",
    "|---|---:|---:|---:|---:|",
]
for col in headers:
    values = [v for (key,profile),v in theory.items() if profile == col]
    checked = sum("✓" in v for v in values)
    paper_only = sum("✓" not in v and "●" in v for v in values)
    refuted_only = sum("✓" not in v and "●" not in v and "✗" in v for v in values)
    summary.append(f"| {summary_labels[col]} | {checked} | {paper_only} | {refuted_only} | {len(values)} |")
summary += [
    "",
    "Counts report linked evidence at its stated scopes, rather than a completeness score. A mixed cell counts once as checked; separate scopes are linked in the full matrix. Cross-cutting and component profiles are tabulated separately.",
]
readme=ROOT/"README.md"
if readme.exists():
    current=readme.read_text()
    start="<!-- PROFILE SUMMARY START -->"
    end="<!-- PROFILE SUMMARY END -->"
    if start in current and end in current:
        head,tail=current.split(start,1)
        _,foot=tail.split(end,1)
        readme.write_text(head+start+"\n"+"\n".join(summary)+"\n"+end+foot)

(CORE.parent/"MatrixAudit.lean").write_text("import OrdinalAnalysis\n\nset_option warningAsError true\n\n"+"\n".join("#check OrdinalAnalysis.Capability."+n for n in ids)+"\n")
print(f"{len(rows)} matrix IDs; {len(theory)} theory evidence cells; {len(reading_evidence)} cross-cutting reading results; {len(components)} scoped component evidence cells")

