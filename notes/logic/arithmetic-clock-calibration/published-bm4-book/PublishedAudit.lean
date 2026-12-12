import Published
import Lean

/-! Stop the local dependency walk at the published BMS API.
The standard axiom queries still use Lean's full dependency graph. -/

example : CommonBook.SourceClaim := PublishedBook.source
example : CommonBook.BookClaim := PublishedBook.book

#print axioms Z2BM4.bm4WellOrdered
#print axioms LegacySeed.Raw.expandEq
#print axioms LegacySeed.fromUpstream
#print axioms PublishedBook.source
#print axioms PublishedBook.book
#print CommonBook.BookClaim
#print CommonBook.SourceClaim

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let published := `Z2BM4.bm4WellOrdered
  let common := [published, `LegacySeed.fromUpstream, `LegacySeed.oneArray,
    `LegacySeed.Raw.expandEq, `Z2LexicalClosedBookNormalize.normalize_total_book_sound,
    `Z2LexicalClosedBookRuntime.step, `Z2LexicalClosedBookEntry.ofChecked, `Z2Source.infer]
  let ban := [`SubtreeCut, `NativeSeed, `NativeFinish, `OrdinalSeed,
    `NativeArchive, `NativeBoot, `NativeSave, `Z2Sparse]
  for (root,more) in [(`PublishedBook.source,[`Z2LexicalClosedBookCompileTotal.compile_total,
      `Z2LexicalClosedBookNormalize.runFuel_of_reachesObserver]),(`PublishedBook.book,[])] do
    let mut todo := [root]
    let mut seen : Std.HashSet Name := {}
    for _ in [:1000000] do
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if n == published then continue
      if let some i := env.getModuleIdxFor? n then
        if (`Z2BM4).isPrefixOf env.header.moduleNames[i.toNat]! then continue
      let some ci := env.find? n | throwError "Missing constant {n}"
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then todo := dep :: todo
    unless todo.isEmpty do throwError "Incomplete walk"
    for need in common ++ more do
      unless seen.contains need do throwError "Missing {need} at {root}"
    for n in seen do
      if ban.any (fun p => p.isPrefixOf n || p.isPrefixOf ((Lean.privateToUserName? n).getD n)) then
        throwError "Unexpected {n} at {root}"
    logInfo m!"TRACE {root}: {seen.size} before boundary, required roots present and forbidden families absent"
