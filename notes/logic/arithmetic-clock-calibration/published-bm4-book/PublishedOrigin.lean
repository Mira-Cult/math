import Published
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (decl,mOrigin) in [
      (`Z2BM4.bm4WellOrdered, `Z2BM4.Equality),
      (`Z2BM4.RowReflection.matrixWellOrder, `Z2BM4.Converse.MatrixWellOrder),
      (`LegacySeed.fromUpstream, `BookBridge),
      (`CommonBook.SourceClaim, `BookModel),
      (`CommonBook.BookClaim, `BookModel),
      (`Z2LexicalClosedBookNormalize.normalize_total_book_sound, `BookModel),
      (`PublishedBook.book, `Published),
      (`PublishedBook.source, `Published)] do
    let some i := env.getModuleIdxFor? decl | throwError "Missing origin for {decl}"
    let name := env.header.moduleNames[i.toNat]!
    unless name == mOrigin do throwError "Wrong module {name} for {decl}"
    logInfo m!"ORIGIN {decl} from {name}"
