import BookExport
import Z2BM4.Converse.MatrixWellOrder
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

namespace PublishedMatrix
theorem source : CommonBook.SourceClaim := LegacyBook.bm4Source Z2BM4.RowReflection.matrixWellOrder
theorem book : CommonBook.BookClaim := LegacyBook.bm4Book Z2BM4.RowReflection.matrixWellOrder
#print axioms source
#print axioms book
end PublishedMatrix
