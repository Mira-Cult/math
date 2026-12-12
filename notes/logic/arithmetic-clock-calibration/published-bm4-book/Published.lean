import BookExport
import Z2BM4.Equality
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

namespace PublishedBook
theorem source : CommonBook.SourceClaim := LegacyBook.bm4Source Z2BM4.bm4WellOrdered
theorem book : CommonBook.BookClaim := LegacyBook.bm4Book Z2BM4.bm4WellOrdered
#print axioms source
#print axioms book
end PublishedBook
