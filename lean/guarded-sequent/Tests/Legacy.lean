import GuardedSequent.Stock.StockExport
import GuardedSequent.Normalize.DirectFixture
import GuardedSequent.Certificate.Fixture
open RichGentzen
#check @RichGentzen.Stock.succeeds
#check @RichGentzen.Stock.correct
#check @RichGentzen.Direct.accepted
#check @RichGentzen.Tree.audited
#check @RichGentzen.Direct.Fixture.printed
#check @RichGentzen.Direct.Fixture.captureRejected
#check @RichGentzen.Direct.Fixture.wrongGrade
#check @RichGentzen.Example.verified
#check @RichGentzen.Example.rejectCapture
#print axioms RichGentzen.Stock.succeeds
#print axioms RichGentzen.Stock.correct
#print axioms RichGentzen.Direct.accepted
#print axioms RichGentzen.Direct.Fixture.printed
#print axioms RichGentzen.Example.verified
