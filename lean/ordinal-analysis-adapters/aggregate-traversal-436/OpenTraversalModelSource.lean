import NumericBHModelCrossOrder
import OpenTraversalModelView
import OpenTraversalModelLabel
import OpenTraversalRelativeCompare
import FiniteOrderAnalysis.HenkinBHLinearity
import FiniteOrderAnalysis.HenkinBHAccessibilityWeak

/-! Source-model infrastructure for literal ordinary indexed BH terms.
The actual raw comparator, admission, support and relative trace guards
are interpreted in arbitrary source models. Internal strict linearity
and minimal-bad-root transfer are generic theorems; proof of their
remaining actual trace-order and trace-WOP premises is separate. -/
