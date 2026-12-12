/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Krzyz.Conclusion

/-!
# The coefficient bound in Formal Conjectures PR 9908

The theorem header and namespace are from google-deepmind/formal-conjectures,
PR 9908, head 355db65a5024dfe7e709aaa10ab0ff125f151416,
FormalConjectures/Arxiv/2611.00397/KrzyzConjecture.lean, lines 36 and 41–44.
This version changes the imports, omits the catalog attributes and proves
the proposed statement using the non-strict form of the sharp bound.
-/

@[expose] public section

namespace Arxiv.«2611.00397»

theorem krzyz_conjecture {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0‖ / n.factorial ≤ 2 / Real.exp 1 := by
  have h : Krzyz.Published.Class f :=
    ⟨hf, fun z hz => ⟨norm_pos_iff.mpr (hne z hz), hbound z hz⟩⟩
  simpa only [Krzyz.coeff, norm_div, Complex.norm_natCast] using
    (Krzyz.closed_bound hn h).1

end Arxiv.«2611.00397»

#check Arxiv.«2611.00397».krzyz_conjecture
#print axioms Arxiv.«2611.00397».krzyz_conjecture
