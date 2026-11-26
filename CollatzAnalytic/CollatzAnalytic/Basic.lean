import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# CollatzAnalytic: Mathlib-backed analysis for the two-logarithm hypotheses

This package is separate from the Mathlib-free `CollatzLean` library. It is the place for an
eventual analytic proof of an effective irrationality measure for `log 3 / log 2`.
-/

namespace CollatzAnalytic

/-- Smoke test that Mathlib's real logarithm is available. -/
theorem log_two_lt_log_three : Real.log 2 < Real.log 3 :=
  Real.log_lt_log (by norm_num) (by norm_num)

end CollatzAnalytic
