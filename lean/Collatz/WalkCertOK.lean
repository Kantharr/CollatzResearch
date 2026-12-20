import Collatz.WalkData

/-!
# The walk certificate holds

`check Hcert Ecert loCert = true`, by compiled evaluation (`native_decide`, which records the
result as the axiom `cert_ok._native.native_decide.ax_1_1`). Kept in its own module: evaluating the floating-point iteration for the
potential and the exact check over 300,001 cells takes several minutes.
-/

namespace Collatz.WalkCert

theorem cert_ok : check Hcert Ecert loCert = true := by native_decide

end Collatz.WalkCert
