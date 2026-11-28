import CollatzLean.KrasikovGrid65Base
import CollatzLean.KrasikovCertTree0
import CollatzLean.KrasikovCertTree1
import CollatzLean.KrasikovCertTree2

namespace CollatzLean

/-!
## References & Attribution
- Mathematical method: I. Krasikov and J. C. Lagarias, "Bounds for the 3x+1 problem using
  difference inequalities", *Acta Arithmetica* 109 (2003), 237–258 (`krasikov-lagarias2003`).
- Lean 4 LP-certificate inspiration (`Grid50` / `Krasikov50`, exponent `0.8676`):
  M. Sharpe, `msharpe248/collatz`, licensed under the MIT License (`sharpe-collatz`).
  Independent clean-room Lean 4 formalization adapted to `CollatzLean.reachesOneCount`.
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cert_chunk_0 : checkPow3 certSubT0 certSubT1 certSubT2 6 0 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cert_chunk_729 : checkPow3 certSubT0 certSubT1 certSubT2 6 729 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cert_chunk_1458 : checkPow3 certSubT0 certSubT1 certSubT2 6 1458 = true := rfl

/-- Pure-kernel `rfl` certification of `Grid65` blocks `0..2186` (`118,098` states). -/
theorem cert_blocks_0_2187 : checkPow3 certSubT0 certSubT1 certSubT2 7 0 = true :=
  checkPow3_combine7 certSubT0 certSubT1 certSubT2 0 729 1458 rfl rfl
    cert_chunk_0 cert_chunk_729 cert_chunk_1458

end CollatzLean
