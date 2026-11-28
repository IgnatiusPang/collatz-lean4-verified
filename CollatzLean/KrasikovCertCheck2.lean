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
private theorem cert_chunk_4374 : checkPow3 certSubT0 certSubT1 certSubT2 6 4374 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cert_chunk_5103 : checkPow3 certSubT0 certSubT1 certSubT2 6 5103 = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cert_chunk_5832 : checkPow3 certSubT0 certSubT1 certSubT2 6 5832 = true := rfl

/-- Pure-kernel `rfl` certification of `Grid65` blocks `4374..6560` (`118,098` states). -/
theorem cert_blocks_4374_6561 : checkPow3 certSubT0 certSubT1 certSubT2 7 4374 = true :=
  checkPow3_combine7 certSubT0 certSubT1 certSubT2 4374 5103 5832 rfl rfl
    cert_chunk_4374 cert_chunk_5103 cert_chunk_5832

end CollatzLean
