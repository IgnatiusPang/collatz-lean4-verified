import CollatzLean.WideTightGapPartition

namespace CollatzLean

/-! Auto-sharded pure-kernel `certifyV3Drop` leaves for `TropicalV3Cert10` (zero `ofReduceBool`, zero Mathlib). -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_AABBBA_leaf :
    certifyV3Drop 244 0 27 0 660 7 [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABABBA_leaf :
    certifyV3Drop 244 0 27 0 660 3 [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABBBBAA_leaf :
    certifyV3Drop 243 0 27 0 660 3 [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABBBBBB_leaf :
    certifyV3Drop 243 0 27 0 660 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BABABBA_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BABBBBB_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBBABA_leaf :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBBBBBA_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AAABBBB_leaf :
    certifyV3Drop 243 0 27 0 646 15 [(5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABABBBA_leaf :
    certifyV3Drop 242 0 27 0 646 7 [(4, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABBBBAA_leaf :
    certifyV3Drop 242 0 27 0 646 7 [(4, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABBBBBB_leaf :
    certifyV3Drop 242 0 27 0 646 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABAABBBA_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 7), (4, 1), (2, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABBAAB_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 1), (2, 7), (4, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABBBBAB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBABABA_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 3), (3, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBAABA_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 7), (4, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBABBBB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBBBBAA_leaf :
    certifyV3Drop 241 0 25 2 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAAABBA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 15), (5, 1), (2, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAABBABA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 7), (4, 1), (2, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABAABA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 7), (4, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABABBBAB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBABABA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBAABB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBBBAB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBAABBABA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABAAA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 15), (4, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABABABB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBABAB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBBBBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBABAA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBABBBAB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBABBBB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

end CollatzLean
