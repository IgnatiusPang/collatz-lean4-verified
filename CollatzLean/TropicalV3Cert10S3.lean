import CollatzLean.WideTightGapPartition

namespace CollatzLean

/-! Auto-sharded pure-kernel `certifyV3Drop` leaves for `TropicalV3Cert10` (zero `ofReduceBool`, zero Mathlib). -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_AABAB_leaf :
    certifyV3Drop 245 0 27 0 660 7 [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABBABBA_leaf :
    certifyV3Drop 243 0 27 0 660 3 [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABBBBAB_leaf :
    certifyV3Drop 243 0 27 0 660 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BABBAA_leaf :
    certifyV3Drop 244 0 27 0 660 1 [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BABBBBA_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBABBAB_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBBBABB_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABAAA_leaf :
    certifyV3Drop 244 0 27 0 646 7 [(4, 15), (4, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABABBBB_leaf :
    certifyV3Drop 242 0 27 0 646 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABBBABB_leaf :
    certifyV3Drop 242 0 27 0 646 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABAABBBB_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABABBBB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABBBABA_leaf :
    certifyV3Drop 241 0 26 1 646 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBAAA_leaf :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 15), (4, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBABBABB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBAABBB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBBAAA_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 15), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBBABAA_leaf :
    certifyV3Drop 241 0 25 2 646 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBBBABB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAABAA_leaf :
    certifyV3Drop 244 0 27 0 646 1 [(2, 7), (4, 7), (3, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAABBBABB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABABABA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 3), (3, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBAAA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 15), (4, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBABBAB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBBAA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBAAABA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 15), (5, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBAABBAA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (2, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBAABBBA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABABBAB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBBABA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBAAA_leaf :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBABABBB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBAABBB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBBABBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBBBBAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBBBBBB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

end CollatzLean
