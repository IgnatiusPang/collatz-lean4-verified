import CollatzLean.WideTightGapPartition

namespace CollatzLean

/-! Auto-sharded pure-kernel `certifyV3Drop` leaves for `TropicalV3Cert10` (zero `ofReduceBool`, zero Mathlib). -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_AABBA_leaf :
    certifyV3Drop 245 0 27 0 660 7 [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABBAA_leaf :
    certifyV3Drop 245 0 27 0 660 3 [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BAAA_leaf :
    certifyV3Drop 246 0 27 0 660 1 [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BABBABB_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBABABB_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBBABBBB_leaf :
    certifyV3Drop 242 0 27 0 660 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AAABAA_leaf :
    certifyV3Drop 244 0 27 0 646 15 [(5, 7), (3, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AAABBBA_leaf :
    certifyV3Drop 243 0 27 0 646 15 [(5, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABABAB_leaf :
    certifyV3Drop 243 0 27 0 646 7 [(4, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABBBABA_leaf :
    certifyV3Drop 242 0 27 0 646 7 [(4, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABAABABA_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 7), (4, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABAAA_leaf :
    certifyV3Drop 243 0 27 0 646 3 [(3, 3), (3, 15), (4, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABABAB_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 3), (3, 3), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABBABBA_leaf :
    certifyV3Drop 241 0 26 1 646 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABBBBBB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBABABBA_leaf :
    certifyV3Drop 241 0 26 1 646 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBABBBBA_leaf :
    certifyV3Drop 241 0 26 1 646 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBABAA_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBBABAB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBBBBAB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAABABA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 7), (4, 3), (3, 3), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAABBBBA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABABABBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABABBBBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBABBAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBABBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBBBBB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABAABB_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBAAA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 15), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBABBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBBBBB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBABBBAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBAABBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBABAA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBBABA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBBBBAB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

end CollatzLean
