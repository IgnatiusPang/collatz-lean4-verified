import CollatzLean.WideTightGapPartition

namespace CollatzLean

/-! Auto-sharded pure-kernel `certifyV3Drop` leaves for `TropicalV3Cert10` (zero `ofReduceBool`, zero Mathlib). -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_AABAA_leaf :
    certifyV3Drop 245 0 27 0 660 7 [(4, 7), (3, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABABAB_leaf :
    certifyV3Drop 244 0 27 0 660 3 [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_ABBBABA_leaf :
    certifyV3Drop 243 0 27 0 660 3 [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BAABBB_leaf :
    certifyV3Drop 244 0 27 0 660 1 [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BABBABA_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBABAA_leaf :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBABBBA_leaf :
    certifyV3Drop 243 0 27 0 660 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q9_BBBBAA_leaf :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AAABAB_leaf :
    certifyV3Drop 244 0 27 0 646 15 [(5, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABABBAB_leaf :
    certifyV3Drop 242 0 27 0 646 7 [(4, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_AABBBAA_leaf :
    certifyV3Drop 243 0 27 0 646 7 [(4, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABAAAA_leaf :
    certifyV3Drop 244 0 27 0 646 3 [(3, 31), (5, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABAABABB_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 7), (4, 3), (3, 1), (2, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABABBAA_leaf :
    certifyV3Drop 241 0 25 2 646 3 [(3, 3), (3, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABBABAA_leaf :
    certifyV3Drop 241 0 25 2 646 3 [(3, 3), (3, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABABBBBAA_leaf :
    certifyV3Drop 241 0 25 2 646 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBAABAB_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 7), (4, 3), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBABBAA_leaf :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBAABBA_leaf :
    certifyV3Drop 241 0 26 1 646 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBABBBA_leaf :
    certifyV3Drop 241 0 26 1 646 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_ABBBBABBB_leaf :
    certifyV3Drop 241 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAABABBA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 7), (4, 3), (3, 1), (2, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BAABBBABA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABABAA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 3), (3, 7), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABABBBAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBAABA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 7), (4, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBAAA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 15), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBABAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BABBBBABB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBAABBABB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABABBAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBAABB_leaf :
    certifyV3Drop 241 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBABBBBAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBAABAB_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBABBAA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBAABA_leaf :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBABBAA_leaf :
    certifyV3Drop 241 0 25 2 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBBAA_leaf :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
theorem v3_q10_BBBBBBBBA_leaf :
    certifyV3Drop 241 0 26 1 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

end CollatzLean
