import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 3), (3, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 1), (2, 3), (3, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 15), (5, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 7), (4, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 15), (5, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 31), (6, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 15), (5, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 31), (6, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 15 [(5, 1), (2, 7), (4, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 31 [(6, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 31), (6, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 31), (6, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 31 [(6, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 63 [(7, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 255), (9, 1), (2, 1)] = true := by
  decide

end CollatzLean
