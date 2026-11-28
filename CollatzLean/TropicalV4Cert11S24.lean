import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 1), (2, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 7), (4, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 7), (4, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 3), (3, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 7), (4, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 15), (5, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 15 [(5, 1), (2, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 15), (5, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 15 [(5, 1), (2, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 15), (5, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 31), (6, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 31), (6, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 1), (2, 15), (5, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 15), (5, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 63), (7, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 63 [(7, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 31), (6, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBAAAAA_leaf :
    certifyV3Drop9 240 0 22 5 632 1 [(2, 7), (4, 1), (2, 63)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 511 [(10, 3)] = true := by
  decide

end CollatzLean
