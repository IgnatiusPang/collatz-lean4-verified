import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 7), (4, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 15), (5, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 7), (4, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 15), (5, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 7), (4, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 7), (4, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 15), (5, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 15 [(5, 7), (4, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 3), (3, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 63 [(7, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 31), (6, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 7 [(4, 7), (4, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 63 [(7, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 127), (8, 1), (2, 3)] = true := by
  decide

end CollatzLean
