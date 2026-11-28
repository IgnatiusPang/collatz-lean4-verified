import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 7), (4, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 1), (2, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 7), (4, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 3), (3, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 7), (4, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 7), (4, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 15), (5, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 31), (6, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 15 [(5, 3), (3, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 15 [(5, 1), (2, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 3), (3, 7), (4, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 15), (5, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 63), (7, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 15), (5, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 15 [(5, 1), (2, 1), (2, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 15 [(5, 3), (3, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 63 [(7, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAAAAAA_leaf :
    certifyV3Drop9 240 0 20 7 632 1 [(2, 1), (2, 1), (2, 255)] = true := by
  decide

end CollatzLean
