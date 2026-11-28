import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 7), (4, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 15), (5, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 7), (4, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 15), (5, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 31), (6, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 31), (6, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABAAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 15), (5, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 7), (4, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 31), (6, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 63), (7, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 7), (4, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 63), (7, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAAAAAA_leaf :
    certifyV3Drop9 240 0 20 7 632 3 [(3, 1), (2, 255)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 127), (8, 3)] = true := by
  decide

end CollatzLean
