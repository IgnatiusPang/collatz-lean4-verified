import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 3), (3, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 7), (4, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 1), (2, 7), (4, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 1), (2, 1), (2, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 15), (5, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 15), (5, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 15), (5, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 7), (4, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 15), (5, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 7 [(4, 3), (3, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 7), (4, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 3), (3, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 31), (6, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 127), (8, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 31), (6, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 15 [(5, 7), (4, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAAAAAAA_leaf :
    certifyV3Drop9 240 0 19 8 632 3 [(3, 511)] = true := by
  decide

end CollatzLean
