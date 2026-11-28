import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 3), (3, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 3), (3, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 3), (3, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 7), (4, 3), (3, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 15), (5, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 7), (4, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 15), (5, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 3 [(3, 1), (2, 1), (2, 3), (3, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 1), (2, 7), (4, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 1 [(2, 3), (3, 3), (3, 1), (2, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 7 [(4, 7), (4, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 31 [(6, 3), (3, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 1 [(2, 1), (2, 7), (4, 1), (2, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 31 [(6, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 31), (6, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 127), (8, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 31 [(6, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 127), (8, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 127), (8, 1)] = true := by
  decide

end CollatzLean
