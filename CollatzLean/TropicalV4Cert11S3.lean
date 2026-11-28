import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 3), (3, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 1), (2, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 7), (4, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 3), (3, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 3), (3, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 7), (4, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 1 [(2, 7), (4, 3), (3, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 31 [(6, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 31), (6, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 63), (7, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 127), (8, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 127 [(8, 7), (4, 1)] = true := by
  decide

end CollatzLean
