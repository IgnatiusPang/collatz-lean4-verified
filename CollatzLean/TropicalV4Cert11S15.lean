import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 7), (4, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 15), (5, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 15), (5, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 3), (3, 1), (2, 7), (4, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 1), (2, 3), (3, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 1), (2, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 15), (5, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 31), (6, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 1), (2, 1), (2, 7), (4, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 15), (5, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 15), (5, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 31), (6, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 15), (5, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 63 [(7, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 63), (7, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 31), (6, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 1 [(2, 31), (6, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 127), (8, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAAAAAA_leaf :
    certifyV3Drop9 240 0 20 7 632 1 [(2, 3), (3, 255)] = true := by
  decide

end CollatzLean
