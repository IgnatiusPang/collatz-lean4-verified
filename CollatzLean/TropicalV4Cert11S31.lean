import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 7), (4, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 7), (4, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 7), (4, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 7), (4, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 15), (5, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 31), (6, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 3), (3, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 31), (6, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 7 [(4, 3), (3, 1), (2, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 1), (2, 7), (4, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 15), (5, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 7), (4, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 31), (6, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBAAAAA_leaf :
    certifyV3Drop9 240 0 22 5 632 3 [(3, 1), (2, 1), (2, 1), (2, 63)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 63), (7, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 31 [(6, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 127), (8, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBAAAAA_leaf :
    certifyV3Drop9 240 0 22 5 632 15 [(5, 1), (2, 63)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 255 [(9, 7)] = true := by
  decide

end CollatzLean
