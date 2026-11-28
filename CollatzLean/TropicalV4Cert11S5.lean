import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 7), (4, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 15), (5, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 3), (3, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 15), (5, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 3), (3, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 3), (3, 7), (4, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 7), (4, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 31), (6, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 31), (6, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 15), (5, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 1), (2, 31), (6, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 63), (7, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 63), (7, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 1), (2, 31), (6, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAAAAAA_leaf :
    certifyV3Drop9 240 0 21 6 632 7 [(4, 1), (2, 127)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1023 [(11, 1)] = true := by
  decide

end CollatzLean
