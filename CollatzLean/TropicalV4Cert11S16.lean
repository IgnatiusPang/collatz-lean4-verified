import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBABBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 7), (4, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 15), (5, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 1), (2, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 15), (5, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 1), (2, 1), (2, 7), (4, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 1), (2, 15), (5, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 15 [(5, 3), (3, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 3), (3, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 31), (6, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 31), (6, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 31), (6, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 63), (7, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 127 [(8, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAAAAAA_leaf :
    certifyV3Drop9 240 0 21 6 632 3 [(3, 1), (2, 1), (2, 127)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAAAAAA_leaf :
    certifyV3Drop9 240 0 18 9 632 1 [(2, 1023)] = true := by
  decide

end CollatzLean
