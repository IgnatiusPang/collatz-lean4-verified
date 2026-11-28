import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 7), (4, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 3), (3, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 3), (3, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBBAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 7), (4, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 15), (5, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 31), (6, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 3 [(3, 3), (3, 1), (2, 1), (2, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 31), (6, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 15), (5, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 31), (6, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 7), (4, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 3 [(3, 1), (2, 7), (4, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 63), (7, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 31), (6, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAAAAAA_leaf :
    certifyV3Drop9 240 0 21 6 632 3 [(3, 3), (3, 127)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 255), (9, 3)] = true := by
  decide

end CollatzLean
