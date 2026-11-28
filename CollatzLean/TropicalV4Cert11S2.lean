import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 15), (5, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 3), (3, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABBAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 7), (4, 1), (2, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 3), (3, 3), (3, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 7 [(4, 3), (3, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 31), (6, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 7), (4, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 7 [(4, 1), (2, 7), (4, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 7), (4, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 1), (2, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 1), (2, 31), (6, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 63 [(7, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 1 [(2, 1), (2, 1), (2, 7), (4, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAAAAAA_leaf :
    certifyV3Drop9 240 0 21 6 632 1 [(2, 3), (3, 1), (2, 127)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 255), (9, 1)] = true := by
  decide

end CollatzLean
