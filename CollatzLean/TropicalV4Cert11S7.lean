import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 3), (3, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 7), (4, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 7), (4, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 7), (4, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 3), (3, 1), (2, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 7), (4, 7), (4, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 31), (6, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 15), (5, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 7), (4, 7), (4, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 15 [(5, 1), (2, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 63), (7, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 15), (5, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 31 [(6, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 31 [(6, 1), (2, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 63), (7, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 63 [(7, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 63), (7, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 127 [(8, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABAAAAA_leaf :
    certifyV3Drop9 240 0 22 5 632 31 [(6, 63)] = true := by
  decide

end CollatzLean
