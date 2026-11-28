import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBABBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 7), (4, 3), (3, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAABBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAABBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBAABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 7), (4, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 15), (5, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAABBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 15), (5, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBBABB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 1), (2, 1), (2, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 15 [(5, 3), (3, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 3), (3, 1), (2, 7), (4, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 31), (6, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABBABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 31 [(6, 1), (2, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAABABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 31), (6, 3), (3, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 63), (7, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABAAAA_leaf :
    certifyV3Drop9 240 0 23 4 632 3 [(3, 3), (3, 3), (3, 31)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 63), (7, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABAAAAA_leaf :
    certifyV3Drop9 240 0 22 5 632 7 [(4, 3), (3, 63)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 15 [(5, 15), (5, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAAAAAA_leaf :
    certifyV3Drop9 240 0 20 7 632 7 [(4, 255)] = true := by
  decide

end CollatzLean
