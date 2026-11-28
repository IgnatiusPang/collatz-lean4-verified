import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBABABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABAABAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABAABBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 7), (4, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 7), (4, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 15), (5, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAAABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 15), (5, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 3 [(3, 7), (4, 3), (3, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 15), (5, 3), (3, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABBBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 15), (5, 3), (3, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 7), (4, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABBBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABABBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 7), (4, 3), (3, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 15), (5, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 1), (2, 3), (3, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBAAAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 31), (6, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAABABAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 3 [(3, 7), (4, 3), (3, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABBBBBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 7), (4, 15), (5, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 63 [(7, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABAAAAA_leaf :
    certifyV3Drop9 240 0 22 5 632 1 [(2, 15), (5, 63)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAABBAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 63), (7, 1), (2, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAAAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 255 [(9, 1), (2, 3)] = true := by
  decide

end CollatzLean
