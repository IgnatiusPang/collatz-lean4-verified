import CollatzLean.TropicalV4Base

namespace CollatzLean

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBBABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBBBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABABBBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBABAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBBBBAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBABBAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 3), (3, 1), (2, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABABBAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 3), (3, 1), (2, 7), (4, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAABBBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 7 [(4, 7), (4, 1), (2, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABAABBBBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBBAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 1), (2, 15), (5, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBBAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAABAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 7), (4, 7), (4, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABBBBBABA_leaf :
    certifyV3Drop9 240 0 26 1 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABABBBB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 15), (5, 3), (3, 1), (2, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAABABA_leaf :
    certifyV3Drop9 240 0 26 1 632 3 [(3, 1), (2, 15), (5, 3), (3, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABABAAABB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 3), (3, 3), (3, 15), (5, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BABBAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 1 [(2, 3), (3, 1), (2, 15), (5, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAAABABBAB_leaf :
    certifyV3Drop9 240 0 27 0 632 31 [(6, 3), (3, 1), (2, 3), (3, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAABBAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 15), (5, 1), (2, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAABBBBAAA_leaf :
    certifyV3Drop9 240 0 24 3 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 15)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBABAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 3), (3, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBBAAAABBA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 1), (2, 1), (2, 31), (6, 1), (2, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BBABBAAAAA_leaf :
    certifyV3Drop9 240 0 22 5 632 1 [(2, 1), (2, 3), (3, 1), (2, 63)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAABAAABA_leaf :
    certifyV3Drop9 240 0 26 1 632 1 [(2, 15), (5, 15), (5, 3)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AAABAAABBB_leaf :
    certifyV3Drop9 240 0 27 0 632 15 [(5, 15), (5, 1), (2, 1), (2, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABAAAABAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 31), (6, 7), (4, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_ABBAAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 3 [(3, 1), (2, 127), (8, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_AABAAAABAA_leaf :
    certifyV3Drop9 240 0 25 2 632 7 [(4, 31), (6, 7)] = true := by
  decide

set_option maxHeartbeats 4000000 in
theorem v4_q11_BAAAAAAAAB_leaf :
    certifyV3Drop9 240 0 27 0 632 1 [(2, 511), (10, 1)] = true := by
  decide

end CollatzLean
