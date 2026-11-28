import CollatzLean.WideTightGapPartition
import CollatzLean.TropicalV3Cert10S1
import CollatzLean.TropicalV3Cert10S2
import CollatzLean.TropicalV3Cert10S3
import CollatzLean.TropicalV3Cert10S4
import CollatzLean.TropicalV3Cert10S5
import CollatzLean.TropicalV3Cert10S6
import CollatzLean.TropicalV3Cert10S7
import CollatzLean.TropicalV3Cert10S8

namespace CollatzLean

/-!
# Phase 61 Milestone 2B: Pure-Kernel `popcount ≤ 10` Closure via `tropicalV3Pot`

Proves `odd_gt_134m_popcount_le_ten_tropicalV3_drop`: for **every** odd `x > 134,217,728`
with `popcount x ≤ 10`, there exists a Syracuse stopping time `1 ≤ k ≤ 8` strictly decreasing
`tropicalV3Pot (iterSyracuse k x) < tropicalV3Pot x`, using pure-kernel `decide` / `rfl`
certificates (zero `Lean.ofReduceBool`, zero `sorryAx`).
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v3_q2_cert_61 :
    certifyV3Drop 250 0 27 0 758 1 [(1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v3_q3_cert_61 :
    certifyV3Drop 250 0 27 0 744 1 [(1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v3_q4_cert_61 :
    certifyV3Drop 250 0 27 0 730 1 [(1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v3_q5_cert_61 :
    certifyV3Drop 250 0 27 0 716 1 [(1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v3_q6_cert_61 :
    certifyV3Drop 250 0 27 0 702 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v3_q7_cert_61 :
    certifyV3Drop 250 0 27 0 688 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 300000 in
private theorem v3_q8_cert_61 :
    certifyV3Drop 250 0 27 0 674 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  decide

private theorem v3_q9_AABA_node :
    certifyV3Drop 246 0 27 0 660 7 [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 7
    [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 7), (3, 1), (1, 1), (1, 1)] 0
    7 [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_AABAA_leaf, v3_q9_AABAB_leaf]
  rfl

private theorem v3_q9_AABBB_node :
    certifyV3Drop 245 0 27 0 660 7 [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 7
    [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_AABBBA_leaf, v3_q9_AABBBB_leaf]
  rfl

private theorem v3_q9_AABB_node :
    certifyV3Drop 246 0 27 0 660 7 [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 7
    [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_AABBA_leaf, v3_q9_AABBB_node]
  rfl

private theorem v3_q9_AAB_node :
    certifyV3Drop 247 0 27 0 660 7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 660 7
    [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_AABA_node, v3_q9_AABB_node]
  rfl

private theorem v3_q9_AA_node :
    certifyV3Drop 248 0 27 0 660 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 660 7
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    15 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_AAA_leaf, v3_q9_AAB_node]
  rfl

private theorem v3_q9_ABAA_node :
    certifyV3Drop 246 0 27 0 660 3 [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 3
    [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 15), (4, 1), (1, 1), (1, 1)] 0
    3 [(3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABAAA_leaf, v3_q9_ABAAB_leaf]
  rfl

private theorem v3_q9_ABABA_node :
    certifyV3Drop 245 0 27 0 660 3 [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 3
    [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 7), (3, 1), (1, 1)] 0
    3 [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABABAA_leaf, v3_q9_ABABAB_leaf]
  rfl

private theorem v3_q9_ABABBB_node :
    certifyV3Drop 244 0 27 0 660 3 [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABABBBA_leaf, v3_q9_ABABBBB_leaf]
  rfl

private theorem v3_q9_ABABB_node :
    certifyV3Drop 245 0 27 0 660 3 [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 3
    [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABABBA_leaf, v3_q9_ABABBB_node]
  rfl

private theorem v3_q9_ABAB_node :
    certifyV3Drop 246 0 27 0 660 3 [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 3
    [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABABA_node, v3_q9_ABABB_node]
  rfl

private theorem v3_q9_ABA_node :
    certifyV3Drop 247 0 27 0 660 3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 660 3
    [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABAA_node, v3_q9_ABAB_node]
  rfl

private theorem v3_q9_ABBABB_node :
    certifyV3Drop 244 0 27 0 660 3 [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBABBA_leaf, v3_q9_ABBABBB_leaf]
  rfl

private theorem v3_q9_ABBAB_node :
    certifyV3Drop 245 0 27 0 660 3 [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 3
    [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBABA_leaf, v3_q9_ABBABB_node]
  rfl

private theorem v3_q9_ABBA_node :
    certifyV3Drop 246 0 27 0 660 3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 3
    [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBAA_leaf, v3_q9_ABBAB_node]
  rfl

private theorem v3_q9_ABBBAB_node :
    certifyV3Drop 244 0 27 0 660 3 [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBBABA_leaf, v3_q9_ABBBABB_leaf]
  rfl

private theorem v3_q9_ABBBA_node :
    certifyV3Drop 245 0 27 0 660 3 [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 3
    [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBBAA_leaf, v3_q9_ABBBAB_node]
  rfl

private theorem v3_q9_ABBBBA_node :
    certifyV3Drop 244 0 27 0 660 3 [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBBBAA_leaf, v3_q9_ABBBBAB_leaf]
  rfl

private theorem v3_q9_ABBBBB_node :
    certifyV3Drop 244 0 27 0 660 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBBBBA_leaf, v3_q9_ABBBBBB_leaf]
  rfl

private theorem v3_q9_ABBBB_node :
    certifyV3Drop 245 0 27 0 660 3 [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBBBA_node, v3_q9_ABBBBB_node]
  rfl

private theorem v3_q9_ABBB_node :
    certifyV3Drop 246 0 27 0 660 3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 3
    [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBBA_node, v3_q9_ABBBB_node]
  rfl

private theorem v3_q9_ABB_node :
    certifyV3Drop 247 0 27 0 660 3 [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 660 3
    [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABBA_node, v3_q9_ABBB_node]
  rfl

private theorem v3_q9_AB_node :
    certifyV3Drop 248 0 27 0 660 3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 660 3
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_ABA_node, v3_q9_ABB_node]
  rfl

private theorem v3_q9_A_node :
    certifyV3Drop 249 0 27 0 660 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 248 0 27 0 660 3
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_AA_node, v3_q9_AB_node]
  rfl

private theorem v3_q9_BAABB_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BAABBA_leaf, v3_q9_BAABBB_leaf]
  rfl

private theorem v3_q9_BAAB_node :
    certifyV3Drop 246 0 27 0 660 1 [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 1
    [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BAABA_leaf, v3_q9_BAABB_node]
  rfl

private theorem v3_q9_BAA_node :
    certifyV3Drop 247 0 27 0 660 1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 660 1
    [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BAAA_leaf, v3_q9_BAAB_node]
  rfl

private theorem v3_q9_BABABB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABABBA_leaf, v3_q9_BABABBB_leaf]
  rfl

private theorem v3_q9_BABAB_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABABA_leaf, v3_q9_BABABB_node]
  rfl

private theorem v3_q9_BABA_node :
    certifyV3Drop 246 0 27 0 660 1 [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 1
    [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABAA_leaf, v3_q9_BABAB_node]
  rfl

private theorem v3_q9_BABBAB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 0
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABBABA_leaf, v3_q9_BABBABB_leaf]
  rfl

private theorem v3_q9_BABBA_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABBAA_leaf, v3_q9_BABBAB_node]
  rfl

private theorem v3_q9_BABBBA_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABBBAA_leaf, v3_q9_BABBBAB_leaf]
  rfl

private theorem v3_q9_BABBBB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABBBBA_leaf, v3_q9_BABBBBB_leaf]
  rfl

private theorem v3_q9_BABBB_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABBBA_node, v3_q9_BABBBB_node]
  rfl

private theorem v3_q9_BABB_node :
    certifyV3Drop 246 0 27 0 660 1 [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 1
    [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABBA_node, v3_q9_BABBB_node]
  rfl

private theorem v3_q9_BAB_node :
    certifyV3Drop 247 0 27 0 660 1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 660 1
    [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BABA_node, v3_q9_BABB_node]
  rfl

private theorem v3_q9_BA_node :
    certifyV3Drop 248 0 27 0 660 1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 660 1
    [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BAA_node, v3_q9_BAB_node]
  rfl

private theorem v3_q9_BBAAB_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBAABA_leaf, v3_q9_BBAABB_leaf]
  rfl

private theorem v3_q9_BBAA_node :
    certifyV3Drop 246 0 27 0 660 1 [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 1
    [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBAAA_leaf, v3_q9_BBAAB_node]
  rfl

private theorem v3_q9_BBABAB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 0
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBABABA_leaf, v3_q9_BBABABB_leaf]
  rfl

private theorem v3_q9_BBABA_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBABAA_leaf, v3_q9_BBABAB_node]
  rfl

private theorem v3_q9_BBABBA_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBABBAA_leaf, v3_q9_BBABBAB_leaf]
  rfl

private theorem v3_q9_BBABBB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBABBBA_leaf, v3_q9_BBABBBB_leaf]
  rfl

private theorem v3_q9_BBABB_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBABBA_node, v3_q9_BBABBB_node]
  rfl

private theorem v3_q9_BBAB_node :
    certifyV3Drop 246 0 27 0 660 1 [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 1
    [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBABA_node, v3_q9_BBABB_node]
  rfl

private theorem v3_q9_BBA_node :
    certifyV3Drop 247 0 27 0 660 1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 660 1
    [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBAA_node, v3_q9_BBAB_node]
  rfl

private theorem v3_q9_BBBABBB_node :
    certifyV3Drop 243 0 27 0 660 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 660 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q9_BBBABBBA_leaf, v3_q9_BBBABBBB_leaf]
  rfl

private theorem v3_q9_BBBABB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBABBA_leaf, v3_q9_BBBABBB_node]
  rfl

private theorem v3_q9_BBBAB_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBABA_leaf, v3_q9_BBBABB_node]
  rfl

private theorem v3_q9_BBBA_node :
    certifyV3Drop 246 0 27 0 660 1 [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 1
    [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBAA_leaf, v3_q9_BBBAB_node]
  rfl

private theorem v3_q9_BBBBAB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBBABA_leaf, v3_q9_BBBBABB_leaf]
  rfl

private theorem v3_q9_BBBBA_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBBAA_leaf, v3_q9_BBBBAB_node]
  rfl

private theorem v3_q9_BBBBBB_node :
    certifyV3Drop 244 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 660 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBBBBA_leaf, v3_q9_BBBBBBB_leaf]
  rfl

private theorem v3_q9_BBBBB_node :
    certifyV3Drop 245 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 660 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBBBA_leaf, v3_q9_BBBBBB_node]
  rfl

private theorem v3_q9_BBBB_node :
    certifyV3Drop 246 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 660 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBBA_node, v3_q9_BBBBB_node]
  rfl

private theorem v3_q9_BBB_node :
    certifyV3Drop 247 0 27 0 660 1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 660 1
    [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBBA_node, v3_q9_BBBB_node]
  rfl

private theorem v3_q9_BB_node :
    certifyV3Drop 248 0 27 0 660 1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 660 1
    [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BBA_node, v3_q9_BBB_node]
  rfl

private theorem v3_q9_B_node :
    certifyV3Drop 249 0 27 0 660 1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 248 0 27 0 660 1
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_BA_node, v3_q9_BB_node]
  rfl

private theorem v3_q9__node :
    certifyV3Drop 250 0 27 0 660 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 249 0 27 0 660 1
    [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q9_A_node, v3_q9_B_node]
  rfl

private theorem v3_q10_AAABA_node :
    certifyV3Drop 245 0 27 0 646 15 [(5, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 15
    [(5, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    15 [(5, 7), (3, 1), (1, 1), (1, 1)] 0
    15 [(5, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AAABAA_leaf, v3_q10_AAABAB_leaf]
  rfl

private theorem v3_q10_AAABBB_node :
    certifyV3Drop 244 0 27 0 646 15 [(5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 15
    [(5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    15 [(5, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    15 [(5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AAABBBA_leaf, v3_q10_AAABBBB_leaf]
  rfl

private theorem v3_q10_AAABB_node :
    certifyV3Drop 245 0 27 0 646 15 [(5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 15
    [(5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    15 [(5, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    15 [(5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AAABBA_leaf, v3_q10_AAABBB_node]
  rfl

private theorem v3_q10_AAAB_node :
    certifyV3Drop 246 0 27 0 646 15 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 15
    [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    15 [(5, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    15 [(5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AAABA_node, v3_q10_AAABB_node]
  rfl

private theorem v3_q10_AAA_node :
    certifyV3Drop 247 0 27 0 646 15 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 15
    [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    31 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    15 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AAAA_leaf, v3_q10_AAAB_node]
  rfl

private theorem v3_q10_AABAAB_node :
    certifyV3Drop 244 0 27 0 646 7 [(4, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 7
    [(4, 7), (4, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 7), (4, 3), (2, 1), (1, 1)] 0
    7 [(4, 7), (4, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABAABA_leaf, v3_q10_AABAABB_leaf]
  rfl

private theorem v3_q10_AABAA_node :
    certifyV3Drop 245 0 27 0 646 7 [(4, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 7
    [(4, 7), (3, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 15), (4, 1), (1, 1), (1, 1)] 0
    7 [(4, 7), (4, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABAAA_leaf, v3_q10_AABAAB_node]
  rfl

private theorem v3_q10_AABABA_node :
    certifyV3Drop 244 0 27 0 646 7 [(4, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 7
    [(4, 3), (3, 3), (2, 1), (1, 1), (1, 1)]
    7 [(4, 3), (3, 7), (3, 1), (1, 1)] 0
    7 [(4, 3), (3, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABABAA_leaf, v3_q10_AABABAB_leaf]
  rfl

private theorem v3_q10_AABABBA_node :
    certifyV3Drop 243 0 27 0 646 7 [(4, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 7
    [(4, 3), (3, 1), (2, 3), (2, 1), (1, 1)]
    7 [(4, 3), (3, 1), (2, 7), (3, 1)] 0
    7 [(4, 3), (3, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABABBAA_leaf, v3_q10_AABABBAB_leaf]
  rfl

private theorem v3_q10_AABABBB_node :
    certifyV3Drop 243 0 27 0 646 7 [(4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 7
    [(4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    7 [(4, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0
    7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABABBBA_leaf, v3_q10_AABABBBB_leaf]
  rfl

private theorem v3_q10_AABABB_node :
    certifyV3Drop 244 0 27 0 646 7 [(4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 7
    [(4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0
    7 [(4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABABBA_node, v3_q10_AABABBB_node]
  rfl

private theorem v3_q10_AABAB_node :
    certifyV3Drop 245 0 27 0 646 7 [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 7
    [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0
    7 [(4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABABA_node, v3_q10_AABABB_node]
  rfl

private theorem v3_q10_AABA_node :
    certifyV3Drop 246 0 27 0 646 7 [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 7
    [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0
    7 [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABAA_node, v3_q10_AABAB_node]
  rfl

private theorem v3_q10_AABBABB_node :
    certifyV3Drop 243 0 27 0 646 7 [(4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 7
    [(4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0
    7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBABBA_leaf, v3_q10_AABBABBB_leaf]
  rfl

private theorem v3_q10_AABBAB_node :
    certifyV3Drop 244 0 27 0 646 7 [(4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 7
    [(4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0
    7 [(4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBABA_leaf, v3_q10_AABBABB_node]
  rfl

private theorem v3_q10_AABBA_node :
    certifyV3Drop 245 0 27 0 646 7 [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 7
    [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBAA_leaf, v3_q10_AABBAB_node]
  rfl

private theorem v3_q10_AABBBAB_node :
    certifyV3Drop 243 0 27 0 646 7 [(4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 7
    [(4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0
    7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBBABA_leaf, v3_q10_AABBBABB_leaf]
  rfl

private theorem v3_q10_AABBBA_node :
    certifyV3Drop 244 0 27 0 646 7 [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 7
    [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBBAA_leaf, v3_q10_AABBBAB_node]
  rfl

private theorem v3_q10_AABBBBAB_node :
    certifyV3Drop 242 0 27 0 646 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 7
    [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1
    7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_AABBBBABA_leaf, v3_q10_AABBBBABB_leaf]
  rfl

private theorem v3_q10_AABBBBA_node :
    certifyV3Drop 243 0 27 0 646 7 [(4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 7
    [(4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0
    7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBBBAA_leaf, v3_q10_AABBBBAB_node]
  rfl

private theorem v3_q10_AABBBBB_node :
    certifyV3Drop 243 0 27 0 646 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBBBBA_leaf, v3_q10_AABBBBBB_leaf]
  rfl

private theorem v3_q10_AABBBB_node :
    certifyV3Drop 244 0 27 0 646 7 [(4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBBBA_node, v3_q10_AABBBBB_node]
  rfl

private theorem v3_q10_AABBB_node :
    certifyV3Drop 245 0 27 0 646 7 [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 7
    [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBBA_node, v3_q10_AABBBB_node]
  rfl

private theorem v3_q10_AABB_node :
    certifyV3Drop 246 0 27 0 646 7 [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 7
    [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABBA_node, v3_q10_AABBB_node]
  rfl

private theorem v3_q10_AAB_node :
    certifyV3Drop 247 0 27 0 646 7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 7
    [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AABA_node, v3_q10_AABB_node]
  rfl

private theorem v3_q10_AA_node :
    certifyV3Drop 248 0 27 0 646 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 646 7
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    15 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AAA_node, v3_q10_AAB_node]
  rfl

private theorem v3_q10_ABAAA_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 15), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 15), (4, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 31), (5, 1), (1, 1), (1, 1)] 0
    3 [(3, 15), (5, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAAAA_leaf, v3_q10_ABAAAB_leaf]
  rfl

private theorem v3_q10_ABAABAB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 7), (4, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 7), (4, 3), (3, 1), (1, 1), (1, 1)]
    3 [(3, 7), (4, 3), (3, 3), (2, 1)] 0
    3 [(3, 7), (4, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAABABA_leaf, v3_q10_ABAABABB_leaf]
  rfl

private theorem v3_q10_ABAABA_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 7), (4, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 7), (4, 3), (2, 1), (1, 1), (1, 1)]
    3 [(3, 7), (4, 7), (3, 1), (1, 1)] 0
    3 [(3, 7), (4, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAABAA_leaf, v3_q10_ABAABAB_node]
  rfl

private theorem v3_q10_ABAABBA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 7), (4, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 7), (4, 1), (2, 3), (2, 1), (1, 1)]
    3 [(3, 7), (4, 1), (2, 7), (3, 1)] 0
    3 [(3, 7), (4, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAABBAA_leaf, v3_q10_ABAABBAB_leaf]
  rfl

private theorem v3_q10_ABAABBB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 0
    3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAABBBA_leaf, v3_q10_ABAABBBB_leaf]
  rfl

private theorem v3_q10_ABAABB_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 0
    3 [(3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAABBA_node, v3_q10_ABAABBB_node]
  rfl

private theorem v3_q10_ABAAB_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 0
    3 [(3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAABA_node, v3_q10_ABAABB_node]
  rfl

private theorem v3_q10_ABAA_node :
    certifyV3Drop 246 0 27 0 646 3 [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 3
    [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAAA_node, v3_q10_ABAAB_node]
  rfl

private theorem v3_q10_ABABAA_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 3), (3, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 3), (3, 7), (3, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 15), (4, 1), (1, 1)] 0
    3 [(3, 3), (3, 7), (4, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABAAA_leaf, v3_q10_ABABAAB_leaf]
  rfl

private theorem v3_q10_ABABABA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 3), (3, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 3), (3, 3), (3, 3), (2, 1), (1, 1)]
    3 [(3, 3), (3, 3), (3, 7), (3, 1)] 0
    3 [(3, 3), (3, 3), (3, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABABAA_leaf, v3_q10_ABABABAB_leaf]
  rfl

private theorem v3_q10_ABABABBA_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 3), (3, 3), (3, 1), (2, 3), (2, 1)]
    3 [(3, 3), (3, 3), (3, 1), (2, 7)] 2
    3 [(3, 3), (3, 3), (3, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_ABABABBAA_leaf, v3_q10_ABABABBAB_leaf]
  rfl

private theorem v3_q10_ABABABBB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)]
    3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 3)] 1
    3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABABABBBA_leaf, v3_q10_ABABABBBB_leaf]
  rfl

private theorem v3_q10_ABABABB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 0
    3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABABBA_node, v3_q10_ABABABBB_node]
  rfl

private theorem v3_q10_ABABAB_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 0
    3 [(3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABABA_node, v3_q10_ABABABB_node]
  rfl

private theorem v3_q10_ABABA_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 0
    3 [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABAA_node, v3_q10_ABABAB_node]
  rfl

private theorem v3_q10_ABABBAA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 3), (3, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 3), (3, 1), (2, 7), (3, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 15), (4, 1)] 0
    3 [(3, 3), (3, 1), (2, 7), (4, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABBAAA_leaf, v3_q10_ABABBAAB_leaf]
  rfl

private theorem v3_q10_ABABBABA_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 3), (3, 1), (2, 3), (3, 3), (2, 1)]
    3 [(3, 3), (3, 1), (2, 3), (3, 7)] 2
    3 [(3, 3), (3, 1), (2, 3), (3, 3), (3, 1)] (by decide)]
  rw [v3_q10_ABABBABAA_leaf, v3_q10_ABABBABAB_leaf]
  rfl

private theorem v3_q10_ABABBABB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 3)] 1
    3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABABBABBA_leaf, v3_q10_ABABBABBB_leaf]
  rfl

private theorem v3_q10_ABABBAB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 0
    3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABBABA_node, v3_q10_ABABBABB_node]
  rfl

private theorem v3_q10_ABABBA_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABBAA_node, v3_q10_ABABBAB_node]
  rfl

private theorem v3_q10_ABABBBAB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 3)] 1
    3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABABBBABA_leaf, v3_q10_ABABBBABB_leaf]
  rfl

private theorem v3_q10_ABABBBA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABBBAA_leaf, v3_q10_ABABBBAB_node]
  rfl

private theorem v3_q10_ABABBBBA_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)]
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 7)] 2
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_ABABBBBAA_leaf, v3_q10_ABABBBBAB_leaf]
  rfl

private theorem v3_q10_ABABBBBB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABABBBBBA_leaf, v3_q10_ABABBBBBB_leaf]
  rfl

private theorem v3_q10_ABABBBB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABBBBA_node, v3_q10_ABABBBBB_node]
  rfl

private theorem v3_q10_ABABBB_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABBBA_node, v3_q10_ABABBBB_node]
  rfl

private theorem v3_q10_ABABB_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABBA_node, v3_q10_ABABBB_node]
  rfl

private theorem v3_q10_ABAB_node :
    certifyV3Drop 246 0 27 0 646 3 [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 3
    [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABABA_node, v3_q10_ABABB_node]
  rfl

private theorem v3_q10_ABA_node :
    certifyV3Drop 247 0 27 0 646 3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 3
    [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABAA_node, v3_q10_ABAB_node]
  rfl

private theorem v3_q10_ABBAABA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 7), (4, 3), (2, 1), (1, 1)]
    3 [(3, 1), (2, 7), (4, 7), (3, 1)] 0
    3 [(3, 1), (2, 7), (4, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBAABAA_leaf, v3_q10_ABBAABAB_leaf]
  rfl

private theorem v3_q10_ABBAABB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 0
    3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBAABBA_leaf, v3_q10_ABBAABBB_leaf]
  rfl

private theorem v3_q10_ABBAAB_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 0
    3 [(3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBAABA_node, v3_q10_ABBAABB_node]
  rfl

private theorem v3_q10_ABBAA_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBAAA_leaf, v3_q10_ABBAAB_node]
  rfl

private theorem v3_q10_ABBABAA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 3), (3, 7), (3, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 15), (4, 1)] 0
    3 [(3, 1), (2, 3), (3, 7), (4, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBABAAA_leaf, v3_q10_ABBABAAB_leaf]
  rfl

private theorem v3_q10_ABBABABB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 3)] 1
    3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBABABBA_leaf, v3_q10_ABBABABBB_leaf]
  rfl

private theorem v3_q10_ABBABAB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 0
    3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBABABA_leaf, v3_q10_ABBABABB_node]
  rfl

private theorem v3_q10_ABBABA_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 0
    3 [(3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBABAA_node, v3_q10_ABBABAB_node]
  rfl

private theorem v3_q10_ABBABBAB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 3)] 1
    3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBABBABA_leaf, v3_q10_ABBABBABB_leaf]
  rfl

private theorem v3_q10_ABBABBA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBABBAA_leaf, v3_q10_ABBABBAB_node]
  rfl

private theorem v3_q10_ABBABBBA_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)]
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 7)] 2
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_ABBABBBAA_leaf, v3_q10_ABBABBBAB_leaf]
  rfl

private theorem v3_q10_ABBABBBB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBABBBBA_leaf, v3_q10_ABBABBBBB_leaf]
  rfl

private theorem v3_q10_ABBABBB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBABBBA_node, v3_q10_ABBABBBB_node]
  rfl

private theorem v3_q10_ABBABB_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBABBA_node, v3_q10_ABBABBB_node]
  rfl

private theorem v3_q10_ABBAB_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBABA_node, v3_q10_ABBABB_node]
  rfl

private theorem v3_q10_ABBA_node :
    certifyV3Drop 246 0 27 0 646 3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 3
    [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBAA_node, v3_q10_ABBAB_node]
  rfl

private theorem v3_q10_ABBBAABB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 3)] 1
    3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBBAABBA_leaf, v3_q10_ABBBAABBB_leaf]
  rfl

private theorem v3_q10_ABBBAAB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 0
    3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBAABA_leaf, v3_q10_ABBBAABB_node]
  rfl

private theorem v3_q10_ABBBAA_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBAAA_leaf, v3_q10_ABBBAAB_node]
  rfl

private theorem v3_q10_ABBBABAB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 3)] 1
    3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBBABABA_leaf, v3_q10_ABBBABABB_leaf]
  rfl

private theorem v3_q10_ABBBABA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 0
    3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBABAA_leaf, v3_q10_ABBBABAB_node]
  rfl

private theorem v3_q10_ABBBABBA_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)]
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 7)] 2
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_ABBBABBAA_leaf, v3_q10_ABBBABBAB_leaf]
  rfl

private theorem v3_q10_ABBBABBB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBBABBBA_leaf, v3_q10_ABBBABBBB_leaf]
  rfl

private theorem v3_q10_ABBBABB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBABBA_node, v3_q10_ABBBABBB_node]
  rfl

private theorem v3_q10_ABBBAB_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBABA_node, v3_q10_ABBBABB_node]
  rfl

private theorem v3_q10_ABBBA_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBAA_node, v3_q10_ABBBAB_node]
  rfl

private theorem v3_q10_ABBBBAA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBBAAA_leaf, v3_q10_ABBBBAAB_leaf]
  rfl

private theorem v3_q10_ABBBBABA_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 7)] 2
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] (by decide)]
  rw [v3_q10_ABBBBABAA_leaf, v3_q10_ABBBBABAB_leaf]
  rfl

private theorem v3_q10_ABBBBABB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBBBABBA_leaf, v3_q10_ABBBBABBB_leaf]
  rfl

private theorem v3_q10_ABBBBAB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBBABA_node, v3_q10_ABBBBABB_node]
  rfl

private theorem v3_q10_ABBBBA_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBBAA_node, v3_q10_ABBBBAB_node]
  rfl

private theorem v3_q10_ABBBBBAB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBBBBABA_leaf, v3_q10_ABBBBBABB_leaf]
  rfl

private theorem v3_q10_ABBBBBA_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBBBAA_leaf, v3_q10_ABBBBBAB_node]
  rfl

private theorem v3_q10_ABBBBBBA_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_ABBBBBBAA_leaf, v3_q10_ABBBBBBAB_leaf]
  rfl

private theorem v3_q10_ABBBBBBB_node :
    certifyV3Drop 242 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_ABBBBBBBA_leaf, v3_q10_ABBBBBBBB_leaf]
  rfl

private theorem v3_q10_ABBBBBB_node :
    certifyV3Drop 243 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBBBBA_node, v3_q10_ABBBBBBB_node]
  rfl

private theorem v3_q10_ABBBBB_node :
    certifyV3Drop 244 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBBBA_node, v3_q10_ABBBBBB_node]
  rfl

private theorem v3_q10_ABBBB_node :
    certifyV3Drop 245 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBBA_node, v3_q10_ABBBBB_node]
  rfl

private theorem v3_q10_ABBB_node :
    certifyV3Drop 246 0 27 0 646 3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 3
    [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBBA_node, v3_q10_ABBBB_node]
  rfl

private theorem v3_q10_ABB_node :
    certifyV3Drop 247 0 27 0 646 3 [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 3
    [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABBA_node, v3_q10_ABBB_node]
  rfl

private theorem v3_q10_AB_node :
    certifyV3Drop 248 0 27 0 646 3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 646 3
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_ABA_node, v3_q10_ABB_node]
  rfl

private theorem v3_q10_A_node :
    certifyV3Drop 249 0 27 0 646 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 248 0 27 0 646 3
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_AA_node, v3_q10_AB_node]
  rfl

private theorem v3_q10_BAAABB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 15), (5, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAAABBA_leaf, v3_q10_BAAABBB_leaf]
  rfl

private theorem v3_q10_BAAAB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 15), (5, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAAABA_leaf, v3_q10_BAAABB_node]
  rfl

private theorem v3_q10_BAAA_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 31), (5, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAAAA_leaf, v3_q10_BAAAB_node]
  rfl

private theorem v3_q10_BAABABB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 3), (3, 1), (2, 3), (2, 1)] 0
    1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABABBA_leaf, v3_q10_BAABABBB_leaf]
  rfl

private theorem v3_q10_BAABAB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 3), (3, 3), (2, 1), (1, 1)] 0
    1 [(2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABABA_leaf, v3_q10_BAABABB_node]
  rfl

private theorem v3_q10_BAABA_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 7), (3, 1), (1, 1), (1, 1)] 0
    1 [(2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABAA_leaf, v3_q10_BAABAB_node]
  rfl

private theorem v3_q10_BAABBABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 3)] 1
    1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BAABBABBA_leaf, v3_q10_BAABBABBB_leaf]
  rfl

private theorem v3_q10_BAABBAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 3), (3, 3), (2, 1)] 0
    1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABBABA_leaf, v3_q10_BAABBABB_node]
  rfl

private theorem v3_q10_BAABBA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 7), (3, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABBAA_leaf, v3_q10_BAABBAB_node]
  rfl

private theorem v3_q10_BAABBBAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 3)] 1
    1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BAABBBABA_leaf, v3_q10_BAABBBABB_leaf]
  rfl

private theorem v3_q10_BAABBBA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 1), (2, 7), (3, 1)] 0
    1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABBBAA_leaf, v3_q10_BAABBBAB_node]
  rfl

private theorem v3_q10_BAABBBB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABBBBA_leaf, v3_q10_BAABBBBB_leaf]
  rfl

private theorem v3_q10_BAABBB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABBBA_node, v3_q10_BAABBBB_node]
  rfl

private theorem v3_q10_BAABB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABBA_node, v3_q10_BAABBB_node]
  rfl

private theorem v3_q10_BAAB_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAABA_node, v3_q10_BAABB_node]
  rfl

private theorem v3_q10_BAA_node :
    certifyV3Drop 247 0 27 0 646 1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 1
    [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAAA_node, v3_q10_BAAB_node]
  rfl

private theorem v3_q10_BABAABB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 7), (4, 1), (2, 3), (2, 1)] 0
    1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABAABBA_leaf, v3_q10_BABAABBB_leaf]
  rfl

private theorem v3_q10_BABAAB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 7), (4, 3), (2, 1), (1, 1)] 0
    1 [(2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABAABA_leaf, v3_q10_BABAABB_node]
  rfl

private theorem v3_q10_BABAA_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 15), (4, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABAAA_leaf, v3_q10_BABAAB_node]
  rfl

private theorem v3_q10_BABABABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 3)] 1
    1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABABABBA_leaf, v3_q10_BABABABBB_leaf]
  rfl

private theorem v3_q10_BABABAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 3), (3, 3), (2, 1)] 0
    1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABABABA_leaf, v3_q10_BABABABB_node]
  rfl

private theorem v3_q10_BABABA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 7), (3, 1), (1, 1)] 0
    1 [(2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABABAA_leaf, v3_q10_BABABAB_node]
  rfl

private theorem v3_q10_BABABBAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 3)] 1
    1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABABBABA_leaf, v3_q10_BABABBABB_leaf]
  rfl

private theorem v3_q10_BABABBA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 1), (2, 7), (3, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABABBAA_leaf, v3_q10_BABABBAB_node]
  rfl

private theorem v3_q10_BABABBBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)]
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 7)] 2
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BABABBBAA_leaf, v3_q10_BABABBBAB_leaf]
  rfl

private theorem v3_q10_BABABBBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABABBBBA_leaf, v3_q10_BABABBBBB_leaf]
  rfl

private theorem v3_q10_BABABBB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABABBBA_node, v3_q10_BABABBBB_node]
  rfl

private theorem v3_q10_BABABB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABABBA_node, v3_q10_BABABBB_node]
  rfl

private theorem v3_q10_BABAB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABABA_node, v3_q10_BABABB_node]
  rfl

private theorem v3_q10_BABA_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABAA_node, v3_q10_BABAB_node]
  rfl

private theorem v3_q10_BABBAABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 3)] 1
    1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABBAABBA_leaf, v3_q10_BABBAABBB_leaf]
  rfl

private theorem v3_q10_BABBAAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 7), (4, 3), (2, 1)] 0
    1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBAABA_leaf, v3_q10_BABBAABB_node]
  rfl

private theorem v3_q10_BABBAA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 15), (4, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBAAA_leaf, v3_q10_BABBAAB_node]
  rfl

private theorem v3_q10_BABBABAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 3)] 1
    1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABBABABA_leaf, v3_q10_BABBABABB_leaf]
  rfl

private theorem v3_q10_BABBABA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (3, 7), (3, 1)] 0
    1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBABAA_leaf, v3_q10_BABBABAB_node]
  rfl

private theorem v3_q10_BABBABBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)]
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 7)] 2
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BABBABBAA_leaf, v3_q10_BABBABBAB_leaf]
  rfl

private theorem v3_q10_BABBABBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABBABBBA_leaf, v3_q10_BABBABBBB_leaf]
  rfl

private theorem v3_q10_BABBABB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBABBA_node, v3_q10_BABBABBB_node]
  rfl

private theorem v3_q10_BABBAB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBABA_node, v3_q10_BABBABB_node]
  rfl

private theorem v3_q10_BABBA_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBAA_node, v3_q10_BABBAB_node]
  rfl

private theorem v3_q10_BABBBAAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 3)] 1
    1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABBBAABA_leaf, v3_q10_BABBBAABB_leaf]
  rfl

private theorem v3_q10_BABBBAA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 15), (4, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBBAAA_leaf, v3_q10_BABBBAAB_node]
  rfl

private theorem v3_q10_BABBBABA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 7)] 2
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1)] (by decide)]
  rw [v3_q10_BABBBABAA_leaf, v3_q10_BABBBABAB_leaf]
  rfl

private theorem v3_q10_BABBBABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABBBABBA_leaf, v3_q10_BABBBABBB_leaf]
  rfl

private theorem v3_q10_BABBBAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBBABA_node, v3_q10_BABBBABB_node]
  rfl

private theorem v3_q10_BABBBA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBBAA_node, v3_q10_BABBBAB_node]
  rfl

private theorem v3_q10_BABBBBAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABBBBABA_leaf, v3_q10_BABBBBABB_leaf]
  rfl

private theorem v3_q10_BABBBBA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBBBAA_leaf, v3_q10_BABBBBAB_node]
  rfl

private theorem v3_q10_BABBBBBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BABBBBBAA_leaf, v3_q10_BABBBBBAB_leaf]
  rfl

private theorem v3_q10_BABBBBBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BABBBBBBA_leaf, v3_q10_BABBBBBBB_leaf]
  rfl

private theorem v3_q10_BABBBBB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBBBBA_node, v3_q10_BABBBBBB_node]
  rfl

private theorem v3_q10_BABBBB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBBBA_node, v3_q10_BABBBBB_node]
  rfl

private theorem v3_q10_BABBB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBBA_node, v3_q10_BABBBB_node]
  rfl

private theorem v3_q10_BABB_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABBA_node, v3_q10_BABBB_node]
  rfl

private theorem v3_q10_BAB_node :
    certifyV3Drop 247 0 27 0 646 1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 1
    [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BABA_node, v3_q10_BABB_node]
  rfl

private theorem v3_q10_BA_node :
    certifyV3Drop 248 0 27 0 646 1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 646 1
    [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BAA_node, v3_q10_BAB_node]
  rfl

private theorem v3_q10_BBAAAB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 15), (5, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAAABA_leaf, v3_q10_BBAAABB_leaf]
  rfl

private theorem v3_q10_BBAAA_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 31), (5, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAAAA_leaf, v3_q10_BBAAAB_node]
  rfl

private theorem v3_q10_BBAABAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 3), (3, 3), (2, 1)] 0
    1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAABABA_leaf, v3_q10_BBAABABB_leaf]
  rfl

private theorem v3_q10_BBAABA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 7), (3, 1), (1, 1)] 0
    1 [(2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAABAA_leaf, v3_q10_BBAABAB_node]
  rfl

private theorem v3_q10_BBAABBAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 3)] 1
    1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBAABBABA_leaf, v3_q10_BBAABBABB_leaf]
  rfl

private theorem v3_q10_BBAABBA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 1), (2, 7), (3, 1)] 0
    1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAABBAA_leaf, v3_q10_BBAABBAB_node]
  rfl

private theorem v3_q10_BBAABBB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAABBBA_leaf, v3_q10_BBAABBBB_leaf]
  rfl

private theorem v3_q10_BBAABB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAABBA_node, v3_q10_BBAABBB_node]
  rfl

private theorem v3_q10_BBAAB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAABA_node, v3_q10_BBAABB_node]
  rfl

private theorem v3_q10_BBAA_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAAA_node, v3_q10_BBAAB_node]
  rfl

private theorem v3_q10_BBABAAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 7), (4, 3), (2, 1)] 0
    1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABAABA_leaf, v3_q10_BBABAABB_leaf]
  rfl

private theorem v3_q10_BBABAA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 15), (4, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABAAA_leaf, v3_q10_BBABAAB_node]
  rfl

private theorem v3_q10_BBABABAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 3)] 1
    1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBABABABA_leaf, v3_q10_BBABABABB_leaf]
  rfl

private theorem v3_q10_BBABABA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (3, 7), (3, 1)] 0
    1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABABAA_leaf, v3_q10_BBABABAB_node]
  rfl

private theorem v3_q10_BBABABBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)]
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 7)] 2
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BBABABBAA_leaf, v3_q10_BBABABBAB_leaf]
  rfl

private theorem v3_q10_BBABABBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3)] 1
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBABABBBA_leaf, v3_q10_BBABABBBB_leaf]
  rfl

private theorem v3_q10_BBABABB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABABBA_node, v3_q10_BBABABBB_node]
  rfl

private theorem v3_q10_BBABAB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABABA_node, v3_q10_BBABABB_node]
  rfl

private theorem v3_q10_BBABA_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABAA_node, v3_q10_BBABAB_node]
  rfl

private theorem v3_q10_BBABBAAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 3)] 1
    1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBABBAABA_leaf, v3_q10_BBABBAABB_leaf]
  rfl

private theorem v3_q10_BBABBAA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 15), (4, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABBAAA_leaf, v3_q10_BBABBAAB_node]
  rfl

private theorem v3_q10_BBABBABA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 7)] 2
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1)] (by decide)]
  rw [v3_q10_BBABBABAA_leaf, v3_q10_BBABBABAB_leaf]
  rfl

private theorem v3_q10_BBABBABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3)] 1
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBABBABBA_leaf, v3_q10_BBABBABBB_leaf]
  rfl

private theorem v3_q10_BBABBAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABBABA_node, v3_q10_BBABBABB_node]
  rfl

private theorem v3_q10_BBABBA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABBAA_node, v3_q10_BBABBAB_node]
  rfl

private theorem v3_q10_BBABBBAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3)] 1
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBABBBABA_leaf, v3_q10_BBABBBABB_leaf]
  rfl

private theorem v3_q10_BBABBBA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABBBAA_leaf, v3_q10_BBABBBAB_node]
  rfl

private theorem v3_q10_BBABBBBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7)] 2
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BBABBBBAA_leaf, v3_q10_BBABBBBAB_leaf]
  rfl

private theorem v3_q10_BBABBBBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBABBBBBA_leaf, v3_q10_BBABBBBBB_leaf]
  rfl

private theorem v3_q10_BBABBBB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABBBBA_node, v3_q10_BBABBBBB_node]
  rfl

private theorem v3_q10_BBABBB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABBBA_node, v3_q10_BBABBBB_node]
  rfl

private theorem v3_q10_BBABB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABBA_node, v3_q10_BBABBB_node]
  rfl

private theorem v3_q10_BBAB_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBABA_node, v3_q10_BBABB_node]
  rfl

private theorem v3_q10_BBA_node :
    certifyV3Drop 247 0 27 0 646 1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 1
    [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBAA_node, v3_q10_BBAB_node]
  rfl

private theorem v3_q10_BBBAABA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 7), (4, 7), (3, 1)] 0
    1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBAABAA_leaf, v3_q10_BBBAABAB_leaf]
  rfl

private theorem v3_q10_BBBAABBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBAABBBA_leaf, v3_q10_BBBAABBBB_leaf]
  rfl

private theorem v3_q10_BBBAABB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBAABBA_leaf, v3_q10_BBBAABBB_node]
  rfl

private theorem v3_q10_BBBAAB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBAABA_node, v3_q10_BBBAABB_node]
  rfl

private theorem v3_q10_BBBAA_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBAAA_leaf, v3_q10_BBBAAB_node]
  rfl

private theorem v3_q10_BBBABABA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 7)] 2
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1)] (by decide)]
  rw [v3_q10_BBBABABAA_leaf, v3_q10_BBBABABAB_leaf]
  rfl

private theorem v3_q10_BBBABABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBABABBA_leaf, v3_q10_BBBABABBB_leaf]
  rfl

private theorem v3_q10_BBBABAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBABABA_node, v3_q10_BBBABABB_node]
  rfl

private theorem v3_q10_BBBABA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBABAA_leaf, v3_q10_BBBABAB_node]
  rfl

private theorem v3_q10_BBBABBAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3)] 1
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBABBABA_leaf, v3_q10_BBBABBABB_leaf]
  rfl

private theorem v3_q10_BBBABBA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBABBAA_leaf, v3_q10_BBBABBAB_node]
  rfl

private theorem v3_q10_BBBABBBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7)] 2
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BBBABBBAA_leaf, v3_q10_BBBABBBAB_leaf]
  rfl

private theorem v3_q10_BBBABBBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBABBBBA_leaf, v3_q10_BBBABBBBB_leaf]
  rfl

private theorem v3_q10_BBBABBB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBABBBA_node, v3_q10_BBBABBBB_node]
  rfl

private theorem v3_q10_BBBABB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBABBA_node, v3_q10_BBBABBB_node]
  rfl

private theorem v3_q10_BBBAB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBABA_node, v3_q10_BBBABB_node]
  rfl

private theorem v3_q10_BBBA_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBAA_node, v3_q10_BBBAB_node]
  rfl

private theorem v3_q10_BBBBAABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBBAABBA_leaf, v3_q10_BBBBAABBB_leaf]
  rfl

private theorem v3_q10_BBBBAAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBAABA_leaf, v3_q10_BBBBAABB_node]
  rfl

private theorem v3_q10_BBBBAA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBAAA_leaf, v3_q10_BBBBAAB_node]
  rfl

private theorem v3_q10_BBBBABAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3)] 1
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBBABABA_leaf, v3_q10_BBBBABABB_leaf]
  rfl

private theorem v3_q10_BBBBABA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBABAA_leaf, v3_q10_BBBBABAB_node]
  rfl

private theorem v3_q10_BBBBABBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7)] 2
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BBBBABBAA_leaf, v3_q10_BBBBABBAB_leaf]
  rfl

private theorem v3_q10_BBBBABBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBBABBBA_leaf, v3_q10_BBBBABBBB_leaf]
  rfl

private theorem v3_q10_BBBBABB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBABBA_node, v3_q10_BBBBABBB_node]
  rfl

private theorem v3_q10_BBBBAB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBABA_node, v3_q10_BBBBABB_node]
  rfl

private theorem v3_q10_BBBBA_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBAA_node, v3_q10_BBBBAB_node]
  rfl

private theorem v3_q10_BBBBBABB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBBBABBA_leaf, v3_q10_BBBBBABBB_leaf]
  rfl

private theorem v3_q10_BBBBBAB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBBABA_leaf, v3_q10_BBBBBABB_node]
  rfl

private theorem v3_q10_BBBBBA_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBBAA_leaf, v3_q10_BBBBBAB_node]
  rfl

private theorem v3_q10_BBBBBBAB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBBBBABA_leaf, v3_q10_BBBBBBABB_leaf]
  rfl

private theorem v3_q10_BBBBBBA_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBBBAA_leaf, v3_q10_BBBBBBAB_node]
  rfl

private theorem v3_q10_BBBBBBBA_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] (by decide)]
  rw [v3_q10_BBBBBBBAA_leaf, v3_q10_BBBBBBBAB_leaf]
  rfl

private theorem v3_q10_BBBBBBBB_node :
    certifyV3Drop 242 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 241 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] (by decide)]
  rw [v3_q10_BBBBBBBBA_leaf, v3_q10_BBBBBBBBB_leaf]
  rfl

private theorem v3_q10_BBBBBBB_node :
    certifyV3Drop 243 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 242 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBBBBA_node, v3_q10_BBBBBBBB_node]
  rfl

private theorem v3_q10_BBBBBB_node :
    certifyV3Drop 244 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 243 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBBBA_node, v3_q10_BBBBBBB_node]
  rfl

private theorem v3_q10_BBBBB_node :
    certifyV3Drop 245 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 244 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBBA_node, v3_q10_BBBBBB_node]
  rfl

private theorem v3_q10_BBBB_node :
    certifyV3Drop 246 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 245 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBBA_node, v3_q10_BBBBB_node]
  rfl

private theorem v3_q10_BBB_node :
    certifyV3Drop 247 0 27 0 646 1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 246 0 27 0 646 1
    [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBBA_node, v3_q10_BBBB_node]
  rfl

private theorem v3_q10_BB_node :
    certifyV3Drop 248 0 27 0 646 1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 247 0 27 0 646 1
    [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BBA_node, v3_q10_BBB_node]
  rfl

private theorem v3_q10_B_node :
    certifyV3Drop 249 0 27 0 646 1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 248 0 27 0 646 1
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_BA_node, v3_q10_BB_node]
  rfl

private theorem v3_q10__node :
    certifyV3Drop 250 0 27 0 646 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop_split_eq 249 0 27 0 646 1
    [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)]
    3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0
    1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] (by decide)]
  rw [v3_q10_A_node, v3_q10_B_node]
  rfl

private theorem v3_q9_cert_61 :
    certifyV3Drop 250 0 27 0 660 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true :=
  v3_q9__node

private theorem v3_q10_cert_61 :
    certifyV3Drop 250 0 27 0 646 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true :=
  v3_q10__node

/-- **Phase 61 Milestone 2 Theorem (Variable-Horizon Tropical v3 Control on `popcount ≤ 10` Above `2^27`):**
    for **every** odd `x > 134,217,728` with `popcount x ≤ 10`, there exists a Syracuse stopping
    time `1 ≤ k ≤ 8` strictly decreasing `tropicalV3Pot (iterSyracuse k x) < tropicalV3Pot x`. -/
theorem odd_gt_134m_popcount_le_ten_tropicalV3_drop (x : Nat)
    (hx : 134217728 < x) (hx_odd : x % 2 = 1) (hpop : popcount x ≤ 10) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧
      tropicalV3Pot (iterSyracuse k x) < tropicalV3Pot x := by
  have hge2 : 2 ≤ popcount x := by
    rcases Nat.eq_zero_or_pos (x / 2) with h0 | _
    · omega
    · have hp_nz : popcount (x / 2) ≠ 0 := by
        intro hz
        have := (popcount_eq_zero_iff (x / 2)).mp hz
        omega
      rw [popcount_step x (by omega), hx_odd]
      omega
  have run_cert : ∀ (k rhsLB : Nat),
      popcount x = k + 1 →
      1 ≤ k →
      k ≤ 9 →
      rhsLB = 16 + 768 - (14 * k + 12) →
      certifyV3Drop 250 0 27 0 rhsLB 1 (List.replicate k (1, 1)) = true →
      ∃ t : Nat, 1 ≤ t ∧ t ≤ 8 ∧
        tropicalV3Pot (iterSyracuse t x) < tropicalV3Pot x := by
    intro k rhsLB hpk hk1 hk9 hrhs hcert
    obtain ⟨gs, hv, heq⟩ := odd_popcount_horner_decomp k x hx_odd hpk
    obtain ⟨hlo, hhi, hlast_eq⟩ := two_pow_sumGaps_le_evalUnit_61 k gs hv
    rw [← heq] at hlo hhi
    have hpow27 : 2 ^ 27 < 2 ^ (sumGaps gs + 1) := by
      have h27 : 2 ^ 27 = 134217728 := by decide
      omega
    have hrem27 : 27 ≤ sumGaps gs := by
      rcases Nat.lt_or_ge (sumGaps gs) 27 with hbad | hok
      · have hle_exp : sumGaps gs + 1 ≤ 27 := hbad
        have hpow_le : 2 ^ (sumGaps gs + 1) ≤ 2 ^ 27 := by
          have hsp : 27 = (sumGaps gs + 1) + (27 - (sumGaps gs + 1)) := by omega
          calc
            2 ^ (sumGaps gs + 1)
                ≤ 2 ^ (sumGaps gs + 1) * 2 ^ (27 - (sumGaps gs + 1)) :=
                  Nat.le_mul_of_pos_right _ (one_le_pow_pos 2 _ (by decide))
            _ = 2 ^ ((sumGaps gs + 1) + (27 - (sumGaps gs + 1))) := (Nat.pow_add _ _ _).symm
            _ = 2 ^ 27 := by rw [← hsp]
        omega
      · exact hok
    have hodd_ev : oddPart (evalClusters 1 (List.replicate k (1, 1)) gs) = iterSyracuse 0 x := by
      rw [← heq]
      change oddPart x = x
      rw [oddPart]
      split <;> omega
    have hbl_x : bitLen x = sumGaps gs + 1 := bitLen_of_unit_bracket_61 (sumGaps gs) x hlo hhi
    have hbonus_le := tropicalV3Bonus_le_of_popcount (by omega : 1 ≤ x) hpk hk1 (by omega)
    have hpot_ge : 16 * sumGaps gs + rhsLB ≤ tropicalV3Pot x := by
      unfold tropicalV3Pot
      rw [hbl_x]
      omega
    exact certifyV3Drop_sound 250 0 27 0 rhsLB 1 (List.replicate k (1, 1)) gs
      (sumGaps gs) x hcert (by decide) hx_odd hv hrem27 (Nat.add_zero _)
      (by rw [hlast_eq]; decide) hodd_ev hpot_ge
  rcases (show popcount x = 2 ∨ popcount x = 3 ∨ popcount x = 4 ∨ popcount x = 5 ∨
      popcount x = 6 ∨ popcount x = 7 ∨ popcount x = 8 ∨ popcount x = 9 ∨
      popcount x = 10 by omega) with
    hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact run_cert 1 758 hp (by decide) (by decide) rfl v3_q2_cert_61
  · exact run_cert 2 744 hp (by decide) (by decide) rfl v3_q3_cert_61
  · exact run_cert 3 730 hp (by decide) (by decide) rfl v3_q4_cert_61
  · exact run_cert 4 716 hp (by decide) (by decide) rfl v3_q5_cert_61
  · exact run_cert 5 702 hp (by decide) (by decide) rfl v3_q6_cert_61
  · exact run_cert 6 688 hp (by decide) (by decide) rfl v3_q7_cert_61
  · exact run_cert 7 674 hp (by decide) (by decide) rfl v3_q8_cert_61
  · exact run_cert 8 660 hp (by decide) (by decide) rfl v3_q9_cert_61
  · exact run_cert 9 646 hp (by decide) (by decide) rfl v3_q10_cert_61

/-- Explicit Non-Vacuity Witness at `popcount = 10` (`247,464,027`): `tropicalV2Pot` rises on ALL
    `1 ≤ k ≤ 8` steps while `odd_gt_134m_popcount_le_ten_tropicalV3_drop` certifies a drop. -/
example : ∃ n : Nat, 134217728 < n ∧ n % 2 = 1 ∧ popcount n = 10 ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 8 → tropicalV2Pot n < tropicalV2Pot (iterSyracuse k n)) ∧
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n) :=
  ⟨247464027,
    tropicalV2Pot_fails_on_247464027_and_v3_drops.1,
    tropicalV2Pot_fails_on_247464027_and_v3_drops.2.1,
    tropicalV2Pot_fails_on_247464027_and_v3_drops.2.2.1,
    tropicalV2Pot_fails_on_247464027_and_v3_drops.2.2.2.1,
    ⟨7, by decide, by decide, tropicalV2Pot_fails_on_247464027_and_v3_drops.2.2.2.2⟩⟩

end CollatzLean
