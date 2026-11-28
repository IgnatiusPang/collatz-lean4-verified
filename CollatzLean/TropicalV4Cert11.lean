import CollatzLean.TropicalV4Cert11S1
import CollatzLean.TropicalV4Cert11S2
import CollatzLean.TropicalV4Cert11S3
import CollatzLean.TropicalV4Cert11S4
import CollatzLean.TropicalV4Cert11S5
import CollatzLean.TropicalV4Cert11S6
import CollatzLean.TropicalV4Cert11S7
import CollatzLean.TropicalV4Cert11S8
import CollatzLean.TropicalV4Cert11S9
import CollatzLean.TropicalV4Cert11S10
import CollatzLean.TropicalV4Cert11S11
import CollatzLean.TropicalV4Cert11S12
import CollatzLean.TropicalV4Cert11S13
import CollatzLean.TropicalV4Cert11S14
import CollatzLean.TropicalV4Cert11S15
import CollatzLean.TropicalV4Cert11S16
import CollatzLean.TropicalV4Cert11S17
import CollatzLean.TropicalV4Cert11S18
import CollatzLean.TropicalV4Cert11S19
import CollatzLean.TropicalV4Cert11S20
import CollatzLean.TropicalV4Cert11S21
import CollatzLean.TropicalV4Cert11S22
import CollatzLean.TropicalV4Cert11S23
import CollatzLean.TropicalV4Cert11S24
import CollatzLean.TropicalV4Cert11S25
import CollatzLean.TropicalV4Cert11S26
import CollatzLean.TropicalV4Cert11S27
import CollatzLean.TropicalV4Cert11S28
import CollatzLean.TropicalV4Cert11S29
import CollatzLean.TropicalV4Cert11S30
import CollatzLean.TropicalV4Cert11S31
import CollatzLean.TropicalV4Cert11S32

namespace CollatzLean

/-!
# Phase 63 Milestone 1B: Complete Sharded `popcount = 11` Variable-Horizon Certificate

1024 maximal `splitOverlapStrict` leaves across `TropicalV4Cert11S1..S32` (zero `Lean.ofReduceBool`)
combining at `root_fuel = 250` to certify variable-horizon `1 ≤ k ≤ 9` contraction
for every odd integer `n > 134,217,728` with `popcount n = 11`.
-/

private theorem v4_q11_AAAAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1023 [(10, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1023
    [(10, 1)] 2047 [] 10 1023 [(11, 1)] rfl]
  rw [v4_q11_AAAAAAAAAA_leaf, v4_q11_AAAAAAAAAB_leaf]
  rfl

private theorem v4_q11_AAAAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 511 [(10, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 511
    [(10, 1), (1, 1)] 511 [(10, 3)] 1 511 [(10, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAAAAABA_leaf, v4_q11_AAAAAAAABB_leaf]
  rfl

private theorem v4_q11_AAAAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 511 [(9, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 511
    [(9, 1), (1, 1)] 1023 [(10, 1)] 0 511 [(10, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAAAAA_node, v4_q11_AAAAAAAAB_node]
  rfl

private theorem v4_q11_AAAAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 255 [(9, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 255
    [(9, 3), (2, 1)] 255 [(9, 7)] 2 255 [(9, 3), (3, 1)] rfl]
  rw [v4_q11_AAAAAAABAA_leaf, v4_q11_AAAAAAABAB_leaf]
  rfl

private theorem v4_q11_AAAAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 255 [(9, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 255
    [(9, 1), (2, 1), (1, 1)] 255 [(9, 1), (2, 3)] 1 255 [(9, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAAAABBA_leaf, v4_q11_AAAAAAABBB_leaf]
  rfl

private theorem v4_q11_AAAAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 255 [(9, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 255
    [(9, 1), (1, 1), (1, 1)] 255 [(9, 3), (2, 1)] 0 255 [(9, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAAABA_node, v4_q11_AAAAAAABB_node]
  rfl

private theorem v4_q11_AAAAAAA_node :
    certifyV3Drop9 243 0 27 0 632 255 [(8, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 255
    [(8, 1), (1, 1), (1, 1)] 511 [(9, 1), (1, 1)] 0 255 [(9, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAAAA_node, v4_q11_AAAAAAAB_node]
  rfl

private theorem v4_q11_AAAAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 127 [(8, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 127
    [(8, 7), (3, 1)] 127 [(8, 15)] 3 127 [(8, 7), (4, 1)] rfl]
  rw [v4_q11_AAAAAABAAA_leaf, v4_q11_AAAAAABAAB_leaf]
  rfl

private theorem v4_q11_AAAAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 127 [(8, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 127
    [(8, 3), (3, 1), (1, 1)] 127 [(8, 3), (3, 3)] 1 127 [(8, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAAABABA_leaf, v4_q11_AAAAAABABB_leaf]
  rfl

private theorem v4_q11_AAAAAABA_node :
    certifyV3Drop9 242 0 27 0 632 127 [(8, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 127
    [(8, 3), (2, 1), (1, 1)] 127 [(8, 7), (3, 1)] 0 127 [(8, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAABAA_node, v4_q11_AAAAAABAB_node]
  rfl

private theorem v4_q11_AAAAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 127 [(8, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 127
    [(8, 1), (2, 3), (2, 1)] 127 [(8, 1), (2, 7)] 2 127 [(8, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAAAAABBAA_leaf, v4_q11_AAAAAABBAB_leaf]
  rfl

private theorem v4_q11_AAAAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 127 [(8, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 127
    [(8, 1), (2, 1), (2, 1), (1, 1)] 127 [(8, 1), (2, 1), (2, 3)] 1 127 [(8, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAAABBBA_leaf, v4_q11_AAAAAABBBB_leaf]
  rfl

private theorem v4_q11_AAAAAABB_node :
    certifyV3Drop9 242 0 27 0 632 127 [(8, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 127
    [(8, 1), (2, 1), (1, 1), (1, 1)] 127 [(8, 1), (2, 3), (2, 1)] 0 127 [(8, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAABBA_node, v4_q11_AAAAAABBB_node]
  rfl

private theorem v4_q11_AAAAAAB_node :
    certifyV3Drop9 243 0 27 0 632 127 [(8, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 127
    [(8, 1), (1, 1), (1, 1), (1, 1)] 127 [(8, 3), (2, 1), (1, 1)] 0 127 [(8, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAABA_node, v4_q11_AAAAAABB_node]
  rfl

private theorem v4_q11_AAAAAA_node :
    certifyV3Drop9 244 0 27 0 632 127 [(7, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 127
    [(7, 1), (1, 1), (1, 1), (1, 1)] 255 [(8, 1), (1, 1), (1, 1)] 0 127 [(8, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAAA_node, v4_q11_AAAAAAB_node]
  rfl

private theorem v4_q11_AAAAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 15), (4, 1)] 63 [(7, 31)] 4 63 [(7, 15), (5, 1)] rfl]
  rw [v4_q11_AAAAABAAAA_leaf, v4_q11_AAAAABAAAB_leaf]
  rfl

private theorem v4_q11_AAAAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 7), (4, 1), (1, 1)] 63 [(7, 7), (4, 3)] 1 63 [(7, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAABAABA_leaf, v4_q11_AAAAABAABB_leaf]
  rfl

private theorem v4_q11_AAAAABAA_node :
    certifyV3Drop9 242 0 27 0 632 63 [(7, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 63
    [(7, 7), (3, 1), (1, 1)] 63 [(7, 15), (4, 1)] 0 63 [(7, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAABAAA_node, v4_q11_AAAAABAAB_node]
  rfl

private theorem v4_q11_AAAAABABA_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 3), (3, 3), (2, 1)] 63 [(7, 3), (3, 7)] 2 63 [(7, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AAAAABABAA_leaf, v4_q11_AAAAABABAB_leaf]
  rfl

private theorem v4_q11_AAAAABABB_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 3), (3, 1), (2, 1), (1, 1)] 63 [(7, 3), (3, 1), (2, 3)] 1 63 [(7, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAABABBA_leaf, v4_q11_AAAAABABBB_leaf]
  rfl

private theorem v4_q11_AAAAABAB_node :
    certifyV3Drop9 242 0 27 0 632 63 [(7, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 63
    [(7, 3), (3, 1), (1, 1), (1, 1)] 63 [(7, 3), (3, 3), (2, 1)] 0 63 [(7, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAABABA_node, v4_q11_AAAAABABB_node]
  rfl

private theorem v4_q11_AAAAABA_node :
    certifyV3Drop9 243 0 27 0 632 63 [(7, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 63
    [(7, 3), (2, 1), (1, 1), (1, 1)] 63 [(7, 7), (3, 1), (1, 1)] 0 63 [(7, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAABAA_node, v4_q11_AAAAABAB_node]
  rfl

private theorem v4_q11_AAAAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 1), (2, 7), (3, 1)] 63 [(7, 1), (2, 15)] 3 63 [(7, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AAAAABBAAA_leaf, v4_q11_AAAAABBAAB_leaf]
  rfl

private theorem v4_q11_AAAAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 1), (2, 3), (3, 1), (1, 1)] 63 [(7, 1), (2, 3), (3, 3)] 1 63 [(7, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAABBABA_leaf, v4_q11_AAAAABBABB_leaf]
  rfl

private theorem v4_q11_AAAAABBA_node :
    certifyV3Drop9 242 0 27 0 632 63 [(7, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 63
    [(7, 1), (2, 3), (2, 1), (1, 1)] 63 [(7, 1), (2, 7), (3, 1)] 0 63 [(7, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAABBAA_node, v4_q11_AAAAABBAB_node]
  rfl

private theorem v4_q11_AAAAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 1), (2, 1), (2, 3), (2, 1)] 63 [(7, 1), (2, 1), (2, 7)] 2 63 [(7, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAAAABBBAA_leaf, v4_q11_AAAAABBBAB_leaf]
  rfl

private theorem v4_q11_AAAAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 63 [(7, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 63
    [(7, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 63 [(7, 1), (2, 1), (2, 1), (2, 3)] 1 63 [(7, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAAABBBBA_leaf, v4_q11_AAAAABBBBB_leaf]
  rfl

private theorem v4_q11_AAAAABBB_node :
    certifyV3Drop9 242 0 27 0 632 63 [(7, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 63
    [(7, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 63 [(7, 1), (2, 1), (2, 3), (2, 1)] 0 63 [(7, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAABBBA_node, v4_q11_AAAAABBBB_node]
  rfl

private theorem v4_q11_AAAAABB_node :
    certifyV3Drop9 243 0 27 0 632 63 [(7, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 63
    [(7, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 63 [(7, 1), (2, 3), (2, 1), (1, 1)] 0 63 [(7, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAABBA_node, v4_q11_AAAAABBB_node]
  rfl

private theorem v4_q11_AAAAAB_node :
    certifyV3Drop9 244 0 27 0 632 63 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 63
    [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 63 [(7, 3), (2, 1), (1, 1), (1, 1)] 0 63 [(7, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAABA_node, v4_q11_AAAAABB_node]
  rfl

private theorem v4_q11_AAAAA_node :
    certifyV3Drop9 245 0 27 0 632 63 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 63
    [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 127 [(7, 1), (1, 1), (1, 1), (1, 1)] 0 63 [(7, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAAA_node, v4_q11_AAAAAB_node]
  rfl

private theorem v4_q11_AAAABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 31), (5, 1)] 31 [(6, 63)] 5 31 [(6, 31), (6, 1)] rfl]
  rw [v4_q11_AAAABAAAAA_leaf, v4_q11_AAAABAAAAB_leaf]
  rfl

private theorem v4_q11_AAAABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 15), (5, 1), (1, 1)] 31 [(6, 15), (5, 3)] 1 31 [(6, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABAAABA_leaf, v4_q11_AAAABAAABB_leaf]
  rfl

private theorem v4_q11_AAAABAAA_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 15), (4, 1), (1, 1)] 31 [(6, 31), (5, 1)] 0 31 [(6, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABAAAA_node, v4_q11_AAAABAAAB_node]
  rfl

private theorem v4_q11_AAAABAABA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 7), (4, 3), (2, 1)] 31 [(6, 7), (4, 7)] 2 31 [(6, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_AAAABAABAA_leaf, v4_q11_AAAABAABAB_leaf]
  rfl

private theorem v4_q11_AAAABAABB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 7), (4, 1), (2, 1), (1, 1)] 31 [(6, 7), (4, 1), (2, 3)] 1 31 [(6, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABAABBA_leaf, v4_q11_AAAABAABBB_leaf]
  rfl

private theorem v4_q11_AAAABAAB_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 7), (4, 1), (1, 1), (1, 1)] 31 [(6, 7), (4, 3), (2, 1)] 0 31 [(6, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABAABA_node, v4_q11_AAAABAABB_node]
  rfl

private theorem v4_q11_AAAABAA_node :
    certifyV3Drop9 243 0 27 0 632 31 [(6, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 31
    [(6, 7), (3, 1), (1, 1), (1, 1)] 31 [(6, 15), (4, 1), (1, 1)] 0 31 [(6, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABAAA_node, v4_q11_AAAABAAB_node]
  rfl

private theorem v4_q11_AAAABABAA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 3), (3, 7), (3, 1)] 31 [(6, 3), (3, 15)] 3 31 [(6, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_AAAABABAAA_leaf, v4_q11_AAAABABAAB_leaf]
  rfl

private theorem v4_q11_AAAABABAB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 3), (3, 3), (3, 1), (1, 1)] 31 [(6, 3), (3, 3), (3, 3)] 1 31 [(6, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABABABA_leaf, v4_q11_AAAABABABB_leaf]
  rfl

private theorem v4_q11_AAAABABA_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 3), (3, 3), (2, 1), (1, 1)] 31 [(6, 3), (3, 7), (3, 1)] 0 31 [(6, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABABAA_node, v4_q11_AAAABABAB_node]
  rfl

private theorem v4_q11_AAAABABBA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 3), (3, 1), (2, 3), (2, 1)] 31 [(6, 3), (3, 1), (2, 7)] 2 31 [(6, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAAABABBAA_leaf, v4_q11_AAAABABBAB_leaf]
  rfl

private theorem v4_q11_AAAABABBB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 31 [(6, 3), (3, 1), (2, 1), (2, 3)] 1 31 [(6, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABABBBA_leaf, v4_q11_AAAABABBBB_leaf]
  rfl

private theorem v4_q11_AAAABABB_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 31 [(6, 3), (3, 1), (2, 3), (2, 1)] 0 31 [(6, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABABBA_node, v4_q11_AAAABABBB_node]
  rfl

private theorem v4_q11_AAAABAB_node :
    certifyV3Drop9 243 0 27 0 632 31 [(6, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 31
    [(6, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 31 [(6, 3), (3, 3), (2, 1), (1, 1)] 0 31 [(6, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABABA_node, v4_q11_AAAABABB_node]
  rfl

private theorem v4_q11_AAAABA_node :
    certifyV3Drop9 244 0 27 0 632 31 [(6, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 31
    [(6, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 31 [(6, 7), (3, 1), (1, 1), (1, 1)] 0 31 [(6, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABAA_node, v4_q11_AAAABAB_node]
  rfl

private theorem v4_q11_AAAABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 15), (4, 1)] 31 [(6, 1), (2, 31)] 4 31 [(6, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_AAAABBAAAA_leaf, v4_q11_AAAABBAAAB_leaf]
  rfl

private theorem v4_q11_AAAABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 7), (4, 1), (1, 1)] 31 [(6, 1), (2, 7), (4, 3)] 1 31 [(6, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABBAABA_leaf, v4_q11_AAAABBAABB_leaf]
  rfl

private theorem v4_q11_AAAABBAA_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 1), (2, 7), (3, 1), (1, 1)] 31 [(6, 1), (2, 15), (4, 1)] 0 31 [(6, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABBAAA_node, v4_q11_AAAABBAAB_node]
  rfl

private theorem v4_q11_AAAABBABA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 3), (3, 3), (2, 1)] 31 [(6, 1), (2, 3), (3, 7)] 2 31 [(6, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AAAABBABAA_leaf, v4_q11_AAAABBABAB_leaf]
  rfl

private theorem v4_q11_AAAABBABB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 31 [(6, 1), (2, 3), (3, 1), (2, 3)] 1 31 [(6, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABBABBA_leaf, v4_q11_AAAABBABBB_leaf]
  rfl

private theorem v4_q11_AAAABBAB_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 31 [(6, 1), (2, 3), (3, 3), (2, 1)] 0 31 [(6, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABBABA_node, v4_q11_AAAABBABB_node]
  rfl

private theorem v4_q11_AAAABBA_node :
    certifyV3Drop9 243 0 27 0 632 31 [(6, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 31
    [(6, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 31 [(6, 1), (2, 7), (3, 1), (1, 1)] 0 31 [(6, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABBAA_node, v4_q11_AAAABBAB_node]
  rfl

private theorem v4_q11_AAAABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 1), (2, 7), (3, 1)] 31 [(6, 1), (2, 1), (2, 15)] 3 31 [(6, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AAAABBBAAA_leaf, v4_q11_AAAABBBAAB_leaf]
  rfl

private theorem v4_q11_AAAABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 31 [(6, 1), (2, 1), (2, 3), (3, 3)] 1 31 [(6, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABBBABA_leaf, v4_q11_AAAABBBABB_leaf]
  rfl

private theorem v4_q11_AAAABBBA_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 31 [(6, 1), (2, 1), (2, 7), (3, 1)] 0 31 [(6, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABBBAA_node, v4_q11_AAAABBBAB_node]
  rfl

private theorem v4_q11_AAAABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 31 [(6, 1), (2, 1), (2, 1), (2, 7)] 2 31 [(6, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAAABBBBAA_leaf, v4_q11_AAAABBBBAB_leaf]
  rfl

private theorem v4_q11_AAAABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 31 [(6, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 31
    [(6, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 31 [(6, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 31 [(6, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAAABBBBBA_leaf, v4_q11_AAAABBBBBB_leaf]
  rfl

private theorem v4_q11_AAAABBBB_node :
    certifyV3Drop9 242 0 27 0 632 31 [(6, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 31
    [(6, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 31 [(6, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 31 [(6, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABBBBA_node, v4_q11_AAAABBBBB_node]
  rfl

private theorem v4_q11_AAAABBB_node :
    certifyV3Drop9 243 0 27 0 632 31 [(6, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 31
    [(6, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 31 [(6, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 31 [(6, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABBBA_node, v4_q11_AAAABBBB_node]
  rfl

private theorem v4_q11_AAAABB_node :
    certifyV3Drop9 244 0 27 0 632 31 [(6, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 31
    [(6, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 31 [(6, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 31 [(6, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABBA_node, v4_q11_AAAABBB_node]
  rfl

private theorem v4_q11_AAAAB_node :
    certifyV3Drop9 245 0 27 0 632 31 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 31
    [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 31 [(6, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 31 [(6, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAABA_node, v4_q11_AAAABB_node]
  rfl

private theorem v4_q11_AAAA_node :
    certifyV3Drop9 246 0 27 0 632 31 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 31
    [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 63 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 31 [(6, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAAA_node, v4_q11_AAAAB_node]
  rfl

private theorem v4_q11_AAABAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 63), (6, 1)] 15 [(5, 127)] 6 15 [(5, 63), (7, 1)] rfl]
  rw [v4_q11_AAABAAAAAA_leaf, v4_q11_AAABAAAAAB_leaf]
  rfl

private theorem v4_q11_AAABAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 31), (6, 1), (1, 1)] 15 [(5, 31), (6, 3)] 1 15 [(5, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_AAABAAAABA_leaf, v4_q11_AAABAAAABB_leaf]
  rfl

private theorem v4_q11_AAABAAAA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 31), (5, 1), (1, 1)] 15 [(5, 63), (6, 1)] 0 15 [(5, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAAAAA_node, v4_q11_AAABAAAAB_node]
  rfl

private theorem v4_q11_AAABAAABA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 15), (5, 3), (2, 1)] 15 [(5, 15), (5, 7)] 2 15 [(5, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_AAABAAABAA_leaf, v4_q11_AAABAAABAB_leaf]
  rfl

private theorem v4_q11_AAABAAABB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 15), (5, 1), (2, 1), (1, 1)] 15 [(5, 15), (5, 1), (2, 3)] 1 15 [(5, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABAAABBA_leaf, v4_q11_AAABAAABBB_leaf]
  rfl

private theorem v4_q11_AAABAAAB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 15), (5, 1), (1, 1), (1, 1)] 15 [(5, 15), (5, 3), (2, 1)] 0 15 [(5, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAAABA_node, v4_q11_AAABAAABB_node]
  rfl

private theorem v4_q11_AAABAAA_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 15), (4, 1), (1, 1), (1, 1)] 15 [(5, 31), (5, 1), (1, 1)] 0 15 [(5, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAAAA_node, v4_q11_AAABAAAB_node]
  rfl

private theorem v4_q11_AAABAABAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 7), (4, 7), (3, 1)] 15 [(5, 7), (4, 15)] 3 15 [(5, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_AAABAABAAA_leaf, v4_q11_AAABAABAAB_leaf]
  rfl

private theorem v4_q11_AAABAABAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 7), (4, 3), (3, 1), (1, 1)] 15 [(5, 7), (4, 3), (3, 3)] 1 15 [(5, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAABAABABA_leaf, v4_q11_AAABAABABB_leaf]
  rfl

private theorem v4_q11_AAABAABA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 7), (4, 3), (2, 1), (1, 1)] 15 [(5, 7), (4, 7), (3, 1)] 0 15 [(5, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAABAA_node, v4_q11_AAABAABAB_node]
  rfl

private theorem v4_q11_AAABAABBA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 7), (4, 1), (2, 3), (2, 1)] 15 [(5, 7), (4, 1), (2, 7)] 2 15 [(5, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAABAABBAA_leaf, v4_q11_AAABAABBAB_leaf]
  rfl

private theorem v4_q11_AAABAABBB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 15 [(5, 7), (4, 1), (2, 1), (2, 3)] 1 15 [(5, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABAABBBA_leaf, v4_q11_AAABAABBBB_leaf]
  rfl

private theorem v4_q11_AAABAABB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 15 [(5, 7), (4, 1), (2, 3), (2, 1)] 0 15 [(5, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAABBA_node, v4_q11_AAABAABBB_node]
  rfl

private theorem v4_q11_AAABAAB_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 7), (4, 3), (2, 1), (1, 1)] 0 15 [(5, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAABA_node, v4_q11_AAABAABB_node]
  rfl

private theorem v4_q11_AAABAA_node :
    certifyV3Drop9 244 0 27 0 632 15 [(5, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 15
    [(5, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 15), (4, 1), (1, 1), (1, 1)] 0 15 [(5, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAAA_node, v4_q11_AAABAAB_node]
  rfl

private theorem v4_q11_AAABABAAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 15), (4, 1)] 15 [(5, 3), (3, 31)] 4 15 [(5, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_AAABABAAAA_leaf, v4_q11_AAABABAAAB_leaf]
  rfl

private theorem v4_q11_AAABABAAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 7), (4, 1), (1, 1)] 15 [(5, 3), (3, 7), (4, 3)] 1 15 [(5, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AAABABAABA_leaf, v4_q11_AAABABAABB_leaf]
  rfl

private theorem v4_q11_AAABABAA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 3), (3, 7), (3, 1), (1, 1)] 15 [(5, 3), (3, 15), (4, 1)] 0 15 [(5, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AAABABAAA_node, v4_q11_AAABABAAB_node]
  rfl

private theorem v4_q11_AAABABABA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 3), (3, 3), (2, 1)] 15 [(5, 3), (3, 3), (3, 7)] 2 15 [(5, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AAABABABAA_leaf, v4_q11_AAABABABAB_leaf]
  rfl

private theorem v4_q11_AAABABABB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 15 [(5, 3), (3, 3), (3, 1), (2, 3)] 1 15 [(5, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABABABBA_leaf, v4_q11_AAABABABBB_leaf]
  rfl

private theorem v4_q11_AAABABAB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 15 [(5, 3), (3, 3), (3, 3), (2, 1)] 0 15 [(5, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABABABA_node, v4_q11_AAABABABB_node]
  rfl

private theorem v4_q11_AAABABA_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 15 [(5, 3), (3, 7), (3, 1), (1, 1)] 0 15 [(5, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABABAA_node, v4_q11_AAABABAB_node]
  rfl

private theorem v4_q11_AAABABBAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 1), (2, 7), (3, 1)] 15 [(5, 3), (3, 1), (2, 15)] 3 15 [(5, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AAABABBAAA_leaf, v4_q11_AAABABBAAB_leaf]
  rfl

private theorem v4_q11_AAABABBAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 15 [(5, 3), (3, 1), (2, 3), (3, 3)] 1 15 [(5, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAABABBABA_leaf, v4_q11_AAABABBABB_leaf]
  rfl

private theorem v4_q11_AAABABBA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 15 [(5, 3), (3, 1), (2, 7), (3, 1)] 0 15 [(5, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAABABBAA_node, v4_q11_AAABABBAB_node]
  rfl

private theorem v4_q11_AAABABBBA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 15 [(5, 3), (3, 1), (2, 1), (2, 7)] 2 15 [(5, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAABABBBAA_leaf, v4_q11_AAABABBBAB_leaf]
  rfl

private theorem v4_q11_AAABABBBB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 15 [(5, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 15 [(5, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABABBBBA_leaf, v4_q11_AAABABBBBB_leaf]
  rfl

private theorem v4_q11_AAABABBB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 15 [(5, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 15 [(5, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABABBBA_node, v4_q11_AAABABBBB_node]
  rfl

private theorem v4_q11_AAABABB_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 15 [(5, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABABBA_node, v4_q11_AAABABBB_node]
  rfl

private theorem v4_q11_AAABAB_node :
    certifyV3Drop9 244 0 27 0 632 15 [(5, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 15
    [(5, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 15 [(5, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABABA_node, v4_q11_AAABABB_node]
  rfl

private theorem v4_q11_AAABA_node :
    certifyV3Drop9 245 0 27 0 632 15 [(5, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 15
    [(5, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 15 [(5, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABAA_node, v4_q11_AAABAB_node]
  rfl

private theorem v4_q11_AAABBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 31), (5, 1)] 15 [(5, 1), (2, 63)] 5 15 [(5, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_AAABBAAAAA_leaf, v4_q11_AAABBAAAAB_leaf]
  rfl

private theorem v4_q11_AAABBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 15), (5, 1), (1, 1)] 15 [(5, 1), (2, 15), (5, 3)] 1 15 [(5, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBAAABA_leaf, v4_q11_AAABBAAABB_leaf]
  rfl

private theorem v4_q11_AAABBAAA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 15), (4, 1), (1, 1)] 15 [(5, 1), (2, 31), (5, 1)] 0 15 [(5, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBAAAA_node, v4_q11_AAABBAAAB_node]
  rfl

private theorem v4_q11_AAABBAABA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 7), (4, 3), (2, 1)] 15 [(5, 1), (2, 7), (4, 7)] 2 15 [(5, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_AAABBAABAA_leaf, v4_q11_AAABBAABAB_leaf]
  rfl

private theorem v4_q11_AAABBAABB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 15 [(5, 1), (2, 7), (4, 1), (2, 3)] 1 15 [(5, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBAABBA_leaf, v4_q11_AAABBAABBB_leaf]
  rfl

private theorem v4_q11_AAABBAAB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 7), (4, 3), (2, 1)] 0 15 [(5, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBAABA_node, v4_q11_AAABBAABB_node]
  rfl

private theorem v4_q11_AAABBAA_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 15), (4, 1), (1, 1)] 0 15 [(5, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBAAA_node, v4_q11_AAABBAAB_node]
  rfl

private theorem v4_q11_AAABBABAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 3), (3, 7), (3, 1)] 15 [(5, 1), (2, 3), (3, 15)] 3 15 [(5, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_AAABBABAAA_leaf, v4_q11_AAABBABAAB_leaf]
  rfl

private theorem v4_q11_AAABBABAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 15 [(5, 1), (2, 3), (3, 3), (3, 3)] 1 15 [(5, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBABABA_leaf, v4_q11_AAABBABABB_leaf]
  rfl

private theorem v4_q11_AAABBABA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 15 [(5, 1), (2, 3), (3, 7), (3, 1)] 0 15 [(5, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBABAA_node, v4_q11_AAABBABAB_node]
  rfl

private theorem v4_q11_AAABBABBA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 15 [(5, 1), (2, 3), (3, 1), (2, 7)] 2 15 [(5, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAABBABBAA_leaf, v4_q11_AAABBABBAB_leaf]
  rfl

private theorem v4_q11_AAABBABBB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 15 [(5, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 15 [(5, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBABBBA_leaf, v4_q11_AAABBABBBB_leaf]
  rfl

private theorem v4_q11_AAABBABB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 15 [(5, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBABBA_node, v4_q11_AAABBABBB_node]
  rfl

private theorem v4_q11_AAABBAB_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 15 [(5, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBABA_node, v4_q11_AAABBABB_node]
  rfl

private theorem v4_q11_AAABBA_node :
    certifyV3Drop9 244 0 27 0 632 15 [(5, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 15
    [(5, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 15 [(5, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBAA_node, v4_q11_AAABBAB_node]
  rfl

private theorem v4_q11_AAABBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 15), (4, 1)] 15 [(5, 1), (2, 1), (2, 31)] 4 15 [(5, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_AAABBBAAAA_leaf, v4_q11_AAABBBAAAB_leaf]
  rfl

private theorem v4_q11_AAABBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 7), (4, 3)] 1 15 [(5, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBBAABA_leaf, v4_q11_AAABBBAABB_leaf]
  rfl

private theorem v4_q11_AAABBBAA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 15), (4, 1)] 0 15 [(5, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBBAAA_node, v4_q11_AAABBBAAB_node]
  rfl

private theorem v4_q11_AAABBBABA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 15 [(5, 1), (2, 1), (2, 3), (3, 7)] 2 15 [(5, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AAABBBABAA_leaf, v4_q11_AAABBBABAB_leaf]
  rfl

private theorem v4_q11_AAABBBABB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 15 [(5, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBBABBA_leaf, v4_q11_AAABBBABBB_leaf]
  rfl

private theorem v4_q11_AAABBBAB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 15 [(5, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBBABA_node, v4_q11_AAABBBABB_node]
  rfl

private theorem v4_q11_AAABBBA_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 15 [(5, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBBAA_node, v4_q11_AAABBBAB_node]
  rfl

private theorem v4_q11_AAABBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 15 [(5, 1), (2, 1), (2, 1), (2, 15)] 3 15 [(5, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AAABBBBAAA_leaf, v4_q11_AAABBBBAAB_leaf]
  rfl

private theorem v4_q11_AAABBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 15 [(5, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBBBABA_leaf, v4_q11_AAABBBBABB_leaf]
  rfl

private theorem v4_q11_AAABBBBA_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 15 [(5, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBBBAA_node, v4_q11_AAABBBBAB_node]
  rfl

private theorem v4_q11_AAABBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AAABBBBBAA_leaf, v4_q11_AAABBBBBAB_leaf]
  rfl

private theorem v4_q11_AAABBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AAABBBBBBA_leaf, v4_q11_AAABBBBBBB_leaf]
  rfl

private theorem v4_q11_AAABBBBB_node :
    certifyV3Drop9 242 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBBBBA_node, v4_q11_AAABBBBBB_node]
  rfl

private theorem v4_q11_AAABBBB_node :
    certifyV3Drop9 243 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 15 [(5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBBBA_node, v4_q11_AAABBBBB_node]
  rfl

private theorem v4_q11_AAABBB_node :
    certifyV3Drop9 244 0 27 0 632 15 [(5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 15
    [(5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 15 [(5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBBA_node, v4_q11_AAABBBB_node]
  rfl

private theorem v4_q11_AAABB_node :
    certifyV3Drop9 245 0 27 0 632 15 [(5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 15
    [(5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 15 [(5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABBA_node, v4_q11_AAABBB_node]
  rfl

private theorem v4_q11_AAAB_node :
    certifyV3Drop9 246 0 27 0 632 15 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 15
    [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 15 [(5, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 15 [(5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAABA_node, v4_q11_AAABB_node]
  rfl

private theorem v4_q11_AAA_node :
    certifyV3Drop9 247 0 27 0 632 15 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 15
    [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 31 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 15 [(5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAAA_node, v4_q11_AAAB_node]
  rfl

private theorem v4_q11_AABAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 127), (7, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 127), (7, 1)] 7 [(4, 255)] 7 7 [(4, 127), (8, 1)] rfl]
  rw [v4_q11_AABAAAAAAA_leaf, v4_q11_AABAAAAAAB_leaf]
  rfl

private theorem v4_q11_AABAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 63), (7, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 63), (7, 1), (1, 1)] 7 [(4, 63), (7, 3)] 1 7 [(4, 63), (7, 1), (2, 1)] rfl]
  rw [v4_q11_AABAAAAABA_leaf, v4_q11_AABAAAAABB_leaf]
  rfl

private theorem v4_q11_AABAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 63), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 63), (6, 1), (1, 1)] 7 [(4, 127), (7, 1)] 0 7 [(4, 63), (7, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAAAAA_node, v4_q11_AABAAAAAB_node]
  rfl

private theorem v4_q11_AABAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 31), (6, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 31), (6, 3), (2, 1)] 7 [(4, 31), (6, 7)] 2 7 [(4, 31), (6, 3), (3, 1)] rfl]
  rw [v4_q11_AABAAAABAA_leaf, v4_q11_AABAAAABAB_leaf]
  rfl

private theorem v4_q11_AABAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 31), (6, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 31), (6, 1), (2, 1), (1, 1)] 7 [(4, 31), (6, 1), (2, 3)] 1 7 [(4, 31), (6, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABAAAABBA_leaf, v4_q11_AABAAAABBB_leaf]
  rfl

private theorem v4_q11_AABAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 31), (6, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 31), (6, 1), (1, 1), (1, 1)] 7 [(4, 31), (6, 3), (2, 1)] 0 7 [(4, 31), (6, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAAABA_node, v4_q11_AABAAAABB_node]
  rfl

private theorem v4_q11_AABAAAA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 31), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 31), (5, 1), (1, 1), (1, 1)] 7 [(4, 63), (6, 1), (1, 1)] 0 7 [(4, 31), (6, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAAAA_node, v4_q11_AABAAAAB_node]
  rfl

private theorem v4_q11_AABAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 15), (5, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 15), (5, 7), (3, 1)] 7 [(4, 15), (5, 15)] 3 7 [(4, 15), (5, 7), (4, 1)] rfl]
  rw [v4_q11_AABAAABAAA_leaf, v4_q11_AABAAABAAB_leaf]
  rfl

private theorem v4_q11_AABAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 15), (5, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 15), (5, 3), (3, 1), (1, 1)] 7 [(4, 15), (5, 3), (3, 3)] 1 7 [(4, 15), (5, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABAAABABA_leaf, v4_q11_AABAAABABB_leaf]
  rfl

private theorem v4_q11_AABAAABA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 15), (5, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 15), (5, 3), (2, 1), (1, 1)] 7 [(4, 15), (5, 7), (3, 1)] 0 7 [(4, 15), (5, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAABAA_node, v4_q11_AABAAABAB_node]
  rfl

private theorem v4_q11_AABAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 15), (5, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 15), (5, 1), (2, 3), (2, 1)] 7 [(4, 15), (5, 1), (2, 7)] 2 7 [(4, 15), (5, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABAAABBAA_leaf, v4_q11_AABAAABBAB_leaf]
  rfl

private theorem v4_q11_AABAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 15), (5, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 15), (5, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 15), (5, 1), (2, 1), (2, 3)] 1 7 [(4, 15), (5, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABAAABBBA_leaf, v4_q11_AABAAABBBB_leaf]
  rfl

private theorem v4_q11_AABAAABB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 15), (5, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 15), (5, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 15), (5, 1), (2, 3), (2, 1)] 0 7 [(4, 15), (5, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAABBA_node, v4_q11_AABAAABBB_node]
  rfl

private theorem v4_q11_AABAAAB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 15), (5, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 15), (5, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 15), (5, 3), (2, 1), (1, 1)] 0 7 [(4, 15), (5, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAABA_node, v4_q11_AABAAABB_node]
  rfl

private theorem v4_q11_AABAAA_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 15), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 31), (5, 1), (1, 1), (1, 1)] 0 7 [(4, 15), (5, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAAA_node, v4_q11_AABAAAB_node]
  rfl

private theorem v4_q11_AABAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 15), (4, 1)] 7 [(4, 7), (4, 31)] 4 7 [(4, 7), (4, 15), (5, 1)] rfl]
  rw [v4_q11_AABAABAAAA_leaf, v4_q11_AABAABAAAB_leaf]
  rfl

private theorem v4_q11_AABAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 7), (4, 1), (1, 1)] 7 [(4, 7), (4, 7), (4, 3)] 1 7 [(4, 7), (4, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AABAABAABA_leaf, v4_q11_AABAABAABB_leaf]
  rfl

private theorem v4_q11_AABAABAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 7), (4, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 7), (4, 7), (3, 1), (1, 1)] 7 [(4, 7), (4, 15), (4, 1)] 0 7 [(4, 7), (4, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AABAABAAA_node, v4_q11_AABAABAAB_node]
  rfl

private theorem v4_q11_AABAABABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 3), (3, 3), (2, 1)] 7 [(4, 7), (4, 3), (3, 7)] 2 7 [(4, 7), (4, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AABAABABAA_leaf, v4_q11_AABAABABAB_leaf]
  rfl

private theorem v4_q11_AABAABABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 3), (3, 1), (2, 1), (1, 1)] 7 [(4, 7), (4, 3), (3, 1), (2, 3)] 1 7 [(4, 7), (4, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABAABABBA_leaf, v4_q11_AABAABABBB_leaf]
  rfl

private theorem v4_q11_AABAABAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 7), (4, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 7), (4, 3), (3, 1), (1, 1), (1, 1)] 7 [(4, 7), (4, 3), (3, 3), (2, 1)] 0 7 [(4, 7), (4, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABAABABA_node, v4_q11_AABAABABB_node]
  rfl

private theorem v4_q11_AABAABA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 7), (4, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 7 [(4, 7), (4, 7), (3, 1), (1, 1)] 0 7 [(4, 7), (4, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAABAA_node, v4_q11_AABAABAB_node]
  rfl

private theorem v4_q11_AABAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 1), (2, 7), (3, 1)] 7 [(4, 7), (4, 1), (2, 15)] 3 7 [(4, 7), (4, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AABAABBAAA_leaf, v4_q11_AABAABBAAB_leaf]
  rfl

private theorem v4_q11_AABAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 1), (2, 3), (3, 1), (1, 1)] 7 [(4, 7), (4, 1), (2, 3), (3, 3)] 1 7 [(4, 7), (4, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABAABBABA_leaf, v4_q11_AABAABBABB_leaf]
  rfl

private theorem v4_q11_AABAABBA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 7), (4, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 7 [(4, 7), (4, 1), (2, 7), (3, 1)] 0 7 [(4, 7), (4, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABAABBAA_node, v4_q11_AABAABBAB_node]
  rfl

private theorem v4_q11_AABAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 7 [(4, 7), (4, 1), (2, 1), (2, 7)] 2 7 [(4, 7), (4, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABAABBBAA_leaf, v4_q11_AABAABBBAB_leaf]
  rfl

private theorem v4_q11_AABAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 7), (4, 1), (2, 1), (2, 1), (2, 3)] 1 7 [(4, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABAABBBBA_leaf, v4_q11_AABAABBBBB_leaf]
  rfl

private theorem v4_q11_AABAABBB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 0 7 [(4, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABAABBBA_node, v4_q11_AABAABBBB_node]
  rfl

private theorem v4_q11_AABAABB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 0 7 [(4, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAABBA_node, v4_q11_AABAABBB_node]
  rfl

private theorem v4_q11_AABAAB_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 0 7 [(4, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAABA_node, v4_q11_AABAABB_node]
  rfl

private theorem v4_q11_AABAA_node :
    certifyV3Drop9 245 0 27 0 632 7 [(4, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 7
    [(4, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAAA_node, v4_q11_AABAAB_node]
  rfl

private theorem v4_q11_AABABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 31), (5, 1)] 7 [(4, 3), (3, 63)] 5 7 [(4, 3), (3, 31), (6, 1)] rfl]
  rw [v4_q11_AABABAAAAA_leaf, v4_q11_AABABAAAAB_leaf]
  rfl

private theorem v4_q11_AABABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 15), (5, 1), (1, 1)] 7 [(4, 3), (3, 15), (5, 3)] 1 7 [(4, 3), (3, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_AABABAAABA_leaf, v4_q11_AABABAAABB_leaf]
  rfl

private theorem v4_q11_AABABAAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 15), (4, 1), (1, 1)] 7 [(4, 3), (3, 31), (5, 1)] 0 7 [(4, 3), (3, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_AABABAAAA_node, v4_q11_AABABAAAB_node]
  rfl

private theorem v4_q11_AABABAABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 7), (4, 3), (2, 1)] 7 [(4, 3), (3, 7), (4, 7)] 2 7 [(4, 3), (3, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_AABABAABAA_leaf, v4_q11_AABABAABAB_leaf]
  rfl

private theorem v4_q11_AABABAABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 7), (4, 1), (2, 1), (1, 1)] 7 [(4, 3), (3, 7), (4, 1), (2, 3)] 1 7 [(4, 3), (3, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABABAABBA_leaf, v4_q11_AABABAABBB_leaf]
  rfl

private theorem v4_q11_AABABAAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 7), (4, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 7), (4, 3), (2, 1)] 0 7 [(4, 3), (3, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABABAABA_node, v4_q11_AABABAABB_node]
  rfl

private theorem v4_q11_AABABAA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 3), (3, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 15), (4, 1), (1, 1)] 0 7 [(4, 3), (3, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABABAAA_node, v4_q11_AABABAAB_node]
  rfl

private theorem v4_q11_AABABABAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 3), (3, 7), (3, 1)] 7 [(4, 3), (3, 3), (3, 15)] 3 7 [(4, 3), (3, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_AABABABAAA_leaf, v4_q11_AABABABAAB_leaf]
  rfl

private theorem v4_q11_AABABABAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 3), (3, 3), (3, 1), (1, 1)] 7 [(4, 3), (3, 3), (3, 3), (3, 3)] 1 7 [(4, 3), (3, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABABABABA_leaf, v4_q11_AABABABABB_leaf]
  rfl

private theorem v4_q11_AABABABA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 7 [(4, 3), (3, 3), (3, 7), (3, 1)] 0 7 [(4, 3), (3, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABABABAA_node, v4_q11_AABABABAB_node]
  rfl

private theorem v4_q11_AABABABBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 7 [(4, 3), (3, 3), (3, 1), (2, 7)] 2 7 [(4, 3), (3, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABABABBAA_leaf, v4_q11_AABABABBAB_leaf]
  rfl

private theorem v4_q11_AABABABBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 3), (3, 3), (3, 1), (2, 1), (2, 3)] 1 7 [(4, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABABABBBA_leaf, v4_q11_AABABABBBB_leaf]
  rfl

private theorem v4_q11_AABABABB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 0 7 [(4, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABABABBA_node, v4_q11_AABABABBB_node]
  rfl

private theorem v4_q11_AABABAB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 0 7 [(4, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABABABA_node, v4_q11_AABABABB_node]
  rfl

private theorem v4_q11_AABABA_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 0 7 [(4, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABABAA_node, v4_q11_AABABAB_node]
  rfl

private theorem v4_q11_AABABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 15), (4, 1)] 7 [(4, 3), (3, 1), (2, 31)] 4 7 [(4, 3), (3, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_AABABBAAAA_leaf, v4_q11_AABABBAAAB_leaf]
  rfl

private theorem v4_q11_AABABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 7), (4, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 7), (4, 3)] 1 7 [(4, 3), (3, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AABABBAABA_leaf, v4_q11_AABABBAABB_leaf]
  rfl

private theorem v4_q11_AABABBAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 15), (4, 1)] 0 7 [(4, 3), (3, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AABABBAAA_node, v4_q11_AABABBAAB_node]
  rfl

private theorem v4_q11_AABABBABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 7 [(4, 3), (3, 1), (2, 3), (3, 7)] 2 7 [(4, 3), (3, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AABABBABAA_leaf, v4_q11_AABABBABAB_leaf]
  rfl

private theorem v4_q11_AABABBABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 3), (3, 1), (2, 3)] 1 7 [(4, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABABBABBA_leaf, v4_q11_AABABBABBB_leaf]
  rfl

private theorem v4_q11_AABABBAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 0 7 [(4, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABABBABA_node, v4_q11_AABABBABB_node]
  rfl

private theorem v4_q11_AABABBA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 0 7 [(4, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABABBAA_node, v4_q11_AABABBAB_node]
  rfl

private theorem v4_q11_AABABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 7 [(4, 3), (3, 1), (2, 1), (2, 15)] 3 7 [(4, 3), (3, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AABABBBAAA_leaf, v4_q11_AABABBBAAB_leaf]
  rfl

private theorem v4_q11_AABABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 1), (2, 3), (3, 3)] 1 7 [(4, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABABBBABA_leaf, v4_q11_AABABBBABB_leaf]
  rfl

private theorem v4_q11_AABABBBA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 0 7 [(4, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABABBBAA_node, v4_q11_AABABBBAB_node]
  rfl

private theorem v4_q11_AABABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 7)] 2 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABABBBBAA_leaf, v4_q11_AABABBBBAB_leaf]
  rfl

private theorem v4_q11_AABABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABABBBBBA_leaf, v4_q11_AABABBBBBB_leaf]
  rfl

private theorem v4_q11_AABABBBB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABABBBBA_node, v4_q11_AABABBBBB_node]
  rfl

private theorem v4_q11_AABABBB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 7 [(4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABABBBA_node, v4_q11_AABABBBB_node]
  rfl

private theorem v4_q11_AABABB_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 7 [(4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABABBA_node, v4_q11_AABABBB_node]
  rfl

private theorem v4_q11_AABAB_node :
    certifyV3Drop9 245 0 27 0 632 7 [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 7
    [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABABA_node, v4_q11_AABABB_node]
  rfl

private theorem v4_q11_AABA_node :
    certifyV3Drop9 246 0 27 0 632 7 [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 7
    [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABAA_node, v4_q11_AABAB_node]
  rfl

private theorem v4_q11_AABBAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 63), (6, 1)] 7 [(4, 1), (2, 127)] 6 7 [(4, 1), (2, 63), (7, 1)] rfl]
  rw [v4_q11_AABBAAAAAA_leaf, v4_q11_AABBAAAAAB_leaf]
  rfl

private theorem v4_q11_AABBAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 31), (6, 1), (1, 1)] 7 [(4, 1), (2, 31), (6, 3)] 1 7 [(4, 1), (2, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_AABBAAAABA_leaf, v4_q11_AABBAAAABB_leaf]
  rfl

private theorem v4_q11_AABBAAAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 31), (5, 1), (1, 1)] 7 [(4, 1), (2, 63), (6, 1)] 0 7 [(4, 1), (2, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAAAAA_node, v4_q11_AABBAAAAB_node]
  rfl

private theorem v4_q11_AABBAAABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 15), (5, 3), (2, 1)] 7 [(4, 1), (2, 15), (5, 7)] 2 7 [(4, 1), (2, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_AABBAAABAA_leaf, v4_q11_AABBAAABAB_leaf]
  rfl

private theorem v4_q11_AABBAAABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 15), (5, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 15), (5, 1), (2, 3)] 1 7 [(4, 1), (2, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBAAABBA_leaf, v4_q11_AABBAAABBB_leaf]
  rfl

private theorem v4_q11_AABBAAAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 15), (5, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 15), (5, 3), (2, 1)] 0 7 [(4, 1), (2, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAAABA_node, v4_q11_AABBAAABB_node]
  rfl

private theorem v4_q11_AABBAAA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 31), (5, 1), (1, 1)] 0 7 [(4, 1), (2, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAAAA_node, v4_q11_AABBAAAB_node]
  rfl

private theorem v4_q11_AABBAABAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 7), (4, 7), (3, 1)] 7 [(4, 1), (2, 7), (4, 15)] 3 7 [(4, 1), (2, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_AABBAABAAA_leaf, v4_q11_AABBAABAAB_leaf]
  rfl

private theorem v4_q11_AABBAABAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 7), (4, 3), (3, 1), (1, 1)] 7 [(4, 1), (2, 7), (4, 3), (3, 3)] 1 7 [(4, 1), (2, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABBAABABA_leaf, v4_q11_AABBAABABB_leaf]
  rfl

private theorem v4_q11_AABBAABA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 7 [(4, 1), (2, 7), (4, 7), (3, 1)] 0 7 [(4, 1), (2, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAABAA_node, v4_q11_AABBAABAB_node]
  rfl

private theorem v4_q11_AABBAABBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 7 [(4, 1), (2, 7), (4, 1), (2, 7)] 2 7 [(4, 1), (2, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABBAABBAA_leaf, v4_q11_AABBAABBAB_leaf]
  rfl

private theorem v4_q11_AABBAABBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 7), (4, 1), (2, 1), (2, 3)] 1 7 [(4, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBAABBBA_leaf, v4_q11_AABBAABBBB_leaf]
  rfl

private theorem v4_q11_AABBAABB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 0 7 [(4, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAABBA_node, v4_q11_AABBAABBB_node]
  rfl

private theorem v4_q11_AABBAAB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 0 7 [(4, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAABA_node, v4_q11_AABBAABB_node]
  rfl

private theorem v4_q11_AABBAA_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAAA_node, v4_q11_AABBAAB_node]
  rfl

private theorem v4_q11_AABBABAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 15), (4, 1)] 7 [(4, 1), (2, 3), (3, 31)] 4 7 [(4, 1), (2, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_AABBABAAAA_leaf, v4_q11_AABBABAAAB_leaf]
  rfl

private theorem v4_q11_AABBABAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 7), (4, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 7), (4, 3)] 1 7 [(4, 1), (2, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AABBABAABA_leaf, v4_q11_AABBABAABB_leaf]
  rfl

private theorem v4_q11_AABBABAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 15), (4, 1)] 0 7 [(4, 1), (2, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AABBABAAA_node, v4_q11_AABBABAAB_node]
  rfl

private theorem v4_q11_AABBABABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 7 [(4, 1), (2, 3), (3, 3), (3, 7)] 2 7 [(4, 1), (2, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AABBABABAA_leaf, v4_q11_AABBABABAB_leaf]
  rfl

private theorem v4_q11_AABBABABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 3), (3, 1), (2, 3)] 1 7 [(4, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBABABBA_leaf, v4_q11_AABBABABBB_leaf]
  rfl

private theorem v4_q11_AABBABAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 0 7 [(4, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBABABA_node, v4_q11_AABBABABB_node]
  rfl

private theorem v4_q11_AABBABA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 0 7 [(4, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBABAA_node, v4_q11_AABBABAB_node]
  rfl

private theorem v4_q11_AABBABBAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 7 [(4, 1), (2, 3), (3, 1), (2, 15)] 3 7 [(4, 1), (2, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AABBABBAAA_leaf, v4_q11_AABBABBAAB_leaf]
  rfl

private theorem v4_q11_AABBABBAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 1), (2, 3), (3, 3)] 1 7 [(4, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABBABBABA_leaf, v4_q11_AABBABBABB_leaf]
  rfl

private theorem v4_q11_AABBABBA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 0 7 [(4, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABBABBAA_node, v4_q11_AABBABBAB_node]
  rfl

private theorem v4_q11_AABBABBBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 7)] 2 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABBABBBAA_leaf, v4_q11_AABBABBBAB_leaf]
  rfl

private theorem v4_q11_AABBABBBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBABBBBA_leaf, v4_q11_AABBABBBBB_leaf]
  rfl

private theorem v4_q11_AABBABBB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBABBBA_node, v4_q11_AABBABBBB_node]
  rfl

private theorem v4_q11_AABBABB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 7 [(4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBABBA_node, v4_q11_AABBABBB_node]
  rfl

private theorem v4_q11_AABBAB_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBABA_node, v4_q11_AABBABB_node]
  rfl

private theorem v4_q11_AABBA_node :
    certifyV3Drop9 245 0 27 0 632 7 [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 7
    [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBAA_node, v4_q11_AABBAB_node]
  rfl

private theorem v4_q11_AABBBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 31), (5, 1)] 7 [(4, 1), (2, 1), (2, 63)] 5 7 [(4, 1), (2, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_AABBBAAAAA_leaf, v4_q11_AABBBAAAAB_leaf]
  rfl

private theorem v4_q11_AABBBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 15), (5, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 15), (5, 3)] 1 7 [(4, 1), (2, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBAAABA_leaf, v4_q11_AABBBAAABB_leaf]
  rfl

private theorem v4_q11_AABBBAAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 31), (5, 1)] 0 7 [(4, 1), (2, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBAAAA_node, v4_q11_AABBBAAAB_node]
  rfl

private theorem v4_q11_AABBBAABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 7 [(4, 1), (2, 1), (2, 7), (4, 7)] 2 7 [(4, 1), (2, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_AABBBAABAA_leaf, v4_q11_AABBBAABAB_leaf]
  rfl

private theorem v4_q11_AABBBAABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 7), (4, 1), (2, 3)] 1 7 [(4, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBAABBA_leaf, v4_q11_AABBBAABBB_leaf]
  rfl

private theorem v4_q11_AABBBAAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 0 7 [(4, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBAABA_node, v4_q11_AABBBAABB_node]
  rfl

private theorem v4_q11_AABBBAA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBAAA_node, v4_q11_AABBBAAB_node]
  rfl

private theorem v4_q11_AABBBABAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 7 [(4, 1), (2, 1), (2, 3), (3, 15)] 3 7 [(4, 1), (2, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_AABBBABAAA_leaf, v4_q11_AABBBABAAB_leaf]
  rfl

private theorem v4_q11_AABBBABAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 3), (3, 3), (3, 3)] 1 7 [(4, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBABABA_leaf, v4_q11_AABBBABABB_leaf]
  rfl

private theorem v4_q11_AABBBABA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 0 7 [(4, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBABAA_node, v4_q11_AABBBABAB_node]
  rfl

private theorem v4_q11_AABBBABBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 7)] 2 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABBBABBAA_leaf, v4_q11_AABBBABBAB_leaf]
  rfl

private theorem v4_q11_AABBBABBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBABBBA_leaf, v4_q11_AABBBABBBB_leaf]
  rfl

private theorem v4_q11_AABBBABB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBABBA_node, v4_q11_AABBBABBB_node]
  rfl

private theorem v4_q11_AABBBAB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBABA_node, v4_q11_AABBBABB_node]
  rfl

private theorem v4_q11_AABBBA_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBAA_node, v4_q11_AABBBAB_node]
  rfl

private theorem v4_q11_AABBBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 31)] 4 7 [(4, 1), (2, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_AABBBBAAAA_leaf, v4_q11_AABBBBAAAB_leaf]
  rfl

private theorem v4_q11_AABBBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 7), (4, 3)] 1 7 [(4, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBBAABA_leaf, v4_q11_AABBBBAABB_leaf]
  rfl

private theorem v4_q11_AABBBBAA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBBAAA_node, v4_q11_AABBBBAAB_node]
  rfl

private theorem v4_q11_AABBBBABA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 7)] 2 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_AABBBBABAA_leaf, v4_q11_AABBBBABAB_leaf]
  rfl

private theorem v4_q11_AABBBBABB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBBABBA_leaf, v4_q11_AABBBBABBB_leaf]
  rfl

private theorem v4_q11_AABBBBAB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBBABA_node, v4_q11_AABBBBABB_node]
  rfl

private theorem v4_q11_AABBBBA_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBBAA_node, v4_q11_AABBBBAB_node]
  rfl

private theorem v4_q11_AABBBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 15)] 3 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_AABBBBBAAA_leaf, v4_q11_AABBBBBAAB_leaf]
  rfl

private theorem v4_q11_AABBBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBBBABA_leaf, v4_q11_AABBBBBABB_leaf]
  rfl

private theorem v4_q11_AABBBBBA_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBBBAA_node, v4_q11_AABBBBBAB_node]
  rfl

private theorem v4_q11_AABBBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_AABBBBBBAA_leaf, v4_q11_AABBBBBBAB_leaf]
  rfl

private theorem v4_q11_AABBBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_AABBBBBBBA_leaf, v4_q11_AABBBBBBBB_leaf]
  rfl

private theorem v4_q11_AABBBBBB_node :
    certifyV3Drop9 242 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBBBBA_node, v4_q11_AABBBBBBB_node]
  rfl

private theorem v4_q11_AABBBBB_node :
    certifyV3Drop9 243 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBBBA_node, v4_q11_AABBBBBB_node]
  rfl

private theorem v4_q11_AABBBB_node :
    certifyV3Drop9 244 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBBA_node, v4_q11_AABBBBB_node]
  rfl

private theorem v4_q11_AABBB_node :
    certifyV3Drop9 245 0 27 0 632 7 [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 7
    [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBBA_node, v4_q11_AABBBB_node]
  rfl

private theorem v4_q11_AABB_node :
    certifyV3Drop9 246 0 27 0 632 7 [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 7
    [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABBA_node, v4_q11_AABBB_node]
  rfl

private theorem v4_q11_AAB_node :
    certifyV3Drop9 247 0 27 0 632 7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 7
    [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AABA_node, v4_q11_AABB_node]
  rfl

private theorem v4_q11_AA_node :
    certifyV3Drop9 248 0 27 0 632 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 247 0 27 0 632 7
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 15 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 7 [(4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AAA_node, v4_q11_AAB_node]
  rfl

private theorem v4_q11_ABAAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 255), (8, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 255), (8, 1)] 3 [(3, 511)] 8 3 [(3, 255), (9, 1)] rfl]
  rw [v4_q11_ABAAAAAAAA_leaf, v4_q11_ABAAAAAAAB_leaf]
  rfl

private theorem v4_q11_ABAAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 127), (8, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 127), (8, 1), (1, 1)] 3 [(3, 127), (8, 3)] 1 3 [(3, 127), (8, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAAAAABA_leaf, v4_q11_ABAAAAAABB_leaf]
  rfl

private theorem v4_q11_ABAAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 127), (7, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 127), (7, 1), (1, 1)] 3 [(3, 255), (8, 1)] 0 3 [(3, 127), (8, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAAAAA_node, v4_q11_ABAAAAAAB_node]
  rfl

private theorem v4_q11_ABAAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 63), (7, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 63), (7, 3), (2, 1)] 3 [(3, 63), (7, 7)] 2 3 [(3, 63), (7, 3), (3, 1)] rfl]
  rw [v4_q11_ABAAAAABAA_leaf, v4_q11_ABAAAAABAB_leaf]
  rfl

private theorem v4_q11_ABAAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 63), (7, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 63), (7, 1), (2, 1), (1, 1)] 3 [(3, 63), (7, 1), (2, 3)] 1 3 [(3, 63), (7, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAAAABBA_leaf, v4_q11_ABAAAAABBB_leaf]
  rfl

private theorem v4_q11_ABAAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 63), (7, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 63), (7, 1), (1, 1), (1, 1)] 3 [(3, 63), (7, 3), (2, 1)] 0 3 [(3, 63), (7, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAAABA_node, v4_q11_ABAAAAABB_node]
  rfl

private theorem v4_q11_ABAAAAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 63), (6, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 63), (6, 1), (1, 1), (1, 1)] 3 [(3, 127), (7, 1), (1, 1)] 0 3 [(3, 63), (7, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAAAA_node, v4_q11_ABAAAAAB_node]
  rfl

private theorem v4_q11_ABAAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 31), (6, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 31), (6, 7), (3, 1)] 3 [(3, 31), (6, 15)] 3 3 [(3, 31), (6, 7), (4, 1)] rfl]
  rw [v4_q11_ABAAAABAAA_leaf, v4_q11_ABAAAABAAB_leaf]
  rfl

private theorem v4_q11_ABAAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 31), (6, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 31), (6, 3), (3, 1), (1, 1)] 3 [(3, 31), (6, 3), (3, 3)] 1 3 [(3, 31), (6, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAAABABA_leaf, v4_q11_ABAAAABABB_leaf]
  rfl

private theorem v4_q11_ABAAAABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 31), (6, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 31), (6, 3), (2, 1), (1, 1)] 3 [(3, 31), (6, 7), (3, 1)] 0 3 [(3, 31), (6, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAABAA_node, v4_q11_ABAAAABAB_node]
  rfl

private theorem v4_q11_ABAAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 31), (6, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 31), (6, 1), (2, 3), (2, 1)] 3 [(3, 31), (6, 1), (2, 7)] 2 3 [(3, 31), (6, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABAAAABBAA_leaf, v4_q11_ABAAAABBAB_leaf]
  rfl

private theorem v4_q11_ABAAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 31), (6, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 31), (6, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 31), (6, 1), (2, 1), (2, 3)] 1 3 [(3, 31), (6, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAAABBBA_leaf, v4_q11_ABAAAABBBB_leaf]
  rfl

private theorem v4_q11_ABAAAABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 31), (6, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 31), (6, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 31), (6, 1), (2, 3), (2, 1)] 0 3 [(3, 31), (6, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAABBA_node, v4_q11_ABAAAABBB_node]
  rfl

private theorem v4_q11_ABAAAAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 31), (6, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 31), (6, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 31), (6, 3), (2, 1), (1, 1)] 0 3 [(3, 31), (6, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAABA_node, v4_q11_ABAAAABB_node]
  rfl

private theorem v4_q11_ABAAAA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 31), (5, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 31), (5, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 63), (6, 1), (1, 1), (1, 1)] 0 3 [(3, 31), (6, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAAA_node, v4_q11_ABAAAAB_node]
  rfl

private theorem v4_q11_ABAAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 15), (4, 1)] 3 [(3, 15), (5, 31)] 4 3 [(3, 15), (5, 15), (5, 1)] rfl]
  rw [v4_q11_ABAAABAAAA_leaf, v4_q11_ABAAABAAAB_leaf]
  rfl

private theorem v4_q11_ABAAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 7), (4, 1), (1, 1)] 3 [(3, 15), (5, 7), (4, 3)] 1 3 [(3, 15), (5, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAABAABA_leaf, v4_q11_ABAAABAABB_leaf]
  rfl

private theorem v4_q11_ABAAABAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 15), (5, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 15), (5, 7), (3, 1), (1, 1)] 3 [(3, 15), (5, 15), (4, 1)] 0 3 [(3, 15), (5, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAABAAA_node, v4_q11_ABAAABAAB_node]
  rfl

private theorem v4_q11_ABAAABABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 3), (3, 3), (2, 1)] 3 [(3, 15), (5, 3), (3, 7)] 2 3 [(3, 15), (5, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABAAABABAA_leaf, v4_q11_ABAAABABAB_leaf]
  rfl

private theorem v4_q11_ABAAABABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 15), (5, 3), (3, 1), (2, 3)] 1 3 [(3, 15), (5, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAABABBA_leaf, v4_q11_ABAAABABBB_leaf]
  rfl

private theorem v4_q11_ABAAABAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 15), (5, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 15), (5, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 15), (5, 3), (3, 3), (2, 1)] 0 3 [(3, 15), (5, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAABABA_node, v4_q11_ABAAABABB_node]
  rfl

private theorem v4_q11_ABAAABA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 15), (5, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 15), (5, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 15), (5, 7), (3, 1), (1, 1)] 0 3 [(3, 15), (5, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAABAA_node, v4_q11_ABAAABAB_node]
  rfl

private theorem v4_q11_ABAAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 1), (2, 7), (3, 1)] 3 [(3, 15), (5, 1), (2, 15)] 3 3 [(3, 15), (5, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABAAABBAAA_leaf, v4_q11_ABAAABBAAB_leaf]
  rfl

private theorem v4_q11_ABAAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 15), (5, 1), (2, 3), (3, 3)] 1 3 [(3, 15), (5, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAABBABA_leaf, v4_q11_ABAAABBABB_leaf]
  rfl

private theorem v4_q11_ABAAABBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 15), (5, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 15), (5, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 15), (5, 1), (2, 7), (3, 1)] 0 3 [(3, 15), (5, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAABBAA_node, v4_q11_ABAAABBAB_node]
  rfl

private theorem v4_q11_ABAAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 15), (5, 1), (2, 1), (2, 7)] 2 3 [(3, 15), (5, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABAAABBBAA_leaf, v4_q11_ABAAABBBAB_leaf]
  rfl

private theorem v4_q11_ABAAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 15), (5, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAAABBBBA_leaf, v4_q11_ABAAABBBBB_leaf]
  rfl

private theorem v4_q11_ABAAABBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 15), (5, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAABBBA_node, v4_q11_ABAAABBBB_node]
  rfl

private theorem v4_q11_ABAAABB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 15), (5, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAABBA_node, v4_q11_ABAAABBB_node]
  rfl

private theorem v4_q11_ABAAAB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 15), (5, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAABA_node, v4_q11_ABAAABB_node]
  rfl

private theorem v4_q11_ABAAA_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 31), (5, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAAA_node, v4_q11_ABAAAB_node]
  rfl

private theorem v4_q11_ABAABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 31), (5, 1)] 3 [(3, 7), (4, 63)] 5 3 [(3, 7), (4, 31), (6, 1)] rfl]
  rw [v4_q11_ABAABAAAAA_leaf, v4_q11_ABAABAAAAB_leaf]
  rfl

private theorem v4_q11_ABAABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 15), (5, 1), (1, 1)] 3 [(3, 7), (4, 15), (5, 3)] 1 3 [(3, 7), (4, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABAAABA_leaf, v4_q11_ABAABAAABB_leaf]
  rfl

private theorem v4_q11_ABAABAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 15), (4, 1), (1, 1)] 3 [(3, 7), (4, 31), (5, 1)] 0 3 [(3, 7), (4, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABAAAA_node, v4_q11_ABAABAAAB_node]
  rfl

private theorem v4_q11_ABAABAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 7), (4, 3), (2, 1)] 3 [(3, 7), (4, 7), (4, 7)] 2 3 [(3, 7), (4, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_ABAABAABAA_leaf, v4_q11_ABAABAABAB_leaf]
  rfl

private theorem v4_q11_ABAABAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 7), (4, 1), (2, 1), (1, 1)] 3 [(3, 7), (4, 7), (4, 1), (2, 3)] 1 3 [(3, 7), (4, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABAABBA_leaf, v4_q11_ABAABAABBB_leaf]
  rfl

private theorem v4_q11_ABAABAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 7), (4, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 7), (4, 3), (2, 1)] 0 3 [(3, 7), (4, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABAABA_node, v4_q11_ABAABAABB_node]
  rfl

private theorem v4_q11_ABAABAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 7), (4, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 7), (4, 7), (3, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 15), (4, 1), (1, 1)] 0 3 [(3, 7), (4, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABAAA_node, v4_q11_ABAABAAB_node]
  rfl

private theorem v4_q11_ABAABABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 3), (3, 7), (3, 1)] 3 [(3, 7), (4, 3), (3, 15)] 3 3 [(3, 7), (4, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_ABAABABAAA_leaf, v4_q11_ABAABABAAB_leaf]
  rfl

private theorem v4_q11_ABAABABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 3), (3, 3), (3, 1), (1, 1)] 3 [(3, 7), (4, 3), (3, 3), (3, 3)] 1 3 [(3, 7), (4, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABABABA_leaf, v4_q11_ABAABABABB_leaf]
  rfl

private theorem v4_q11_ABAABABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 3), (3, 3), (2, 1), (1, 1)] 3 [(3, 7), (4, 3), (3, 7), (3, 1)] 0 3 [(3, 7), (4, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABABAA_node, v4_q11_ABAABABAB_node]
  rfl

private theorem v4_q11_ABAABABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 3), (3, 1), (2, 3), (2, 1)] 3 [(3, 7), (4, 3), (3, 1), (2, 7)] 2 3 [(3, 7), (4, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABAABABBAA_leaf, v4_q11_ABAABABBAB_leaf]
  rfl

private theorem v4_q11_ABAABABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 7), (4, 3), (3, 1), (2, 1), (2, 3)] 1 3 [(3, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABABBBA_leaf, v4_q11_ABAABABBBB_leaf]
  rfl

private theorem v4_q11_ABAABABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 3), (3, 1), (2, 3), (2, 1)] 0 3 [(3, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABABBA_node, v4_q11_ABAABABBB_node]
  rfl

private theorem v4_q11_ABAABAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 3), (3, 3), (2, 1), (1, 1)] 0 3 [(3, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABABA_node, v4_q11_ABAABABB_node]
  rfl

private theorem v4_q11_ABAABA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 7), (3, 1), (1, 1), (1, 1)] 0 3 [(3, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABAA_node, v4_q11_ABAABAB_node]
  rfl

private theorem v4_q11_ABAABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 15), (4, 1)] 3 [(3, 7), (4, 1), (2, 31)] 4 3 [(3, 7), (4, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_ABAABBAAAA_leaf, v4_q11_ABAABBAAAB_leaf]
  rfl

private theorem v4_q11_ABAABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 7), (4, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 7), (4, 3)] 1 3 [(3, 7), (4, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABBAABA_leaf, v4_q11_ABAABBAABB_leaf]
  rfl

private theorem v4_q11_ABAABBAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 1), (2, 7), (3, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 15), (4, 1)] 0 3 [(3, 7), (4, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABBAAA_node, v4_q11_ABAABBAAB_node]
  rfl

private theorem v4_q11_ABAABBABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 3), (3, 3), (2, 1)] 3 [(3, 7), (4, 1), (2, 3), (3, 7)] 2 3 [(3, 7), (4, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABAABBABAA_leaf, v4_q11_ABAABBABAB_leaf]
  rfl

private theorem v4_q11_ABAABBABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 3), (3, 1), (2, 3)] 1 3 [(3, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABBABBA_leaf, v4_q11_ABAABBABBB_leaf]
  rfl

private theorem v4_q11_ABAABBAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 3), (3, 3), (2, 1)] 0 3 [(3, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABBABA_node, v4_q11_ABAABBABB_node]
  rfl

private theorem v4_q11_ABAABBA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 7), (3, 1), (1, 1)] 0 3 [(3, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABBAA_node, v4_q11_ABAABBAB_node]
  rfl

private theorem v4_q11_ABAABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (2, 7), (3, 1)] 3 [(3, 7), (4, 1), (2, 1), (2, 15)] 3 3 [(3, 7), (4, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABAABBBAAA_leaf, v4_q11_ABAABBBAAB_leaf]
  rfl

private theorem v4_q11_ABAABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 1), (2, 3), (3, 3)] 1 3 [(3, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABBBABA_leaf, v4_q11_ABAABBBABB_leaf]
  rfl

private theorem v4_q11_ABAABBBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 1), (2, 7), (3, 1)] 0 3 [(3, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABBBAA_node, v4_q11_ABAABBBAB_node]
  rfl

private theorem v4_q11_ABAABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 7)] 2 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABAABBBBAA_leaf, v4_q11_ABAABBBBAB_leaf]
  rfl

private theorem v4_q11_ABAABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABAABBBBBA_leaf, v4_q11_ABAABBBBBB_leaf]
  rfl

private theorem v4_q11_ABAABBBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABBBBA_node, v4_q11_ABAABBBBB_node]
  rfl

private theorem v4_q11_ABAABBB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABBBA_node, v4_q11_ABAABBBB_node]
  rfl

private theorem v4_q11_ABAABB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABBA_node, v4_q11_ABAABBB_node]
  rfl

private theorem v4_q11_ABAAB_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAABA_node, v4_q11_ABAABB_node]
  rfl

private theorem v4_q11_ABAA_node :
    certifyV3Drop9 246 0 27 0 632 3 [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 3
    [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAAA_node, v4_q11_ABAAB_node]
  rfl

private theorem v4_q11_ABABAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 63), (6, 1)] 3 [(3, 3), (3, 127)] 6 3 [(3, 3), (3, 63), (7, 1)] rfl]
  rw [v4_q11_ABABAAAAAA_leaf, v4_q11_ABABAAAAAB_leaf]
  rfl

private theorem v4_q11_ABABAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 31), (6, 1), (1, 1)] 3 [(3, 3), (3, 31), (6, 3)] 1 3 [(3, 3), (3, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_ABABAAAABA_leaf, v4_q11_ABABAAAABB_leaf]
  rfl

private theorem v4_q11_ABABAAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 31), (5, 1), (1, 1)] 3 [(3, 3), (3, 63), (6, 1)] 0 3 [(3, 3), (3, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAAAAA_node, v4_q11_ABABAAAAB_node]
  rfl

private theorem v4_q11_ABABAAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 15), (5, 3), (2, 1)] 3 [(3, 3), (3, 15), (5, 7)] 2 3 [(3, 3), (3, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_ABABAAABAA_leaf, v4_q11_ABABAAABAB_leaf]
  rfl

private theorem v4_q11_ABABAAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 15), (5, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 15), (5, 1), (2, 3)] 1 3 [(3, 3), (3, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABAAABBA_leaf, v4_q11_ABABAAABBB_leaf]
  rfl

private theorem v4_q11_ABABAAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 15), (5, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 15), (5, 3), (2, 1)] 0 3 [(3, 3), (3, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAAABA_node, v4_q11_ABABAAABB_node]
  rfl

private theorem v4_q11_ABABAAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 15), (4, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 31), (5, 1), (1, 1)] 0 3 [(3, 3), (3, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAAAA_node, v4_q11_ABABAAAB_node]
  rfl

private theorem v4_q11_ABABAABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 7), (4, 7), (3, 1)] 3 [(3, 3), (3, 7), (4, 15)] 3 3 [(3, 3), (3, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_ABABAABAAA_leaf, v4_q11_ABABAABAAB_leaf]
  rfl

private theorem v4_q11_ABABAABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 7), (4, 3), (3, 1), (1, 1)] 3 [(3, 3), (3, 7), (4, 3), (3, 3)] 1 3 [(3, 3), (3, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABABAABABA_leaf, v4_q11_ABABAABABB_leaf]
  rfl

private theorem v4_q11_ABABAABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 7), (4, 3), (2, 1), (1, 1)] 3 [(3, 3), (3, 7), (4, 7), (3, 1)] 0 3 [(3, 3), (3, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAABAA_node, v4_q11_ABABAABAB_node]
  rfl

private theorem v4_q11_ABABAABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 7), (4, 1), (2, 3), (2, 1)] 3 [(3, 3), (3, 7), (4, 1), (2, 7)] 2 3 [(3, 3), (3, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABABAABBAA_leaf, v4_q11_ABABAABBAB_leaf]
  rfl

private theorem v4_q11_ABABAABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 7), (4, 1), (2, 1), (2, 3)] 1 3 [(3, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABAABBBA_leaf, v4_q11_ABABAABBBB_leaf]
  rfl

private theorem v4_q11_ABABAABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 7), (4, 1), (2, 3), (2, 1)] 0 3 [(3, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAABBA_node, v4_q11_ABABAABBB_node]
  rfl

private theorem v4_q11_ABABAAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 7), (4, 3), (2, 1), (1, 1)] 0 3 [(3, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAABA_node, v4_q11_ABABAABB_node]
  rfl

private theorem v4_q11_ABABAA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 15), (4, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAAA_node, v4_q11_ABABAAB_node]
  rfl

private theorem v4_q11_ABABABAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 15), (4, 1)] 3 [(3, 3), (3, 3), (3, 31)] 4 3 [(3, 3), (3, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_ABABABAAAA_leaf, v4_q11_ABABABAAAB_leaf]
  rfl

private theorem v4_q11_ABABABAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 7), (4, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 7), (4, 3)] 1 3 [(3, 3), (3, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABABABAABA_leaf, v4_q11_ABABABAABB_leaf]
  rfl

private theorem v4_q11_ABABABAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 3), (3, 7), (3, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 15), (4, 1)] 0 3 [(3, 3), (3, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABABABAAA_node, v4_q11_ABABABAAB_node]
  rfl

private theorem v4_q11_ABABABABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 3), (3, 3), (2, 1)] 3 [(3, 3), (3, 3), (3, 3), (3, 7)] 2 3 [(3, 3), (3, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABABABABAA_leaf, v4_q11_ABABABABAB_leaf]
  rfl

private theorem v4_q11_ABABABABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 3), (3, 1), (2, 3)] 1 3 [(3, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABABABBA_leaf, v4_q11_ABABABABBB_leaf]
  rfl

private theorem v4_q11_ABABABAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 3), (3, 3), (2, 1)] 0 3 [(3, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABABABA_node, v4_q11_ABABABABB_node]
  rfl

private theorem v4_q11_ABABABA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 7), (3, 1), (1, 1)] 0 3 [(3, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABABAA_node, v4_q11_ABABABAB_node]
  rfl

private theorem v4_q11_ABABABBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (2, 7), (3, 1)] 3 [(3, 3), (3, 3), (3, 1), (2, 15)] 3 3 [(3, 3), (3, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABABABBAAA_leaf, v4_q11_ABABABBAAB_leaf]
  rfl

private theorem v4_q11_ABABABBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 1), (2, 3), (3, 3)] 1 3 [(3, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABABABBABA_leaf, v4_q11_ABABABBABB_leaf]
  rfl

private theorem v4_q11_ABABABBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 1), (2, 7), (3, 1)] 0 3 [(3, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABABABBAA_node, v4_q11_ABABABBAB_node]
  rfl

private theorem v4_q11_ABABABBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 7)] 2 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABABABBBAA_leaf, v4_q11_ABABABBBAB_leaf]
  rfl

private theorem v4_q11_ABABABBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABABBBBA_leaf, v4_q11_ABABABBBBB_leaf]
  rfl

private theorem v4_q11_ABABABBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABABBBA_node, v4_q11_ABABABBBB_node]
  rfl

private theorem v4_q11_ABABABB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABABBA_node, v4_q11_ABABABBB_node]
  rfl

private theorem v4_q11_ABABAB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABABA_node, v4_q11_ABABABB_node]
  rfl

private theorem v4_q11_ABABA_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABAA_node, v4_q11_ABABAB_node]
  rfl

private theorem v4_q11_ABABBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 31), (5, 1)] 3 [(3, 3), (3, 1), (2, 63)] 5 3 [(3, 3), (3, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_ABABBAAAAA_leaf, v4_q11_ABABBAAAAB_leaf]
  rfl

private theorem v4_q11_ABABBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 15), (5, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 15), (5, 3)] 1 3 [(3, 3), (3, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBAAABA_leaf, v4_q11_ABABBAAABB_leaf]
  rfl

private theorem v4_q11_ABABBAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 15), (4, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 31), (5, 1)] 0 3 [(3, 3), (3, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBAAAA_node, v4_q11_ABABBAAAB_node]
  rfl

private theorem v4_q11_ABABBAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 7), (4, 3), (2, 1)] 3 [(3, 3), (3, 1), (2, 7), (4, 7)] 2 3 [(3, 3), (3, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_ABABBAABAA_leaf, v4_q11_ABABBAABAB_leaf]
  rfl

private theorem v4_q11_ABABBAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 7), (4, 1), (2, 3)] 1 3 [(3, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBAABBA_leaf, v4_q11_ABABBAABBB_leaf]
  rfl

private theorem v4_q11_ABABBAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 7), (4, 3), (2, 1)] 0 3 [(3, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBAABA_node, v4_q11_ABABBAABB_node]
  rfl

private theorem v4_q11_ABABBAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 15), (4, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBAAA_node, v4_q11_ABABBAAB_node]
  rfl

private theorem v4_q11_ABABBABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (3, 7), (3, 1)] 3 [(3, 3), (3, 1), (2, 3), (3, 15)] 3 3 [(3, 3), (3, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_ABABBABAAA_leaf, v4_q11_ABABBABAAB_leaf]
  rfl

private theorem v4_q11_ABABBABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 3), (3, 3), (3, 3)] 1 3 [(3, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBABABA_leaf, v4_q11_ABABBABABB_leaf]
  rfl

private theorem v4_q11_ABABBABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 3), (3, 7), (3, 1)] 0 3 [(3, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBABAA_node, v4_q11_ABABBABAB_node]
  rfl

private theorem v4_q11_ABABBABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 7)] 2 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABABBABBAA_leaf, v4_q11_ABABBABBAB_leaf]
  rfl

private theorem v4_q11_ABABBABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBABBBA_leaf, v4_q11_ABABBABBBB_leaf]
  rfl

private theorem v4_q11_ABABBABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBABBA_node, v4_q11_ABABBABBB_node]
  rfl

private theorem v4_q11_ABABBAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBABA_node, v4_q11_ABABBABB_node]
  rfl

private theorem v4_q11_ABABBA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBAA_node, v4_q11_ABABBAB_node]
  rfl

private theorem v4_q11_ABABBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 15), (4, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 31)] 4 3 [(3, 3), (3, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_ABABBBAAAA_leaf, v4_q11_ABABBBAAAB_leaf]
  rfl

private theorem v4_q11_ABABBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 7), (4, 3)] 1 3 [(3, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBBAABA_leaf, v4_q11_ABABBBAABB_leaf]
  rfl

private theorem v4_q11_ABABBBAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 15), (4, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBBAAA_node, v4_q11_ABABBBAAB_node]
  rfl

private theorem v4_q11_ABABBBABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 7)] 2 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABABBBABAA_leaf, v4_q11_ABABBBABAB_leaf]
  rfl

private theorem v4_q11_ABABBBABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBBABBA_leaf, v4_q11_ABABBBABBB_leaf]
  rfl

private theorem v4_q11_ABABBBAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBBABA_node, v4_q11_ABABBBABB_node]
  rfl

private theorem v4_q11_ABABBBA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBBAA_node, v4_q11_ABABBBAB_node]
  rfl

private theorem v4_q11_ABABBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 15)] 3 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABABBBBAAA_leaf, v4_q11_ABABBBBAAB_leaf]
  rfl

private theorem v4_q11_ABABBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBBBABA_leaf, v4_q11_ABABBBBABB_leaf]
  rfl

private theorem v4_q11_ABABBBBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBBBAA_node, v4_q11_ABABBBBAB_node]
  rfl

private theorem v4_q11_ABABBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABABBBBBAA_leaf, v4_q11_ABABBBBBAB_leaf]
  rfl

private theorem v4_q11_ABABBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABABBBBBBA_leaf, v4_q11_ABABBBBBBB_leaf]
  rfl

private theorem v4_q11_ABABBBBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBBBBA_node, v4_q11_ABABBBBBB_node]
  rfl

private theorem v4_q11_ABABBBB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBBBA_node, v4_q11_ABABBBBB_node]
  rfl

private theorem v4_q11_ABABBB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBBA_node, v4_q11_ABABBBB_node]
  rfl

private theorem v4_q11_ABABB_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABBA_node, v4_q11_ABABBB_node]
  rfl

private theorem v4_q11_ABAB_node :
    certifyV3Drop9 246 0 27 0 632 3 [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 3
    [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABABA_node, v4_q11_ABABB_node]
  rfl

private theorem v4_q11_ABA_node :
    certifyV3Drop9 247 0 27 0 632 3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 3
    [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABAA_node, v4_q11_ABAB_node]
  rfl

private theorem v4_q11_ABBAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 127), (7, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 127), (7, 1)] 3 [(3, 1), (2, 255)] 7 3 [(3, 1), (2, 127), (8, 1)] rfl]
  rw [v4_q11_ABBAAAAAAA_leaf, v4_q11_ABBAAAAAAB_leaf]
  rfl

private theorem v4_q11_ABBAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 63), (7, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 63), (7, 1), (1, 1)] 3 [(3, 1), (2, 63), (7, 3)] 1 3 [(3, 1), (2, 63), (7, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAAAAABA_leaf, v4_q11_ABBAAAAABB_leaf]
  rfl

private theorem v4_q11_ABBAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 63), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 63), (6, 1), (1, 1)] 3 [(3, 1), (2, 127), (7, 1)] 0 3 [(3, 1), (2, 63), (7, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAAAAA_node, v4_q11_ABBAAAAAB_node]
  rfl

private theorem v4_q11_ABBAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 31), (6, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 31), (6, 3), (2, 1)] 3 [(3, 1), (2, 31), (6, 7)] 2 3 [(3, 1), (2, 31), (6, 3), (3, 1)] rfl]
  rw [v4_q11_ABBAAAABAA_leaf, v4_q11_ABBAAAABAB_leaf]
  rfl

private theorem v4_q11_ABBAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 31), (6, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 31), (6, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 31), (6, 1), (2, 3)] 1 3 [(3, 1), (2, 31), (6, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAAAABBA_leaf, v4_q11_ABBAAAABBB_leaf]
  rfl

private theorem v4_q11_ABBAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 31), (6, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 31), (6, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 31), (6, 3), (2, 1)] 0 3 [(3, 1), (2, 31), (6, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAAABA_node, v4_q11_ABBAAAABB_node]
  rfl

private theorem v4_q11_ABBAAAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 31), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 31), (5, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 63), (6, 1), (1, 1)] 0 3 [(3, 1), (2, 31), (6, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAAAA_node, v4_q11_ABBAAAAB_node]
  rfl

private theorem v4_q11_ABBAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 15), (5, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 15), (5, 7), (3, 1)] 3 [(3, 1), (2, 15), (5, 15)] 3 3 [(3, 1), (2, 15), (5, 7), (4, 1)] rfl]
  rw [v4_q11_ABBAAABAAA_leaf, v4_q11_ABBAAABAAB_leaf]
  rfl

private theorem v4_q11_ABBAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 15), (5, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 15), (5, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 15), (5, 3), (3, 3)] 1 3 [(3, 1), (2, 15), (5, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAAABABA_leaf, v4_q11_ABBAAABABB_leaf]
  rfl

private theorem v4_q11_ABBAAABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 15), (5, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 15), (5, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 15), (5, 7), (3, 1)] 0 3 [(3, 1), (2, 15), (5, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAABAA_node, v4_q11_ABBAAABAB_node]
  rfl

private theorem v4_q11_ABBAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 15), (5, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 15), (5, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 15), (5, 1), (2, 7)] 2 3 [(3, 1), (2, 15), (5, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBAAABBAA_leaf, v4_q11_ABBAAABBAB_leaf]
  rfl

private theorem v4_q11_ABBAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 15), (5, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAAABBBA_leaf, v4_q11_ABBAAABBBB_leaf]
  rfl

private theorem v4_q11_ABBAAABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 15), (5, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAABBA_node, v4_q11_ABBAAABBB_node]
  rfl

private theorem v4_q11_ABBAAAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 15), (5, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAABA_node, v4_q11_ABBAAABB_node]
  rfl

private theorem v4_q11_ABBAAA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 31), (5, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAAA_node, v4_q11_ABBAAAB_node]
  rfl

private theorem v4_q11_ABBAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 15), (4, 1)] 3 [(3, 1), (2, 7), (4, 31)] 4 3 [(3, 1), (2, 7), (4, 15), (5, 1)] rfl]
  rw [v4_q11_ABBAABAAAA_leaf, v4_q11_ABBAABAAAB_leaf]
  rfl

private theorem v4_q11_ABBAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 7), (4, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 7), (4, 3)] 1 3 [(3, 1), (2, 7), (4, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAABAABA_leaf, v4_q11_ABBAABAABB_leaf]
  rfl

private theorem v4_q11_ABBAABAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 7), (4, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 7), (4, 7), (3, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 15), (4, 1)] 0 3 [(3, 1), (2, 7), (4, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAABAAA_node, v4_q11_ABBAABAAB_node]
  rfl

private theorem v4_q11_ABBAABABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 3), (3, 3), (2, 1)] 3 [(3, 1), (2, 7), (4, 3), (3, 7)] 2 3 [(3, 1), (2, 7), (4, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABBAABABAA_leaf, v4_q11_ABBAABABAB_leaf]
  rfl

private theorem v4_q11_ABBAABABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 3), (3, 1), (2, 3)] 1 3 [(3, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAABABBA_leaf, v4_q11_ABBAABABBB_leaf]
  rfl

private theorem v4_q11_ABBAABAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 3), (3, 3), (2, 1)] 0 3 [(3, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAABABA_node, v4_q11_ABBAABABB_node]
  rfl

private theorem v4_q11_ABBAABA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 7), (3, 1), (1, 1)] 0 3 [(3, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAABAA_node, v4_q11_ABBAABAB_node]
  rfl

private theorem v4_q11_ABBAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (2, 7), (3, 1)] 3 [(3, 1), (2, 7), (4, 1), (2, 15)] 3 3 [(3, 1), (2, 7), (4, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABBAABBAAA_leaf, v4_q11_ABBAABBAAB_leaf]
  rfl

private theorem v4_q11_ABBAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 1), (2, 3), (3, 3)] 1 3 [(3, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAABBABA_leaf, v4_q11_ABBAABBABB_leaf]
  rfl

private theorem v4_q11_ABBAABBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 1), (2, 7), (3, 1)] 0 3 [(3, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAABBAA_node, v4_q11_ABBAABBAB_node]
  rfl

private theorem v4_q11_ABBAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 7)] 2 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBAABBBAA_leaf, v4_q11_ABBAABBBAB_leaf]
  rfl

private theorem v4_q11_ABBAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBAABBBBA_leaf, v4_q11_ABBAABBBBB_leaf]
  rfl

private theorem v4_q11_ABBAABBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAABBBA_node, v4_q11_ABBAABBBB_node]
  rfl

private theorem v4_q11_ABBAABB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAABBA_node, v4_q11_ABBAABBB_node]
  rfl

private theorem v4_q11_ABBAAB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAABA_node, v4_q11_ABBAABB_node]
  rfl

private theorem v4_q11_ABBAA_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAAA_node, v4_q11_ABBAAB_node]
  rfl

private theorem v4_q11_ABBABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 31), (5, 1)] 3 [(3, 1), (2, 3), (3, 63)] 5 3 [(3, 1), (2, 3), (3, 31), (6, 1)] rfl]
  rw [v4_q11_ABBABAAAAA_leaf, v4_q11_ABBABAAAAB_leaf]
  rfl

private theorem v4_q11_ABBABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 15), (5, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 15), (5, 3)] 1 3 [(3, 1), (2, 3), (3, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABAAABA_leaf, v4_q11_ABBABAAABB_leaf]
  rfl

private theorem v4_q11_ABBABAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 15), (4, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 31), (5, 1)] 0 3 [(3, 1), (2, 3), (3, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABAAAA_node, v4_q11_ABBABAAAB_node]
  rfl

private theorem v4_q11_ABBABAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 7), (4, 3), (2, 1)] 3 [(3, 1), (2, 3), (3, 7), (4, 7)] 2 3 [(3, 1), (2, 3), (3, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_ABBABAABAA_leaf, v4_q11_ABBABAABAB_leaf]
  rfl

private theorem v4_q11_ABBABAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 7), (4, 1), (2, 3)] 1 3 [(3, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABAABBA_leaf, v4_q11_ABBABAABBB_leaf]
  rfl

private theorem v4_q11_ABBABAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 7), (4, 3), (2, 1)] 0 3 [(3, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABAABA_node, v4_q11_ABBABAABB_node]
  rfl

private theorem v4_q11_ABBABAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 15), (4, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABAAA_node, v4_q11_ABBABAAB_node]
  rfl

private theorem v4_q11_ABBABABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (3, 7), (3, 1)] 3 [(3, 1), (2, 3), (3, 3), (3, 15)] 3 3 [(3, 1), (2, 3), (3, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_ABBABABAAA_leaf, v4_q11_ABBABABAAB_leaf]
  rfl

private theorem v4_q11_ABBABABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 3), (3, 3), (3, 3)] 1 3 [(3, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABABABA_leaf, v4_q11_ABBABABABB_leaf]
  rfl

private theorem v4_q11_ABBABABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 3), (3, 7), (3, 1)] 0 3 [(3, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABABAA_node, v4_q11_ABBABABAB_node]
  rfl

private theorem v4_q11_ABBABABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 7)] 2 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBABABBAA_leaf, v4_q11_ABBABABBAB_leaf]
  rfl

private theorem v4_q11_ABBABABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABABBBA_leaf, v4_q11_ABBABABBBB_leaf]
  rfl

private theorem v4_q11_ABBABABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABABBA_node, v4_q11_ABBABABBB_node]
  rfl

private theorem v4_q11_ABBABAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABABA_node, v4_q11_ABBABABB_node]
  rfl

private theorem v4_q11_ABBABA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABAA_node, v4_q11_ABBABAB_node]
  rfl

private theorem v4_q11_ABBABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 15), (4, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 31)] 4 3 [(3, 1), (2, 3), (3, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_ABBABBAAAA_leaf, v4_q11_ABBABBAAAB_leaf]
  rfl

private theorem v4_q11_ABBABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 7), (4, 3)] 1 3 [(3, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABBAABA_leaf, v4_q11_ABBABBAABB_leaf]
  rfl

private theorem v4_q11_ABBABBAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 15), (4, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABBAAA_node, v4_q11_ABBABBAAB_node]
  rfl

private theorem v4_q11_ABBABBABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 7)] 2 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABBABBABAA_leaf, v4_q11_ABBABBABAB_leaf]
  rfl

private theorem v4_q11_ABBABBABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3)] 1 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABBABBA_leaf, v4_q11_ABBABBABBB_leaf]
  rfl

private theorem v4_q11_ABBABBAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABBABA_node, v4_q11_ABBABBABB_node]
  rfl

private theorem v4_q11_ABBABBA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABBAA_node, v4_q11_ABBABBAB_node]
  rfl

private theorem v4_q11_ABBABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 15)] 3 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABBABBBAAA_leaf, v4_q11_ABBABBBAAB_leaf]
  rfl

private theorem v4_q11_ABBABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3)] 1 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABBBABA_leaf, v4_q11_ABBABBBABB_leaf]
  rfl

private theorem v4_q11_ABBABBBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABBBAA_node, v4_q11_ABBABBBAB_node]
  rfl

private theorem v4_q11_ABBABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7)] 2 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBABBBBAA_leaf, v4_q11_ABBABBBBAB_leaf]
  rfl

private theorem v4_q11_ABBABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBABBBBBA_leaf, v4_q11_ABBABBBBBB_leaf]
  rfl

private theorem v4_q11_ABBABBBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABBBBA_node, v4_q11_ABBABBBBB_node]
  rfl

private theorem v4_q11_ABBABBB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABBBA_node, v4_q11_ABBABBBB_node]
  rfl

private theorem v4_q11_ABBABB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABBA_node, v4_q11_ABBABBB_node]
  rfl

private theorem v4_q11_ABBAB_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBABA_node, v4_q11_ABBABB_node]
  rfl

private theorem v4_q11_ABBA_node :
    certifyV3Drop9 246 0 27 0 632 3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 3
    [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBAA_node, v4_q11_ABBAB_node]
  rfl

private theorem v4_q11_ABBBAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 63), (6, 1)] 3 [(3, 1), (2, 1), (2, 127)] 6 3 [(3, 1), (2, 1), (2, 63), (7, 1)] rfl]
  rw [v4_q11_ABBBAAAAAA_leaf, v4_q11_ABBBAAAAAB_leaf]
  rfl

private theorem v4_q11_ABBBAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 31), (6, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 31), (6, 3)] 1 3 [(3, 1), (2, 1), (2, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBAAAABA_leaf, v4_q11_ABBBAAAABB_leaf]
  rfl

private theorem v4_q11_ABBBAAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 31), (5, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 63), (6, 1)] 0 3 [(3, 1), (2, 1), (2, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAAAAA_node, v4_q11_ABBBAAAAB_node]
  rfl

private theorem v4_q11_ABBBAAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 15), (5, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 15), (5, 7)] 2 3 [(3, 1), (2, 1), (2, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBAAABAA_leaf, v4_q11_ABBBAAABAB_leaf]
  rfl

private theorem v4_q11_ABBBAAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 15), (5, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBAAABBA_leaf, v4_q11_ABBBAAABBB_leaf]
  rfl

private theorem v4_q11_ABBBAAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 15), (5, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAAABA_node, v4_q11_ABBBAAABB_node]
  rfl

private theorem v4_q11_ABBBAAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 31), (5, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAAAA_node, v4_q11_ABBBAAAB_node]
  rfl

private theorem v4_q11_ABBBAABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (4, 7), (3, 1)] 3 [(3, 1), (2, 1), (2, 7), (4, 15)] 3 3 [(3, 1), (2, 1), (2, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_ABBBAABAAA_leaf, v4_q11_ABBBAABAAB_leaf]
  rfl

private theorem v4_q11_ABBBAABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 7), (4, 3), (3, 3)] 1 3 [(3, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBAABABA_leaf, v4_q11_ABBBAABABB_leaf]
  rfl

private theorem v4_q11_ABBBAABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 7), (4, 7), (3, 1)] 0 3 [(3, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAABAA_node, v4_q11_ABBBAABAB_node]
  rfl

private theorem v4_q11_ABBBAABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 7)] 2 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBAABBAA_leaf, v4_q11_ABBBAABBAB_leaf]
  rfl

private theorem v4_q11_ABBBAABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBAABBBA_leaf, v4_q11_ABBBAABBBB_leaf]
  rfl

private theorem v4_q11_ABBBAABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAABBA_node, v4_q11_ABBBAABBB_node]
  rfl

private theorem v4_q11_ABBBAAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAABA_node, v4_q11_ABBBAABB_node]
  rfl

private theorem v4_q11_ABBBAA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAAA_node, v4_q11_ABBBAAB_node]
  rfl

private theorem v4_q11_ABBBABAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 15), (4, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 31)] 4 3 [(3, 1), (2, 1), (2, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_ABBBABAAAA_leaf, v4_q11_ABBBABAAAB_leaf]
  rfl

private theorem v4_q11_ABBBABAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 7), (4, 3)] 1 3 [(3, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBABAABA_leaf, v4_q11_ABBBABAABB_leaf]
  rfl

private theorem v4_q11_ABBBABAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 15), (4, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBABAAA_node, v4_q11_ABBBABAAB_node]
  rfl

private theorem v4_q11_ABBBABABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 7)] 2 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBABABAA_leaf, v4_q11_ABBBABABAB_leaf]
  rfl

private theorem v4_q11_ABBBABABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBABABBA_leaf, v4_q11_ABBBABABBB_leaf]
  rfl

private theorem v4_q11_ABBBABAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBABABA_node, v4_q11_ABBBABABB_node]
  rfl

private theorem v4_q11_ABBBABA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBABAA_node, v4_q11_ABBBABAB_node]
  rfl

private theorem v4_q11_ABBBABBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 15)] 3 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABBBABBAAA_leaf, v4_q11_ABBBABBAAB_leaf]
  rfl

private theorem v4_q11_ABBBABBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3)] 1 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBABBABA_leaf, v4_q11_ABBBABBABB_leaf]
  rfl

private theorem v4_q11_ABBBABBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBABBAA_node, v4_q11_ABBBABBAB_node]
  rfl

private theorem v4_q11_ABBBABBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7)] 2 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBABBBAA_leaf, v4_q11_ABBBABBBAB_leaf]
  rfl

private theorem v4_q11_ABBBABBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBABBBBA_leaf, v4_q11_ABBBABBBBB_leaf]
  rfl

private theorem v4_q11_ABBBABBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBABBBA_node, v4_q11_ABBBABBBB_node]
  rfl

private theorem v4_q11_ABBBABB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBABBA_node, v4_q11_ABBBABBB_node]
  rfl

private theorem v4_q11_ABBBAB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBABA_node, v4_q11_ABBBABB_node]
  rfl

private theorem v4_q11_ABBBA_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBAA_node, v4_q11_ABBBAB_node]
  rfl

private theorem v4_q11_ABBBBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 31), (5, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 63)] 5 3 [(3, 1), (2, 1), (2, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_ABBBBAAAAA_leaf, v4_q11_ABBBBAAAAB_leaf]
  rfl

private theorem v4_q11_ABBBBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 15), (5, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBAAABA_leaf, v4_q11_ABBBBAAABB_leaf]
  rfl

private theorem v4_q11_ABBBBAAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 31), (5, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBAAAA_node, v4_q11_ABBBBAAAB_node]
  rfl

private theorem v4_q11_ABBBBAABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 7)] 2 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBBAABAA_leaf, v4_q11_ABBBBAABAB_leaf]
  rfl

private theorem v4_q11_ABBBBAABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBAABBA_leaf, v4_q11_ABBBBAABBB_leaf]
  rfl

private theorem v4_q11_ABBBBAAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBAABA_node, v4_q11_ABBBBAABB_node]
  rfl

private theorem v4_q11_ABBBBAA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBAAA_node, v4_q11_ABBBBAAB_node]
  rfl

private theorem v4_q11_ABBBBABAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 15)] 3 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_ABBBBABAAA_leaf, v4_q11_ABBBBABAAB_leaf]
  rfl

private theorem v4_q11_ABBBBABAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBABABA_leaf, v4_q11_ABBBBABABB_leaf]
  rfl

private theorem v4_q11_ABBBBABA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBABAA_node, v4_q11_ABBBBABAB_node]
  rfl

private theorem v4_q11_ABBBBABBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7)] 2 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBBABBAA_leaf, v4_q11_ABBBBABBAB_leaf]
  rfl

private theorem v4_q11_ABBBBABBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBABBBA_leaf, v4_q11_ABBBBABBBB_leaf]
  rfl

private theorem v4_q11_ABBBBABB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBABBA_node, v4_q11_ABBBBABBB_node]
  rfl

private theorem v4_q11_ABBBBAB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBABA_node, v4_q11_ABBBBABB_node]
  rfl

private theorem v4_q11_ABBBBA_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBAA_node, v4_q11_ABBBBAB_node]
  rfl

private theorem v4_q11_ABBBBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 31)] 4 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_ABBBBBAAAA_leaf, v4_q11_ABBBBBAAAB_leaf]
  rfl

private theorem v4_q11_ABBBBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBBAABA_leaf, v4_q11_ABBBBBAABB_leaf]
  rfl

private theorem v4_q11_ABBBBBAA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBBAAA_node, v4_q11_ABBBBBAAB_node]
  rfl

private theorem v4_q11_ABBBBBABA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 7)] 2 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBBBABAA_leaf, v4_q11_ABBBBBABAB_leaf]
  rfl

private theorem v4_q11_ABBBBBABB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBBABBA_leaf, v4_q11_ABBBBBABBB_leaf]
  rfl

private theorem v4_q11_ABBBBBAB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBBABA_node, v4_q11_ABBBBBABB_node]
  rfl

private theorem v4_q11_ABBBBBA_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBBAA_node, v4_q11_ABBBBBAB_node]
  rfl

private theorem v4_q11_ABBBBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 15)] 3 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_ABBBBBBAAA_leaf, v4_q11_ABBBBBBAAB_leaf]
  rfl

private theorem v4_q11_ABBBBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBBBABA_leaf, v4_q11_ABBBBBBABB_leaf]
  rfl

private theorem v4_q11_ABBBBBBA_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBBBAA_node, v4_q11_ABBBBBBAB_node]
  rfl

private theorem v4_q11_ABBBBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_ABBBBBBBAA_leaf, v4_q11_ABBBBBBBAB_leaf]
  rfl

private theorem v4_q11_ABBBBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_ABBBBBBBBA_leaf, v4_q11_ABBBBBBBBB_leaf]
  rfl

private theorem v4_q11_ABBBBBBB_node :
    certifyV3Drop9 242 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBBBBA_node, v4_q11_ABBBBBBBB_node]
  rfl

private theorem v4_q11_ABBBBBB_node :
    certifyV3Drop9 243 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBBBA_node, v4_q11_ABBBBBBB_node]
  rfl

private theorem v4_q11_ABBBBB_node :
    certifyV3Drop9 244 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBBA_node, v4_q11_ABBBBBB_node]
  rfl

private theorem v4_q11_ABBBB_node :
    certifyV3Drop9 245 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBBA_node, v4_q11_ABBBBB_node]
  rfl

private theorem v4_q11_ABBB_node :
    certifyV3Drop9 246 0 27 0 632 3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 3
    [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBBA_node, v4_q11_ABBBB_node]
  rfl

private theorem v4_q11_ABB_node :
    certifyV3Drop9 247 0 27 0 632 3 [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 3
    [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABBA_node, v4_q11_ABBB_node]
  rfl

private theorem v4_q11_AB_node :
    certifyV3Drop9 248 0 27 0 632 3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 247 0 27 0 632 3
    [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_ABA_node, v4_q11_ABB_node]
  rfl

private theorem v4_q11_A_node :
    certifyV3Drop9 249 0 27 0 632 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 248 0 27 0 632 3
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 7 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 3 [(3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_AA_node, v4_q11_AB_node]
  rfl

private theorem v4_q11_BAAAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 511), (9, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 511), (9, 1)] 1 [(2, 1023)] 9 1 [(2, 511), (10, 1)] rfl]
  rw [v4_q11_BAAAAAAAAA_leaf, v4_q11_BAAAAAAAAB_leaf]
  rfl

private theorem v4_q11_BAAAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 255), (9, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 255), (9, 1), (1, 1)] 1 [(2, 255), (9, 3)] 1 1 [(2, 255), (9, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAAAAABA_leaf, v4_q11_BAAAAAAABB_leaf]
  rfl

private theorem v4_q11_BAAAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 255), (8, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 255), (8, 1), (1, 1)] 1 [(2, 511), (9, 1)] 0 1 [(2, 255), (9, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAAAAA_node, v4_q11_BAAAAAAAB_node]
  rfl

private theorem v4_q11_BAAAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 127), (8, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 127), (8, 3), (2, 1)] 1 [(2, 127), (8, 7)] 2 1 [(2, 127), (8, 3), (3, 1)] rfl]
  rw [v4_q11_BAAAAAABAA_leaf, v4_q11_BAAAAAABAB_leaf]
  rfl

private theorem v4_q11_BAAAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 127), (8, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 127), (8, 1), (2, 1), (1, 1)] 1 [(2, 127), (8, 1), (2, 3)] 1 1 [(2, 127), (8, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAAAABBA_leaf, v4_q11_BAAAAAABBB_leaf]
  rfl

private theorem v4_q11_BAAAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 127), (8, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 127), (8, 1), (1, 1), (1, 1)] 1 [(2, 127), (8, 3), (2, 1)] 0 1 [(2, 127), (8, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAAABA_node, v4_q11_BAAAAAABB_node]
  rfl

private theorem v4_q11_BAAAAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 127), (7, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 127), (7, 1), (1, 1), (1, 1)] 1 [(2, 255), (8, 1), (1, 1)] 0 1 [(2, 127), (8, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAAAA_node, v4_q11_BAAAAAAB_node]
  rfl

private theorem v4_q11_BAAAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 63), (7, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 63), (7, 7), (3, 1)] 1 [(2, 63), (7, 15)] 3 1 [(2, 63), (7, 7), (4, 1)] rfl]
  rw [v4_q11_BAAAAABAAA_leaf, v4_q11_BAAAAABAAB_leaf]
  rfl

private theorem v4_q11_BAAAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 63), (7, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 63), (7, 3), (3, 1), (1, 1)] 1 [(2, 63), (7, 3), (3, 3)] 1 1 [(2, 63), (7, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAAABABA_leaf, v4_q11_BAAAAABABB_leaf]
  rfl

private theorem v4_q11_BAAAAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 63), (7, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 63), (7, 3), (2, 1), (1, 1)] 1 [(2, 63), (7, 7), (3, 1)] 0 1 [(2, 63), (7, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAABAA_node, v4_q11_BAAAAABAB_node]
  rfl

private theorem v4_q11_BAAAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 63), (7, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 63), (7, 1), (2, 3), (2, 1)] 1 [(2, 63), (7, 1), (2, 7)] 2 1 [(2, 63), (7, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAAAAABBAA_leaf, v4_q11_BAAAAABBAB_leaf]
  rfl

private theorem v4_q11_BAAAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 63), (7, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 63), (7, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 63), (7, 1), (2, 1), (2, 3)] 1 1 [(2, 63), (7, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAAABBBA_leaf, v4_q11_BAAAAABBBB_leaf]
  rfl

private theorem v4_q11_BAAAAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 63), (7, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 63), (7, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 63), (7, 1), (2, 3), (2, 1)] 0 1 [(2, 63), (7, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAABBA_node, v4_q11_BAAAAABBB_node]
  rfl

private theorem v4_q11_BAAAAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 63), (7, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 63), (7, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 63), (7, 3), (2, 1), (1, 1)] 0 1 [(2, 63), (7, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAABA_node, v4_q11_BAAAAABB_node]
  rfl

private theorem v4_q11_BAAAAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 63), (6, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 63), (6, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 127), (7, 1), (1, 1), (1, 1)] 0 1 [(2, 63), (7, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAAA_node, v4_q11_BAAAAAB_node]
  rfl

private theorem v4_q11_BAAAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 15), (4, 1)] 1 [(2, 31), (6, 31)] 4 1 [(2, 31), (6, 15), (5, 1)] rfl]
  rw [v4_q11_BAAAABAAAA_leaf, v4_q11_BAAAABAAAB_leaf]
  rfl

private theorem v4_q11_BAAAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 7), (4, 1), (1, 1)] 1 [(2, 31), (6, 7), (4, 3)] 1 1 [(2, 31), (6, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAABAABA_leaf, v4_q11_BAAAABAABB_leaf]
  rfl

private theorem v4_q11_BAAAABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 31), (6, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 31), (6, 7), (3, 1), (1, 1)] 1 [(2, 31), (6, 15), (4, 1)] 0 1 [(2, 31), (6, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAABAAA_node, v4_q11_BAAAABAAB_node]
  rfl

private theorem v4_q11_BAAAABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 3), (3, 3), (2, 1)] 1 [(2, 31), (6, 3), (3, 7)] 2 1 [(2, 31), (6, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BAAAABABAA_leaf, v4_q11_BAAAABABAB_leaf]
  rfl

private theorem v4_q11_BAAAABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 31), (6, 3), (3, 1), (2, 3)] 1 1 [(2, 31), (6, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAABABBA_leaf, v4_q11_BAAAABABBB_leaf]
  rfl

private theorem v4_q11_BAAAABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 31), (6, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 31), (6, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 31), (6, 3), (3, 3), (2, 1)] 0 1 [(2, 31), (6, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAABABA_node, v4_q11_BAAAABABB_node]
  rfl

private theorem v4_q11_BAAAABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 31), (6, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 31), (6, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 31), (6, 7), (3, 1), (1, 1)] 0 1 [(2, 31), (6, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAABAA_node, v4_q11_BAAAABAB_node]
  rfl

private theorem v4_q11_BAAAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 1), (2, 7), (3, 1)] 1 [(2, 31), (6, 1), (2, 15)] 3 1 [(2, 31), (6, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BAAAABBAAA_leaf, v4_q11_BAAAABBAAB_leaf]
  rfl

private theorem v4_q11_BAAAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 31), (6, 1), (2, 3), (3, 3)] 1 1 [(2, 31), (6, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAABBABA_leaf, v4_q11_BAAAABBABB_leaf]
  rfl

private theorem v4_q11_BAAAABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 31), (6, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 31), (6, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 31), (6, 1), (2, 7), (3, 1)] 0 1 [(2, 31), (6, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAABBAA_node, v4_q11_BAAAABBAB_node]
  rfl

private theorem v4_q11_BAAAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 31), (6, 1), (2, 1), (2, 7)] 2 1 [(2, 31), (6, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAAAABBBAA_leaf, v4_q11_BAAAABBBAB_leaf]
  rfl

private theorem v4_q11_BAAAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 31), (6, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 31), (6, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 31), (6, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 31), (6, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAAABBBBA_leaf, v4_q11_BAAAABBBBB_leaf]
  rfl

private theorem v4_q11_BAAAABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 31), (6, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 31), (6, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 31), (6, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 31), (6, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAABBBA_node, v4_q11_BAAAABBBB_node]
  rfl

private theorem v4_q11_BAAAABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 31), (6, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 31), (6, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 31), (6, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 31), (6, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAABBA_node, v4_q11_BAAAABBB_node]
  rfl

private theorem v4_q11_BAAAAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 31), (6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 31), (6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 31), (6, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 31), (6, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAABA_node, v4_q11_BAAAABB_node]
  rfl

private theorem v4_q11_BAAAA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 31), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 31), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 63), (6, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 31), (6, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAAA_node, v4_q11_BAAAAB_node]
  rfl

private theorem v4_q11_BAAABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 31), (5, 1)] 1 [(2, 15), (5, 63)] 5 1 [(2, 15), (5, 31), (6, 1)] rfl]
  rw [v4_q11_BAAABAAAAA_leaf, v4_q11_BAAABAAAAB_leaf]
  rfl

private theorem v4_q11_BAAABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 15), (5, 1), (1, 1)] 1 [(2, 15), (5, 15), (5, 3)] 1 1 [(2, 15), (5, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABAAABA_leaf, v4_q11_BAAABAAABB_leaf]
  rfl

private theorem v4_q11_BAAABAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 15), (4, 1), (1, 1)] 1 [(2, 15), (5, 31), (5, 1)] 0 1 [(2, 15), (5, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABAAAA_node, v4_q11_BAAABAAAB_node]
  rfl

private theorem v4_q11_BAAABAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 7), (4, 3), (2, 1)] 1 [(2, 15), (5, 7), (4, 7)] 2 1 [(2, 15), (5, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BAAABAABAA_leaf, v4_q11_BAAABAABAB_leaf]
  rfl

private theorem v4_q11_BAAABAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 15), (5, 7), (4, 1), (2, 3)] 1 1 [(2, 15), (5, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABAABBA_leaf, v4_q11_BAAABAABBB_leaf]
  rfl

private theorem v4_q11_BAAABAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 7), (4, 3), (2, 1)] 0 1 [(2, 15), (5, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABAABA_node, v4_q11_BAAABAABB_node]
  rfl

private theorem v4_q11_BAAABAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 15), (5, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 15), (5, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 15), (4, 1), (1, 1)] 0 1 [(2, 15), (5, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABAAA_node, v4_q11_BAAABAAB_node]
  rfl

private theorem v4_q11_BAAABABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 3), (3, 7), (3, 1)] 1 [(2, 15), (5, 3), (3, 15)] 3 1 [(2, 15), (5, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BAAABABAAA_leaf, v4_q11_BAAABABAAB_leaf]
  rfl

private theorem v4_q11_BAAABABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 15), (5, 3), (3, 3), (3, 3)] 1 1 [(2, 15), (5, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABABABA_leaf, v4_q11_BAAABABABB_leaf]
  rfl

private theorem v4_q11_BAAABABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 15), (5, 3), (3, 7), (3, 1)] 0 1 [(2, 15), (5, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABABAA_node, v4_q11_BAAABABAB_node]
  rfl

private theorem v4_q11_BAAABABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 15), (5, 3), (3, 1), (2, 7)] 2 1 [(2, 15), (5, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAAABABBAA_leaf, v4_q11_BAAABABBAB_leaf]
  rfl

private theorem v4_q11_BAAABABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 15), (5, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 15), (5, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABABBBA_leaf, v4_q11_BAAABABBBB_leaf]
  rfl

private theorem v4_q11_BAAABABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 15), (5, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABABBA_node, v4_q11_BAAABABBB_node]
  rfl

private theorem v4_q11_BAAABAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 15), (5, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 15), (5, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 15), (5, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABABA_node, v4_q11_BAAABABB_node]
  rfl

private theorem v4_q11_BAAABA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 15), (5, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 15), (5, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 15), (5, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABAA_node, v4_q11_BAAABAB_node]
  rfl

private theorem v4_q11_BAAABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 15), (4, 1)] 1 [(2, 15), (5, 1), (2, 31)] 4 1 [(2, 15), (5, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BAAABBAAAA_leaf, v4_q11_BAAABBAAAB_leaf]
  rfl

private theorem v4_q11_BAAABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 7), (4, 3)] 1 1 [(2, 15), (5, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABBAABA_leaf, v4_q11_BAAABBAABB_leaf]
  rfl

private theorem v4_q11_BAAABBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 15), (4, 1)] 0 1 [(2, 15), (5, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABBAAA_node, v4_q11_BAAABBAAB_node]
  rfl

private theorem v4_q11_BAAABBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 15), (5, 1), (2, 3), (3, 7)] 2 1 [(2, 15), (5, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BAAABBABAA_leaf, v4_q11_BAAABBABAB_leaf]
  rfl

private theorem v4_q11_BAAABBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 15), (5, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABBABBA_leaf, v4_q11_BAAABBABBB_leaf]
  rfl

private theorem v4_q11_BAAABBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 15), (5, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABBABA_node, v4_q11_BAAABBABB_node]
  rfl

private theorem v4_q11_BAAABBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 15), (5, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 15), (5, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 15), (5, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABBAA_node, v4_q11_BAAABBAB_node]
  rfl

private theorem v4_q11_BAAABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 15), (5, 1), (2, 1), (2, 15)] 3 1 [(2, 15), (5, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BAAABBBAAA_leaf, v4_q11_BAAABBBAAB_leaf]
  rfl

private theorem v4_q11_BAAABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 15), (5, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABBBABA_leaf, v4_q11_BAAABBBABB_leaf]
  rfl

private theorem v4_q11_BAAABBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 15), (5, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABBBAA_node, v4_q11_BAAABBBAB_node]
  rfl

private theorem v4_q11_BAAABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAAABBBBAA_leaf, v4_q11_BAAABBBBAB_leaf]
  rfl

private theorem v4_q11_BAAABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAAABBBBBA_leaf, v4_q11_BAAABBBBBB_leaf]
  rfl

private theorem v4_q11_BAAABBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABBBBA_node, v4_q11_BAAABBBBB_node]
  rfl

private theorem v4_q11_BAAABBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABBBA_node, v4_q11_BAAABBBB_node]
  rfl

private theorem v4_q11_BAAABB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABBA_node, v4_q11_BAAABBB_node]
  rfl

private theorem v4_q11_BAAAB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 15), (5, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAABA_node, v4_q11_BAAABB_node]
  rfl

private theorem v4_q11_BAAA_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 31), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAAA_node, v4_q11_BAAAB_node]
  rfl

private theorem v4_q11_BAABAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 63), (6, 1)] 1 [(2, 7), (4, 127)] 6 1 [(2, 7), (4, 63), (7, 1)] rfl]
  rw [v4_q11_BAABAAAAAA_leaf, v4_q11_BAABAAAAAB_leaf]
  rfl

private theorem v4_q11_BAABAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 31), (6, 1), (1, 1)] 1 [(2, 7), (4, 31), (6, 3)] 1 1 [(2, 7), (4, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_BAABAAAABA_leaf, v4_q11_BAABAAAABB_leaf]
  rfl

private theorem v4_q11_BAABAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 31), (5, 1), (1, 1)] 1 [(2, 7), (4, 63), (6, 1)] 0 1 [(2, 7), (4, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAAAAA_node, v4_q11_BAABAAAAB_node]
  rfl

private theorem v4_q11_BAABAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 15), (5, 3), (2, 1)] 1 [(2, 7), (4, 15), (5, 7)] 2 1 [(2, 7), (4, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_BAABAAABAA_leaf, v4_q11_BAABAAABAB_leaf]
  rfl

private theorem v4_q11_BAABAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 15), (5, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 15), (5, 1), (2, 3)] 1 1 [(2, 7), (4, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABAAABBA_leaf, v4_q11_BAABAAABBB_leaf]
  rfl

private theorem v4_q11_BAABAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 15), (5, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 15), (5, 3), (2, 1)] 0 1 [(2, 7), (4, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAAABA_node, v4_q11_BAABAAABB_node]
  rfl

private theorem v4_q11_BAABAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 15), (4, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 31), (5, 1), (1, 1)] 0 1 [(2, 7), (4, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAAAA_node, v4_q11_BAABAAAB_node]
  rfl

private theorem v4_q11_BAABAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 7), (4, 7), (3, 1)] 1 [(2, 7), (4, 7), (4, 15)] 3 1 [(2, 7), (4, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_BAABAABAAA_leaf, v4_q11_BAABAABAAB_leaf]
  rfl

private theorem v4_q11_BAABAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 7), (4, 3), (3, 1), (1, 1)] 1 [(2, 7), (4, 7), (4, 3), (3, 3)] 1 1 [(2, 7), (4, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAABAABABA_leaf, v4_q11_BAABAABABB_leaf]
  rfl

private theorem v4_q11_BAABAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 7), (4, 3), (2, 1), (1, 1)] 1 [(2, 7), (4, 7), (4, 7), (3, 1)] 0 1 [(2, 7), (4, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAABAA_node, v4_q11_BAABAABAB_node]
  rfl

private theorem v4_q11_BAABAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 7), (4, 1), (2, 3), (2, 1)] 1 [(2, 7), (4, 7), (4, 1), (2, 7)] 2 1 [(2, 7), (4, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAABAABBAA_leaf, v4_q11_BAABAABBAB_leaf]
  rfl

private theorem v4_q11_BAABAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 7), (4, 1), (2, 1), (2, 3)] 1 1 [(2, 7), (4, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABAABBBA_leaf, v4_q11_BAABAABBBB_leaf]
  rfl

private theorem v4_q11_BAABAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 7), (4, 1), (2, 3), (2, 1)] 0 1 [(2, 7), (4, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAABBA_node, v4_q11_BAABAABBB_node]
  rfl

private theorem v4_q11_BAABAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 7), (4, 3), (2, 1), (1, 1)] 0 1 [(2, 7), (4, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAABA_node, v4_q11_BAABAABB_node]
  rfl

private theorem v4_q11_BAABAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 7), (4, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 7), (4, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 15), (4, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAAA_node, v4_q11_BAABAAB_node]
  rfl

private theorem v4_q11_BAABABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 15), (4, 1)] 1 [(2, 7), (4, 3), (3, 31)] 4 1 [(2, 7), (4, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_BAABABAAAA_leaf, v4_q11_BAABABAAAB_leaf]
  rfl

private theorem v4_q11_BAABABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 7), (4, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 7), (4, 3)] 1 1 [(2, 7), (4, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BAABABAABA_leaf, v4_q11_BAABABAABB_leaf]
  rfl

private theorem v4_q11_BAABABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 3), (3, 7), (3, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 15), (4, 1)] 0 1 [(2, 7), (4, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BAABABAAA_node, v4_q11_BAABABAAB_node]
  rfl

private theorem v4_q11_BAABABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 3), (3, 3), (2, 1)] 1 [(2, 7), (4, 3), (3, 3), (3, 7)] 2 1 [(2, 7), (4, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BAABABABAA_leaf, v4_q11_BAABABABAB_leaf]
  rfl

private theorem v4_q11_BAABABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 3), (3, 1), (2, 3)] 1 1 [(2, 7), (4, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABABABBA_leaf, v4_q11_BAABABABBB_leaf]
  rfl

private theorem v4_q11_BAABABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 3), (3, 3), (2, 1)] 0 1 [(2, 7), (4, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABABABA_node, v4_q11_BAABABABB_node]
  rfl

private theorem v4_q11_BAABABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 7), (3, 1), (1, 1)] 0 1 [(2, 7), (4, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABABAA_node, v4_q11_BAABABAB_node]
  rfl

private theorem v4_q11_BAABABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (2, 7), (3, 1)] 1 [(2, 7), (4, 3), (3, 1), (2, 15)] 3 1 [(2, 7), (4, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BAABABBAAA_leaf, v4_q11_BAABABBAAB_leaf]
  rfl

private theorem v4_q11_BAABABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 1), (2, 3), (3, 3)] 1 1 [(2, 7), (4, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAABABBABA_leaf, v4_q11_BAABABBABB_leaf]
  rfl

private theorem v4_q11_BAABABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 1), (2, 7), (3, 1)] 0 1 [(2, 7), (4, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAABABBAA_node, v4_q11_BAABABBAB_node]
  rfl

private theorem v4_q11_BAABABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 7)] 2 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAABABBBAA_leaf, v4_q11_BAABABBBAB_leaf]
  rfl

private theorem v4_q11_BAABABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABABBBBA_leaf, v4_q11_BAABABBBBB_leaf]
  rfl

private theorem v4_q11_BAABABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABABBBA_node, v4_q11_BAABABBBB_node]
  rfl

private theorem v4_q11_BAABABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABABBA_node, v4_q11_BAABABBB_node]
  rfl

private theorem v4_q11_BAABAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABABA_node, v4_q11_BAABABB_node]
  rfl

private theorem v4_q11_BAABA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABAA_node, v4_q11_BAABAB_node]
  rfl

private theorem v4_q11_BAABBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 31), (5, 1)] 1 [(2, 7), (4, 1), (2, 63)] 5 1 [(2, 7), (4, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_BAABBAAAAA_leaf, v4_q11_BAABBAAAAB_leaf]
  rfl

private theorem v4_q11_BAABBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 15), (5, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 15), (5, 3)] 1 1 [(2, 7), (4, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBAAABA_leaf, v4_q11_BAABBAAABB_leaf]
  rfl

private theorem v4_q11_BAABBAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 15), (4, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 31), (5, 1)] 0 1 [(2, 7), (4, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBAAAA_node, v4_q11_BAABBAAAB_node]
  rfl

private theorem v4_q11_BAABBAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 7), (4, 3), (2, 1)] 1 [(2, 7), (4, 1), (2, 7), (4, 7)] 2 1 [(2, 7), (4, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BAABBAABAA_leaf, v4_q11_BAABBAABAB_leaf]
  rfl

private theorem v4_q11_BAABBAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 7), (4, 1), (2, 3)] 1 1 [(2, 7), (4, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBAABBA_leaf, v4_q11_BAABBAABBB_leaf]
  rfl

private theorem v4_q11_BAABBAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 7), (4, 3), (2, 1)] 0 1 [(2, 7), (4, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBAABA_node, v4_q11_BAABBAABB_node]
  rfl

private theorem v4_q11_BAABBAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 15), (4, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBAAA_node, v4_q11_BAABBAAB_node]
  rfl

private theorem v4_q11_BAABBABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (3, 7), (3, 1)] 1 [(2, 7), (4, 1), (2, 3), (3, 15)] 3 1 [(2, 7), (4, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BAABBABAAA_leaf, v4_q11_BAABBABAAB_leaf]
  rfl

private theorem v4_q11_BAABBABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 3), (3, 3), (3, 3)] 1 1 [(2, 7), (4, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBABABA_leaf, v4_q11_BAABBABABB_leaf]
  rfl

private theorem v4_q11_BAABBABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 3), (3, 7), (3, 1)] 0 1 [(2, 7), (4, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBABAA_node, v4_q11_BAABBABAB_node]
  rfl

private theorem v4_q11_BAABBABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 7)] 2 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAABBABBAA_leaf, v4_q11_BAABBABBAB_leaf]
  rfl

private theorem v4_q11_BAABBABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBABBBA_leaf, v4_q11_BAABBABBBB_leaf]
  rfl

private theorem v4_q11_BAABBABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBABBA_node, v4_q11_BAABBABBB_node]
  rfl

private theorem v4_q11_BAABBAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBABA_node, v4_q11_BAABBABB_node]
  rfl

private theorem v4_q11_BAABBA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBAA_node, v4_q11_BAABBAB_node]
  rfl

private theorem v4_q11_BAABBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 15), (4, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 31)] 4 1 [(2, 7), (4, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BAABBBAAAA_leaf, v4_q11_BAABBBAAAB_leaf]
  rfl

private theorem v4_q11_BAABBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 7), (4, 3)] 1 1 [(2, 7), (4, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBBAABA_leaf, v4_q11_BAABBBAABB_leaf]
  rfl

private theorem v4_q11_BAABBBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 15), (4, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBBAAA_node, v4_q11_BAABBBAAB_node]
  rfl

private theorem v4_q11_BAABBBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 7)] 2 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BAABBBABAA_leaf, v4_q11_BAABBBABAB_leaf]
  rfl

private theorem v4_q11_BAABBBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBBABBA_leaf, v4_q11_BAABBBABBB_leaf]
  rfl

private theorem v4_q11_BAABBBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBBABA_node, v4_q11_BAABBBABB_node]
  rfl

private theorem v4_q11_BAABBBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBBAA_node, v4_q11_BAABBBAB_node]
  rfl

private theorem v4_q11_BAABBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 15)] 3 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BAABBBBAAA_leaf, v4_q11_BAABBBBAAB_leaf]
  rfl

private theorem v4_q11_BAABBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBBBABA_leaf, v4_q11_BAABBBBABB_leaf]
  rfl

private theorem v4_q11_BAABBBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBBBAA_node, v4_q11_BAABBBBAB_node]
  rfl

private theorem v4_q11_BAABBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BAABBBBBAA_leaf, v4_q11_BAABBBBBAB_leaf]
  rfl

private theorem v4_q11_BAABBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BAABBBBBBA_leaf, v4_q11_BAABBBBBBB_leaf]
  rfl

private theorem v4_q11_BAABBBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBBBBA_node, v4_q11_BAABBBBBB_node]
  rfl

private theorem v4_q11_BAABBBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBBBA_node, v4_q11_BAABBBBB_node]
  rfl

private theorem v4_q11_BAABBB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBBA_node, v4_q11_BAABBBB_node]
  rfl

private theorem v4_q11_BAABB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABBA_node, v4_q11_BAABBB_node]
  rfl

private theorem v4_q11_BAAB_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAABA_node, v4_q11_BAABB_node]
  rfl

private theorem v4_q11_BAA_node :
    certifyV3Drop9 247 0 27 0 632 1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 1
    [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAAA_node, v4_q11_BAAB_node]
  rfl

private theorem v4_q11_BABAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 127), (7, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 127), (7, 1)] 1 [(2, 3), (3, 255)] 7 1 [(2, 3), (3, 127), (8, 1)] rfl]
  rw [v4_q11_BABAAAAAAA_leaf, v4_q11_BABAAAAAAB_leaf]
  rfl

private theorem v4_q11_BABAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 63), (7, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 63), (7, 1), (1, 1)] 1 [(2, 3), (3, 63), (7, 3)] 1 1 [(2, 3), (3, 63), (7, 1), (2, 1)] rfl]
  rw [v4_q11_BABAAAAABA_leaf, v4_q11_BABAAAAABB_leaf]
  rfl

private theorem v4_q11_BABAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 63), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 63), (6, 1), (1, 1)] 1 [(2, 3), (3, 127), (7, 1)] 0 1 [(2, 3), (3, 63), (7, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAAAAA_node, v4_q11_BABAAAAAB_node]
  rfl

private theorem v4_q11_BABAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 31), (6, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 31), (6, 3), (2, 1)] 1 [(2, 3), (3, 31), (6, 7)] 2 1 [(2, 3), (3, 31), (6, 3), (3, 1)] rfl]
  rw [v4_q11_BABAAAABAA_leaf, v4_q11_BABAAAABAB_leaf]
  rfl

private theorem v4_q11_BABAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 31), (6, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 31), (6, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 31), (6, 1), (2, 3)] 1 1 [(2, 3), (3, 31), (6, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABAAAABBA_leaf, v4_q11_BABAAAABBB_leaf]
  rfl

private theorem v4_q11_BABAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 31), (6, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 31), (6, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 31), (6, 3), (2, 1)] 0 1 [(2, 3), (3, 31), (6, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAAABA_node, v4_q11_BABAAAABB_node]
  rfl

private theorem v4_q11_BABAAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 31), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 31), (5, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 63), (6, 1), (1, 1)] 0 1 [(2, 3), (3, 31), (6, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAAAA_node, v4_q11_BABAAAAB_node]
  rfl

private theorem v4_q11_BABAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 15), (5, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 15), (5, 7), (3, 1)] 1 [(2, 3), (3, 15), (5, 15)] 3 1 [(2, 3), (3, 15), (5, 7), (4, 1)] rfl]
  rw [v4_q11_BABAAABAAA_leaf, v4_q11_BABAAABAAB_leaf]
  rfl

private theorem v4_q11_BABAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 15), (5, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 15), (5, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 15), (5, 3), (3, 3)] 1 1 [(2, 3), (3, 15), (5, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABAAABABA_leaf, v4_q11_BABAAABABB_leaf]
  rfl

private theorem v4_q11_BABAAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 15), (5, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 15), (5, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 15), (5, 7), (3, 1)] 0 1 [(2, 3), (3, 15), (5, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAABAA_node, v4_q11_BABAAABAB_node]
  rfl

private theorem v4_q11_BABAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 15), (5, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 15), (5, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 15), (5, 1), (2, 7)] 2 1 [(2, 3), (3, 15), (5, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABAAABBAA_leaf, v4_q11_BABAAABBAB_leaf]
  rfl

private theorem v4_q11_BABAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 15), (5, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 15), (5, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 15), (5, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 15), (5, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABAAABBBA_leaf, v4_q11_BABAAABBBB_leaf]
  rfl

private theorem v4_q11_BABAAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 15), (5, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 15), (5, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 15), (5, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 15), (5, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAABBA_node, v4_q11_BABAAABBB_node]
  rfl

private theorem v4_q11_BABAAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 15), (5, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 15), (5, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 15), (5, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 15), (5, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAABA_node, v4_q11_BABAAABB_node]
  rfl

private theorem v4_q11_BABAAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 15), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 31), (5, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 15), (5, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAAA_node, v4_q11_BABAAAB_node]
  rfl

private theorem v4_q11_BABAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 15), (4, 1)] 1 [(2, 3), (3, 7), (4, 31)] 4 1 [(2, 3), (3, 7), (4, 15), (5, 1)] rfl]
  rw [v4_q11_BABAABAAAA_leaf, v4_q11_BABAABAAAB_leaf]
  rfl

private theorem v4_q11_BABAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 7), (4, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 7), (4, 3)] 1 1 [(2, 3), (3, 7), (4, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BABAABAABA_leaf, v4_q11_BABAABAABB_leaf]
  rfl

private theorem v4_q11_BABAABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 7), (4, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 7), (4, 7), (3, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 15), (4, 1)] 0 1 [(2, 3), (3, 7), (4, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BABAABAAA_node, v4_q11_BABAABAAB_node]
  rfl

private theorem v4_q11_BABAABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 3), (3, 3), (2, 1)] 1 [(2, 3), (3, 7), (4, 3), (3, 7)] 2 1 [(2, 3), (3, 7), (4, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BABAABABAA_leaf, v4_q11_BABAABABAB_leaf]
  rfl

private theorem v4_q11_BABAABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 3), (3, 1), (2, 3)] 1 1 [(2, 3), (3, 7), (4, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABAABABBA_leaf, v4_q11_BABAABABBB_leaf]
  rfl

private theorem v4_q11_BABAABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 7), (4, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 7), (4, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 3), (3, 3), (2, 1)] 0 1 [(2, 3), (3, 7), (4, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABAABABA_node, v4_q11_BABAABABB_node]
  rfl

private theorem v4_q11_BABAABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 7), (4, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 7), (3, 1), (1, 1)] 0 1 [(2, 3), (3, 7), (4, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAABAA_node, v4_q11_BABAABAB_node]
  rfl

private theorem v4_q11_BABAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (2, 7), (3, 1)] 1 [(2, 3), (3, 7), (4, 1), (2, 15)] 3 1 [(2, 3), (3, 7), (4, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BABAABBAAA_leaf, v4_q11_BABAABBAAB_leaf]
  rfl

private theorem v4_q11_BABAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 1), (2, 3), (3, 3)] 1 1 [(2, 3), (3, 7), (4, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABAABBABA_leaf, v4_q11_BABAABBABB_leaf]
  rfl

private theorem v4_q11_BABAABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 1), (2, 7), (3, 1)] 0 1 [(2, 3), (3, 7), (4, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABAABBAA_node, v4_q11_BABAABBAB_node]
  rfl

private theorem v4_q11_BABAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 7)] 2 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABAABBBAA_leaf, v4_q11_BABAABBBAB_leaf]
  rfl

private theorem v4_q11_BABAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABAABBBBA_leaf, v4_q11_BABAABBBBB_leaf]
  rfl

private theorem v4_q11_BABAABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABAABBBA_node, v4_q11_BABAABBBB_node]
  rfl

private theorem v4_q11_BABAABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAABBA_node, v4_q11_BABAABBB_node]
  rfl

private theorem v4_q11_BABAAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAABA_node, v4_q11_BABAABB_node]
  rfl

private theorem v4_q11_BABAA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAAA_node, v4_q11_BABAAB_node]
  rfl

private theorem v4_q11_BABABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 31), (5, 1)] 1 [(2, 3), (3, 3), (3, 63)] 5 1 [(2, 3), (3, 3), (3, 31), (6, 1)] rfl]
  rw [v4_q11_BABABAAAAA_leaf, v4_q11_BABABAAAAB_leaf]
  rfl

private theorem v4_q11_BABABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 15), (5, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 15), (5, 3)] 1 1 [(2, 3), (3, 3), (3, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BABABAAABA_leaf, v4_q11_BABABAAABB_leaf]
  rfl

private theorem v4_q11_BABABAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 15), (4, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 31), (5, 1)] 0 1 [(2, 3), (3, 3), (3, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BABABAAAA_node, v4_q11_BABABAAAB_node]
  rfl

private theorem v4_q11_BABABAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 7), (4, 3), (2, 1)] 1 [(2, 3), (3, 3), (3, 7), (4, 7)] 2 1 [(2, 3), (3, 3), (3, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BABABAABAA_leaf, v4_q11_BABABAABAB_leaf]
  rfl

private theorem v4_q11_BABABAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 7), (4, 1), (2, 3)] 1 1 [(2, 3), (3, 3), (3, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABABAABBA_leaf, v4_q11_BABABAABBB_leaf]
  rfl

private theorem v4_q11_BABABAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 7), (4, 3), (2, 1)] 0 1 [(2, 3), (3, 3), (3, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABABAABA_node, v4_q11_BABABAABB_node]
  rfl

private theorem v4_q11_BABABAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 3), (3, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 15), (4, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABABAAA_node, v4_q11_BABABAAB_node]
  rfl

private theorem v4_q11_BABABABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (3, 7), (3, 1)] 1 [(2, 3), (3, 3), (3, 3), (3, 15)] 3 1 [(2, 3), (3, 3), (3, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BABABABAAA_leaf, v4_q11_BABABABAAB_leaf]
  rfl

private theorem v4_q11_BABABABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 3), (3, 3), (3, 3)] 1 1 [(2, 3), (3, 3), (3, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABABABABA_leaf, v4_q11_BABABABABB_leaf]
  rfl

private theorem v4_q11_BABABABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 3), (3, 7), (3, 1)] 0 1 [(2, 3), (3, 3), (3, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABABABAA_node, v4_q11_BABABABAB_node]
  rfl

private theorem v4_q11_BABABABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 7)] 2 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABABABBAA_leaf, v4_q11_BABABABBAB_leaf]
  rfl

private theorem v4_q11_BABABABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABABABBBA_leaf, v4_q11_BABABABBBB_leaf]
  rfl

private theorem v4_q11_BABABABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABABABBA_node, v4_q11_BABABABBB_node]
  rfl

private theorem v4_q11_BABABAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABABABA_node, v4_q11_BABABABB_node]
  rfl

private theorem v4_q11_BABABA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABABAA_node, v4_q11_BABABAB_node]
  rfl

private theorem v4_q11_BABABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 15), (4, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 31)] 4 1 [(2, 3), (3, 3), (3, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BABABBAAAA_leaf, v4_q11_BABABBAAAB_leaf]
  rfl

private theorem v4_q11_BABABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 7), (4, 3)] 1 1 [(2, 3), (3, 3), (3, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BABABBAABA_leaf, v4_q11_BABABBAABB_leaf]
  rfl

private theorem v4_q11_BABABBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 15), (4, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BABABBAAA_node, v4_q11_BABABBAAB_node]
  rfl

private theorem v4_q11_BABABBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 7)] 2 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BABABBABAA_leaf, v4_q11_BABABBABAB_leaf]
  rfl

private theorem v4_q11_BABABBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABABBABBA_leaf, v4_q11_BABABBABBB_leaf]
  rfl

private theorem v4_q11_BABABBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABABBABA_node, v4_q11_BABABBABB_node]
  rfl

private theorem v4_q11_BABABBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABABBAA_node, v4_q11_BABABBAB_node]
  rfl

private theorem v4_q11_BABABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 15)] 3 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BABABBBAAA_leaf, v4_q11_BABABBBAAB_leaf]
  rfl

private theorem v4_q11_BABABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABABBBABA_leaf, v4_q11_BABABBBABB_leaf]
  rfl

private theorem v4_q11_BABABBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABABBBAA_node, v4_q11_BABABBBAB_node]
  rfl

private theorem v4_q11_BABABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABABBBBAA_leaf, v4_q11_BABABBBBAB_leaf]
  rfl

private theorem v4_q11_BABABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABABBBBBA_leaf, v4_q11_BABABBBBBB_leaf]
  rfl

private theorem v4_q11_BABABBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABABBBBA_node, v4_q11_BABABBBBB_node]
  rfl

private theorem v4_q11_BABABBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABABBBA_node, v4_q11_BABABBBB_node]
  rfl

private theorem v4_q11_BABABB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABABBA_node, v4_q11_BABABBB_node]
  rfl

private theorem v4_q11_BABAB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABABA_node, v4_q11_BABABB_node]
  rfl

private theorem v4_q11_BABA_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABAA_node, v4_q11_BABAB_node]
  rfl

private theorem v4_q11_BABBAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 63), (6, 1)] 1 [(2, 3), (3, 1), (2, 127)] 6 1 [(2, 3), (3, 1), (2, 63), (7, 1)] rfl]
  rw [v4_q11_BABBAAAAAA_leaf, v4_q11_BABBAAAAAB_leaf]
  rfl

private theorem v4_q11_BABBAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 31), (6, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 31), (6, 3)] 1 1 [(2, 3), (3, 1), (2, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_BABBAAAABA_leaf, v4_q11_BABBAAAABB_leaf]
  rfl

private theorem v4_q11_BABBAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 31), (5, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 63), (6, 1)] 0 1 [(2, 3), (3, 1), (2, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAAAAA_node, v4_q11_BABBAAAAB_node]
  rfl

private theorem v4_q11_BABBAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 15), (5, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 15), (5, 7)] 2 1 [(2, 3), (3, 1), (2, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_BABBAAABAA_leaf, v4_q11_BABBAAABAB_leaf]
  rfl

private theorem v4_q11_BABBAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 15), (5, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 15), (5, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBAAABBA_leaf, v4_q11_BABBAAABBB_leaf]
  rfl

private theorem v4_q11_BABBAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 15), (5, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 15), (5, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAAABA_node, v4_q11_BABBAAABB_node]
  rfl

private theorem v4_q11_BABBAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 31), (5, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAAAA_node, v4_q11_BABBAAAB_node]
  rfl

private theorem v4_q11_BABBAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (4, 7), (3, 1)] 1 [(2, 3), (3, 1), (2, 7), (4, 15)] 3 1 [(2, 3), (3, 1), (2, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_BABBAABAAA_leaf, v4_q11_BABBAABAAB_leaf]
  rfl

private theorem v4_q11_BABBAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (4, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 7), (4, 3), (3, 3)] 1 1 [(2, 3), (3, 1), (2, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABBAABABA_leaf, v4_q11_BABBAABABB_leaf]
  rfl

private theorem v4_q11_BABBAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 7), (4, 7), (3, 1)] 0 1 [(2, 3), (3, 1), (2, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAABAA_node, v4_q11_BABBAABAB_node]
  rfl

private theorem v4_q11_BABBAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 7)] 2 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABBAABBAA_leaf, v4_q11_BABBAABBAB_leaf]
  rfl

private theorem v4_q11_BABBAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBAABBBA_leaf, v4_q11_BABBAABBBB_leaf]
  rfl

private theorem v4_q11_BABBAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAABBA_node, v4_q11_BABBAABBB_node]
  rfl

private theorem v4_q11_BABBAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAABA_node, v4_q11_BABBAABB_node]
  rfl

private theorem v4_q11_BABBAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAAA_node, v4_q11_BABBAAB_node]
  rfl

private theorem v4_q11_BABBABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 15), (4, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 31)] 4 1 [(2, 3), (3, 1), (2, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_BABBABAAAA_leaf, v4_q11_BABBABAAAB_leaf]
  rfl

private theorem v4_q11_BABBABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 7), (4, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 7), (4, 3)] 1 1 [(2, 3), (3, 1), (2, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BABBABAABA_leaf, v4_q11_BABBABAABB_leaf]
  rfl

private theorem v4_q11_BABBABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 15), (4, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BABBABAAA_node, v4_q11_BABBABAAB_node]
  rfl

private theorem v4_q11_BABBABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 7)] 2 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BABBABABAA_leaf, v4_q11_BABBABABAB_leaf]
  rfl

private theorem v4_q11_BABBABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBABABBA_leaf, v4_q11_BABBABABBB_leaf]
  rfl

private theorem v4_q11_BABBABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBABABA_node, v4_q11_BABBABABB_node]
  rfl

private theorem v4_q11_BABBABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBABAA_node, v4_q11_BABBABAB_node]
  rfl

private theorem v4_q11_BABBABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 15)] 3 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BABBABBAAA_leaf, v4_q11_BABBABBAAB_leaf]
  rfl

private theorem v4_q11_BABBABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 3)] 1 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABBABBABA_leaf, v4_q11_BABBABBABB_leaf]
  rfl

private theorem v4_q11_BABBABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABBABBAA_node, v4_q11_BABBABBAB_node]
  rfl

private theorem v4_q11_BABBABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 7)] 2 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABBABBBAA_leaf, v4_q11_BABBABBBAB_leaf]
  rfl

private theorem v4_q11_BABBABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBABBBBA_leaf, v4_q11_BABBABBBBB_leaf]
  rfl

private theorem v4_q11_BABBABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBABBBA_node, v4_q11_BABBABBBB_node]
  rfl

private theorem v4_q11_BABBABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBABBA_node, v4_q11_BABBABBB_node]
  rfl

private theorem v4_q11_BABBAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBABA_node, v4_q11_BABBABB_node]
  rfl

private theorem v4_q11_BABBA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBAA_node, v4_q11_BABBAB_node]
  rfl

private theorem v4_q11_BABBBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 31), (5, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 63)] 5 1 [(2, 3), (3, 1), (2, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_BABBBAAAAA_leaf, v4_q11_BABBBAAAAB_leaf]
  rfl

private theorem v4_q11_BABBBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 15), (5, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 15), (5, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBAAABA_leaf, v4_q11_BABBBAAABB_leaf]
  rfl

private theorem v4_q11_BABBBAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 31), (5, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBAAAA_node, v4_q11_BABBBAAAB_node]
  rfl

private theorem v4_q11_BABBBAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 7)] 2 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BABBBAABAA_leaf, v4_q11_BABBBAABAB_leaf]
  rfl

private theorem v4_q11_BABBBAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBAABBA_leaf, v4_q11_BABBBAABBB_leaf]
  rfl

private theorem v4_q11_BABBBAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBAABA_node, v4_q11_BABBBAABB_node]
  rfl

private theorem v4_q11_BABBBAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBAAA_node, v4_q11_BABBBAAB_node]
  rfl

private theorem v4_q11_BABBBABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 15)] 3 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BABBBABAAA_leaf, v4_q11_BABBBABAAB_leaf]
  rfl

private theorem v4_q11_BABBBABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBABABA_leaf, v4_q11_BABBBABABB_leaf]
  rfl

private theorem v4_q11_BABBBABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBABAA_node, v4_q11_BABBBABAB_node]
  rfl

private theorem v4_q11_BABBBABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 7)] 2 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABBBABBAA_leaf, v4_q11_BABBBABBAB_leaf]
  rfl

private theorem v4_q11_BABBBABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBABBBA_leaf, v4_q11_BABBBABBBB_leaf]
  rfl

private theorem v4_q11_BABBBABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBABBA_node, v4_q11_BABBBABBB_node]
  rfl

private theorem v4_q11_BABBBAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBABA_node, v4_q11_BABBBABB_node]
  rfl

private theorem v4_q11_BABBBA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBAA_node, v4_q11_BABBBAB_node]
  rfl

private theorem v4_q11_BABBBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 31)] 4 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BABBBBAAAA_leaf, v4_q11_BABBBBAAAB_leaf]
  rfl

private theorem v4_q11_BABBBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBBAABA_leaf, v4_q11_BABBBBAABB_leaf]
  rfl

private theorem v4_q11_BABBBBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBBAAA_node, v4_q11_BABBBBAAB_node]
  rfl

private theorem v4_q11_BABBBBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 7)] 2 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BABBBBABAA_leaf, v4_q11_BABBBBABAB_leaf]
  rfl

private theorem v4_q11_BABBBBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBBABBA_leaf, v4_q11_BABBBBABBB_leaf]
  rfl

private theorem v4_q11_BABBBBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBBABA_node, v4_q11_BABBBBABB_node]
  rfl

private theorem v4_q11_BABBBBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBBAA_node, v4_q11_BABBBBAB_node]
  rfl

private theorem v4_q11_BABBBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 15)] 3 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BABBBBBAAA_leaf, v4_q11_BABBBBBAAB_leaf]
  rfl

private theorem v4_q11_BABBBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBBBABA_leaf, v4_q11_BABBBBBABB_leaf]
  rfl

private theorem v4_q11_BABBBBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBBBAA_node, v4_q11_BABBBBBAB_node]
  rfl

private theorem v4_q11_BABBBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BABBBBBBAA_leaf, v4_q11_BABBBBBBAB_leaf]
  rfl

private theorem v4_q11_BABBBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BABBBBBBBA_leaf, v4_q11_BABBBBBBBB_leaf]
  rfl

private theorem v4_q11_BABBBBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBBBBA_node, v4_q11_BABBBBBBB_node]
  rfl

private theorem v4_q11_BABBBBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBBBA_node, v4_q11_BABBBBBB_node]
  rfl

private theorem v4_q11_BABBBB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBBA_node, v4_q11_BABBBBB_node]
  rfl

private theorem v4_q11_BABBB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBBA_node, v4_q11_BABBBB_node]
  rfl

private theorem v4_q11_BABB_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABBA_node, v4_q11_BABBB_node]
  rfl

private theorem v4_q11_BAB_node :
    certifyV3Drop9 247 0 27 0 632 1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 1
    [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BABA_node, v4_q11_BABB_node]
  rfl

private theorem v4_q11_BA_node :
    certifyV3Drop9 248 0 27 0 632 1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 247 0 27 0 632 1
    [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BAA_node, v4_q11_BAB_node]
  rfl

private theorem v4_q11_BBAAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 255), (8, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 255), (8, 1)] 1 [(2, 1), (2, 511)] 8 1 [(2, 1), (2, 255), (9, 1)] rfl]
  rw [v4_q11_BBAAAAAAAA_leaf, v4_q11_BBAAAAAAAB_leaf]
  rfl

private theorem v4_q11_BBAAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 127), (8, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 127), (8, 1), (1, 1)] 1 [(2, 1), (2, 127), (8, 3)] 1 1 [(2, 1), (2, 127), (8, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAAAAABA_leaf, v4_q11_BBAAAAAABB_leaf]
  rfl

private theorem v4_q11_BBAAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 127), (7, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 127), (7, 1), (1, 1)] 1 [(2, 1), (2, 255), (8, 1)] 0 1 [(2, 1), (2, 127), (8, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAAAAA_node, v4_q11_BBAAAAAAB_node]
  rfl

private theorem v4_q11_BBAAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 63), (7, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 63), (7, 3), (2, 1)] 1 [(2, 1), (2, 63), (7, 7)] 2 1 [(2, 1), (2, 63), (7, 3), (3, 1)] rfl]
  rw [v4_q11_BBAAAAABAA_leaf, v4_q11_BBAAAAABAB_leaf]
  rfl

private theorem v4_q11_BBAAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 63), (7, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 63), (7, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 63), (7, 1), (2, 3)] 1 1 [(2, 1), (2, 63), (7, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAAAABBA_leaf, v4_q11_BBAAAAABBB_leaf]
  rfl

private theorem v4_q11_BBAAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 63), (7, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 63), (7, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 63), (7, 3), (2, 1)] 0 1 [(2, 1), (2, 63), (7, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAAABA_node, v4_q11_BBAAAAABB_node]
  rfl

private theorem v4_q11_BBAAAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 63), (6, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 63), (6, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 127), (7, 1), (1, 1)] 0 1 [(2, 1), (2, 63), (7, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAAAA_node, v4_q11_BBAAAAAB_node]
  rfl

private theorem v4_q11_BBAAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 31), (6, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 31), (6, 7), (3, 1)] 1 [(2, 1), (2, 31), (6, 15)] 3 1 [(2, 1), (2, 31), (6, 7), (4, 1)] rfl]
  rw [v4_q11_BBAAAABAAA_leaf, v4_q11_BBAAAABAAB_leaf]
  rfl

private theorem v4_q11_BBAAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 31), (6, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 31), (6, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 31), (6, 3), (3, 3)] 1 1 [(2, 1), (2, 31), (6, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAAABABA_leaf, v4_q11_BBAAAABABB_leaf]
  rfl

private theorem v4_q11_BBAAAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 31), (6, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 31), (6, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 31), (6, 7), (3, 1)] 0 1 [(2, 1), (2, 31), (6, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAABAA_node, v4_q11_BBAAAABAB_node]
  rfl

private theorem v4_q11_BBAAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 31), (6, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 31), (6, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 31), (6, 1), (2, 7)] 2 1 [(2, 1), (2, 31), (6, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBAAAABBAA_leaf, v4_q11_BBAAAABBAB_leaf]
  rfl

private theorem v4_q11_BBAAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 31), (6, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 31), (6, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 31), (6, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 31), (6, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAAABBBA_leaf, v4_q11_BBAAAABBBB_leaf]
  rfl

private theorem v4_q11_BBAAAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 31), (6, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 31), (6, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 31), (6, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 31), (6, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAABBA_node, v4_q11_BBAAAABBB_node]
  rfl

private theorem v4_q11_BBAAAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 31), (6, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 31), (6, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 31), (6, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 31), (6, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAABA_node, v4_q11_BBAAAABB_node]
  rfl

private theorem v4_q11_BBAAAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 31), (5, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 31), (5, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 63), (6, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 31), (6, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAAA_node, v4_q11_BBAAAAB_node]
  rfl

private theorem v4_q11_BBAAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 15), (4, 1)] 1 [(2, 1), (2, 15), (5, 31)] 4 1 [(2, 1), (2, 15), (5, 15), (5, 1)] rfl]
  rw [v4_q11_BBAAABAAAA_leaf, v4_q11_BBAAABAAAB_leaf]
  rfl

private theorem v4_q11_BBAAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 7), (4, 3)] 1 1 [(2, 1), (2, 15), (5, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAABAABA_leaf, v4_q11_BBAAABAABB_leaf]
  rfl

private theorem v4_q11_BBAAABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 15), (5, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 15), (5, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 15), (4, 1)] 0 1 [(2, 1), (2, 15), (5, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAABAAA_node, v4_q11_BBAAABAAB_node]
  rfl

private theorem v4_q11_BBAAABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 15), (5, 3), (3, 7)] 2 1 [(2, 1), (2, 15), (5, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBAAABABAA_leaf, v4_q11_BBAAABABAB_leaf]
  rfl

private theorem v4_q11_BBAAABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 15), (5, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAABABBA_leaf, v4_q11_BBAAABABBB_leaf]
  rfl

private theorem v4_q11_BBAAABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 15), (5, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 15), (5, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 15), (5, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAABABA_node, v4_q11_BBAAABABB_node]
  rfl

private theorem v4_q11_BBAAABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 15), (5, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 15), (5, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 15), (5, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAABAA_node, v4_q11_BBAAABAB_node]
  rfl

private theorem v4_q11_BBAAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 15), (5, 1), (2, 15)] 3 1 [(2, 1), (2, 15), (5, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBAAABBAAA_leaf, v4_q11_BBAAABBAAB_leaf]
  rfl

private theorem v4_q11_BBAAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 15), (5, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAABBABA_leaf, v4_q11_BBAAABBABB_leaf]
  rfl

private theorem v4_q11_BBAAABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 15), (5, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAABBAA_node, v4_q11_BBAAABBAB_node]
  rfl

private theorem v4_q11_BBAAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBAAABBBAA_leaf, v4_q11_BBAAABBBAB_leaf]
  rfl

private theorem v4_q11_BBAAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAAABBBBA_leaf, v4_q11_BBAAABBBBB_leaf]
  rfl

private theorem v4_q11_BBAAABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAABBBA_node, v4_q11_BBAAABBBB_node]
  rfl

private theorem v4_q11_BBAAABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAABBA_node, v4_q11_BBAAABBB_node]
  rfl

private theorem v4_q11_BBAAAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 15), (5, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAABA_node, v4_q11_BBAAABB_node]
  rfl

private theorem v4_q11_BBAAA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 31), (5, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAAA_node, v4_q11_BBAAAB_node]
  rfl

private theorem v4_q11_BBAABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 31), (5, 1)] 1 [(2, 1), (2, 7), (4, 63)] 5 1 [(2, 1), (2, 7), (4, 31), (6, 1)] rfl]
  rw [v4_q11_BBAABAAAAA_leaf, v4_q11_BBAABAAAAB_leaf]
  rfl

private theorem v4_q11_BBAABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 15), (5, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 15), (5, 3)] 1 1 [(2, 1), (2, 7), (4, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABAAABA_leaf, v4_q11_BBAABAAABB_leaf]
  rfl

private theorem v4_q11_BBAABAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 15), (4, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 31), (5, 1)] 0 1 [(2, 1), (2, 7), (4, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABAAAA_node, v4_q11_BBAABAAAB_node]
  rfl

private theorem v4_q11_BBAABAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 7), (4, 3), (2, 1)] 1 [(2, 1), (2, 7), (4, 7), (4, 7)] 2 1 [(2, 1), (2, 7), (4, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BBAABAABAA_leaf, v4_q11_BBAABAABAB_leaf]
  rfl

private theorem v4_q11_BBAABAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 7), (4, 1), (2, 3)] 1 1 [(2, 1), (2, 7), (4, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABAABBA_leaf, v4_q11_BBAABAABBB_leaf]
  rfl

private theorem v4_q11_BBAABAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 7), (4, 3), (2, 1)] 0 1 [(2, 1), (2, 7), (4, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABAABA_node, v4_q11_BBAABAABB_node]
  rfl

private theorem v4_q11_BBAABAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 7), (4, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 7), (4, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 15), (4, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABAAA_node, v4_q11_BBAABAAB_node]
  rfl

private theorem v4_q11_BBAABABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (3, 7), (3, 1)] 1 [(2, 1), (2, 7), (4, 3), (3, 15)] 3 1 [(2, 1), (2, 7), (4, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BBAABABAAA_leaf, v4_q11_BBAABABAAB_leaf]
  rfl

private theorem v4_q11_BBAABABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 3), (3, 3), (3, 3)] 1 1 [(2, 1), (2, 7), (4, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABABABA_leaf, v4_q11_BBAABABABB_leaf]
  rfl

private theorem v4_q11_BBAABABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 3), (3, 7), (3, 1)] 0 1 [(2, 1), (2, 7), (4, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABABAA_node, v4_q11_BBAABABAB_node]
  rfl

private theorem v4_q11_BBAABABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 7)] 2 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBAABABBAA_leaf, v4_q11_BBAABABBAB_leaf]
  rfl

private theorem v4_q11_BBAABABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABABBBA_leaf, v4_q11_BBAABABBBB_leaf]
  rfl

private theorem v4_q11_BBAABABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABABBA_node, v4_q11_BBAABABBB_node]
  rfl

private theorem v4_q11_BBAABAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABABA_node, v4_q11_BBAABABB_node]
  rfl

private theorem v4_q11_BBAABA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABAA_node, v4_q11_BBAABAB_node]
  rfl

private theorem v4_q11_BBAABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 15), (4, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 31)] 4 1 [(2, 1), (2, 7), (4, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BBAABBAAAA_leaf, v4_q11_BBAABBAAAB_leaf]
  rfl

private theorem v4_q11_BBAABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 7), (4, 3)] 1 1 [(2, 1), (2, 7), (4, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABBAABA_leaf, v4_q11_BBAABBAABB_leaf]
  rfl

private theorem v4_q11_BBAABBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 15), (4, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABBAAA_node, v4_q11_BBAABBAAB_node]
  rfl

private theorem v4_q11_BBAABBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 7)] 2 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBAABBABAA_leaf, v4_q11_BBAABBABAB_leaf]
  rfl

private theorem v4_q11_BBAABBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABBABBA_leaf, v4_q11_BBAABBABBB_leaf]
  rfl

private theorem v4_q11_BBAABBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABBABA_node, v4_q11_BBAABBABB_node]
  rfl

private theorem v4_q11_BBAABBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABBAA_node, v4_q11_BBAABBAB_node]
  rfl

private theorem v4_q11_BBAABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 15)] 3 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBAABBBAAA_leaf, v4_q11_BBAABBBAAB_leaf]
  rfl

private theorem v4_q11_BBAABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABBBABA_leaf, v4_q11_BBAABBBABB_leaf]
  rfl

private theorem v4_q11_BBAABBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABBBAA_node, v4_q11_BBAABBBAB_node]
  rfl

private theorem v4_q11_BBAABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBAABBBBAA_leaf, v4_q11_BBAABBBBAB_leaf]
  rfl

private theorem v4_q11_BBAABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBAABBBBBA_leaf, v4_q11_BBAABBBBBB_leaf]
  rfl

private theorem v4_q11_BBAABBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABBBBA_node, v4_q11_BBAABBBBB_node]
  rfl

private theorem v4_q11_BBAABBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABBBA_node, v4_q11_BBAABBBB_node]
  rfl

private theorem v4_q11_BBAABB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABBA_node, v4_q11_BBAABBB_node]
  rfl

private theorem v4_q11_BBAAB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAABA_node, v4_q11_BBAABB_node]
  rfl

private theorem v4_q11_BBAA_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAAA_node, v4_q11_BBAAB_node]
  rfl

private theorem v4_q11_BBABAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 63), (6, 1)] 1 [(2, 1), (2, 3), (3, 127)] 6 1 [(2, 1), (2, 3), (3, 63), (7, 1)] rfl]
  rw [v4_q11_BBABAAAAAA_leaf, v4_q11_BBABAAAAAB_leaf]
  rfl

private theorem v4_q11_BBABAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 31), (6, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 31), (6, 3)] 1 1 [(2, 1), (2, 3), (3, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_BBABAAAABA_leaf, v4_q11_BBABAAAABB_leaf]
  rfl

private theorem v4_q11_BBABAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 31), (5, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 63), (6, 1)] 0 1 [(2, 1), (2, 3), (3, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAAAAA_node, v4_q11_BBABAAAAB_node]
  rfl

private theorem v4_q11_BBABAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 15), (5, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 15), (5, 7)] 2 1 [(2, 1), (2, 3), (3, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_BBABAAABAA_leaf, v4_q11_BBABAAABAB_leaf]
  rfl

private theorem v4_q11_BBABAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 15), (5, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 15), (5, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABAAABBA_leaf, v4_q11_BBABAAABBB_leaf]
  rfl

private theorem v4_q11_BBABAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 15), (5, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 15), (5, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAAABA_node, v4_q11_BBABAAABB_node]
  rfl

private theorem v4_q11_BBABAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 15), (4, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 31), (5, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAAAA_node, v4_q11_BBABAAAB_node]
  rfl

private theorem v4_q11_BBABAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (4, 7), (3, 1)] 1 [(2, 1), (2, 3), (3, 7), (4, 15)] 3 1 [(2, 1), (2, 3), (3, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_BBABAABAAA_leaf, v4_q11_BBABAABAAB_leaf]
  rfl

private theorem v4_q11_BBABAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (4, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 7), (4, 3), (3, 3)] 1 1 [(2, 1), (2, 3), (3, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBABAABABA_leaf, v4_q11_BBABAABABB_leaf]
  rfl

private theorem v4_q11_BBABAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (4, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 7), (4, 7), (3, 1)] 0 1 [(2, 1), (2, 3), (3, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAABAA_node, v4_q11_BBABAABAB_node]
  rfl

private theorem v4_q11_BBABAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (4, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 7)] 2 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBABAABBAA_leaf, v4_q11_BBABAABBAB_leaf]
  rfl

private theorem v4_q11_BBABAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABAABBBA_leaf, v4_q11_BBABAABBBB_leaf]
  rfl

private theorem v4_q11_BBABAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAABBA_node, v4_q11_BBABAABBB_node]
  rfl

private theorem v4_q11_BBABAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 7), (4, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAABA_node, v4_q11_BBABAABB_node]
  rfl

private theorem v4_q11_BBABAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 15), (4, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAAA_node, v4_q11_BBABAAB_node]
  rfl

private theorem v4_q11_BBABABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 15), (4, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 31)] 4 1 [(2, 1), (2, 3), (3, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_BBABABAAAA_leaf, v4_q11_BBABABAAAB_leaf]
  rfl

private theorem v4_q11_BBABABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 7), (4, 3)] 1 1 [(2, 1), (2, 3), (3, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBABABAABA_leaf, v4_q11_BBABABAABB_leaf]
  rfl

private theorem v4_q11_BBABABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 15), (4, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBABABAAA_node, v4_q11_BBABABAAB_node]
  rfl

private theorem v4_q11_BBABABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 7)] 2 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBABABABAA_leaf, v4_q11_BBABABABAB_leaf]
  rfl

private theorem v4_q11_BBABABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABABABBA_leaf, v4_q11_BBABABABBB_leaf]
  rfl

private theorem v4_q11_BBABABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABABABA_node, v4_q11_BBABABABB_node]
  rfl

private theorem v4_q11_BBABABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABABAA_node, v4_q11_BBABABAB_node]
  rfl

private theorem v4_q11_BBABABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 15)] 3 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBABABBAAA_leaf, v4_q11_BBABABBAAB_leaf]
  rfl

private theorem v4_q11_BBABABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBABABBABA_leaf, v4_q11_BBABABBABB_leaf]
  rfl

private theorem v4_q11_BBABABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBABABBAA_node, v4_q11_BBABABBAB_node]
  rfl

private theorem v4_q11_BBABABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBABABBBAA_leaf, v4_q11_BBABABBBAB_leaf]
  rfl

private theorem v4_q11_BBABABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABABBBBA_leaf, v4_q11_BBABABBBBB_leaf]
  rfl

private theorem v4_q11_BBABABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABABBBA_node, v4_q11_BBABABBBB_node]
  rfl

private theorem v4_q11_BBABABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABABBA_node, v4_q11_BBABABBB_node]
  rfl

private theorem v4_q11_BBABAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABABA_node, v4_q11_BBABABB_node]
  rfl

private theorem v4_q11_BBABA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABAA_node, v4_q11_BBABAB_node]
  rfl

private theorem v4_q11_BBABBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 31), (5, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 63)] 5 1 [(2, 1), (2, 3), (3, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_BBABBAAAAA_leaf, v4_q11_BBABBAAAAB_leaf]
  rfl

private theorem v4_q11_BBABBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 15), (5, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 15), (5, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBAAABA_leaf, v4_q11_BBABBAAABB_leaf]
  rfl

private theorem v4_q11_BBABBAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 15), (4, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 31), (5, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBAAAA_node, v4_q11_BBABBAAAB_node]
  rfl

private theorem v4_q11_BBABBAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 7), (4, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 7)] 2 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BBABBAABAA_leaf, v4_q11_BBABBAABAB_leaf]
  rfl

private theorem v4_q11_BBABBAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBAABBA_leaf, v4_q11_BBABBAABBB_leaf]
  rfl

private theorem v4_q11_BBABBAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBAABA_node, v4_q11_BBABBAABB_node]
  rfl

private theorem v4_q11_BBABBAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 15), (4, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBAAA_node, v4_q11_BBABBAAB_node]
  rfl

private theorem v4_q11_BBABBABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 7), (3, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 15)] 3 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BBABBABAAA_leaf, v4_q11_BBABBABAAB_leaf]
  rfl

private theorem v4_q11_BBABBABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBABABA_leaf, v4_q11_BBABBABABB_leaf]
  rfl

private theorem v4_q11_BBABBABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 7), (3, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBABAA_node, v4_q11_BBABBABAB_node]
  rfl

private theorem v4_q11_BBABBABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 7)] 2 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBABBABBAA_leaf, v4_q11_BBABBABBAB_leaf]
  rfl

private theorem v4_q11_BBABBABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBABBBA_leaf, v4_q11_BBABBABBBB_leaf]
  rfl

private theorem v4_q11_BBABBABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBABBA_node, v4_q11_BBABBABBB_node]
  rfl

private theorem v4_q11_BBABBAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBABA_node, v4_q11_BBABBABB_node]
  rfl

private theorem v4_q11_BBABBA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBAA_node, v4_q11_BBABBAB_node]
  rfl

private theorem v4_q11_BBABBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 15), (4, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 31)] 4 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BBABBBAAAA_leaf, v4_q11_BBABBBAAAB_leaf]
  rfl

private theorem v4_q11_BBABBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBBAABA_leaf, v4_q11_BBABBBAABB_leaf]
  rfl

private theorem v4_q11_BBABBBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 15), (4, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBBAAA_node, v4_q11_BBABBBAAB_node]
  rfl

private theorem v4_q11_BBABBBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 7)] 2 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBABBBABAA_leaf, v4_q11_BBABBBABAB_leaf]
  rfl

private theorem v4_q11_BBABBBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBBABBA_leaf, v4_q11_BBABBBABBB_leaf]
  rfl

private theorem v4_q11_BBABBBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBBABA_node, v4_q11_BBABBBABB_node]
  rfl

private theorem v4_q11_BBABBBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBBAA_node, v4_q11_BBABBBAB_node]
  rfl

private theorem v4_q11_BBABBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 15)] 3 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBABBBBAAA_leaf, v4_q11_BBABBBBAAB_leaf]
  rfl

private theorem v4_q11_BBABBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBBBABA_leaf, v4_q11_BBABBBBABB_leaf]
  rfl

private theorem v4_q11_BBABBBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBBBAA_node, v4_q11_BBABBBBAB_node]
  rfl

private theorem v4_q11_BBABBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBABBBBBAA_leaf, v4_q11_BBABBBBBAB_leaf]
  rfl

private theorem v4_q11_BBABBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBABBBBBBA_leaf, v4_q11_BBABBBBBBB_leaf]
  rfl

private theorem v4_q11_BBABBBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBBBBA_node, v4_q11_BBABBBBBB_node]
  rfl

private theorem v4_q11_BBABBBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBBBA_node, v4_q11_BBABBBBB_node]
  rfl

private theorem v4_q11_BBABBB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBBA_node, v4_q11_BBABBBB_node]
  rfl

private theorem v4_q11_BBABB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABBA_node, v4_q11_BBABBB_node]
  rfl

private theorem v4_q11_BBAB_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBABA_node, v4_q11_BBABB_node]
  rfl

private theorem v4_q11_BBA_node :
    certifyV3Drop9 247 0 27 0 632 1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 1
    [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBAA_node, v4_q11_BBAB_node]
  rfl

private theorem v4_q11_BBBAAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 127), (7, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 127), (7, 1)] 1 [(2, 1), (2, 1), (2, 255)] 7 1 [(2, 1), (2, 1), (2, 127), (8, 1)] rfl]
  rw [v4_q11_BBBAAAAAAA_leaf, v4_q11_BBBAAAAAAB_leaf]
  rfl

private theorem v4_q11_BBBAAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 63), (7, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 63), (7, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 63), (7, 3)] 1 1 [(2, 1), (2, 1), (2, 63), (7, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAAAAABA_leaf, v4_q11_BBBAAAAABB_leaf]
  rfl

private theorem v4_q11_BBBAAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 63), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 63), (6, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 127), (7, 1)] 0 1 [(2, 1), (2, 1), (2, 63), (7, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAAAAA_node, v4_q11_BBBAAAAAB_node]
  rfl

private theorem v4_q11_BBBAAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 31), (6, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 31), (6, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 31), (6, 7)] 2 1 [(2, 1), (2, 1), (2, 31), (6, 3), (3, 1)] rfl]
  rw [v4_q11_BBBAAAABAA_leaf, v4_q11_BBBAAAABAB_leaf]
  rfl

private theorem v4_q11_BBBAAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 31), (6, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 31), (6, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 31), (6, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 31), (6, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAAAABBA_leaf, v4_q11_BBBAAAABBB_leaf]
  rfl

private theorem v4_q11_BBBAAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 31), (6, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 31), (6, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 31), (6, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 31), (6, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAAABA_node, v4_q11_BBBAAAABB_node]
  rfl

private theorem v4_q11_BBBAAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 31), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 31), (5, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 63), (6, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 31), (6, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAAAA_node, v4_q11_BBBAAAAB_node]
  rfl

private theorem v4_q11_BBBAAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (5, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 15), (5, 15)] 3 1 [(2, 1), (2, 1), (2, 15), (5, 7), (4, 1)] rfl]
  rw [v4_q11_BBBAAABAAA_leaf, v4_q11_BBBAAABAAB_leaf]
  rfl

private theorem v4_q11_BBBAAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (5, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 15), (5, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 15), (5, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAAABABA_leaf, v4_q11_BBBAAABABB_leaf]
  rfl

private theorem v4_q11_BBBAAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (5, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 15), (5, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 15), (5, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAABAA_node, v4_q11_BBBAAABAB_node]
  rfl

private theorem v4_q11_BBBAAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (5, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBAAABBAA_leaf, v4_q11_BBBAAABBAB_leaf]
  rfl

private theorem v4_q11_BBBAAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAAABBBA_leaf, v4_q11_BBBAAABBBB_leaf]
  rfl

private theorem v4_q11_BBBAAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAABBA_node, v4_q11_BBBAAABBB_node]
  rfl

private theorem v4_q11_BBBAAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 15), (5, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAABA_node, v4_q11_BBBAAABB_node]
  rfl

private theorem v4_q11_BBBAAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 31), (5, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAAA_node, v4_q11_BBBAAAB_node]
  rfl

private theorem v4_q11_BBBAABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 15), (4, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 31)] 4 1 [(2, 1), (2, 1), (2, 7), (4, 15), (5, 1)] rfl]
  rw [v4_q11_BBBAABAAAA_leaf, v4_q11_BBBAABAAAB_leaf]
  rfl

private theorem v4_q11_BBBAABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 7), (4, 3)] 1 1 [(2, 1), (2, 1), (2, 7), (4, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAABAABA_leaf, v4_q11_BBBAABAABB_leaf]
  rfl

private theorem v4_q11_BBBAABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 15), (4, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAABAAA_node, v4_q11_BBBAABAAB_node]
  rfl

private theorem v4_q11_BBBAABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 7)] 2 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBBAABABAA_leaf, v4_q11_BBBAABABAB_leaf]
  rfl

private theorem v4_q11_BBBAABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAABABBA_leaf, v4_q11_BBBAABABBB_leaf]
  rfl

private theorem v4_q11_BBBAABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAABABA_node, v4_q11_BBBAABABB_node]
  rfl

private theorem v4_q11_BBBAABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAABAA_node, v4_q11_BBBAABAB_node]
  rfl

private theorem v4_q11_BBBAABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 15)] 3 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBBAABBAAA_leaf, v4_q11_BBBAABBAAB_leaf]
  rfl

private theorem v4_q11_BBBAABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAABBABA_leaf, v4_q11_BBBAABBABB_leaf]
  rfl

private theorem v4_q11_BBBAABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAABBAA_node, v4_q11_BBBAABBAB_node]
  rfl

private theorem v4_q11_BBBAABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBAABBBAA_leaf, v4_q11_BBBAABBBAB_leaf]
  rfl

private theorem v4_q11_BBBAABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBAABBBBA_leaf, v4_q11_BBBAABBBBB_leaf]
  rfl

private theorem v4_q11_BBBAABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAABBBA_node, v4_q11_BBBAABBBB_node]
  rfl

private theorem v4_q11_BBBAABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAABBA_node, v4_q11_BBBAABBB_node]
  rfl

private theorem v4_q11_BBBAAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAABA_node, v4_q11_BBBAABB_node]
  rfl

private theorem v4_q11_BBBAA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAAA_node, v4_q11_BBBAAB_node]
  rfl

private theorem v4_q11_BBBABAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 31), (5, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 63)] 5 1 [(2, 1), (2, 1), (2, 3), (3, 31), (6, 1)] rfl]
  rw [v4_q11_BBBABAAAAA_leaf, v4_q11_BBBABAAAAB_leaf]
  rfl

private theorem v4_q11_BBBABAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 15), (5, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 15), (5, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABAAABA_leaf, v4_q11_BBBABAAABB_leaf]
  rfl

private theorem v4_q11_BBBABAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 15), (4, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 31), (5, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABAAAA_node, v4_q11_BBBABAAAB_node]
  rfl

private theorem v4_q11_BBBABAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 7), (4, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 7)] 2 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BBBABAABAA_leaf, v4_q11_BBBABAABAB_leaf]
  rfl

private theorem v4_q11_BBBABAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABAABBA_leaf, v4_q11_BBBABAABBB_leaf]
  rfl

private theorem v4_q11_BBBABAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABAABA_node, v4_q11_BBBABAABB_node]
  rfl

private theorem v4_q11_BBBABAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 15), (4, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABAAA_node, v4_q11_BBBABAAB_node]
  rfl

private theorem v4_q11_BBBABABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 15)] 3 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BBBABABAAA_leaf, v4_q11_BBBABABAAB_leaf]
  rfl

private theorem v4_q11_BBBABABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABABABA_leaf, v4_q11_BBBABABABB_leaf]
  rfl

private theorem v4_q11_BBBABABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABABAA_node, v4_q11_BBBABABAB_node]
  rfl

private theorem v4_q11_BBBABABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBABABBAA_leaf, v4_q11_BBBABABBAB_leaf]
  rfl

private theorem v4_q11_BBBABABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABABBBA_leaf, v4_q11_BBBABABBBB_leaf]
  rfl

private theorem v4_q11_BBBABABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABABBA_node, v4_q11_BBBABABBB_node]
  rfl

private theorem v4_q11_BBBABAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABABA_node, v4_q11_BBBABABB_node]
  rfl

private theorem v4_q11_BBBABA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABAA_node, v4_q11_BBBABAB_node]
  rfl

private theorem v4_q11_BBBABBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 15), (4, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 31)] 4 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BBBABBAAAA_leaf, v4_q11_BBBABBAAAB_leaf]
  rfl

private theorem v4_q11_BBBABBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABBAABA_leaf, v4_q11_BBBABBAABB_leaf]
  rfl

private theorem v4_q11_BBBABBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 15), (4, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABBAAA_node, v4_q11_BBBABBAAB_node]
  rfl

private theorem v4_q11_BBBABBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 7)] 2 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBBABBABAA_leaf, v4_q11_BBBABBABAB_leaf]
  rfl

private theorem v4_q11_BBBABBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABBABBA_leaf, v4_q11_BBBABBABBB_leaf]
  rfl

private theorem v4_q11_BBBABBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABBABA_node, v4_q11_BBBABBABB_node]
  rfl

private theorem v4_q11_BBBABBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABBAA_node, v4_q11_BBBABBAB_node]
  rfl

private theorem v4_q11_BBBABBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 15)] 3 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBBABBBAAA_leaf, v4_q11_BBBABBBAAB_leaf]
  rfl

private theorem v4_q11_BBBABBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABBBABA_leaf, v4_q11_BBBABBBABB_leaf]
  rfl

private theorem v4_q11_BBBABBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABBBAA_node, v4_q11_BBBABBBAB_node]
  rfl

private theorem v4_q11_BBBABBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBABBBBAA_leaf, v4_q11_BBBABBBBAB_leaf]
  rfl

private theorem v4_q11_BBBABBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBABBBBBA_leaf, v4_q11_BBBABBBBBB_leaf]
  rfl

private theorem v4_q11_BBBABBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABBBBA_node, v4_q11_BBBABBBBB_node]
  rfl

private theorem v4_q11_BBBABBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABBBA_node, v4_q11_BBBABBBB_node]
  rfl

private theorem v4_q11_BBBABB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABBA_node, v4_q11_BBBABBB_node]
  rfl

private theorem v4_q11_BBBAB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBABA_node, v4_q11_BBBABB_node]
  rfl

private theorem v4_q11_BBBA_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBAA_node, v4_q11_BBBAB_node]
  rfl

private theorem v4_q11_BBBBAAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 63), (6, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 63), (6, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 127)] 6 1 [(2, 1), (2, 1), (2, 1), (2, 63), (7, 1)] rfl]
  rw [v4_q11_BBBBAAAAAA_leaf, v4_q11_BBBBAAAAAB_leaf]
  rfl

private theorem v4_q11_BBBBAAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 31), (6, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 31), (6, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 31), (6, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 31), (6, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBAAAABA_leaf, v4_q11_BBBBAAAABB_leaf]
  rfl

private theorem v4_q11_BBBBAAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 31), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 31), (5, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 63), (6, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 31), (6, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAAAAA_node, v4_q11_BBBBAAAAB_node]
  rfl

private theorem v4_q11_BBBBAAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 15), (5, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBAAABAA_leaf, v4_q11_BBBBAAABAB_leaf]
  rfl

private theorem v4_q11_BBBBAAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBAAABBA_leaf, v4_q11_BBBBAAABBB_leaf]
  rfl

private theorem v4_q11_BBBBAAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAAABA_node, v4_q11_BBBBAAABB_node]
  rfl

private theorem v4_q11_BBBBAAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 31), (5, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAAAA_node, v4_q11_BBBBAAAB_node]
  rfl

private theorem v4_q11_BBBBAABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 15)] 3 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 7), (4, 1)] rfl]
  rw [v4_q11_BBBBAABAAA_leaf, v4_q11_BBBBAABAAB_leaf]
  rfl

private theorem v4_q11_BBBBAABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBAABABA_leaf, v4_q11_BBBBAABABB_leaf]
  rfl

private theorem v4_q11_BBBBAABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAABAA_node, v4_q11_BBBBAABAB_node]
  rfl

private theorem v4_q11_BBBBAABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBAABBAA_leaf, v4_q11_BBBBAABBAB_leaf]
  rfl

private theorem v4_q11_BBBBAABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBAABBBA_leaf, v4_q11_BBBBAABBBB_leaf]
  rfl

private theorem v4_q11_BBBBAABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAABBA_node, v4_q11_BBBBAABBB_node]
  rfl

private theorem v4_q11_BBBBAAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAABA_node, v4_q11_BBBBAABB_node]
  rfl

private theorem v4_q11_BBBBAA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAAA_node, v4_q11_BBBBAAB_node]
  rfl

private theorem v4_q11_BBBBABAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 15), (4, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 31)] 4 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 15), (5, 1)] rfl]
  rw [v4_q11_BBBBABAAAA_leaf, v4_q11_BBBBABAAAB_leaf]
  rfl

private theorem v4_q11_BBBBABAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBABAABA_leaf, v4_q11_BBBBABAABB_leaf]
  rfl

private theorem v4_q11_BBBBABAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 15), (4, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBABAAA_node, v4_q11_BBBBABAAB_node]
  rfl

private theorem v4_q11_BBBBABABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBABABAA_leaf, v4_q11_BBBBABABAB_leaf]
  rfl

private theorem v4_q11_BBBBABABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBABABBA_leaf, v4_q11_BBBBABABBB_leaf]
  rfl

private theorem v4_q11_BBBBABAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBABABA_node, v4_q11_BBBBABABB_node]
  rfl

private theorem v4_q11_BBBBABA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBABAA_node, v4_q11_BBBBABAB_node]
  rfl

private theorem v4_q11_BBBBABBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 15)] 3 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBBBABBAAA_leaf, v4_q11_BBBBABBAAB_leaf]
  rfl

private theorem v4_q11_BBBBABBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBABBABA_leaf, v4_q11_BBBBABBABB_leaf]
  rfl

private theorem v4_q11_BBBBABBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBABBAA_node, v4_q11_BBBBABBAB_node]
  rfl

private theorem v4_q11_BBBBABBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBABBBAA_leaf, v4_q11_BBBBABBBAB_leaf]
  rfl

private theorem v4_q11_BBBBABBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBABBBBA_leaf, v4_q11_BBBBABBBBB_leaf]
  rfl

private theorem v4_q11_BBBBABBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBABBBA_node, v4_q11_BBBBABBBB_node]
  rfl

private theorem v4_q11_BBBBABB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBABBA_node, v4_q11_BBBBABBB_node]
  rfl

private theorem v4_q11_BBBBAB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBABA_node, v4_q11_BBBBABB_node]
  rfl

private theorem v4_q11_BBBBA_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBAA_node, v4_q11_BBBBAB_node]
  rfl

private theorem v4_q11_BBBBBAAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 31), (5, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 31), (5, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 63)] 5 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 31), (6, 1)] rfl]
  rw [v4_q11_BBBBBAAAAA_leaf, v4_q11_BBBBBAAAAB_leaf]
  rfl

private theorem v4_q11_BBBBBAAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBAAABA_leaf, v4_q11_BBBBBAAABB_leaf]
  rfl

private theorem v4_q11_BBBBBAAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 31), (5, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBAAAA_node, v4_q11_BBBBBAAAB_node]
  rfl

private theorem v4_q11_BBBBBAABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBBAABAA_leaf, v4_q11_BBBBBAABAB_leaf]
  rfl

private theorem v4_q11_BBBBBAABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBAABBA_leaf, v4_q11_BBBBBAABBB_leaf]
  rfl

private theorem v4_q11_BBBBBAAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBAABA_node, v4_q11_BBBBBAABB_node]
  rfl

private theorem v4_q11_BBBBBAA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBAAA_node, v4_q11_BBBBBAAB_node]
  rfl

private theorem v4_q11_BBBBBABAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 15)] 3 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (4, 1)] rfl]
  rw [v4_q11_BBBBBABAAA_leaf, v4_q11_BBBBBABAAB_leaf]
  rfl

private theorem v4_q11_BBBBBABAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBABABA_leaf, v4_q11_BBBBBABABB_leaf]
  rfl

private theorem v4_q11_BBBBBABA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBABAA_node, v4_q11_BBBBBABAB_node]
  rfl

private theorem v4_q11_BBBBBABBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBBABBAA_leaf, v4_q11_BBBBBABBAB_leaf]
  rfl

private theorem v4_q11_BBBBBABBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBABBBA_leaf, v4_q11_BBBBBABBBB_leaf]
  rfl

private theorem v4_q11_BBBBBABB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBABBA_node, v4_q11_BBBBBABBB_node]
  rfl

private theorem v4_q11_BBBBBAB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBABA_node, v4_q11_BBBBBABB_node]
  rfl

private theorem v4_q11_BBBBBA_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBAA_node, v4_q11_BBBBBAB_node]
  rfl

private theorem v4_q11_BBBBBBAAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 31)] 4 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (5, 1)] rfl]
  rw [v4_q11_BBBBBBAAAA_leaf, v4_q11_BBBBBBAAAB_leaf]
  rfl

private theorem v4_q11_BBBBBBAAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBBAABA_leaf, v4_q11_BBBBBBAABB_leaf]
  rfl

private theorem v4_q11_BBBBBBAA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 15), (4, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBBAAA_node, v4_q11_BBBBBBAAB_node]
  rfl

private theorem v4_q11_BBBBBBABA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBBBABAA_leaf, v4_q11_BBBBBBABAB_leaf]
  rfl

private theorem v4_q11_BBBBBBABB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBBABBA_leaf, v4_q11_BBBBBBABBB_leaf]
  rfl

private theorem v4_q11_BBBBBBAB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBBABA_node, v4_q11_BBBBBBABB_node]
  rfl

private theorem v4_q11_BBBBBBA_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBBAA_node, v4_q11_BBBBBBAB_node]
  rfl

private theorem v4_q11_BBBBBBBAA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 15)] 3 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (4, 1)] rfl]
  rw [v4_q11_BBBBBBBAAA_leaf, v4_q11_BBBBBBBAAB_leaf]
  rfl

private theorem v4_q11_BBBBBBBAB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBBBABA_leaf, v4_q11_BBBBBBBABB_leaf]
  rfl

private theorem v4_q11_BBBBBBBA_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7), (3, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBBBAA_node, v4_q11_BBBBBBBAB_node]
  rfl

private theorem v4_q11_BBBBBBBBA_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 7)] 2 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (3, 1)] rfl]
  rw [v4_q11_BBBBBBBBAA_leaf, v4_q11_BBBBBBBBAB_leaf]
  rfl

private theorem v4_q11_BBBBBBBBB_node :
    certifyV3Drop9 241 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 240 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3)] 1 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1)] rfl]
  rw [v4_q11_BBBBBBBBBA_leaf, v4_q11_BBBBBBBBBB_leaf]
  rfl

private theorem v4_q11_BBBBBBBB_node :
    certifyV3Drop9 242 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 241 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBBBBA_node, v4_q11_BBBBBBBBB_node]
  rfl

private theorem v4_q11_BBBBBBB_node :
    certifyV3Drop9 243 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 242 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBBBA_node, v4_q11_BBBBBBBB_node]
  rfl

private theorem v4_q11_BBBBBB_node :
    certifyV3Drop9 244 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 243 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBBA_node, v4_q11_BBBBBBB_node]
  rfl

private theorem v4_q11_BBBBB_node :
    certifyV3Drop9 245 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 244 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBBA_node, v4_q11_BBBBBB_node]
  rfl

private theorem v4_q11_BBBB_node :
    certifyV3Drop9 246 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 245 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBBA_node, v4_q11_BBBBB_node]
  rfl

private theorem v4_q11_BBB_node :
    certifyV3Drop9 247 0 27 0 632 1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 246 0 27 0 632 1
    [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBBA_node, v4_q11_BBBB_node]
  rfl

private theorem v4_q11_BB_node :
    certifyV3Drop9 248 0 27 0 632 1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 247 0 27 0 632 1
    [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 1), (2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BBA_node, v4_q11_BBB_node]
  rfl

private theorem v4_q11_B_node :
    certifyV3Drop9 249 0 27 0 632 1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 248 0 27 0 632 1
    [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 1 [(2, 3), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_BA_node, v4_q11_BB_node]
  rfl

private theorem v4_q11_root_node :
    certifyV3Drop9 250 0 27 0 632 1 [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] = true := by
  rw [certifyV3Drop9_split_eq 249 0 27 0 632 1
    [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 0 1 [(2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1)] rfl]
  rw [v4_q11_A_node, v4_q11_B_node]
  rfl

private theorem val2_step_even_63 (m : Nat) (_hm : 1 ≤ m) (hev : m % 2 = 0) :
    val2 m = val2 (m / 2) + 1 := by
  rw [val2]
  split
  · rfl
  · omega

private theorem val2_odd_63 (m : Nat) (hodd : m % 2 = 1) : val2 m = 0 := by
  rw [val2]
  split
  · omega
  · rfl

private theorem oddPart_step_even_63 (m : Nat) (hev : m % 2 = 0) :
    oddPart m = oddPart (m / 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | _hm
  · rfl
  · rw [oddPart]
    split
    · rfl
    · omega

private theorem oddPart_odd_63 (m : Nat) (hodd : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  split
  · omega
  · rfl

private theorem val2_div_two_spec_63 (m : Nat) (hm : 1 ≤ m) :
    2 ^ val2 m * oddPart m = m ∧ (oddPart m) % 2 = 1 := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → 2 ^ val2 m * oddPart m = m ∧ (oddPart m) % 2 = 1) m
    (fun m ih hm => ?_) hm
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · have hm2 : 1 ≤ m / 2 := by omega
    obtain ⟨ih_eq, ih_odd⟩ := ih (m / 2) (by omega) hm2
    rw [val2_step_even_63 m hm hev, oddPart_step_even_63 m hev, Nat.pow_succ,
      Nat.mul_right_comm, ih_eq]
    exact ⟨by omega, ih_odd⟩
  · rw [val2_odd_63 m hodd, oddPart_odd_63 m hodd, Nat.pow_zero, Nat.one_mul]
    exact ⟨rfl, hodd⟩

private theorem popcount_two_pow_mul_63 : ∀ (v q : Nat), popcount (2 ^ v * q) = popcount q
  | 0, q => by simp
  | v + 1, q => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, popcount_mul_two]
    exact popcount_two_pow_mul_63 v q

private theorem exists_unit_evalClusters_63 :
    ∀ (k n : Nat), n % 2 = 1 → popcount n = k + 1 →
      ∃ gs : List Nat, ValidGaps (List.replicate k (1, 1)) gs ∧
        evalClusters 1 (List.replicate k (1, 1)) gs = n := by
  intro k
  induction k with
  | zero =>
    intro n hn hpop
    have hn_eq : n = 1 := by
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · omega
      · exfalso
        have hq : n / 2 ≥ 1 := by omega
        have hn2 : popcount n = popcount (2 * (n / 2) + 1) :=
          congrArg popcount (by omega : n = 2 * (n / 2) + 1)
        have hpop1 : popcount n = 1 + popcount (n / 2) := by
          rw [hn2, popcount_two_mul_add_one]
        rcases Nat.lt_or_ge (popcount (n / 2)) 1 with h0 | h1
        · have hz : popcount (n / 2) = 0 := by omega
          have := (popcount_eq_zero_iff (n / 2)).mp hz
          omega
        · omega
    subst hn_eq
    exact ⟨[], trivial, rfl⟩
  | succ k ih =>
    intro n hn hpop
    have hm_pos : 1 ≤ n / 2 := by
      rcases Nat.lt_or_ge (n / 2) 1 with hlt | hge
      · exfalso
        have hn1 : n = 1 := by omega
        subst hn1
        have hp1 : popcount 1 = 1 := by rw [← popFast64_eq_popcount]; decide
        omega
      · exact hge
    have hpop_m : popcount (n / 2) = k + 1 := by
      have : n = 2 * (n / 2) + 1 := by omega
      rw [this, popcount_two_mul_add_one] at hpop; omega
    obtain ⟨hm_eq, hq_odd⟩ := val2_div_two_spec_63 (n / 2) hm_pos
    have hq_eq : popcount (n / 2) = popcount (oddPart (n / 2)) := by
      calc popcount (n / 2)
          = popcount (2 ^ val2 (n / 2) * oddPart (n / 2)) := congrArg popcount hm_eq.symm
        _ = popcount (oddPart (n / 2)) := popcount_two_pow_mul_63 _ _
    have hq_pop : popcount (oddPart (n / 2)) = k + 1 := by omega
    obtain ⟨gs', hv', hev'⟩ := ih (oddPart (n / 2)) hq_odd hq_pop
    refine ⟨(val2 (n / 2) + 1) :: gs', ⟨by omega, by omega, hv'⟩, ?_⟩
    simp only [List.replicate, evalClusters]
    rw [hev', Nat.pow_succ, Nat.mul_comm (2 ^ val2 (n / 2)) 2, Nat.mul_assoc, hm_eq]
    omega

private theorem lastCluster_unit_63 : ∀ (k c : Nat),
    lastCluster c (List.replicate k (1, 1)) = 1 ∨
      k = 0 ∧ lastCluster c (List.replicate k (1, 1)) = c := by
  intro k
  induction k with
  | zero => intro c; right; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro c
    cases k with
    | zero => left; rfl
    | succ k' =>
      left
      simp only [List.replicate, lastCluster]
      rcases ih 1 with h | h
      · exact h
      · omega

/-- **Phase 63 Milestone 1B:** Every odd integer `n > 134,217,728` with `popcount n = 11`
    strictly drops in `tropicalV3Pot` within `1 ≤ k ≤ 9` Syracuse steps. -/
theorem odd_gt_134m_popcount_eq_eleven_tropicalV4_drop (n : Nat)
    (hn : 134217728 < n) (hodd : n % 2 = 1) (hpop : popcount n = 11) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 9 ∧ tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n := by
  obtain ⟨gs, hv, hev⟩ := exists_unit_evalClusters_63 10 n hodd hpop
  have hunit := two_pow_sumGaps_le_evalUnit_61 10 gs hv
  rw [hev] at hunit
  have hbl := bitLen_of_unit_bracket_61 (sumGaps gs) n hunit.1 hunit.2.1
  have hbl_gt : 27 < bitLen n := by
    have hlt := lt_two_pow_bitLen n
    rcases Nat.lt_or_ge 27 (bitLen n) with hgt | hle
    · exact hgt
    · exfalso
      have hpow : 2 ^ bitLen n ≤ 2 ^ 27 := by
        have : 27 = bitLen n + (27 - bitLen n) := by omega
        rw [this, Nat.pow_add]
        exact Nat.le_mul_of_pos_right _ (one_le_pow_pos 2 _ (by decide))
      have h27 : 2 ^ 27 = 134217728 := rfl
      omega
  have hrem : 27 ≤ sumGaps gs := by omega
  have hlast : 1 ≤ lastCluster 1 (List.replicate 10 (1, 1)) := by
    rcases lastCluster_unit_63 10 1 with h | h
    · rw [h]; exact Nat.le_refl 1
    · omega
  have hoddPart : oddPart (evalClusters 1 (List.replicate 10 (1, 1)) gs) = iterSyracuse 0 n := by
    rw [hev]; simp [iterSyracuse, oddPart_odd_63 n hodd]
  have hbonus := tropicalV3Bonus_le_of_popcount (by omega : 1 ≤ n) hpop (by decide) (by decide)
  have hpot_lb : 16 * sumGaps gs + 632 ≤ tropicalV3Pot n := by
    unfold tropicalV3Pot
    rw [hbl]
    omega
  exact certifyV3Drop9_sound 250 0 27 0 632 1 (List.replicate 10 (1, 1))
    gs (sumGaps gs) n v4_q11_root_node (by decide) hodd hv hrem (by omega) hlast hoddPart hpot_lb

/-- Non-vacuity witness at `n = 201,334,303 > 2^27` (`popcount = 11`, fails `k = 1..8`, drops at `k = 9`). -/
example : ∃ k : Nat, 1 ≤ k ∧ k ≤ 9 ∧ tropicalV3Pot (iterSyracuse k 201334303) < tropicalV3Pot 201334303 :=
  odd_gt_134m_popcount_eq_eleven_tropicalV4_drop 201334303 (by decide) (by decide)
    (by rw [← popFast64_eq_popcount]; decide)

end CollatzLean
