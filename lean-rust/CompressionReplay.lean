import Schedule

namespace Tig.SHA.Schedule

-- Rewrite only one word or round at a time. Its arguments are
-- previously checked local values, never the expanded expression tree.
private theorem later (b : Input) (i : Nat) (lt : i < 48) {a x y z : UInt32}
    (ha : a = W b i) (hx : x = W b (i+1))
    (hy : y = W b (i+9)) (hz : z = W b (i+14)) :
    expand a x y z = W b (i+16) := by
  rw [ha,hx,hy,hz,expanded_word b lt]

private def R (b : Input) (s : State) := rounds s (schedule b 48)

private theorem step (b : Input) (s : State) (i : Nat) (lt : i < 64)
    (literal : UInt32) (checked : get constants i = literal)
    {prev : State} {w : UInt32} (before : prev = R b s i) (used : w = W b i) :
    round prev literal w = R b s (i+1) := by
  rw [before,used,← checked]
  exact (step_preserved b s lt).2.2.2.symm

-- Name the actual executable bindings in their source order. Each
-- equality checks the corresponding literal, indices and predecessors.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem executable (s0 : State) (b : Input) : compressWith s0 b = compression s0 b := by
  unfold compressWith
  extract_lets w0 s1 w1 s2 w2 s3 w3 s4 w4 s5 w5 s6 w6 s7 w7 s8
    w8 s9 w9 s10 w10 s11 w11 s12 w12 s13 w13 s14 w14 s15 w15 s16
    w16 s17 w17 s18 w18 s19 w19 s20 w20 s21 w21 s22 w22 s23 w23 s24
    w24 s25 w25 s26 w26 s27 w27 s28 w28 s29 w29 s30 w30 s31 w31 s32
    w32 s33 w33 s34 w34 s35 w35 s36 w36 s37 w37 s38 w38 s39 w39 s40
    w40 s41 w41 s42 w42 s43 w43 s44 w44 s45 w45 s46 w46 s47 w47 s48
    w48 s49 w49 s50 w50 s51 w51 s52 w52 s53 w53 s54 w54 s55 w55 s56
    w56 s57 w57 s58 w58 s59 w59 s60 w60 s61 w61 s62 w62 s63 w63 s64
  have t0 : s0 = R b s0 0 := rfl
  have h0 : w0 = W b 0 := (initial_word b (by decide : 0 < 16)).symm
  have t1 : s1 = R b s0 1 := step b s0 0 (by decide) 0x428a2f98 (by decide) t0 h0
  have h1 : w1 = W b 1 := (initial_word b (by decide : 1 < 16)).symm
  have t2 : s2 = R b s0 2 := step b s0 1 (by decide) 0x71374491 (by decide) t1 h1
  have h2 : w2 = W b 2 := (initial_word b (by decide : 2 < 16)).symm
  have t3 : s3 = R b s0 3 := step b s0 2 (by decide) 0xb5c0fbcf (by decide) t2 h2
  have h3 : w3 = W b 3 := (initial_word b (by decide : 3 < 16)).symm
  have t4 : s4 = R b s0 4 := step b s0 3 (by decide) 0xe9b5dba5 (by decide) t3 h3
  have h4 : w4 = W b 4 := (initial_word b (by decide : 4 < 16)).symm
  have t5 : s5 = R b s0 5 := step b s0 4 (by decide) 0x3956c25b (by decide) t4 h4
  have h5 : w5 = W b 5 := (initial_word b (by decide : 5 < 16)).symm
  have t6 : s6 = R b s0 6 := step b s0 5 (by decide) 0x59f111f1 (by decide) t5 h5
  have h6 : w6 = W b 6 := (initial_word b (by decide : 6 < 16)).symm
  have t7 : s7 = R b s0 7 := step b s0 6 (by decide) 0x923f82a4 (by decide) t6 h6
  have h7 : w7 = W b 7 := (initial_word b (by decide : 7 < 16)).symm
  have t8 : s8 = R b s0 8 := step b s0 7 (by decide) 0xab1c5ed5 (by decide) t7 h7
  have h8 : w8 = W b 8 := (initial_word b (by decide : 8 < 16)).symm
  have t9 : s9 = R b s0 9 := step b s0 8 (by decide) 0xd807aa98 (by decide) t8 h8
  have h9 : w9 = W b 9 := (initial_word b (by decide : 9 < 16)).symm
  have t10 : s10 = R b s0 10 := step b s0 9 (by decide) 0x12835b01 (by decide) t9 h9
  have h10 : w10 = W b 10 := (initial_word b (by decide : 10 < 16)).symm
  have t11 : s11 = R b s0 11 := step b s0 10 (by decide) 0x243185be (by decide) t10 h10
  have h11 : w11 = W b 11 := (initial_word b (by decide : 11 < 16)).symm
  have t12 : s12 = R b s0 12 := step b s0 11 (by decide) 0x550c7dc3 (by decide) t11 h11
  have h12 : w12 = W b 12 := (initial_word b (by decide : 12 < 16)).symm
  have t13 : s13 = R b s0 13 := step b s0 12 (by decide) 0x72be5d74 (by decide) t12 h12
  have h13 : w13 = W b 13 := (initial_word b (by decide : 13 < 16)).symm
  have t14 : s14 = R b s0 14 := step b s0 13 (by decide) 0x80deb1fe (by decide) t13 h13
  have h14 : w14 = W b 14 := (initial_word b (by decide : 14 < 16)).symm
  have t15 : s15 = R b s0 15 := step b s0 14 (by decide) 0x9bdc06a7 (by decide) t14 h14
  have h15 : w15 = W b 15 := (initial_word b (by decide : 15 < 16)).symm
  have t16 : s16 = R b s0 16 := step b s0 15 (by decide) 0xc19bf174 (by decide) t15 h15
  have h16 : w16 = W b 16 := later b 0 (by decide) h0 h1 h9 h14
  have t17 : s17 = R b s0 17 := step b s0 16 (by decide) 0xe49b69c1 (by decide) t16 h16
  have h17 : w17 = W b 17 := later b 1 (by decide) h1 h2 h10 h15
  have t18 : s18 = R b s0 18 := step b s0 17 (by decide) 0xefbe4786 (by decide) t17 h17
  have h18 : w18 = W b 18 := later b 2 (by decide) h2 h3 h11 h16
  have t19 : s19 = R b s0 19 := step b s0 18 (by decide) 0x0fc19dc6 (by decide) t18 h18
  have h19 : w19 = W b 19 := later b 3 (by decide) h3 h4 h12 h17
  have t20 : s20 = R b s0 20 := step b s0 19 (by decide) 0x240ca1cc (by decide) t19 h19
  have h20 : w20 = W b 20 := later b 4 (by decide) h4 h5 h13 h18
  have t21 : s21 = R b s0 21 := step b s0 20 (by decide) 0x2de92c6f (by decide) t20 h20
  have h21 : w21 = W b 21 := later b 5 (by decide) h5 h6 h14 h19
  have t22 : s22 = R b s0 22 := step b s0 21 (by decide) 0x4a7484aa (by decide) t21 h21
  have h22 : w22 = W b 22 := later b 6 (by decide) h6 h7 h15 h20
  have t23 : s23 = R b s0 23 := step b s0 22 (by decide) 0x5cb0a9dc (by decide) t22 h22
  have h23 : w23 = W b 23 := later b 7 (by decide) h7 h8 h16 h21
  have t24 : s24 = R b s0 24 := step b s0 23 (by decide) 0x76f988da (by decide) t23 h23
  have h24 : w24 = W b 24 := later b 8 (by decide) h8 h9 h17 h22
  have t25 : s25 = R b s0 25 := step b s0 24 (by decide) 0x983e5152 (by decide) t24 h24
  have h25 : w25 = W b 25 := later b 9 (by decide) h9 h10 h18 h23
  have t26 : s26 = R b s0 26 := step b s0 25 (by decide) 0xa831c66d (by decide) t25 h25
  have h26 : w26 = W b 26 := later b 10 (by decide) h10 h11 h19 h24
  have t27 : s27 = R b s0 27 := step b s0 26 (by decide) 0xb00327c8 (by decide) t26 h26
  have h27 : w27 = W b 27 := later b 11 (by decide) h11 h12 h20 h25
  have t28 : s28 = R b s0 28 := step b s0 27 (by decide) 0xbf597fc7 (by decide) t27 h27
  have h28 : w28 = W b 28 := later b 12 (by decide) h12 h13 h21 h26
  have t29 : s29 = R b s0 29 := step b s0 28 (by decide) 0xc6e00bf3 (by decide) t28 h28
  have h29 : w29 = W b 29 := later b 13 (by decide) h13 h14 h22 h27
  have t30 : s30 = R b s0 30 := step b s0 29 (by decide) 0xd5a79147 (by decide) t29 h29
  have h30 : w30 = W b 30 := later b 14 (by decide) h14 h15 h23 h28
  have t31 : s31 = R b s0 31 := step b s0 30 (by decide) 0x06ca6351 (by decide) t30 h30
  have h31 : w31 = W b 31 := later b 15 (by decide) h15 h16 h24 h29
  have t32 : s32 = R b s0 32 := step b s0 31 (by decide) 0x14292967 (by decide) t31 h31
  have h32 : w32 = W b 32 := later b 16 (by decide) h16 h17 h25 h30
  have t33 : s33 = R b s0 33 := step b s0 32 (by decide) 0x27b70a85 (by decide) t32 h32
  have h33 : w33 = W b 33 := later b 17 (by decide) h17 h18 h26 h31
  have t34 : s34 = R b s0 34 := step b s0 33 (by decide) 0x2e1b2138 (by decide) t33 h33
  have h34 : w34 = W b 34 := later b 18 (by decide) h18 h19 h27 h32
  have t35 : s35 = R b s0 35 := step b s0 34 (by decide) 0x4d2c6dfc (by decide) t34 h34
  have h35 : w35 = W b 35 := later b 19 (by decide) h19 h20 h28 h33
  have t36 : s36 = R b s0 36 := step b s0 35 (by decide) 0x53380d13 (by decide) t35 h35
  have h36 : w36 = W b 36 := later b 20 (by decide) h20 h21 h29 h34
  have t37 : s37 = R b s0 37 := step b s0 36 (by decide) 0x650a7354 (by decide) t36 h36
  have h37 : w37 = W b 37 := later b 21 (by decide) h21 h22 h30 h35
  have t38 : s38 = R b s0 38 := step b s0 37 (by decide) 0x766a0abb (by decide) t37 h37
  have h38 : w38 = W b 38 := later b 22 (by decide) h22 h23 h31 h36
  have t39 : s39 = R b s0 39 := step b s0 38 (by decide) 0x81c2c92e (by decide) t38 h38
  have h39 : w39 = W b 39 := later b 23 (by decide) h23 h24 h32 h37
  have t40 : s40 = R b s0 40 := step b s0 39 (by decide) 0x92722c85 (by decide) t39 h39
  have h40 : w40 = W b 40 := later b 24 (by decide) h24 h25 h33 h38
  have t41 : s41 = R b s0 41 := step b s0 40 (by decide) 0xa2bfe8a1 (by decide) t40 h40
  have h41 : w41 = W b 41 := later b 25 (by decide) h25 h26 h34 h39
  have t42 : s42 = R b s0 42 := step b s0 41 (by decide) 0xa81a664b (by decide) t41 h41
  have h42 : w42 = W b 42 := later b 26 (by decide) h26 h27 h35 h40
  have t43 : s43 = R b s0 43 := step b s0 42 (by decide) 0xc24b8b70 (by decide) t42 h42
  have h43 : w43 = W b 43 := later b 27 (by decide) h27 h28 h36 h41
  have t44 : s44 = R b s0 44 := step b s0 43 (by decide) 0xc76c51a3 (by decide) t43 h43
  have h44 : w44 = W b 44 := later b 28 (by decide) h28 h29 h37 h42
  have t45 : s45 = R b s0 45 := step b s0 44 (by decide) 0xd192e819 (by decide) t44 h44
  have h45 : w45 = W b 45 := later b 29 (by decide) h29 h30 h38 h43
  have t46 : s46 = R b s0 46 := step b s0 45 (by decide) 0xd6990624 (by decide) t45 h45
  have h46 : w46 = W b 46 := later b 30 (by decide) h30 h31 h39 h44
  have t47 : s47 = R b s0 47 := step b s0 46 (by decide) 0xf40e3585 (by decide) t46 h46
  have h47 : w47 = W b 47 := later b 31 (by decide) h31 h32 h40 h45
  have t48 : s48 = R b s0 48 := step b s0 47 (by decide) 0x106aa070 (by decide) t47 h47
  have h48 : w48 = W b 48 := later b 32 (by decide) h32 h33 h41 h46
  have t49 : s49 = R b s0 49 := step b s0 48 (by decide) 0x19a4c116 (by decide) t48 h48
  have h49 : w49 = W b 49 := later b 33 (by decide) h33 h34 h42 h47
  have t50 : s50 = R b s0 50 := step b s0 49 (by decide) 0x1e376c08 (by decide) t49 h49
  have h50 : w50 = W b 50 := later b 34 (by decide) h34 h35 h43 h48
  have t51 : s51 = R b s0 51 := step b s0 50 (by decide) 0x2748774c (by decide) t50 h50
  have h51 : w51 = W b 51 := later b 35 (by decide) h35 h36 h44 h49
  have t52 : s52 = R b s0 52 := step b s0 51 (by decide) 0x34b0bcb5 (by decide) t51 h51
  have h52 : w52 = W b 52 := later b 36 (by decide) h36 h37 h45 h50
  have t53 : s53 = R b s0 53 := step b s0 52 (by decide) 0x391c0cb3 (by decide) t52 h52
  have h53 : w53 = W b 53 := later b 37 (by decide) h37 h38 h46 h51
  have t54 : s54 = R b s0 54 := step b s0 53 (by decide) 0x4ed8aa4a (by decide) t53 h53
  have h54 : w54 = W b 54 := later b 38 (by decide) h38 h39 h47 h52
  have t55 : s55 = R b s0 55 := step b s0 54 (by decide) 0x5b9cca4f (by decide) t54 h54
  have h55 : w55 = W b 55 := later b 39 (by decide) h39 h40 h48 h53
  have t56 : s56 = R b s0 56 := step b s0 55 (by decide) 0x682e6ff3 (by decide) t55 h55
  have h56 : w56 = W b 56 := later b 40 (by decide) h40 h41 h49 h54
  have t57 : s57 = R b s0 57 := step b s0 56 (by decide) 0x748f82ee (by decide) t56 h56
  have h57 : w57 = W b 57 := later b 41 (by decide) h41 h42 h50 h55
  have t58 : s58 = R b s0 58 := step b s0 57 (by decide) 0x78a5636f (by decide) t57 h57
  have h58 : w58 = W b 58 := later b 42 (by decide) h42 h43 h51 h56
  have t59 : s59 = R b s0 59 := step b s0 58 (by decide) 0x84c87814 (by decide) t58 h58
  have h59 : w59 = W b 59 := later b 43 (by decide) h43 h44 h52 h57
  have t60 : s60 = R b s0 60 := step b s0 59 (by decide) 0x8cc70208 (by decide) t59 h59
  have h60 : w60 = W b 60 := later b 44 (by decide) h44 h45 h53 h58
  have t61 : s61 = R b s0 61 := step b s0 60 (by decide) 0x90befffa (by decide) t60 h60
  have h61 : w61 = W b 61 := later b 45 (by decide) h45 h46 h54 h59
  have t62 : s62 = R b s0 62 := step b s0 61 (by decide) 0xa4506ceb (by decide) t61 h61
  have h62 : w62 = W b 62 := later b 46 (by decide) h46 h47 h55 h60
  have t63 : s63 = R b s0 63 := step b s0 62 (by decide) 0xbef9a3f7 (by decide) t62 h62
  have h63 : w63 = W b 63 := later b 47 (by decide) h47 h48 h56 h61
  have t64 : s64 = R b s0 64 := step b s0 63 (by decide) 0xc67178f2 (by decide) t63 h63
  exact congrArg (finish s0) t64

theorem block (s : State) (xs : Bytes) :
    compress s xs = compression s (fun j => (xs[j.val]?.getD 0).toUInt32) := by
  simp only [compress,executable,List.getElem?_toArray]

end Tig.SHA.Schedule
