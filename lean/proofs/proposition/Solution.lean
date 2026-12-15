import Target
import Mathlib.Tactic

/-!
A search over all colorings of the 27 positions, with bit masks for the positions at which chains of
each height stop. The kernel runs the search, and the lemmas below show that it is sound.
-/

/-- Bit `g - 1` is set for the Fibonacci numbers `g` at most 21. -/
def gapMask : ℕ := 1052823

/-- Continue the search with one more position of a color whose positions of height one, two and
three are the bits of `x`, `y` and `z`, the latest position in bit zero. -/
def blockBump (x y z : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  bif Nat.beq (Nat.land z gapMask) 0 then
    bif Nat.beq (Nat.land y gapMask) 0 then
      bif Nat.beq (Nat.land x gapMask) 0 then f (2 * x + 1) (2 * y) (2 * z)
      else f (2 * x) (2 * y + 1) (2 * z)
    else f (2 * x) (2 * y) (2 * z + 1)
  else true

/-- The search succeeds if every coloring of `n` further positions reaches height four. -/
def blockSearch : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | n + 1, a, b, c, d, e, f, g, h, i =>
    blockBump a b c (fun x y z => blockSearch n x y z (2 * d) (2 * e) (2 * f) (2 * g) (2 * h) (2 * i)) &&
    (blockBump d e f (fun x y z => blockSearch n (2 * a) (2 * b) (2 * c) x y z (2 * g) (2 * h) (2 * i)) &&
    blockBump g h i (fun x y z => blockSearch n (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) (2 * f) x y z))

theorem blockSearch_ok : blockSearch 27 0 0 0 0 0 0 0 0 0 = true := by decide +kernel

/-- `BlockChain c h p`: some sequence of `h + 1` terms of one color with Fibonacci gaps ends
at `p`. -/
def BlockChain (c : ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | h + 1, p => ∃ q g, 0 < g ∧ p = q + Nat.fib g ∧ c q = c p ∧ BlockChain c h q

/-- The bits of `x` mark positions before `n` of color `a` at which a chain of height `h` ends. -/
def BlockGood (c : ℕ → ℕ) (n a h x : ℕ) : Prop :=
  ∀ j, x.testBit j = true → ∃ p, p + j + 1 = n ∧ c p = a ∧ BlockChain c h p

theorem BlockGood.zero (c : ℕ → ℕ) (n a h : ℕ) : BlockGood c n a h 0 := by
  intro j hj
  simp at hj

theorem BlockGood.shift {c : ℕ → ℕ} {n a h x : ℕ} (hx : BlockGood c n a h x) :
    BlockGood c (n + 1) a h (2 * x) := by
  intro j hj
  cases j with
  | zero => simp [Nat.testBit_zero] at hj
  | succ j =>
    rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num)] at hj
    obtain ⟨p, h1, h2, h3⟩ := hx j hj
    exact ⟨p, by omega, h2, h3⟩

theorem BlockGood.push {c : ℕ → ℕ} {n a h x : ℕ} (hx : BlockGood c n a h x) (ha : c n = a)
    (hn : BlockChain c h n) : BlockGood c (n + 1) a h (2 * x + 1) := by
  intro j hj
  cases j with
  | zero => exact ⟨n, by omega, ha, hn⟩
  | succ j =>
    rw [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega] at hj
    obtain ⟨p, h1, h2, h3⟩ := hx j hj
    exact ⟨p, by omega, h2, h3⟩

theorem gapMask_fib : ∀ j, gapMask.testBit j = true → ∃ g, 0 < g ∧ Nat.fib g = j + 1 := by
  intro j hj
  have hlt : j < 21 := by
    by_contra hcon
    have h1 : gapMask < 2 ^ j :=
      lt_of_lt_of_le (by decide : gapMask < 2 ^ 21) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1] at hj
    exact Bool.false_ne_true hj
  have key : ∀ j < 21, gapMask.testBit j = true → ∃ g < 9, 0 < g ∧ Nat.fib g = j + 1 := by
    decide +kernel
  obtain ⟨g, -, h1, h2⟩ := key j hlt hj
  exact ⟨g, h1, h2⟩

/-- If the mask meets the marked positions, the chain can be continued to the position `n`. -/
theorem chain_of_mask {c : ℕ → ℕ} {n a h x : ℕ} (hx : BlockGood c n a h x) (ha : c n = a)
    (hm : Nat.beq (Nat.land x gapMask) 0 = false) : BlockChain c (h + 1) n := by
  have hne : x &&& gapMask ≠ 0 := by
    intro h0
    have : Nat.beq (Nat.land x gapMask) 0 = true := by
      change Nat.beq (x &&& gapMask) 0 = true
      rw [h0]
      rfl
    rw [this] at hm
    exact Bool.false_ne_true hm.symm
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  obtain ⟨p, h1, h2, h3⟩ := hx j hj.1
  obtain ⟨g, h4, h5⟩ := gapMask_fib j hj.2
  exact ⟨p, g, h4, by omega, by rw [h2, ha], h3⟩

theorem blockBump_spec {c : ℕ → ℕ} {n a x y z : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hx : BlockGood c n a 0 x) (hy : BlockGood c n a 1 y) (hz : BlockGood c n a 2 z)
    (ha : c n = a) (hf : blockBump x y z f = true) :
    BlockChain c 3 n ∨ ∃ x' y' z', f x' y' z' = true ∧ BlockGood c (n + 1) a 0 x' ∧
      BlockGood c (n + 1) a 1 y' ∧ BlockGood c (n + 1) a 2 z' := by
  unfold blockBump at hf
  cases e1 : Nat.beq (Nat.land z gapMask) 0 with
  | false => exact Or.inl (chain_of_mask hz ha e1)
  | true =>
    rw [e1, Bool.cond_true] at hf
    cases e2 : Nat.beq (Nat.land y gapMask) 0 with
    | false =>
      rw [e2, Bool.cond_false] at hf
      exact Or.inr ⟨_, _, _, hf, hx.shift, hy.shift, hz.push ha (chain_of_mask hy ha e2)⟩
    | true =>
      rw [e2, Bool.cond_true] at hf
      cases e3 : Nat.beq (Nat.land x gapMask) 0 with
      | false =>
        rw [e3, Bool.cond_false] at hf
        exact Or.inr ⟨_, _, _, hf, hx.shift, hy.push ha (chain_of_mask hx ha e3), hz.shift⟩
      | true =>
        rw [e3, Bool.cond_true] at hf
        exact Or.inr ⟨_, _, _, hf, hx.push ha trivial, hy.shift, hz.shift⟩

theorem blockSearch_spec {c : ℕ → ℕ} (hc : ∀ p, c p < 3) :
    ∀ m n a b d e f g h i j, blockSearch m a b d e f g h i j = true →
      BlockGood c n 0 0 a → BlockGood c n 0 1 b → BlockGood c n 0 2 d →
      BlockGood c n 1 0 e → BlockGood c n 1 1 f → BlockGood c n 1 2 g →
      BlockGood c n 2 0 h → BlockGood c n 2 1 i → BlockGood c n 2 2 j →
      ∃ p < n + m, BlockChain c 3 p := by
  intro m
  induction m with
  | zero => intro n a b d e f g h i j hs; exact absurd hs Bool.false_ne_true
  | succ m ih =>
    intro n a b d e f g h i j hs h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [blockSearch, Bool.and_eq_true, Bool.and_eq_true] at hs
    obtain ⟨s1, s2, s3⟩ := hs
    have hcn := hc n
    have fin : (∃ p < n + 1 + m, BlockChain c 3 p) → ∃ p < n + (m + 1), BlockChain c 3 p := by
      rintro ⟨p, hp, hq⟩
      exact ⟨p, by omega, hq⟩
    rcases (by omega : c n = 0 ∨ c n = 1 ∨ c n = 2) with ha | ha | ha
    · rcases blockBump_spec h1 h2 h3 ha s1 with hh | ⟨x, y, z, hf, k1, k2, k3⟩
      · exact ⟨n, by omega, hh⟩
      · exact fin (ih (n + 1) _ _ _ _ _ _ _ _ _ hf k1 k2 k3 h4.shift h5.shift h6.shift
          h7.shift h8.shift h9.shift)
    · rcases blockBump_spec h4 h5 h6 ha s2 with hh | ⟨x, y, z, hf, k1, k2, k3⟩
      · exact ⟨n, by omega, hh⟩
      · exact fin (ih (n + 1) _ _ _ _ _ _ _ _ _ hf h1.shift h2.shift h3.shift k1 k2 k3
          h7.shift h8.shift h9.shift)
    · rcases blockBump_spec h7 h8 h9 ha s3 with hh | ⟨x, y, z, hf, k1, k2, k3⟩
      · exact ⟨n, by omega, hh⟩
      · exact fin (ih (n + 1) _ _ _ _ _ _ _ _ _ hf h1.shift h2.shift h3.shift h4.shift
          h5.shift h6.shift k1 k2 k3)

theorem wishpool_solution : wishpool_target_prop := by
  intro c
  let c' : ℕ → ℕ := fun p => if h : p < 27 then (c ⟨p, h⟩).val else 0
  have hc' : ∀ p (h : p < 27), c' p = (c ⟨p, h⟩).val := fun p h => dite_eq_left h
  have hlt : ∀ p, c' p < 3 := by
    intro p
    by_cases h : p < 27
    · rw [hc' p h]; exact (c ⟨p, h⟩).isLt
    · have : c' p = 0 := dite_eq_right h
      omega
  have z := fun a h => BlockGood.zero c' 0 a h
  obtain ⟨l, hl, k, g3, p3, e3, q3, j, g2, p2, e2, q2, i, g1, p1, e1, q1, -⟩ :=
    blockSearch_spec hlt 27 0 _ _ _ _ _ _ _ _ _ blockSearch_ok
      (z 0 0) (z 0 1) (z 0 2) (z 1 0) (z 1 1) (z 1 2) (z 2 0) (z 2 1) (z 2 2)
  have f1 := Nat.fib_pos.mpr p1
  have f2 := Nat.fib_pos.mpr p2
  have f3 := Nat.fib_pos.mpr p3
  have hl' : l < 27 := by omega
  have hk' : k < 27 := by omega
  have hj' : j < 27 := by omega
  have hi' : i < 27 := by omega
  rw [hc' i hi', hc' j hj'] at q1
  rw [hc' j hj', hc' k hk'] at q2
  rw [hc' k hk', hc' l hl'] at q3
  refine ⟨⟨i, hi'⟩, ⟨j, hj'⟩, ⟨k, hk'⟩, ⟨l, hl'⟩, Fin.ext q1, Fin.ext q2, Fin.ext q3,
    ⟨?_, g1, p1, e1⟩, ⟨?_, g2, p2, e2⟩, ⟨?_, g3, p3, e3⟩⟩
  · show i < j
    omega
  · show j < k
    omega
  · show k < l
    omega
