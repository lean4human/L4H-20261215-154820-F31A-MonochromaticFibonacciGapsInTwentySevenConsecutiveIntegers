import Mathlib.Data.Nat.Fib.Basic

def fibGap1825 (i j : Fin 27) : Prop :=
  i < j ∧ ∃ n : ℕ, 0 < n ∧ j.val = i.val + Nat.fib n

def wishpool_target_prop : Prop :=
  ∀ c : Fin 27 → Fin 3,
    ∃ i j k l : Fin 27,
      c i = c j ∧ c j = c k ∧ c k = c l ∧
      fibGap1825 i j ∧ fibGap1825 j k ∧ fibGap1825 k l
