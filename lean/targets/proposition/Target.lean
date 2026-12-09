import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Card

/-- The standard cycle word of a one-line permutation, obtained by iterating
    its image map from the label 1. -/
def archerPellCycleWord (p : List ℕ) : List ℕ :=
  (List.range p.length).map fun i => ((fun x => p.getD (x - 1) 0)^[i]) 1

/-- Classical occurrence of 2431 in a word. The positions may have gaps. -/
def archerPellContains2431 (w : List ℕ) : Prop :=
  ∃ a b c d : Fin w.length,
    a < b ∧ b < c ∧ c < d ∧ w.get d < w.get a ∧ w.get a < w.get c ∧ w.get c < w.get b

/-- Classical occurrence of 1324 in a word. The positions may have gaps. -/
def archerPellContains1324 (w : List ℕ) : Prop :=
  ∃ a b c d : Fin w.length,
    a < b ∧ b < c ∧ c < d ∧ w.get a < w.get c ∧ w.get c < w.get b ∧ w.get b < w.get d

/-- Single cycles on 1 through n with the two avoidance conditions from §4.
    The orbit condition makes each one-line permutation a single cycle. -/
def archerPellCyclicAvoiders (n : ℕ) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧
    (archerPellCycleWord p).Perm (List.range' 1 n) ∧
    ¬ archerPellContains2431 p ∧
    ∀ r : Fin n, ¬ archerPellContains1324 ((archerPellCycleWord p).rotate r.val)}

/-- Pell numbers indexed from P₀ = 0 and P₁ = 1. -/
def archerPellNumber : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * archerPellNumber (k + 1) + archerPellNumber k

/-- The Pell formula from §4 of arXiv:2408.15000v1, on its nonexceptional range. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → (archerPellCyclicAvoiders n).ncard = archerPellNumber (n - 1)
