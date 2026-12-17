module

public import Defs
public import Common
public import Reduction
public import PseudoDistance
public import OuterReduction
public import FrozenAndClosure
public import BoundedStrengthClosure

/-!
# Solution: Constant Algebraic Rank Bounds for Simple Minimal `Σ^4 Π Σ Π^3` Identities

Top-level assembly mirroring the paper's proof structure:
- `answer := true`: resolves Beecken–Mittmann–Saxena Conjecture 28 / Gupta Conjecture 1 positively
  at the first open frontier `(k, d) = (4, 3)` (in fact for all `k ≥ 2` and `1 ≤ d ≤ 3`).
- `mainQuotBound_le_three`: lexicographic induction on `(d, k)` for `1 ≤ d ≤ 3` and `k ≥ 2`
  assembling `MainQuotBound k d e` from:
  - Base case `k = 2` (`PseudoDistance.mainQuotBound_two`, Proposition 3.2),
  - Outer reduction (`OuterReduction.outer_reduction`, Theorem 4.2, closing `d = 1` directly),
  - Bounded-strength closure for `d ∈ {2, 3}` (`FrozenAndClosure.bounded_strength_theorem`,
    Sections 5–6).
- `main_target`: applies `Reduction.reduce_to_algClosed` (§1.1) and `Reduction.homogenize_circuit`
  (Proposition 1.4) to `mainQuotBound_le_three` at `(k, d, e) = (4, 3, 3)` to prove
  `HasRankBound 4 3`.
-/

@[expose] public section

namespace Depth4RankBound

/-- Positive resolution of BMS Conjecture 28 at the first open frontier `(k, d) = (4, 3)`. -/
def answer : Bool := true

/-- Lexicographic induction on `(d, k)` establishing `MainQuotBound k d e` for all `1 ≤ d ≤ 3`,
`2 ≤ k`, and `d ≤ e`. -/
theorem mainQuotBound_le_three
    (hAH20 : AH20Theorem) (hOS24 : OS24Theorem) (hGOS : GOSTheorem) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 3 → ∀ e : ℕ, d ≤ e → ∀ k : ℕ, 2 ≤ k → MainQuotBound k d e := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ihD =>
    intro hd hd3 e hde k hk
    induction k using Nat.strong_induction_on with
    | ind k ihK =>
      by_cases hk2 : k = 2
      · subst hk2
        exact mainQuotBound_two hd hde hAH20
      · have hk3 : 3 ≤ k := by omega
        refine outer_reduction hk3 hd hde hAH20 hOS24 hGOS
          (fun r hr2 hrk => ihK r hrk hr2) ?_
        intro hd2 s0 hs0
        have hLowerD : MainQuotBound k (d - 1) e :=
          ihD (d - 1) (by omega) (by omega) (by omega) e (by omega) k hk
        exact bounded_strength_theorem hk3 hd2 hd3 hde hs0 hAH20 hOS24 hGOS
          (fun r hr2 hrk => ihK r hrk hr2) hLowerD

/-- Main target: resolves Beecken–Mittmann–Saxena Conjecture 28 / Gupta Conjecture 1
at the first open frontier `(k, d) = (4, 3)`, conditional on `AH20`, `OS24`, and `GOS24/GOS25`. -/
theorem main_target
    (hAH20 : AH20Theorem)
    (hOS24 : OS24Theorem)
    (hGOS : GOSTheorem) :
    if answer then HasRankBound 4 3 else ¬ HasRankBound 4 3 := by
  change HasRankBound 4 3
  apply reduce_to_algClosed
  apply homogenize_circuit (by omega) (by omega)
  exact mainQuotBound_le_three hAH20 hOS24 hGOS 3 (by omega) (by omega) 3 (by omega) 4 (by omega)

end Depth4RankBound
