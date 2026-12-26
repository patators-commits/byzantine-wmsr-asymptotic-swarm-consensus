module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators

namespace OperationalByzantineWMSR

noncomputable section

/-- Zhang–Sundaram `r`-robustness of a communication network `G`. -/
def IsRRobust {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ S₁ S₂ : Finset V, S₁.Nonempty → S₂.Nonempty → Disjoint S₁ S₂ →
    (∃ v ∈ S₁, r ≤ (G.neighborFinset v \ S₁).card) ∨
    (∃ v ∈ S₂, r ≤ (G.neighborFinset v \ S₂).card)

def trimLow : ℕ → ℝ → List ℝ → List ℝ
  | 0, _, xs => xs
  | _ + 1, _, [] => []
  | k + 1, s, x :: xs => if x < s then trimLow k s xs else x :: xs

def trimHigh : ℕ → ℝ → List ℝ → List ℝ
  | 0, _, xs => xs
  | _ + 1, _, [] => []
  | k + 1, s, x :: xs => if s < x then trimHigh k s xs else x :: xs

/-- Synchronous `W-MSR` (`f`-trimmed mean) step on `G` under arbitrary Byzantine messages `msg`. -/
def wmsrStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (f : ℕ) (msg : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  if v ∈ B then msg v v
  else
    let raw : List ℝ := ((G.neighborFinset v).sort (· ≤ ·)).map (fun u => msg u v)
    let sorted : List ℝ := raw.insertionSort (· ≤ ·)
    let afterLow : List ℝ := trimLow f (x v) sorted
    let retained : List ℝ := (trimHigh f (x v) afterLow.reverse).reverse
    (x v + retained.sum) / ((retained.length : ℝ) + 1)

/-- Full multi-step trajectory `x(t)` under time-varying adaptive equivocating attacks `attack t`. -/
def wmsrTrajectory {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (f : ℕ) (attack : ℕ → Fin n → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => wmsrStep G B f (attack t) (wmsrTrajectory G B f attack x₀ t)

/-- Time-varying equivocating `f`-Byzantine adversary schedule (`|B| ≤ f`). -/
def IsValidAttackSchedule {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (f : ℕ) (x₀ : Fin n → ℝ) (attack : ℕ → Fin n → Fin n → ℝ) : Prop :=
  B.card ≤ f ∧
  ∀ (t : ℕ) (u v : Fin n), u ∉ B →
    attack t u v = wmsrTrajectory G B f attack x₀ t u

end

end OperationalByzantineWMSR
