import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Absorption with scheduled interventions in a continuous-time Markov chain

Source: https://mathoverflow.net/questions/467097/including-fixed-time-transitions-into-a-continuous-time-markov-chain-system

Use the transition kernel on the live states. For a finite CTMC this is
the exponential of the transient block of the generator at the given time.
A switch sends each live state either to another live state or directly to
the absorbing state, which is represented by none. Switch times are specified
by the successive, strictly positive waiting times. The distribution at a
switch is taken just after applying the deterministic map.

The conclusion gives the survival probability at any time, the jump in the
absorption distribution at a switch, and a backward recursion for the mean.
The pre-switch and post-switch masses are propagated as unnormalized
probabilities of being in each live state.
-/

namespace OMA.S_mo_467097

open Filter Matrix Set MeasureTheory
open scoped BigOperators Topology

abbrev Switch (V : Type*) := ℝ × (V → Option V)

/-- The live-state portion of the deterministic intervention matrix. -/
def resetMatrix {V : Type*} [DecidableEq V] (reset : V → Option V) : Matrix V V ℝ :=
  fun i j => if reset i = some j then 1 else 0

def phaseRow {V : Type*} [Fintype V] (K : ℝ → Matrix V V ℝ) (a : V → ℝ) (t : ℝ) : V → ℝ :=
  a ᵥ* K t

def rowMass {V : Type*} [Fintype V] (a : V → ℝ) : ℝ :=
  ∑ i, a i

def afterSwitch {V : Type*} [Fintype V] [DecidableEq V] (K : ℝ → Matrix V V ℝ)
    (a : V → ℝ) (s : Switch V) : V → ℝ :=
  phaseRow K a s.1 ᵥ* resetMatrix s.2

/-- The live-state row at a time, including the right-continuous switches. -/
noncomputable def liveRow {V : Type*} [Fintype V] [DecidableEq V] (K : ℝ → Matrix V V ℝ) :
    List (Switch V) → (V → ℝ) → ℝ → V → ℝ
  | [], a, t => phaseRow K a t
  | s :: ss, a, t => if t < s.1 then phaseRow K a t else
      liveRow K ss (afterSwitch K a s) (t - s.1)

/-- The survival function, i.e. the tail of the first absorption time. -/
noncomputable def survival {V : Type*} [Fintype V] [DecidableEq V] (K : ℝ → Matrix V V ℝ)
    (ss : List (Switch V)) (a : V → ℝ) (t : ℝ) : ℝ :=
  rowMass (liveRow K ss a t)

noncomputable def oneSurvival {V : Type*} [Fintype V] (K : ℝ → Matrix V V ℝ)
    (x : V) (t : ℝ) : ℝ :=
  ∑ j, K t x j

/-- Backward recursion for the expected remaining time from each live state. -/
noncomputable def backwardMean {V : Type*} [Fintype V] [DecidableEq V] (K : ℝ → Matrix V V ℝ) :
    List (Switch V) → V → ℝ
  | [], x => ∫ t in Ici (0 : ℝ), oneSurvival K x t
  | s :: ss, x => (∫ t in Ico 0 s.1, oneSurvival K x t) +
      ((K s.1 * resetMatrix s.2) *ᵥ backwardMean K ss) x

/-- Products of the completed phases propagate live mass from time zero. -/
def prefixMatrix {V : Type*} [Fintype V] [DecidableEq V] (K : ℝ → Matrix V V ℝ)
    (ss : List (Switch V)) : Matrix V V ℝ :=
  (ss.map (fun s => K s.1 * resetMatrix s.2)).prod

def elapsed {V : Type*} (ss : List (Switch V)) : ℝ := (ss.map Prod.fst).sum

theorem main :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (K : ℝ → Matrix V V ℝ),
      K 0 = 1 →
      (∀ x j : V, Continuous (fun t => K t x j)) →
      (∀ x : V, IntegrableOn (oneSurvival K x) (Ici 0)) →
      ∀ (ss : List (Switch V)), (∀ s ∈ ss, 0 < s.1) → ∀ (a : V → ℝ),
        (∀ later : List (Switch V), ∀ t : ℝ, 0 ≤ t →
          liveRow K (ss ++ later) a (elapsed ss + t) =
            liveRow K later (a ᵥ* prefixMatrix K ss) t) ∧
        (∀ s : Switch V, 0 < s.1 →
          Tendsto (survival K (s :: ss) a) (𝓝[<] s.1) (𝓝 (rowMass (phaseRow K a s.1))) ∧
          rowMass (phaseRow K a s.1) - survival K (s :: ss) a s.1 =
            ∑ x, if s.2 x = none then phaseRow K a s.1 x else 0) ∧
        IntegrableOn (survival K ss a) (Ici 0) ∧
        (∫ t in Ici (0 : ℝ), survival K ss a t) = a ⬝ᵥ backwardMean K ss := by
  sorry

end OMA.S_mo_467097
