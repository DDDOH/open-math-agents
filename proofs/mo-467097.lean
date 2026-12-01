import OMAStatements.S_mo_467097
import Mathlib.Tactic.Linarith

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology
open OMA.S_mo_467097

namespace ScheduledAbsorption

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (K : ℝ → Matrix V V ℝ)

omit [Fintype V] [DecidableEq V] in
private theorem elapsed_nonneg (ss : List (Switch V)) (hp : ∀ s ∈ ss, 0 < s.1) :
    0 ≤ elapsed ss := by
  induction ss with
  | nil => simp [elapsed]
  | cons s ss ih =>
      change 0 ≤ s.1 + elapsed ss
      exact add_nonneg (hp s (by simp)).le (ih (fun z hz => hp z (by simp [hz])))

private theorem live_prefix (ss : List (Switch V)) (hp : ∀ s ∈ ss, 0 < s.1)
    (a : V → ℝ) (later : List (Switch V)) (t : ℝ) (ht : 0 ≤ t) :
    liveRow K (ss ++ later) a (elapsed ss + t) = liveRow K later (a ᵥ* prefixMatrix K ss) t := by
  induction ss generalizing a with
  | nil => simp [elapsed, prefixMatrix]
  | cons s ss ih =>
      have htail : ∀ z ∈ ss, 0 < z.1 := fun z hz => hp z (List.mem_cons_of_mem _ hz)
      have he := elapsed_nonneg ss htail
      have hn : ¬ elapsed (s :: ss) + t < s.1 := by
        change ¬ s.1 + elapsed ss + t < s.1
        linarith
      have hs : elapsed (s :: ss) + t - s.1 = elapsed ss + t := by
        change s.1 + elapsed ss + t - s.1 = elapsed ss + t
        ring
      simp only [List.cons_append, liveRow, if_neg hn, hs]
      rw [ih htail]
      simp only [afterSwitch, phaseRow, prefixMatrix, List.map_cons, List.prod_cons,
        Matrix.vecMul_vecMul]

private theorem live_zero (hK : K 0 = 1) (ss : List (Switch V))
    (hp : ∀ s ∈ ss, 0 < s.1) (a : V → ℝ) : liveRow K ss a 0 = a := by
  cases ss with
  | nil => simp [liveRow, phaseRow, hK]
  | cons s ss => simp [liveRow, hp s (by simp), phaseRow, hK]

omit [DecidableEq V] in
private theorem phase_mass (a : V → ℝ) (t : ℝ) :
    rowMass (phaseRow K a t) = ∑ x, a x * oneSurvival K x t := by
  unfold rowMass phaseRow Matrix.vecMul dotProduct oneSurvival
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit [DecidableEq V] in
private theorem phase_continuous (hc : ∀ x j : V, Continuous (fun t => K t x j))
    (a : V → ℝ) : Continuous (fun t => rowMass (phaseRow K a t)) := by
  simp_rw [phase_mass]
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_finsetSum _ (fun j _ => hc x j))

private theorem preSwitch_limit (hc : ∀ x j : V, Continuous (fun t => K t x j))
    (s : Switch V) (ss : List (Switch V)) (a : V → ℝ) :
    Tendsto (survival K (s :: ss) a) (𝓝[<] s.1) (𝓝 (rowMass (phaseRow K a s.1))) := by
  apply ((phase_continuous K hc a).tendsto _).mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [survival, liveRow, show t < s.1 from ht]

private theorem switch_loss (s : V → Option V) (a : V → ℝ) :
    rowMass a - rowMass (a ᵥ* resetMatrix s) = ∑ x, if s x = none then a x else 0 := by
  have hrow (x : V) : (∑ j, resetMatrix s x j) = if s x = none then 0 else 1 := by
    cases h : s x with
    | none => simp [resetMatrix, h]
    | some y => simp [resetMatrix, h, Finset.sum_ite_eq]
  unfold rowMass Matrix.vecMul dotProduct
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases s x <;> simp

private theorem absorption_atom (hK : K 0 = 1) (ss : List (Switch V))
    (hp : ∀ s ∈ ss, 0 < s.1) (a : V → ℝ) (s : Switch V) :
    rowMass (phaseRow K a s.1) - survival K (s :: ss) a s.1 =
       ∑ x, if s.2 x = none then phaseRow K a s.1 x else 0 := by
  simp only [survival, liveRow, lt_irrefl, if_false, sub_self, live_zero K hK ss hp]
  exact switch_loss s.2 (phaseRow K a s.1)

omit [DecidableEq V] in
private theorem phase_integrable (a : V → ℝ) {A : Set ℝ}
    (hA : ∀ x : V, IntegrableOn (oneSurvival K x) A) :
    IntegrableOn (fun t => rowMass (phaseRow K a t)) A := by
  simp_rw [phase_mass]
  exact integrable_finsetSum _ (fun x _ => (hA x).const_mul (a x))

omit [DecidableEq V] in
private theorem phase_integral (a : V → ℝ) {A : Set ℝ}
    (hA : ∀ x : V, IntegrableOn (oneSurvival K x) A) :
    (∫ t in A, rowMass (phaseRow K a t)) =
      a ⬝ᵥ (fun x => ∫ t in A, oneSurvival K x t) := by
  simp_rw [phase_mass]
  rw [integral_finsetSum _ (fun x _ => (hA x).const_mul (a x))]
  simp only [dotProduct, integral_const_mul]

private theorem shift_Ici (b : ℝ) : (fun t : ℝ => t + -b) ⁻¹' Ici (0 : ℝ) = Ici b := by
  ext t
  simp only [mem_preimage, mem_Ici]
  constructor <;> intro h <;> linarith

private theorem shifted_integrable (f : ℝ → ℝ) (b : ℝ)
    (hf : IntegrableOn f (Ici 0)) : IntegrableOn (fun t => f (t - b)) (Ici b) := by
  have h := ((measurePreserving_add_right volume (-b)).integrableOn_comp_preimage
    (MeasurableEquiv.addRight (-b)).measurableEmbedding).mpr hf
  simpa only [shift_Ici, Function.comp_def, sub_eq_add_neg] using h

private theorem shifted_integral (f : ℝ → ℝ) (b : ℝ) :
    (∫ t in Ici b, f (t - b)) = ∫ t in Ici (0 : ℝ), f t := by
  have h := (measurePreserving_add_right volume (-b)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (-b)).measurableEmbedding f (Ici 0)
  simpa only [shift_Ici, sub_eq_add_neg] using h

private theorem expected_rec (hK : ∀ x : V, IntegrableOn (oneSurvival K x) (Ici 0))
    (ss : List (Switch V)) (hp : ∀ s ∈ ss, 0 < s.1) (a : V → ℝ) :
    IntegrableOn (survival K ss a) (Ici 0) ∧
      (∫ t in Ici (0 : ℝ), survival K ss a t) = a ⬝ᵥ backwardMean K ss := by
  induction ss generalizing a with
  | nil =>
      exact ⟨phase_integrable K a hK, phase_integral K a hK⟩
  | cons s ss ih =>
      have htail : ∀ z ∈ ss, 0 < z.1 := fun z hz => hp z (List.mem_cons_of_mem _ hz)
      have hd : 0 ≤ s.1 := (hp s (by simp)).le
      have hleft (x : V) : IntegrableOn (oneSurvival K x) (Ico 0 s.1) :=
        (hK x).mono_set Ico_subset_Ici_self
      have hleftEq : EqOn (fun t => rowMass (phaseRow K a t))
          (survival K (s :: ss) a) (Ico 0 s.1) := by
        intro t ht
        simp [survival, liveRow, ht.2]
      have hrightEq : EqOn (fun t => survival K ss (afterSwitch K a s) (t - s.1))
          (survival K (s :: ss) a) (Ici s.1) := by
        intro t ht
        simp [survival, liveRow, not_lt.mpr (show s.1 ≤ t from ht)]
      obtain ⟨hItail, hMtail⟩ := ih htail (afterSwitch K a s)
      have hIleft := (phase_integrable K a hleft).congr_fun hleftEq measurableSet_Ico
      have hIright := (shifted_integrable _ s.1 hItail).congr_fun hrightEq measurableSet_Ici
      have hdj : Disjoint (Ico 0 s.1) (Ici s.1) := by
        rw [Set.disjoint_left]
        exact fun _ h₁ h₂ => h₁.2.not_ge h₂
      constructor
      · rw [← Ico_union_Ici_eq_Ici hd, integrableOn_union]
        exact ⟨hIleft, hIright⟩
      · rw [← Ico_union_Ici_eq_Ici hd,
          setIntegral_union hdj measurableSet_Ici hIleft hIright,
          ← setIntegral_congr_fun measurableSet_Ico hleftEq,
          ← setIntegral_congr_fun measurableSet_Ici hrightEq,
          phase_integral K a hleft, shifted_integral, hMtail]
        let first := fun x => ∫ t in Ico 0 s.1, oneSurvival K x t
        change a ⬝ᵥ first + afterSwitch K a s ⬝ᵥ backwardMean K ss =
          a ⬝ᵥ (fun x => first x + ((K s.1 * resetMatrix s.2) *ᵥ backwardMean K ss) x)
        rw [show afterSwitch K a s = a ᵥ* (K s.1 * resetMatrix s.2) by
          simp [afterSwitch, phaseRow]]
        rw [← Matrix.dotProduct_mulVec]
        simp only [dotProduct, mul_add, Finset.sum_add_distrib]

end ScheduledAbsorption

theorem OMA.solution : type_of% @OMA.S_mo_467097.main := by
  intro V _ _ K hK hc hI ss hp a
  refine ⟨ScheduledAbsorption.live_prefix K ss hp a, ?_,
    ScheduledAbsorption.expected_rec K hI ss hp a⟩
  intro s _
  exact ⟨ScheduledAbsorption.preSwitch_limit K hc s ss a,
    ScheduledAbsorption.absorption_atom K hK ss hp a s⟩
