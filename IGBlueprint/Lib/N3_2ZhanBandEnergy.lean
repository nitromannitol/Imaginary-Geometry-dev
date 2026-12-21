import IGBlueprint.Lib.N3_2ZhanBandRemoval
import InteractingSLE.Spec.ZhanGT4.DualSeedFin2Energy

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Girsanov

/-- The bounded actual stopped noise has exactly the energy of the
own-coordinate logarithmic derivative on each positive subinterval,
including the random stopping endpoint. -/
theorem intermediate_noise_energy {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {θ : ℝ≥0→Ω→ℝ}
    (hp : IsStronglyProgressive 𝓕 θ) {C : ℝ} (hb : ∀ u ω,|θ u ω|≤C)
    {σ : ℝ} {L : Ω→ℝ→ℝ} {S : Ω→ℝ≥0}
    (hθ : ∀ u ω,θ u ω=if 0<u ∧ u≤S ω then -σ*L ω u else 0)
    {ε t : ℝ≥0} (hεt : ε≤t) (ω : Ω) :
    quadInt θ t ω-quadInt θ ε ω=
      σ^2*(∫ u in (min ε (S ω):ℝ)..(min t (S ω):ℝ),L ω u^2) := by
  have hi := intervalIntegrable_time (seed_square_progressive hp) (seed_square_bound hb) ω
  have hdiff : quadInt θ t ω-quadInt θ ε ω=∫ u in (ε:ℝ)..t,θ u.toNNReal ω^2 := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε t)
    dsimp only [quadInt]
    linarith only [hh]
  have hz {a b : ℝ≥0} (hab : a≤b) (ha : S ω≤a) : (∫ u in (a:ℝ)..b,θ u.toNNReal ω^2)=0 := by
    calc
      _=∫ _u in (a:ℝ)..b,(0:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with u hu
        rw [uIoc_of_le (show (a:ℝ)≤b from hab)] at hu
        have hno : ¬u.toNNReal≤S ω := by
          rw [Real.toNNReal_le_iff_le_coe]
          exact not_le_of_gt (lt_of_le_of_lt (show (S ω:ℝ)≤a from ha) hu.1)
        simp [hθ,hno]
      _=0 := intervalIntegral.integral_zero
  rw [hdiff]
  by_cases hεS : ε≤S ω
  · have hval {b : ℝ≥0} (hεb : ε≤b) (hbS : b≤S ω) :
        (∫ u in (ε:ℝ)..b,θ u.toNNReal ω^2)=σ^2*(∫ u in (ε:ℝ)..b,L ω u^2) := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with u hu
      rw [uIoc_of_le (show (ε:ℝ)≤b from hεb)] at hu
      have hu0 : 0<u := ε.coe_nonneg.trans_lt hu.1
      have huS : u.toNNReal≤S ω := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hbS)
      simp only [hθ,Real.toNNReal_pos.2 hu0,huS,and_self,ite_true,Real.coe_toNNReal _ hu0.le,mul_pow,neg_sq]
    rw [min_eq_left hεS]
    by_cases htS : t≤S ω
    · rw [min_eq_left htS];exact hval hεt htS
    · have hSt := le_of_not_ge htS
      have hs := intervalIntegral.integral_add_adjacent_intervals (hi ε (S ω)) (hi (S ω) t)
      rw [hz hSt le_rfl,add_zero] at hs
      rw [←hs,min_eq_right hSt]
      exact hval hεS le_rfl
  · have hSε := le_of_not_ge hεS
    rw [min_eq_right hSε,min_eq_right (hSε.trans hεt),intervalIntegral.integral_same,mul_zero]
    exact hz hεt hSε

end IGBlueprint.Lib.N3_2
