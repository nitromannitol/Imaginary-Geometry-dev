import MoT.S11C3J
import MoT.S11C1

/-!
# 11.C3, part K: the law of the two fields

`law_two`: in the limit law the fields in the normalized charts of the two pieces are independent wedges of weights `w` and `2` in their unit
charts. The zooms at the two roots converge to these wedges (11.P2); at a finite height they are carried by small transitions into the fields of the
pieces, which converge by 11.T.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical NNReal ENNReal

namespace MoT.S11C3

open Anc Sk11 S11ZA2 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} {y : Ω → ℝ}

/-- An event which does not meet the samples with exact identities has small probability at the random height. -/
theorem finite_late (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    {E : Set (Ω × ℝ)} (hE : NullMeasurableSet E (P.prod volume))
    (h : ∀ ω b p, SlitGeom (S ω) (y ω) → SlitLen γ w σ (S ω) (G ω) → ZoomExact γ w σ (y ω) (S ω) (G ω) b p → (ω, b) ∉ E) :
    Tendsto (fun N : ℝ => (P.prod (heightLaw N)) E) atTop (𝓝 0) := by
  have := hS.field.prob
  refine late_event hE ?_
  filter_upwards [hy, S11S4.slit_len hγ hw hS, S11C1.exact_identities hγ hw hS (root_facts hy)] with ω h1 h2 h3
  filter_upwards [h3] with b ⟨p, h4⟩
  exact h ω b p h1 h2 h4

/-- A small transition is close to the identity in the sense of `oscillation`. -/
theorem small_osc {ρ : ℝ} {ψ : ℂ → ℂ} (h : Small ρ ψ) (h32 : 32 ≤ ρ) {m : ℕ} (h1 : 4 * (m : ℝ) ≤ ρ) (h2 : 32 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ ρ) :
    ∀ z ∈ H, ‖z‖ ≤ m → ‖ψ z - z‖ ≤ 1 / ((m : ℝ) + 1) := by
  intro z _ hz
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hz0 := norm_nonneg z
  refine (h.2 h32 z (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith), one_mul]
  refine le_trans ?_ h2
  have h3 : 32 * ‖z‖ * (1 + ‖z‖) ≤ 32 * m * (1 + m) := by gcongr
  calc 32 * ‖z‖ * (1 + ‖z‖) * ((m : ℝ) + 1) ≤ 32 * m * (1 + m) * ((m : ℝ) + 1) := by gcongr
    _ = _ := by ring

theorem norm_two (a b : ℝ) : ‖cis a * cis b‖ ≤ 1 := by rw [norm_mul, S03F1.norm_cis, S03F1.norm_cis, one_mul]

theorem two_close (a a' b b' : ℝ) : ‖cis a * cis b - cis a' * cis b'‖ ≤ |a - a'| + |b - b'| := by
  have e : cis a * cis b - cis a' * cis b' = (cis a - cis a') * cis b + cis a' * (cis b - cis b') := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, S03F1.norm_cis, mul_one]; exact S03F1.norm_cis_sub_le _ _
  · rw [norm_mul, S03F1.norm_cis, one_mul]; exact S03F1.norm_cis_sub_le _ _

variable {𝒢 : Set Curve} (K : Pick γ 𝒢)

/-- The field of the piece on the side `s` in its normalized chart. -/
def Pick.XI (s : Side) (x : HField × Curve) : HField := K.X s (nrmI γ x.1 s) x

theorem Pick.measurable_XI (s : Side) : Measurable (K.XI s) := by
  have h1 : Measurable fun x : HField × Curve => (nrmI γ x.1 s, x) := ((measurable_nrmI γ s).comp measurable_fst).prodMk measurable_id
  have h2 := (K.measurable_X s).comp h1
  exact h2

/-- The two characters of the two fields, read on the event `Ev`. -/
def chr (ρ R : ℝ) (φ φ' : HTest) : HField × Curve → ℂ :=
  (K.Ev ρ R).indicator fun x => cis (K.X .left (nrm γ R x.1 .left) x φ) * cis (K.X .right (nrm γ R x.1 .right) x φ')

theorem measurable_chr (h𝒢 : MeasurableSet 𝒢) (ρ R : ℝ) (φ φ' : HTest) : Measurable (chr K ρ R φ φ') :=
  (((meas_cis φ).comp (K.measurable_X' .left R)).mul ((meas_cis φ').comp (K.measurable_X' .right R))).indicator (K.measurable_Ev h𝒢 ρ R)

theorem norm_chr (ρ R : ℝ) (φ φ' : HTest) (x : HField × Curve) : ‖chr K ρ R φ φ' x‖ ≤ 1 := by
  unfold chr
  by_cases h : x ∈ K.Ev ρ R
  · rw [indicator_of_mem h]; exact norm_two _ _
  · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one

theorem chr_local (h𝒢 : GoodSet γ w 𝒢) {ρ R : ℝ} (hR : 0 < R) {φ φ' : HTest} (hφ : tsupport φ ⊆ Metric.ball 0 ρ) (hφ' : tsupport φ' ⊆ Metric.ball 0 ρ)
    (x x' : HField × Curve) (h : nearC R x = nearC R x') : chr K ρ R φ φ' x = chr K ρ R φ φ' x' := by
  obtain ⟨g, c⟩ := x
  obtain ⟨g', c'⟩ := x'
  obtain ⟨hg, rfl⟩ := Prod.mk.inj h
  have hg : near R g = near R g' := hg
  unfold chr
  by_cases hx : (g, c) ∈ K.Ev ρ R
  · have hx' := Pick.ev_near hx hg
    obtain ⟨η, hη, hpar⟩ := h𝒢.par c hx.1
    rw [indicator_of_mem hx, indicator_of_mem hx']
    show cis (K.X .left (nrm γ R g .left) (g, c) φ) * cis (K.X .right (nrm γ R g .right) (g, c) φ') =
      cis (K.X .left (nrm γ R g' .left) (g', c) φ) * cis (K.X .right (nrm γ R g' .right) (g', c) φ')
    rw [near_apply (Pick.ev_X hx hR hη hpar hg .left) hφ, near_apply (Pick.ev_X hx hR hη hpar hg .right) hφ']
  · have hx' : (g', c) ∉ K.Ev ρ R := fun h' => hx (Pick.ev_near h' hg.symm)
    rw [indicator_of_notMem hx, indicator_of_notMem hx']

/-- The exceptional sets of `oscillation` have small probability. -/
theorem pick_level {μ : Measure HField} [IsProbabilityMeasure μ] {B : ℕ → Set HField} (hm : ∀ n, MeasurableSet (B n)) (ha : Antitone B)
    (he : ⋂ n, B n = ∅) {d : ℝ≥0∞} (hd : 0 < d) : ∃ n, μ (B n) < d := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hm n).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at h
  exact (h.eventually (gt_mem_nhds hd)).exists

theorem exists_radius (φ φ' : HTest) : ∃ r : ℝ, 0 < r ∧ tsupport φ ⊆ Metric.ball 0 r ∧ tsupport φ' ⊆ Metric.ball 0 r := by
  obtain ⟨r, hr⟩ := (φ.hasCompactSupport.isBounded).subset_ball 0
  obtain ⟨r', hr'⟩ := (φ'.hasCompactSupport.isBounded).subset_ball 0
  exact ⟨max 1 (max r r'), lt_of_lt_of_le one_pos (le_max_left _ _),
    hr.trans (Metric.ball_subset_ball ((le_max_left _ _).trans (le_max_right _ _))),
    hr'.trans (Metric.ball_subset_ball ((le_max_right _ _).trans (le_max_right _ _)))⟩

end MoT.S11C3
