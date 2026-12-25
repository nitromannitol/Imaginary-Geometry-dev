import MoT.S03A9BF
import MoT.S03A9A

/-!
# A9b, part G: the two references and the two parts of the statement
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A9B

open MoT.Anc MoT.S03F1 MoT.S03F2 MoT.S03A1B MoT.S03A1A MoT.S03A2 MoT.S03A5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {γ p : ℝ}

theorem ball_real_zero (r : ℝ) : Metric.ball ((0 : ℝ) : ℂ) r = Metric.ball 0 r := by rw [Complex.ofReal_zero]

theorem ref_kernel (Z : Ω → Fld (ballW ((0 : ℝ) : ℂ) 1)) (hz : LQGMetric.IsZeroBoundaryGFF (ballW ((0 : ℝ) : ℂ) 1) Z P) :
    IsGauss (ballW ((0 : ℝ) : ℂ) 1) (bulkKer fun z w => -zbg ((0 : ℝ) : ℂ) 1 z w) P Z := by
  have eK : bulkKer (fun z w => -zbg ((0 : ℝ) : ℂ) 1 z w) = zbK ((0 : ℝ) : ℂ) 1 := by
    funext z w; rw [zbK_eq]; unfold bulkKer; ring
  rw [eK]; exact zb_gauss hz

theorem ref_sub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ points (ballW ((0 : ℝ) : ℂ) 1) := fun z hz => by
  refine mem_ballWin.2 ?_
  rw [Complex.ofReal_zero]
  linarith [mem_closedBall_iff_norm.1 hz]

theorem ref_cont : Cont2 (fun z w => -zbg ((0 : ℝ) : ℂ) 1 z w) (points (ballW ((0 : ℝ) : ℂ) 1)) :=
  zbg_cont (A := points (ballW ((0 : ℝ) : ℂ) 1)) (f := fun z => z) continuous_id (fun _ hz => mem_ballWin.1 hz) fun _ hz => mem_ballWin.1 hz

theorem ref_vague (hγ : γ ∈ Ioo 0 2) (Z : Ω → Fld (ballW ((0 : ℝ) : ℂ) 1))
    (hz : LQGMetric.IsZeroBoundaryGFF (ballW ((0 : ℝ) : ℂ) 1) Z P) :
    ∀ᵐ ω ∂P, QuantumZipper.IsVagueLimitOn (points (ballW ((0 : ℝ) : ℂ) 1)) (areaSeq γ (Z ω)) (qArea γ (Z ω)) := by
  filter_upwards [(S03A1B.fields_area hγ).1 _ 1 Z hz] with ω h using h.lim

theorem area_ref_dat (hγ : γ ∈ Ioo 0 2) (Z : Ω → Fld (ballW ((0 : ℝ) : ℂ) 1))
    (hz : LQGMetric.IsZeroBoundaryGFF (ballW ((0 : ℝ) : ℂ) 1) Z P) :
    Dat (areaS γ) volume P Z (fun ω => qArea γ (Z ω)) (Metric.closedBall 0 (1 / 2)) ((areaS γ).lam ^ 2 * (1 + 0)) :=
  area_dat ref_cont (ref_kernel Z hz) hz.measurable (ref_vague hγ Z hz) (isCompact_closedBall _ _) ref_sub

/-- The reference for the area. -/
theorem area_ref (hγ : γ ∈ Ioo 0 2) (hp : 0 < p) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Window) (Z : Ω → Fld W),
    Dat (areaS γ) volume P Z (fun ω => qArea γ (Z ω)) (Metric.closedBall 0 (1 / 2)) ((areaS γ).lam ^ 2 * (1 + 0)) ∧
      ∫⁻ ω, qArea γ (Z ω) (Metric.ball 0 (1 / 2)) ^ (-p) ∂P < ⊤ := by
  obtain ⟨Ω, _, P, Z, hZ⟩ := exists_ref
  have hm := (S03A9A.central_mass hγ hp Ω _ P).1 _ 1 Z one_pos hZ
  simp only [ball_real_zero] at hm
  exact ⟨Ω, _, P, _, Z, area_ref_dat hγ Z (S03S2.gff_iff_zb.1 hZ).2, hm⟩

/-- The reference for the length. -/
theorem edge_ref (hγ : γ ∈ Ioo 0 2) (hp : 0 < p) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Window) (Z : Ω → Fld W)
    (I : Set ℝ), Dat (edgeS γ) volume P Z (fun ω => edgeLen γ I (Z ω)) (Metric.closedBall 0 (1 / 2)) ((edgeS γ).lam ^ 2 * (1 + 1)) ∧
      ∫⁻ ω, edgeLen γ I (Z ω) (Metric.ball 0 (1 / 2)) ^ (-p) ∂P < ⊤ := by
  obtain ⟨Ω, _, P, Z, hZ⟩ := exists_ref
  have hz := (S03S2.gff_iff_zb.1 hZ).2
  have hm := (S03A9A.central_mass hγ hp Ω _ P).2 0 1 Z one_pos hZ
  have hst : MapsTo star (points (ballW ((0 : ℝ) : ℂ) 1)) (points (ballW ((0 : ℝ) : ℂ) 1)) := fun z hz =>
    mem_ballWin.2 (by rw [norm_star_sub_real]; exact mem_ballWin.1 hz)
  have mE : Measurable fun ω => evenFld (halfBallW 0 1) (Z ω) :=
    (measurable_evenFld hst (inf_le_left : halfBallW 0 1 ≤ ballW ((0 : ℝ) : ℂ) 1)).comp hz.measurable
  have hE : IsMixed 0 1 P fun ω => evenFld (halfBallW 0 1) (Z ω) := ⟨mE, Ω, _, P, Z, hz, rfl⟩
  have hin : ∀ z ∈ points (halfBallW 0 1) ∪ onLine (Ioo (0 - 1) (0 + 1)), ‖z - (0 : ℝ)‖ < 1 := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact (mem_half.1 hz).1
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have eK : edgeKer (fun z w => -zbg ((0 : ℝ) : ℂ) 1 z w + -zbg ((0 : ℝ) : ℂ) 1 z (star w)) =
      fun z w => zbK ((0 : ℝ) : ℂ) 1 z w + zbK ((0 : ℝ) : ℂ) 1 z (star w) := by
    funext z w; rw [zbK_eq, zbK_eq]; unfold edgeKer kerH; ring_nf
  have hG : IsGauss (halfBallW 0 1) (edgeKer fun z w => -zbg ((0 : ℝ) : ℂ) 1 z w + -zbg ((0 : ℝ) : ℂ) 1 z (star w)) P
      fun ω => evenFld (halfBallW 0 1) (Z ω) := by rw [eK]; exact mixed_gauss hE
  have hV : ∀ᵐ ω ∂P, EdgeEvent γ (Ioo (0 - 1) (0 + 1)) (evenFld (halfBallW 0 1) (Z ω)) := ((S03A1B.fields_edge hγ).2.1 0 1 _ hE).1
  have hg : Cont2 (fun z w => -zbg ((0 : ℝ) : ℂ) 1 z w + -zbg ((0 : ℝ) : ℂ) 1 z (star w))
      (points (halfBallW 0 1) ∪ onLine (Ioo (0 - 1) (0 + 1))) :=
    (zbg_cont continuous_id hin hin).add (zbg_cont continuous_star hin fun z hz => by rw [norm_star_sub_real]; exact hin z hz)
  have hsub : Metric.closedBall (0 : ℝ) (1 / 2) ⊆ Ioo (0 - 1) (0 + 1) := by
    rw [← Real.ball_eq_Ioo]; exact Metric.closedBall_subset_ball (by norm_num)
  refine ⟨Ω, _, P, _, fun ω => evenFld (halfBallW 0 1) (Z ω), Ioo (0 - 1) (0 + 1), edge_dat (flat_half 0 1) hg hG mE
    (hV.mono fun ω h => h.lim) (isCompact_closedBall _ _) hsub, ?_⟩
  rw [Real.ball_eq_Ioo 0 (1 / 2)]
  exact hm

theorem area_part (hγ : γ ∈ Ioo 0 2) (hp : 0 < p) (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)) (hg : Cont2 g (points U))
    (hG : IsGaussField U (bulkKer g) μ) (hμ : LocGFF U μ) (K : Set ℂ) (hKU : K ⊆ points U) (hK : IsCompact K) :
    ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀,
      ∫⁻ h, qArea γ h (Metric.ball z r) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  obtain ⟨Ω, _, P, W, Z, H', hm⟩ := area_ref hγ hp
  have H := area_dat (γ := γ) (h := fun h : Fld U => h) hg (isGauss_id.2 hG) measurable_id
    ((area_class hγ U μ hμ).mono fun h hh => hh.self.lim) hK.cthickening hδU
  exact finish (F := fun z r => ∫⁻ h, qArea γ h (Metric.ball z r) ^ (-p) ∂μ) hδ subset_rfl hm (ball_bound hp H H')

theorem edge_part (hγ : γ ∈ Ioo 0 2) (hp : 0 < p) (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)) (hJ : FlatEdge U J)
    (hg : Cont2 g (points U ∪ onLine J)) (hG : IsGaussField U (edgeKer g) μ) (hμ : LocGFFEdge U J μ) (K : Set ℝ) (hKJ : K ⊆ J)
    (hK : IsCompact K) : ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, ∀ r ∈ Ioo 0 r₀,
      ∫⁻ h, edgeLen γ J h (Ioo (x - r) (x + r)) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hJ.1 hKJ
  obtain ⟨Ω, _, P, W, Z, I, H', hm⟩ := edge_ref hγ hp
  have H := edge_dat (γ := γ) (h := fun h : Fld U => h) hJ hg (isGauss_id.2 hG) measurable_id
    ((edge_class hγ U J μ hJ hμ).mono fun h hh => hh.self.lim) hK.cthickening hδU
  have R := finish (F := fun z r => ∫⁻ h, edgeLen γ J h (Metric.ball z r) ^ (-p) ∂μ) hδ subset_rfl hm (ball_bound hp H H')
  simpa only [Real.ball_eq_Ioo] using R

end MoT.S03A9B
