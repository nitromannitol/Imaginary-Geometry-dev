import IGBlueprint.Lib.N61_3FinFar
import IGBlueprint.Lib.N59_2Fin
import IGBlueprint.Lib.N27_5FinHRTip

/-!
# Node 61.3, `ReadStep`: readings are local

`Ag O g h`: the fields agree on the tests with support in `O`. `read_local`: the reading at a tip only sees the field near the image of the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (LocalRead readsAtTip_iff chart_of_curve cv cv_cont points_half hf)

variable {O : Set ℂ} {g h : HField} {V : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}

/-- The fields agree on `O`. -/
def Ag (O : Set ℂ) (g h : HField) : Prop := ∀ ψ : Test hWin, tsupport (ψ : ℂ → ℝ) ⊆ O → g ψ = h ψ

theorem Ag.symm (h1 : Ag O g h) : Ag O h g := fun ψ hψ => (h1 ψ hψ).symm

theorem pts (hO : IsOpen O) : points (win (H ∩ O)) = H ∩ O := (N59_2Fin.isOpen_uh.inter hO).interior_eq

theorem win_sub (hO : IsOpen O) : win (H ∩ O) ≤ hWin := fun z hz => by
  have h1 : z ∈ points (win (H ∩ O)) := hz
  rw [pts hO] at h1
  exact h1.1

theorem Ag.restr (hO : IsOpen O) (h1 : Ag O g h) : restrictField (win (H ∩ O)) g = restrictField (win (H ∩ O)) h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply (win_sub hO), N2_3R.restrictField_apply (win_sub hO)]
  refine h1 _ ?_
  rw [N2_3.coe_asTest φ (φ.tsupport_subset.trans (win_sub hO))]
  have h2 : tsupport (φ : ℂ → ℝ) ⊆ points (win (H ∩ O)) := φ.tsupport_subset
  rw [pts hO] at h2
  exact h2.trans inter_subset_right

theorem Ag.neg (h1 : Ag O g h) : Ag O (-g) (-h) := fun ψ hψ => by
  show -(g ψ) = -(h ψ)
  rw [h1 ψ hψ]

theorem Ag.pull (hO : IsOpen O) (h1 : Ag O g h) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (H ∩ O)) (ha : ContinuousOn a (points V)) : pullAdd V f a g = pullAdd V f a h := by
  have hm' : MapsTo f (points V) (points (win (H ∩ O))) := by rw [pts hO]; exact hm
  rw [← N25_6Fin.pullAdd_restr hd hi hm' (win_sub hO) ha g, ← N25_6Fin.pullAdd_restr hd hi hm' (win_sub hO) ha h, h1.restr hO]

theorem inv_open (hO : IsOpen O) : IsOpen {z : ℂ | z ≠ 0 ∧ -z⁻¹ ∈ O} := by
  have h1 : ContinuousOn (fun z : ℂ => -z⁻¹) {z | z ≠ 0} := (continuousOn_inv₀.mono fun _ h => h).neg
  exact h1.isOpen_inter_preimage isOpen_ne hO

/-- The outer fields agree on the image. -/
theorem Ag.out (hO : IsOpen O) (h1 : Ag O g h) (k : ℝ) : Ag {z : ℂ | z ≠ 0 ∧ -z⁻¹ ∈ O} (centeredOut k g) (centeredOut k h) := by
  have hO' := inv_open hO
  have hne : ∀ z ∈ points hWin, z ≠ 0 := fun z hz h2 => by
    have h3 : 0 < z.im := hz
    rw [h2] at h3; exact lt_irrefl _ h3
  have hd : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) (points hWin) := fun z hz => ((differentiableAt_inv (hne z hz)).neg).differentiableWithinAt
  have hi : InjOn (fun z : ℂ => -z⁻¹) (points hWin) := fun x _ y _ hxy => inv_injective (neg_injective hxy)
  have hm : MapsTo (fun z : ℂ => -z⁻¹) (points hWin) H := fun z hz => by
    have h3 : 0 < z.im := hz
    show 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h3 (Complex.normSq_pos.2 (hne z hz))
  have ha : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π)) (points hWin) :=
    continuousOn_const.mul ((continuousOn_const.mul (N27_5Fin.arg_contOn.mono fun z hz => ⟨le_of_lt hz, hne z hz⟩)).sub continuousOn_const)
  have hsub := win_sub hO'
  intro ψ hψ
  have hs : tsupport (ψ : ℂ → ℝ) ⊆ win (H ∩ {z : ℂ | z ≠ 0 ∧ -z⁻¹ ∈ O}) := by
    show _ ⊆ points (win _)
    rw [pts hO']; exact subset_inter ψ.tsupport_subset hψ
  have key : ∀ G : HField, G ψ = restrictField (win (H ∩ {z : ℂ | z ≠ 0 ∧ -z⁻¹ ∈ O})) G (asTest _ ψ) := fun G => by
    rw [N2_3R.restrictField_apply hsub]
    congr 1
    refine DFunLike.ext _ _ fun z => ?_
    rw [N4_7.asTest_apply hsub, N2_3.coe_asTest ψ hs]
  rw [key, key]
  unfold centeredOut
  rw [N27_5FinHR.restrict_pull (U := hWin) hsub hd hi hm ha, N27_5FinHR.restrict_pull (U := hWin) hsub hd hi hm ha]
  congr 1
  exact h1.neg.pull hO (hd.mono hsub) (hi.mono hsub) (fun z hz => by
    have h3 : z ∈ points (win (H ∩ {z : ℂ | z ≠ 0 ∧ -z⁻¹ ∈ O})) := hz
    rw [pts hO'] at h3
    exact ⟨hm h3.1, h3.2.2⟩) (ha.mono hsub)

/-- **The reading at a tip is local.** -/
theorem read_local {A : Curve} {v : ℂ} {k : ℝ} {b : Side → ℝ} (hA : A.exposedTip) (h0 : (value A.start).im = 0) (hv : v ∈ H) (hO : IsOpen O)
    (hfin : cv v (value A.finish) ∈ O) (h1 : Ag O g h) (hr : A.coverRead k v g b) : A.coverRead k v h b := by
  obtain ⟨hfr, ε, hε, hR⟩ := (readsAtTip_iff hA.1 h0).1 hr
  refine (readsAtTip_iff hA.1 h0).2 ⟨hfr, ?_⟩
  have cA := chart_of_curve hA.1 h0 hfr
  have him : 0 < (value A.finish).im := by
    obtain ⟨z, hz, e⟩ := hA.2.1
    rw [← e]; exact hz
  have ht : Tendsto (fun z => localCoord (coverOut v) (hf A z)) (𝓝[H] (A.driver : ℂ)) (𝓝 (cv v (value A.finish))) := by
    have h2 := cA.tendsto_real A.driver
    rw [cA.tip] at h2
    exact (cv_cont hv him).tendsto.comp h2
  obtain ⟨ε₁, hε₁, h3⟩ := Metric.mem_nhdsWithin_iff.1 (ht (hO.mem_nhds hfin))
  refine ⟨min ε ε₁, lt_min hε hε₁, ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hR.shrink (min_le_left ε ε₁)
  refine ⟨g1, g2, g3, fun s => ?_⟩
  have hp := points_half A.driver (min ε ε₁)
  have e : coordField (win (ball (A.driver : ℂ) (min ε ε₁) ∩ H)) (fun z => localCoord (coverOut v) (hf A z)) (fun z => coverArgument (hf A z) + A.hydroArg z)
      (chi k) h = coordField (win (ball (A.driver : ℂ) (min ε ε₁) ∩ H)) (fun z => localCoord (coverOut v) (hf A z))
      (fun z => coverArgument (hf A z) + A.hydroArg z) (chi k) g := by
    unfold coordField
    refine h1.symm.pull hO (fun z hz => (differentiableAt_of_deriv_ne_zero (g3.2 z hz).1).differentiableWithinAt) g1 (fun z hz => ⟨g2 hz, ?_⟩)
      (continuousOn_const.mul g3.1)
    rw [hp] at hz
    exact h3 ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  rw [e]
  exact g4 s

end IGBlueprint.Lib.N61_3Fin
