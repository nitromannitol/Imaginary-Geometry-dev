import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.Lib.PrintedR4AGoSheet
import IGBlueprint.Lib.N35_1Inversion
import IGBlueprint.Lib.N27_5DrawRows
import IGBlueprint.Lib.N43_1FinCut

/-!
# The lines off the cone point of the singular field

The field moved to the cone point is a free field with the moved mean, so almost surely the off cone
lines from a countable family of regular points are all regular continuations.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped Classical NNReal ENNReal ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint.Lib InteractingSLE LQGMetric

theorem moved_data {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {z : ℂ} (hz : 0 < z.im) :
    properData (around hWin z) (fun w => m (w + z) + 0) := by
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hb : (Background.proper hWin m).valid := Or.inl ⟨hHG, hHt, hm, rfl⟩
  exact N25_1.properData_around hb hHc hHt (show z ∈ points hWin from hz) 0

theorem moved_fits {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {z : ℂ} (hz : 0 < z.im) (p : Seed) :
    (Background.proper (around hWin z) (fun w => m (w + z))).fits p := by
  obtain ⟨h1, h2, -, h4, h5⟩ := moved_data hm hz
  simp only [add_zero] at h5
  exact ⟨Or.inl ⟨h1, h4, h5, rfl⟩, h2, fun h => absurd h h4⟩

/-- Moving a free field on the half plane to the cone point moves its mean. -/
theorem map_moved_gffLaw {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {z : ℂ} (hz : 0 < z.im) :
    (gffLaw hWin m).map (moveField (around hWin z) z 0) =
      gffLaw (around hWin z) (fun w => m (w + z)) := by
  obtain ⟨hHG, hHt, -, -⟩ := N43_1Fin.half_greenian
  obtain ⟨hVG, -, -, -, h5⟩ := moved_data hm hz
  simp only [add_zero] at h5
  have hV : ∀ w ∈ points (around hWin z), w + z ∈ points hWin := fun w hw =>
    N25_1Fin.mem_around.1 hw
  have hmc : LocallyIntegrableOn m (points hWin) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn hWin.isOpen.measurableSet
  have hmc' : LocallyIntegrableOn (fun w => m (w + z)) (points (around hWin z)) :=
    (N25_2.continuousOn_of_harmonic h5).locallyIntegrableOn
      (around hWin z).isOpen.measurableSet
  have hadd : ∀ T : Fld hWin, moveField (around hWin z) z 0 (T + regular hWin m) =
      moveField (around hWin z) z 0 T + regular (around hWin z) (fun w => m (w + z)) := by
    intro T
    refine N25_2.fld_ext fun φ => ?_
    have e : ∀ S : Fld (around hWin z), (S + regular (around hWin z) (fun w => m (w + z))) φ =
        S φ + regular (around hWin z) (fun w => m (w + z)) φ := fun _ => rfl
    rw [e, N28_2Fin.moveField_apply hV, N28_2Fin.moveField_apply hV]
    have e' : (T + regular hWin m) (N28_2Fin.bk z hV φ) =
        T (N28_2Fin.bk z hV φ) + regular hWin m (N28_2Fin.bk z hV φ) := rfl
    rw [e', N25_2.regular_apply hmc, N25_2.regular_apply hmc', zero_mul, add_zero, add_zero]
    congr 1
    rw [← integral_add_right_eq_self
      (fun u => m u * (N28_2Fin.bk z hV φ) u) z]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    show m (u + z) * (N28_2Fin.bk z hV φ) (u + z) = m (u + z) * φ u
    rw [N28_2Fin.bk_apply, add_sub_cancel_right]
  have hmeas : Measurable (moveField (U := hWin) (around hWin z) z 0) :=
    N25_1.measurable_moveField z 0 hV
  rw [N35_1.gffLaw_eq_map_regular hHG.2 hmc, N35_1.gffLaw_eq_map_regular hVG.2 hmc',
    ← N27_5.map_moveField_gffLaw z 0 hHG.2 hVG.2
      (by
        ext w
        exact N25_1Fin.mem_around),
    Measure.map_map hmeas (N25_2.measurable_add_fld _),
    Measure.map_map (N25_2.measurable_add_fld _) hmeas]
  congr 1
  funext T
  exact hadd T

theorem flow_good {κ α β : ℝ} (hk : flowing κ) (hα : -chi κ < α) : (Seed.flow κ α β).good := by
  refine ⟨hk.1, ?_⟩
  have h1 : (Seed.flow κ α β).A = α := flow_A hk.1
  have h2 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
  have h3 : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hk.1.le
  have h4 : 0 < Real.sqrt κ := Real.sqrt_pos.2 hk.1
  show -2 < 2 - κ + fullTurn * α / lam κ
  have h5 : fullTurn * α / lam κ = 2 * α * Real.sqrt κ := by
    simp only [InteractingSLE.sleLambda, fullTurn]
    have := Real.pi_ne_zero
    field_simp
  have h6 : chi κ * Real.sqrt κ = 2 - κ / 2 := by
    simp only [QuantumZipper.chiC]
    field_simp
    rw [Real.sq_sqrt hk.1.le]
  have h7 := mul_lt_mul_of_pos_right hα h4
  rw [neg_mul, h6] at h7
  rw [h5]
  linarith

/-- **The off cone lines of the singular field are regular continuations.** -/
theorem ae_offLines {κ α β θ : ℝ} (hk : flowing κ) (hα : -chi κ < α) {b : Steps} (hb : b.valid)
    {z : ℂ} (hz : 0 < z.im) (u : ℕ → ℂ) (hu : ∀ i, Complex.exp (u i) ∈ points (around hWin z))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) (hh : Measurable h)
    (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z))) :
    let p := Seed.flow κ α β
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ ω ∂P, ∀ i,
      (offGraph moved p (u i) (θ * chi κ) (moveField (around hWin z) z 0 (h ω))).continuation p
        (u i) (θ * chi κ) (moveField (around hWin z) z 0 (h ω)) := by
  intro p moved
  have hm := harmonic_mirrorMean hb α β hz
  have hp : p.good := flow_good hk hα
  have hfit : moved.fits p := moved_fits hm hz p
  have h0 : (0 : ℂ) ∈ points moved.U := (moved_data hm hz).2.2.1
  have hV : ∀ w ∈ points (around hWin z), w + z ∈ points hWin := fun w hw =>
    N25_1Fin.mem_around.1 hw
  have hmeas : Measurable (moveField (U := hWin) (around hWin z) z 0) :=
    N25_1.measurable_moveField z 0 hV
  have hmlaw : moved.law = (P.map h).map (moveField (around hWin z) z 0) := by
    have e : moved.law = gffLaw (around hWin z) (fun w => mirrorMean b α β z (w + z)) :=
      ite_eq_right (moved_data hm hz).2.2.2.1
    rw [e, hlaw.2, map_moved_gffLaw hm hz]
  refine ae_all_iff.2 fun i => ?_
  have h1 := ((IGBlueprint.n29_12 moved p (u i) (θ * chi κ) hp hk.2 hfit h0 (hu i)).1).2
  rw [hmlaw] at h1
  have h2 := ae_of_ae_map hmeas.aemeasurable h1
  exact (ae_of_ae_map hh.aemeasurable h2).mono fun _ h => h.1

end IGBlueprint.PrintedIV.R4A
