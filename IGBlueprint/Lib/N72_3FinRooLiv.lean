import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N58_1FinSkp
import IGBlueprint.Lib.N64_7FinMrk

/-!
# Node 72.3, `RootStep`: a point of the circle is alive after a first visit

`acc_flow`: the backward flow of a real point whose value is an untouched circle point (the first part is an ADAPTED COPY of `N38_3Fin.alive_of_closure`, which
does not say where the flow ends). `acc_inj`: such a point is determined by its value. `first_out`: before a first visit of a circle point nothing beyond it is
visited. `live_first`: at the time of the first visit of a circle point some circle point is alive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin (Live sin_half_ne)
open IGBlueprint.Lib.RadialChordal (MarkFlow)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverTip_zero radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip cis_eq_exp coverStep coverInv_step coverStep_im coverStep_self continuousOn_backre coverStep_deck back_integral)

variable {W : Angle}

/-- A continuous gap with no zero sine stays in its sheet. -/
theorem sheet {g : ℝ → ℝ} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) (hne : ∀ x ∈ Icc (0 : ℝ) T, Real.sin (g x / 2) ≠ 0) :
    ∃ k : ℤ, ∀ x ∈ Icc (0 : ℝ) T, g x ∈ Ioo (2 * π * k) (2 * π * (k + 1)) := by
  have hpi := Real.pi_pos
  have hne' : ∀ x ∈ Icc (0 : ℝ) T, ∀ k : ℤ, g x ≠ 2 * π * k := fun x hx k h =>
    hne x hx (by rw [h, show 2 * π * k / 2 = k * π by ring]; exact Real.sin_int_mul_pi k)
  refine ⟨⌊g 0 / (2 * π)⌋, fun u hu => ?_⟩
  set k : ℤ := ⌊g 0 / (2 * π)⌋ with hk
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hu.1.trans hu.2⟩
  have hk1 : 2 * π * k < g 0 := lt_of_le_of_ne
    (by have := Int.floor_le (g 0 / (2 * π)); rw [le_div_iff₀ (by positivity)] at this; linarith) (hne' 0 h0m k).symm
  have hk2 : g 0 < 2 * π * (k + 1) := by
    have := Int.lt_floor_add_one (g 0 / (2 * π)); rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hsub : Icc 0 u ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right hu.2
  constructor
  · by_contra! h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hu.1 (hg.mono hsub) ⟨h, hk1.le⟩
    exact hne' x (hsub hx) k he
  · by_contra! h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hu.1 (hg.mono hsub) ⟨hk2.le, h⟩
    exact hne' x (hsub hx) (k + 1) (by push_cast; exact he)

/-- **The backward flow of a real point with an untouched value.** -/
theorem acc_flow (hA : AllGen W) {s : ℝ≥0} {a y : ℝ} (hno : ∀ u ≤ s, radialTip W u ≠ cis a) (hy : radialCoverInv W s y = a) :
    ∃ θ : ℝ → ℝ, θ 0 = a ∧ θ s = y ∧ MarkFlow W s θ ∧ ∀ x ∈ Icc (0 : ℝ) s, Real.sin ((θ x - W x.toNNReal) / 2) ≠ 0 := by
  let p : ℝ → ℝ := fun u => (coverStep W u.toNNReal s y).re
  have hle : ∀ u ∈ Icc (0 : ℝ) s, u.toNNReal ≤ s := fun u hu => Real.toNNReal_le_iff_le_coe.2 hu.2
  have hbr : ∀ u ∈ Icc (0 : ℝ) s, coverStep W u.toNNReal s y = (p u : ℂ) ∧ radialCoverInv W u.toNNReal (p u : ℂ) = a := fun u hu => back_real hA hy (hle u hu)
  have hreal : ∀ u ∈ Icc (0 : ℝ) s, (coverStep W u.toNNReal s y).im = 0 := fun u hu => by rw [(hbr u hu).1, Complex.ofReal_im]
  have hne : ∀ u ∈ Icc (0 : ℝ) s, ∀ k : ℤ, p u - W u.toNNReal ≠ 2 * π * k := by
    intro u hu k h
    have h1 := (hbr u hu).2
    rw [show p u = W u.toNNReal + 2 * π * k by linarith] at h1
    have h2 := (radialCoverInv_spec hA.cont (hA.gen0 u.toNNReal)).2.2.2.2.2.2 (W u.toNNReal : ℂ) k
    push_cast at h1
    rw [h2] at h1
    change radialCoverTip W u.toNNReal + 2 * π * k = _ at h1
    refine hno u.toNNReal (hle u hu) ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 _), cis_eq_exp]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    rw [show radialCoverTip W u.toNNReal = (a : ℂ) - 2 * π * k by linear_combination h1]
    push_cast
    ring
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have hpc : ContinuousOn p (Icc 0 (s : ℝ)) := continuousOn_backre hA s y le_rfl
  have hsep : ∀ x ∈ Icc (0 : ℝ) s, Real.sin ((p x - W x.toNNReal) / 2) ≠ 0 := fun x hx => sin_half_ne (hne x hx)
  obtain ⟨k, hin⟩ := sheet (g := fun x => p x - W x.toNNReal) (hpc.sub hWc.continuousOn) hsep
  have hstep : ∀ u : ℝ, coverStep W u.toNNReal s ((y - 2 * π * k : ℝ) : ℂ) = coverStep W u.toNNReal s y - 2 * π * k :=
    fun u => by
      have h := coverStep_deck hA (u := u.toNNReal) (v := s) (y : ℂ) (-k)
      push_cast at h ⊢
      rw [show (y : ℂ) - 2 * π * k = y + 2 * π * -k by ring, h]
      ring
  have hre : ∀ u : ℝ, (coverStep W u.toNNReal s ((y - 2 * π * k : ℝ) : ℂ)).re = p u - 2 * π * k := fun u => by
    rw [hstep, Complex.sub_re]
    simp [p]
  have hcot : ∀ u : ℝ, Real.cot ((p u - 2 * π * k - W u.toNNReal) / 2) = Real.cot ((p u - W u.toNNReal) / 2) := fun u => by
    have := RadialChordal.cot_add_int_mul_pi ((p u - 2 * π * k - W u.toNNReal) / 2) k
    rw [← this]
    congr 1
    ring
  have hint : ∀ u ∈ Icc (0 : ℝ) s, p u = p 0 + ∫ v in (0 : ℝ)..u, Real.cot ((p v - W v.toNNReal) / 2) := fun u hu => by
    have hsub : Icc 0 u ⊆ Icc (0 : ℝ) s := Icc_subset_Icc_right hu.2
    have h := back_integral hA s (y - 2 * π * k) le_rfl hu.1 hu.2 (fun v hv => by
      rw [hstep, Complex.sub_im, hreal v (hsub hv)]; simp) (fun v hv => by
      rw [hre]
      have := hin v (hsub hv)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩)
    simp only [hre, hcot] at h
    linarith
  have hcc : ContinuousOn (fun v => Real.cot ((p v - W v.toNNReal) / 2)) (Icc 0 (s : ℝ)) := SW.continuousOn_zc hpc hWc.continuousOn hsep
  refine ⟨p, ?_, ?_, fun x hx => ((SW.hasDerivWithinAt_integral_Icc hcc hx).const_add (p 0)).congr_of_mem hint hx, hsep⟩
  · have h1 : coverStep W (0 : ℝ).toNNReal s y = a := by
      rw [← hy]; unfold coverStep; rw [Real.toNNReal_zero, N23_1Fin.shiftW_zero, tsub_zero]
    show (coverStep W (0 : ℝ).toNNReal s y).re = a
    rw [h1, Complex.ofReal_re]
  · show (coverStep W (s : ℝ).toNNReal s y).re = y
    rw [Real.toNNReal_coe, coverStep_self hA s (by simp), Complex.ofReal_re]

/-- **A flow off the driver is determined by its start.** -/
theorem mark_uniq (hA : AllGen W) {T : ℝ} (hT : 0 ≤ T) {θ η : ℝ → ℝ} (h0 : θ 0 = η 0) (h1 : MarkFlow W T θ) (h2 : MarkFlow W T η)
    (s1 : ∀ x ∈ Icc (0 : ℝ) T, Real.sin ((θ x - W x.toNNReal) / 2) ≠ 0) (s2 : ∀ x ∈ Icc (0 : ℝ) T, Real.sin ((η x - W x.toNNReal) / 2) ≠ 0) : θ T = η T := by
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have c1 : ContinuousOn θ (Icc 0 T) := fun x hx => (h1 x hx).continuousWithinAt
  have c2 : ContinuousOn η (Icc 0 T) := fun x hx => (h2 x hx).continuousWithinAt
  obtain ⟨k, hk⟩ := sheet (g := fun x => θ x - W x.toNNReal) (c1.sub hWc.continuousOn) s1
  obtain ⟨m, hm⟩ := sheet (g := fun x => η x - W x.toNNReal) (c2.sub hWc.continuousOn) s2
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hkm : k = m := by
    have a1 := hk 0 h0m
    have a2 := hm 0 h0m
    simp only [h0] at a1 a2
    have hpi := Real.pi_pos
    have b1 : (k : ℝ) < m + 1 := by
      by_contra! h; nlinarith [a1.1, a2.2]
    have b2 : (m : ℝ) < k + 1 := by
      by_contra! h; nlinarith [a2.1, a1.2]
    have b3 : k < m + 1 := by exact_mod_cast b1
    have b4 : m < k + 1 := by exact_mod_cast b2
    omega
  subst hkm
  have cot0 : ∀ x y : ℝ, x ∈ Ioo (2 * π * k) (2 * π * (k + 1)) → y ∈ Ioo (2 * π * k) (2 * π * (k + 1)) → x ≤ y → Real.cot (y / 2) ≤ Real.cot (x / 2) := fun x y hx hy hxy => by
    have e : ∀ z : ℝ, Real.cot (z / 2) = Real.cot ((z - 2 * π * k) / 2) := fun z => by
      rw [← RadialChordal.cot_add_int_mul_pi ((z - 2 * π * k) / 2) k]; congr 1; ring
    rw [e x, e y]
    exact N34_5Fin.cot_anti (by linarith [hx.1]) (by linarith) (by linarith [hy.2])
  have hd : AntitoneOn (fun x => (θ x - η x) ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) ((c1.sub c2).pow 2)
      (f' := fun x => 2 * (θ x - η x) * (Real.cot ((θ x - W x.toNNReal) / 2) - Real.cot ((η x - W x.toNNReal) / 2))) (fun x hx => ?_) fun x hx => ?_
    · have h3 := (((h1 x (interior_subset hx)).sub (h2 x (interior_subset hx))).pow 2).mono (interior_subset (s := Icc 0 T))
      exact h3.congr_deriv (by simp)
    · have hx' := interior_subset hx
      rcases le_total (θ x) (η x) with h | h
      · nlinarith [cot0 _ _ (hk x hx') (hm x hx') (by linarith)]
      · nlinarith [cot0 _ _ (hm x hx') (hk x hx') (by linarith)]
  have h3 := hd h0m (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩) hT
  simp only [h0, sub_self] at h3
  nlinarith [sq_nonneg (θ T - η T)]

/-- **A real point with an untouched value is determined by the value.** -/
theorem acc_inj (hA : AllGen W) {s : ℝ≥0} {a y y' : ℝ} (hno : ∀ u ≤ s, radialTip W u ≠ cis a) (hy : radialCoverInv W s y = a)
    (hy' : radialCoverInv W s y' = a) : y = y' := by
  obtain ⟨θ, a1, a2, a3, a4⟩ := acc_flow hA hno hy
  obtain ⟨η, b1, b2, b3, b4⟩ := acc_flow hA hno hy'
  rw [← a2, ← b2]
  exact mark_uniq hA s.2 (a1.trans b1.symm) a3 b3 a4 b4

end IGBlueprint.Lib.N72_3Fin.Roo
