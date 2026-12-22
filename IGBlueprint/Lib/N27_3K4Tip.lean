import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 27.3, piece K4: an anchored chart is a tip chart

`exists_tip`: a conformal map of the half-plane into the complement of the past of a ray, which near the
origin is the half-disc chart at the tip in flat coordinates, is the physical chart `phys K o ∘ G` of a tip
chart `Tip` (`N27_3FinTip.lean`) with an opening `o` based at the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3K4

open IGBlueprint IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin (FlatAt CapChart phys mem_H isOpen_H convex_H E_mem_D exists_flat_ext)
open IGBlueprint.Lib.N27_3Fin (Tip)

/-- The opening with pole `i`. -/
def op (w : ℝ) : Opening := ⟨CircleWord.reciprocal w 0 0, Complex.I, 0, 0⟩

theorem op_w (w : ℝ) : (op w).a.w = w := rfl

theorem op_z (w : ℝ) : 0 < (op w).z.im := by show 0 < Complex.I.im; simp

theorem op_pole (w : ℝ) : (op w).poleImage = -cis w := by
  unfold Opening.poleImage
  show cis w * star Complex.I / Complex.I = _
  rw [Complex.star_def, Complex.conj_I]
  field_simp

/-- The inverse opening map in the angular coordinate. -/
theorem op_inv (w : ℝ) (y : ℂ) : (op w).inv (E (y + w)) = -Complex.I * (E y - 1) / (E y + 1) := by
  have h1 : E (y + w) = E y * cis w := by
    unfold E cis; rw [← Complex.exp_add]; congr 1; ring
  have h2 : cis w ≠ 0 := Complex.exp_ne_zero _
  unfold Opening.inv
  rw [op_pole, h1]
  show (E y * cis w * star Complex.I - -cis w * Complex.I) / (E y * cis w - -cis w) = _
  rw [Complex.star_def, Complex.conj_I,
    show E y * cis w * -Complex.I - -cis w * Complex.I = cis w * (-Complex.I * (E y - 1)) by ring,
    show E y * cis w - -cis w = cis w * (E y + 1) by ring, mul_div_mul_left _ _ h2]

/-- It is real on the real line. -/
theorem op_real (t : ℝ) : (-Complex.I * (E t - 1) / (E t + 1)).im = 0 := by
  have h : -Complex.I * (E t - 1) / (E t + 1) = ((Real.tan (t / 2) : ℝ) : ℂ) := by
    have h1 : E (t : ℂ) = Complex.exp ((t / 2 : ℂ) * Complex.I) * Complex.exp ((t / 2 : ℂ) * Complex.I) := by
      unfold E; rw [← Complex.exp_add]; congr 1; ring
    have h2 := Complex.exp_ne_zero ((t / 2 : ℂ) * Complex.I)
    have h3 : (1 : ℂ) = Complex.exp ((t / 2 : ℂ) * Complex.I) * Complex.exp (-(t / 2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; simp
    rw [Complex.ofReal_tan, Complex.tan, Complex.sin, Complex.cos, h1]
    push_cast
    set A := Complex.exp ((t / 2 : ℂ) * Complex.I) with hA
    set B := Complex.exp (-(t / 2 : ℂ) * Complex.I) with hB
    have e1 : A * A - 1 = A * (A - B) := by linear_combination -h3
    have e2 : A * A + 1 = A * (A + B) := by linear_combination h3
    rw [e1, e2, show -Complex.I * (A * (A - B)) = A * (-Complex.I * (A - B)) by ring,
      mul_div_mul_left _ _ h2, div_div_div_cancel_right₀ (two_ne_zero)]
    congr 1; ring
  rw [h, Complex.ofReal_im]

theorem cont_mob {y : ℂ} (hy : E y + 1 ≠ 0) :
    ContinuousAt (fun y : ℂ => -Complex.I * (E y - 1) / (E y + 1)) y := by
  have h1 : ContinuousAt E y := by unfold E; fun_prop
  exact (continuousAt_const.mul (h1.sub continuousAt_const)).div (h1.add continuousAt_const) hy

/-- A connected set off the hull which meets the exterior lies in the exterior. -/
theorem sub_ext {K S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ w ∈ S, w ∉ K) {p : ℂ} (hp : p ∈ S)
    (hpe : p ∈ ext K) : S ⊆ ext K := by
  intro w hw
  have h1 : IsPreconnected (pt '' S) := hS.image _ OnePoint.continuous_coe.continuousOn
  have h2 : pt '' S ⊆ (pt '' K)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact hd a ha (OnePoint.coe_injective he ▸ hb)
  have h3 : pt p ∈ connectedComponentIn (pt '' K)ᶜ pole := hpe
  show pt w ∈ connectedComponentIn (pt '' K)ᶜ pole
  rw [connectedComponentIn_eq h3]
  exact h1.subset_connectedComponentIn ⟨p, hp, rfl⟩ h2 ⟨w, hw, rfl⟩

/-- **An anchored chart is a tip chart.** -/
theorem exists_tip {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) {Φ : ℂ → ℂ}
    (dΦ : DifferentiableOn ℂ Φ H) (iΦ : InjOn Φ H) (hoff : ∀ u ∈ H, Φ u ∉ e.trace τ) {κ : ℂ → ℂ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hκc : ContinuousOn κ (ball 0 δ₀)) (hκu : ∀ u ∈ H ∩ ball 0 δ₀, κ u ∈ H)
    (hκr : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) δ₀ → (κ t).im = 0) (hκ0 : κ 0 = 0)
    (heq : ∀ u ∈ H ∩ ball 0 δ₀, Φ u = F (e.trace τ) (E (κ u - (e.U τ : ℂ)))) :
    ∃ (G k₀ : ℂ → ℂ) (δ : ℝ), Tip (e.trace τ) (op (-e.U τ)) G k₀ δ ∧
      ∀ u ∈ H, phys (e.trace τ) (op (-e.U τ)) (G u) = Φ u := by
  set K := e.trace τ with hK
  set o := op (-e.U τ) with ho
  have hz : 0 < o.z.im := op_z _
  have hh : Hull K := hull_trace hg hτ
  have hpunc : ∀ y ∈ H, E (y - (e.U τ : ℂ)) ∈ (N21_3.puncDisc : Set ℂ) := fun y hy => by
    have h1 : y - (e.U τ : ℂ) ∈ H := by
      have : 0 < y.im := hy
      show 0 < (y - (e.U τ : ℂ)).im; simpa using this
    exact mem_punc.2 ⟨mem_ball_zero_iff.1 (E_mem_D h1), Complex.exp_ne_zero _⟩
  -- the chart maps into the exterior
  have hΦe : ∀ u ∈ H, Φ u ∈ ext K := by
    have h0 : ((δ₀ / 2 : ℝ) * Complex.I : ℂ) ∈ H ∩ ball 0 δ₀ := by
      constructor
      · rw [mem_H]; simp; exact hδ₀
      · rw [mem_ball_zero_iff]; simp [abs_of_pos hδ₀]; linarith
    have h1 : Φ '' H ⊆ ext K := sub_ext (convex_H.isPreconnected.image _ dΦ.continuousOn)
      (by rintro _ ⟨u, hu, rfl⟩; exact hoff u hu) ⟨_, h0.1, rfl⟩
      (by rw [heq _ h0]; exact hh.F_mem (hpunc _ (hκu _ h0)))
    exact fun u hu => h1 ⟨u, hu, rfl⟩
  let G : ℂ → ℂ := fun u => o.inv (J K (Φ u))
  have hJ : ∀ u ∈ H, J K (Φ u) ∈ (N21_3.puncDisc : Set ℂ) := fun u hu => hh.J_mem (hΦe u hu)
  have hJD : ∀ u ∈ H, J K (Φ u) ∈ D := fun u hu => mem_ball_zero_iff.2 (mem_punc.1 (hJ u hu)).1
  have hGf : ∀ u ∈ H, o.f (G u) = J K (Φ u) := fun u hu => (N24_1Fin.f_inv_D hz (hJD u hu)).1
  have hGm : MapsTo G H H := fun u hu => (N24_1Fin.f_inv_D hz (hJD u hu)).2
  have hGd : DifferentiableOn ℂ G H :=
    (N27_1Fin.inv_diff o hz).comp (hh.J_diff.comp dΦ hΦe) hJD
  have hphys : ∀ u ∈ H, phys K o (G u) = Φ u := fun u hu => by
    unfold phys; rw [hGf u hu, hh.F_J (hΦe u hu)]
  have hGi : InjOn G H := fun u hu w hw h => iΦ hu hw (by rw [← hphys u hu, ← hphys w hw, h])
  -- near the origin the chart is explicit
  have hloc : ∀ u ∈ H ∩ ball 0 δ₀, G u = -Complex.I * (E (κ u) - 1) / (E (κ u) + 1) := fun u hu => by
    show o.inv (J K (Φ u)) = _
    rw [heq u hu, hh.J_F (hpunc _ (hκu u hu)), ← op_inv (-e.U τ) (κ u)]
    congr 2; push_cast; ring
  have hE0 : E (0 : ℂ) + 1 ≠ 0 := by unfold E; norm_num
  have hEc : ContinuousAt (fun u => E (κ u) + 1) 0 := by
    have h1 : ContinuousAt κ 0 := hκc.continuousAt (ball_mem_nhds _ hδ₀)
    have h2 : Continuous fun y : ℂ => E y + 1 := by unfold E; fun_prop
    exact h2.continuousAt.comp h1
  obtain ⟨r, hr, hrE⟩ := Metric.eventually_nhds_iff_ball.1
    (hEc.eventually_ne (show E (κ 0) + 1 ≠ 0 by rw [hκ0]; exact hE0))
  set r' := min r δ₀ with hr'
  have hr'0 : 0 < r' := lt_min hr hδ₀
  have hs1 : ball (0 : ℂ) r' ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hs2 : ball (0 : ℂ) r' ⊆ ball 0 δ₀ := ball_subset_ball (min_le_right _ _)
  have hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r' →
      Tendsto G (𝓝[ball (0 : ℂ) r' ∩ H] (t : ℂ)) (𝓝 (-Complex.I * (E (κ t) - 1) / (E (κ t) + 1))) := by
    intro t ht
    have h1 : ContinuousAt κ t := hκc.continuousAt (isOpen_ball.mem_nhds (hs2 ht))
    have h2 := ContinuousAt.comp (f := κ) (g := fun y : ℂ => -Complex.I * (E y - 1) / (E y + 1))
      (cont_mob (hrE _ (hs1 ht))) h1
    refine (h2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hloc u ⟨hu.2, hs2 hu.1⟩).symm
  have hball : ball ((0 : ℝ) : ℂ) r' = ball (0 : ℂ) r' := by rw [Complex.ofReal_zero]
  obtain ⟨k₀, hflat, hk⟩ := exists_flat_ext (φ := G) (x := 0) hr'0 (hGd.mono inter_subset_left)
    (hGi.mono inter_subset_left) (hGm.mono_left inter_subset_left) (fun t ht => by
      rw [hball] at ht ⊢
      have h1 := (Complex.continuous_im.tendsto _).comp (hlim t ht)
      have h2 : ((κ t).re : ℂ) = κ t := Complex.ext rfl (by simp [hκr t (hs2 ht)])
      rw [← h2, op_real] at h1
      exact h1)
  rw [hball] at hk
  have hkc : ContinuousAt k₀ 0 := (hball ▸ hflat.diff).continuousOn.continuousAt (ball_mem_nhds _ hr'0)
  have hk0 : k₀ 0 = 0 := by
    have hnb : (𝓝[ball (0 : ℂ) r' ∩ H] (0 : ℂ)).NeBot := by
      rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr'0))]
      exact mem_closure_iff_nhdsWithin_neBot.1 (by simpa using N27_1Fin.real_closure_H 0)
    have h1 := hlim 0 (by simpa using hr'0)
    rw [Complex.ofReal_zero, hκ0] at h1
    have h2 : -Complex.I * (E 0 - 1) / (E 0 + 1) = 0 := by unfold E; simp
    rw [h2] at h1
    refine tendsto_nhds_unique (hkc.tendsto.mono_left nhdsWithin_le_nhds) (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu using (hk ⟨hu.2, hu.1⟩).symm
  obtain ⟨r'', hr'', hsm⟩ := Metric.eventually_nhds_iff_ball.1
    (hkc.norm.eventually_lt continuousAt_const (show ‖k₀ 0‖ < o.z.im by rw [hk0, norm_zero]; exact hz))
  have hs3 : ball (0 : ℂ) (min r' r'') ⊆ ball 0 r' := ball_subset_ball (min_le_left _ _)
  refine ⟨G, k₀, min r' r'', ⟨hh, hz, ⟨lt_min hr'0 hr'', hGd, hGi, hGm, hflat.mono ?_, hk0,
    (hk.mono (inter_subset_inter_right _ hs3)).symm⟩, fun u hu => ?_, fun u hu =>
      hsm u (ball_subset_ball (min_le_right _ _) hu)⟩, hphys⟩
  · rw [Complex.ofReal_zero]; exact hs3
  · rw [hGf u hu]; exact (mem_punc.1 (hJ u hu)).2

end IGBlueprint.Lib.N27_3K4
