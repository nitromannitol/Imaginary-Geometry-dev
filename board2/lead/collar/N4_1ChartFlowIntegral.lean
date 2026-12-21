import IGBlueprint.Lib.N4_1Slab

/-! Integrating the actual off-wall differential identity gives the
flow clause consumed by the stopped shared-slab stochastic argument. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem chart_flow_of_pde {T : ℝ} {O : Set ℂ}
    {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, (w t : ℂ) ∈ O)
    (hi : ∀ t ∈ Icc 0 T, InjOn (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc 0 T ×ˢ O))
    (hdf : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 T ×ˢ O))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ z ∈ O, z.im ≠ 0 →
      HasDerivAt (fun s => f s z)
        (2 * deriv (f t) (w t) ^ 2 / (f t z - f t (w t)) - 2 * deriv (f t) z / (z-w t)) t) :
    ∀ t ∈ Icc 0 T, ∀ z ∈ O, z.im ≠ 0 → f t z = f 0 z + ∫ u in (0 : ℝ)..t,
      2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z-w u) := by
  intro t ht z hz hzi
  let J := Icc (0 : ℝ) T
  let g := fun u => 2 * deriv (f u) (w u) ^ 2 / (f u z - f u (w u)) - 2 * deriv (f u) z / (z-w u)
  have hconst : MapsTo (fun u : ℝ => (u,z)) J (J ×ˢ O) := fun u hu => ⟨hu,hz⟩
  have hmove : MapsTo (fun u : ℝ => (u,(w u : ℂ))) J (J ×ˢ O) := fun u hu => ⟨hu,hm u hu⟩
  have h1 := hc.comp (continuous_id.prodMk continuous_const).continuousOn hconst
  have h2 := hc.comp (continuousOn_id.prodMk (Complex.continuous_ofReal.comp_continuousOn hw)) hmove
  have h3 := hdf.comp (continuous_id.prodMk continuous_const).continuousOn hconst
  have h4 := hdf.comp (continuousOn_id.prodMk (Complex.continuous_ofReal.comp_continuousOn hw)) hmove
  have hne : ∀ u ∈ J, z ≠ (w u : ℂ) := fun u hu he => hzi (by rw [he,Complex.ofReal_im])
  have hne' : ∀ u ∈ J, f u z ≠ f u (w u) := fun u hu he => hne u hu (hi u hu hz (hm u hu) he)
  have hg : ContinuousOn g J := (((continuousOn_const.mul (h4.pow 2)).div (h1.sub h2) (fun u hu => sub_ne_zero.2 (hne' u hu))).sub
    ((continuousOn_const.mul h3).div (continuousOn_const.sub (Complex.continuous_ofReal.comp_continuousOn hw)) (fun u hu => sub_ne_zero.2 (hne u hu))))
  have hsub : Icc 0 t ⊆ J := Icc_subset_Icc_right ht.2
  have hgI : IntervalIntegrable g volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hg.mono hsub
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (h1.mono hsub)
    (fun u hu => hpde u ⟨hu.1,hu.2.trans_le ht.2⟩ z hz hzi) hgI
  change (∫ u in (0 : ℝ)..t, g u) = f t z - f 0 z at hi'
  rw [hi']
  abel

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_flow_of_pde
