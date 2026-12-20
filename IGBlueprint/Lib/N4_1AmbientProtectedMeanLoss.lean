import IGBlueprint.Lib.N4_1AmbientProtectedBanks
import IGBlueprint.Lib.N4_1AmbientProtectedWinding
import IGBlueprint.Lib.N4_1AmbientAffineRead

/-! The two actual restarted word means, with the normalized initial
winding, have zero corrected difference at every lost point in the
protected cap. Positive affine image normalization preserves each jump. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal Real
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open N2_2Green
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 800000 in
theorem ProtectedChartGeometry.ambient_restarted_mean_loss (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (q : ℝ) (A B : Stage) (w v : Word) (eL : Fin v.left.length ↪ Fin w.left.length)
    (eR : Fin v.right.length ↪ Fin w.right.length)
    (hweightL : ∀ j, v.ρL j=w.ρL (eL j)) (hweightR : ∀ j, v.ρR j=w.ρR (eR j))
    (hOldW : ∀ t∈Icc 0 (T:ℝ), A.W t.toNNReal=W t)
    (hLc : ∀ i, Continuous fun t : ℝ => A.toDrive.left w i t.toNNReal)
    (hRc : ∀ i, Continuous fun t : ℝ => A.toDrive.right w i t.toNNReal)
    (hretL : ∀ j t, t∈Icc 0 (T:ℝ) → A.toDrive.left w (eL j) t.toNNReal∈Icc (gmap W t l).re (gmap W t r).re)
    (hretR : ∀ j t, t∈Icc 0 (T:ℝ) → A.toDrive.right w (eR j) t.toNNReal∈Icc (gmap W t l).re (gmap W t r).re)
    {δ : ℝ} (hδ : 0<δ)
    (hgapL : ∀ i, i∉range eL → ∀ t∈Icc 0 (T:ℝ), A.toDrive.left w i t.toNNReal+δ≤W t)
    (hgapR : ∀ i, i∉range eR → ∀ t∈Icc 0 (T:ℝ), W t+δ≤A.toDrive.right w i t.toNNReal)
    {c : ℝ} (hc : 0<c) (d : ℝ)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ (H ∩ (Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H ∩ (Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K) {σ : ℝ}
    (hσ : swallowTime W z=ENNReal.ofReal σ) (hσT : σ≤T) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    let s := fun t : ℝ => (p.s (p.C t)/c^2).toNNReal
    let y := fun t => (F t (gmap W t z)-F t (W t:ℂ))/c
    (∀ t∈Icc 0 (T:ℝ), B.W (s t)=((F t (W t:ℂ)).re-d)/c) →
    (∀ j t, t∈Icc 0 (T:ℝ) → F t (A.toDrive.left w (eL j) t.toNNReal:ℂ)=((c*B.toDrive.left v j (s t)+d:ℝ):ℂ)) →
    (∀ j t, t∈Icc 0 (T:ℝ) → F t (A.toDrive.right w (eR j) t.toNNReal:ℂ)=((c*B.toDrive.right v j (s t)+d:ℝ):ℂ)) →
    (∀ᶠ t in 𝓝[<] σ, (A.reword w t.toNNReal).ordered ∧ (B.reword v (s t)).ordered) →
    Tendsto (fun t => ((A.reword w t.toNNReal).mean q (fwdMap W t z)-chi q*(logDerivFwd W t z).im)-
      ((B.reword v (s t)).mean q (y t)-chi q*((logDerivFwd p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))).im+a₀ z))) (𝓝[<] σ) (𝓝 0) := by
  intro F s y hBW hBL hBR hord
  let L := 𝓝[<] σ
  have hσpos : 0<σ := by have h := swallowTime_pos hW hz; rw [hσ] at h; exact ENNReal.ofReal_pos.1 h
  have hI : ∀ᶠ t in L, t∈Icc 0 (T:ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin] with t ht0 htσ
    exact ⟨ht0.le,htσ.le.trans hσT⟩
  have hdriver := (p.clock_read hW hW0 hl hr hra hK hφ).2.2.2.1
  have hreal (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : F t (W t:ℂ)=((F t (W t:ℂ)).re:ℂ) := by
    have h := (hdriver t ht).1
    change F t (W t:ℂ)=(p.U (p.s (p.C t)):ℂ) at h
    rw [h,ofReal_re]
  have hold : ∀ᶠ t in L, z∈H\fwdHull W t := by
    filter_upwards [hI,self_mem_nhdsWithin] with t ht htσ
    exact mem_compl_hull hz (by rw [hσ,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1]; exact htσ)
  have hupper : ∀ᶠ t in L, fwdMap W t z∈H ∧ y t∈H := by
    filter_upwards [hI,hold] with t ht hzlive
    have htn : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 ht.2
    have hD := p.ambient_point_domain hW hK htn (by simpa only [Real.coe_toNNReal _ ht.1] using hzlive) hzK
    have hm := (ambient_composite_upper p.pull.pos (p.obstacleHull _ (p.clock_mem ht))).1 (by simpa only [Real.coe_toNNReal _ ht.1] using hD)
    refine ⟨FwdHolo.mapsTo_fwdMap hW ht.1 hzlive,?_⟩
    have hEq := p.canonical_eq hW hK htn
    rw [Real.coe_toNNReal _ ht.1] at hEq
    have hFc : (F t (gmap W t z)).im>0 := by rw [show F t= _ from hEq]; exact hm
    change 0<((F t (gmap W t z)-F t (W t:ℂ))/c).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_comm,im_ofReal_mul,sub_im,hreal t ht,ofReal_im,sub_zero]
    exact mul_pos (inv_pos.2 hc) hFc
  have hd := p.ambient_shared_jump hW hW0 hl hr hra hK hφ hW
    (fun t ht => Ioo_subset_Icc_self ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 t ht)) hz hzK hσ hσT
  have hd' : Tendsto (fun t => arg (fwdMap W t z)-arg (y t)) L (𝓝 0) := by
    have h := hd.neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    change -(arg (F t (gmap W t z)-F t (W t:ℂ))-arg (gmap W t z-(W t:ℂ))) = _
    rw [show gmap W t z-(W t:ℂ)=fwdMap W t z from add_sub_cancel_right _ _]
    rw [show arg (y t)=arg (F t (gmap W t z)-F t (W t:ℂ)) from ambient_arg_div_positive hc _]
    ring
  have hw' := (p.ambient_winding_loss hW hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim hz hσ hσT).neg
  rw [neg_zero] at hw'
  have hwind : Tendsto (fun t => (logDerivFwd W t z).im-((logDerivFwd p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))).im+a₀ z)) L (𝓝 0) := by
    refine hw'.congr fun t => ?_
    change -(_-_) = _
    ring
  have hleft := p.ambient_bank_left_loss hW hW0 hl hr hra hK hφ eL w.ρL hLc hretL hδ hgapL hz hzK hσ hσT
  have hright := p.ambient_bank_right_loss hW hW0 hl hr hra hK hφ eR w.ρR hRc hretR hδ hgapR hz hzK hσ hσT
  apply ambient_corrected_restart_limit q A B w v (fun t => t.toNNReal) s (fun t => fwdMap W t z) y
    (fun t => (logDerivFwd W t z).im) (fun t => (logDerivFwd p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))).im+a₀ z)
    ((hord.and hupper).mono fun _ h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩) hd' hwind
  · apply hleft.congr'
    filter_upwards [hI] with t ht
    have hread (j : Fin v.left.length) : arg (y t-((B.toDrive.left v j (s t)-B.W (s t):ℝ):ℂ)) =
        arg (F t (gmap W t z)-F t (A.toDrive.left w (eL j) t.toNNReal:ℂ)) := by
      have he : y t-((B.toDrive.left v j (s t)-B.W (s t):ℝ):ℂ)=
          (F t (gmap W t z)-F t (A.toDrive.left w (eL j) t.toNNReal:ℂ))/c := by
        rw [hBL j t ht,hBW t ht]
        dsimp only [y]
        rw [hreal t ht]
        simp only [ofReal_re]
        push_cast
        have hn : (c:ℂ)≠0 := ofReal_ne_zero.2 hc.ne'
        field_simp
        ring
      rw [he,ambient_arg_div_positive hc]
    simp only [F,Function.comp_apply,hOldW t ht,←hweightL, hread, gmap]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    push_cast
    ring
  · apply hright.congr'
    filter_upwards [hI] with t ht
    have hread (j : Fin v.right.length) : arg (y t-((B.toDrive.right v j (s t)-B.W (s t):ℝ):ℂ)) =
        arg (F t (gmap W t z)-F t (A.toDrive.right w (eR j) t.toNNReal:ℂ)) := by
      have he : y t-((B.toDrive.right v j (s t)-B.W (s t):ℝ):ℂ)=
          (F t (gmap W t z)-F t (A.toDrive.right w (eR j) t.toNNReal:ℂ))/c := by
        rw [hBR j t ht,hBW t ht]
        dsimp only [y]
        rw [hreal t ht]
        simp only [ofReal_re]
        push_cast
        have hn : (c:ℂ)≠0 := ofReal_ne_zero.2 hc.ne'
        field_simp
        ring
      rw [he,ambient_arg_div_positive hc]
    simp only [F,Function.comp_apply,hOldW t ht,←hweightR,hread,gmap]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 3
    push_cast
    ring

end IGBlueprint.Lib.N4_1
