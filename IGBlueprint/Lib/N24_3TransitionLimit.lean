import IGBlueprint.Lib.N24_3CollarNormal
import QuantumZipper.Proofs.Complex.KernelLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- Inverses of univalent locally uniformly convergent maps converge
at moving targets, even when their image domains vary. Hurwitz gives
the actual unique preimage in every small neighborhood. -/
theorem moving_conformal_inverse {g : ℕ→ℂ→ℂ} {g₀ : ℂ→ℂ}
    (hgd : ∀ n,DifferentiableOn ℂ (g n) D) (hgi : ∀ n,InjOn (g n) D)
    (hg₀i : InjOn g₀ D) (hlim : TendstoLocallyUniformlyOn g g₀ atTop D)
    {x : ℕ→ℂ} {x₀ : ℂ} (hx : ∀ n,x n∈D) (hx₀ : x₀∈D)
    (himg : Tendsto (fun n=>g n (x n)) atTop (𝓝 (g₀ x₀))) :
    Tendsto x atTop (𝓝 x₀) := by
  have hsub := QuantumZipper.CA.Kernel.tendstoLocallyUniformlyOn_sub_const hlim himg
  have hnc : ¬∃ c,EqOn (fun z=>g₀ z-g₀ x₀) (fun _=>c) D := by
    rintro ⟨c,hc⟩
    have h0 := hc (mem_ball_self (show (0:ℝ)<1 by norm_num))
    have hhalf : ((1/2:ℝ):ℂ)∈D := by
      change ((1/2:ℝ):ℂ)∈Metric.ball (0:ℂ) 1
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hhalf' := hc hhalf
    have he : g₀ 0=g₀ ((1/2:ℝ):ℂ) := by linear_combination h0-hhalf'
    have h := hg₀i (mem_ball_self one_pos) hhalf he
    norm_num at h
  refine Metric.tendsto_nhds.2 fun ε hε=>?_
  filter_upwards [QuantumZipper.CA.hurwitz_eventually_exists_zero
    isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
    (fun n=>(hgd n).sub_const (g n (x n))) hsub hnc hx₀
    (by simp) hε] with n hn
  obtain ⟨z,hz,hzε,hzero⟩ := hn
  have he := hgi n hz (hx n) (sub_eq_zero.1 hzero)
  rw [he] at hzε
  exact hzε

/-- Actual reciprocal chart transitions converge at every interior
disk point when both physical prefixes converge in Hausdorff
distance. This supplies the interior pointwise part of the analytic
normal-family argument on a uniform reflected collar. -/
theorem reciprocal_transition_pointwise
    {K L : ℕ→ Set ℂ} {K₀ L₀ : Set ℂ}
    {s t : ℕ→ℝ} {s₀ t₀ : ℝ}
    {f g : ℕ→ SphereMap} {f₀ g₀ : SphereMap} (H : Sph ≃ₜ Sph)
    (hK : ∀ n,(0:ℂ)∈K n) (hK₀ : (0:ℂ)∈K₀)
    (hL : ∀ n,(0:ℂ)∈L n) (hL₀ : (0:ℂ)∈L₀)
    (hKc : IsCompact K₀) (hLc : IsCompact L₀)
    (hf : ∀ n,reciprocalDisk (K n) (s n) (f n))
    (hg : ∀ n,reciprocalDisk (L n) (t n) (g n))
    (hf₀ : reciprocalDisk K₀ s₀ f₀) (hg₀ : reciprocalDisk L₀ t₀ g₀)
    (hKH : HConv K K₀) (hLH : HConv L L₀)
    {T : ℕ→ℂ→ℂ} {T₀ : ℂ→ℂ}
    (hTD : ∀ n,MapsTo (T n) D D) (hT₀D : MapsTo T₀ D D)
    (hEq : ∀ n z,z∈D→ g n (pt (T n z))=H (f n (pt z)))
    (hEq₀ : ∀ z∈D,g₀ (pt (T₀ z))=H (f₀ (pt z))) :
    ∀ z∈D,Tendsto (fun n=>T n z) atTop (𝓝 (T₀ z)) := by
  intro z hz
  have hflim := tendstoLocallyUniformlyOn_recipChart hf hf₀ hK hK₀ hKc hKH
  have hglim := tendstoLocallyUniformlyOn_recipChart hg hg₀ hL hL₀ hLc hLH
  have hn (n : ℕ) : f n (pt z)≠pt 0 :=
    fun he=>unboundedComp_subset (K n) ((hf n).1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)) ⟨0,hK n,he.symm⟩
  have hn₀ : f₀ (pt z)≠pt 0 :=
    fun he=>unboundedComp_subset K₀ (hf₀.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)) ⟨0,hK₀,he.symm⟩
  have hfp : Tendsto (fun n=>f n (pt z)) atTop (𝓝 (f₀ (pt z))) := by
    have h := continuous_invPt.continuousAt.tendsto.comp (hflim.tendsto_at hz)
    change Tendsto (fun n=>invert (pt (recipChart (f n) z))) atTop (𝓝 (invert (pt (recipChart f₀ z)))) at h
    have he : (fun n=>invert (pt (recipChart (f n) z)))=fun n=>f n (pt z) := by
      funext n
      rw [recipChart_apply,invert_pt_value_invert (hn n)]
    rwa [he,recipChart_apply,invert_pt_value_invert hn₀] at h
  have hP := (continuous_invert.comp H.continuous).continuousAt.tendsto.comp hfp
  have hfinite : invert (H (f₀ (pt z)))≠pole := by
    rw [←hEq₀ z hz]
    intro he
    have he' : g₀ (pt (T₀ z))=pt 0 := by rw [←invert_invert (g₀ (pt (T₀ z))),he,invert_pole]
    exact unboundedComp_subset L₀ (hg₀.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hT₀D hz))) ⟨0,hL₀,he'.symm⟩
  have hQ := (N4_5.continuousAt_value hfinite).tendsto.comp hP
  have himg : Tendsto (fun n=>recipChart (g n) (T n z)) atTop (𝓝 (recipChart g₀ (T₀ z))) := by
    change Tendsto (fun n=>value (invert (H (f n (pt z))))) atTop
      (𝓝 (value (invert (H (f₀ (pt z)))))) at hQ
    have he : (fun n=>value (invert (H (f n (pt z)))))=
        fun n=>recipChart (g n) (T n z) := by
      funext n
      rw [←hEq n z hz,recipChart_apply]
    rwa [he,←hEq₀ z hz] at hQ
  exact moving_conformal_inverse (fun n=>differentiableOn_recipChart (hg n) (hL n))
    (fun n=>injOn_recipChart (hg n) (hL n)) (injOn_recipChart hg₀ hL₀)
    hglim (fun n=>hTD n hz) (hT₀D hz) himg

end IGBlueprint.Lib.N24_3
