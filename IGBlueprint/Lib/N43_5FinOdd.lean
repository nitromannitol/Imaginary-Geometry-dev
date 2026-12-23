import IGBlueprint.Lib.N43_5FinAsm
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N4_7Inv

/-!
# Node 43.5, the banks: from a countable family of charts to all charts

`Disk W Ψ`: a uniformization of a component of the open set `W` by the unit disk, given by what is used of it. `odd_all`: if a
function is odd in all rational half disks of a countable family of such maps which reaches every component, then it is odd in
every bank chart of `W`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-- A conformal map of the unit disk into `W`, for which the points over a compact set stay away from the circle. -/
structure Disk (W : Set ℂ) (Ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Ψ (ball 0 1)
  inj : InjOn Ψ (ball 0 1)
  maps : MapsTo Ψ (ball 0 1) W
  prop : ∀ L ⊆ W, IsCompact L → ∃ ρ < 1, ∀ w ∈ ball (0 : ℂ) 1, Ψ w ∈ L → ‖w‖ ≤ ρ

theorem Disk.bank {W : Set ℂ} {Ψ : ℂ → ℂ} (h : Disk W Ψ) (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    bankChart W ρ (Ψ ∘ discChart a) := by
  have hD : MapsTo (discChart a) (halfDisk ρ) (ball 0 1) := fun w hw => mapsTo_discChart _ hw.1
  refine ⟨hρ, h.diff.comp ((differentiableOn_discChart _).mono inter_subset_left) hD,
    h.inj.comp ((injOn_discChart _).mono inter_subset_left) hD, fun w hw => h.maps (hD hw), fun x _ L hL hLc => ?_⟩
  obtain ⟨s, hs, hb⟩ := h.prop L hL hLc
  have hx1 : ‖discChart a x‖ = 1 := by rw [discChart, norm_mul, norm_cis, one_mul, norm_cay_real]
  have hcont : ContinuousAt (discChart a) (x:ℂ) :=
    ((differentiableAt_const _).mul (differentiableAt_cay (by simp))).continuousAt
  have hev : ∀ᶠ w in 𝓝[halfDisk ρ] (x:ℂ), s < ‖discChart a w‖ :=
    nhdsWithin_le_nhds (hcont.norm.eventually (lt_mem_nhds (show s < ‖discChart a x‖ by rw [hx1]; exact hs)))
  filter_upwards [hev, self_mem_nhdsWithin] with w hw hwr hwL
  exact absurd (hb _ (hD hwr) hwL) (not_le.2 hw)

/-- One value at the bank: a function which is odd in the rational half disks of `Ψ` tends to zero in every bank chart which
runs in the image of `Ψ`. -/
theorem tendsto_bank {W B : Set ℂ} {Ψ : ℂ → ℂ} (hΨ : Disk W Ψ) {f : ℂ → ℂ} {r : ℝ} (hf : bankChart W r f)
    (hfΨ : MapsTo f (halfDisk r) (Ψ '' ball 0 1)) (hB : MapsTo f (halfDisk r) B) {g : ℂ → ℝ}
    (hg : ∀ a ρ : ℚ, 0 < ρ → MapsTo (Ψ ∘ discChart a) (halfDisk ρ) B →
      ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (g ∘ (Ψ ∘ discChart a)))
    {y : ℝ} (hy : y ∈ Ioo (-r) r) : Tendsto (g ∘ f) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  obtain ⟨hr, hd, hi, hW, hL⟩ := hf
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ∀ w : ℂ, ‖w‖ < η → ‖(y : ℂ) + w‖ < r := by
    refine ⟨r - |y|, by linarith [abs_lt.2 hy], fun w hw => ?_⟩
    calc ‖(y : ℂ) + w‖ ≤ ‖(y : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hsh : ∀ w ∈ halfDisk η, (y : ℂ) + w ∈ halfDisk r := fun w hw => by
    obtain ⟨h1, h2⟩ := mem_halfDisk.1 hw
    exact mem_halfDisk.2 ⟨by simpa using h1, hη w h2⟩
  let Θ : ℂ → ℂ := fun w => invFunOn Ψ (ball 0 1) (f (y + w))
  have hG : IsConformalBijection Ψ (ball 0 1) (Ψ '' ball 0 1) := ⟨hΨ.diff, hΨ.inj.bijOn_image⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  have hΨΘ : ∀ w ∈ halfDisk η, Ψ (Θ w) = f (y + w) := fun w hw => invFunOn_eq (hfΨ (hsh w hw))
  have hΘd : DifferentiableOn ℂ Θ (halfDisk η) := hinv.1.comp (hd.comp
    ((differentiable_const _).add differentiable_id).differentiableOn hsh) fun w hw => hfΨ (hsh w hw)
  have hΘm : MapsTo Θ (halfDisk η) (ball 0 1) := fun w hw => hinv.2.mapsTo (hfΨ (hsh w hw))
  have hΘ1 : ∀ x ∈ Ioo (-η) η, Tendsto (fun z => ‖Θ z‖) (𝓝[H] (x:ℂ)) (𝓝 1) := fun x hx => by
    have hx' : y + x ∈ Ioo (-r) r := abs_lt.1 (by
      have := hη x (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx)
      rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at this)
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hK : IsCompact (Ψ '' closedBall 0 (max a 0)) := (isCompact_closedBall _ _).image_of_continuousOn
        (hΨ.diff.continuousOn.mono (closedBall_subset_ball (max_lt ha one_pos)))
      have h1 := hL _ hx' _ (image_subset_iff.2 fun w hw => hΨ.maps (closedBall_subset_ball (max_lt ha one_pos) hw)) hK
      have h2 : Tendsto (fun w : ℂ => (y : ℂ) + w) (𝓝[H] (x : ℂ)) (𝓝[halfDisk r] ((y + x : ℝ) : ℂ)) :=
        (N30_4Fin.tendsto_add_real x y).mono_right (nhdsWithin_le_iff.2 (halfDisk_mem_nhdsWithin hx'))
      filter_upwards [h2.eventually h1, halfDisk_mem_nhdsWithin hx] with w hw hwη
      by_contra hcon
      refine hw ⟨Θ w, ?_, hΨΘ w hwη⟩
      rw [mem_closedBall_zero_iff]
      exact (not_lt.1 hcon).trans (le_max_left _ _)
    · filter_upwards [halfDisk_mem_nhdsWithin hx] with w hw
      exact (mem_ball_zero_iff.1 (hΘm hw)).trans ha
  obtain ⟨ω, hω, hTω, hcov⟩ := boundary_value hη0 hΘd hΘm hΘ1
  obtain ⟨δ, hδ, hsub⟩ := hcov η hη0
  obtain ⟨a, ρ, w₀, hw₀, haω, hmaps⟩ := exists_discChart hω hδ
  have hjB : MapsTo (Ψ ∘ discChart a) (halfDisk ρ) B := fun v hv => by
    obtain ⟨w, hw, he⟩ := hsub (hmaps hv)
    show Ψ (discChart a v) ∈ B
    rw [← he, hΨΘ w hw.1]
    exact hB (hsh w hw.1)
  have hρ : (0:ℝ) < ρ := (abs_nonneg _).trans_lt hw₀
  obtain ⟨u, hu1, hu2⟩ := exists_between hw₀
  obtain ⟨U, hUh, hUg, hUo⟩ := hg a ρ (by exact_mod_cast hρ) hjB u ⟨(abs_nonneg _).trans_lt hu1, hu2⟩
  have hw₀u : (w₀:ℂ) ∈ ball (0:ℂ) u := by
    rw [mem_ball, dist_zero_right, Complex.norm_real]; exact hu1
  have hU0 : U w₀ = 0 := by
    have := hUo w₀ hw₀u
    rw [show star (w₀:ℂ) = w₀ from Complex.conj_ofReal w₀] at this
    linarith
  have hUc : ContinuousAt U w₀ := (hUh w₀ hw₀u).1.continuousAt
  have hden : 1 + cay w₀ ≠ 0 := cay_ne (by simp)
  have hωcis : ω * cis (-a) = cay w₀ := by
    rw [← haω, discChart, mul_right_comm, cis, cis, ← Complex.exp_add]; simp
  have hinvc : ContinuousAt (fun y => cayInv (y * cis (-a))) ω := by
    have h1 : ContinuousAt cayInv (ω * cis (-a)) := by
      rw [hωcis]; unfold cayInv
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) hden
    exact ContinuousAt.comp (f := fun y : ℂ => y * cis (-a)) h1 (by fun_prop)
  have hinv0 : cayInv (ω * cis (-a)) = w₀ := by rw [hωcis, cayInv_cay (by simp)]
  have hTw : Tendsto (fun x => cayInv (Θ x * cis (-a))) (𝓝[H] 0) (𝓝 (w₀:ℂ)) := by
    have := hinvc.tendsto.comp hTω
    rwa [hinv0] at this
  have hlim : Tendsto (fun x => g (f (y + x))) (𝓝[H] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x => U (cayInv (Θ x * cis (-a)))) (𝓝[H] 0) (𝓝 0) := by
      have := hUc.tendsto.comp hTw
      rwa [hU0] at this
    have h0 : halfDisk η ∈ 𝓝[H] (0:ℂ) := by
      have := halfDisk_mem_nhdsWithin (r := η) (x := 0) ⟨by linarith, hη0⟩
      rwa [Complex.ofReal_zero] at this
    refine h1.congr' ?_
    filter_upwards [h0, hTw.eventually (isOpen_ball.mem_nhds hw₀u)] with x hx hxu
    have hyn : ‖Θ x * cis (-a)‖ < 1 := by
      rw [norm_mul, norm_cis, mul_one]; simpa using hΘm hx
    rw [hUg ⟨cayInv_im hyn, hxu⟩]
    change g (Ψ (cis a * cay (cayInv (Θ x * cis (-a))))) = _
    rw [cay_cayInv (one_add_ne hyn), mul_left_comm, show cis a * cis (-a) = 1 by
      rw [cis, cis, ← Complex.exp_add]; simp, mul_one, hΨΘ x hx]
  have hback := N30_4Fin.tendsto_add_real y (-y)
  rw [neg_add_cancel, Complex.ofReal_zero] at hback
  refine (hlim.comp hback).congr fun w => ?_
  show g (f (y + (((-y : ℝ) : ℂ) + w))) = g (f w)
  congr 2; push_cast; ring

/-- **From countably many charts to all bank charts.** -/
theorem odd_all {W B : Set ℂ} {Ψ : ℕ → ℂ → ℂ} {N : Set ℕ} (hΨ : ∀ n ∈ N, Disk W (Ψ n))
    (hcov : ∀ J ⊆ W, IsPreconnected J → IsOpen J → J.Nonempty → ∃ n ∈ N, J ⊆ Ψ n '' ball 0 1) (hBo : IsOpen B) {g : ℂ → ℝ}
    (hh : Harmonic B g)
    (hg : ∀ n ∈ N, ∀ a ρ : ℚ, 0 < ρ → MapsTo (Ψ n ∘ discChart a) (halfDisk ρ) B →
      ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (g ∘ (Ψ n ∘ discChart a)))
    {f : ℂ → ℂ} {r : ℝ} (hf : bankChart W r f) (hB : MapsTo f (halfDisk r) B) {u : ℝ} (hu : u ∈ Ioo 0 r) :
    oddAcross u (g ∘ f) := by
  obtain ⟨n, hn, hJ⟩ := hcov (f '' halfDisk r) (image_subset_iff.2 hf.2.2.2.1)
    ((isPreconnected_halfDisk r).image f hf.2.1.continuousOn)
    (SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_halfDisk r) hf.2.1 hf.2.2.1) ((halfDisk_nonempty hf.1).image _)
  refine N30_4Fin.odd_of_tendsto (LQGMetric.harmonicOnNhd_comp_holo hBo (isOpen_halfDisk r) hh hf.2.1 hB) (fun y hy => ?_) hu
  exact tendsto_bank (hΨ n hn) hf (fun w hw => hJ ⟨w, hw, rfl⟩) hB (hg n hn) hy

end IGBlueprint.Lib.N43_5Fin
