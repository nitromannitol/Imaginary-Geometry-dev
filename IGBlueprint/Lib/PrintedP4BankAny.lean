import IGBlueprint.Lib.N30_2FinBank
import IGBlueprint.RealReadings
import IGBlueprint.Lib.PrintedP4BankAnyA
import IGBlueprint.Lib.N59_2FinChart
import IGBlueprint.Lib.N4_6PullCongr
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# From the cell charts to every chart of a bank

`K` is a closed set and `g` a field whose pullback has boundary value zero on every cell chart next to `K`. Then the
pullback of `g` has boundary value zero on every conformal half disc which lies off `K` and has its diameter on `K`,
near its centre.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex InteractingSLE
open scoped NNReal ENNReal Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin LQGMetric

namespace IGBlueprint.PrintedIV

/-- **Zero boundary value passes from the cell charts to every chart of a bank.** `O` is the set in which the small
discs of the charts must lie; only charts with centre in the half plane are asked for. -/
theorem bank_any_chart {O K : Set ℂ} (hO : IsOpen O) (hK : IsClosed K) {Gs : ℕ → ℕ → ℂ → ℂ}
    (hGs : CellMaps K Gs) {g : HField}
    (hg : ∀ c : ChartIdx, c.ok O K Gs → ratDiscCenter c.centre ∈ H →
      boundaryValue (pullAdd (hCap c.radius) (cutChart Gs c) (fun _ => 0) g : Fld (hCap c.radius))
        (Ioo (-((c.radius : ℝ) / 4)) ((c.radius : ℝ) / 4)) 0)
    {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn Φ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r})
    (hi : InjOn Φ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r}) (hd : DifferentiableOn ℂ Φ (halfDisk r))
    (hbank : ∀ t ∈ Ioo (-r) r, Φ (t : ℂ) ∈ K) (hm : MapsTo Φ (halfDisk r) (H \ K)) (h0 : Φ 0 ∈ O) :
    ∃ r' ∈ Ioc 0 r, ∀ s ∈ Ioc 0 r',
      boundaryValue (pullAdd (hCap s) Φ (fun _ => 0) g : Fld (hCap s)) (Ioo (-s) s) 0 := by
  have hsmem : ∀ x : ℝ, x ∈ Ioo (-r) r → (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r} := fun x hx =>
    ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx⟩
  have h0m : (0:ℂ) ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r} := ⟨by simp, by simpa using hr⟩
  -- the discs around the bank point
  have hne : Φ ((r/2 : ℝ) : ℂ) ≠ Φ 0 := fun h => by
    have h1 := hi (hsmem (r/2) ⟨by linarith, by linarith⟩) h0m h
    have h2 : r/2 = 0 := by exact_mod_cast h1
    linarith
  obtain ⟨k, hpk, hk⟩ := exists_ratDisc (hO.sdiff (isClosed_singleton (x := Φ ((r/2 : ℝ) : ℂ))))
    (show Φ 0 ∈ O \ {Φ ((r/2 : ℝ) : ℂ)} from ⟨h0, fun h => hne h.symm⟩)
  obtain ⟨k', hpk', hk'⟩ := exists_ratDisc isOpen_ball hpk
  have hKout : ¬ K ⊆ closedBall (ratDiscCenter k) (ratDiscRadius k) := fun h =>
    (hk (h (hbank _ ⟨by linarith, by linarith⟩))).2 rfl
  have hev : ∀ᶠ w in 𝓝[{z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r}] (0:ℂ),
      Φ w ∈ ball (ratDiscCenter k') (ratDiscRadius k') :=
    (hc 0 h0m).eventually (isOpen_ball.mem_nhds hpk')
  obtain ⟨η₀, hη₀, hη₀b⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set η := min η₀ r with hη
  have hη0 : 0 < η := lt_min hη₀ hr
  have hηr : η ≤ r := min_le_right _ _
  have hsh : ∀ w ∈ halfDisk η, w ∈ halfDisk r ∧ Φ w ∈ ball (ratDiscCenter k') (ratDiscRadius k') := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_halfDisk.1 hw
    refine ⟨halfDisk_mono hηr hw, hη₀b ?_ ⟨h1.le, h2.trans_le hηr⟩⟩
    rw [dist_zero_right]; exact h2.trans_le (min_le_left _ _)
  have hsubS : halfDisk η ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < r} := fun w hw => by
    obtain ⟨h1, h2⟩ := mem_halfDisk.1 hw
    exact ⟨h1.le, h2.trans_le hηr⟩
  have hFd : DifferentiableOn ℂ Φ (halfDisk η) := hd.mono (halfDisk_mono hηr)
  have hFi : InjOn Φ (halfDisk η) := hi.mono hsubS
  set J := Φ '' halfDisk η with hJ
  have hJk' : J ⊆ ball (ratDiscCenter k') (ratDiscRadius k') := by
    rintro _ ⟨z, hz, rfl⟩; exact (hsh z hz).2
  have hJH : J ⊆ H \ K := by
    rintro _ ⟨z, hz, rfl⟩; exact hm (hsh z hz).1
  have hJo : IsOpen J := SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_halfDisk η) hFd hFi
  obtain ⟨x₁, hx₁⟩ : J.Nonempty := (halfDisk_nonempty hη0).image _
  obtain ⟨cc, hcx, hcc⟩ := exists_ratDisc hJo hx₁
  have hcJ : ratDiscCenter cc ∈ J := hcc (mem_closedBall_self (ratDisc_radius_pos hcx).le)
  have hJW : J ⊆ ball (ratDiscCenter k) (ratDiscRadius k) \ K := fun z hz =>
    ⟨hk' (ball_subset_closedBall (hJk' hz)), (hJH hz).2⟩
  have hcW := hJW hcJ
  set V := cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter cc) K with hV
  have hJV : J ⊆ V := ((isPreconnected_halfDisk η).image Φ hFd.continuousOn).subset_connectedComponentIn hcJ hJW
  have hG := hGs k cc hcW hKout
  have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  -- the change of chart
  let Θ : ℂ → ℂ := fun w => Function.invFunOn (Gs k cc) (ball 0 1) (Φ w)
  have hΘd : DifferentiableOn ℂ Θ (halfDisk η) := hinv.1.comp hFd fun w hw => hJV ⟨w, hw, rfl⟩
  have hΘm : MapsTo Θ (halfDisk η) (ball 0 1) := fun w hw => hinv.2.mapsTo (hJV ⟨w, hw, rfl⟩)
  have hGΘ : ∀ w ∈ halfDisk η, Gs k cc (Θ w) = Φ w := fun w hw =>
    Function.invFunOn_eq (hG.2.surjOn (hJV ⟨w, hw, rfl⟩))
  have hΘ1 : ∀ x ∈ Ioo (-η) η, Tendsto (fun z => ‖Θ z‖) (𝓝[H] (x:ℂ)) (𝓝 1) := fun x hx => by
    have hx' : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine norm_inv_tendsto hG (z := Φ) (p := Φ (x : ℂ)) ?_ ?_ ?_
    · filter_upwards [halfDisk_mem_nhdsWithin hx] with w hw using hJV ⟨w, hw, rfl⟩
    · exact fun h => (cell_subset _ _ _ _ h).2 (hbank _ hx')
    · refine (hc _ (hsmem x hx')).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      exact Filter.mem_of_superset (halfDisk_mem_nhdsWithin hx) hsubS
  obtain ⟨ω, hω, hTω, hcov⟩ := boundary_value hη0 hΘd hΘm hΘ1
  obtain ⟨δ, hδ, hsub⟩ := hcov η hη0
  obtain ⟨a, ρ, w₀, hw₀, haω, hmaps⟩ := bankAny_discChart hω hδ
  let j : ChartIdx := ⟨k, k', cc, a, ρ⟩
  have hjJ : MapsTo (j.map Gs) (halfDisk j.radius) J := fun v hv => by
    obtain ⟨w, hw, he⟩ := hsub (hmaps hv)
    refine ⟨w, hw.1, ?_⟩
    show Φ w = Gs k cc (discChart a v)
    rw [← he]
    exact (hGΘ w hw.1).symm
  have hρ : (0:ℝ) < ρ := by linarith [abs_nonneg w₀]
  have hj : j.ok O K Gs := ⟨by exact_mod_cast hρ, fun v hv => (hk (ball_subset_closedBall (hk' hv))).1,
    hk', hcW, hKout, fun v hv => ball_subset_closedBall (hJk' (hjJ hv))⟩
  have hbv := hg j hj (hJH hcJ).1
  -- the reflected change of chart
  obtain ⟨q₁, hq₁, hq₁η, F, hFa, hFΘ, hF1, hF2⟩ := bankAny_reflected hη0 hΘd hΘm hΘ1
  have h0q : (0:ℂ) ∈ ball (0:ℂ) q₁ := mem_ball_self hq₁
  have hFc : ContinuousAt F 0 := (hFa.differentiableAt (isOpen_ball.mem_nhds h0q)).continuousAt
  have hF0 : F 0 = ω := by
    have h4 : halfDisk q₁ ∈ 𝓝[H] ((0:ℝ):ℂ) := halfDisk_mem_nhdsWithin ⟨by linarith, hq₁⟩
    rw [Complex.ofReal_zero] at h4
    have hnb : NeBot (𝓝[H] (0:ℂ)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : closure (H : Set ℂ) = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]
      exact le_refl (0:ℝ)
    have hT : Tendsto F (𝓝[H] 0) (𝓝 (F 0)) := hFc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hT.congr' ?_) hTω
    filter_upwards [h4] with z hz using hFΘ hz
  have hωcis : ω * cis (-a) = cay w₀ := by
    rw [← haω, discChart, mul_right_comm, cis, cis, ← Complex.exp_add]; simp
  have hden : 1 + F 0 * cis (-a) ≠ 0 := by
    rw [hF0, hωcis]; exact cay_ne (by simp)
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.eventually_nhds_iff.1
    (((continuousAt_const.add (hFc.mul continuousAt_const)).eventually_ne hden).and
      (isOpen_ball.eventually_mem h0q))
  have hδ₁q : δ₁ ≤ q₁ := by
    by_contra hcon
    have hx : (q₁ : ℂ) ∈ ball (0:ℂ) δ₁ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₁]
      exact not_le.1 hcon
    have := (hδ₁b hx).2
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₁] at this
    exact lt_irrefl _ this
  let G : ℂ → ℂ := fun z => cayInv (F z * cis (-a))
  have hb1 : ∀ z ∈ ball (0:ℂ) δ₁, 1 + F z * cis (-a) ≠ 0 ∧ z ∈ ball (0:ℂ) q₁ := fun z hz => hδ₁b hz
  have hGd : DifferentiableOn ℂ G (ball 0 δ₁) := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w => F w * cis (-a)) z :=
      (hFa.differentiableAt (isOpen_ball.mem_nhds (hb1 z hz).2)).mul_const _
    exact (((differentiableAt_const _).mul ((differentiableAt_const _).sub h1)).div
      ((differentiableAt_const _).add h1) (hb1 z hz).1).differentiableWithinAt
  have hGim : ∀ z ∈ ball (0:ℂ) δ₁, (G z).im = (1 - ‖F z‖ ^ 2) / ‖1 + F z * cis (-a)‖ ^ 2 := by
    intro z hz
    change (cayInv _).im = _
    rw [bankAny_cayInv_im (hb1 z hz).1, norm_mul, IGBlueprint.Lib.N30_2Fin.norm_cis, mul_one]
  have hGr : ∀ z ∈ ball (0:ℂ) δ₁, z.im = 0 → (G z).im = 0 := fun z hz h => by
    rw [hGim z hz, hF1 z (hb1 z hz).2 h]; simp
  have hGl : ∀ z ∈ ball (0:ℂ) δ₁, z.im < 0 → (G z).im < 0 := fun z hz h => by
    rw [hGim z hz]
    have h1 := hF2 z (hb1 z hz).2 h
    exact div_neg_of_neg_of_pos (by nlinarith) (by have := norm_pos_iff.2 (hb1 z hz).1; positivity)
  have hhd : ∀ z ∈ H ∩ ball (0:ℂ) δ₁, z ∈ halfDisk q₁ ∧ z ∈ halfDisk η ∧ F z = Θ z ∧ ‖F z‖ < 1 := by
    intro z hz
    have h1 : z ∈ halfDisk q₁ :=
      mem_halfDisk.2 ⟨hz.1, by simpa using (hb1 z hz.2).2⟩
    have h2 := halfDisk_mono hq₁η h1
    refine ⟨h1, h2, hFΘ h1, ?_⟩
    rw [hFΘ h1]
    simpa using hΘm h2
  have hGu : ∀ z ∈ H ∩ ball (0:ℂ) δ₁, 0 < (G z).im := fun z hz => by
    refine cayInv_im ?_
    rw [norm_mul, IGBlueprint.Lib.N30_2Fin.norm_cis, mul_one]
    exact (hhd z hz).2.2.2
  have hcayG : ∀ z ∈ ball (0:ℂ) δ₁, cay (G z) = F z * cis (-a) := fun z hz => cay_cayInv (hb1 z hz).1
  have hcc1 : cis a * cis (-a) = 1 := by rw [cis, cis, ← Complex.exp_add]; simp
  have hGi : InjOn G (H ∩ ball (0:ℂ) δ₁) := by
    intro z hz w hw he
    have h1 : F z = F w := by
      refine mul_right_cancel₀ (cis_ne_zero (-a)) ?_
      rw [← hcayG z hz.2, ← hcayG w hw.2, he]
    rw [(hhd z hz).2.2.1, (hhd w hw).2.2.1] at h1
    refine hFi (hhd z hz).2.1 (hhd w hw).2.1 ?_
    rw [← hGΘ z (hhd z hz).2.1, ← hGΘ w (hhd w hw).2.1, h1]
  -- the derivative is positive at the point
  have hRBC : InteractingSLE.R16.IsRealBoundaryConformal G 0 δ₁ := by
    unfold InteractingSLE.R16.IsRealBoundaryConformal
    rw [Complex.ofReal_zero]
    exact ⟨hGd.mono inter_subset_right, hGd.continuousOn.mono inter_subset_right, hGr, hGu, hGi⟩
  have hder0 := (hRBC.deriv_schwarzReflect_pos (y := 0) (mem_ball_self hδ₁)).2
  have hSd := hRBC.differentiableOn_schwarzReflect
  rw [Complex.ofReal_zero] at hder0 hSd
  have heq : EqOn (QuantumZipper.CA.schwarzReflect G) G (ball (0:ℂ) δ₁) := by
    obtain ⟨z₀, hz₀⟩ := halfDisk_nonempty hδ₁
    obtain ⟨hz₀1, hz₀2⟩ := mem_halfDisk.1 hz₀
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hSd.analyticOnNhd isOpen_ball)
      (hGd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (z₀ := z₀)
      (by simpa using hz₀2) ?_
    filter_upwards [(isOpen_halfDisk δ₁).mem_nhds hz₀] with z hz
    exact if_pos (mem_halfDisk.1 hz).1.le
  have hGder : 0 < (deriv G 0).re := by
    have h1 : QuantumZipper.CA.schwarzReflect G =ᶠ[𝓝 0] G := by
      filter_upwards [ball_mem_nhds (0:ℂ) hδ₁] with z hz using heq hz
    rwa [h1.deriv_eq] at hder0
  have hGda : ContinuousAt (deriv G) 0 :=
    ((hGd.analyticOnNhd isOpen_ball).deriv 0 (mem_ball_self hδ₁)).continuousAt
  obtain ⟨δ₂, hδ₂, hδ₂b⟩ := Metric.eventually_nhds_iff.1
    ((Complex.continuous_re.continuousAt.comp hGda).eventually (lt_mem_nhds hGder))
  set δ₃ := min δ₁ δ₂ with hδ₃
  have hδ₃0 : 0 < δ₃ := lt_min hδ₁ hδ₂
  have h31 : ball (0:ℂ) δ₃ ⊆ ball 0 δ₁ := ball_subset_ball (min_le_left _ _)
  have hcast : ((0:ℝ):ℂ) = 0 := Complex.ofReal_zero
  have hRH : N59_2Fin.RH G 0 δ₃ := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hcast]; exact hGd.mono h31
    · rw [hcast] at hx
      exact hGr _ (h31 hx) (by simp)
  obtain ⟨Ψ, r₁, ρ₁, hr₁, hr₁δ, hgerm⟩ := N59_2Fin.exists_germ hδ₃0 hRH
    (fun z hz h => by rw [hcast] at hz; exact hGl z (h31 hz) h)
    (fun z hz => by
      rw [hcast] at hz
      refine hδ₂b ?_
      exact (mem_ball.1 hz).trans_le (min_le_right _ _))
  have hG0 : G 0 = (w₀ : ℂ) := by
    change cayInv (F 0 * cis (-a)) = _
    rw [hF0, hωcis, cayInv_cay (by simp)]
  have hgq : (G ((0:ℝ):ℂ)).re = w₀ := by rw [hcast, hG0, Complex.ofReal_re]
  rw [hgq] at hgerm
  -- the two intervals
  have hρ1 : 0 < ρ₁ := by
    have := hgerm.maps (mem_ball_self hr₁)
    exact Metric.pos_of_mem_ball this
  set ε' := min (ρ₁/2) ((ρ:ℝ)/4 - |w₀|) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (by linarith)
  have hε'ρ : ε' < ρ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hε'w : ε' + |w₀| ≤ (ρ:ℝ)/4 := by linarith [min_le_right (ρ₁/2) ((ρ:ℝ)/4 - |w₀|)]
  have hGc : ContinuousAt G 0 := (hGd.differentiableAt (ball_mem_nhds _ hδ₁)).continuousAt
  obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.eventually_nhds_iff.1
    (hGc.eventually (isOpen_ball.mem_nhds (show G 0 ∈ ball (w₀:ℂ) ε' by
      rw [hG0]; exact mem_ball_self hε'0)))
  have hr₁r : r₁ ≤ r :=
    hr₁δ.trans ((min_le_left _ _).trans (hδ₁q.trans (hq₁η.trans hηr)))
  refine ⟨min ε₀ r₁, ⟨lt_min hε₀ hr₁, (min_le_right _ _).trans hr₁r⟩, fun s hs => ?_⟩
  have hsr₁ : s ≤ r₁ := hs.2.trans (min_le_right _ _)
  have hsδ₁ : s ≤ δ₁ := hsr₁.trans (hr₁δ.trans (min_le_left _ _))
  have hmG : MapsTo G (ball ((0:ℝ):ℂ) s) (ball (w₀:ℂ) ε') := fun z hz => by
    rw [hcast, mem_ball] at hz
    exact hε₀b (hz.trans_le (hs.2.trans (min_le_left _ _)))
  have hsH : ∀ z ∈ halfDisk s, z ∈ H ∩ ball (0:ℂ) δ₁ := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_halfDisk.1 hz
    exact ⟨h1, by simpa using h2.trans_le hsδ₁⟩
  have hpW : points (hCap s) = halfDisk s := (isOpen_halfDisk s).interior_eq
  have hpV : points (hCap ρ) = halfDisk ρ := (isOpen_halfDisk _).interior_eq
  have hballρ : ∀ z ∈ ball (w₀:ℂ) ε', ‖z‖ < (ρ:ℝ) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := norm_le_norm_add_norm_sub' z (w₀:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  have hcomp : MapsTo G (points (hCap s)) (points (hCap ρ)) := fun z hz => by
    rw [hpW] at hz
    rw [hpV]
    have h1 := hsH z hz
    refine mem_halfDisk.2 ⟨hGu z h1, hballρ _ (hmG ?_)⟩
    rw [hcast]
    simpa using (mem_halfDisk.1 hz).2
  have htr := N59_2Fin.bankAny_transport (U := hCap s) (V := hCap ρ) hgerm hsr₁ hε'ρ hmG
    (by
      rw [hpW, hcast]
      exact inter_comm _ _)
    (fun z hz => by
      rw [hpV]
      exact mem_halfDisk.2 ⟨hz.2, hballρ z hz.1⟩)
    (A := Ioo (-s) s) (B := Ioo (w₀ - ε') (w₀ + ε'))
    (fun y hy => by
      rw [N59_2Fin.ofReal_mem_ball, sub_zero]; exact abs_lt.2 hy)
    isOpen_Ioo
    (fun y hy => by
      rw [N59_2Fin.ofReal_mem_ball, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun y hy => by
      have h1 : G y ∈ ball (w₀:ℂ) ε' := hmG (by
        rw [N59_2Fin.ofReal_mem_ball, sub_zero]; exact abs_lt.2 hy)
      rw [mem_ball, dist_eq_norm] at h1
      have h2 := (Complex.abs_re_le_norm (G y - w₀)).trans_lt h1
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    (hB := pullAdd (hCap ρ) (cutChart Gs j) (fun _ => 0) g)
    (fun K' hK' hKH hKI => hbv K' hK' hKH (hKI.trans fun y hy => by
      have h1 := abs_le.1 (le_refl |w₀|)
      exact ⟨by linarith [hy.1, h1.1], by linarith [hy.2, h1.2]⟩))
  -- the composition
  have hcut : EqOn (cutChart Gs j) (j.map Gs) (points (hCap ρ)) := by
    rw [hpV]; exact cutChart_eqOn Gs j
  have hD : MapsTo (discChart a) (points (hCap ρ)) (ball 0 1) := by
    rw [hpV]; exact fun w hw => mapsTo_discChart _ (mem_halfDisk.1 hw).1
  have hHd : points (hCap ρ) ⊆ H := by
    rw [hpV]; exact fun w hw => (mem_halfDisk.1 hw).1
  have hcd : DifferentiableOn ℂ (cutChart Gs j) (points (hCap ρ)) :=
    (hG.1.comp ((differentiableOn_discChart _).mono hHd) hD).congr hcut
  have hci : InjOn (cutChart Gs j) (points (hCap ρ)) :=
    (hG.2.injOn.comp ((injOn_discChart _).mono hHd) hD).congr hcut.symm
  have hcm : MapsTo (cutChart Gs j) (points (hCap ρ)) (points hWin) := fun w hw => by
    rw [hcut hw]
    rw [hpV] at hw
    exact (hJH (hjJ hw)).1
  have hGdW : DifferentiableOn ℂ G (points (hCap s)) := by
    rw [hpW]; exact hGd.mono fun z hz => (hsH z hz).2
  have hGiW : InjOn G (points (hCap s)) := by
    rw [hpW]; exact hGi.mono fun z hz => hsH z hz
  have hcomp2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hCap ρ) (W := hCap s)
    (a := fun _ => 0) (b := fun _ => 0) hcd hci hcm continuousOn_const hGdW hGiW hcomp
    continuousOn_const g
  have hfin : pullAdd (hCap s) (cutChart Gs j ∘ G) (fun z => (fun _ => (0:ℝ)) (G z) + (fun _ => 0) z) g =
      pullAdd (hCap s) Φ (fun _ => 0) g := by
    refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => ?_) (fun z _ => add_zero _)
    have hzs : z ∈ halfDisk s := by rwa [hpW] at hz
    have h1 := hsH z hzs
    change cutChart Gs j (G z) = Φ z
    rw [hcut (hcomp hz)]
    change Gs k cc (cis a * cay (G z)) = Φ z
    rw [hcayG z h1.2, mul_left_comm, hcc1, mul_one, (hhd z h1).2.2.1]
    exact hGΘ z (hhd z h1).2.1
  rw [hcomp2, hfin] at htr
  exact htr

end IGBlueprint.PrintedIV
