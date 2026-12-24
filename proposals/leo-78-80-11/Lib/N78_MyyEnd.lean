import IGBlueprint.Lib.N78_MvqNu
import IGBlueprint.Lib.N78_MvqSid

/-!
# Node 78.1, `TieStep`: the end of a simple line has one access

`one_access`: the end of a line which starts outside the half plane is reached from one boundary point only. `one_bank`: so each map into the component
tends there to the same real point. `tip_near`: every univalent map into the complement of the line which sends a real point to the tip has the values `-lam`
to the left and `lam` to the right of this point, with one integer (from the chart `Tip`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Myy

open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm IGBlueprint.Lib.N78_Mvq

local notation "I" => unitInterval

/-- Without its end the line is connected to the outside. -/
theorem comps_one {c : Curve} {p : Sph} (h0 : c.run 0 ∉ half) (hp : c.run 1 = p) (hph : p ∈ half) (honce : ∀ v ∈ I, c.run v = p → v = 1) :
    ∃ U, componentsOf (wl c \ {p}) ⊆ {U} := by
  have hA : IsPreconnected (halfᶜ ∪ c.run '' Ico 0 1) :=
    N15_3Acc.isConnected_compl_half.isPreconnected.union _ h0 (mem_image_of_mem c.run (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, one_pos⟩))
      (run_conn c isPreconnected_Ico)
  have hAS : halfᶜ ∪ c.run '' Ico 0 1 ⊆ wl c \ {p} := by
    rintro x (hx | ⟨v, hv, rfl⟩)
    · exact ⟨.inl hx, fun e => hx (e ▸ hph)⟩
    · exact ⟨.inr ⟨v, ⟨hv.1, hv.2.le⟩, rfl⟩, fun e => hv.2.ne (honce v ⟨hv.1, hv.2.le⟩ e)⟩
  have hSA : wl c \ {p} ⊆ halfᶜ ∪ c.run '' Ico 0 1 := by
    rintro x ⟨hx | ⟨v, hv, rfl⟩, hxp⟩
    · exact .inl hx
    · exact .inr ⟨v, ⟨hv.1, hv.2.lt_of_ne fun e => hxp (e ▸ hp)⟩, rfl⟩
  have e : wl c \ {p} = halfᶜ ∪ c.run '' Ico 0 1 := Subset.antisymm hSA hAS
  have h1 : (0 : ℂ).im = 0 := rfl
  have hz : pt 0 ∈ halfᶜ ∪ c.run '' Ico 0 1 := .inl (N15_3Acc.mem_compl_half.2 (by simp))
  refine ⟨connectedComponentIn (wl c \ {p}) (pt 0), ?_⟩
  rintro _ ⟨z, hz', rfl⟩
  exact (connectedComponentIn_eq (hA.subset_connectedComponentIn hz hAS (hSA hz'))).symm

/-- **One access.** -/
theorem one_access {c : Curve} {p : Sph} {V : Set ℂ} (h0 : c.run 0 ∉ half) (hp : c.run 1 = p) (hph : p ∈ half) (honce : ∀ v ∈ I, c.run v = p → v = 1)
    (hV : IsComp (H \ c.finiteTrace) V) : ∃ g : SphereMap, Extended g disc (pt '' V) ∧ (accesses g p).encard ≤ 1 := by
  obtain ⟨g, hg, -⟩ := disc_chart (.inl h0) ⟨zero_le_one, le_rfl⟩ hp hph honce hV
  have hU : IsComp (wl c)ᶜ (pt '' V) := by rw [wl_compl]; exact N43_5Fin.isComp_pt hV
  obtain ⟨U, hUW⟩ := comps_one h0 hp hph honce
  refine ⟨g, hg, (SectorSeparation.accesses_le (wl_closed c) hU hg p ((toFinite _).subset hUW)).trans ((encard_le_encard hUW).trans ?_)⟩
  rw [encard_singleton]

/-- **A map which tends to the end** tends to its only boundary point in the coordinates of a chart (`two_banks` with one access). -/
theorem one_bank {V : Set ℂ} (hVo : IsOpen V) {g : SphereMap} {p : ℂ} (hg : Extended g disc (pt '' V)) (hacc : (accesses g (pt p)).encard ≤ 1)
    (hpV : p ∉ V) {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ H V) {a b : ℝ} (hc : ContinuousOn ψ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo a b))
    (hout : ∀ x ∈ Ioo a b, ψ (x : ℂ) ∉ V) {y₁ : ℝ} (h1 : y₁ ∈ Ioo a b) (e1 : ψ y₁ = p)
    {φ : ℂ → ℂ} (hφ : ContinuousOn φ H) (hφV : MapsTo φ H V) {x : ℝ} (hl : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 p)) :
    Tendsto (fun u => invFunOn ψ H (φ u)) (𝓝[H] (x : ℂ)) (𝓝 (y₁ : ℂ)) := by
  obtain ⟨hG, hGp⟩ := coord_conf hg
  have hF := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  set F := invFunOn (localCoord g) (ball 0 1) with hFd
  have hGF : ∀ v ∈ V, localCoord g (F v) = v := fun v hv => hG.2.surjOn.rightInvOn_invFunOn hv
  have hgF : ∀ v ∈ V, g (pt (F v)) = pt v := fun v hv => by rw [hGp _ (hF.2.mapsTo hv), hGF v hv]
  have hψlim : ∀ y ∈ Ioo a b, Tendsto ψ (𝓝[H] (y : ℂ)) (𝓝 (ψ y)) := fun y hy =>
    (hc y (.inr ⟨y, hy, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
  set Θ : ℂ → ℂ := fun u => F (ψ u) with hΘ
  have hΘd : DifferentiableOn ℂ Θ H := hF.1.comp hψ.1 hψ.2.mapsTo
  have hΘm : MapsTo Θ H (ball 0 1) := fun u hu => hF.2.mapsTo (hψ.2.mapsTo hu)
  have hΘ1 : ∀ y ∈ Ioo a b, Tendsto (fun u => ‖Θ u‖) (𝓝[H] (y : ℂ)) (𝓝 1) := fun y hy =>
    lim_circle hF hVo hψ.2.mapsTo (hout y hy) (hψlim y hy)
  obtain ⟨ω, n1, l1, c1⟩ := omega hΘd hΘm hΘ1 h1
  have hpU : pt p ∉ pt '' V := by rintro ⟨v, hv, e⟩; exact hpV (OnePoint.coe_injective e ▸ hv)
  have hdc : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ closure disc := fun z hz => subset_closure (mem_image_of_mem pt hz)
  have A1 : pt ω ∈ accesses g (pt p) := by
    have hnb := bot_real' y₁
    have t1 : Tendsto (fun u => pt (Θ u)) (𝓝[H] (y₁ : ℂ)) (𝓝[closure disc] (pt ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto ω).comp l1, by filter_upwards [self_mem_nhdsWithin] with u hu using hdc _ (hΘm hu)⟩
    have hωc : pt ω ∈ closure disc := isClosed_closure.mem_of_tendsto (tendsto_nhdsWithin_iff.1 t1).1 (tendsto_nhdsWithin_iff.1 t1).2
    refine mem_acc hg hpU hωc (tendsto_nhds_unique ((hg.2 _ hωc).tendsto.comp t1) (((OnePoint.continuous_coe.tendsto p).comp (e1 ▸ hψlim _ h1)).congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with u hu using (hgF _ (hψ.2.mapsTo hu)).symm
  have hsub : (accesses g (pt p)).Subsingleton := encard_le_one_iff_subsingleton.1 hacc
  have hfin : {w | w ∈ closure disc ∧ g w = pt p}.Finite := hsub.finite.subset fun w hw => mem_acc hg hpU hw.1 hw.2
  obtain ⟨w, hw, hwp, hwl⟩ := lim_of_fibre isClosed_closure.isCompact hg.2 hfin (μ := fun u => pt (F (φ u)))
    (OnePoint.continuous_coe.comp_continuousOn (hF.1.continuousOn.comp hφ hφV)) (fun u hu => hdc _ (hF.2.mapsTo (hφV hu))) (x := x)
    (((OnePoint.continuous_coe.tendsto p).comp hl).congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (hgF _ (hφV hu)).symm))
  have e : w = pt ω := hsub (mem_acc hg hpU hw hwp) A1
  have l3 : Tendsto (fun u => F (φ u)) (𝓝[H] (x : ℂ)) (𝓝 ω) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 (show Tendsto (fun u => pt (F (φ u))) (𝓝[H] (x : ℂ)) (𝓝 (pt ω)) from e ▸ hwl)
  refine Metric.tendsto_nhds.2 fun ρ hρ => ?_
  obtain ⟨δ, hδ, hs⟩ := c1 ρ hρ
  filter_upwards [l3.eventually (ball_mem_nhds ω hδ), self_mem_nhdsWithin] with u hu huH
  obtain ⟨v, hv, e⟩ := hs ⟨hu, hF.2.mapsTo (hφV huH)⟩
  have h5 : ψ v = φ u := hF.2.injOn (hψ.2.mapsTo hv.1) (hφV huH) e
  rw [← h5, hψ.2.injOn.leftInvOn_invFunOn hv.1]
  exact hv.2

variable {q : ℝ} {gY : ℂ → ℝ} {Y : Curve} {σ : ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {yl yr : ℝ → ℝ}

/-- **The tip in the coordinates of the chart `Tip`.** -/
theorem nu_tip (hs : Y.Simple) (hstart : Y.run 0 ∉ half) (h0 : 0 ≤ σ) (h1 : σ < 1) (hin : ∀ v ∈ Icc σ 1, Y.run v ∈ half) (hT : Tip q gY Y σ ψ b yl yr)
    {φ : ℂ → ℂ} {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e) (hφ : Mp φ s e) (hφY : MapsTo φ H (H \ Y.finiteTrace)) (hp : pt (φ x₀) = Y.run 1) :
    MapsTo φ H (ψ '' H) ∧ Tendsto (fun w => invFunOn ψ H (φ w)) (𝓝[H] (x₀ : ℂ)) (𝓝 (yl 1 : ℂ)) := by
  have hF := tip_folded hs h0 h1 hT
  have mu : (1 : ℝ) ∈ Ioc σ 1 := ⟨h1, le_rfl⟩
  have muc : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have uI : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨z₀, hz₀, hd, hi, him, -⟩ := id hT.chart
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hψY : ψ '' H ⊆ H \ Y.finiteTrace := him ▸ connectedComponentIn_subset _ _
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have clos : ∀ {f : ℂ → ℂ} {x : ℝ}, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (f x)) → pt (f x) = Y.run 1 → Y.run 1 ∈ closure (pt '' (f '' H)) := by
    intro f x hl he
    have hnb := bot_real' x
    rw [← he]
    exact mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto _).comp hl) (by
      filter_upwards [self_mem_nhdsWithin] with w hw using mem_image_of_mem pt (mem_image_of_mem f hw))
  have hψl := hF.mp.lim (hF.inL 1 mu)
  have hφV : MapsTo φ H (ψ '' H) := by
    intro w hw
    have h3 := same_comp hs hstart h0 h1 hin mu (hHc.image ψ hd.continuousOn) (hHc.image φ hφ.diff.continuousOn) hψY (image_subset_iff.2 hφY)
      (clos hψl (hT.left 1 muc)) (clos (hφ.lim hx) hp) (mem_image_of_mem ψ hI) (mem_image_of_mem φ hw)
    rw [him]
    have h4 : ψ Complex.I ∈ connectedComponentIn (H \ Y.finiteTrace) z₀ := him ▸ mem_image_of_mem ψ hI
    rwa [connectedComponentIn_eq h4]
  refine ⟨hφV, ?_⟩
  have hVo : IsOpen (ψ '' H) := by rw [him]; exact (open_off Y).connectedComponentIn
  have hψc : IsConformalBijection ψ H (ψ '' H) := ⟨hd, hi.bijOn_image⟩
  obtain ⟨g, hg, hacc⟩ := one_access (V := ψ '' H) hstart (hp.symm : Y.run 1 = pt (φ x₀)) (hp ▸ hin 1 muc)
    (fun v hv e => hs hv uI (e.trans hp)) ⟨z₀, hz₀, him⟩
  have hsI : Icc σ 1 ⊆ I := Icc_subset_Icc_left h0
  have onY : ∀ {w : ℂ} {v : ℝ}, v ∈ Icc σ 1 → pt w = Y.run v → w ∉ ψ '' H := fun hv e h => (hψY h).2 (show pt _ ∈ Y.trace from e ▸ ⟨_, hsI hv, rfl⟩)
  have hout : ∀ x ∈ Ioo (yl σ) (yr σ), ψ (x : ℂ) ∉ ψ '' H := by
    intro x hx
    rcases le_total x (yl 1) with h | h
    · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc h1.le hT.contL ⟨hx.1.le, h⟩
      exact onY hv (hT.left v hv)
    · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc' h1.le hT.contR ⟨hT.tip ▸ h, hx.2.le⟩
      exact onY hv (hT.right v hv)
  exact one_bank hVo hg hacc (onY muc hp) hψc hF.mp.cont hout (hF.inL 1 mu) (pt_inj ((hT.left 1 muc).trans hp.symm)) hφ.diff.continuousOn hφV (hφ.lim hx)

/-- **The values near the tip, with one integer.** -/
theorem tip_near (hs : Y.Simple) (hstart : Y.run 0 ∉ half) (h0 : 0 ≤ σ) (h1 : σ < 1) (hin : ∀ v ∈ Icc σ 1, Y.run v ∈ half) (hT : Tip q gY Y σ ψ b yl yr)
    {φ : ℂ → ℂ} {a : ℂ → ℝ} (la : Lift H φ a) {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e) (hφ : Mp φ s e) (hφY : MapsTo φ H (H \ Y.finiteTrace))
    (hp : pt (φ x₀) = Y.run 1) (hb : ∀ x ∈ Ioo s e, φ (x : ℂ) ∈ Y.finiteTrace ∨ (φ (x : ℂ)).im = 0) :
    ∃ n : ℤ, ∃ δ > 0, HasVal q gY φ a (x₀ - δ) x₀ (-lam q - chi q * (2 * π * n)) ∧ HasVal q gY φ a x₀ (x₀ + δ) (lam q - chi q * (2 * π * n)) := by
  obtain ⟨hφV, hν⟩ := nu_tip hs hstart h0 h1 hin hT hx hφ hφY hp
  have hF := tip_folded hs h0 h1 hT
  have mu : (1 : ℝ) ∈ Ioc σ 1 := ⟨h1, le_rfl⟩
  have m1 : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have mσ : σ ∈ Icc σ 1 := ⟨le_rfl, h1.le⟩
  obtain ⟨z₀, hz₀, hd, hi, him, lb⟩ := id hT.chart
  have hψY : ψ '' H ⊆ H \ Y.finiteTrace := him ▸ connectedComponentIn_subset _ _
  have hψc : IsConformalBijection ψ H (ψ '' H) := ⟨hd, hi.bijOn_image⟩
  have hνc := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hψc
  set h : ℂ → ℂ := fun w => invFunOn ψ H (φ w) with hh
  have hhd : DifferentiableOn ℂ h H := hνc.1.comp hφ.diff hφV
  have hhm : MapsTo h H H := fun w hw => hνc.2.mapsTo (hφV hw)
  have hhi : InjOn h H := hνc.2.injOn.comp hφ.inj hφV
  have hhe : ∀ u ∈ H, φ u = ψ (h u) := fun u hu => (invFunOn_eq (hφV hu)).symm
  have lC := lift_div hhd hhm hd hhe la lb
  have hL := hF.inL 1 mu
  -- near the tip the coordinates tend to real points
  obtain ⟨ρ, hρ, hρL, hρR⟩ : ∃ ρ > 0, yl σ < yl 1 - ρ ∧ yl 1 + ρ < yr σ :=
    ⟨min (yl 1 - yl σ) (yr σ - yl 1) / 2, half_pos (lt_min (by linarith [hL.1]) (by linarith [hL.2])),
      by linarith [min_le_left (yl 1 - yl σ) (yr σ - yl 1), hL.1], by linarith [min_le_right (yl 1 - yl σ) (yr σ - yl 1), hL.2]⟩
  set K : Set ℂ := closedBall (yl 1 : ℂ) ρ ∩ {w | 0 ≤ w.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKs : K ⊆ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (yl σ) (yr σ) := fun w hw => by
    rcases (show 0 ≤ w.im from hw.2).eq_or_lt with h2 | h2
    · have e1 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h2])
      have h3 := mem_closedBall.1 hw.1
      rw [e1, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
      have h4 := abs_le.1 h3
      exact .inr ⟨w.re, ⟨by linarith [h4.1], by linarith [h4.2]⟩, e1.symm⟩
    · exact .inl h2
  obtain ⟨δ₀, hδ₀, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hν.eventually (closedBall_mem_nhds _ hρ))
  set δ := min δ₀ (min (x₀ - s) (e - x₀)) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have d1 : δ ≤ δ₀ := min_le_left _ _
  have d2 : δ ≤ x₀ - s := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ e - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  have him0 : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Tendsto (fun u => (h u).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hxx
    have hxs : x ∈ Ioo s e := ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
    have hbx : (x : ℂ) ∈ ball (x₀ : ℂ) δ₀ := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
    have hev : ∀ᶠ u in 𝓝[H] (x : ℂ), h u ∈ K ∧ φ u = ψ (h u) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hbx)] with u hu hu'
      exact ⟨⟨h2 ⟨hu', hu⟩, (show 0 < (h u).im from hhm hu).le⟩, hhe u hu⟩
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨w, hw, hUw⟩ := hKc.ultrafilter_le_nhds (U.map h) (le_principal_iff.2 (hU (hev.mono fun u hu => hu.1)))
    have hUw' : Tendsto h (U : Filter ℂ) (𝓝 w) := hUw
    have hUK : Tendsto h (U : Filter ℂ) (𝓝[H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (yl σ) (yr σ)] w) :=
      tendsto_nhdsWithin_iff.2 ⟨hUw', (hev.filter_mono hU).mono fun u hu => hKs hu.1⟩
    have e1 : ψ w = φ x := tendsto_nhds_unique (((hF.mp.cont w (hKs hw)).tendsto.comp hUK).congr' ((hev.filter_mono hU).mono fun u hu => hu.2.symm)) ((hφ.lim hxs).mono_left hU)
    have hwi : w.im = 0 := by
      refine le_antisymm (not_lt.1 fun h3 => ?_) hw.2
      have h4 := hψY (mem_image_of_mem ψ (show w ∈ H from h3))
      rw [e1] at h4
      rcases hb x hxs with h5 | h5
      · exact h4.2 h5
      · exact (show 0 < (φ x).im from h4.1).ne' h5
    have := (Complex.continuous_im.tendsto w).comp hUw'
    rwa [hwi] at this
  obtain ⟨n, m, k1, k2, k3, k4, -⟩ := wall_lift hhd hhm hhi lC (by linarith : x₀ - δ < x₀ + δ) him0
  have hx0 : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hnb := bot_real' x₀
  have hm0 : m x₀ = yl 1 := Complex.ofReal_injective (tendsto_nhds_unique ((k3 x₀ hx0).mono_right nhdsWithin_le_nhds) hν)
  have hmc := k2.continuousAt (isOpen_Ioo.mem_nhds hx0)
  have hmev : ∀ᶠ x in 𝓝 x₀, m x ∈ Ioo (yl σ) (yr σ) := hmc.eventually (by rw [hm0]; exact isOpen_Ioo.mem_nhds hL)
  obtain ⟨δ', hδ', h3⟩ := Metric.eventually_nhds_iff_ball.1 hmev
  have hrange : ∀ x : ℝ, |x - x₀| < min δ δ' → x ∈ Ioo (x₀ - δ) (x₀ + δ) ∧ m x ∈ Ioo (yl σ) (yr σ) := fun x hxx => by
    have h4 := abs_lt.1 (hxx.trans_le (min_le_left _ _))
    exact ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, h3 x (by rw [mem_ball, Real.dist_eq]; exact hxx.trans_le (min_le_right _ _))⟩
  have hval : ∀ {x v : ℝ}, x ∈ Ioo (x₀ - δ) (x₀ + δ) → Tendsto (fun u => gY (ψ u) - chi q * b u) (𝓝[H] ((m x : ℝ) : ℂ)) (𝓝 v) →
      Tendsto (fun u => gY (φ u) - chi q * a u) (𝓝[H] (x : ℂ)) (𝓝 (v - chi q * (2 * π * n))) := fun {x v} hxx hv => by
    refine ((hv.comp (k3 x hxx)).sub ((k4 x hxx).const_mul (chi q))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    show gY (ψ (h u)) - chi q * b (h u) - chi q * (a u - b (h u)) = _
    rw [hhe u hu]; ring
  refine ⟨n, min δ δ', lt_min hδ0 hδ', fun x hxx => ?_, fun x hxx => ?_⟩
  · obtain ⟨r1, r2⟩ := hrange x (by rw [abs_lt]; exact ⟨by linarith [hxx.1], by linarith [hxx.2, lt_min hδ0 hδ']⟩)
    exact hval r1 (hT.valL _ ⟨r2.1, hm0 ▸ k1 r1 hx0 hxx.2⟩)
  · obtain ⟨r1, r2⟩ := hrange x (by rw [abs_lt]; exact ⟨by linarith [hxx.1, lt_min hδ0 hδ'], by linarith [hxx.2]⟩)
    exact hval r1 (hT.valR _ ⟨hT.tip ▸ hm0 ▸ k1 hx0 r1 hxx.1, r2.2⟩)

end IGBlueprint.Lib.N78_Myy
