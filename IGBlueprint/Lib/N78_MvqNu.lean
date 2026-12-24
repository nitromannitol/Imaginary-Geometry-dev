import IGBlueprint.Lib.N78_MvqSid
import IGBlueprint.Lib.N78_MvqFld
import IGBlueprint.Lib.N78_MvqLft
import IGBlueprint.Lib.N78_MvqGlu

/-!
# Node 78.1, `CornerStep`: the cusp seen from the tip of the stopped line

`tip_folded`: the chart at the tip is folded. `lift_near`: the map into the coordinates of this chart has boundary values near the merge point.
`nu_left`: a chart with the line `Y` on its left side tends to the left bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm

local notation "I" => unitInterval

variable {q : ℝ} {gY : ℂ → ℝ} {Y L : Curve} {u t σ : ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {yl yr : ℝ → ℝ}

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem open_off (c : Curve) : IsOpen (H \ c.finiteTrace) :=
  QuantumZipper.isOpen_H.sdiff ((N43_5Fin.isClosed_trace' c).preimage OnePoint.continuous_coe)

theorem tip_off (hT : Tip q gY Y σ ψ b yl yr) {w : ℂ} (hw : w ∈ H) : ψ w ∈ H ∧ pt (ψ w) ∉ Y.trace := by
  obtain ⟨z₀, -, -, -, him, -⟩ := hT.chart
  have h : ψ w ∈ connectedComponentIn (H \ Y.finiteTrace) z₀ := by rw [← him]; exact mem_image_of_mem ψ hw
  have h2 : ψ w ∈ H \ Y.finiteTrace := connectedComponentIn_subset _ _ h
  exact ⟨h2.1, h2.2⟩

theorem tip_folded (hs : Y.Simple) (h0 : 0 ≤ σ) (h1 : σ < 1) (hT : Tip q gY Y σ ψ b yl yr) : Folded ψ (yl σ) (yr σ) σ yl yr := by
  have hsub : Ioc σ 1 ⊆ Icc σ 1 := Ioc_subset_Icc_self
  have hsI : Icc σ 1 ⊆ I := Icc_subset_Icc_left h0
  have mσ : σ ∈ Icc σ 1 := ⟨le_rfl, h1.le⟩
  have m1 : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have o1 := hT.mono mσ m1 h1
  have o2 := hT.anti mσ m1 h1
  have o3 := hT.tip
  obtain ⟨z₀, -, hd, hi, -, -⟩ := id hT.chart
  refine ⟨⟨hd, hi, hT.cont.mono (union_subset_union_right _ (image_mono Ioo_subset_Icc_self))⟩, hT.contL.mono hsub, hT.contR.mono hsub, hT.mono.mono hsub,
    hT.anti.mono hsub, hT.tip, fun τ hτ => ⟨hT.mono mσ (hsub hτ) hτ.1, ?_⟩, fun τ hτ => ⟨?_, hT.anti mσ (hsub hτ) hτ.1⟩, fun τ hτ => ?_,
    fun τ hτ τ' hτ' e => ?_, fun w hw τ hτ e => ?_⟩
  · have := hT.mono.monotoneOn (hsub hτ) m1 hτ.2; linarith
  · have := hT.anti.antitoneOn (hsub hτ) m1 hτ.2; linarith
  · exact pt_inj ((hT.left τ (hsub hτ)).trans (hT.right τ (hsub hτ)).symm)
  · exact hs (hsI (hsub hτ)) (hsI (hsub hτ')) (by rw [← hT.left τ (hsub hτ), e, hT.left τ' (hsub hτ')])
  · exact (tip_off hT hw).2 ⟨τ, hsI (hsub hτ), by rw [← hT.left τ (hsub hτ), e]⟩

/-- A bank of the line near the time `u`: the real points near `z u` are on the line. -/
structure Bk (Y : Curve) (ψ : ℂ → ℂ) (σ : ℝ) (z : ℝ → ℝ) (u ρ : ℝ) : Prop where
  pos : 0 < ρ
  near : ∀ r : ℝ, |r - z u| < ρ → ∃ v ∈ Ioo σ 1, z v = r
  run : ∀ v ∈ Icc σ 1, pt (ψ (z v)) = Y.run v
  cont : ContinuousOn ψ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (z u - ρ) (z u + ρ))

theorem bk_of {z : ℝ → ℝ} {c d A B : ℝ} (hin : z u ∈ Ioo c d) (hcov : ∀ r ∈ Ioo c d, ∃ v ∈ Ioo σ 1, z v = r) (hsub : Ioo c d ⊆ Icc A B)
    (hr : ∀ v ∈ Icc σ 1, pt (ψ (z v)) = Y.run v) (hc : ContinuousOn ψ (H ∪ (fun x : ℝ => (x : ℂ)) '' Icc A B)) : ∃ ρ, Bk Y ψ σ z u ρ := by
  have hsub' : Ioo (z u - min (z u - c) (d - z u)) (z u + min (z u - c) (d - z u)) ⊆ Ioo c d := fun r hr => by
    have h1 := min_le_left (z u - c) (d - z u)
    have h2 := min_le_right (z u - c) (d - z u)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨min (z u - c) (d - z u), lt_min (by linarith [hin.1]) (by linarith [hin.2]), fun r hr => hcov r (hsub' ?_), hr,
    hc.mono (union_subset_union_right _ (image_mono (hsub'.trans hsub)))⟩
  have := abs_lt.1 hr
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem bk_left (hT : Tip q gY Y σ ψ b yl yr) (hu : u ∈ Ioo σ 1) : ∃ ρ, Bk Y ψ σ yl u ρ := by
  have h1 := hu.1.trans hu.2
  have mσ : σ ∈ Icc σ 1 := ⟨le_rfl, h1.le⟩
  have m1 : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have mu := Ioo_subset_Icc_self hu
  refine bk_of (c := yl σ) (d := yl 1) ⟨hT.mono mσ mu hu.1, hT.mono mu m1 hu.2⟩ (fun r hr => intermediate_value_Ioo h1.le hT.contL hr) ?_ hT.left hT.cont
  exact fun r hr => ⟨hr.1.le, hr.2.le.trans (hT.tip ▸ hT.anti.antitoneOn mσ m1 h1.le)⟩

theorem bk_right (hT : Tip q gY Y σ ψ b yl yr) (hu : u ∈ Ioo σ 1) : ∃ ρ, Bk Y ψ σ yr u ρ := by
  have h1 := hu.1.trans hu.2
  have mσ : σ ∈ Icc σ 1 := ⟨le_rfl, h1.le⟩
  have m1 : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have mu := Ioo_subset_Icc_self hu
  refine bk_of (c := yr 1) (d := yr σ) ⟨hT.anti mu m1 hu.2, hT.anti mσ mu hu.1⟩ (fun r hr => intermediate_value_Ioo' h1.le hT.contR hr) ?_ hT.right hT.cont
  exact fun r hr => ⟨(hT.mono.monotoneOn mσ m1 h1.le).trans (hT.tip ▸ hr.1.le), hr.2.le⟩

/-- **The boundary values near the merge point**, in the coordinates of the chart at the tip. -/
theorem lift_near (hs : Y.Simple) (h0 : 0 ≤ σ) (hoff : ∀ w ∈ H, pt (ψ w) ∉ Y.trace) (hi : InjOn ψ H) {z : ℝ → ℝ} {ρ ρ' : ℝ} (B : Bk Y ψ σ z u ρ)
    (hρ' : 0 < ρ') (hρρ : ρ' < ρ) {φ : ℂ → ℂ} {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e) (hφ : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s e))
    (hφV : MapsTo φ H (ψ '' H)) (hν : Tendsto (fun w => invFunOn ψ H (φ w)) (𝓝[H] (x₀ : ℂ)) (𝓝 (z u : ℂ))) :
    ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo s e ∧ ∃ T : ℝ → ℂ, T x₀ = z u ∧ ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ),
      Tendsto (fun w => invFunOn ψ H (φ w)) (𝓝[H] (x : ℂ)) (𝓝 (T x)) ∧ ‖T x - z u‖ ≤ ρ' ∧ ψ (T x) = φ x ∧
      (T x ∈ H ∨ ∃ v ∈ Ioo σ 1, T x = z v ∧ pt (φ x) = Y.run v) := by
  have hν2 : ∀ w ∈ H, invFunOn ψ H (φ w) ∈ H ∧ ψ (invFunOn ψ H (φ w)) = φ w := fun w hw => ⟨invFunOn_mem (hφV hw), invFunOn_eq (hφV hw)⟩
  set K : Set ℂ := closedBall (z u : ℂ) ρ' ∩ {w | 0 ≤ w.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hsI : Ioo σ 1 ⊆ I := fun v hv => ⟨h0.trans hv.1.le, hv.2.le⟩
  have cases : ∀ w ∈ K, w ∈ H ∨ ∃ v ∈ Ioo σ 1, w = z v ∧ pt (ψ w) = Y.run v := fun w hw => by
    rcases (show 0 ≤ w.im from hw.2).eq_or_lt with h | h
    · have e1 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h2 : |w.re - z u| < ρ := by
        have h3 := mem_closedBall.1 hw.1
        rw [e1, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
        exact h3.trans_lt hρρ
      obtain ⟨v, hv, e2⟩ := B.near _ h2
      refine .inr ⟨v, hv, by rw [e2]; exact e1, ?_⟩
      rw [e1, ← e2]; exact B.run v (Ioo_subset_Icc_self hv)
    · exact .inl h
  have hKs : K ⊆ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (z u - ρ) (z u + ρ) := fun w hw => by
    rcases (show 0 ≤ w.im from hw.2).eq_or_lt with h | h
    · have e1 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h3 := mem_closedBall.1 hw.1
      rw [e1, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
      have h4 := abs_lt.1 (h3.trans_lt hρρ)
      exact .inr ⟨w.re, ⟨by linarith [h4.1], by linarith [h4.2]⟩, e1.symm⟩
    · exact .inl h
  have hinj : InjOn ψ K := by
    intro w hw w' hw' he
    rcases cases w hw with h | ⟨v, hv, e1, e2⟩ <;> rcases cases w' hw' with h' | ⟨v', hv', e1', e2'⟩
    · exact hi h h' he
    · exact absurd ⟨v', hsI hv', by rw [← e2', ← he]⟩ (hoff w h)
    · exact absurd ⟨v, hsI hv, by rw [← e2, he]⟩ (hoff w' h')
    · rw [e1, e1', hs (hsI hv) (hsI hv') (by rw [← e2, ← e2', he])]
  obtain ⟨δ₀, hδ₀, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hν.eventually (closedBall_mem_nhds _ hρ'))
  set δ := min δ₀ (min (x₀ - s) (e - x₀)) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have d1 : δ ≤ δ₀ := min_le_left _ _
  have d2 : δ ≤ x₀ - s := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ e - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo s e := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have key : ∀ x : ℝ, ∃ w : ℂ, x ∈ Ioo (x₀ - δ) (x₀ + δ) → w ∈ K ∧ ψ w = φ x ∧ Tendsto (fun w => invFunOn ψ H (φ w)) (𝓝[H] (x : ℂ)) (𝓝 w) := fun x => by
    by_cases hxx : x ∈ Ioo (x₀ - δ) (x₀ + δ)
    · have hnb := bot_real' x
      have hb : (x : ℂ) ∈ ball (x₀ : ℂ) δ₀ := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
      have hl : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (φ x)) := (hφ x (.inr ⟨x, hsub hxx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
      obtain ⟨w, hw, e1, l1⟩ := lim_of_inj hKc (B.cont.mono hKs) hinj (l := 𝓝[H] (x : ℂ)) (μ := fun w => invFunOn ψ H (φ w)) (p := φ x) (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)] with w hw hw'
        exact ⟨h1 ⟨hw', hw⟩, (show 0 < (invFunOn ψ H (φ w)).im from (hν2 w hw).1).le⟩) (hl.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (hν2 w hw).2.symm))
      exact ⟨w, fun _ => ⟨hw, e1, l1⟩⟩
    · exact ⟨0, fun h => absurd h hxx⟩
  choose T hT using key
  have hx0 : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hnb := bot_real' x₀
  refine ⟨δ, hδ0, hsub, T, tendsto_nhds_unique (hT x₀ hx0).2.2 hν, fun x hxx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hT x hxx
  refine ⟨a3, mem_closedBall_iff_norm.1 a1.1, a2, ?_⟩
  rcases cases _ a1 with h | ⟨v, hv, e1, e2⟩
  · exact .inl h
  · exact .inr ⟨v, hv, e1, a2 ▸ e2⟩

/-- **A chart with the line on its left side tends to the left bank.** -/
theorem nu_left (hs : Y.Simple) (hstart : Y.run 0 ∉ half) (h0 : 0 ≤ σ) (hin : ∀ v ∈ Icc σ 1, Y.run v ∈ half) (hT : Tip q gY Y σ ψ b yl yr)
    (hu : u ∈ Ioo σ 1) {φ : ℂ → ℂ} {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e) (hφ : Mp φ s e) (hφY : MapsTo φ H (H \ Y.finiteTrace)) (hp : pt (φ x₀) = Y.run u)
    {τ : ℝ → ℝ} (hτ : StrictMonoOn τ (Ioo s x₀)) (hτr : ∀ x ∈ Ioo s x₀, τ x ∈ I ∧ pt (φ x) = Y.run (τ x)) :
    MapsTo φ H (ψ '' H) ∧ Tendsto (fun w => invFunOn ψ H (φ w)) (𝓝[H] (x₀ : ℂ)) (𝓝 (yl u : ℂ)) := by
  have h1 := hu.1.trans hu.2
  have muc := Ioo_subset_Icc_self hu
  have uI : u ∈ I := ⟨h0.trans hu.1.le, hu.2.le⟩
  have hF := tip_folded hs h0 h1 hT
  have mu : u ∈ Ioc σ 1 := ⟨hu.1, hu.2.le⟩
  obtain ⟨z₀, hz₀, hd, hi, him, -⟩ := id hT.chart
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hψY : ψ '' H ⊆ H \ Y.finiteTrace := him ▸ connectedComponentIn_subset _ _
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have clos : ∀ {f : ℂ → ℂ} {x : ℝ}, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (f x)) → pt (f x) = Y.run u → Y.run u ∈ closure (pt '' (f '' H)) := by
    intro f x hl he
    have hnb := bot_real' x
    rw [← he]
    exact mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto _).comp hl) (by
      filter_upwards [self_mem_nhdsWithin] with w hw using mem_image_of_mem pt (mem_image_of_mem f hw))
  have hψl := hF.mp.lim (hF.inL u mu)
  have hφV : MapsTo φ H (ψ '' H) := by
    intro w hw
    have h3 := same_comp hs hstart h0 h1 hin mu (hHc.image ψ hd.continuousOn) (hHc.image φ hφ.diff.continuousOn) hψY (image_subset_iff.2 hφY)
      (clos hψl (hT.left u muc)) (clos (hφ.lim hx) hp) (mem_image_of_mem ψ hI) (mem_image_of_mem φ hw)
    rw [him]
    have h4 : ψ Complex.I ∈ connectedComponentIn (H \ Y.finiteTrace) z₀ := him ▸ mem_image_of_mem ψ hI
    rwa [connectedComponentIn_eq h4]
  refine ⟨hφV, ?_⟩
  have hVo : IsOpen (ψ '' H) := by rw [him]; exact (open_off Y).connectedComponentIn
  have hψc : IsConformalBijection ψ H (ψ '' H) := ⟨hd, hi.bijOn_image⟩
  have h1o : Y.run 0 ∉ half ∨ Y.run 1 ∉ half := .inl hstart
  obtain ⟨g, hg, hacc⟩ := disc_chart (V := ψ '' H) h1o uI (hp.symm : Y.run u = pt (φ x₀)) (hp ▸ hin u muc)
    (fun v hv e => hs hv uI (e.trans hp)) ⟨z₀, hz₀, him⟩
  have m1 : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have hsI : Icc σ 1 ⊆ I := Icc_subset_Icc_left h0
  have onY : ∀ {w : ℂ} {v : ℝ}, v ∈ Icc σ 1 → pt w = Y.run v → w ∉ ψ '' H := fun hv e h => (hψY h).2 (show pt _ ∈ Y.trace from e ▸ ⟨_, hsI hv, rfl⟩)
  have hout : ∀ x ∈ Ioo (yl σ) (yr σ), ψ (x : ℂ) ∉ ψ '' H := by
    intro x hx
    rcases le_total x (yl 1) with h | h
    · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc h1.le hT.contL ⟨hx.1.le, h⟩
      exact onY hv (hT.left v hv)
    · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc' h1.le hT.contR ⟨hT.tip ▸ h, hx.2.le⟩
      exact onY hv (hT.right v hv)
  have hne : yl u ≠ yr u := by
    have o1 := hT.mono muc m1 hu.2
    have o2 := hT.anti muc m1 hu.2
    have := hT.tip
    exact ne_of_lt (by linarith)
  rcases two_banks hVo hg hacc (onY muc hp) hψc hF.mp.cont hout (hF.inL u mu) (hF.inR u mu) hne (pt_inj ((hT.left u muc).trans hp.symm))
    (pt_inj ((hT.right u muc).trans hp.symm)) hφ.diff.continuousOn hφV (hφ.lim hx) with h | h
  · exact h
  exfalso
  obtain ⟨ρ, B⟩ := bk_right hT hu
  obtain ⟨δ, hδ, hsub, T, -, hTx⟩ := lift_near hs h0 (fun w hw => (tip_off hT hw).2) hi B (half_pos B.pos) (half_lt_self B.pos) hx hφ.cont hφV h
  have hνc := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hψc
  have hνd : DifferentiableOn ℂ (fun w => invFunOn ψ H (φ w)) H := hνc.1.comp hφ.diff hφV
  have hνm : MapsTo (fun w => invFunOn ψ H (φ w)) H H := fun w hw => hνc.2.mapsTo (hφV hw)
  have hνi : InjOn (fun w => invFunOn ψ H (φ w)) H := hνc.2.injOn.comp hφ.inj hφV
  obtain ⟨C, hC⟩ := lift_H hνd hνi
  have hval : ∀ x ∈ Ioo (x₀ - δ) x₀, x ∈ Ioo s x₀ ∧ T x = yr (τ x) ∧ τ x ∈ Icc σ 1 := fun x hxx => by
    have hx' : x ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨hxx.1, by linarith [hxx.2]⟩
    have hxs : x ∈ Ioo s x₀ := ⟨(hsub hx').1, hxx.2⟩
    obtain ⟨-, -, a3, a4⟩ := hTx x hx'
    refine ⟨hxs, ?_⟩
    rcases a4 with h' | ⟨v, hv, e1, e2⟩
    · exact absurd ((hτr x hxs).2 ▸ ⟨_, (hτr x hxs).1, rfl⟩ : pt (φ x) ∈ Y.trace) (a3 ▸ (tip_off hT h').2)
    · have : v = τ x := hs (hsI (Ioo_subset_Icc_self hv)) (hτr x hxs).1 (e2.symm.trans (hτr x hxs).2)
      exact ⟨this ▸ e1, this ▸ Ioo_subset_Icc_self hv⟩
  obtain ⟨-, m, hm, -, hml, -, -⟩ := wall_lift hνd hνm hνi hC (sub_lt_self x₀ hδ) fun x hxx => by
    have := (Complex.continuous_im.tendsto _).comp (hTx x ⟨hxx.1, by linarith [hxx.2]⟩).1
    rwa [(hval x hxx).2.1, Complex.ofReal_im] at this
  have hmT : ∀ x ∈ Ioo (x₀ - δ) x₀, m x = yr (τ x) := fun x hxx => by
    have hnb := bot_real' x
    have := tendsto_nhds_unique ((hml x hxx).mono_right nhdsWithin_le_nhds) (hTx x ⟨hxx.1, by linarith [hxx.2]⟩).1
    rw [(hval x hxx).2.1] at this
    exact Complex.ofReal_injective this
  obtain ⟨x₁, h3, h4⟩ := exists_between (sub_lt_self x₀ hδ)
  obtain ⟨x₂, h5, h6⟩ := exists_between h4
  have i1 : x₁ ∈ Ioo (x₀ - δ) x₀ := ⟨h3, h4⟩
  have i2 : x₂ ∈ Ioo (x₀ - δ) x₀ := ⟨h3.trans h5, h6⟩
  have h7 := hm i1 i2 h5
  rw [hmT _ i1, hmT _ i2] at h7
  exact absurd (hT.anti (hval _ i1).2.2 (hval _ i2).2.2 (hτ (hval _ i1).1 (hval _ i2).1 h5)) (not_lt.2 h7.le)

end IGBlueprint.Lib.N78_Mvq
