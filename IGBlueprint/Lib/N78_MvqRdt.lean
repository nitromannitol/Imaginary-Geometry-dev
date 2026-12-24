import IGBlueprint.Lib.N78_MvqRgt
import IGBlueprint.Lib.N78_MvqMu
import IGBlueprint.Lib.N78_MvqStp

/-!
# Node 78.1, `CornerStep`: the cusp and the window seen from the right side

`same_y`: both tend to the same real point. `right_data`: the two comparisons and the run of the chart along `L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

local notation "I" => unitInterval

variable {V : Set ℂ} {p : ℂ} {F G φ ψ₂ : ℂ → ℂ} {s e s' e' x₀ w₀ : ℝ}

theorem RS.inv (R : RS V p F) : IsConformalBijection (invFunOn F H) V H :=
  InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H (⟨R.diff, R.bij⟩ : IsConformalBijection F H V)

theorem RS.near_val (R : RS V p F) (hVo : IsOpen V) (hG : Mp G s e) (hx : x₀ ∈ Ioo s e) {y : ℂ}
    (hl : Tendsto (fun w => invFunOn F H (G w)) (𝓝[H] (x₀ : ℂ)) (𝓝 y)) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), G x ∈ V → ‖invFunOn F H (G x) - y‖ < r := by
  obtain ⟨δ₀, hδ₀, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hl.eventually (closedBall_mem_nhds _ (half_pos hr)))
  refine ⟨min δ₀ (min (x₀ - s) (e - x₀)), lt_min hδ₀ (lt_min (by linarith [hx.1]) (by linarith [hx.2])), fun x hxx hV => ?_⟩
  have d1 := min_le_left δ₀ (min (x₀ - s) (e - x₀))
  have d2 := (min_le_right δ₀ (min (x₀ - s) (e - x₀))).trans (min_le_left _ _)
  have d3 := (min_le_right δ₀ (min (x₀ - s) (e - x₀))).trans (min_le_right _ _)
  have hnb := bot_real' x
  have hb : (x : ℂ) ∈ ball (x₀ : ℂ) δ₀ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
  have h2 := (R.inv.1.continuousOn.continuousAt (hVo.mem_nhds hV)).tendsto.comp (hG.lim (x := x) ⟨by linarith [hxx.1], by linarith [hxx.2]⟩)
  have h3 := isClosed_closedBall.mem_of_tendsto h2 (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)] with w hw hw' using h1 ⟨hw', hw⟩)
  exact (mem_closedBall_iff_norm.1 h3).trans_lt (half_lt_self hr)

theorem RS.same_y (R : RS V p F) (hVo : IsOpen V) (hφ : Mp φ s e) (hx : x₀ ∈ Ioo s e) (hψ : Mp ψ₂ s' e') (hw : w₀ ∈ Ioo s' e') {y₁ y₂ : ℝ}
    (l1 : Tendsto (fun w => invFunOn F H (φ w)) (𝓝[H] (x₀ : ℂ)) (𝓝 (y₁ : ℂ))) (l2 : Tendsto (fun w => invFunOn F H (ψ₂ w)) (𝓝[H] (w₀ : ℂ)) (𝓝 (y₂ : ℂ)))
    (hV : ∀ x ∈ Ioo s x₀, φ x ∈ V) (hre : ∀ η > 0, η ≤ 1 → ∀ᶠ x in 𝓝[<] x₀, ∃ w ∈ Ioo w₀ (w₀ + η), ψ₂ (w : ℝ) = φ (x : ℝ)) : y₁ = y₂ := by
  by_contra hne
  have hd : 0 < ‖(y₁ : ℂ) - y₂‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (Complex.ofReal_injective h))
  obtain ⟨δ, hδ, h1⟩ := R.near_val hVo hφ hx l1 (half_pos hd)
  obtain ⟨η, hη, h2⟩ := R.near_val hVo hψ hw l2 (half_pos hd)
  obtain ⟨x, ⟨w, hw, e1⟩, h3, h4⟩ := ((hre (min η 1) (lt_min hη one_pos) (min_le_right _ _)).and
    ((show ∀ᶠ x in 𝓝[<] x₀, x ∈ Ioo (x₀ - δ) x₀ from Ioo_mem_nhdsLT (by linarith)).and
      (show ∀ᶠ x in 𝓝[<] x₀, x ∈ Ioo s x₀ from Ioo_mem_nhdsLT hx.1))).exists
  have hη' := min_le_left η 1
  have a1 := h1 x ⟨h3.1, by linarith [h3.2]⟩ (hV x h4)
  have a2 := h2 w ⟨by linarith [hw.1], by linarith [hw.2]⟩ (by rw [e1]; exact hV x h4)
  rw [e1] at a2
  have a3 : ‖(y₁ : ℂ) - y₂‖ ≤ ‖invFunOn F H (φ x) - y₂‖ + ‖invFunOn F H (φ x) - y₁‖ := by
    rw [show (y₁ : ℂ) - y₂ = (invFunOn F H (φ x) - y₂) - (invFunOn F H (φ x) - y₁) by ring]; exact norm_sub_le _ _
  linarith

/-- The comparison from the boundary values. -/
theorem RS.mk_see (R : RS V p F) (hG : Mp G s e) (hGV : MapsTo G H V) {y r δ₀ δ c d : ℝ} {T : ℝ → ℂ} (hF : Mp F (y - r) (y + r)) (hr : 0 < r)
    (hsub : Ioo (x₀ - δ₀) (x₀ + δ₀) ⊆ Ioo s e) (h0 : T x₀ = y)
    (hl : ∀ x ∈ Ioo (x₀ - δ₀) (x₀ + δ₀), Tendsto (fun w => invFunOn F H (G w)) (𝓝[H] (x : ℂ)) (𝓝 (T x))) (h1 : 0 < δ) (h2 : δ ≤ δ₀) (hcd : c < d)
    (hcs : Ioo c d ⊆ Ioo (x₀ - δ) (x₀ + δ)) (hend : x₀ = c ∨ x₀ = d) (him : ∀ x ∈ Ioo c d, (T x).im = 0) :
    See G F (fun w => invFunOn F H (G w)) (x₀ - δ) (x₀ + δ) (y - r) (y + r) T x₀ y c d := by
  have s1 : Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo (x₀ - δ₀) (x₀ + δ₀) := Ioo_subset_Ioo (by linarith) (by linarith)
  exact ⟨⟨hG.diff, hG.inj, hG.cont.mono (union_subset_union_right _ (image_mono (s1.trans hsub)))⟩, hF, R.inv.1.comp hG.diff hGV,
    fun w hw => R.inv.2.mapsTo (hGV hw), fun w hw => (R.bij.surjOn.rightInvOn_invFunOn (hGV hw)).symm, fun x hxx => hl x (s1 hxx),
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h0, hcd, hcs, hend, him⟩

/-- **The cusp and the window seen from the right side of `L`.** -/
theorem RS.right_data {L : Curve} {t : ℝ} (R : RS V p F) (hVo : IsOpen V) (hφ : Mp φ s e) (hφV : MapsTo φ H V) (hx : x₀ ∈ Ioo s e) (hp1 : φ x₀ = p)
    (hψ : Mp ψ₂ s' e') (hψV : MapsTo ψ₂ H V) (hw : w₀ ∈ Ioo s' e') (hp2 : ψ₂ w₀ = p) (hpt : pt p = L.run t) (ht : t ∈ I)
    (hinj : InjOn L.run (Icc t 1)) (hφ1 : ∀ x ∈ Ioo s x₀, φ x ∈ V) (hφ2 : ∀ x ∈ Ioo x₀ e, φ x ∉ V) (hψ1 : ∀ x ∈ Ioo w₀ e', ψ₂ x ∈ V)
    (hψ2 : ∀ x ∈ Ioo s' w₀, ψ₂ x ∉ V) (hψ3 : ∀ x ∈ Ioo s' w₀, pt (ψ₂ x) ∈ L.run '' Icc t 1) (hψi : InjOn (fun x : ℝ => ψ₂ x) (Ioc s' w₀))
    {τ' : ℝ → ℝ} (a6 : ContinuousOn τ' (Ioo x₀ e)) (a7 : StrictAntiOn τ' (Ioo x₀ e)) (a8 : ∀ x ∈ Ioo x₀ e, τ' x ∈ I ∧ pt (φ x) = L.run (τ' x))
    (a9 : Tendsto τ' (𝓝[>] x₀) (𝓝 t)) (hre : ∀ η > 0, η ≤ 1 → ∀ᶠ x in 𝓝[<] x₀, ∃ w ∈ Ioo w₀ (w₀ + η), ψ₂ (w : ℝ) = φ (x : ℝ)) :
    ∃ y r r₂ δ₀ : ℝ, ∃ Tμ Tκ : ℝ → ℂ, 0 < r₂ ∧ 0 < δ₀ ∧ (∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo (y - r₂) (y + r₂)) ∧ StrictAntiOn τ (Ioo (y - r₂) (y + r₂)) ∧
        ∀ x ∈ Ioo (y - r₂) (y + r₂), F x ∈ H ∧ τ x ∈ I ∧ pt (F x) = L.run (τ x)) ∧ ContinuousOn F (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (y - r₂) (y + r₂)) ∧
      (∀ x ∈ Ioo x₀ (x₀ + δ₀), ∃ v ∈ Ioo (y - r₂) (y + r₂), Tμ x = ((v : ℝ) : ℂ)) ∧ (∀ x ∈ Ioo (w₀ - δ₀) w₀, ∃ v ∈ Ioo (y - r₂) (y + r₂), Tκ x = ((v : ℝ) : ℂ)) ∧
      (∀ x ∈ Ioo (x₀ - δ₀) x₀, Tμ x = invFunOn F H (φ x)) ∧ (∀ x ∈ Ioo w₀ (w₀ + δ₀), Tκ x = invFunOn F H (ψ₂ x)) ∧
      ∀ δ > 0, δ ≤ δ₀ → See φ F (fun w => invFunOn F H (φ w)) (x₀ - δ) (x₀ + δ) (y - r) (y + r) Tμ x₀ y x₀ (x₀ + δ) ∧
        See ψ₂ F (fun w => invFunOn F H (ψ₂ w)) (w₀ - δ) (w₀ + δ) (y - r) (y + r) Tκ w₀ y (w₀ - δ) w₀ := by
  obtain ⟨y, hy, l1, h1⟩ := R.seen hVo hφ hφV hx hp1
  obtain ⟨y₂, -, l2, h2⟩ := R.seen hVo hψ hψV hw hp2
  obtain rfl : y = y₂ := R.same_y hVo hφ hx hψ hw l1 l2 hφ1 hre
  obtain ⟨r, hr, hFc, hFH⟩ := R.near y hy
  have hF : Mp F (y - r) (y + r) := ⟨R.diff, R.bij.injOn, hFc⟩
  obtain ⟨δ₁, hδ₁, s1, h1⟩ := h1 r hr
  obtain ⟨δ₂, hδ₂, s2, h2⟩ := h2 r hr
  obtain ⟨Tμ, m0, m1, m2, m3, m4, m5⟩ := h1 x₀ (x₀ + δ₁) (by linarith) (Ioo_subset_Ioo (by linarith) le_rfl) (.inl rfl)
    (fun x hxx => hφ2 x ⟨hxx.1, (s1 ⟨by linarith [hxx.1], hxx.2⟩).2⟩) fun x hxx h3 h4 => hφ1 x ⟨(s1 hxx).1, by
      rcases lt_trichotomy x x₀ with h | h | h
      · exact h
      · exact absurd h h4
      · exact absurd ⟨h, hxx.2⟩ h3⟩
  obtain ⟨Tκ, k0, k1, k2, k3, k4, k5⟩ := h2 (w₀ - δ₂) w₀ (by linarith) (Ioo_subset_Ioo le_rfl (by linarith)) (.inr rfl)
    (fun x hxx => hψ2 x ⟨(s2 ⟨hxx.1, by linarith [hxx.2]⟩).1, hxx.2⟩) fun x hxx h3 h4 => hψ1 x ⟨by
      rcases lt_trichotomy x w₀ with h | h | h
      · exact absurd ⟨hxx.1, h⟩ h3
      · exact absurd h h4
      · exact h, (s2 hxx).2⟩
  have Sμ := fun δ (h3 : 0 < δ) (h4 : δ ≤ δ₁) => R.mk_see (c := x₀) (d := x₀ + δ) hφ hφV hF hr s1 m0 (fun x hxx => (m1 x hxx).1) h3 h4 (by linarith)
    (Ioo_subset_Ioo (by linarith) le_rfl) (.inl rfl) fun x hxx => m3 x ⟨hxx.1, by linarith [hxx.2]⟩
  have Sκ := fun δ (h3 : 0 < δ) (h4 : δ ≤ δ₂) => R.mk_see (c := w₀ - δ) (d := w₀) hψ hψV hF hr s2 k0 (fun x hxx => (k1 x hxx).1) h3 h4 (by linarith)
    (Ioo_subset_Ioo le_rfl (by linarith)) (.inr rfl) fun x hxx => k3 x ⟨by linarith [hxx.1], hxx.2⟩
  have clT : ∀ {z : ℂ}, ‖z - y‖ < r → z.im = 0 → z ∈ N78_Mvr.cl (y - r) (y + r) := fun {z} h3 h4 => by
    have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h4])
    rw [e1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h3
    rw [e1]; exact N78_Mvr.cl_real ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have x0m : x₀ ∈ Ioo (x₀ - δ₁) (x₀ + δ₁) := ⟨by linarith, by linarith⟩
  have w0m : w₀ ∈ Ioo (w₀ - δ₂) (w₀ + δ₂) := ⟨by linarith, by linarith⟩
  have a5 : ∀ x ∈ Ioo (x₀ - δ₁) (x₀ + δ₁), φ x = F (Tμ x) := fun x hxx => (Sμ δ₁ hδ₁ le_rfl).eq hxx (by
    rcases lt_trichotomy x x₀ with h | h | h
    · have h3 := hφ1 x ⟨(s1 hxx).1, h⟩
      rw [m2 x hxx h3]; exact .inl (R.inv.2.mapsTo h3)
    · rw [h, m0]; exact clT (by simpa using hr) (by simp)
    · exact clT (m1 x hxx).2 (m3 x ⟨h, hxx.2⟩))
  have b5 : ∀ x ∈ Ioo (w₀ - δ₂) (w₀ + δ₂), ψ₂ x = F (Tκ x) := fun x hxx => (Sκ δ₂ hδ₂ le_rfl).eq hxx (by
    rcases lt_trichotomy x w₀ with h | h | h
    · exact clT (k1 x hxx).2 (k3 x ⟨hxx.1, h⟩)
    · rw [h, k0]; exact clT (by simpa using hr) (by simp)
    · have h3 := hψ1 x ⟨h, (s2 hxx).2⟩
      rw [k2 x hxx h3]; exact .inl (R.inv.2.mapsTo h3))
  have s3 : Ioo x₀ (x₀ + δ₁) ⊆ Ioo x₀ e := fun x hxx => ⟨hxx.1, (s1 ⟨by linarith [hxx.1], hxx.2⟩).2⟩
  have s4 : Ioo (w₀ - δ₂) w₀ ⊆ Ioo s' w₀ := fun x hxx => ⟨(s2 ⟨hxx.1, by linarith [hxx.2]⟩).1, hxx.2⟩
  have s5 : Ioc (w₀ - δ₂) w₀ ⊆ Ioc s' w₀ := fun x hxx => ⟨(s2 ⟨hxx.1, by linarith [hxx.2]⟩).1, hxx.2⟩
  obtain ⟨r₁, hr₁, τ, t1, t2, t3⟩ := along (t := t) (y := y) (F := F) hinj ht.1 hδ₁ hδ₂ m0 m5 m4 m3 a5 (a6.mono s3) (a7.mono s3) (fun x hxx => a8 x (s3 hxx)) a9
    k0 k5 k4 k3 b5 (fun x hxx => hψ3 x (s4 hxx)) (hψi.mono s5)
    ((hψ.cont.comp Complex.continuous_ofReal.continuousOn fun x hx => .inr ⟨x, hx, rfl⟩).mono s2) (by rw [hp2]; exact hpt) ht.2
  set r₂ := min r r₁ with hr₂
  have g1 : r₂ ≤ r := min_le_left _ _
  have g2 : r₂ ≤ r₁ := min_le_right _ _
  have hr₂0 : 0 < r₂ := lt_min hr hr₁
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousAt_iff.1 (m5.continuousAt (isOpen_Ioo.mem_nhds x0m)) r₂ hr₂0
  obtain ⟨δ₄, hδ₄, h4⟩ := Metric.continuousAt_iff.1 (k5.continuousAt (isOpen_Ioo.mem_nhds w0m)) r₂ hr₂0
  set δ₀ := min (min δ₁ δ₂) (min δ₃ δ₄) with hδ₀
  have q1 : δ₀ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : δ₀ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : δ₀ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have q4 : δ₀ ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hreal : ∀ {z : ℂ}, dist z (y : ℂ) < r₂ → z.im = 0 → ∃ v ∈ Ioo (y - r₂) (y + r₂), z = ((v : ℝ) : ℂ) := fun {z} h5 h6 => by
    have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h6])
    rw [dist_eq_norm, e1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h5
    exact ⟨z.re, ⟨by linarith [h5.1], by linarith [h5.2]⟩, e1⟩
  refine ⟨y, r, r₂, δ₀, Tμ, Tκ, hr₂0, lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    ⟨τ, t1.mono (Ioo_subset_Ioo (by linarith) (by linarith)), t2.mono (Ioo_subset_Ioo (by linarith) (by linarith)), fun x hxx =>
      ⟨hFH x ⟨by linarith [hxx.1], by linarith [hxx.2]⟩, t3 x ⟨by linarith [hxx.1], by linarith [hxx.2]⟩⟩⟩,
    hFc.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))), fun x hxx => ?_, fun x hxx => ?_, fun x hxx => ?_, fun x hxx => ?_,
    fun δ h5 h6 => ⟨Sμ δ h5 (h6.trans q1), Sκ δ h5 (h6.trans q2)⟩⟩
  · refine hreal (m0 ▸ h3 ?_) (m3 x ⟨hxx.1, by linarith [hxx.2]⟩)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
  · refine hreal (k0 ▸ h4 ?_) (k3 x ⟨by linarith [hxx.1], hxx.2⟩)
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
  · have h7 : x ∈ Ioo (x₀ - δ₁) (x₀ + δ₁) := ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
    exact m2 x h7 (hφ1 x ⟨(s1 h7).1, hxx.2⟩)
  · have h7 : x ∈ Ioo (w₀ - δ₂) (w₀ + δ₂) := ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
    exact k2 x h7 (hψ1 x ⟨hxx.1, (s2 h7).2⟩)

end IGBlueprint.Lib.N78_Mvq
