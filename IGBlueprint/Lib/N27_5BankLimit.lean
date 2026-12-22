import IGBlueprint.Lib.N27_5BankCross

/-! The boundary value of the whole bank error at one point of the flat side of
a chart which runs along an isolated arc: mean, insertion, angle of the chart
and the constant of the side cancel. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

theorem boundary_face {U : Window} {b : PlaneRay} {s q' q : ℝ} {cL rL cR rR : ℚ}
    {gL gR ψ : ℂ → ℂ} {pL pR : ℝ → ℝ} {A : ℂ × ℂ → ℝ}
    (h : ExitReg U b q) (hq : q' < q) (hgen : b.generated)
    (hl : LogExterior b q' ψ) (ha : Attached b q' ψ A)
    (hL : SmallFace U b q s q' Side.left cL rL gL pL ψ)
    (hR : SmallFace U b q s q' Side.right cR rR gR pR ψ)
    {pd : Seed} (hp : pd.good)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ b.exterior q)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} {dir : Bool}
    (htc : ContinuousOn τ (Ioo (-1) 1)) (hts : τ x0 = s) {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : ∀ x ∈ Ioo (x0 - ρ) (x0 + ρ),
      Tendsto f (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (b.η (τ x) + z0)))
    (hdir : if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1))
    {u : Passage} {m : ℤ}
    (hu : ∀ t t', t < t' → t' ≤ q → u.arg t t' = (oldLine b q).arg t t' + m * (2 * π))
    {Λ : ℂ → ℂ → ℝ} (hΛ : ChordLift f Λ)
    (hflat : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' →
      Λ z z' = argSel u dir τ z z')
    {lg : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hlg : DifferentiableOn ℂ lg O)
    (hexp : ∀ w ∈ O, exp (lg w) = w - z0) (hz1 : b.η s + z0 ∈ O)
    (hmark : lg (b.η s + z0) = b.tipLog s + m * (2 * π * I)) :
    Tendsto (fun w => b.mean pd q' (f w - z0)
        + (-pd.A * (lg (f w)).im - pd.b * (lg (f w)).re)
        - pd.σ * Λ w w - (-(m : ℝ) * pd.r + (if dir then -lam pd.q else lam pd.q)))
      (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
  have htip : ∀ t ≤ q, b.atTip t := fun t ht => (h.1.1.2.2.2 t ht).2.1
  have he' := (htip q' hq.le).1
  have he := (htip q le_rfl).1
  have htr : ∀ w ∈ halfDisk 1, f w - z0 ∉ b.trace q := fun w hw =>
    exterior_subset_outside (e := b) (s := q) he (hfm w hw)
  have hlim0 : Tendsto f (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 (b.η s + z0)) :=
    hts ▸ hlim x0 ⟨by linarith, by linarith⟩
  obtain ⟨δa, hδa, hsuba, hside⟩ := confine he' hq.le hL.1 hR.1 hfd.continuousOn htr hx0
    hlim0
  set δ0 := min (min δa (1 - |x0|)) ρ with hδ0def
  have hx0a : |x0| < 1 := abs_lt.2 hx0
  have hδ0 : 0 < δ0 := lt_min (lt_min hδa (by linarith)) hρ
  have hδ0a : δ0 ≤ δa := (min_le_left _ _).trans (min_le_left _ _)
  have hsub : ball (x0 : ℂ) δ0 ∩ IGBlueprint.H ⊆ halfDisk 1 :=
    (inter_subset_inter_left _ (ball_subset_ball hδ0a)).trans hsuba
  have hI : Ioo (x0 - δ0) (x0 + δ0) ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    have h1 : δ0 ≤ 1 - |x0| := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := le_abs_self x0
    have h3 := neg_abs_le x0
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hIρ : Ioo (x0 - δ0) (x0 + δ0) ⊆ Ioo (x0 - ρ) (x0 + ρ) := by
    have h1 : δ0 ≤ ρ := min_le_right _ _
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  -- the face on the side of the chart
  have face : ∀ (e : Side) (c r : ℚ) (g : ℂ → ℂ) (p : ℝ → ℝ),
      SmallFace U b q s q' e c r g p ψ →
      (∀ w ∈ ball (x0 : ℂ) δ0 ∩ IGBlueprint.H, f w - z0 ∈ g '' halfDisk r) →
      Tendsto (fun w => b.mean pd q' (f w - z0)
          + (-pd.A * (lg (f w)).im - pd.b * (lg (f w)).re)
          - pd.σ * Λ w w - (-(m : ℝ) * pd.r + (if dir then -lam pd.q else lam pd.q)))
        (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
    intro e c r g p hf hface
    obtain ⟨δ, hδ, hδδ, G, hGd, hup, hreal, horient⟩ := face_coordinate he' hf.1 hfd hδ0
      hsub hface (t := τ) (htc.mono hI) hts (fun y hy => hlim y (hIρ hy))
    have hsubδ : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1 :=
      (inter_subset_inter_left _ (ball_subset_ball hδδ)).trans hsub
    have hed : (e = Side.left ∧ dir = true) ∨ (e = Side.right ∧ dir = false) := by
      set ε := min δ (1 - x0) / 2 with hεdef
      have hε : 0 < ε := by
        rw [hεdef]; exact half_pos (lt_min hδ (by linarith [hx0.2]))
      have hε1 : ε < δ := by
        rw [hεdef]; linarith [min_le_left δ (1 - x0)]
      have hε2 : ε < 1 - x0 := by
        rw [hεdef]; linarith [min_le_right δ (1 - x0), hx0.2]
      have ha0 : x0 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
      have hb0 : x0 + ε ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
      have hb1 : x0 + ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.1], by linarith⟩
      have hlt : x0 < x0 + ε := by linarith
      rcases horient with ⟨hel, hmono⟩ | ⟨her, hanti⟩
      · refine Or.inl ⟨hel, ?_⟩
        cases dir
        · simp only [Bool.false_eq_true, if_false] at hdir
          exact absurd (hmono ha0 hb0 hlt) (hdir hx0 hb1 hlt).not_gt
        · rfl
      · refine Or.inr ⟨her, ?_⟩
        cases dir
        · rfl
        · simp only [if_true] at hdir
          exact absurd (hanti ha0 hb0 hlt) (hdir hx0 hb1 hlt).not_gt
    obtain ⟨δ1, hδ1, hδ1δ, hdiag⟩ := value_on_face (m := m) (u := u) (dir := dir) (τ := τ)
      h hq.le hl ha hf he' hδ hx0 hsubδ hfd hGd hup hreal horient hdir
      (fun t t' htt ht' => hu t t' htt (ht'.trans hq.le)) hΛ hflat
    have hx0S : (x0 : ℂ) ∈ ball (x0 : ℂ) δ := mem_ball_self hδ
    have hreal0 := hreal x0 ⟨by linarith, by linarith⟩
    set x1 := (G x0).re with hx1def
    have hx1 : x1 ∈ Ioo (-(r : ℝ)) r := hreal0.2.1
    have hGx : G x0 = (x1 : ℂ) := Complex.ext (by simp [hx1def]) (by simp [hreal0.1])
    have hr0 : (0 : ℝ) < r := by linarith [hx1.1, hx1.2]
    have hcl : G x0 ∈ closure (halfDisk (r : ℝ)) := by
      rw [hGx]
      refine mem_closure_halfDisk ?_ (by simp)
      rw [norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx1
    have hmk : lg (b.η s + z0)
        = ψ (faceW b q' c (G x0)) + (m : ℂ) * (2 * π * I) := by
      rw [hmark, hGx, hf.2.2.2 x1 hx1, hreal0.2.2.1, hts]
    obtain ⟨δ2, hδ2, hδ2δ, hlog⟩ := log_on_face (m := m) hO hlg hexp hz1 hδ hsubδ
      hfd.continuousOn hGd.continuousOn hup hf.2.1
      (fun v hv => (hf.2.2.1 v (subset_closure hv)).1) hcl hlim0 hmk
    have hev : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ),
        w ∈ ball (x0 : ℂ) (min δ1 δ2) ∩ IGBlueprint.H := by
      rw [nhds_halfDisk_one hx0]
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (x0 : ℂ) (lt_min hδ1 hδ2)), self_mem_nhdsWithin] with w h1 h2
      exact ⟨h1, h2⟩
    have hsubm : ∀ w ∈ ball (x0 : ℂ) (min δ1 δ2) ∩ IGBlueprint.H,
        w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H := fun w hw =>
      ⟨ball_subset_ball ((min_le_left _ _).trans hδ1δ) hw.1, hw.2⟩
    have hGc : ContinuousAt G x0 :=
      hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hx0S)
    have hGt : Tendsto G (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[halfDisk r] (x1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hGx ▸ hGc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hev] with w hw using (hup w (hsubm w hw)).1
    have hmean := (mean_face hp h hq.le hl hf he' hx1).comp hGt
    have harg : Tendsto (fun w => (deriv G w).arg) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
      have h1 : ContinuousAt (deriv G) x0 :=
        ((hGd.analyticAt (isOpen_ball.mem_nhds hx0S)).deriv).continuousAt
      have h2 : deriv G x0 ∈ slitPlane := Or.inl hreal0.2.2.2.1
      have h3 := (continuousAt_arg h2).tendsto.comp h1.tendsto
      have h4 : (deriv G x0).arg = 0 :=
        arg_eq_zero_iff.2 ⟨hreal0.2.2.2.1.le, hreal0.2.2.2.2⟩
      rw [h4] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hsel : e.select (-lam pd.q) (lam pd.q)
        = (if dir then -lam pd.q else lam pd.q) := by
      rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp [Side.select]
    have hsum := (hmean.sub_const (if dir then -lam pd.q else lam pd.q)).sub
      (harg.const_mul pd.σ)
    rw [hsel, sub_self, mul_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hev] with w hw
    have h1 := hdiag w ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
    have h2 := (hlog w ⟨ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩).2
    have h3 := (hup w (hsubm w hw)).2
    have h4 : f w - z0 = g (G w) := by rw [h3, add_sub_cancel_right]
    have h5 : (lg (f w)).im = (ψ (faceW b q' c (G w))).im + m * (2 * π) := by
      rw [h2]; simp [Complex.mul_im]
    have h6 : (lg (f w)).re = (ψ (faceW b q' c (G w))).re := by
      rw [h2]; simp [Complex.mul_re]
    have h7 : pd.r = (pd.A + pd.σ) * (2 * π) := by
      unfold Seed.A fullTurn; field_simp; ring
    rw [Function.comp_apply, h4, h1, h5, h6, h7]
    ring
  have hmono : ∀ w ∈ ball (x0 : ℂ) δ0 ∩ IGBlueprint.H,
      w ∈ ball (x0 : ℂ) δa ∩ IGBlueprint.H := fun w hw =>
    ⟨ball_subset_ball hδ0a hw.1, hw.2⟩
  rcases hside with hs | hs
  · exact face Side.left cL rL gL pL hL (fun w hw => hs w (hmono w hw))
  · exact face Side.right cR rR gR pR hR (fun w hw => hs w (hmono w hw))

/-- The same limit at a later chart time, away from the force point. -/
theorem boundary_limit {U : Window} {b : PlaneRay} {s q' q : ℝ} {cL rL cR rR : ℚ}
    {gL gR ψ : ℂ → ℂ} {pL pR : ℝ → ℝ} {A : ℂ × ℂ → ℝ}
    (h : ExitReg U b q) (hq : q' < q) (hgen : b.generated)
    (hl : LogExterior b q' ψ) (ha : Attached b q' ψ A)
    (hL : SmallFace U b q s q' Side.left cL rL gL pL ψ)
    (hR : SmallFace U b q s q' Side.right cR rR gR pR ψ)
    {pd : Seed} (hp : pd.good)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ b.exterior q)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} {dir : Bool}
    (htc : ContinuousOn τ (Ioo (-1) 1)) (hts : τ x0 = s) (hsq : s < q') {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : ∀ x ∈ Ioo (x0 - ρ) (x0 + ρ),
      Tendsto f (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (b.η (τ x) + z0)))
    (hdir : if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1))
    (hne : ∀ u ∈ Icc q' q, b.η s ≠ b.η u)
    {u : Passage} {m : ℤ}
    (hu : ∀ t t', t < t' → t' ≤ q → u.arg t t' = (oldLine b q).arg t t' + m * (2 * π))
    {Λ : ℂ → ℂ → ℝ} (hΛ : ChordLift f Λ)
    (hflat : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' →
      Λ z z' = argSel u dir τ z z')
    {lg : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hlg : DifferentiableOn ℂ lg O)
    (hexp : ∀ w ∈ O, exp (lg w) = w - z0) (hz1 : b.η s + z0 ∈ O)
    (hmark : lg (b.η s + z0) = b.tipLog s + m * (2 * π * I)) :
    (∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), |b.mean pd q (f w - z0)
        + (-pd.A * (lg (f w)).im - pd.b * (lg (f w)).re)
        - pd.σ * Λ w w - (-(m : ℝ) * pd.r + (if dir then -lam pd.q else lam pd.q))| ≤ M) ∧
    (b.inv q' (cpt (-(b.V q'))) ≠ pt (b.η s) → b.inv q (cpt (-(b.V q))) ≠ pt (b.η s) →
      Tendsto (fun w => b.mean pd q (f w - z0)
        + (-pd.A * (lg (f w)).im - pd.b * (lg (f w)).re)
        - pd.σ * Λ w w - (-(m : ℝ) * pd.r + (if dir then -lam pd.q else lam pd.q)))
      (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0)) := by
  have hfq' := boundary_face h hq hgen hl ha hL hR hp hfd hfm hx0 htc hts hρ hlim hdir hu hΛ hflat
    hO hlg hexp hz1 hmark
  -- a disc about `x0` on whose flat side the arc stays before the face time
  have htc0 : ContinuousAt τ x0 := htc.continuousAt (isOpen_Ioo.mem_nhds hx0)
  obtain ⟨δ1, hδ1, hτ1⟩ := Metric.eventually_nhds_iff.1
    (htc0.eventually (gt_mem_nhds (show τ x0 < q' by rw [hts]; exact hsq)))
  set δ0 := min (min δ1 (1 - |x0|)) ρ with hδ0def
  have hx0a : |x0| < 1 := abs_lt.2 hx0
  have hδ0 : 0 < δ0 := lt_min (lt_min hδ1 (by linarith)) hρ
  have hI : Ioo (x0 - δ0) (x0 + δ0) ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    have h1 : δ0 ≤ 1 - |x0| := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := le_abs_self x0
    have h3 := neg_abs_le x0
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub : ball (x0 : ℂ) δ0 ∩ IGBlueprint.H ⊆ halfDisk 1 := by
    rintro w ⟨hw1, hw2⟩
    refine ⟨hw2, ?_⟩
    rw [mem_ball, dist_eq_norm] at hw1
    rw [mem_ball_zero_iff]
    have h1 : δ0 ≤ 1 - |x0| := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : ‖w‖ ≤ ‖w - x0‖ + ‖(x0 : ℂ)‖ := by
      simpa using norm_add_le (w - x0) (x0 : ℂ)
    rw [norm_real, Real.norm_eq_abs] at h2
    linarith
  have hτ : ∀ x ∈ Ioo (x0 - δ0) (x0 + δ0), τ x ≤ q' := by
    intro x hx
    refine (hτ1 ?_).le
    rw [Real.dist_eq, abs_lt]
    have h1 : δ0 ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlim' : ∀ x ∈ Ioo (x0 - δ0) (x0 + δ0),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (b.η (τ x))) := by
    intro x hx
    have h1 : δ0 ≤ ρ := min_le_right _ _
    have := (hlim x ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub_const z0
    rwa [add_sub_cancel_right] at this
  have hne' : ∀ v ∈ Icc q' q, b.η (τ x0) ≠ b.η v := by rwa [hts]
  constructor
  · obtain ⟨M, hM⟩ := mean_step_bounded pd (e := b) hgen hq (f := f) (z0 := z0) hfd hfm hδ0
      hsub hI (τ := τ) hτ hlim' hne'
    refine ⟨M + 1, ?_⟩
    have h1 := hfq'.abs
    rw [abs_zero] at h1
    filter_upwards [hM, h1.eventually (gt_mem_nhds zero_lt_one)] with w h2 h3
    have h4 := abs_add_le (b.mean pd q (f w - z0) - b.mean pd q' (f w - z0))
      (b.mean pd q' (f w - z0) + (-pd.A * (lg (f w)).im - pd.b * (lg (f w)).re)
        - pd.σ * Λ w w - (-(m : ℝ) * pd.r + (if dir then -lam pd.q else lam pd.q)))
    refine le_trans (le_of_eq (congrArg abs ?_)) (h4.trans (by linarith))
    ring
  · intro hforce' hforce
    have hper := mean_persist (e := b) hp hgen hq h.1.2 (f := f) (z0 := z0) hfd hfm hδ0 hsub
      hI (τ := τ) hτ hlim' hne' (by rwa [hts]) (by rwa [hts])
    have hsum := hper.add hfq'
    rw [add_zero] at hsum
    refine hsum.congr fun w => ?_
    ring

end IGBlueprint.Lib.N27_5
