import IGBlueprint.Lib.N53_1FinHClk
import InteractingSLE.Spec.Supplement.WalkWordsFiber

/-!
# Node 53.1, `SideStep`: a semicircle with equal ends separates the boundary

`cross`: a connected part of the boundary set does not pass a semicircle whose two ends have the same value.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Theorem14.WalkWords (semiPt)
open IGBlueprint.Lib.N46_2Fin (slit_spec slit_real pt_val contAt_value pt_mem_closure)

theorem iv_iv (x : Sph) : invert (invert x) = x := by
  induction x using OnePoint.rec with
  | infty => exact (congrArg invert SphereTopology.invert_pole).trans SphereTopology.invert_pt_zero
  | coe w =>
    show invert (invert (pt w)) = pt w
    by_cases h : w = 0
    · rw [h, SphereTopology.invert_pt_zero, SphereTopology.invert_pole]
    · rw [SphereTopology.invert_pt_of_ne h, SphereTopology.invert_pt_of_ne (inv_ne_zero h), inv_inv]

/-- The chart of the sphere without `w₀`. -/
def nv (w₀ w : ℂ) : Sph := translate w₀ (invert (pt w))
def mv (w₀ : ℂ) (q : Sph) : ℂ := value (invert (translate (-w₀) q))

variable {w₀ : ℂ}

theorem tr_tr (q : Sph) : translate w₀ (translate (-w₀) q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w => show pt (w + -w₀ + w₀) = pt w; congr 1; ring

theorem tr_tr' (q : Sph) : translate (-w₀) (translate w₀ q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w => show pt (w + w₀ + -w₀) = pt w; congr 1; ring

theorem nv_cont : Continuous (nv w₀) :=
  (N5_2.continuous_translate w₀).comp (SphereTopology.continuous_invert.comp OnePoint.continuous_coe)

theorem tr_ne {q : Sph} (hq : q ≠ pt w₀) : invert (translate (-w₀) q) ≠ pole := fun h => hq (by
  have h1 := congrArg invert h
  rw [iv_iv, SphereTopology.invert_pole] at h1
  rw [← tr_tr (w₀ := w₀) q, h1]
  show pt (0 + w₀) = _
  rw [zero_add])

theorem nv_mv {q : Sph} (hq : q ≠ pt w₀) : nv w₀ (mv w₀ q) = q := by
  rw [nv, mv, pt_val (tr_ne hq), iv_iv, tr_tr]

theorem mv_nv (w : ℂ) : mv w₀ (nv w₀ w) = w := by
  rw [nv, mv, tr_tr', iv_iv]; rfl

theorem mv_cont {q : Sph} (hq : q ≠ pt w₀) : ContinuousAt (mv w₀) q :=
  ContinuousAt.comp (f := fun q => invert (translate (-w₀) q)) (contAt_value (tr_ne hq))
    (SphereTopology.continuous_invert.comp (N5_2.continuous_translate (-w₀))).continuousAt

theorem mv_top : Tendsto (mv w₀) (𝓝[≠] (pt w₀)) (cobounded ℂ) := by
  have h1 : Tendsto (fun q => invert (translate (-w₀) q)) (𝓝[≠] (pt w₀)) (𝓝 pole) := by
    have h2 := (SphereTopology.continuous_invert.comp (N5_2.continuous_translate (-w₀))).tendsto (pt w₀)
    have h3 : invert (translate (-w₀) (pt w₀)) = pole := by
      show invert (pt (w₀ + -w₀)) = pole
      rw [add_neg_cancel]; exact SphereTopology.invert_pt_zero
    rw [Function.comp_apply, h3] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun q => pt (mv w₀ q)) (𝓝[≠] (pt w₀)) (𝓝 pole) :=
    h1.congr' (by filter_upwards [self_mem_nhdsWithin] with q hq using (pt_val (tr_ne hq)).symm)
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
  exact tendsto_comap_iff.2 h2

/-- The outer half disk is connected. -/
theorem out_conn (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected {z : ℂ | z ∈ H ∧ ρ < ‖z - c‖} := by
  have h1 : {z : ℂ | z ∈ H ∧ ρ < ‖z - c‖} = (fun q : ℝ × ℝ => semiPt c q.1 q.2) '' (Ioi ρ ×ˢ Ioo 0 π) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨θ, hθ, h3⟩ := InteractingSLE.Theorem14.WalkWords.exists_semiPt_eq (hρ.trans h2) h1 rfl
      exact ⟨(_, θ), ⟨h2, hθ⟩, h3⟩
    · rintro ⟨⟨r, θ⟩, ⟨h1, h2⟩, rfl⟩
      have h1 : ρ < r := h1
      exact ⟨InteractingSLE.Theorem14.WalkWords.semiPt_mem_H (hρ.trans h1) h2, by
        show ρ < ‖semiPt c r θ - c‖
        rw [InteractingSLE.Theorem14.WalkWords.norm_semiPt_sub (hρ.trans h1).le]; exact h1⟩
  rw [h1]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  unfold InteractingSLE.Theorem14.WalkWords.semiPt; fun_prop

/-- A real point is a limit of points of the half-plane in each open set around it. -/
theorem real_lim {x : ℝ} {V : Set ℂ} (hV : IsOpen V) (hx : (x : ℂ) ∈ V) : pt x ∈ closure (pt '' (H ∩ V)) := by
  refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨(x : ℂ), ?_, rfl⟩
  have h1 : (x : ℂ) ∈ closure H := by
    show _ ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]; simp
  rw [inter_comm]
  exact hV.inter_closure ⟨hx, h1⟩

theorem pole_lim (c ρ : ℝ) : pole ∈ closure (pt '' {z : ℂ | z ∈ H ∧ ρ < ‖z - c‖}) := by
  have h1 : Tendsto (fun y : ℝ => pt (y * Complex.I)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop ρ] with y h2 h3
  refine ⟨_, ⟨show 0 < ((y : ℂ) * Complex.I).im by simpa using h2, ?_⟩, rfl⟩
  have h4 := Complex.abs_im_le_norm ((y : ℂ) * Complex.I - c)
  have h5 : ((y : ℂ) * Complex.I - c).im = y := by simp
  rw [h5, abs_of_pos h2] at h4
  linarith

/-- **A connected part of the boundary set does not pass a semicircle with equal ends.** -/
theorem cross {f : SphereMap} {E : Region} (hE : Extended f half Eᶜ) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hf : f (pt x₁) = f (pt x₂)) (hfE : f (pt x₁) ∈ E)
    {P : Set Sph} (hP : IsPreconnected P) (hPE : P ⊆ E) (hc : f (pt x₁) ∉ P) {m : ℝ} (hm : m ∈ Ioo x₁ x₂) (hmP : f (pt m) ∈ P)
    {q : Sph} (hq : q = pole ∨ ∃ n : ℝ, q = pt n ∧ n ∉ Icc x₁ x₂) (hqP : f q ∈ P) : False := by
  set c : ℝ := (x₁ + x₂) / 2 with hcd
  set ρ : ℝ := (x₂ - x₁) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hpi := Real.pi_pos
  have hinj := hE.1.2.2.1.injOn
  -- the base point
  obtain ⟨zs, hzs, hzD, w₀, hw₀⟩ : ∃ zs ∈ H, ‖zs - c‖ < ρ ∧ ∃ w₀, f (pt zs) = pt w₀ := by
    have hd : ∀ θ : ℝ, 0 < θ → θ < 1 → (c + (θ * ρ : ℝ) * Complex.I : ℂ) ∈ H ∧ ‖(c + (θ * ρ : ℝ) * Complex.I : ℂ) - c‖ < ρ := fun θ h1 h2 => by
      have h3 : 0 < θ * ρ := by positivity
      refine ⟨show 0 < (c + (θ * ρ : ℝ) * Complex.I : ℂ).im by simpa using h3, ?_⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]
      nlinarith
    by_cases h : f (pt (c + ((1 / 2 : ℝ) * ρ : ℝ) * Complex.I : ℂ)) = pole
    · have h' : f (pt (c + ((1 / 3 : ℝ) * ρ : ℝ) * Complex.I : ℂ)) ≠ pole := fun h2 => by
        have h3 := OnePoint.coe_injective (hinj ⟨_, (hd (1 / 2) (by norm_num) (by norm_num)).1, rfl⟩ ⟨_, (hd (1 / 3) (by norm_num) (by norm_num)).1, rfl⟩ (h.trans h2.symm))
        have h4 := congrArg Complex.im h3
        have h5 : (1 / 2 : ℝ) * ρ = 1 / 3 * ρ := by simpa using h4
        linarith
      exact ⟨_, (hd (1 / 3) (by norm_num) (by norm_num)).1, (hd (1 / 3) (by norm_num) (by norm_num)).2, _, (pt_val h').symm⟩
    · exact ⟨_, (hd (1 / 2) (by norm_num) (by norm_num)).1, (hd (1 / 2) (by norm_num) (by norm_num)).2, _, (pt_val h).symm⟩
  have hw₀E : pt w₀ ∉ E := hw₀ ▸ hE.1.2.2.1.mapsTo ⟨zs, hzs, rfl⟩
  have hEw : ∀ {q : Sph}, q ∈ E → q ≠ pt w₀ := fun h h' => hw₀E (h' ▸ h)
  have hHw : ∀ z ∈ H, z ≠ zs → f (pt z) ≠ pt w₀ := fun z hz hne h =>
    hne (OnePoint.coe_injective (hinj ⟨z, hz, rfl⟩ ⟨zs, hzs, rfl⟩ (h.trans hw₀.symm)))
  have hHE : ∀ z ∈ H, f (pt z) ∉ E := fun z hz => hE.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  set F : ℂ → ℂ := fun z => mv w₀ (f (pt z)) with hF
  have hN : ∀ z, f (pt z) ≠ pt w₀ → nv w₀ (F z) = f (pt z) := fun z h => nv_mv h
  have hFc : ∀ z : ℂ, 0 ≤ z.im → f (pt z) ≠ pt w₀ → ContinuousWithinAt F {z | 0 ≤ z.im} z := fun z hz h =>
    ContinuousAt.comp_continuousWithinAt (f := f ∘ pt) (mv_cont h)
      ((hE.2 _ (pt_mem_closure hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => pt_mem_closure hw)
  have hFi : ∀ z ∈ H, ∀ w ∈ H, z ≠ zs → w ≠ zs → F z = F w → z = w := fun z hz w hw h1 h2 h => by
    have h3 := congrArg (nv w₀) h
    rw [hN z (hHw z hz h1), hN w (hHw w hw h2)] at h3
    exact OnePoint.coe_injective (hinj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h3)
  set p : ℂ := F x₁ with hp
  have hpN : nv w₀ p = f (pt x₁) := hN _ (hEw hfE)
  have hp2 : F x₂ = p := by simp only [hp, hF, hf]
  have hqF : ∀ z ∈ H, z ≠ zs → F z ≠ p := fun z hz h1 h => by
    have h3 := congrArg (nv w₀) h
    rw [hN z (hHw z hz h1), hpN] at h3
    exact hHE z hz (h3 ▸ hfE)
  -- the semicircle
  set A : ℝ → ℂ := semiPt c ρ with hA
  have hA0 : A 0 = (x₂ : ℂ) := by rw [hA, InteractingSLE.Theorem14.WalkWords.semiPt_zero]; congr 1; rw [hcd, hρ]; ring
  have hAπ : A π = (x₁ : ℂ) := by rw [hA, InteractingSLE.Theorem14.WalkWords.semiPt_pi]; congr 1; rw [hcd, hρ]; ring
  have hAre : ∀ θ, θ = 0 ∨ θ = π → F (A θ) = p := by
    rintro θ (rfl | rfl)
    · rw [hA0, hp2]
    · rw [hAπ]
  have hAH : ∀ θ ∈ Ioo 0 π, A θ ∈ H ∧ A θ ≠ zs ∧ ‖A θ - c‖ = ρ := fun θ hθ => by
    have h1 := InteractingSLE.Theorem14.WalkWords.norm_semiPt_sub (c := c) hρ0.le θ
    exact ⟨InteractingSLE.Theorem14.WalkWords.semiPt_mem_H hρ0 hθ, fun h => by rw [← h] at hzD; exact hzD.ne h1, h1⟩
  have hio : ∀ θ ∈ Icc 0 π, (θ = 0 ∨ θ = π) ∨ θ ∈ Ioo 0 π := fun θ hθ => by
    rcases hθ.1.eq_or_lt with h | h
    · exact .inl (.inl h.symm)
    · rcases hθ.2.eq_or_lt with h' | h'
      · exact .inl (.inr h')
      · exact .inr ⟨h, h'⟩
  have hAF : ∀ θ ∈ Icc 0 π, ∀ θ' ∈ Icc 0 π, F (A θ) = F (A θ') → θ = θ' ∨ ((θ = 0 ∨ θ = π) ∧ (θ' = 0 ∨ θ' = π)) := fun θ hθ θ' hθ' he => by
    rcases hio θ hθ with hb | hb <;> rcases hio θ' hθ' with hb' | hb'
    · exact .inr ⟨hb, hb'⟩
    · exact absurd (he.symm.trans (hAre θ hb)) (hqF _ (hAH _ hb').1 (hAH _ hb').2.1)
    · exact absurd (he.trans (hAre θ' hb')) (hqF _ (hAH _ hb).1 (hAH _ hb).2.1)
    · exact .inl (InteractingSLE.Theorem14.WalkWords.semiPt_injOn hρ0 hθ hθ' (hFi _ (hAH _ hb).1 _ (hAH _ hb').1 (hAH _ hb).2.1 (hAH _ hb').2.1 he))
  have hAw : ∀ θ ∈ Icc 0 π, 0 ≤ (A θ).im ∧ f (pt (A θ)) ≠ pt w₀ := fun θ hθ => by
    rcases hio θ hθ with (rfl | rfl) | hb
    · rw [hA0]; exact ⟨by simp, hEw (hf ▸ hfE)⟩
    · rw [hAπ]; exact ⟨by simp, hEw hfE⟩
    · exact ⟨le_of_lt (hAH θ hb).1, hHw _ (hAH θ hb).1 (hAH θ hb).2.1⟩
  have hAc : ContinuousOn (fun θ => F (A θ)) (Icc 0 π) := fun θ hθ =>
    (hFc _ (hAw θ hθ).1 (hAw θ hθ).2).comp (InteractingSLE.Theorem14.WalkWords.continuous_semiPt c ρ).continuousWithinAt fun θ' hθ' => (hAw θ' hθ').1
  set u : ℝ → ℂ := fun t => F (A (π / 2 * t)) with hu
  set v : ℝ → ℂ := fun t => F (A (π - π / 2 * t)) with hv
  have hut : ∀ t ∈ Icc (0 : ℝ) 1, π / 2 * t ∈ Icc 0 π := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hvt : ∀ t ∈ Icc (0 : ℝ) 1, π - π / 2 * t ∈ Icc 0 π := fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have huc : ContinuousOn u (Icc 0 1) := hAc.comp (by fun_prop) fun t ht => hut t ht
  have hvc : ContinuousOn v (Icc 0 1) := hAc.comp (by fun_prop) fun t ht => hvt t ht
  have hui : InjOn u (Icc 0 1) := by
    intro t ht t' ht' he
    rcases hAF _ (hut t ht) _ (hut t' ht') he with h | ⟨h1, h2⟩
    · exact mul_left_cancel₀ (by positivity) h
    · have e1 : π / 2 * t = 0 := h1.resolve_right fun h => by nlinarith [ht.2]
      have e2 : π / 2 * t' = 0 := h2.resolve_right fun h => by nlinarith [ht'.2]
      exact mul_left_cancel₀ (show π / 2 ≠ 0 by positivity) (e1.trans e2.symm)
  have hvi : InjOn v (Icc 0 1) := by
    intro t ht t' ht' he
    rcases hAF _ (hvt t ht) _ (hvt t' ht') he with h | ⟨h1, h2⟩
    · exact mul_left_cancel₀ (show π / 2 ≠ 0 by positivity) (by linarith)
    · have e1 : π - π / 2 * t = π := h1.resolve_left fun h => by nlinarith [ht.2]
      have e2 : π - π / 2 * t' = π := h2.resolve_left fun h => by nlinarith [ht'.2]
      exact mul_left_cancel₀ (show π / 2 ≠ 0 by positivity) (by linarith)
  have hu0 : u 0 = p := by simp only [hu, mul_zero]; exact hAre 0 (.inl rfl)
  have hv0 : v 0 = p := by simp only [hv, mul_zero, sub_zero]; exact hAre _ (.inr rfl)
  have huv1 : u 1 = v 1 := by simp only [hu, hv, mul_one]; congr 2; ring
  have hint : u '' Icc 0 1 ∩ v '' Icc 0 1 ⊆ {u 0, u 1} := by
    rintro w ⟨⟨t, ht, rfl⟩, ⟨t', ht', he⟩⟩
    rcases hAF _ (hut t ht) _ (hvt t' ht') he.symm with h | ⟨h1, -⟩
    · have : t = 1 := by nlinarith [ht.2, ht'.2]
      rw [this]; exact .inr rfl
    · have : t = 0 := by
        rcases h1 with h1 | h1
        · nlinarith
        · nlinarith [ht.2]
      rw [this]; exact .inl rfl
  set J : Set ℂ := u '' Icc 0 1 ∪ v '' Icc 0 1 with hJdef
  have hJ : LQGMetric.JordanMap.IsJordanCurve J := InteractingSLE.Sec7.isJordanCurve_image_union huc hvc hui hvi (hu0.trans hv0.symm) huv1 hint
  have hJp : ∀ w ∈ J, w = p ∨ ∃ z ∈ H, z ≠ zs ∧ ‖z - c‖ = ρ ∧ w = F z := by
    have key : ∀ θ ∈ Icc 0 π, F (A θ) = p ∨ ∃ z ∈ H, z ≠ zs ∧ ‖z - c‖ = ρ ∧ F (A θ) = F z := fun θ hθ => by
      rcases hio θ hθ with hb | hb
      · exact .inl (hAre θ hb)
      · exact .inr ⟨A θ, (hAH θ hb).1, (hAH θ hb).2.1, (hAH θ hb).2.2, rfl⟩
    rintro w (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact key _ (hut t ht)
    · exact key _ (hvt t ht)
  have hnJ : ∀ z ∈ H, z ≠ zs → ‖z - c‖ ≠ ρ → F z ∉ J := fun z hz h1 h2 h => by
    rcases hJp _ h with h3 | ⟨w, hw, h3, h4, h5⟩
    · exact hqF z hz h1 h3
    · exact h2 (hFi z hz w hw h1 h3 h5 ▸ h4)
  have hEJ : ∀ q ∈ E, q ≠ f (pt x₁) → mv w₀ q ∉ J := fun q hq h h1 => by
    rcases hJp _ h1 with h3 | ⟨w, hw, h3, -, h5⟩
    · have h4 := congrArg (nv w₀) h3
      rw [nv_mv (hEw hq), hpN] at h4; exact h h4
    · have h4 := congrArg (nv w₀) h5
      rw [nv_mv (hEw hq), hN w (hHw w hw h3)] at h4
      exact hHE w hw (h4 ▸ hq)
  -- the two sides
  have hFH : ∀ {S : Set ℂ}, S ⊆ H → zs ∉ S → ContinuousOn F S := fun h1 h2 z hz =>
    (hFc z (le_of_lt (h1 hz)) (hHw z (h1 hz) fun h => h2 (h ▸ hz))).mono fun w hw => (show 0 < w.im from h1 hw).le
  set D₁ : Set ℂ := H ∩ (ball (c : ℂ) ρ \ {zs}) with hD₁
  set D₂ : Set ℂ := {z | z ∈ H ∧ ρ < ‖z - c‖} with hD₂
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hzB : zs ∈ ball (c : ℂ) ρ := by rwa [mem_ball, dist_eq_norm]
  have h1 : F '' D₁ ⊆ jordanOut J := by
    refine InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected ?_ ?_ ?_
    · refine IsPreconnected.image ?_ _ (hFH inter_subset_left fun h => h.2.2 rfl)
      have h2 : D₁ = (H ∩ ball (c : ℂ) ρ) \ {zs} := by ext z; simp only [hD₁, mem_inter_iff, mem_diff]; tauto
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (hHo.inter isOpen_ball) zs ⟨hzs, hzB⟩
      rw [h2]
      exact InteractingSLE.isPreconnected_diff_singleton_of_ball_subset ((InteractingSLE.convex_H.inter (convex_ball _ _)).isPreconnected) hr hrs
    · intro hb
      have t1 : Tendsto (fun z : ℂ => f (pt z)) (𝓝[≠] zs) (𝓝[≠] (pt w₀)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 : ContinuousAt f (pt zs) := hE.1.2.2.2.1.continuousAt (hE.1.1.1.mem_nhds ⟨zs, hzs, rfl⟩)
          have h4 := h3.tendsto.comp (OnePoint.continuous_coe.tendsto zs)
          rw [hw₀] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        · filter_upwards [nhdsWithin_le_nhds (hHo.mem_nhds hzs), self_mem_nhdsWithin] with z h3 h4 using hHw z h3 h4
      have t2 := (mv_top.comp t1) (isBounded_def.1 hb)
      have t3 : ∀ᶠ z in 𝓝[≠] zs, z ∈ H := nhdsWithin_le_nhds (hHo.mem_nhds hzs)
      have t4 : ∀ᶠ z in 𝓝[≠] zs, z ∈ ball (c : ℂ) ρ := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzB)
      have t5 : ∀ᶠ z in 𝓝[≠] zs, z ∈ ({zs}ᶜ : Set ℂ) := self_mem_nhdsWithin
      have t6 : ∀ᶠ z in 𝓝[≠] zs, F z ∈ (F '' D₁)ᶜ := t2
      obtain ⟨z, h5, h6, h7, h8⟩ := (t6.and (t3.and (t4.and t5))).exists
      exact h5 ⟨z, ⟨h6, h7, h8⟩, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      have := hz.2.1
      rw [mem_ball, dist_eq_norm] at this
      exact hnJ z hz.1 hz.2.2 this.ne
  have h2 : F '' D₂ ⊆ jordanIn J := by
    have hD : zs ∉ D₂ := fun h => lt_asymm h.2 hzD
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ ((out_conn c hρ0).image _ (hFH (fun z hz => hz.1) hD)) ?_ ?_
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact hnJ z hz.1 (fun h => hD (h ▸ hz)) hz.2.ne'
    · have h3 : IsOpen (nv w₀ ⁻¹' Eᶜ) := hE.1.2.1.1.preimage nv_cont
      have h4 : F (A (π / 2)) ∈ J := .inl ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [hu, mul_one]⟩
      have h5 : π / 2 ∈ Ioo 0 π := ⟨by positivity, by linarith⟩
      have h6 : F (A (π / 2)) ∈ nv w₀ ⁻¹' Eᶜ := by
        show nv w₀ _ ∈ Eᶜ
        rw [hN _ (hHw _ (hAH _ h5).1 (hAH _ h5).2.1)]; exact hHE _ (hAH _ h5).1
      obtain ⟨w, h7, h8⟩ := mem_closure_iff.1 (InteractingSLE.WangWu.mem_closure_jordanIn hJ h4) _ h3 h6
      obtain ⟨_, ⟨z, hz, rfl⟩, h9⟩ := hE.1.2.2.1.surjOn h7
      have h10 : F z = w := by show mv w₀ (f (pt z)) = w; rw [h9, mv_nv]
      have h11 : z ≠ zs := by
        rintro rfl
        rw [hw₀] at h9
        have := mv_nv (w₀ := w₀) w
        have h12 : invert (pt w) = pt 0 := by
          have := congrArg (translate (-w₀)) h9
          rw [nv, tr_tr'] at this
          rw [← this]; show pt (w₀ + -w₀) = _; rw [add_neg_cancel]
        have h13 := congrArg invert h12
        rw [iv_iv, SphereTopology.invert_pt_zero] at h13
        exact OnePoint.coe_ne_infty _ h13
      have hz : z ∈ H := hz
      refine ⟨w, ⟨z, ⟨hz, ?_⟩, h10⟩, h8⟩
      rcases lt_trichotomy ‖z - c‖ ρ with h | h | h
      · exact absurd h8 (Set.disjoint_right.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) (h1 ⟨z, ⟨hz, by rwa [mem_ball, dist_eq_norm], h11⟩, h10⟩))
      · obtain ⟨θ, hθ, h12⟩ := InteractingSLE.Theorem14.WalkWords.exists_semiPt_eq hρ0 hz h
        refine absurd ?_ h8.1
        rw [← h10, ← h12]
        by_cases hθ2 : θ ≤ π / 2
        · refine .inl ⟨θ / (π / 2), ⟨div_nonneg hθ.1.le (by positivity), by rw [div_le_one (by positivity)]; exact hθ2⟩, ?_⟩
          simp only [hu]; congr 2; field_simp
        · refine .inr ⟨(π - θ) / (π / 2), ⟨div_nonneg (by linarith [hθ.2]) (by positivity), by rw [div_le_one (by positivity)]; linarith⟩, ?_⟩
          simp only [hv]; congr 2; field_simp; ring
      · exact h
  -- limits
  have hlim : ∀ {S : Set ℂ} {q : Sph}, S ⊆ H → q ∈ closure (pt '' S) → f q ∈ E → mv w₀ (f q) ∈ closure (F '' S) := fun {S q} hS hq hqE => by
    have h3 : pt '' S ⊆ closure half := (image_mono hS).trans subset_closure
    have h4 : ContinuousWithinAt (fun q => mv w₀ (f q)) (pt '' S) q :=
      (mv_cont (hEw hqE)).comp_continuousWithinAt ((hE.2 q (closure_minimal h3 isClosed_closure hq)).mono h3)
    have h5 := h4.mem_closure_image hq
    rwa [image_image] at h5
  have hmc : |m - c| < ρ := by rw [abs_lt, hcd, hρ]; constructor <;> linarith [hm.1, hm.2]
  have h3 : mv w₀ (f (pt m)) ∈ jordanOut J := by
    have h4 := hlim (S := D₁) inter_subset_left (real_lim (x := m) (isOpen_ball.sdiff isClosed_singleton) ⟨by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hmc, fun h => by
        have h5 : zs = (m : ℂ) := (mem_singleton_iff.1 h).symm
        have h6 : 0 < zs.im := hzs
        rw [h5] at h6; simp at h6⟩) (hPE hmP)
    have h5 := closure_mono h1 h4
    rw [InteractingSLE.Foundations.ThetaCurve.closure_jordanOut hJ] at h5
    exact h5.resolve_right (hEJ _ (hPE hmP) fun h => hc (h ▸ hmP))
  have h4 : mv w₀ (f q) ∈ jordanIn J := by
    have h6 : q ∈ closure (pt '' D₂) := by
      rcases hq with rfl | ⟨n, rfl, hn⟩
      · exact pole_lim c ρ
      · refine real_lim (V := {z : ℂ | ρ < ‖z - c‖}) (isOpen_lt continuous_const (by fun_prop)) ?_
        show ρ < ‖(n : ℂ) - c‖
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        by_contra h7
        have := abs_le.1 (not_lt.1 h7)
        rw [hcd, hρ] at this
        exact hn ⟨by linarith [this.1], by linarith [this.2]⟩
    have h5 := closure_mono h2 (hlim (S := D₂) (fun z hz => hz.1) h6 (hPE hqP))
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at h5
    exact h5.resolve_right (hEJ _ (hPE hqP) fun h => hc (h ▸ hqP))
  have h5 : IsPreconnected (mv w₀ '' P) := hP.image _ fun q hq => (mv_cont (hEw (hPE hq))).continuousWithinAt
  have h6 := InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ h5 (Set.disjoint_left.2 (by
    rintro _ ⟨q, hq, rfl⟩; exact hEJ q (hPE hq) fun h => hc (h ▸ hq))) ⟨_, mem_image_of_mem _ hqP, h4⟩
  exact Set.disjoint_right.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) h3 (h6 (mem_image_of_mem _ hmP))

end IGBlueprint.Lib.N53_1Fin
