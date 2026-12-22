import IGBlueprint.Lib.N27_6FinSec
import IGBlueprint.Lib.N27_4FinTurn
import IGBlueprint.Arrivals

/-!
# Node 27.6: parts of a sector

`corner_off`: the corner chart does not meet the arc. `diag_lift`: the limit of a secant lift on the diagonal is a lift of the
derivative. `norm_lift`: the secant lift with the value zero along a side. `clock`: a clock which runs from the end of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N27_1Fin

/-- The corner chart, on a smaller half-disk, does not meet the arc. -/
theorem corner_off {p : ℝ → ℂ} {d x : ℝ} (e : Side) (hd : 0 < d) (hc : ContinuousOn p (Icc (-d) d))
    (hi : InjOn p (Icc (-d) d)) (hw : ∀ u ∈ Icc (-d) d, e.sign * u ≤ 0 → p u = ((x + u : ℝ) : ℂ))
    (hpH : ∀ u ∈ Icc (-d) d, 0 < e.sign * u → p u ∈ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (φ : ℂ → ℂ) (g : ℝ → ℝ), 0 < r ∧ ContinuousOn φ (closure (halfDisk r)) ∧
      InjOn φ (closure (halfDisk r)) ∧ DifferentiableOn ℂ φ (halfDisk r) ∧ Continuous g ∧ g 0 = 0 ∧
      StrictMonoOn g (Icc (-r) r) ∧ (∀ t : ℝ, φ t = p (g t)) ∧ (∀ t ∈ Icc (-r) r, g t ∈ Icc (-d) d) ∧
      (∀ z ∈ closure (halfDisk r), φ z ∈ ball (x : ℂ) ε) ∧ MapsTo φ (halfDisk r) H ∧
      ∀ z ∈ halfDisk r, φ z ∉ p '' Icc (-d) d := by
  obtain ⟨r, φ, g, hr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := corner e hd hc hi hw hpH hε
  have hm : (-r) ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hM : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hgm : g (-r) < 0 := by have := h6 hm h0 (by linarith); rwa [h5] at this
  have hgM : 0 < g r := by have := h6 h0 hM hr; rwa [h5] at this
  have h0d : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have hp0 : p 0 = x := by have := hw 0 h0d (by simp); simpa using this
  have hC : IsCompact (p '' (Icc (-d) d \ Ioo (g (-r)) (g r))) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hc.mono sdiff_subset)
  have hxC : (x : ℂ) ∉ p '' (Icc (-d) d \ Ioo (g (-r)) (g r)) := by
    rintro ⟨u, ⟨hu, hu'⟩, h⟩
    have := hi hu h0d (h.trans hp0.symm)
    exact hu' (by rw [this]; exact ⟨hgm, hgM⟩)
  obtain ⟨ε₁, hε₁, h11⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl _ hxC
  have hcl0 : (0 : ℂ) ∈ closure (halfDisk r) := mem_clHalf (by simp) (by simpa using hr)
  have hφ0 : φ 0 = x := by have := h7 0; rw [h5, hp0] at this; simpa using this
  obtain ⟨r₃, hr₃, h12⟩ : ∃ r₃ > 0, ∀ z ∈ closure (halfDisk r), ‖z‖ < r₃ → φ z ∈ ball (x : ℂ) ε₁ := by
    have h13 := (h1 0 hcl0).tendsto
    rw [hφ0] at h13
    obtain ⟨r₃, h14, h15⟩ := Metric.mem_nhdsWithin_iff.1 (h13 (ball_mem_nhds _ hε₁))
    exact ⟨r₃, h14, fun z hz hzr => h15 ⟨mem_ball_zero_iff.2 hzr, hz⟩⟩
  set r' := min r (r₃ / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (by linarith)
  have hsub : halfDisk r' ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
  have hI : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith [min_le_left r (r₃ / 2)]) (min_le_left _ _)
  refine ⟨r', φ, g, hr'0, h1.mono (closure_mono hsub), h2.mono (closure_mono hsub), h3.mono hsub, h4, h5, h6.mono hI, h7,
    fun t ht => h8 t (hI ht), fun z hz => h9 z (closure_mono hsub hz), h10.mono_left hsub, ?_⟩
  rintro z hz ⟨u, hu, h⟩
  have hzr : ‖z‖ < r₃ := (mem_ball_zero_iff.1 hz.2).trans_le ((min_le_right _ _).trans (by linarith))
  have h13 := h12 z (subset_closure (hsub hz)) hzr
  by_cases hu' : u ∈ Ioo (g (-r)) (g r)
  · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (by linarith) h4.continuousOn hu'
    have hzi : 0 < z.im := hz.1
    have h14 : φ (t : ℂ) = φ z := by rw [h7]; exact h
    have h15 : (t : ℂ) = z := h2 (mem_clHalf (by simp) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨ht.1, ht.2⟩)) (subset_closure (hsub hz)) h14
    rw [← h15] at hzi; simp at hzi
  · exact h11 h13 ⟨u, ⟨hu, hu'⟩, h⟩

/-- **The lift of the derivative.** -/
theorem diag_lift {O : Set ℂ} (ho : IsOpen O) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f O) (hi : InjOn f O)
    {L : ℂ → ℂ → ℝ} (hL : PairLift O f L) :
    ∃ α, Lift O f α ∧ ∀ z ∈ O, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z)) := by
  let α : ℂ → ℝ := fun z => limUnder (𝓝[≠] z) (L z)
  have key : ∀ z₀ ∈ O, ∃ r > 0, ball z₀ r ⊆ O ∧ ∃ α₀ : ℂ → ℝ, ContinuousOn α₀ (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r, Tendsto (L z) (𝓝[≠] z) (𝓝 (α₀ z)) := by
    intro z₀ hz₀
    have hdn : deriv f z₀ ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd hi hz₀
    set β := (deriv f z₀).arg with hβ
    have hv : cis (-β) * deriv f z₀ = (‖deriv f z₀‖ : ℂ) := by
      have h1 : deriv f z₀ = (‖deriv f z₀‖ : ℂ) * cis β := (Complex.norm_mul_exp_arg_mul_I _).symm
      have h2 : cis (-β) * cis β = 1 := by unfold cis; rw [← Complex.exp_add]; simp
      calc _ = cis (-β) * ((‖deriv f z₀‖ : ℂ) * cis β) := by rw [← h1]
        _ = (cis (-β) * cis β) * (‖deriv f z₀‖ : ℂ) := by ring
        _ = _ := by rw [h2, one_mul]
    have hdc := N27_4Fin.deriv_cont ho hd
    have hc : ContinuousAt (fun z => (cis (-β) * deriv f z).re) z₀ :=
      Complex.continuous_re.continuousAt.comp ((hdc.continuousAt (ho.mem_nhds hz₀)).const_mul _)
    have h0 : 0 < (cis (-β) * deriv f z₀).re := by rw [hv]; exact norm_pos_iff.2 hdn
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (ho.mem_nhds hz₀) (hc.eventually (lt_mem_nhds h0)))
    have hsub : ball z₀ r ⊆ O := fun z hz => (hrs hz).1
    obtain ⟨c, -, h1⟩ := N27_4Fin.local_diag isOpen_ball (convex_ball _ _) ⟨z₀, mem_ball_self hr⟩ (hd.mono hsub)
      (fun z hz => (hrs hz).2) (N27_4Fin.PairLift.mono' hL hsub) (α := fun z => β + (cis (-β) * deriv f z).arg) fun z _ => rfl
    refine ⟨r, hr, hsub, _, ?_, h1⟩
    refine ContinuousOn.add (continuousOn_const.add fun z hz => ?_) continuousOn_const
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => cis (-β) * deriv f z)
      (Complex.continuousAt_arg (Or.inl (hrs hz).2)) ((hdc.mono hsub z hz).const_mul _)
  have hα : ∀ z ∈ O, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z)) := fun z hz => by
    obtain ⟨r, hr, -, α₀, -, h1⟩ := key z hz
    have h2 := h1 z (mem_ball_self hr)
    show Tendsto _ _ (𝓝 (limUnder (𝓝[≠] z) (L z)))
    rwa [h2.limUnder_eq]
  refine ⟨α, ⟨fun z hz => ?_, fun z hz => ?_⟩, hα⟩
  · obtain ⟨r, hr, hsub, α₀, hc, h1⟩ := key z hz
    refine ((hc.continuousAt (ball_mem_nhds z hr)).congr ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact tendsto_nhds_unique (h1 w hw) (hα w (hsub hw))
  · have hdn : deriv f z ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd hi hz
    have h1 : HasDerivAt f (deriv f z) z := ((hd z hz).differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have h2 : Tendsto (fun w => (f w - f z) / (w - z)) (𝓝[≠] z) (𝓝 (deriv f z)) := by
      refine h1.tendsto_slope.congr fun w => ?_
      rw [slope_def_field]
    refine ⟨hdn, ?_⟩
    have hcis : Continuous cis := by unfold cis; fun_prop
    have h3 : Tendsto (fun w => (‖(f w - f z) / (w - z)‖ : ℂ) * cis (L z w)) (𝓝[≠] z)
        (𝓝 ((‖deriv f z‖ : ℂ) * cis (α z))) :=
      ((Complex.continuous_ofReal.tendsto _).comp h2.norm).mul ((hcis.tendsto _).comp (hα z hz))
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz), self_mem_nhdsWithin] with w hw hw'
    exact ((hL.2 z hz w hw (Ne.symm hw')).1.2).symm

/-- The secant lift which is zero along a side. -/
theorem norm_lift {K : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift K f L) (h0 : (0 : ℂ) ∈ K) {J : Set ℝ}
    (hJ : IsPreconnected J) (hJn : J.Nonempty) (hJK : ∀ y ∈ J, y ≠ 0 ∧ (y : ℂ) ∈ K)
    (hp : ∀ y ∈ J, ∃ c : ℝ, 0 < c ∧ (f y - f 0) / ((y : ℂ) - 0) = c) :
    ∃ L', PairLift K f L' ∧ ∀ y ∈ J, L' 0 y = 0 := by
  have h1 : ∀ y ∈ J, ∃ n : ℤ, L 0 y = n * (2 * π) := fun y hy => by
    obtain ⟨c, hc, h2⟩ := hp y hy
    have h3 := (h.2 0 h0 y (hJK y hy).2 (by exact_mod_cast (hJK y hy).1.symm)).1
    rw [h2] at h3
    have h4 := h3.2
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at h4
    have h5 : cis (L 0 y) = 1 := by
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      exact mul_left_cancel₀ hc' (by rw [mul_one]; exact h4.symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h5
    refine ⟨n, ?_⟩
    have h6 := congrArg Complex.im hn
    simpa using h6
  obtain ⟨y₀, hy₀⟩ := hJn
  obtain ⟨n₀, hn₀⟩ := h1 y₀ hy₀
  have hcont : ContinuousOn (fun y : ℝ => L 0 y) J := by
    refine h.1.comp (f := fun y : ℝ => ((0 : ℂ), (y : ℂ))) (by fun_prop) fun y hy => ⟨h0, (hJK y hy).2, ?_⟩
    intro h
    have h : (0 : ℂ) = (y : ℂ) := h
    exact (hJK y hy).1 (by exact_mod_cast h.symm)
  have hall : ∀ y ∈ J, L 0 y = n₀ * (2 * π) := fun y hy => by
    by_contra hne
    obtain ⟨n, hn⟩ := h1 y hy
    have hord := (hJ.image _ hcont).ordConnected
    have hπ := Real.pi_pos
    have mid : ∀ a b : ℤ, a < b → ∀ m₁ m₂ : ℝ, m₁ ∈ (fun y : ℝ => L 0 y) '' J → m₂ ∈ (fun y : ℝ => L 0 y) '' J →
        m₁ = a * (2 * π) → m₂ = b * (2 * π) → False := fun a b hab m₁ m₂ hm₁ hm₂ e1 e2 => by
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have h10 : a * (2 * π) + π ∈ Icc m₁ m₂ := ⟨by linarith, by nlinarith⟩
      obtain ⟨w, hw, h7⟩ := hord.out hm₁ hm₂ h10
      obtain ⟨k, hk⟩ := h1 w hw
      have h7 : L 0 w = a * (2 * π) + π := h7
      rw [hk] at h7
      have h8 : (2 * (k - a) : ℝ) = 1 := by
        have : (2 * (k - a) : ℝ) * π = 1 * π := by linarith
        exact mul_right_cancel₀ hπ.ne' this
      have h9 : (2 * (k - a) : ℤ) = 1 := by exact_mod_cast h8
      omega
    rcases lt_trichotomy n n₀ with h2 | h2 | h2
    · exact mid n n₀ h2 _ _ ⟨y, hy, rfl⟩ ⟨y₀, hy₀, rfl⟩ hn hn₀
    · exact hne (by rw [hn, h2])
    · exact mid n₀ n h2 _ _ ⟨y₀, hy₀, rfl⟩ ⟨y, hy, rfl⟩ hn₀ hn
  refine ⟨fun z w => L z w - n₀ * (2 * π), ⟨h.1.sub continuousOn_const, fun z hz w hw hzw => ?_⟩, fun y hy => by
    show L 0 y - _ = 0; rw [hall y hy, sub_self]⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := h.2 z hz w hw hzw
  refine ⟨⟨a1, ?_⟩, by show L z w - _ = L w z - _; rw [a3]⟩
  have h2 : cis (L z w - n₀ * (2 * π)) = cis (L z w) := by
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n₀, by push_cast; ring⟩
  show _ = _ * cis (L z w - n₀ * (2 * π))
  rw [h2]; exact a2

/-- **A clock from the end.** -/
theorem clock {I : Set ℝ} (ho : IsOpen I) (hl : ∀ t ∈ I, Iic t ⊆ I) {s : ℝ} (hs : s ∈ I) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioc 0 1) ∧ StrictAntiOn τ (Ioc 0 1) ∧ MapsTo τ (Ioc 0 1) (I ∩ Ici s) ∧ τ 1 = s ∧
      (∀ t ∈ I, s ≤ t → ∃ u ∈ Ioc (0 : ℝ) 1, τ u = t) ∧ Tendsto τ (𝓝[>] 0) (late I) := by
  suffices h : ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioc 0 1) ∧ StrictAntiOn τ (Ioc 0 1) ∧ MapsTo τ (Ioc 0 1) (I ∩ Ici s) ∧ τ 1 = s ∧
      (∀ t ∈ I, s ≤ t → ∃ u ∈ Ioc (0 : ℝ) 1, τ u = t) by
    obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h
    refine ⟨τ, h1, h2, h3, h4, h5, ?_⟩
    unfold late
    refine tendsto_iInf.2 fun a => tendsto_iInf.2 fun ha => tendsto_principal.2 ?_
    have hm : max a s ∈ I := by rcases max_choice a s with h | h <;> rw [h] <;> assumption
    obtain ⟨u, hu, h6⟩ := h5 _ hm (le_max_right _ _)
    filter_upwards [Ioo_mem_nhdsGT hu.1] with v hv
    have hv1 : v ∈ Ioc (0 : ℝ) 1 := ⟨hv.1, hv.2.le.trans hu.2⟩
    exact ⟨(h3 hv1).1, ((le_max_left a s).trans_eq h6.symm).trans_lt (h2 hv1 hu hv.2)⟩
  by_cases hb : BddAbove I
  · set E := sSup I with hE
    have hsE : ∀ t ∈ I, t < E := fun t ht => by
      obtain ⟨e, he, h1⟩ := Metric.isOpen_iff.1 ho t ht
      have h2 : t + e / 2 ∈ I := h1 (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
      linarith [le_csSup hb h2]
    have hin : ∀ t < E, t ∈ I := fun t ht => by
      obtain ⟨u, hu, h1⟩ := exists_lt_of_lt_csSup ⟨s, hs⟩ ht
      exact hl u hu h1.le
    have h0 : 0 < E - s := sub_pos.2 (hsE s hs)
    refine ⟨fun u => E - u * (E - s), by fun_prop, fun u _ v _ h => ?_, fun u hu => ⟨hin _ ?_, ?_⟩, by ring, fun t ht hst => ?_⟩
    · show E - v * (E - s) < E - u * (E - s); nlinarith
    · nlinarith [mul_pos hu.1 h0]
    · show s ≤ E - u * (E - s); nlinarith [hu.2]
    · refine ⟨(E - t) / (E - s), ⟨div_pos (sub_pos.2 (hsE t ht)) h0, (div_le_one h0).2 (by linarith)⟩, ?_⟩
      show E - (E - t) / (E - s) * (E - s) = t
      rw [div_mul_cancel₀ _ h0.ne']; ring
  · have hin : ∀ t, t ∈ I := fun t => by
      obtain ⟨u, hu, h1⟩ := not_bddAbove_iff.1 hb t
      exact hl u hu h1.le
    refine ⟨fun u => s + (u⁻¹ - 1), ?_, fun u hu v hv h => ?_, fun u hu => ⟨hin _, ?_⟩, by simp, fun t _ hst => ?_⟩
    · exact continuousOn_const.add ((continuousOn_inv₀.mono fun u hu => ne_of_gt hu.1).sub continuousOn_const)
    · show s + (v⁻¹ - 1) < s + (u⁻¹ - 1)
      linarith [inv_strictAnti₀ hu.1 h]
    · show s ≤ s + (u⁻¹ - 1)
      linarith [(one_le_inv₀ hu.1).2 hu.2]
    · have h1 : 0 < t - s + 1 := by linarith
      refine ⟨(t - s + 1)⁻¹, ⟨inv_pos.2 h1, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
      show s + ((t - s + 1)⁻¹⁻¹ - 1) = t
      rw [inv_inv]; ring

end IGBlueprint.Lib.N27_6Fin
