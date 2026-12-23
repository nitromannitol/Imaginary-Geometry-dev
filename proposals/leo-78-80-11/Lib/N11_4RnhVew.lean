import IGBlueprint.Lib.N11_4RnoStp
import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowBoundary

/-! # Node 11.4, `ShoreStep`: a half ball which goes to the component is seen

If the inverse map of the time `s` sends a half ball at the real point `q ≠ 0` into the component `O`, then the later flow is free near `q`,
the reflected maps converge, and `q` is seen at a point of the chart (`view_of_sub`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)

namespace IGBlueprint.Lib.N11_4Rnh

open IGBlueprint
open IGBlueprint.Lib.N11_4Rno
open IGBlueprint.Lib.N11_1Rep
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable {w : Word} {a : Stage} {T τ : ℝ≥0∞} {O : Set ℂ} {Y : ℂ → ℂ} {l : ℂ → ℝ} {v c : ℝ≥0 → ℝ}

/-- A map which extends over the line to an injective real map has a continuous inverse on the upper side. -/
theorem chart_inv {Z Yh : ℂ → ℂ} {q ρ : ℝ} (hρ : 0 < ρ) (h1 : DifferentiableOn ℂ Yh (ball (q : ℂ) ρ)) (h2 : InjOn Yh (ball (q : ℂ) ρ))
    (h3 : EqOn Yh Z (ball (q : ℂ) ρ ∩ H)) (h4 : ∀ t : ℝ, (t : ℂ) ∈ ball (q : ℂ) ρ → (Yh t).im = 0) (hZ : ∀ ζ ∈ ball (q : ℂ) ρ ∩ H, Z ζ ∈ H) :
    Tendsto Z (𝓝[H] (q : ℂ)) (𝓝 (Yh q)) ∧ ∀ ε > 0, ∀ᶠ ξ in 𝓝[H] (Yh q), ∃ ζ ∈ ball (q : ℂ) ρ ∩ H, dist ζ q < ε ∧ Z ζ = ξ := by
  have hqb : (q : ℂ) ∈ ball (q : ℂ) ρ := mem_ball_self hρ
  have hB : ball (q : ℂ) ρ ∩ H ∈ 𝓝[H] (q : ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) self_mem_nhdsWithin
  have ht : Tendsto Z (𝓝[H] (q : ℂ)) (𝓝 (Yh q)) := by
    refine (((h1.continuousOn.continuousAt (ball_mem_nhds _ hρ)).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hB] with ζ hζ using h3 hζ
  refine ⟨ht, fun ε hε => ?_⟩
  have ho : IsOpen (Yh '' ball (q : ℂ) ρ) := (QuantumZipper.CA.univalentOPH isOpen_ball h1 h2).open_target
  have hg := (N11_1FinGeo.inv_diff isOpen_ball h1 h2).continuousOn
  set g := invFunOn Yh (ball (q : ℂ) ρ) with hgd
  have hgY : ∀ ζ ∈ ball (q : ℂ) ρ, g (Yh ζ) = ζ := fun ζ hζ => h2 (invFunOn_mem ⟨ζ, hζ, rfl⟩) hζ (invFunOn_eq (f := Yh) ⟨ζ, hζ, rfl⟩)
  have hgc : ContinuousAt g (Yh q) := hg.continuousAt (ho.mem_nhds ⟨_, hqb, rfl⟩)
  have h5 : ∀ᶠ ξ in 𝓝 (Yh q), ξ ∈ Yh '' ball (q : ℂ) ρ ∧ dist (g ξ) q < ε := by
    refine (ho.eventually_mem ⟨_, hqb, rfl⟩).and ?_
    have := hgc.tendsto
    rw [hgY _ hqb] at this
    exact this (ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
  set S := ball (Yh q) δ ∩ H
  have hS : IsPreconnected (g '' S) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
    (hg.mono fun ξ hξ => (h6 ξ hξ.1).1)
  have hin : ∀ ξ ∈ S, g ξ ∈ ball (q : ℂ) ρ ∧ Yh (g ξ) = ξ := fun ξ hξ =>
    ⟨invFunOn_mem (h6 ξ hξ.1).1, invFunOn_eq (h6 ξ hξ.1).1⟩
  have : (𝓝[H] (q : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot q
  obtain ⟨ζ₀, h7, h8⟩ := (show ∀ᶠ ζ in 𝓝[H] (q : ℂ), ζ ∈ ball (q : ℂ) ρ ∩ H from hB).and (ht.eventually (ball_mem_nhds _ hδ)) |>.exists
  have h9 : ζ₀ ∈ g '' S := ⟨Yh ζ₀, ⟨by rw [h3 h7]; exact h8, by rw [h3 h7]; exact hZ _ h7⟩, hgY _ h7.1⟩
  have hup : g '' S ⊆ {z : ℂ | 0 < z.im} := by
    refine hS.subset_left_of_subset_union (v := {z : ℂ | z.im < 0}) (isOpen_lt continuous_const Complex.continuous_im)
      (isOpen_lt Complex.continuous_im continuous_const) (disjoint_left.2 fun z (h : 0 < z.im) (h' : z.im < 0) => lt_asymm h h') ?_ ⟨ζ₀, h9, h7.2⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    rcases lt_trichotomy (g ξ).im 0 with h | h | h
    · exact Or.inr h
    · exfalso
      have e : g ξ = ((g ξ).re : ℂ) := Complex.ext (by simp) (by simp [h])
      have h10 := h4 (g ξ).re (by rw [← e]; exact (hin ξ hξ).1)
      rw [← e, (hin ξ hξ).2] at h10
      exact (show 0 < ξ.im from hξ.2).ne' h10
    · exact Or.inl h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (Yh q) hδ), self_mem_nhdsWithin] with ξ h10 h11
  have h12 : g ξ ∈ H := hup ⟨ξ, ⟨h10, h11⟩, rfl⟩
  exact ⟨g ξ, ⟨(hin ξ ⟨h10, h11⟩).1, h12⟩, (h6 ξ h10).2, by rw [← h3 ⟨(hin ξ ⟨h10, h11⟩).1, h12⟩]; exact (hin ξ ⟨h10, h11⟩).2⟩

/-- **The later flow is free near `q`.** -/
theorem later (ha : Fine w a) (hoff : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → Disjoint O (a.toDrive.hull s)) {s : ℝ≥0} {ζ : ℂ} (hζ : ζ ∈ H) (hO : Inv a s ζ ∈ O)
    (hOH : O ⊆ H) {s' : ℝ≥0} (h1 : s ≤ s') (h2 : (s' : ℝ≥0∞) < τ) : ζ ∉ fwdHull (shiftDrive a.toDrive.realDriver s) ((s' : ℝ) - s) ∧
      fwdMap (shiftDrive a.toDrive.realDriver s) ((s' : ℝ) - s) ζ = a.toDrive.centered s' (Inv a s ζ) := by
  have hW := driver_cont ha
  have h0 := driver_zero ha
  have h3 : (0 : ℝ) ≤ (s' : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 h1)
  have h4 := InteractingSLE.fwdMap_add_shift hW h0 s.coe_nonneg h3 (z := Inv a s ζ) (by
    rw [add_sub_cancel]
    exact ⟨hOH hO, fun h => disjoint_left.1 (hoff s' h2) hO h⟩)
  have h5 : fwdMap a.toDrive.realDriver s (Inv a s ζ) = ζ := QuantumZipper.RS.fwdMap_fwdMapInv hW h0 s.coe_nonneg hζ
  rw [h5, add_sub_cancel] at h4
  exact ⟨h4.1.2, h4.2⟩

theorem view_of_sub (ha : Fine w a) (hOH : O ⊆ H) (hτ : 0 < τ) (hoff : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → Disjoint O (a.toDrive.hull s))
    (hF : IGBlueprint.Lib.N11_1Rep.Frame a O τ Y l v c) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < τ) {q r₀ : ℝ} (hr₀ : 0 < r₀) (hq : q ≠ 0)
    (hsub₀ : ∀ ζ ∈ ball (q : ℂ) r₀ ∩ H, Inv a s ζ ∈ O) : ∃ x, View a O Y s x q := by
  have hW := driver_cont ha
  have h0 := driver_zero ha
  have := tail_neBot hτ
  set V := shiftDrive a.toDrive.realDriver s with hV
  have hVc : Continuous V := QuantumZipper.RS.continuous_shiftDrive hW s
  have hV0 : V 0 = 0 := QuantumZipper.RS.shiftDrive_zero _ _
  set r := min r₀ |q| with hrd
  have hr : 0 < r := lt_min hr₀ (abs_pos.2 hq)
  have hsub : ∀ ζ ∈ ball (q : ℂ) r ∩ H, Inv a s ζ ∈ O := fun ζ hζ => hsub₀ ζ ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζ.2⟩
  have h00 : (0 : ℂ) ∉ ball (q : ℂ) r := fun h => by
    rw [mem_ball, dist_comm, dist_zero_right, Complex.norm_real] at h
    exact absurd (h.trans_le (min_le_right _ _)) (lt_irrefl _)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  set ρ := rad (r / 2) (1 / 2)
  have hρ : 0 < ρ := rad_pos (half_pos hr) hhalf
  have hρr : ρ < r := rad_lt hr
  set Z : ℂ → ℂ := fun ζ => Y (Inv a s ζ) with hZ
  have hInvH : ∀ ζ ∈ H, Inv a s ζ ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver s := fun ζ hζ =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 s.coe_nonneg hζ
  have hInvd : DifferentiableOn ℂ (Inv a s) H := (InteractingSLE.isConformalBijection_fwdMapInv hW h0 s.coe_nonneg).1
  have hInvi : InjOn (Inv a s) H := (InteractingSLE.isConformalBijection_fwdMapInv hW h0 s.coe_nonneg).2.injOn
  have hex : ∀ s' : ℝ≥0, ∃ (f : ℂ → ℂ) (A : ℝ), s ≤ s' → (s' : ℝ≥0∞) < τ → NearLin f q ρ (1 / 2) A ∧
      EqOn f (fun ζ => a.toDrive.centered s' (Inv a s ζ)) (ball (q : ℂ) ρ ∩ QuantumZipper.H) := fun s' => by
    by_cases h : s ≤ s' ∧ (s' : ℝ≥0∞) < τ
    · have hd : Disjoint (ball (q : ℂ) r) (fwdHull V ((s' : ℝ) - s)) := disjoint_left.2 fun ζ hζ hζ' =>
        (later ha hoff hζ'.1 (hsub ζ ⟨hζ, hζ'.1⟩) hOH h.1 h.2).1 hζ'
      obtain ⟨f, A, h1, h2, -⟩ := flow_nearLin hVc hV0 (sub_nonneg.2 (NNReal.coe_le_coe.2 h.1)) hr hhalf (by norm_num) hd h00
      refine ⟨f, A, fun _ _ => ⟨h1, fun ζ hζ => (h2 hζ).trans ?_⟩⟩
      exact (later ha hoff hζ.2 (hsub ζ ⟨ball_subset_ball hρr.le hζ.1, hζ.2⟩) hOH h.1 h.2).2
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f A hfA using hex
  set N : ℝ≥0 → ℂ → ℂ := fun s z => (f s z - (v s : ℝ)) / (c s : ℝ) with hN
  set z₁ : ℂ := q + (ρ / 2 : ℝ) * Complex.I with hz₁
  have hz₁b : z₁ ∈ ball (q : ℂ) ρ := ball_up (by rw [abs_of_pos (half_pos hρ)]; linarith)
  have hz₁i : 0 < z₁.im := by simpa [hz₁] using half_pos hρ
  set J := ball (q : ℂ) ρ ∩ QuantumZipper.H with hJ
  have hopen : IsOpen J := isOpen_ball.inter QuantumZipper.isOpen_H
  have hJO : MapsTo (Inv a s) J O := fun z hz => hsub z ⟨ball_subset_ball hρr.le hz.1, hz.2⟩
  have hgood : ∀ᶠ s' : ℝ≥0 in tail τ, (s ≤ s' ∧ (s' : ℝ≥0∞) < τ) ∧ 0 < c s' := ((tail_ge hs).and (tail_lt τ)).and hF.pos
  set M : ℝ≥0 → ℂ → ℂ := fun s' ζ => (a.toDrive.centered s' (Inv a s ζ) - (v s' : ℝ)) / (c s' : ℝ) with hM
  have hNe : ∀ s' : ℝ≥0, (s ≤ s' ∧ (s' : ℝ≥0∞) < τ) → EqOn (N s') (M s') J := fun s' hs' z hz => by
    show (f s' z - (v s' : ℝ)) / (c s' : ℝ) = _
    rw [(hfA s' hs'.1 hs'.2).2 hz]
  have hMc : TendstoLocallyUniformlyOn M Z (tail τ) J := hF.conv.comp (Inv a s) hJO (hInvd.continuousOn.mono inter_subset_right)
  have hZd : DifferentiableOn ℂ Z J := hF.diff.comp (hInvd.mono inter_subset_right) hJO
  have hZi : InjOn Z J := fun x hx y hy e => hInvi hx.2 hy.2 (hF.bij.injOn (hJO hx) (hJO hy) e)
  have hdl : Tendsto (fun s' => deriv (N s') z₁) (tail τ) (𝓝 (deriv Z z₁)) := by
    have h1 := (hMc.deriv (by
      filter_upwards [tail_lt τ] with s' hs'
      refine ((DifferentiableOn.comp (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW s'.coe_nonneg) (hInvd.mono inter_subset_right) ?_).sub_const _).div_const _
      exact fun y hy => ⟨hOH (hJO hy), fun h => disjoint_left.1 (hoff s' hs') (hJO hy) h⟩) hopen).tendsto_at ⟨hz₁b, hz₁i⟩
    refine h1.congr' ?_
    filter_upwards [hgood] with s' hs'
    exact (((hNe s' hs'.1).eventuallyEq_of_mem (hopen.mem_nhds ⟨hz₁b, hz₁i⟩)).deriv_eq).symm
  have hD : 0 < ‖deriv Z z₁‖ := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hopen hZd hZi ⟨hz₁b, hz₁i⟩)
  set D := ‖deriv Z z₁‖
  have hB : ∀ᶠ s' : ℝ≥0 in tail τ, (s ≤ s' ∧ (s' : ℝ≥0∞) < τ) ∧ 0 < c s' ∧ D / 3 < A s' / c s' ∧ A s' / c s' < 4 * D := by
    filter_upwards [hgood, hdl.norm.eventually (Ioo_mem_nhds (half_lt_self hD) (show D < 2 * D by linarith))] with s' hs' hs2
    obtain ⟨h1, h2⟩ := hs'
    have h3 := (hfA s' h1.1 h1.2).1
    have h4 : deriv (N s') z₁ = deriv (f s') z₁ / (c s' : ℝ) := by
      rw [hN]; simp only [deriv_div_const, deriv_sub_const]
    have h5 := h3.slope z₁ hz₁b
    have h6 : |‖deriv (f s') z₁‖ - A s'| ≤ 1 / 2 * A s' := by
      have := (abs_norm_sub_norm_le (deriv (f s') z₁) (A s' : ℂ)).trans h5
      rwa [Complex.norm_real, Real.norm_of_nonneg h3.pos.le] at this
    rw [h4, norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le] at hs2
    obtain ⟨h7, h8⟩ := hs2
    rw [lt_div_iff₀ h2] at h7
    rw [div_lt_iff₀ h2] at h8
    obtain ⟨h9, h10⟩ := abs_le.1 h6
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [lt_div_iff₀ h2]; linarith
    · rw [div_lt_iff₀ h2]; linarith
  have hNs : ∀ s z z', N s z - N s z' = (f s z - f s z') / (c s : ℝ) := fun s z z' => by
    rw [hN]; ring
  obtain ⟨Yh, h1, h2, h3, h4⟩ := refl_lim (F := tail τ) (N := N) (Y := Z) (x := q) (ρ := ρ) (m := D / 6) (L := 6 * D)
    (by positivity) (by positivity) (hgood.mono fun s hs => ((hfA s hs.1.1 hs.1.2).1.diff.sub_const _).div_const _)
    (by
      filter_upwards [hB] with s hs z hz z' hz'
      have h1 := (hfA s hs.1.1 hs.1.2).1
      have h2 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (h1.lin z hz z' hz'))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.pos.le] at h2
      rw [hNs, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.2.1.le, le_div_iff₀ hs.2.1]
      have h3 := (lt_div_iff₀ hs.2.1).1 hs.2.2.1
      have h4 := mul_le_mul_of_nonneg_right h3.le (norm_nonneg (z - z'))
      linarith)
    (by
      filter_upwards [hB] with s hs z hz z' hz'
      have h1 := (hfA s hs.1.1 hs.1.2).1
      have h2 := (norm_sub_norm_le _ _).trans (h1.lin z hz z' hz')
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.pos.le] at h2
      rw [hNs, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.2.1.le, div_le_iff₀ hs.2.1]
      have h3 := (div_lt_iff₀ hs.2.1).1 hs.2.2.2
      have h4 := mul_le_mul_of_nonneg_right h3.le (norm_nonneg (z - z'))
      linarith)
    (by
      filter_upwards [hgood] with s hs z hz
      show (f s (conj z) - (v s : ℝ)) / (c s : ℝ) = conj ((f s z - (v s : ℝ)) / (c s : ℝ))
      rw [(hfA s hs.1.1 hs.1.2).1.refl z hz, map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal])
    (fun z hz hzi => by
      refine (hMc.tendsto_at ⟨hz, hzi⟩).congr' ?_
      filter_upwards [hgood] with s hs
      exact (hNe s hs.1 ⟨hz, hzi⟩).symm)
  obtain ⟨h5, h6⟩ := chart_inv hρ h1 h2 h3 h4 fun ζ hζ => hF.bij.mapsTo (hJO hζ)
  have e : Yh q = (((Yh q).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h4 q (mem_ball_self hρ)])
  rw [e] at h5 h6
  refine ⟨(Yh q).re, ?_, h5, r₀, hr₀, hsub₀⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h6 ε hε] with ξ hξ
  obtain ⟨ζ, h7, h8, rfl⟩ := hξ
  have h9 : invFunOn Y O (Z ζ) = Inv a s ζ :=
    hF.bij.injOn (invFunOn_mem ⟨_, hJO h7, rfl⟩) (hJO h7) (invFunOn_eq (f := Y) ⟨_, hJO h7, rfl⟩)
  have h10 : a.toDrive.centered s (Inv a s ζ) = ζ := QuantumZipper.RS.fwdMap_fwdMapInv hW h0 s.coe_nonneg h7.2
  rw [h9, h10]; exact h8

end IGBlueprint.Lib.N11_4Rnh
