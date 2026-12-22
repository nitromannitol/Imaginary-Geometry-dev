import IGBlueprint.Lib.N27_3CapCover
import IGBlueprint.Lib.N27_4MushroomNest
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The countable long-cap coverage step of the launch in node 27.3: nests of
mushroom caps pushed through a real-analytic collar map witness that a listed
nest covers the arm in its own coordinates. -/

set_option autoImplicit false
noncomputable section
open Set Topology Complex Filter
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2

/-- A collar map on the upper half-plane, analytic and increasing across the
flat interval of radius `r`. -/
structure CollarMap (q : ℂ → ℂ) (r : ℝ) : Prop where
  diff : DifferentiableOn ℂ q (H ∪ Metric.ball 0 r)
  zero : q 0 = 0
  mapsH : MapsTo q H H
  inj : InjOn q (H ∪ Complex.ofReal '' Ioo (-r) r)
  mono : StrictMonoOn (fun t : ℝ => (q t).re) (Ioo (-r) r)
  real : ∀ t ∈ Ioo (-r) r, (q t).im = 0 ∧ ∃ d : ℝ, 0 < d ∧ deriv q t = (d : ℂ)

theorem isOpen_halfPlane : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem ofReal_mem_ball {t r : ℝ} (ht : t ∈ Ioo (-r) r) : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.2 ht

/-- Schwarz symmetry on a disc centred on the flat. -/
theorem collar_conj {q : ℂ → ℂ} {r t ε : ℝ} (hq : CollarMap q r) (hε : 0 < ε)
    (ht : |t| + ε ≤ r) : ∀ z ∈ Metric.ball (t : ℂ) ε, q (conj z) = conj (q z) := by
  have hBr : Metric.ball (t : ℂ) ε ⊆ Metric.ball (0 : ℂ) r := by
    refine Metric.ball_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hconj : ∀ z ∈ Metric.ball (t : ℂ) ε, conj z ∈ Metric.ball (t : ℂ) ε := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    rwa [← Complex.conj_ofReal t, Complex.dist_conj_conj]
  have hdq : DifferentiableOn ℂ q (Metric.ball (t : ℂ) ε) :=
    hq.diff.mono (hBr.trans subset_union_right)
  have hdg : DifferentiableOn ℂ (conj ∘ q ∘ conj) (Metric.ball (t : ℂ) ε) := by
    intro z hz
    have h := (hdq.differentiableAt (Metric.isOpen_ball.mem_nhds (hconj z hz))).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have he : EqOn q (conj ∘ q ∘ conj) (Metric.ball (t : ℂ) ε) := by
    refine (hdq.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hdg.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hε) ?_
    have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        fun s hs => fun h => hs (Complex.ofReal_injective h)
    refine htend.frequently (Eventually.frequently ?_)
    have hnear : ∀ᶠ s : ℝ in 𝓝 t, s ∈ Ioo (-r) r := by
      have h1 := abs_le.1 (show |t| ≤ r - ε by linarith)
      exact Ioo_mem_nhds (by linarith [h1.1]) (by linarith [h1.2])
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with s hs
    have h := (hq.real s hs).1
    change q s = conj (q (conj (s : ℂ)))
    rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.2 h]
  intro z hz
  have h := he hz
  change q z = conj (q (conj z)) at h
  rw [h, Complex.conj_conj]

/-- The image of the half-plane and a smaller flat is relatively open in the
closed half-plane. -/
theorem collar_image_relOpen {q : ℂ → ℂ} {r ρ : ℝ} (hq : CollarMap q r) (hρr : ρ ≤ r)
    {w : ℂ} (hw : w ∈ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ)) :
    ∃ ε > 0, Metric.ball w ε ∩ upperClosed ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := by
  obtain ⟨z, hz | ⟨t, ht, rfl⟩, rfl⟩ := hw
  · have ho : IsOpen (q '' H) :=
      QuantumZipper.CA.isOpen_image_of_injOn' isOpen_halfPlane (hq.diff.mono subset_union_left)
        (hq.inj.mono subset_union_left)
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 ho (q z) (mem_image_of_mem _ hz)
    exact ⟨ε, hε, fun x hx => image_mono subset_union_left (h hx.1)⟩
  have htr : t ∈ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hρr) hρr ht
  have htρ : |t| < ρ := abs_lt.2 ht
  set ε₀ : ℝ := ρ - |t| with hε₀
  have hε₀p : 0 < ε₀ := by linarith
  have hsum : |t| + ε₀ ≤ r := by linarith
  have hU : IsOpen (H ∪ Metric.ball (0 : ℂ) r) := isOpen_halfPlane.union Metric.isOpen_ball
  have han : AnalyticAt ℂ q (t : ℂ) :=
    hq.diff.analyticAt (hU.mem_nhds (Or.inr (ofReal_mem_ball htr)))
  obtain ⟨-, d, hd, hde⟩ := hq.real t htr
  have hmap := han.hasStrictDerivAt.map_nhds_eq (by rw [hde]; exact_mod_cast hd.ne')
  have hn : q '' Metric.ball (t : ℂ) ε₀ ∈ 𝓝 (q t) := by
    rw [← hmap]
    exact image_mem_map (Metric.ball_mem_nhds _ hε₀p)
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := h hx.1
  refine mem_image_of_mem _ ?_
  have hyn : ‖y - (t : ℂ)‖ < ε₀ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  rcases lt_trichotomy y.im 0 with hn | h0 | hp
  · exfalso
    have hcy : conj y ∈ H := by
      change 0 < (conj y).im
      rw [Complex.conj_im]
      linarith
    have h1 : 0 < (q (conj y)).im := hq.mapsH hcy
    rw [collar_conj hq hε₀p hsum y hy, Complex.conj_im] at h1
    have h2 : 0 ≤ (q y).im := hx.2
    linarith
  · right
    have hyre : y = ((y.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
    refine ⟨y.re, ?_, hyre.symm⟩
    have h1 : |y.re - t| < ε₀ := by
      refine lt_of_le_of_lt ?_ hyn
      have := Complex.abs_re_le_norm (y - (t : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at this
    obtain ⟨ha, hb⟩ := abs_lt.1 h1
    have h3 : -|t| ≤ t := neg_abs_le t
    have h4 : t ≤ |t| := le_abs_self t
    exact ⟨by linarith, by linarith⟩
  · exact Or.inl hp

/-- Mushroom caps pushed through the collar map give a nest around the image of
the compact arm, inside the image of a flat of any prescribed radius. -/
theorem exists_pushed_nest {q : ℂ → ℂ} {r ρ : ℝ} (hq : CollarMap q r) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) {K : Set ℂ} (hK : IsCompact K) (hKH : ∀ z ∈ K, z ∈ H ∨ z = 0) :
    ∃ N : Nest, N.valid ∧ q '' K ⊆ capRel N.inner ∧
      closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := by
  obtain ⟨m₁, m₂, m₃, hv₁, hv₂, hv₃, h12, h23, h3, hcov⟩ :=
    IGBlueprint.Lib.N27_4.MushroomSpec.exists_nested_mushroom_covering hK hKH hρ
  have hδ12 : (m₁.δ : ℝ) < m₂.δ := by exact_mod_cast h12.1
  have hδ23 : (m₂.δ : ℝ) < m₃.δ := by exact_mod_cast h23.1
  have hC₁ := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_valid hv₁
  have hC₂ := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_valid hv₂
  have hC₃ := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_valid hv₃
  have hsmall (C : Cap) (hr : C.r < ρ) (hl : -ρ < C.l) : C.flat ⊆ Ioo (-ρ) ρ :=
    fun x hx => ⟨lt_of_lt_of_le hl hx.1, lt_of_le_of_lt hx.2 hr⟩
  have hsm : Ioo (-ρ) ρ ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hρr) hρr
  have hcl (C : Cap) (hC : C.valid) (hf : C.flat ⊆ Ioo (-ρ) ρ) :
      closure (points C.inside) ⊆ H ∪ Complex.ofReal '' Ioo (-ρ) ρ :=
    (closure_points_subset hC).trans (union_subset_union_right _ (image_mono hf))
  have hU : IsOpen (H ∪ Metric.ball (0 : ℂ) r) := isOpen_halfPlane.union Metric.isOpen_ball
  have himg (C : Cap) (hC : C.valid) (hf : C.flat ⊆ Ioo (-ρ) ρ) :=
    image_cap_valid (C := C) hC hU hq.diff
      ((hcl C hC hf).trans (union_subset_union_right _ (by
        rintro _ ⟨t, ht, rfl⟩
        exact ofReal_mem_ball (hsm ht))))
      (hq.inj.mono ((hcl C hC hf).trans (union_subset_union_right _ (image_mono hsm))))
      hq.mapsH hq.zero (fun x hx => (hq.real x (hsm (hf hx))).1)
      (hq.mono.mono (hf.trans hsm)) (fun x hx => (hq.real x (hsm (hf hx))).2)
  have hf₁ : m₁.toCap.flat ⊆ Ioo (-ρ) ρ :=
    hsmall _ (show (m₁.δ : ℝ) < ρ by linarith) (show -ρ < -(m₁.δ : ℝ) by linarith)
  have hf₂ : m₂.toCap.flat ⊆ Ioo (-ρ) ρ :=
    hsmall _ (show (m₂.δ : ℝ) < ρ by linarith) (show -ρ < -(m₂.δ : ℝ) by linarith)
  have hf₃ : m₃.toCap.flat ⊆ Ioo (-ρ) ρ :=
    hsmall _ (show (m₃.δ : ℝ) < ρ by linarith) (show -ρ < -(m₃.δ : ℝ) by linarith)
  obtain ⟨ho₁, hD₁, -, -, hI₁, -⟩ := himg _ hC₁ hf₁
  obtain ⟨ho₂, hD₂, hF₂, hi₂, hI₂, hE₂⟩ := himg _ hC₂ hf₂
  obtain ⟨ho₃, hD₃, hF₃, hi₃, hI₃, hE₃⟩ := himg _ hC₃ hf₃
  have hlr (C D : Cap) (hC : C.valid) (hD : D.valid) (h : C.within D)
      (hfD : D.flat ⊆ Ioo (-ρ) ρ) (ho : IsOpen (q '' points C.inside))
      (ho' : IsOpen (q '' points D.inside)) :
      (imageCap D q ho').l < (imageCap C q ho).l ∧ (imageCap C q ho).r < (imageCap D q ho').r := by
    have h1 : C.l ≤ C.r := (hC.1.trans hC.2.1).le
    have h2 : D.l ≤ D.r := (hD.1.trans hD.2.1).le
    have hDl : D.l ∈ Ioo (-r) r := hsm (hfD ⟨le_rfl, h2⟩)
    have hDr : D.r ∈ Ioo (-r) r := hsm (hfD ⟨h2, le_rfl⟩)
    have hCl : C.l ∈ Ioo (-r) r :=
      ⟨hDl.1.trans h.1, lt_of_le_of_lt h1 (h.2.1.trans hDr.2)⟩
    have hCr : C.r ∈ Ioo (-r) r :=
      ⟨lt_of_lt_of_le (hDl.1.trans h.1) h1, h.2.1.trans hDr.2⟩
    exact ⟨hq.mono hDl hCl h.1, hq.mono hCr hDr h.2.1⟩
  have hw12 := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_within hv₁ hv₂ h12
  have hw23 := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_within hv₂ hv₃ h23
  refine ⟨⟨imageCap m₁.toCap q ho₁, imageCap m₂.toCap q ho₂, imageCap m₃.toCap q ho₃⟩,
    ⟨hD₁, hD₂, hD₃, ?_, ?_⟩, ?_, ?_⟩
  · have h := hlr _ _ hC₁ hC₂ hw12 hf₂ ho₁ ho₂
    exact mapped_cap_within hC₂ hw12 hF₂ hi₂ hI₁ hI₂ hE₂ h.1 h.2
  · have h := hlr _ _ hC₂ hC₃ hw23 hf₃ ho₂ ho₃
    exact mapped_cap_within hC₃ hw23 hF₃ hi₃ hI₂ hI₃ hE₃ h.1 h.2
  · rintro _ ⟨z, hz, rfl⟩
    rcases hKH z hz with hzH | rfl
    · exact Or.inl (mem_image_of_mem q (show z ∈ points m₁.toCap.inside from hcov ⟨hz, hzH⟩))
    · rw [hq.zero]
      exact Or.inr ⟨0, ⟨hD₁.1, hD₁.2.1⟩, rfl⟩
  · have hc : IsCompact (q '' closure (points m₃.toCap.inside)) :=
      (isCompact_closure_points hC₃).image_of_continuousOn
        (hq.diff.continuousOn.mono ((hcl _ hC₃ hf₃).trans (union_subset_union_right _ (by
          rintro _ ⟨t, ht, rfl⟩
          exact ofReal_mem_ball (hsm ht)))))
    refine (closure_minimal (show points (imageCap m₃.toCap q ho₃).inside ⊆ _ from
      image_mono subset_closure) hc.isClosed).trans (image_mono (hcl _ hC₃ hf₃))

/-- The countable long-cap coverage: one fixed countable list of nests serves
every compact arm and every collar map. -/
theorem long_cap_coverage {q : ℂ → ℂ} {r ρ : ℝ} (hq : CollarMap q r) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) {K : Set ℂ} (hK : IsCompact K) (hKH : ∀ z ∈ K, z ∈ H ∨ z = 0) :
    ∃ N ∈ listedNests, q '' K ⊆ capRel N.inner ∧
      closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := by
  obtain ⟨M, hM, hKM, hMS⟩ := exists_pushed_nest hq hρ hρr hK hKH
  set S : Set ℂ := q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) with hS
  have hrel : ∀ w ∈ S, ∃ ε > 0, Metric.ball w ε ∩ upperClosed ⊆ S :=
    fun w hw => collar_image_relOpen hq hρr hw
  choose! ε hε hball using hrel
  set O : Set ℂ := ⋃ w ∈ S, Metric.ball w (ε w) with hOdef
  have hO : IsOpen O := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hSO : S ⊆ O := fun w hw => mem_iUnion₂.2 ⟨w, hw, Metric.mem_ball_self (hε w hw)⟩
  have hOS : O ∩ upperClosed ⊆ S := by
    rintro x ⟨hx, hxu⟩
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    exact hball w hw ⟨hxw, hxu⟩
  have hqK : IsCompact (q '' K) := by
    refine hK.image_of_continuousOn (hq.diff.continuousOn.mono fun z hz => ?_)
    rcases hKH z hz with h | rfl
    · exact Or.inl h
    · exact Or.inr (Metric.mem_ball_self (lt_of_lt_of_le hρ hρr))
  obtain ⟨N, hN, h1, h2⟩ := exists_listed hM hqK hKM hO (hMS.trans hSO)
  exact ⟨N, hN, h1, h2.trans hOS⟩

end IGBlueprint.Lib.N27_3
