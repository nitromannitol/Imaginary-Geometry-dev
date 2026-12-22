import IGBlueprint.Lib.N28_2CircleCorner
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N28_2Defs

/-! Node 28.2, `height_of_base`: a chart of the plane for one simple loop of the ray. The loop is
the image of the unit circle, the points cut off are the image of the open disk, and the secant
argument of a traversal of the loop is read in the chart, up to one constant whole turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N28_2.Corner

open InteractingSLE.WangWu IGBlueprint.Lib.N28_2

/-! ### The parameter of the circle -/

/-- The angle of the time `s` of the loop `[u,t]`. -/
def tm (u t s : ℝ) : ℝ := fullTurn * ((s - u) / (t - u))

section
variable {u t : ℝ}

theorem tm_left : tm u t u = 0 := by simp [tm]

theorem tm_right (h : u < t) : tm u t t = fullTurn := by
  rw [tm, div_self (sub_pos.2 h).ne', mul_one]

theorem tm_lt (h : u < t) {a b : ℝ} (hab : a < b) : tm u t a < tm u t b := by
  have h1 : 0 < t - u := sub_pos.2 h
  have h2 : (a - u) / (t - u) < (b - u) / (t - u) := by
    rw [div_lt_div_iff_of_pos_right h1]; linarith
  exact mul_lt_mul_of_pos_left h2 fullTurn_pos

theorem continuous_tm : Continuous (tm u t) := by
  unfold tm; fun_prop

theorem tm_mem (h : u < t) {s : ℝ} (hs : s ∈ Icc u t) : tm u t s ∈ Icc 0 fullTurn := by
  have hm' : StrictMono (tm u t) := fun a b hab => tm_lt h hab
  have hm := hm'.monotone
  constructor
  · rw [← tm_left (u := u) (t := t)]; exact hm hs.1
  · rw [← tm_right h]; exact hm hs.2

theorem tm_inv (h : u < t) (ω : ℝ) : tm u t (u + (t - u) / fullTurn * ω) = ω := by
  have h1 : t - u ≠ 0 := (sub_pos.2 h).ne'
  have h2 := fullTurn_pos.ne'
  unfold tm
  field_simp
  ring

theorem cis_full : cis fullTurn = 1 := by
  have h1 := N27_3.cis_fullTurn 1
  rwa [Int.cast_one, mul_one] at h1

/-- The points of the circle of two times agree only at the two ends. -/
theorem tm_inj (h : u < t) {a b : ℝ} (ha : a ∈ Icc u t) (hb : b ∈ Icc u t) (hab : a < b)
    (he : cis (tm u t a) = cis (tm u t b)) : a = u ∧ b = t := by
  by_contra hne
  have h1 : tm u t b - tm u t a < fullTurn := by
    by_cases h2 : a = u
    · have h3 : b < t := lt_of_le_of_ne hb.2 fun h3 => hne ⟨h2, h3⟩
      have h4 := tm_lt h h3
      rw [tm_right h] at h4
      rw [h2, tm_left]; linarith
    · have h4 := tm_lt h (lt_of_le_of_ne ha.1 (Ne.symm h2))
      rw [tm_left] at h4
      linarith [(tm_mem h hb).2]
  have h5 := tm_lt h hab
  have h6 := cis_inj he (by rw [abs_of_pos (by linarith)]; exact h1)
  linarith

theorem tm_surj (h : u < t) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∃ s ∈ Icc u t, cis (tm u t s) = z := by
  have hn : ‖z‖ = 1 := by simpa using hz
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hT := fullTurn_pos
  have hc : cis z.arg = z := by
    have h1 := (N6_4.argOf_arg hz0).2
    rw [hn, Complex.ofReal_one, one_mul] at h1
    exact h1.symm
  obtain ⟨ω, hω, hωz⟩ : ∃ ω ∈ Icc 0 fullTurn, cis ω = z := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    have hπ := Real.pi_pos
    have hTπ : fullTurn = 2 * π := rfl
    by_cases h0 : 0 ≤ z.arg
    · exact ⟨z.arg, ⟨h0, by linarith⟩, hc⟩
    · refine ⟨z.arg + fullTurn, ⟨by linarith, by linarith [not_le.1 h0]⟩, ?_⟩
      rw [N27_3.cis_add, cis_full, mul_one, hc]
  have h1 : 0 < t - u := sub_pos.2 h
  refine ⟨u + (t - u) / fullTurn * ω, ⟨?_, ?_⟩, by rw [tm_inv h, hωz]⟩
  · have := mul_nonneg (div_pos h1 hT).le hω.1
    linarith
  · have h2 : (t - u) / fullTurn * ω ≤ (t - u) / fullTurn * fullTurn :=
      mul_le_mul_of_nonneg_left hω.2 (div_pos h1 hT).le
    rw [div_mul_cancel₀ _ hT.ne'] at h2
    linarith

/-! ### The loop as a curve on the circle -/

theorem loop_param {η : ℝ → ℂ} (h : u < t) (hη : ContinuousOn η (Icc u t)) (hl : η u = η t)
    (hi : InjOn η (Ico u t)) :
    ∃ γ : ℂ → ℂ, ContinuousOn γ (sphere 0 1) ∧ InjOn γ (sphere 0 1) ∧
      ∀ s ∈ Icc u t, γ (cis (tm u t s)) = η s := by
  set E : ℝ → ℂ := fun s => cis (tm u t s) with hE
  have hEc : Continuous E := continuous_cis.comp continuous_tm
  have hEs : ∀ s, E s ∈ sphere (0 : ℂ) 1 := fun s => by simp [hE, norm_cis]
  have key : ∀ a ∈ Icc u t, ∀ b ∈ Icc u t, E a = E b → η a = η b := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h1 | h1 | h1
    · obtain ⟨rfl, rfl⟩ := tm_inj h ha hb h1 hab; exact hl
    · rw [h1]
    · obtain ⟨rfl, rfl⟩ := tm_inj h hb ha h1 hab.symm; exact hl.symm
  set γ : ℂ → ℂ := fun z => η (Function.invFunOn E (Icc u t) z) with hγ
  have hγE : ∀ s ∈ Icc u t, γ (E s) = η s := by
    intro s hs
    have h1 : ∃ a ∈ Icc u t, E a = E s := ⟨s, hs, rfl⟩
    exact key _ (Function.invFunOn_mem h1) _ hs (Function.invFunOn_eq h1)
  refine ⟨γ, ?_, ?_, hγE⟩
  · let e : Icc u t → sphere (0 : ℂ) 1 := fun s => ⟨E s, hEs s⟩
    have hec : Continuous e := (hEc.comp continuous_subtype_val).subtype_mk _
    have hes : Function.Surjective e := by
      rintro ⟨z, hz⟩
      obtain ⟨s, hs, hsz⟩ := tm_surj h hz
      exact ⟨⟨s, hs⟩, Subtype.ext hsz⟩
    have hq : IsQuotientMap e := hec.isClosedMap.isQuotientMap hec hes
    rw [continuousOn_iff_continuous_restrict, hq.continuous_iff]
    exact (continuousOn_iff_continuous_restrict.1 hη).congr fun s => (hγE s s.2).symm
  · intro z hz w hw hzw
    obtain ⟨a, ha, rfl⟩ := tm_surj h hz
    obtain ⟨b, hb, rfl⟩ := tm_surj h hw
    rw [hγE a ha, hγE b hb] at hzw
    have hut : cis (tm u t t) = cis (tm u t u) := by rw [tm_right h, tm_left, cis_full, cis_zero']
    -- both times may be taken in `[u,t)`
    have hred : ∀ s ∈ Icc u t, ∃ s' ∈ Ico u t, cis (tm u t s') = cis (tm u t s) ∧ η s' = η s := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · exact ⟨u, ⟨le_rfl, h⟩, by rw [h1, hut], by rw [h1, hl]⟩
      · exact ⟨s, ⟨hs.1, h1⟩, rfl, rfl⟩
    obtain ⟨a', ha', h1, h2⟩ := hred a ha
    obtain ⟨b', hb', h3, h4⟩ := hred b hb
    rw [← h1, ← h3, hi ha' hb' (by rw [h2, h4, hzw])]

/-- The chart of the loop. The sign is the direction in which the loop is run. -/
theorem exists_loop_chart {η : ℝ → ℂ} (h : u < t) (hη : ContinuousOn η (Icc u t))
    (hl : η u = η t) (hi : InjOn η (Ico u t)) :
    ∃ (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ PairLift univ G T ∧
      (∀ s ∈ Icc u t, G (cis (σ * tm u t s)) = η s) ∧
      G '' ball 0 1 = jordanIn (η '' Icc u t) := by
  obtain ⟨γ, hγc, hγi, hγ⟩ := loop_param h hη hl hi
  obtain ⟨G, hG, hGb⟩ := N30_1Arc.exists_homeo_param hγc hγi
  have himg : γ '' sphere 0 1 = η '' Icc u t := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨s, hs, rfl⟩ := tm_surj h hw
      exact ⟨s, hs, (hγ s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, by simp [norm_cis], hγ s hs⟩
  rw [himg] at hGb
  have hGη : ∀ s ∈ Icc u t, G (cis (tm u t s)) = η s := fun s hs => by
    rw [hG _ (by simp [norm_cis]), hγ s hs]
  rcases N27_3.exists_pairLift_or_conj G with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact ⟨G, T, 1, Or.inl rfl, hT, fun s hs => by rw [one_mul, hGη s hs], hGb⟩
  · refine ⟨cj (G.trans Complex.conjCLE.toHomeomorph), _, -1, Or.inr rfl, pairLift_cj hT, ?_, ?_⟩
    · intro s hs
      rw [cj_apply, conj_cis, neg_mul, one_mul, neg_neg, ← hGη s hs]
      exact Complex.conj_conj _
    · rw [← hGb]
      have hv : ∀ z, cj (G.trans Complex.conjCLE.toHomeomorph) z = G ((starRingEnd ℂ) z) :=
        fun z => by rw [cj_apply]; exact Complex.conj_conj _
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(starRingEnd ℂ) w, by simpa using hw, (hv w).symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(starRingEnd ℂ) w, by simpa using hw, by rw [hv, Complex.conj_conj]⟩

end

/-! ### Points cut off by the loop -/

theorem mem_jordanIn_of_trace {e : PlaneRay} {u t : ℝ} (hc : e.closes u t) {z : ℂ}
    (hz : z ∈ e.trace t) (hn : z ∉ e.η '' Icc u t) : z ∈ jordanIn (e.η '' Icc u t) := by
  refine ⟨hn, ?_⟩
  by_contra hb
  have h1 := N27_5.mem_unboundedComp_of_unbounded hb
  rw [← hc.2.2.2.2.2] at h1
  exact N21_3.unboundedComp_subset _ h1 ⟨z, hz, rfl⟩

theorem past_mem_jordanIn {e : PlaneRay} {c u t : ℝ} (hb : Before e c u t) {v : ℝ}
    (hv : v ∈ Ioo c u) : e.η v ∈ jordanIn (e.η '' Icc u t) := by
  obtain ⟨-, hc, hi⟩ := hb
  refine mem_jordanIn_of_trace hc (Or.inr ⟨v, (hv.2.trans hc.1).le, rfl⟩) ?_
  have hvm : v ∈ Ico c t := ⟨hv.1.le, hv.2.trans hc.1⟩
  have hu : u ∈ Ico c t := ⟨(hv.1.trans hv.2).le, hc.1⟩
  rintro ⟨s, hs, hsv⟩
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · rw [h1, ← hc.2.1] at hsv
    exact hv.2.ne (hi hu hvm hsv).symm
  · have := hi ⟨hu.1.trans hs.1, h1⟩ hvm hsv
    linarith [hv.2, hs.1]

theorem zero_mem_jordanIn {e : PlaneRay} {u t : ℝ} (hc : e.closes u t) :
    0 ∈ jordanIn (e.η '' Icc u t) :=
  mem_jordanIn_of_trace hc (Or.inl rfl) hc.2.2.2.1

/-! ### A whole turn near the diagonal is one constant -/

theorem diag_const {u t : ℝ} (h : u < t) {f : ℝ × ℝ → ℝ}
    (hf : ∀ x ∈ Icc u t, ∃ d > 0,
      ContinuousOn f (secantDomain (Icc (max u (x - d)) (min t (x + d)))) ∧
      ∀ r ∈ secantDomain (Icc (max u (x - d)) (min t (x + d))), ∃ n : ℤ, f r = fullTurn * n) :
    ∃ c : ℤ, ∀ x ∈ Icc u t, ∀ᶠ r in 𝓝 (x, x), r.1 ∈ Icc u t → r.2 ∈ Icc u t → r.1 < r.2 →
      f r = fullTurn * c := by
  set Near : ℝ → ℤ → Prop := fun x c => ∀ᶠ r in 𝓝 (x, x), r.1 ∈ Icc u t → r.2 ∈ Icc u t →
    r.1 < r.2 → f r = fullTurn * c with hNear
  have huniq : ∀ x ∈ Icc u t, ∀ c c' : ℤ, Near x c → Near x c' → c = c' := by
    intro x hx c c' h1 h2
    obtain ⟨r, ⟨r1, r2, r3⟩, h3, h4⟩ :=
      ((N27_3.frequently_pair h hx).and_eventually (h1.and h2)).exists
    have h5 := (h3 r1 r2 r3).symm.trans (h4 r1 r2 r3)
    exact_mod_cast mul_left_cancel₀ fullTurn_pos.ne' h5
  have hloc : ∀ z ∈ Icc u t, ∀ᶠ z' in 𝓝[Icc u t] z, ∃ c : ℤ, Near z c ∧ Near z' c := by
    intro z hz
    obtain ⟨d, hd, hc, hn⟩ := hf z hz
    set D := secantDomain (Icc (max u (z - d)) (min t (z + d))) with hD
    have hmem : ∀ z', |z' - z| < d → ∀ᶠ r in 𝓝 (z', z'),
        r.1 ∈ Icc u t → r.2 ∈ Icc u t → r.1 < r.2 → r ∈ D := by
      intro z' hz'
      rw [abs_lt] at hz'
      have h1 : ∀ᶠ v in 𝓝 z', v ∈ Ioo (z - d) (z + d) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [(h1.prod_nhds h1)] with r hr hr1 hr2 h12
      exact ⟨⟨max_le hr1.1 hr.1.1.le, le_min hr1.2 hr.1.2.le⟩,
        ⟨max_le hr2.1 hr.2.1.le, le_min hr2.2 hr.2.2.le⟩, h12⟩
    obtain ⟨r₀, ⟨r1, r2, r3⟩, h4⟩ := ((N27_3.frequently_pair h hz).and_eventually
      (hmem z (by simpa using hd))).exists
    have hr₀ : r₀ ∈ D := h4 r1 r2 r3
    obtain ⟨c, hc₀⟩ := hn r₀ hr₀
    have hall : ∀ r ∈ D, f r = fullTurn * c := fun r hr => by
      rw [← hc₀]
      exact turn_const (N27_3.convex_secantDomain_Icc _ _).isPreconnected hc hn hr hr₀
    have hNr : ∀ z', |z' - z| < d → Near z' c := fun z' hz' => by
      filter_upwards [hmem z' hz'] with r hr h1 h2 h3
      exact hall r (hr h1 h2 h3)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hd)] with z' hz'
    rw [mem_ball, Real.dist_eq] at hz'
    exact ⟨c, hNr z (by simpa using hd), hNr z' hz'⟩
  have hP : ∀ x ∈ Icc u t, ∃ c : ℤ, Near u c ∧ Near x c := fun x hx =>
    isPreconnected_Icc.induction₂ (fun z z' => ∃ c : ℤ, Near z c ∧ Near z' c) hloc
      (fun _ y _ _ hy _ h1 h2 => by
        obtain ⟨c, h3, h4⟩ := h1
        obtain ⟨c', h5, h6⟩ := h2
        exact ⟨c, h3, by rw [huniq y hy c c' h4 h5]; exact h6⟩)
      (fun _ _ _ _ h1 => by obtain ⟨c, h2, h3⟩ := h1; exact ⟨c, h3, h2⟩) ⟨le_rfl, h.le⟩ hx
  obtain ⟨c, hc, -⟩ := hP u ⟨le_rfl, h.le⟩
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨c', h1, h2⟩ := hP x hx
  rw [huniq u ⟨le_rfl, h.le⟩ c c' hc h1]
  exact h2

/-! ### The secants of the loop in the chart -/

theorem argOf_arc {σ a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : a < b) (h1 : b - a < fullTurn) :
    ArgOf (σ * ((a + b) / 2 + π / 2)) (cis (σ * b) - cis (σ * a)) := by
  have hne : cis a ≠ cis b := fun h =>
    h0.ne (cis_inj h (by rw [abs_of_pos (sub_pos.2 h0)]; exact h1))
  have h2 := chord_argOf (norm_cis a).le hne
  rw [chord_cis (sub_pos.2 h0) h1] at h2
  rcases hσ with rfl | rfl
  · simpa only [one_mul] using h2
  · have h3 := argOf_conj h2
    rw [map_sub, conj_cis, conj_cis] at h3
    simpa only [neg_mul, one_mul] using h3

theorem argOf_image {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T) {σ a b : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h0 : a < b) (h1 : b - a < fullTurn) :
    ArgOf (σ * ((a + b) / 2 + π / 2) + T (cis (σ * a)) (cis (σ * b)))
      (G (cis (σ * b)) - G (cis (σ * a))) := by
  have h2 := argOf_arc hσ h0 h1
  have hne : cis (σ * a) ≠ cis (σ * b) := fun h => h2.1 (sub_eq_zero.2 h.symm)
  have h3 := N27_2.arg_mul h2 (hT.2 _ (mem_univ _) _ (mem_univ _) hne).1
  rwa [mul_div_cancel₀ _ (sub_ne_zero.2 hne.symm)] at h3

/-- The secant argument of a traversal of the loop, read in the chart. -/
theorem diag_passage {A : Passage} {η : ℝ → ℂ} (hpos : A.pos = η) (hA : ∀ s, A.localArc s)
    {u t : ℝ} (h : u < t) {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : PairLift univ G T) (hG : ∀ s ∈ Icc u t, G (cis (σ * tm u t s)) = η s) :
    ∃ c : ℤ, ∀ x ∈ Icc u t, ∀ᶠ r in 𝓝 (x, x), r.1 ∈ Icc u t → r.2 ∈ Icc u t → r.1 < r.2 →
      A.arg r.1 r.2 - (σ * ((tm u t r.1 + tm u t r.2) / 2 + π / 2) +
        T (cis (σ * tm u t r.1)) (cis (σ * tm u t r.2))) = fullTurn * c := by
  refine diag_const h (f := fun r => A.arg r.1 r.2 - (σ * ((tm u t r.1 + tm u t r.2) / 2 + π / 2) +
        T (cis (σ * tm u t r.1)) (cis (σ * tm u t r.2)))) fun x hx => ?_
  obtain ⟨d, hd, -, -, -, hl⟩ := hA x
  have hut : 0 < t - u := sub_pos.2 h
  set d' := min d ((t - u) / 3) with hd'
  have h0 : 0 < d' := lt_min hd (by linarith)
  set J := Icc (max u (x - d')) (min t (x + d')) with hJ
  have hJ1 : J ⊆ Icc (x - d) (x + d) :=
    Icc_subset_Icc (le_trans (by linarith [min_le_left d ((t - u) / 3)]) (le_max_right _ _))
      (le_trans (min_le_right _ _) (by linarith [min_le_left d ((t - u) / 3)]))
  have hJ2 : J ⊆ Icc u t := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsec : secantDomain J ⊆ secantDomain (Icc (x - d) (x + d)) := fun r hr =>
    ⟨hJ1 hr.1, hJ1 hr.2.1, hr.2.2⟩
  have hlt : ∀ r ∈ secantDomain J, tm u t r.2 - tm u t r.1 < fullTurn := by
    intro r hr
    have h1 : x - d' ≤ r.1 := (le_max_right _ _).trans hr.1.1
    have h2 : r.2 ≤ x + d' := hr.2.1.2.trans (min_le_right _ _)
    have h3 := min_le_right d ((t - u) / 3)
    have h4 : tm u t r.2 - tm u t r.1 = fullTurn * ((r.2 - r.1) / (t - u)) := by
      unfold tm; ring
    have h5 : (r.2 - r.1) / (t - u) < 1 := by rw [div_lt_one hut]; linarith
    rw [h4]
    exact mul_lt_of_lt_one_right fullTurn_pos h5
  have hE : Continuous fun s => cis (σ * tm u t s) :=
    continuous_cis.comp (continuous_const.mul continuous_tm)
  have hne : ∀ r ∈ secantDomain J, cis (σ * tm u t r.1) ≠ cis (σ * tm u t r.2) := fun r hr he =>
    (argOf_arc hσ (tm_lt h hr.2.2) (hlt r hr)).1 (sub_eq_zero.2 he.symm)
  refine ⟨d', h0, ?_, fun r hr => ?_⟩
  · refine (hl.1.mono hsec).sub (ContinuousOn.add ?_ ?_)
    · have := continuous_tm (u := u) (t := t)
      exact Continuous.continuousOn (by fun_prop)
    · exact hT.1.comp (f := fun r : ℝ × ℝ => (cis (σ * tm u t r.1), cis (σ * tm u t r.2)))
        ((hE.comp continuous_fst).prodMk (hE.comp continuous_snd)).continuousOn
        fun r hr => ⟨mem_univ _, mem_univ _, hne r hr⟩
  · have h1 := hl.2 r (hsec hr)
    have h2 := argOf_image hT hσ (tm_lt h hr.2.2) (hlt r hr)
    rw [hG _ (hJ2 hr.1), hG _ (hJ2 hr.2.1), ← hpos] at h2
    obtain ⟨n, hn⟩ := N27_3.argOf_sub h1 h2
    exact ⟨n, by show A.arg r.1 r.2 - _ = _; rw [hn, mul_comm]⟩

/-- A continuous logarithm of the loop turns once about a point of the disk. -/
theorem winding {η v : ℝ → ℂ} {u t : ℝ} (h : u < t) {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hT : PairLift univ G T)
    (hG : ∀ s ∈ Icc u t, G (cis (σ * tm u t s)) = η s) (h0 : (0 : ℂ) ∈ G '' ball 0 1)
    (hv : ContinuousOn v (Icc u t)) (he : ∀ s ∈ Icc u t, Complex.exp (v s) = η s) :
    (v t).im - (v u).im = σ * fullTurn := by
  obtain ⟨z, hz, hGz⟩ := h0
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hne : ∀ ω, z ≠ cis ω := fun ω hω => by
    rw [hω, norm_cis] at hz1; exact lt_irrefl _ hz1
  have hu : u ∈ Icc u t := ⟨le_rfl, h.le⟩
  have ht : t ∈ Icc u t := ⟨h.le, le_rfl⟩
  have hc := turn_const (S := Icc u t) isPreconnected_Icc
    (f := fun s => (v s).im - turn T z (σ * tm u t s)) ?_ ?_ ht hu
  · have h1 : turn T z (σ * tm u t t) = turn T z (σ * tm u t u) + σ * fullTurn := by
      rw [tm_right h, tm_left, mul_zero]
      rcases hσ with rfl | rfl
      · have := turn_add_turn (M := T) z 0
        rw [zero_add] at this
        rw [one_mul, this]
      · have := turn_add_turn (M := T) z (-fullTurn)
        rw [neg_add_cancel] at this
        rw [this]; ring
    linarith
  · refine (Complex.continuous_im.comp_continuousOn hv).sub ?_
    refine (turn_continuousOn hT).comp (f := fun s => (z, σ * tm u t s)) ?_
      fun s _ => ⟨hz1.le, hne _⟩
    exact (continuous_const.prodMk (continuous_const.mul continuous_tm)).continuousOn
  · intro s hs
    have h1 := turn_argOf (ω := σ * tm u t s) hT hz1.le (hne _)
    rw [hG s hs, hGz, sub_zero] at h1
    have h2 : ArgOf (v s).im (η s) := by
      rw [← he s hs]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    obtain ⟨n, hn⟩ := N27_3.argOf_sub h2 h1
    exact ⟨n, by show (v s).im - _ = _; rw [hn, mul_comm]⟩

end IGBlueprint.Lib.N28_2.Corner
