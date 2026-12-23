import IGBlueprint.Lib.N14_1FinTrcFwdEmb
import IGBlueprint.Lib.N60_4FinJor
import IGBlueprint.Lib.N11_3FinStp

/-!
# A chart of the inner side of a crosscut

`crosscut_chart`: `κ` is a crosscut of the half plane from the real point `y₁` to the real point `y₀`, which have opposite signs. There is an embedding `m` of the
closed half plane (`Cap m`) onto the inner side of `κ`, with the cut `m [-1, 1] = κ` and `m ∞ = 0`. The two real rays off the cut go to the two pieces of
the segment between `y₁` and `y₀`, on the two sides of `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)
open InteractingSLE.WangWu (jordanIn JordanSides)
open InteractingSLE.Foundations.ThetaCurve (isJordanCurve_arc_union IsArcFrom subset_jordanOut_of_not_isBounded)

local notation "I" => unitInterval

theorem open_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I) (hi : InjOn F I) : (Curve.ofFun F).openTrace = F '' Ioo 0 1 := by
  have hs := N11_3Fin.simple_ofFun hF hi
  obtain ⟨h0, h1⟩ := N11_3Fin.ends_ofFun hF
  have ht := N5_2.trace_ofFun hF
  ext z
  constructor
  · rintro ⟨t, ht', rfl⟩
    have hm : t ∈ I := ⟨ht'.1.le, ht'.2.le⟩
    obtain ⟨u, hu, e⟩ : (Curve.ofFun F).run t ∈ F '' I := ht ▸ ⟨t, hm, rfl⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, e⟩
    · rintro rfl
      exact ht'.1.ne' (hs hm ⟨le_rfl, zero_le_one⟩ (e.symm.trans h0.symm))
    · rintro rfl
      exact ht'.2.ne (hs hm ⟨zero_le_one, le_rfl⟩ (e.symm.trans h1.symm))
  · rintro ⟨u, hu, rfl⟩
    have hm : u ∈ I := ⟨hu.1.le, hu.2.le⟩
    obtain ⟨t, ht', e⟩ : F u ∈ (Curve.ofFun F).trace := ht ▸ ⟨u, hm, rfl⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht'.1 ?_, lt_of_le_of_ne ht'.2 ?_⟩, e⟩
    · rintro rfl
      exact hu.1.ne (hi ⟨le_rfl, zero_le_one⟩ hm (h0.symm.trans e))
    · rintro rfl
      exact hu.2.ne' (hi ⟨zero_le_one, le_rfl⟩ hm (h1.symm.trans e))

/-! ### A real Möbius map with three prescribed values -/

/-- The map `x ↦ t - 2 |t| / (x + s)`. For `s = sign t` it takes `∞` to `t`, `s` to `0` and `-s` to `∞`. -/
def mb (t s : ℝ) : SphereMap := N17_2Chart.aff (2 * |t|) t ∘ exchange ∘ N17_2Chart.aff 1 s

theorem mb_cht {t : ℝ} (ht : t ≠ 0) (s : ℝ) : Cht (mb t s) :=
  (N7_3Fin.Emb.aff (by positivity) t).cht.comp (N9_3Fin.cht_exchange.comp (N7_3Fin.Emb.aff one_pos s).cht)

theorem mb_pole (t s : ℝ) : mb t s pole = realPt t := by
  show N17_2Chart.aff (2 * |t|) t (exchange pole) = _
  rw [N17_2Ends.exchange_pole, N17_2Chart.aff_pt, mul_zero, zero_add]; rfl

theorem mb_real (t s : ℝ) {x : ℝ} (hx : x + s ≠ 0) : mb t s (realPt x) = realPt (t - 2 * |t| / (x + s)) := by
  show N17_2Chart.aff (2 * |t|) t (exchange (N17_2Chart.aff 1 s (pt x))) = _
  have h0 : ((1 : ℝ) : ℂ) * x + s ≠ 0 := by
    rw [Complex.ofReal_one, one_mul, ← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 hx
  rw [N17_2Chart.aff_pt, N6_3.exchange_pt h0, N17_2Chart.aff_pt]
  refine congrArg pt ?_
  have h1 : (x : ℂ) + s ≠ 0 := by rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.2 hx
  push_cast; rw [one_mul]; field_simp; ring

theorem mb_ne (t s : ℝ) : mb t s (realPt (-s)) = pole := by
  show N17_2Chart.aff (2 * |t|) t (exchange (N17_2Chart.aff 1 s (pt ((-s : ℝ) : ℂ)))) = _
  rw [N17_2Chart.aff_pt, show ((1 : ℝ) : ℂ) * ((-s : ℝ) : ℂ) + s = 0 by push_cast; ring, N17_2Ends.exchange_pt_zero]; rfl

/-- The values on the two sides of the cut. -/
theorem mb_sign {t s x : ℝ} (hs : (0 < t ∧ s = 1) ∨ (t < 0 ∧ s = -1)) :
    (|x| < 1 → t * (t - 2 * |t| / (x + s)) < 0) ∧ mb t s (realPt s) = pt 0 := by
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · have h3 : 0 < x + 1 := by linarith
      have h4 : t < 2 * |t| / (x + 1) := by rw [abs_of_pos h, lt_div_iff₀ h3]; nlinarith
      nlinarith
    · have h3 : x + -1 < 0 := by linarith
      have h4 : 2 * |t| / (x + -1) < t := by rw [abs_of_neg h, div_lt_iff_of_neg h3]; nlinarith
      nlinarith
  · rw [mb_real]
    · refine congrArg pt ?_
      rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [abs_of_pos h, show t - 2 * t / (1 + 1) = 0 by ring]; simp
      · rw [abs_of_neg h, show t - 2 * -t / (-1 + -1) = 0 by ring]; simp
    · rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num

theorem mb_sign' {t s x : ℝ} (hs : (0 < t ∧ s = 1) ∨ (t < 0 ∧ s = -1)) (hx : 1 ≤ |x|) (hx' : x ≠ -s) : 0 ≤ t * (t - 2 * |t| / (x + s)) := by
  have h0 : x + s ≠ 0 := fun h => hx' (by linarith)
  rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · refine mul_nonneg h.le ?_
    rw [abs_of_pos h, sub_nonneg]
    rcases le_abs.1 hx with h1 | h1
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · exact (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans h.le
  · refine mul_nonneg_of_nonpos_of_nonpos h.le ?_
    rw [abs_of_neg h, sub_nonpos]
    rcases le_abs.1 hx with h1 | h1
    · exact h.le.trans (div_nonneg (by linarith) (by linarith))
    · rw [le_div_iff_of_neg (lt_of_le_of_ne (by linarith) h0)]; nlinarith

/-- Every value on the other side is taken in the cut. -/
theorem mb_surj {t s r : ℝ} (hs : (0 < t ∧ s = 1) ∨ (t < 0 ∧ s = -1)) (hr : t * r < 0) : ∃ x : ℝ, |x| < 1 ∧ mb t s (realPt x) = realPt r := by
  have h0 : t - r ≠ 0 := fun h => by
    have : r = t := by linarith
    rw [this] at hr; nlinarith
  have ht : |t| ≠ 0 := abs_ne_zero.2 fun h => by rw [h, zero_mul] at hr; exact lt_irrefl _ hr
  have h1 : 2 * |t| / (t - r) - s + s ≠ 0 := by rw [sub_add_cancel]; exact div_ne_zero (mul_ne_zero two_ne_zero ht) h0
  refine ⟨2 * |t| / (t - r) - s, ?_, ?_⟩
  · rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · have hr' : r < 0 := by by_contra h2; nlinarith [not_lt.1 h2]
      have h3 : 0 < t - r := by linarith
      rw [abs_of_pos h, abs_lt]
      constructor
      · have : 0 < 2 * t / (t - r) := by positivity
        linarith
      · have : 2 * t / (t - r) < 2 := by rw [div_lt_iff₀ h3]; linarith
        linarith
    · have hr' : 0 < r := by by_contra h2; nlinarith [not_lt.1 h2]
      have h3 : t - r < 0 := by linarith
      rw [abs_of_neg h, abs_lt]
      constructor
      · have : -2 < 2 * -t / (t - r) := by rw [lt_div_iff_of_neg h3]; linarith
        linarith
      · have : 2 * -t / (t - r) < 0 := div_neg_of_pos_of_neg (by linarith) h3
        linarith
  · rw [mb_real _ _ h1, sub_add_cancel]
    refine congrArg realPt ?_
    field_simp; ring

/-! ### The chart -/

/-- A crosscut of the half plane with real ends of opposite signs. -/
structure Crs (κ : ℝ → ℂ) (y₁ y₀ : ℝ) : Prop where
  cont : ContinuousOn κ I
  inj : InjOn κ I
  zero : κ 0 = y₁
  one : κ 1 = y₀
  up : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (κ t).im
  opp : y₁ * y₀ < 0

theorem Crs.nonneg {κ : ℝ → ℂ} {y₁ y₀ : ℝ} (h : Crs κ y₁ y₀) {t : ℝ} (ht : t ∈ I) : 0 ≤ (κ t).im := by
  rcases ht.1.eq_or_lt with rfl | h1
  · rw [h.zero]; simp
  rcases ht.2.eq_or_lt with rfl | h2
  · rw [h.one]; simp
  · exact (h.up t ⟨h1, h2⟩).le

/-- **The chart of the inner side of a crosscut.** -/
theorem crosscut_chart {κ : ℝ → ℂ} {y₁ y₀ : ℝ} (h : Crs κ y₁ y₀) : ∃ (m : SphereMap) (s : ℝ), (s = 1 ∨ s = -1) ∧ Cap m ∧ m pole = pt 0 ∧
    m '' Ct = pt '' (κ '' I) ∧ m (realPt s) = realPt y₁ ∧ m (realPt (-s)) = realPt y₀ ∧ pole ∉ m '' closure half ∧
    ∀ x : ℝ, 1 ≤ |x| → ∃ y ∈ uIcc y₁ y₀, m (realPt x) = realPt y := by
  -- the segment
  set b : ℝ → ℂ := fun t => ((y₁ + t * (y₀ - y₁) : ℝ) : ℂ) with hb
  have hne : y₀ - y₁ ≠ 0 := fun e => by
    have : y₀ = y₁ := by linarith
    have h1 := h.opp; rw [this] at h1; nlinarith
  have hbc : Continuous b := by show Continuous fun t : ℝ => ((y₁ + t * (y₀ - y₁) : ℝ) : ℂ); fun_prop
  have hbi : InjOn b I := fun s _ t _ e => by
    have h1 : y₁ + s * (y₀ - y₁) = y₁ + t * (y₀ - y₁) := Complex.ofReal_injective e
    exact mul_right_cancel₀ hne (add_left_cancel h1)
  have hbm : ∀ t ∈ I, y₁ + t * (y₀ - y₁) ∈ uIcc y₁ y₀ := fun t ht => by
    rw [← segment_eq_uIcc]; exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by simp only [smul_eq_mul]; ring⟩
  -- the curves
  have ca : ContinuousOn (pt ∘ κ) I := OnePoint.continuous_coe.comp_continuousOn h.cont
  have ia : InjOn (pt ∘ κ) I := OnePoint.coe_injective.comp_injOn h.inj
  have cb : ContinuousOn (pt ∘ b) I := (OnePoint.continuous_coe.comp hbc).continuousOn
  have ib : InjOn (pt ∘ b) I := OnePoint.coe_injective.comp_injOn hbi
  set A := Curve.ofFun (pt ∘ κ) with hA
  set S := Curve.ofFun (pt ∘ b) with hS
  have tA : A.trace = (pt ∘ κ) '' I := N5_2.trace_ofFun ca
  have tS : S.trace = (pt ∘ b) '' I := N5_2.trace_ofFun cb
  have oA : A.openTrace = (pt ∘ κ) '' Ioo 0 1 := open_ofFun ca ia
  have oS : S.openTrace = (pt ∘ b) '' Ioo 0 1 := open_ofFun cb ib
  obtain ⟨sA, fA⟩ := N11_3Fin.ends_ofFun ca
  obtain ⟨sS, fS⟩ := N11_3Fin.ends_ofFun cb
  have b0 : b 0 = y₁ := by simp [hb]
  have b1 : b 1 = y₀ := by simp [hb]
  have npA : pole ∉ A.trace := by rw [tA]; rintro ⟨t, _, e⟩; exact OnePoint.coe_ne_infty _ e
  have npS : pole ∉ S.trace := by rw [tS]; rintro ⟨t, _, e⟩; exact OnePoint.coe_ne_infty _ e
  -- the inner side
  have hJ := isJordanCurve_arc_union (u := κ) (v := b) (a := y₁) (b := y₀) ⟨h.cont, h.inj, h.zero, h.one⟩ ⟨hbc.continuousOn, hbi, b0, b1⟩ (by
    rintro z ⟨⟨t, ht, rfl⟩, ⟨r, hr, e⟩⟩
    by_contra hn
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    have h1 := h.up t ⟨lt_of_le_of_ne ht.1 fun e => hn.1 (e ▸ h.zero), lt_of_le_of_ne ht.2 fun e => hn.2 (e ▸ h.one)⟩
    rw [← e] at h1; simp [hb] at h1)
  set J := κ '' Icc 0 1 ∪ b '' Icc 0 1 with hJd
  obtain ⟨j1, j2, j3, j4, -, -, -, j8, -⟩ := JordanSides hJ
  have hJu : ∀ z ∈ J, 0 ≤ z.im := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact h.nonneg ht
    · simp [hb]
  have hlow : {z : ℂ | z.im < 0} ⊆ InteractingSLE.WangWu.jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (convex_halfSpace_im_lt 0).isPreconnected (fun z hz hzJ => absurd (hJu z hzJ) (not_le.2 hz)) fun hbd => ?_
    obtain ⟨M, hM⟩ := hbd.subset_closedBall 0
    have := hM (show (⟨0, -(|M| + 1)⟩ : ℂ) ∈ {z : ℂ | z.im < 0} by show -(|M| + 1) < 0; have := abs_nonneg M; linarith)
    rw [mem_closedBall_zero_iff] at this
    have h2 := (Complex.abs_im_le_norm _).trans this
    rw [show (⟨0, -(|M| + 1)⟩ : ℂ).im = -(|M| + 1) from rfl, abs_neg, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self M]
  have hup : jordanIn J ⊆ H := fun z hz => by
    by_contra hn
    have hz0 : z.im ≤ 0 := not_lt.1 hn
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 j1 z hz
    have h2 : (z - ((ε / 2 : ℝ) : ℂ) * Complex.I) ∈ jordanIn J := h1 (by
      rw [mem_ball, dist_eq_norm, show z - ((ε / 2 : ℝ) : ℂ) * Complex.I - z = -(((ε / 2 : ℝ) : ℂ) * Complex.I) by ring, norm_neg, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    exact disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) h2 (hlow (by
      show (z - ((ε / 2 : ℝ) : ℂ) * Complex.I).im < 0
      simp; linarith))
  set U : Region := pt '' jordanIn J with hU
  have uJ : pt '' J = A.trace ∪ S.trace := by rw [hJd, image_union, tA, tS, image_comp, image_comp]
  have hUo : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ j1
  have hUcl : closure U ⊆ U ∪ (A.trace ∪ S.trace) := by
    have h1 : IsClosed (pt '' closure (jordanIn J)) :=
      ((Metric.isCompact_of_isClosed_isBounded isClosed_closure j3.closure).image OnePoint.continuous_coe).isClosed
    refine (closure_minimal (image_mono subset_closure) h1).trans ?_
    rw [← uJ, ← image_union, closure_eq_self_union_frontier, j8]
  have hpU : pole ∉ U := fun ⟨_, _, e⟩ => OnePoint.coe_ne_infty _ e
  have hUd : Disjoint U (A.trace ∪ S.trace) := by
    rw [← uJ]; exact (disjoint_image_iff OnePoint.coe_injective).2 (disjoint_left.2 fun z hz => hz.1)
  have hUf : frontier U ⊆ A.trace ∪ S.trace := fun z hz => by
    rw [hUo.frontier_eq] at hz
    exact (hUcl hz.1).resolve_left hz.2
  have hoo : Disjoint A.openTrace S.openTrace := by
    rw [oA, oS]
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨r, _, e⟩
    have h1 := h.up t ht
    rw [← OnePoint.coe_injective e] at h1; simp [hb] at h1
  obtain ⟨-, f, hf, hbk⟩ := N60_4Fin.jordan_strip (N11_3Fin.simple_ofFun ca ia) (N11_3Fin.simple_ofFun cb ib)
    (by rw [sA, sS]; show pt (κ 0) = pt (b 0); rw [h.zero, b0]) (by rw [fA, fS]; show pt (κ 1) = pt (b 1); rw [h.one, b1]) hoo npA npS
    ⟨hUo, j4.image _, j2.image _ OnePoint.continuous_coe.continuousOn⟩ hpU hUf hUd
  -- the side of the crosscut
  obtain ⟨j, bA, bS⟩ : ∃ j : Side, bank f j = A.openTrace ∧ bank f j.opp = S.openTrace := by
    rcases hbk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨.left, h1, h2⟩
    · exact ⟨.right, h2, h1⟩
  have hop : y₁ * y₀ < 0 := h.opp
  have hz : pt 0 ∈ S.openTrace := by
    rw [oS]
    refine ⟨-y₁ / (y₀ - y₁), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with h1 | h1
      · have h2 : 0 < y₁ := by nlinarith
        have h3 : y₀ < 0 := by nlinarith
        exact ⟨div_pos_of_neg_of_neg (by linarith) h1, by rw [div_lt_one_of_neg h1]; linarith⟩
      · have h2 : y₁ < 0 := by nlinarith
        have h3 : 0 < y₀ := by nlinarith
        exact ⟨div_pos (by linarith) h1, by rw [div_lt_one h1]; linarith⟩
    · refine congrArg pt ?_
      show ((y₁ + -y₁ / (y₀ - y₁) * (y₀ - y₁) : ℝ) : ℂ) = 0
      rw [div_mul_cancel₀ _ hne]; simp
  rw [← bS] at hz
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hft⟩ := hz
  have ht0 : t₀ ≠ 0 := by rintro rfl; have : 0 < j.opp.sign * 0 := ht₀; simp at this
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, ((0 < t₀ ∧ s = 1) ∨ (t₀ < 0 ∧ s = -1)) ∧ (s = 1 ∨ s = -1) := by
    rcases ht0.lt_or_gt with h1 | h1
    · exact ⟨-1, .inr ⟨h1, rfl⟩, .inr rfl⟩
    · exact ⟨1, .inl ⟨h1, rfl⟩, .inl rfl⟩
  have jr : ∀ r : ℝ, t₀ * r < 0 → r ∈ j.ray := fun r hr => by
    have h1 : 0 < j.opp.sign * t₀ := ht₀
    show 0 < j.sign * r
    cases j <;> simp only [Side.opp, Side.sign] at h1 ⊢ <;> nlinarith
  have jr' : ∀ r : ℝ, r ∈ j.ray → t₀ * r < 0 := fun r hr => by
    have h1 : 0 < j.opp.sign * t₀ := ht₀
    have h2 : 0 < j.sign * r := hr
    cases j <;> simp only [Side.opp, Side.sign] at h1 h2 <;> nlinarith
  have jo : ∀ r : ℝ, 0 < t₀ * r → r ∈ j.opp.ray := fun r hr => by
    have h1 : 0 < j.opp.sign * t₀ := ht₀
    show 0 < j.opp.sign * r
    cases j <;> simp only [Side.opp, Side.sign] at h1 ⊢ <;> nlinarith
  have hfc : Cht f := by
    refine ⟨hf.1.1.2, hf.2, fun p hp => ?_, fun z hz => ?_⟩
    · obtain ⟨z, hz, e⟩ := hf.1.1.1.2.2.1.mapsTo hp
      exact e ▸ ⟨z, hup hz, rfl⟩
    · refine (hf.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => hpU ?_).differentiableWithinAt
      exact e ▸ hf.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have fs : f (pt 0) = realPt y₁ := by rw [hf.1.2.1, sA]; show pt (κ 0) = _; rw [h.zero]; rfl
  have ff : f pole = realPt y₀ := by rw [hf.1.2.2, fA]; show pt (κ 1) = _; rw [h.one]; rfl
  have hss : s + s ≠ 0 := by rcases hs1 with rfl | rfl <;> norm_num
  have v1 : (f ∘ mb t₀ s) (realPt s) = realPt y₁ := by show f (mb t₀ s (realPt s)) = _; rw [(mb_sign (x := 0) hs).2, fs]
  have v0 : (f ∘ mb t₀ s) (realPt (-s)) = realPt y₀ := by show f (mb t₀ s (realPt (-s))) = _; rw [mb_ne, ff]
  have hin : ∀ x : ℝ, |x| < 1 → (f ∘ mb t₀ s) (realPt x) ∈ A.openTrace := fun x hx => by
    have h0 : x + s ≠ 0 := fun e => by
      have h2 : x = -s := by linarith
      rw [h2] at hx; rcases hs1 with rfl | rfl <;> norm_num at hx
    show f (mb t₀ s (realPt x)) ∈ _
    rw [mb_real _ _ h0, ← bA]
    exact ⟨_, ⟨_, jr _ ((mb_sign hs).1 hx), rfl⟩, rfl⟩
  have hout : ∀ x : ℝ, 1 ≤ |x| → ∃ y ∈ uIcc y₁ y₀, (f ∘ mb t₀ s) (realPt x) = realPt y := fun x hx => by
    by_cases hx' : x = -s
    · exact ⟨y₀, right_mem_uIcc, by rw [hx', v0]⟩
    have h0 : x + s ≠ 0 := fun e => hx' (by linarith)
    have h1 := mb_sign' hs hx hx'
    show ∃ y ∈ uIcc y₁ y₀, f (mb t₀ s (realPt x)) = realPt y
    rw [mb_real _ _ h0]
    rcases h1.eq_or_lt with h2 | h2
    · have h3 : t₀ - 2 * |t₀| / (x + s) = 0 := (mul_eq_zero.1 h2.symm).resolve_left ht0
      exact ⟨y₁, left_mem_uIcc, by rw [h3, ← fs]; exact congrArg (fun z : ℂ => f (pt z)) Complex.ofReal_zero⟩
    · have h3 : f (realPt (t₀ - 2 * |t₀| / (x + s))) ∈ S.openTrace := bS ▸ ⟨_, ⟨_, jo _ h2, rfl⟩, rfl⟩
      rw [oS] at h3
      obtain ⟨r, hr, e⟩ := h3
      exact ⟨_, hbm r ⟨hr.1.le, hr.2.le⟩, e.symm⟩
  have hAh : A.openTrace ⊆ half := by rw [oA]; rintro _ ⟨t, ht, rfl⟩; exact ⟨_, h.up t ht, rfl⟩
  refine ⟨f ∘ mb t₀ s, s, hs1, ⟨hfc.comp (mb_cht ht0 s), fun x hx => hAh (hin x hx), fun x hx => ?_, ?_⟩, ?_, ?_, v1, v0, ?_, hout⟩
  · obtain ⟨y, _, e⟩ := hout x hx
    rw [e]; exact real_not y
  · show f (mb t₀ s pole) ∉ half
    rw [mb_pole, hft]; exact real_not 0
  · show f (mb t₀ s pole) = _
    rw [mb_pole, hft]
  · rw [← image_comp, ← tA]
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rcases (abs_le.2 hx).lt_or_eq with h1 | h1
      · have := hin x h1
        rw [oA] at this; rw [tA]; exact image_mono Ioo_subset_Icc_self this
      · have h2 : x = s ∨ x = -s := by
          rcases hs1 with rfl | rfl <;> rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl <;> norm_num
        rw [tA]
        rcases h2 with rfl | rfl
        · rw [v1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, congrArg pt h.zero⟩
        · rw [v0]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, congrArg pt h.one⟩
    · intro hp
      rw [tA] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have hsI' : -s ∈ Icc (-1 : ℝ) 1 := by rcases hs1 with rfl | rfl <;> norm_num
      rcases ht.1.eq_or_lt with rfl | h1
      · exact ⟨_, ⟨s, hsI, rfl⟩, v1.trans (congrArg pt h.zero.symm)⟩
      rcases ht.2.eq_or_lt with rfl | h2
      · exact ⟨_, ⟨-s, hsI', rfl⟩, v0.trans (congrArg pt h.one.symm)⟩
      have h3 : (pt ∘ κ) t ∈ bank f j := by rw [bA, oA]; exact ⟨t, ⟨h1, h2⟩, rfl⟩
      obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h3
      obtain ⟨x, hx, e2⟩ := mb_surj hs (jr' r hr)
      exact ⟨_, ⟨x, ⟨(abs_lt.1 hx).1.le, (abs_lt.1 hx).2.le⟩, rfl⟩, by show f (mb t₀ s (realPt x)) = _; rw [e2, e]⟩
  · rintro ⟨p, hp, e⟩
    have h1 : f (mb t₀ s p) ∈ closure U := (N38_1Fin.frontier_strip hf).2.1 ▸ mem_image_of_mem f ((mb_cht ht0 s).maps hp)
    rw [show f (mb t₀ s p) = pole from e] at h1
    exact (hUcl h1).elim hpU fun h2 => h2.elim npA npS

end IGBlueprint.Lib.N14_1FinTrcFwd
