import IGBlueprint.Lib.N79_1RulHldDuo

/-!
# Step 1b of 79.1, `HoldStep`: the last disk

After their last common point the two new lines and the piece of the right edge between their ends form a Jordan curve. Its inside is a
component of the strip off the lines and lies between the old lines (`Duo.last`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N29_1 N29_5Fin

variable {f g : ℝ → ℂ} {e e' s₀ s₀' H M Y Y' : ℝ}

/-- Common points of two ordered lines come in the same order. -/
theorem line_lt {F K : ℝ → ℂ} (hF : ProperLine F) (hK : ProperLine K) (h : Below F K) {s t u v : ℝ} (h1 : F s = K u)
    (h2 : F t = K v) (hst : s < t) : u < v := by
  obtain ⟨a, ha, rfl⟩ := N29_5Fin.exists_lt s
  obtain ⟨b, hb, rfl⟩ := N29_5Fin.exists_lt t
  obtain ⟨c, hc, rfl⟩ := N29_5Fin.exists_lt u
  obtain ⟨d, hd, rfl⟩ := N29_5Fin.exists_lt v
  refine lt_strictMono hc hd (contact_lt hF hK h ⟨ha.1.le, ha.2.le⟩ ⟨hc.1.le, hc.2.le⟩ ⟨hb.1.le, hb.2.le⟩ ⟨hd.1.le, hd.2.le⟩ ?_ ?_
    ((lt_strictMono.lt_iff_lt ha hb).1 hst))
  · rw [lineArc_mid ha, lineArc_mid hc, h1]
  · rw [lineArc_mid hb, lineArc_mid hd, h2]

theorem closed_range {F : ℝ → ℂ} (hF : ProperLine F) : IsClosed (range F) := by
  rw [← isOpen_compl_iff, ← hF.sides.2.2.2.1]; exact hF.sides.1.union hF.sides.2.1

/-- An unbounded connected set off the curve has no point inside. -/
theorem not_inside {J S : Set ℂ} (hS : IsPreconnected S) (hu : ∀ R : ℝ, ∃ z ∈ S, R < |z.re|) (hd : ∀ z ∈ S, z ∉ J) {z : ℂ}
    (hz : z ∈ S) : z ∉ jordanIn J := by
  have h1 : ¬ IsBounded S := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    obtain ⟨w, hw, hw'⟩ := hu C
    have := (Complex.abs_re_le_norm w).trans (hC w hw)
    linarith
  exact fun h => Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) h
    (InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected hS h1 (Set.disjoint_left.2 hd) hz)

/-- What is needed of one of the two lines: before time `T` it is left of the edge, then it is a horizontal ray. -/
structure Side1 (F : ℝ → ℂ) (T M y : ℝ) : Prop where
  proper : ProperLine F
  re : ∀ t < T, (F t).re < M
  right : ∀ t, T ≤ t → F t = ((M + (t - T) : ℝ) : ℂ) + (y : ℂ) * Complex.I

theorem Side1.re_right {F : ℝ → ℂ} {T M y : ℝ} (h : Side1 F T M y) {t : ℝ} (ht : T ≤ t) : (F t).re = M + (t - T) := by
  rw [h.right t ht]; simp

theorem Side1.im_right {F : ℝ → ℂ} {T M y : ℝ} (h : Side1 F T M y) {t : ℝ} (ht : T ≤ t) : (F t).im = y := by
  rw [h.right t ht]; simp

theorem Side1.edge {F : ℝ → ℂ} {T M y : ℝ} (h : Side1 F T M y) {t : ℝ} (ht : (F t).re = M) : t = T := by
  rcases lt_or_ge t T with h1 | h1
  · exact absurd ht (h.re t h1).ne
  · have := h.re_right h1; linarith

theorem side_dev (D : Dev f e s₀ H) (hM : 0 < M) (h1 : s₀ ≤ 1) (hre : ∀ t < 1, (f t).re < M)
    (hr : ∀ t, 1 ≤ t → f t = ((M + (t - 1) : ℝ) : ℂ) + (Y : ℂ) * Complex.I) : Side1 (dev f s₀ H) (2 - s₀) M Y := by
  refine ⟨D.dev_proper, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total t 1 with h | h
    · exact (dev_re h).trans_lt hM
    · rw [dev_right D.re0 h]; exact hre _ (by linarith)
  · rw [dev_right D.re0 (by linarith), hr _ (by linarith)]; congr 3; ring

/-- The inside of a curve lies between the vertical lines which bound the curve. -/
theorem inside_strip {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) (h : ∀ z ∈ J, z.re ∈ Icc 0 M) {z : ℂ}
    (hz : z ∈ jordanIn J) : z.re ∈ Ioo 0 M := by
  have a : ∀ w ∈ jordanIn J, w.re ∈ Icc 0 M := by
    intro w hw
    constructor
    · by_contra hc
      refine not_inside (S := {z : ℂ | z.re < 0}) (convex_halfSpace_re_lt 0).isPreconnected (fun R => ⟨((-(|R| + 1) : ℝ) : ℂ), ?_, ?_⟩)
        (fun u hu hu' => absurd (h u hu').1 (not_le.2 hu)) (not_le.1 hc) hw
      · show (((-(|R| + 1) : ℝ) : ℂ)).re < 0
        rw [Complex.ofReal_re]; linarith [abs_nonneg R]
      · rw [Complex.ofReal_re, abs_neg, abs_of_pos (by positivity)]; linarith [le_abs_self R]
    · by_contra hc
      refine not_inside (S := {z : ℂ | M < z.re}) (convex_halfSpace_re_gt M).isPreconnected
        (fun R => ⟨((|R| + |M| + 1 : ℝ) : ℂ), ?_, ?_⟩) (fun u hu hu' => absurd (h u hu').2 (not_le.2 hu)) (not_le.1 hc) hw
      · show M < (((|R| + |M| + 1 : ℝ) : ℂ)).re
        rw [Complex.ofReal_re]; linarith [abs_nonneg R, le_abs_self M]
      · rw [Complex.ofReal_re, abs_of_pos (by positivity)]; linarith [le_abs_self R, abs_nonneg M]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (InteractingSLE.WangWu.isOpen_jordanIn hJ) z hz
  have mem : ∀ x : ℝ, |x| < ε → z + (x : ℂ) ∈ jordanIn J := fun x hx => hb (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]; exact hx)
  have h1 := (a _ (mem (-(ε / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith))).1
  have h2 := (a _ (mem (ε / 2) (by rw [abs_of_pos] <;> linarith))).2
  simp at h1 h2
  constructor <;> linarith

/-- **The last disk between two ordered lines with a common point.** -/
theorem last_disk {F K : ℝ → ℂ} {T T' a b : ℝ} (hF : Side1 F T M Y) (hK : Side1 K T' M Y') (hb : Below F K) (hY : Y < Y')
    (hpF : ∀ t, a ≤ t → 0 ≤ (F t).re) (hpK : ∀ t, b ≤ t → 0 ≤ (K t).re) (hab : F a = K b) :
    ∃ J : Set ℂ, LQGMetric.JordanMap.IsJordanCurve J ∧ jordanIn J ⊆ {z | z.re ∈ Ioo 0 M} ∧ jordanIn J ⊆ Gap F K ∧
      J ⊆ range F ∪ range K ∪ {z | z.re = M} ∧ (∃ x ∈ J, x ∈ range F ∧ x ∈ range K ∧ x.re < M) ∧ ∃ m ∈ J, m.re = M := by
  have pF := hF.proper
  have pK := hK.proper
  -- contacts are before the edge
  have before : ∀ t, F t ∈ range K → t < T := by
    rintro t ⟨u, hu⟩
    by_contra h
    have h1 := hF.re_right (not_lt.1 h)
    have h2 := hF.im_right (not_lt.1 h)
    rcases lt_or_ge u T' with h3 | h3
    · have := hK.re u h3; rw [hu] at this; linarith [not_lt.1 h]
    · have := hK.im_right h3; rw [hu] at this; linarith
  set S : Set ℝ := {t | F t ∈ range K} with hS
  have hSc : IsClosed S := (closed_range pK).preimage pF.cont
  have hSb : BddAbove S := ⟨T, fun t ht => (before t ht).le⟩
  have haS : a ∈ S := ⟨b, hab.symm⟩
  obtain ⟨τ, hτ⟩ : sSup S ∈ S := hSc.csSup_mem ⟨a, haS⟩ hSb
  set σ := sSup S with hσ
  have haσ : a ≤ σ := le_csSup hSb haS
  have hbτ : b ≤ τ := by
    rcases haσ.eq_or_lt with h | h
    · rw [← h, hab] at hτ; exact (pK.inj hτ).ge
    · exact (line_lt pF pK hb hab hτ.symm h).le
  have hσT : σ < T := before σ ⟨τ, hτ⟩
  have lastF : ∀ t, F t ∈ range K → t ≤ σ := fun t ht => le_csSup hSb ht
  have hτT : τ < T' := by
    by_contra h
    have := hK.re_right (not_lt.1 h)
    rw [hτ] at this
    linarith [hF.re σ hσT, not_lt.1 h]
  -- the second arc
  set k : ℝ → ℂ := fun t => if t ≤ T' then K t else (M : ℂ) + ((Y' - (t - T') : ℝ) : ℂ) * Complex.I with hk
  have hKT : K T' = (M : ℂ) + (Y' : ℂ) * Complex.I := by rw [hK.right T' le_rfl]; simp
  have hFT : F T = (M : ℂ) + (Y : ℂ) * Complex.I := by rw [hF.right T le_rfl]; simp
  have k1 : ∀ t ≤ T', k t = K t := fun t ht => by simp only [hk, if_pos ht]
  have k2 : ∀ t, T' < t → k t = (M : ℂ) + ((Y' - (t - T') : ℝ) : ℂ) * Complex.I := fun t ht => by
    simp only [hk, if_neg (not_le.2 ht)]
  have k2re : ∀ t, T' < t → (k t).re = M := fun t ht => by rw [k2 t ht]; simp
  have k2im : ∀ t, T' < t → (k t).im = Y' - (t - T') := fun t ht => by rw [k2 t ht]; simp
  have hkc : Continuous k := Continuous.if_le pK.cont (by fun_prop) continuous_id continuous_const (by
    rintro x rfl; rw [hKT]; simp)
  have hki : Function.Injective k := by
    have key : ∀ s t, s < t → k s ≠ k t := by
      intro s t hst he
      rcases le_or_gt t T' with h | h
      · rw [k1 t h, k1 s (hst.le.trans h)] at he; exact hst.ne (pK.inj he)
      rcases le_or_gt s T' with h' | h'
      · rcases h'.lt_or_eq with h'' | h''
        · have := k2re t h; rw [← he, k1 s h'] at this; exact (hK.re s h'').ne this
        · have := k2im t h; rw [← he, k1 s h', h'', hKT] at this; simp at this; linarith
      · have a1 := k2im t h; rw [← he, k2im s h'] at a1; linarith
    intro s t he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key s t h he
    · exact key t s h he.symm
  set T₂ := T' + (Y' - Y) with hT₂
  have hT₂' : T' < T₂ := by linarith
  have A1 := isArcFrom_sub hσT pF.cont.continuousOn pF.inj.injOn
  have A2 := isArcFrom_sub (hτT.trans hT₂') hkc.continuousOn hki.injOn
  have e1 : k τ = F σ := by rw [k1 τ hτT.le, hτ]
  have e2 : k T₂ = F T := by rw [k2 T₂ hT₂', hFT]; congr 3; rw [hT₂]; ring
  rw [e1, e2] at A2
  have hJ := isJordanCurve_arc_union A1 A2 (by
    rw [sub_image hσT.le, sub_image (hτT.trans hT₂').le]
    rintro w ⟨⟨t, ht, rfl⟩, ⟨u, hu, he⟩⟩
    rcases le_or_gt u T' with h | h
    · rw [k1 u h] at he
      left; rw [le_antisymm (lastF t ⟨u, he⟩) ht.1]
    · have := k2re u h
      rw [he] at this
      right; rw [hF.edge this]; rfl)
  rw [sub_image hσT.le, sub_image (hτT.trans hT₂').le] at hJ
  set J := F '' Icc σ T ∪ k '' Icc τ T₂ with hJdef
  have cases : ∀ p ∈ J, (∃ t ∈ Icc σ T, F t = p) ∨ (∃ u ∈ Icc τ T', K u = p) ∨ p.re = M := by
    rintro p (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact Or.inl ⟨t, ht, rfl⟩
    rcases le_or_gt u T' with h | h
    · exact Or.inr (Or.inl ⟨u, ⟨hu.1, h⟩, (k1 u h).symm⟩)
    · exact Or.inr (Or.inr (k2re u h))
  have hJre : ∀ z ∈ J, z.re ∈ Icc 0 M := by
    intro z hz
    have hM : 0 ≤ M := by have := hpF T (haσ.trans hσT.le); rwa [hF.re_right le_rfl, sub_self, add_zero] at this
    rcases cases z hz with ⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩ | h
    · refine ⟨hpF t (haσ.trans ht.1), ?_⟩
      rcases ht.2.lt_or_eq with h | h
      · exact (hF.re t h).le
      · rw [h, hF.re_right le_rfl]; linarith
    · refine ⟨hpK u (hbτ.trans hu.1), ?_⟩
      rcases hu.2.lt_or_eq with h | h
      · exact (hK.re u h).le
      · rw [h, hK.re_right le_rfl]; linarith
    · rw [h]; exact ⟨hM, le_rfl⟩
  have hin : ∀ z ∈ jordanIn J, z.re ∈ Ioo 0 M := fun z hz => inside_strip hJ hJre hz
  have offF : ∀ t, F t ∉ jordanIn J := by
    intro t ht
    rcases lt_or_ge t σ with h | h
    · refine not_inside (S := F '' Iio σ) (isPreconnected_Iio.image _ pF.cont.continuousOn) (fun R => ?_) ?_ ⟨t, h, rfl⟩ ht
      · obtain ⟨u, hu1, hu2⟩ := ((pF.lo.eventually (eventually_lt_atBot (-|R|))).and (eventually_lt_atBot σ)).exists
        refine ⟨F u, ⟨u, hu2, rfl⟩, ?_⟩
        have hu1 : (F u).re < -|R| := hu1
        rw [abs_of_neg (by linarith [abs_nonneg R])]; linarith [le_abs_self R]
      · rintro _ ⟨s, hs, rfl⟩ hsJ
        have hs : s < σ := hs
        rcases cases _ hsJ with ⟨t', ht', he⟩ | ⟨u, hu, he⟩ | he
        · have := pF.inj he; linarith [ht'.1]
        · exact absurd hu.1 (not_le.2 (line_lt pF pK hb he.symm hτ.symm hs))
        · exact (hF.re s (hs.trans hσT)).ne he
    · rcases le_or_gt t T with h' | h'
      · exact ht.1 (Or.inl ⟨t, ⟨h, h'⟩, rfl⟩)
      · have := (hin _ ht).2; rw [hF.re_right h'.le] at this; linarith
  have offK : ∀ t, K t ∉ jordanIn J := by
    intro t ht
    rcases lt_or_ge t τ with h | h
    · refine not_inside (S := K '' Iio τ) (isPreconnected_Iio.image _ pK.cont.continuousOn) (fun R => ?_) ?_ ⟨t, h, rfl⟩ ht
      · obtain ⟨u, hu1, hu2⟩ := ((pK.lo.eventually (eventually_lt_atBot (-|R|))).and (eventually_lt_atBot τ)).exists
        refine ⟨K u, ⟨u, hu2, rfl⟩, ?_⟩
        have hu1 : (K u).re < -|R| := hu1
        rw [abs_of_neg (by linarith [abs_nonneg R])]; linarith [le_abs_self R]
      · rintro _ ⟨s, hs, rfl⟩ hsJ
        have hs : s < τ := hs
        rcases cases _ hsJ with ⟨t', ht', he⟩ | ⟨u, hu, he⟩ | he
        · rcases ht'.1.eq_or_lt with h1 | h1
          · rw [← h1] at he; have := pK.inj (hτ.trans he); linarith
          · have := line_lt pF pK hb hτ.symm he h1; linarith
        · have := pK.inj he; linarith [hu.1]
        · exact (hK.re s (hs.trans hτT)).ne he
    · rcases le_or_gt t T' with h' | h'
      · exact ht.1 (Or.inr ⟨t, ⟨h, h'.trans hT₂'.le⟩, k1 t h'⟩)
      · have := (hin _ ht).2; rw [hK.re_right h'.le] at this; linarith
  -- a point of the edge between the ends
  set m : ℂ := (M : ℂ) + (((Y + Y') / 2 : ℝ) : ℂ) * Complex.I with hm
  have hmre : m.re = M := by simp [hm]
  have hmim : m.im = (Y + Y') / 2 := by simp [hm]
  have hmJ : m ∈ J := by
    refine Or.inr ⟨T' + (Y' - Y) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [k2 _ (by linarith), hm]; congr 3; ring
  have hmG : m ∈ Gap F K := by
    constructor
    · refine pF.mem_upSet_of_ray ?_
      rintro t ht ⟨u, hu⟩
      have h1 : (F u).re = M := by rw [hu]; simp [hmre]
      have h2 := hF.edge h1
      rw [h2, hFT] at hu
      have := congrArg Complex.im hu
      simp [hmim] at this
      linarith
    · refine pK.mem_downSet_of_ray ?_
      rintro t ht ⟨u, hu⟩
      have h1 : (K u).re = M := by rw [hu]; simp [hmre]
      have h2 := hK.edge h1
      rw [h2, hKT] at hu
      have := congrArg Complex.im hu
      simp [hmim] at this
      linarith
  have sF := pF.sides
  have sK := pK.sides
  obtain ⟨w, hw1, hw2⟩ := _root_.mem_closure_iff.1 (InteractingSLE.WangWu.mem_closure_jordanIn hJ hmJ) _ (sF.1.inter sK.2.1) hmG
  have hconn := InteractingSLE.WangWu.isPreconnected_jordanIn hJ
  have g1 : jordanIn J ⊆ upSet F := hconn.subset_left_of_subset_union sF.1 sF.2.1 sF.2.2.1
    (fun z hz => sF.2.2.2.1 ▸ fun ⟨t, ht⟩ => offF t (ht ▸ hz)) ⟨w, hw2, hw1.1⟩
  have g2 : jordanIn J ⊆ downSet K := hconn.subset_right_of_subset_union sK.1 sK.2.1 sK.2.2.1
    (fun z hz => sK.2.2.2.1 ▸ fun ⟨t, ht⟩ => offK t (ht ▸ hz)) ⟨w, hw2, hw1.2⟩
  refine ⟨J, hJ, hin, fun z hz => ⟨g1 hz, g2 hz⟩, fun z hz => ?_, ⟨F σ, Or.inl ⟨σ, ⟨le_rfl, hσT.le⟩, rfl⟩, ⟨σ, rfl⟩, ⟨τ, hτ⟩, hF.re σ hσT⟩,
    m, hmJ, hmre⟩
  rcases cases z hz with ⟨t, -, rfl⟩ | ⟨u, -, rfl⟩ | h
  · exact Or.inl (Or.inl ⟨t, rfl⟩)
  · exact Or.inl (Or.inr ⟨u, rfl⟩)
  · exact Or.inr h

end IGBlueprint.Lib.N79_1RulHld
