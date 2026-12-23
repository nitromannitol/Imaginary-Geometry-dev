import IGBlueprint.Lib.N53_1FinPas
import InteractingSLE.Spec.Sec6.Aux31Outer

/-!
# Node 53.1: near a point of a wall each side of the wall is connected

`near_down`, `near_up`: in each neighbourhood of a point of a proper line there is a connected part of one side which contains this side
near the point. The line in the diamond and a half circle form a Jordan curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {f : ℝ → ℂ}

/-- One side of a line, when the other side is outside the curve of the line and a half circle. -/
theorem near_side (hf : ProperLine f) {S S' : Set ℂ} (hS : IsPreconnected S) (hc : S ∪ S' = (range f)ᶜ)
    {β : ℝ → ℂ} (hβ : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1)) (h0 : β 0 = -1) (h1 : β 1 = 1) (hn : ∀ t, ‖β t‖ = 1)
    (hO : pk '' S' ⊆ jordanOut (lineArc f '' Icc 0 1 ∪ β '' Icc 0 1)) (y : ℝ) {O : Set ℂ} (hOo : O ∈ 𝓝 (f y)) :
    ∃ N ∈ 𝓝 (f y), ∃ C ⊆ O ∩ S, IsPreconnected C ∧ N ∩ S ⊆ C := by
  set Γ := lineArc f '' Icc 0 1 ∪ β '' Icc 0 1 with hΓ
  have hβD : ∀ {t}, β t ∉ Diam := fun {t} h => by
    have := Diam_subset_ball h
    rw [mem_ball_zero_iff, hn] at this; exact lt_irrefl _ this
  have hJ : LQGMetric.JordanMap.IsJordanCurve Γ := by
    refine InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union (u := lineArc f) (v := β) (a := -1) (b := 1) ⟨lineArc_continuousOn hf, lineArc_injOn hf, lineArc_zero, lineArc_one⟩
      ⟨hβ, hβi, h0, h1⟩ ?_
    rintro w ⟨⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩
    rcases Icc_cases hs with rfl | rfl | h
    · exact .inl lineArc_zero
    · exact .inr lineArc_one
    · exact absurd (he ▸ lineArc_mem h) hβD
  have hoff : ∀ {z}, z ∈ S → pk z ∉ Γ := by
    rintro z hz (⟨s, hs, e⟩ | ⟨s, hs, e⟩)
    · have h2 := mem_Ioo_of_Diam hs (e ▸ pk_mem z)
      rw [lineArc_mid h2] at e
      exact (hc ▸ Or.inl hz : z ∈ (range f)ᶜ) ⟨_, pk_injective e⟩
    · exact hβD (e ▸ pk_mem z)
  have hyΓ : pk (f y) ∈ Γ := .inl ⟨Real.sigmoid y, ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩, N48_4Fin.arc_sig f y⟩
  have hdj := InteractingSLE.WangWu.disjoint_jordanIn_jordanOut Γ
  -- the side is inside
  have hcl : pk (f y) ∈ closure (jordanIn Γ) := frontier_subset_closure ((InteractingSLE.WangWu.frontier_jordanIn hJ).ge hyΓ)
  have hside : ∀ {w}, w ∈ jordanIn Γ → w ∈ Diam → ∃ z ∈ S, pk z = w := by
    intro w hw hD
    obtain ⟨z, rfl⟩ : w ∈ range pk := range_pk ▸ hD
    have hz : z ∈ S ∪ S' := by
      rw [hc]; rintro ⟨t, rfl⟩
      exact hw.1 (.inl ⟨Real.sigmoid t, ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩, N48_4Fin.arc_sig f t⟩)
    exact ⟨z, hz.resolve_right fun h => Set.disjoint_left.1 hdj hw (hO ⟨z, h, rfl⟩), rfl⟩
  have hin : pk '' S ⊆ jordanIn Γ := by
    obtain ⟨w, hwD, hw⟩ := mem_closure_iff.1 hcl _ isOpen_Diam (pk_mem _)
    obtain ⟨z, hz, rfl⟩ := hside hw hwD
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ (hS.image _ continuous_pk.continuousOn) (Set.disjoint_left.2 ?_)
      ⟨pk z, ⟨z, hz, rfl⟩, hw⟩
    rintro _ ⟨x, hx, rfl⟩; exact hoff hx
  -- local connectivity of the inside
  obtain ⟨p, hp⟩ : (jordanIn Γ).Nonempty := closure_nonempty_iff.1 ⟨_, hcl⟩
  have hcomp : connectedComponentIn Γᶜ p = jordanIn Γ :=
    (InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ isPreconnected_connectedComponentIn
      (Set.disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx) ⟨p, mem_connectedComponentIn hp.1, hp⟩).antisymm
      ((InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn hp fun x hx => hx.1)
  have hloc := InteractingSLE.Sec6.isLocConnWithin_of_jordan hJ (p := p) hp.1 hp.2 (z := pk (f y)) (hcomp ▸ hcl)
  rw [hcomp] at hloc
  have hO' : unpk ⁻¹' O ∩ Diam ∈ 𝓝 (pk (f y)) := inter_mem
    ((continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds (pk_mem _))).preimage_mem_nhds (by rwa [unpk_pk])) (isOpen_Diam.mem_nhds (pk_mem _))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO'
  obtain ⟨A, hA, hAc, hAn⟩ := hloc ε hε
  obtain ⟨N, hN, hNA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hAn
  refine ⟨pk ⁻¹' N, continuous_pk.continuousAt.preimage_mem_nhds hN, unpk '' A, ?_, hAc.image _ (continuousOn_unpk.mono fun w hw => (hb (hA hw).2).2), ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h2, h3⟩ := hb (hA hw).2
    obtain ⟨z, hz, rfl⟩ := hside (hA hw).1 h3
    have h2 : unpk (pk z) ∈ O := h2
    rw [unpk_pk] at h2 ⊢; exact ⟨h2, hz⟩
  · rintro z ⟨hz, hzS⟩
    exact ⟨pk z, hNA ⟨hz, hin ⟨z, hzS, rfl⟩⟩, unpk_pk z⟩

/-- A side which contains the far part of one half of the vertical axis is outside a curve which misses the axis there. -/
theorem out_of {Γ T : Set ℂ} (hT : IsPreconnected T) (hTΓ : Disjoint T Γ) {ε : ℝ} (hε : |ε| = 1) {y : ℝ}
    (hyT : ∀ s ∈ Ico y 1, ((ε * s : ℝ) : ℂ) * Complex.I ∈ T) (hy : y < 1) (hfar : ∀ s : ℝ, 1 ≤ s → ((ε * s : ℝ) : ℂ) * Complex.I ∉ Γ) :
    T ⊆ jordanOut Γ := by
  set R : Set ℂ := (fun s : ℝ => ((ε * s : ℝ) : ℂ) * Complex.I) '' Ici y with hR
  have hRc : IsPreconnected R := isPreconnected_Ici.image _
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
  have hc : IsPreconnected (T ∪ R) := hT.union _ (hyT y ⟨le_rfl, hy⟩) ⟨y, mem_Ici.2 le_rfl, rfl⟩ hRc
  have hb : ¬ IsBounded (T ∪ R) := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset subset_union_right)
    have h := hC _ ⟨max y (|C| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul] at h
    linarith [le_max_right y (|C| + 1), le_abs_self (max y (|C| + 1)), le_abs_self C]
  refine subset_union_left.trans (InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected hc hb (hTΓ.union_left ?_))
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ hJs
  rcases lt_or_ge s 1 with h' | h'
  · exact Set.disjoint_left.1 hTΓ (hyT s ⟨hs, h'⟩) hJs
  · exact hfar s h' hJs

theorem side_off {T : Set ℂ} (hT : ∀ t, f t ∉ T) {β : ℝ → ℂ} (hn : ∀ t, ‖β t‖ = 1) :
    Disjoint (pk '' T) (lineArc f '' Icc 0 1 ∪ β '' Icc 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ (⟨s, hs, e⟩ | ⟨s, hs, e⟩)
  · have h2 := mem_Ioo_of_Diam hs (e ▸ pk_mem z)
    rw [lineArc_mid h2] at e
    exact hT _ (pk_injective e ▸ hz)
  · have := Diam_subset_ball (e ▸ pk_mem z : β s ∈ Diam)
    rw [mem_ball_zero_iff, hn] at this; exact lt_irrefl _ this

theorem arc_far {s ε : ℝ} (hε : |ε| = 1) (hs : 1 ≤ s) : ((ε * s : ℝ) : ℂ) * Complex.I ∉ lineArc f '' Icc 0 1 := by
  have hD : ((ε * s : ℝ) : ℂ) * Complex.I ∉ Diam := I_mul_notMem_Diam (by rw [abs_mul, hε, one_mul]; exact hs.trans (le_abs_self s))
  rintro ⟨t, ht, e⟩
  rcases Icc_cases ht with rfl | rfl | h
  · rw [lineArc_zero] at e; have := congrArg Complex.re e; simp at this
  · rw [lineArc_one] at e; have := congrArg Complex.re e; simp at this
  · exact hD (e ▸ lineArc_mem h)

theorem arc_inj {σ : ℝ} (hσ : |σ| = 1) : InjOn (fun t : ℝ => Complex.exp ((π * (1 + σ * t) : ℝ) * Complex.I)) (Icc 0 1) := by
  intro s hs t ht h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_re, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at h1
  have h2 : σ * (s - t) = 2 * n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have h3 : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have h4 : |(2 * n : ℝ)| ≤ 1 := by rw [← h2, abs_mul, hσ, one_mul]; exact h3
  have h5 : n = 0 := by
    by_contra h0
    have h6 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [abs_mul, abs_two] at h4; linarith
  rw [h5] at h2
  have h7 : σ ≠ 0 := fun h => by rw [h] at hσ; simp at hσ
  have := (mul_eq_zero.1 (h2.trans (by simp))).resolve_left h7
  linarith

/-- **Below the line.** -/
theorem near_down (hf : ProperLine f) (y : ℝ) {O : Set ℂ} (hO : O ∈ 𝓝 (f y)) :
    ∃ N ∈ 𝓝 (f y), ∃ C ⊆ O ∩ downSet f, IsPreconnected C ∧ N ∩ downSet f ⊆ C := by
  obtain ⟨y₁, hy₁, hy₁S⟩ := exists_top hf
  refine near_side hf hf.sides'.2.2.2.2.2.1 (by rw [union_comm]; exact hf.sides'.2.2.2.1) (β := botArc) continuous_botArc.continuousOn ?_
    botArc_zero botArc_one norm_botArc ?_ y hO
  · have := arc_inj (σ := 1) (by simp)
    have e : botArc = fun t : ℝ => Complex.exp ((π * (1 + 1 * t) : ℝ) * Complex.I) := funext fun t => by unfold botArc; congr 3; ring
    rw [e]; exact this
  · refine out_of (hf.sides'.2.2.2.2.1.image _ continuous_pk.continuousOn) (side_off (fun t => (range_notMem_sides hf t).1) norm_botArc)
      (ε := 1) (by simp) (fun s hs => by rw [one_mul]; exact hy₁S s hs) hy₁.2 fun s hs => ?_
    rintro (h | ⟨t, ht, e⟩)
    · exact arc_far (by simp) hs h
    · have h1 := botArc_im ht
      rw [e] at h1; simp at h1; linarith

/-- **Above the line.** -/
theorem near_up (hf : ProperLine f) (y : ℝ) {O : Set ℂ} (hO : O ∈ 𝓝 (f y)) :
    ∃ N ∈ 𝓝 (f y), ∃ C ⊆ O ∩ upSet f, IsPreconnected C ∧ N ∩ upSet f ⊆ C := by
  obtain ⟨y₁, hy₁, hy₁S⟩ := exists_bot hf
  refine near_side hf hf.sides'.2.2.2.2.1 hf.sides'.2.2.2.1 (β := topArc) continuous_topArc.continuousOn ?_
    topArc_zero topArc_one norm_topArc ?_ y hO
  · have := arc_inj (σ := -1) (by simp)
    have e : topArc = fun t : ℝ => Complex.exp ((π * (1 + -1 * t) : ℝ) * Complex.I) := funext fun t => by unfold topArc; congr 3; ring
    rw [e]; exact this
  · refine out_of (hf.sides'.2.2.2.2.2.1.image _ continuous_pk.continuousOn) (side_off (fun t => (range_notMem_sides hf t).2) norm_topArc)
      (ε := -1) (by simp) (fun s hs => by rw [neg_one_mul]; exact hy₁S s hs) hy₁.2 fun s hs => ?_
    rintro (h | ⟨t, ht, e⟩)
    · exact arc_far (by simp) hs h
    · have h1 := topArc_im ht
      rw [e] at h1; simp at h1; linarith

end IGBlueprint.Lib.N53_1Fin
