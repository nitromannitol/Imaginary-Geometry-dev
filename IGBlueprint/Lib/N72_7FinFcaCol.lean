import IGBlueprint.Lib.N30_1OneEndedBanks
import IGBlueprint.Lib.N30_1Disk

/-!
# Node 72.7, `CarryStep`: one side of an arc at the line

`collar`: inside a Jordan curve, close to a connected compact part of it, there is a connected set with this part in its closure. `side_piece`: the same for an arc in the
half-plane which ends on the line, together with an interval of the line on one side of the end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn JordanSides)

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib

/-- **A collar inside a Jordan curve.** -/
theorem collar {J K O : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) (hK : IsCompact K) (hKc : IsPreconnected K) (hKJ : K ⊆ J)
    (hO : IsOpen O) (hKO : K ⊆ O) : ∃ L, IsPreconnected L ∧ L ⊆ jordanIn J ∩ O ∧ K ⊆ closure L := by
  obtain ⟨h, h1, h2⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
  set K' := h.symm '' K with hK'
  have hs : ∀ z ∈ K', ‖z‖ = 1 := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨z, hz, e⟩ := h1.symm ▸ hKJ hk
    rw [← e, h.symm_apply_apply]; exact mem_sphere_zero_iff_norm.1 hz
  have hhK : ∀ z ∈ K', h z ∈ K := by rintro _ ⟨k, hk, rfl⟩; rwa [h.apply_symm_apply]
  let m : ℝ × ℂ → ℂ := fun q => h ((q.1 : ℂ) * q.2)
  have hm : Continuous m := h.continuous.comp (by fun_prop)
  obtain ⟨u, v, hu, -, hu1, hv1, huv⟩ := generalized_tube_lemma (s := {(1 : ℝ)}) isCompact_singleton (t := K') (hK.image h.symm.continuous)
    (hO.preimage hm) (by
      rintro ⟨r, z⟩ ⟨hr, hz⟩
      obtain rfl : r = 1 := hr
      show h (((1 : ℝ) : ℂ) * z) ∈ O
      rw [Complex.ofReal_one, one_mul]; exact hKO (hhK z hz))
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 1 (hu1 rfl)
  set a := max 0 (1 - ε) with ha
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 := max_lt one_pos (by linarith)
  have hmem : ∀ r ∈ Ioo a 1, r ∈ u := fun r hr => hεu (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have := (le_max_right 0 (1 - ε)).trans_lt hr.1
    constructor <;> linarith [hr.2])
  refine ⟨m '' (Ioo a 1 ×ˢ K'), (isPreconnected_Ioo.prod (hKc.image _ h.symm.continuous.continuousOn)).image _ hm.continuousOn, ?_, fun k hk => ?_⟩
  · rintro _ ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
    refine ⟨?_, huv ⟨hmem r hr, hv1 hz⟩⟩
    rw [← h2]
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, hs z hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0.trans hr.1.le)]
    exact hr.2
  · have h3 : Tendsto (fun r : ℝ => m (r, h.symm k)) (𝓝[<] 1) (𝓝 k) := by
      have h4 : ContinuousAt (fun r : ℝ => m (r, h.symm k)) 1 := (hm.comp (by fun_prop)).continuousAt
      have h5 := h4.tendsto
      have e : m (1, h.symm k) = k := by
        show h (((1 : ℝ) : ℂ) * h.symm k) = k
        rw [Complex.ofReal_one, one_mul, h.apply_symm_apply]
      rw [e] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsLT ha1] with r hr
    exact ⟨(r, h.symm k), ⟨hr, mem_image_of_mem _ hk⟩, rfl⟩

/-! ### The disc -/

/-- The map to the disc which takes `y₀` to `-1` and infinity to `1`. -/
def cay (y₀ : ℝ) (z : ℂ) : ℂ := (z - y₀ - Complex.I) / (z - y₀ + Complex.I)
def yac (y₀ : ℝ) (ζ : ℂ) : ℂ := y₀ + Complex.I * (1 + ζ) / (1 - ζ)

variable {y₀ : ℝ} {z : ℂ}

theorem cay_ne (hz : 0 ≤ z.im) : z - y₀ + Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.im e; simp at this; linarith

theorem yac_cay (hz : 0 ≤ z.im) : cay y₀ z ≠ 1 ∧ yac y₀ (cay y₀ z) = z := by
  have h := cay_ne (y₀ := y₀) hz
  have h1 : 1 - cay y₀ z = 2 * Complex.I / (z - y₀ + Complex.I) := by unfold cay; field_simp; ring
  have h2 : 1 - cay y₀ z ≠ 0 := by rw [h1]; exact div_ne_zero (by simp) h
  refine ⟨fun e => h2 (by rw [e, sub_self]), ?_⟩
  unfold yac
  have h3 : 1 + cay y₀ z = 2 * (z - y₀) / (z - y₀ + Complex.I) := by unfold cay; field_simp; ring
  rw [h1, h3]
  have := Complex.I_ne_zero
  field_simp
  ring

theorem cay_cont : ContinuousOn (cay y₀) {z | 0 ≤ z.im} := by
  unfold cay
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => cay_ne hz

theorem yac_cont : ContinuousOn (yac y₀) {1}ᶜ := by
  unfold yac
  exact continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => sub_ne_zero.2 (Ne.symm hz))

theorem cay_norm (z : ℂ) : ‖z - y₀ + Complex.I‖ ^ 2 - ‖z - y₀ - Complex.I‖ ^ 2 = 4 * z.im := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

theorem cay_ball (hz : 0 < z.im) : ‖cay y₀ z‖ < 1 := by
  have h := cay_ne (y₀ := y₀) hz.le
  have h1 := cay_norm (y₀ := y₀) z
  unfold cay
  rw [norm_div, div_lt_one (norm_pos_iff.2 h)]
  nlinarith [norm_nonneg (z - y₀ - Complex.I), norm_nonneg (z - y₀ + Complex.I)]

theorem cay_real (y : ℝ) : ‖cay y₀ y‖ = 1 := by
  have hz : (0 : ℝ) ≤ (y : ℂ).im := by simp
  have h := cay_ne (y₀ := y₀) hz
  have h1 := cay_norm (y₀ := y₀) (y : ℂ)
  rw [Complex.ofReal_im, mul_zero] at h1
  unfold cay
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h)]
  nlinarith [norm_nonneg ((y : ℂ) - y₀ - Complex.I), norm_nonneg ((y : ℂ) - y₀ + Complex.I), norm_pos_iff.2 h]

theorem yac_up {ζ : ℂ} (h : ‖ζ‖ < 1) : 0 < (yac y₀ ζ).im := by
  have h1 : 1 - ζ ≠ 0 := fun e => by rw [← sub_eq_zero.1 e, norm_one] at h; exact lt_irrefl _ h
  have h2 : (yac y₀ ζ).im = (1 - Complex.normSq ζ) / Complex.normSq (1 - ζ) := by
    unfold yac
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_im, Complex.normSq_apply, Complex.normSq_apply]
    have : (1 - ζ.re) * (1 - ζ.re) + -ζ.im * -ζ.im ≠ 0 := by
      have := (Complex.normSq_pos.2 h1).ne'
      rw [Complex.normSq_apply] at this; simpa using this
    simp
    field_simp
    ring
  rw [h2]
  refine div_pos ?_ (Complex.normSq_pos.2 h1)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg ζ]

theorem cay_self : cay y₀ y₀ = -1 := by unfold cay; rw [sub_self, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]

/-- **One side of an arc at the line.** -/
theorem side_piece {w : ℝ → ℂ} (hw : ContinuousOn w (Icc 0 1)) (hi : InjOn w (Icc 0 1)) {y₁ : ℝ} (w0 : w 0 = y₀) (hu : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < (w t).im)
    (hy : y₁ < y₀) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {O : Set ℂ} (hO : IsOpen O) (h1 : w '' Icc 0 c ⊆ O) (h2 : ∀ y ∈ Icc y₁ y₀, (y : ℂ) ∈ O) :
    ∃ L : Set ℂ, IsPreconnected L ∧ L ⊆ O ∧ (∀ z ∈ L, 0 < z.im ∧ z ∉ w '' Icc 0 1) ∧ w '' Icc 0 c ⊆ closure L ∧ ∀ y ∈ Icc y₁ y₀, (y : ℂ) ∈ closure L := by
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (w t).im := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, w0]; simp
    · exact (hu t ⟨h, ht.2⟩).le
  set W : ℝ → ℂ := fun t => cay y₀ (w t) with hW
  have Wc : ContinuousOn W (Icc 0 1) := cay_cont.comp hw hup
  have Wi : InjOn W (Icc 0 1) := fun s hs t ht e => hi hs ht (by
    rw [← (yac_cay (y₀ := y₀) (hup s hs)).2, ← (yac_cay (y₀ := y₀) (hup t ht)).2]; exact congrArg _ e)
  have W0 : W 0 = -1 := by show cay y₀ (w 0) = _; rw [w0, cay_self]
  have Wb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖W t‖ < 1 := fun t ht => cay_ball (hu t ht)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hWD : arc W ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, W0]; simp
    · exact (Wb t ⟨h, ht.2⟩).le
  have hOne : sphere (0 : ℂ) 1 ∩ arc W = {W 0} := by
    ext ζ; constructor
    · rintro ⟨h3, t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; rfl
      · exact absurd (mem_sphere_zero_iff_norm.1 h3) (Wb t ⟨h, ht.2⟩).ne
    · rintro rfl
      exact ⟨mem_sphere_zero_iff_norm.2 (by rw [W0]; simp), mem_image_of_mem _ m0⟩
  obtain ⟨v, u, -, -, hvA, hvI, huF, huA, -⟩ := N30_1OneEndedBanks.exists_jordan_faces_of_one_ended_slit Wc Wi hWD hOne
  rw [W0, neg_neg] at huF hvA
  have sa : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have sb : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨u₁, u₂, k1, k2, k3, k4, k5⟩ := N30_1Disk.disk_crosscut sa sb (by norm_num)
  have huIn : arcInt u ⊆ ball (0 : ℂ) 1 := by
    intro ζ hζ
    have h3 : ζ ∈ arc W ∪ arc v := huA ▸ arcInt_subset_arc hζ
    have n1 : ζ ≠ -1 := fun e => huF.left_not_mem_arcInt (e ▸ hζ)
    have n2 : ζ ≠ 1 := fun e => huF.right_not_mem_arcInt (e ▸ hζ)
    rcases h3 with ⟨s, hs, rfl⟩ | h3
    · rcases hs.1.eq_or_lt with h | h
      · rw [← h, W0] at n1; exact absurd rfl n1
      · exact mem_ball_zero_iff.2 (Wb s ⟨h, hs.2⟩)
    · rcases hvA.mem_arc h3 with h | rfl | rfl
      · exact (hvI h).1
      · exact mem_ball_zero_iff.2 (Wb 1 ⟨one_pos, le_rfl⟩)
      · exact absurd rfl n2
  obtain ⟨g1, -, -, -, -⟩ := k5 u huF huIn
  have us : arc u ∩ sphere (0 : ℂ) 1 ⊆ {-1, 1} := by
    rintro ζ ⟨h3, h4⟩
    rcases huF.mem_arc h3 with h | h | h
    · exact absurd (mem_sphere_zero_iff_norm.1 h4) (mem_ball_zero_iff.1 (huIn h)).ne
    · exact Or.inl h
    · exact Or.inr h
  -- the interval lies on one of the two arcs of the circle
  have Ic : ContinuousOn (fun y : ℝ => cay y₀ y) (Icc y₁ y₀) := cay_cont.comp Complex.continuous_ofReal.continuousOn fun y _ => by simp
  have hSn : ∀ y ∈ Ico y₁ y₀, cay y₀ y ≠ -1 ∧ cay y₀ y ≠ 1 := fun y hy' => by
    refine ⟨fun e => ?_, (yac_cay (y₀ := y₀) (z := y) (by simp)).1⟩
    have h3 := (yac_cay (y₀ := y₀) (z := y) (by simp)).2
    rw [e, ← cay_self (y₀ := y₀), (yac_cay (y₀ := y₀) (z := y₀) (by simp)).2] at h3
    exact hy'.2.ne' (Complex.ofReal_injective h3)
  have hone : ∃ k : ℝ → ℂ, IsArcFrom k (-1) 1 ∧ arc k ⊆ sphere 0 1 ∧ jordanIn (arc k ∪ arc u) ⊆ ball 0 1 \ arc u ∧ ∀ y ∈ Icc y₁ y₀, cay y₀ y ∈ arc k := by
    have cl : ∀ {k : ℝ → ℂ}, IsArcFrom k (-1) 1 → IsClosed (arc k) := fun {k} h => (isCompact_Icc.image_of_continuousOn h.1).isClosed
    have hS : IsPreconnected ((fun y : ℝ => cay y₀ y) '' Ico y₁ y₀) := isPreconnected_Ico.image _ (Ic.mono Ico_subset_Icc_self)
    have hSs : (fun y : ℝ => cay y₀ y) '' Ico y₁ y₀ ⊆ arc u₁ ∪ arc u₂ := by
      rw [k4]; rintro _ ⟨y, -, rfl⟩; exact mem_sphere_zero_iff_norm.2 (cay_real y)
    have hSd : (fun y : ℝ => cay y₀ y) '' Ico y₁ y₀ ∩ (arc u₁ ∩ arc u₂) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨y, hy', rfl⟩, h3⟩
      rcases k3 h3 with h | h
      · exact (hSn y hy').1 h
      · exact (hSn y hy').2 h
    have fin : ∀ {k : ℝ → ℂ}, IsArcFrom k (-1) 1 → (fun y : ℝ => cay y₀ y) '' Ico y₁ y₀ ⊆ arc k → ∀ y ∈ Icc y₁ y₀, cay y₀ y ∈ arc k := fun {k} hk h3 y hy' => by
      rcases hy'.2.eq_or_lt with h | h
      · rw [h, cay_self]; exact hk.left_mem
      · exact h3 ⟨y, ⟨hy'.1, h⟩, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (cl k1) (cl k2) hSs hSd with h | h
    · exact ⟨u₁, k1, fun _ h3 => k4 ▸ Or.inl h3, g1 ▸ subset_union_left, fin k1 h⟩
    · exact ⟨u₂, k2, fun _ h3 => k4 ▸ Or.inr h3, g1 ▸ subset_union_right, fin k2 h⟩
  obtain ⟨k, hk, hks, hkj, hkI⟩ := hone
  have hJ : LQGMetric.JordanMap.IsJordanCurve (arc k ∪ arc u) := isJordanCurve_arc_union hk huF fun ζ h3 => us ⟨h3.2, hks h3.1⟩
  have hsc : Icc 0 c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hc.2
  set K : Set ℂ := W '' Icc 0 c ∪ (fun y : ℝ => cay y₀ y) '' Icc y₁ y₀ with hK
  have K1 : IsCompact K := (isCompact_Icc.image_of_continuousOn (Wc.mono hsc)).union (isCompact_Icc.image_of_continuousOn Ic)
  have K2 : IsPreconnected K := IsPreconnected.union (-1) ⟨0, ⟨le_rfl, hc.1⟩, W0⟩ ⟨y₀, ⟨hy.le, le_rfl⟩, cay_self⟩
    (isPreconnected_Icc.image _ (Wc.mono hsc)) (isPreconnected_Icc.image _ Ic)
  have K3 : K ⊆ arc k ∪ arc u := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨y, hy', rfl⟩)
    · exact Or.inr (huA ▸ Or.inl (mem_image_of_mem _ (hsc ht)))
    · exact Or.inl (hkI y hy')
  have K4 : K ⊆ {1}ᶜ ∩ yac y₀ ⁻¹' O := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨y, hy', rfl⟩)
    · have h3 := yac_cay (y₀ := y₀) (hup t (hsc ht))
      exact ⟨h3.1, by show yac y₀ (cay y₀ (w t)) ∈ O; rw [h3.2]; exact h1 (mem_image_of_mem _ ht)⟩
    · have h3 := yac_cay (y₀ := y₀) (z := y) (by simp)
      exact ⟨h3.1, by show yac y₀ (cay y₀ y) ∈ O; rw [h3.2]; exact h2 y hy'⟩
  have oc : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  obtain ⟨L, L1, L2, L3⟩ := collar hJ K1 K2 K3 (yac_cont.isOpen_inter_preimage oc hO) K4
  have Lb : ∀ ζ ∈ L, ζ ∈ ball (0 : ℂ) 1 \ arc u := fun ζ h => hkj (L2 h).1
  have back : ∀ ζ ∈ K, yac y₀ ζ ∈ closure (yac y₀ '' L) := fun ζ hζ =>
    ((yac_cont.continuousAt (oc.mem_nhds (K4 hζ).1)).continuousWithinAt).mem_closure_image (L3 hζ)
  refine ⟨yac y₀ '' L, L1.image _ (yac_cont.mono fun ζ h => (L2 h).2.1), ?_, ?_, ?_, fun y hy' => ?_⟩
  · rintro _ ⟨ζ, h, rfl⟩; exact (L2 h).2.2
  · rintro _ ⟨ζ, h, rfl⟩
    have h3 := Lb ζ h
    refine ⟨yac_up (mem_ball_zero_iff.1 h3.1), ?_⟩
    rintro ⟨t, ht, e⟩
    refine h3.2 (huA ▸ Or.inl ⟨t, ht, ?_⟩)
    show cay y₀ (w t) = ζ
    rw [e]
    have h4 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm (L2 h).2.1)
    unfold cay yac
    have := Complex.I_ne_zero
    field_simp
    ring_nf
    field_simp
  · rintro _ ⟨t, ht, rfl⟩
    have := back _ (Or.inl (mem_image_of_mem W ht))
    rwa [show W t = cay y₀ (w t) from rfl, (yac_cay (hup t (hsc ht))).2] at this
  · have := back _ (Or.inr (mem_image_of_mem (fun y : ℝ => cay y₀ y) hy'))
    rwa [(yac_cay (y₀ := y₀) (z := y) (by simp)).2] at this

end IGBlueprint.Lib.N72_7Fin.Fca
