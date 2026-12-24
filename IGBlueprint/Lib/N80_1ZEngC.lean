import IGBlueprint.Lib.N80_1ZEngB

/-! Taken over from the other group (`80.1/Energy80, third part.lean`, commit 2e96c945), texts and names unchanged. -/

set_option autoImplicit false
noncomputable section

section PieceCore
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ENNReal NNReal ComplexConjugate

namespace IGBlueprint.PieceE

/-! ### The least energy of a hull in a ring domain of the disk -/

lemma exists_lift {L : Set ℂ} (hL : MeasurableSet L) (l : Measure ℂ) [IsProbabilityMeasure l]
    (hl : ∀ᵐ x ∂l, x ∈ L) : ∃ m : ProbabilityMeasure L, (m : Measure L).map Subtype.val = l := by
  have hmap : (l.comap (Subtype.val : L → ℂ)).map Subtype.val = l := by
    rw [map_comap_subtype_coe hL]
    exact Measure.restrict_eq_self_of_ae_mem hl
  have hcp : IsProbabilityMeasure (l.comap (Subtype.val : L → ℂ)) := by
    constructor
    have h1 := congrArg (fun m : Measure ℂ => m univ) hmap
    simp only [measure_univ] at h1
    rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h1
  exact ⟨⟨_, hcp⟩, hmap⟩

section Final
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ} (ha : 0 < a) (ha1 : a < 1) (hK : IsCompact K)
  (hd : DifferentiableOn ℂ h (ann a 1)) (hb : BijOn h (ann a 1) (ball 0 1 \ K))
  (hout : ∀ t < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t < ‖h z‖)
  (hin : ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε)
  (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1)

include ha ha1 hK hd hb hout hin hKne hKc hKD in
lemma energy_ge (l : Measure ℂ) (hl : IsProbabilityMeasure l) (hlK : l Kᶜ = 0) :
    ENNReal.ofReal (-Real.log a) ≤ en l := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hKne.to_subtype
  have : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩⟩
  obtain ⟨m, -, hm⟩ := LowerSemicontinuousOn.exists_isMinOn (s := univ) univ_nonempty isCompact_univ
    ((en_lsc hK hKD).lowerSemicontinuousOn univ)
  set ν := (m : Measure K).map Subtype.val with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hνK : ν Kᶜ = 0 := map_val_supp _ hK
  have hmin : ∀ l : Measure ℂ, IsProbabilityMeasure l → l Kᶜ = 0 → en ν ≤ en l := by
    intro l hl hlK
    obtain ⟨m', hm'⟩ := exists_lift hK.measurableSet l (by rw [ae_iff]; exact hlK)
    have h2 : en ν ≤ en ((m' : Measure K).map Subtype.val) := hm (mem_univ m')
    rwa [hm'] at h2
  refine le_trans ?_ (hmin l hl hlK)
  by_cases htop : en ν = ⊤
  · rw [htop]; exact le_top
  have hνae : ∀ᵐ y ∂ν, y ∈ K := by rw [ae_iff]; exact hνK
  have hνD : ∀ᵐ y ∂ν, y ∈ ball (0 : ℂ) 1 := hνae.mono fun y hy => hKD hy
  have hat := no_atom ν htop
  have hge := pot_ge ν hνK hmin htop
  have heq : (fun _ => en ν) =ᵐ[ν] pot ν := by
    refine ae_eq_of_ae_le_of_lintegral_le hge ?_ (pot_meas ν).aemeasurable ?_
    · rw [lintegral_const, measure_univ, mul_one]; exact htop
    · rw [lintegral_const, measure_univ, mul_one]; rfl
  set S := {x | x ∈ K ∧ pot ν x ≤ en ν} with hS
  have hSc : IsCompact S := by
    refine hK.of_isClosed_subset ?_ fun x hx => hx.1
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxK : x ∈ K := closure_minimal (fun y hy => hy.1) hK.isClosed hx
    refine ⟨hxK, not_lt.1 fun hcon => ?_⟩
    have hev := pot_lsc ν hνD (hKD hxK) hcon
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx _ hev
    exact absurd hy2.2 (not_le.2 hy1)
  have hSD : S ⊆ ball 0 1 := fun x hx => hKD hx.1
  have hνS : ν Sᶜ = 0 := by
    have : ∀ᵐ x ∂ν, x ∈ S := by
      filter_upwards [hνae, heq] with x h1 h2
      exact ⟨h1, h2.symm.le⟩
    exact this
  have hall : ∀ y ∈ ball (0 : ℂ) 1, pot ν y ≤ en ν := fun y hy =>
    pot_le_all ν hSc hSD hνS htop hat (fun x hx => hx.2) hy
  have hr : ∀ r, a < r → r < 1 → ENNReal.ofReal (-Real.log r) ≤ en ν := by
    intro r h1 h2
    have hp := circ_prob (h := h) ha hd h1 h2
    have hsupp : ∀ᵐ y ∂circ h r, y ∈ ball (0 : ℂ) 1 :=
      circ_ae ha hd hb h1 h2 measurableSet_ball fun z hz => (hb.mapsTo (sphere_sub h1 h2 hz)).1
    have e1 : ∫⁻ x, pot ν x ∂circ h r = ENNReal.ofReal (-Real.log r) := by
      rw [mutual_comm]
      have : ∀ᵐ y ∂ν, pot (circ h r) y = ENNReal.ofReal (-Real.log r) :=
        hνae.mono fun y hy => pot_circ_hull ha ha1 hK hd hb hout hin hKne hKc hKD h1 h2 hy
      rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    rw [← e1]
    refine (lintegral_mono_ae (hsupp.mono fun y hy => hall y hy)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hlim : Tendsto (fun r => ENNReal.ofReal (-Real.log r)) (𝓝[>] a) (𝓝 (ENNReal.ofReal (-Real.log a))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((Real.continuousAt_log ha.ne').tendsto.neg).mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ha1] with r hr'
  exact hr r hr'.1 hr'.2

include ha ha1 hK hd hb hout hin hKne hKD in
lemma energy_attained :
    ∃ l : Measure ℂ, IsProbabilityMeasure l ∧ l Kᶜ = 0 ∧ en l ≤ ENNReal.ofReal (-Real.log a) := by
  obtain ⟨r0, hr0a, hr01⟩ := exists_between ha1
  obtain ⟨k0, hk0, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hk1 : ‖k0‖ < 1 := mem_ball_zero_iff.1 (hKD hk0)
  set ε := (1 - ‖k0‖) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨ρ, hρa, hρ⟩ := hin ε hε0
  obtain ⟨s1, hs1a, hs1⟩ := exists_between (lt_min hρa hr0a)
  set A := closedBall (0 : ℂ) r0 \ ball 0 s1 with hA
  have hs10 : 0 < s1 := ha.trans hs1a
  have hAsub : A ⊆ ann a 1 := by
    rintro z ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    exact ⟨hs1a.trans_le h2, h1.trans_lt hr01⟩
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hAne : A.Nonempty := by
    have hn : ‖(s1 : ℂ)‖ = s1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs10.le]
    refine ⟨s1, mem_closedBall_zero_iff.2 ?_, fun h => ?_⟩
    · rw [hn]; exact (hs1.trans_le (min_le_right _ _)).le
    · rw [mem_ball_zero_iff, hn] at h; exact lt_irrefl _ h
  obtain ⟨z1, hz1, hmax1⟩ := hAc.exists_isMaxOn hAne ((hd.continuousOn.mono hAsub).norm)
  set m := max (‖k0‖ + ε) ‖h z1‖ with hm
  have hm1 : m < 1 :=
    max_lt (by rw [hε]; linarith) (mem_ball_zero_iff.1 (hb.mapsTo (hAsub hz1)).1)
  have hmem : ∀ z : ℂ, a < ‖z‖ → ‖z‖ ≤ r0 → ‖h z‖ ≤ m := by
    intro z h1 h2
    have hza : z ∈ ann a 1 := ⟨h1, h2.trans_lt hr01⟩
    by_cases h3 : ‖z‖ < s1
    · have h4 := hρ z hza (h3.trans (hs1.trans_le (min_le_left _ _)))
      obtain ⟨k, hk, hkd⟩ := (infDist_lt_iff hKne).1 h4
      refine le_trans ?_ (le_max_left _ _)
      have h5 : ‖k‖ ≤ ‖k0‖ := hmax hk
      have h6 := norm_sub_norm_le (h z) k
      rw [dist_eq_norm] at hkd
      linarith
    · exact le_trans (hmax1 ⟨mem_closedBall_zero_iff.2 h2, fun h => h3 (mem_ball_zero_iff.1 h)⟩)
        (le_max_right _ _)
  set L := closedBall (0 : ℂ) m with hLdef
  have hL : IsCompact L := isCompact_closedBall _ _
  have hLD : L ⊆ ball 0 1 := closedBall_subset_ball hm1
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  set r : ℕ → ℝ := fun n => a + (r0 - a) / (n + 2) with hrdef
  have hr : ∀ n, a < r n ∧ r n < r0 ∧ r n < 1 := by
    intro n
    have h1 : 0 < r0 - a := by linarith
    have h2 : (0 : ℝ) < n + 2 := by positivity
    have h3 : 0 < (r0 - a) / (n + 2) := div_pos h1 h2
    have h4 : (r0 - a) / (n + 2) < r0 - a :=
      div_lt_self h1 (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    simp only [hrdef]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hr_lim : Tendsto r atTop (𝓝 a) := by
    have h1 : Tendsto (fun n : ℕ => (r0 - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hrdef] using h1.const_add a
  have hμL : ∀ n, ∀ᵐ x ∂circ h (r n), x ∈ L := fun n =>
    circ_ae ha hd hb (hr n).1 (hr n).2.2 (P := fun x => x ∈ L) measurableSet_closedBall fun z hz => by
      have hz' : ‖z‖ = r n := mem_sphere_zero_iff_norm.1 hz
      exact mem_closedBall_zero_iff.2 (hmem z (hz' ▸ (hr n).1) (hz' ▸ (hr n).2.1.le))
  have hlift : ∀ n, ∃ m' : ProbabilityMeasure L, (m' : Measure L).map Subtype.val = circ h (r n) := by
    intro n
    have := circ_prob (h := h) ha hd (hr n).1 (hr n).2.2
    exact exists_lift hL.measurableSet _ (hμL n)
  choose lam hlam using hlift
  obtain ⟨lam0, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq lam
  have hcl : IsClosed {l : ProbabilityMeasure L |
      en ((l : Measure L).map Subtype.val) ≤ ENNReal.ofReal (-Real.log a)} :=
    (en_lsc hL hLD).isClosed_preimage _
  have hen : en ((lam0 : Measure L).map Subtype.val) ≤ ENNReal.ofReal (-Real.log a) := by
    refine hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    show en ((lam (φ n) : Measure L).map Subtype.val) ≤ _
    rw [hlam]
    refine (en_circ ha ha1 hd hb hout (hr _).1 (hr _).2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact neg_le_neg (Real.log_le_log ha (hr _).1.le)
  set f : BoundedContinuousFunction L ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (infDist (x : ℂ) K).toNNReal,
      continuous_real_toNNReal.comp ((continuous_infDist_pt K).comp continuous_subtype_val)⟩ with hf
  have h1 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim f
  have h2 : Tendsto (fun n => ∫⁻ x, (f x : ℝ≥0∞) ∂(lam (φ n) : Measure L)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨d, -, hd0, hdδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    obtain ⟨ρ', hρ'a, hρ'⟩ := hin d (ENNReal.ofReal_pos.1 hd0)
    have hev : ∀ᶠ n in atTop, r (φ n) < ρ' :=
      (hr_lim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hρ'a)
    filter_upwards [hev] with n hn
    have e : ∫⁻ x, (f x : ℝ≥0∞) ∂(lam (φ n) : Measure L)
        = ∫⁻ y, ENNReal.ofReal (infDist y K) ∂circ h (r (φ n)) := by
      rw [← hlam (φ n), lintegral_map ((continuous_infDist_pt K).measurable.ennreal_ofReal)
        measurable_subtype_coe]
      rfl
    rw [e]
    have hbd : ∀ᵐ y ∂circ h (r (φ n)), ENNReal.ofReal (infDist y K) ≤ ENNReal.ofReal d :=
      circ_ae ha hd hb (hr _).1 (hr _).2.2
        (measurableSet_le (continuous_infDist_pt K).measurable.ennreal_ofReal measurable_const)
        fun z hz => ENNReal.ofReal_le_ofReal (hρ' z (sphere_sub (hr _).1 (hr _).2.2 hz)
          (by rw [mem_sphere_zero_iff_norm.1 hz]; exact hn)).le
    have := circ_prob (h := h) ha hd (hr (φ n)).1 (hr (φ n)).2.2
    refine (lintegral_mono_ae hbd).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact hdδ.le
  have h3 : ∫⁻ x, (f x : ℝ≥0∞) ∂(lam0 : Measure L) = 0 := tendsto_nhds_unique h1 h2
  rw [lintegral_eq_zero_iff f.continuous.measurable.coe_nnreal_ennreal] at h3
  refine ⟨(lam0 : Measure L).map Subtype.val,
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, ?_, hen⟩
  rw [Measure.map_apply measurable_subtype_coe hK.measurableSet.compl]
  have h6 := ae_iff.1 (show ∀ᵐ x ∂(lam0 : Measure L), (f x : ℝ≥0∞) = 0 from h3)
  refine measure_mono_null (t := {a | ¬((f a : ℝ≥0∞) = 0)}) (fun x hx h4 => hx ?_) h6
  have h5 : (infDist (x : ℂ) K).toNNReal = 0 := ENNReal.coe_eq_zero.1 h4
  exact (hK.isClosed.mem_iff_infDist_zero hKne).2
    (le_antisymm (Real.toNNReal_eq_zero.1 h5) infDist_nonneg)

end Final

/-! ### The two ends of the ring -/

section Ends
variable {a : ℝ} {K : Set ℂ} {h : ℂ → ℂ}

lemma compact_pre (ha : 0 ≤ a) (hd : DifferentiableOn ℂ h (ann a 1))
    (hb : BijOn h (ann a 1) (ball 0 1 \ K)) {C : Set ℂ} (hC : IsCompact C) (hCs : C ⊆ ball 0 1 \ K) :
    IsCompact (ann a 1 ∩ h ⁻¹' C) := by
  set g : ann a 1 → ℂ := fun z => h z with hg
  have hemb : Topology.IsOpenEmbedding g := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hd.continuousOn.restrict
      hb.injOn.injective fun U hU => ?_
    have e : g '' U = h '' (Subtype.val '' U) := (image_image h Subtype.val U).symm
    rw [e]
    exact open_image hd hb ha (Subtype.coe_image_subset _ _) ((isOpen_ann _ _).isOpenMap_subtype_val U hU)
  have h1 : IsCompact (g ⁻¹' C) := by
    rw [hemb.isInducing.isCompact_iff, image_preimage_eq_of_subset]
    · exact hC
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn (hCs hw)
    exact ⟨⟨z, hz⟩, rfl⟩
  have h2 := h1.image continuous_subtype_val
  have e : Subtype.val '' (g ⁻¹' C) = ann a 1 ∩ h ⁻¹' C := Subtype.image_preimage_coe _ (h ⁻¹' C)
  rwa [e] at h2

lemma norm_bounds (ha1 : a < 1) {P : Set ℂ} (hP : IsCompact P) (hPs : P ⊆ ann a 1) :
    ∃ r1 r2 : ℝ, a < r1 ∧ r1 ≤ r2 ∧ r2 < 1 ∧ ∀ z ∈ P, r1 ≤ ‖z‖ ∧ ‖z‖ ≤ r2 := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨(a + 1) / 2, (a + 1) / 2, by linarith, le_rfl, by linarith, fun z hz => hz.elim⟩
  obtain ⟨z1, h1, hmin⟩ := hP.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨z2, h2, hmax⟩ := hP.exists_isMaxOn hne continuous_norm.continuousOn
  exact ⟨‖z1‖, ‖z2‖, (hPs h1).1, hmin h2, (hPs h2).2, fun z hz => ⟨hmin hz, hmax hz⟩⟩

lemma ends_sign (ha : 0 ≤ a) (hd : DifferentiableOn ℂ h (ann a 1)) {t b c : ℝ} (hab : a ≤ b)
    (hc : c ≤ 1) (hne : ∀ z ∈ ann b c, ‖h z‖ ≠ t) :
    (∀ z ∈ ann b c, t < ‖h z‖) ∨ (∀ z ∈ ann b c, ‖h z‖ < t) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push_neg at h1 h2
  obtain ⟨z1, hz1, e1⟩ := h1
  obtain ⟨z2, hz2, e2⟩ := h2
  have hsub : ann b c ⊆ ann a 1 := fun z hz => ⟨hab.trans_lt hz.1, hz.2.trans_le hc⟩
  obtain ⟨z, hz, e⟩ := (preconnected_ann (ha.trans hab)).intermediate_value hz1 hz2
    (hd.continuousOn.mono hsub).norm ⟨e1, e2⟩
  exact hne z hz e

lemma ends_good (ha : 0 ≤ a) (ha1 : a < 1) (hd : DifferentiableOn ℂ h (ann a 1))
    (hb : BijOn h (ann a 1) (ball 0 1 \ K)) {t : ℝ} (ht : ∀ k ∈ K, ‖k‖ < t) (ht1 : t < 1)
    {r1 r2 : ℝ} (h1a : a < r1) (h11 : r1 ≤ 1) (h2a : a ≤ r2) (h21 : r2 < 1)
    (s1 : ∀ z ∈ ann a r1, ‖h z‖ < t) (s2 : ∀ z ∈ ann r2 1, t < ‖h z‖) :
    (∀ t' < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t' < ‖h z‖) ∧
      ∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (h z) K < ε := by
  constructor
  · intro t' ht'
    set T := max t' t with hT
    have hT1 : T < 1 := max_lt ht' ht1
    set C := closedBall (0 : ℂ) T \ ball 0 t with hC
    have hCc : IsCompact C := (isCompact_closedBall _ _).diff isOpen_ball
    have hCs : C ⊆ ball 0 1 \ K := by
      rintro w ⟨w1, w2⟩
      refine ⟨closedBall_subset_ball hT1 w1, fun hk => w2 (mem_ball_zero_iff.2 (ht w hk))⟩
    obtain ⟨q1, q2, -, -, q21, hq⟩ := norm_bounds ha1 (compact_pre ha hd hb hCc hCs) inter_subset_left
    refine ⟨max q2 r2, max_lt q21 h21, fun z hz hρ => ?_⟩
    have h3 := s2 z ⟨lt_of_le_of_lt (le_max_right _ _) hρ, hz.2⟩
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : h z ∈ C := ⟨mem_closedBall_zero_iff.2 (hcon.trans (le_max_left _ _)),
      fun h5 => (not_lt.2 h3.le) (mem_ball_zero_iff.1 h5)⟩
    exact absurd ((hq z ⟨hz, h4⟩).2) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hρ))
  · intro ε hε
    set C := closedBall (0 : ℂ) t ∩ {w | ε ≤ infDist w K} with hC
    have hCc : IsCompact C :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt K))
    have hCs : C ⊆ ball 0 1 \ K := by
      rintro w ⟨w1, w2⟩
      refine ⟨closedBall_subset_ball ht1 w1, fun hk => ?_⟩
      have w3 : ε ≤ infDist w K := w2
      rw [infDist_zero_of_mem hk] at w3
      exact absurd hε (not_lt.2 w3)
    obtain ⟨q1, q2, q1a, -, -, hq⟩ := norm_bounds ha1 (compact_pre ha hd hb hCc hCs) inter_subset_left
    refine ⟨min q1 r1, lt_min q1a h1a, fun z hz hρ => ?_⟩
    have h3 := s1 z ⟨hz.1, hρ.trans_le (min_le_right _ _)⟩
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : h z ∈ C := ⟨mem_closedBall_zero_iff.2 h3.le, hcon⟩
    exact absurd ((hq z ⟨hz, h4⟩).1) (not_le.2 (hρ.trans_le (min_le_left _ _)))

end Ends

/-- The modulus of the ring between a hull and the circle is the least Green energy on the hull. -/
theorem core {s : ℝ} (hs : 0 < s) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKc : IsPreconnected K) (hKD : K ⊆ ball 0 1) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ann (Real.exp (-s)) 1))
    (hb : BijOn h (ann (Real.exp (-s)) 1) (ball 0 1 \ K)) :
    (∀ l : Measure ℂ, IsProbabilityMeasure l → l Kᶜ = 0 → ENNReal.ofReal s ≤ en l) ∧
      ∃ l : Measure ℂ, IsProbabilityMeasure l ∧ l Kᶜ = 0 ∧ en l ≤ ENNReal.ofReal s := by
  set a := Real.exp (-s) with hadef
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlog : -Real.log a = s := by rw [hadef, Real.log_exp, neg_neg]
  obtain ⟨k0, hk0, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hk1 : ‖k0‖ < 1 := mem_ball_zero_iff.1 (hKD hk0)
  obtain ⟨t, ht1, ht2⟩ := exists_between hk1
  have htK : ∀ k ∈ K, ‖k‖ < t := fun k hk => lt_of_le_of_lt (hmax hk) ht1
  have ht0 : 0 < t := (norm_nonneg _).trans_lt ht1
  suffices hg : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ann a 1) ∧ BijOn g (ann a 1) (ball 0 1 \ K) ∧
      (∀ t' < (1 : ℝ), ∃ ρ < (1 : ℝ), ∀ z ∈ ann a 1, ρ < ‖z‖ → t' < ‖g z‖) ∧
      (∀ ε > (0 : ℝ), ∃ ρ > a, ∀ z ∈ ann a 1, ‖z‖ < ρ → infDist (g z) K < ε) by
    obtain ⟨g, g1, g2, g3, g4⟩ := hg
    rw [← hlog]
    exact ⟨fun l hl hlK => energy_ge ha ha1 hK g1 g2 g3 g4 hKne hKc hKD l hl hlK,
      energy_attained ha ha1 hK g1 g2 g3 g4 hKne hKD⟩
  have hCs : sphere (0 : ℂ) t ⊆ ball 0 1 \ K := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨mem_ball_zero_iff.2 (hw ▸ ht2), fun hk => ?_⟩
    exact absurd (htK w hk) (by rw [hw]; exact lt_irrefl _)
  obtain ⟨r1, r2, h1a, h12, h21, hPb⟩ :=
    norm_bounds ha1 (compact_pre ha.le hd hb (isCompact_sphere 0 t) hCs) inter_subset_left
  have h11 : r1 < 1 := h12.trans_lt h21
  have h2a : a < r2 := h1a.trans_le h12
  have n1 : ∀ z ∈ ann a r1, ‖h z‖ ≠ t := fun z hz e =>
    absurd (hPb z ⟨⟨hz.1, hz.2.trans h11⟩, mem_sphere_zero_iff_norm.2 e⟩).1 (not_le.2 hz.2)
  have n2 : ∀ z ∈ ann r2 1, ‖h z‖ ≠ t := fun z hz e =>
    absurd (hPb z ⟨⟨h2a.trans hz.1, hz.2⟩, mem_sphere_zero_iff_norm.2 e⟩).2 (not_le.2 hz.1)
  set M := closedBall (0 : ℂ) r2 \ ball 0 r1 with hM
  have hMs : M ⊆ ann a 1 := by
    rintro z ⟨z1, z2⟩
    rw [mem_closedBall_zero_iff] at z1
    rw [mem_ball_zero_iff, not_lt] at z2
    exact ⟨h1a.trans_le z2, z1.trans_lt h21⟩
  have hMc : IsCompact M := (isCompact_closedBall _ _).diff isOpen_ball
  have hMi : IsCompact (h '' M) := hMc.image_of_continuousOn (hd.continuousOn.mono hMs)
  have hsplit : ∀ w ∈ ball (0 : ℂ) 1 \ K,
      (∃ z ∈ ann a r1, h z = w) ∨ (∃ z ∈ ann r2 1, h z = w) ∨ w ∈ h '' M := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    by_cases c1 : ‖z‖ < r1
    · exact Or.inl ⟨z, ⟨hz.1, c1⟩, rfl⟩
    by_cases c2 : r2 < ‖z‖
    · exact Or.inr (Or.inl ⟨z, ⟨c2, hz.2⟩, rfl⟩)
    exact Or.inr (Or.inr ⟨z, ⟨mem_closedBall_zero_iff.2 (not_lt.1 c2),
      fun h => c1 (mem_ball_zero_iff.1 h)⟩, rfl⟩)
  rcases ends_sign ha.le hd le_rfl h11.le n1 with s1 | s1 <;>
    rcases ends_sign ha.le hd h2a.le le_rfl n2 with s2 | s2
  · exfalso
    set q := (‖k0‖ + t) / 2 with hq
    have hq0 : 0 ≤ q := by have := norm_nonneg k0; rw [hq]; linarith
    have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0]
    have hqK : (q : ℂ) ∉ K := fun hk => by
      have h3 : ‖(q : ℂ)‖ ≤ ‖k0‖ := hmax hk
      rw [hqn, hq] at h3
      linarith
    have hcover : ball (0 : ℂ) t ⊆ K ∪ h '' M := by
      intro w hw
      by_cases hwK : w ∈ K
      · exact Or.inl hwK
      rw [mem_ball_zero_iff] at hw
      rcases hsplit w ⟨mem_ball_zero_iff.2 (hw.trans ht2), hwK⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | h3
      · exact absurd (s1 z hz) (by rw [e]; exact not_lt.2 hw.le)
      · exact absurd (s2 z hz) (by rw [e]; exact not_lt.2 hw.le)
      · exact Or.inr h3
    have hqt : (q : ℂ) ∈ ball (0 : ℂ) t := by
      rw [mem_ball_zero_iff, hqn, hq]; linarith
    obtain ⟨w, -, hwK, z, hz, e⟩ := isPreconnected_closed_iff.1 (convex_ball (0 : ℂ) t).isPreconnected
      K (h '' M) hK.isClosed hMi.isClosed hcover ⟨k0, mem_ball_zero_iff.2 ht1, hk0⟩
      ⟨q, hqt, (hcover hqt).resolve_left hqK⟩
    exact (hb.mapsTo (hMs hz)).2 (e ▸ hwK)
  · -- the inner end goes out and the outer end goes in: turn the ring inside out
    have hinv : ∀ z ∈ ann a 1, ‖(a : ℂ) / z‖ = a / ‖z‖ := fun z _ => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hmaps : MapsTo (fun z : ℂ => (a : ℂ) / z) (ann a 1) (ann a 1) := by
      intro z hz
      have z0 : 0 < ‖z‖ := ha.trans hz.1
      refine ⟨?_, ?_⟩
      · rw [hinv z hz, lt_div_iff₀ z0]; exact mul_lt_of_lt_one_right ha hz.2
      · rw [hinv z hz, div_lt_one z0]; exact hz.1
    have hne0 : ∀ z ∈ ann a 1, z ≠ 0 := fun z hz => norm_pos_iff.1 (ha.trans hz.1)
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hinvol : ∀ z ∈ ann a 1, (a : ℂ) / ((a : ℂ) / z) = z := fun z _ => div_div_cancel₀ haC
    have hbij : BijOn (fun z : ℂ => (a : ℂ) / z) (ann a 1) (ann a 1) :=
      InvOn.bijOn ⟨hinvol, hinvol⟩ hmaps hmaps
    have g1 : DifferentiableOn ℂ (fun z => h (a / z)) (ann a 1) :=
      hd.comp ((differentiableOn_const _).div differentiableOn_id hne0) hmaps
    have g2 : BijOn (fun z => h (a / z)) (ann a 1) (ball 0 1 \ K) := hb.comp hbij
    have r20 : 0 < r2 := ha.trans h2a
    have r10 : 0 < r1 := ha.trans h1a
    refine ⟨_, g1, g2, ends_good ha.le ha1 g1 g2 htK ht2 (r1 := a / r2) (r2 := a / r1) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [lt_div_iff₀ r20]; exact mul_lt_of_lt_one_right ha h21
    · rw [div_le_one r20]; exact h2a.le
    · rw [le_div_iff₀ r10]; exact mul_le_of_le_one_right ha.le h11.le
    · rw [div_lt_one r10]; exact h1a
    · intro z hz
      have z0 : 0 < ‖z‖ := ha.trans hz.1
      have hz1 : z ∈ ann a 1 := ⟨hz.1, hz.2.trans_le ((div_le_one r20).2 h2a.le)⟩
      refine s2 _ ⟨?_, (hmaps hz1).2⟩
      rw [hinv z hz1, lt_div_iff₀ z0, mul_comm]
      exact (lt_div_iff₀ r20).1 hz.2
    · intro z hz
      have z0 : 0 < ‖z‖ := (div_pos ha r10).trans hz.1
      have hz1 : z ∈ ann a 1 := ⟨lt_of_le_of_lt (by
        rw [le_div_iff₀ r10]; exact mul_le_of_le_one_right ha.le h11.le) hz.1, hz.2⟩
      refine s1 _ ⟨(hmaps hz1).1, ?_⟩
      rw [hinv z hz1, div_lt_iff₀ z0, mul_comm]
      exact (div_lt_iff₀ r10).1 hz.1
  · exact ⟨h, hd, hb, ends_good ha.le ha1 hd hb htK ht2 h1a h11.le h2a.le h21 s1 s2⟩
  · exfalso
    have hMne : M.Nonempty := by
      have r10 : 0 < r1 := ha.trans h1a
      have hn : ‖(r1 : ℂ)‖ = r1 := by rw [Complex.norm_real, Real.norm_of_nonneg r10.le]
      refine ⟨r1, mem_closedBall_zero_iff.2 (by rw [hn]; exact h12), fun h => ?_⟩
      rw [mem_ball_zero_iff, hn] at h
      exact lt_irrefl _ h
    obtain ⟨v, hv, hvmax⟩ := hMc.exists_isMaxOn hMne (hd.continuousOn.mono hMs).norm
    have hv1 : ‖h v‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo (hMs hv)).1
    obtain ⟨q, hq1, hq2⟩ := exists_between (max_lt ht2 hv1)
    have hq0 : 0 ≤ q := (ht0.trans (lt_of_le_of_lt (le_max_left _ _) hq1)).le
    have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0]
    have htq : t < q := lt_of_le_of_lt (le_max_left _ _) hq1
    have hqK : (q : ℂ) ∉ K := fun hk => by
      have h3 := htK _ hk
      rw [hqn] at h3
      linarith
    rcases hsplit q ⟨mem_ball_zero_iff.2 (by rw [hqn]; exact hq2), hqK⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · have h3 := s1 z hz
      rw [e, hqn] at h3
      linarith
    · have h3 := s2 z hz
      rw [e, hqn] at h3
      linarith
    · have h3 : ‖h z‖ ≤ ‖h v‖ := hvmax hz
      rw [e, hqn] at h3
      exact absurd (lt_of_le_of_lt (le_max_right _ _) hq1) (not_lt.2 h3)

end IGBlueprint.PieceE
end PieceCore

section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.PieceE
open IGBlueprint

/-! ### Reading the charts of the statement in the plane -/

lemma chart_plane {f : SphereMap} {U W : Set ℂ} (hf : IsUniformization f (pt '' U) (pt '' W)) :
    DifferentiableOn ℂ (localCoord f) U ∧ BijOn (localCoord f) U W := by
  obtain ⟨-, -, hbij, -, hder⟩ := hf
  have hpt : Function.Injective pt := OnePoint.coe_injective
  have key : ∀ z ∈ U, ∃ w ∈ W, f (pt z) = pt w ∧ localCoord f z = w := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hbij.mapsTo (mem_image_of_mem pt hz)
    refine ⟨w, hw, e.symm, ?_⟩
    show value (f (pt z)) = w
    rw [← e]; rfl
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, -, e, -⟩ := key z hz
    refine (hder z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
    rw [e]; exact OnePoint.coe_ne_infty w
  · intro z hz
    obtain ⟨w, hw, -, e⟩ := key z hz
    rw [e]; exact hw
  · intro z hz z' hz' h
    obtain ⟨w, -, e1, e2⟩ := key z hz
    obtain ⟨w', -, e1', e2'⟩ := key z' hz'
    have : w = w' := by rw [← e2, ← e2']; exact h
    exact hpt (hbij.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') (by rw [e1, e1', this]))
  · intro w hw
    obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn (mem_image_of_mem pt hw)
    refine ⟨z, hz, ?_⟩
    show value (f (pt z)) = w
    rw [e]; rfl

/-- The disk chart has a finite limit on a whole arc of the circle. -/
lemma chart_arc {f : SphereMap} {V : Set ℂ} (hf : ContinuousOn f (closure disc))
    (hfV : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (pt z) = pt (localCoord f z))
    (hb : BijOn (localCoord f) (Metric.ball 0 1) V) (hVo : IsOpen V) (hVne : V ≠ univ) :
    ∃ ζ0 : ℂ, ‖ζ0‖ = 1 ∧ ∃ δ > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - ζ0‖ < δ →
      ∃ w, Tendsto (localCoord f) (𝓝[Metric.ball 0 1] ζ) (𝓝 w) := by
  set φ := localCoord f with hφ
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hsub : MapsTo pt (Metric.closedBall (0 : ℂ) 1) (closure disc) := by
    intro z hz
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
    exact image_closure_subset_closure_image hptc (mem_image_of_mem pt hz)
  have hF : ContinuousOn (fun z => f (pt z)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.comp hptc.continuousOn hsub
  have hne : V.Nonempty :=
    ⟨φ 0, hb.mapsTo (Metric.mem_ball_self one_pos)⟩
  obtain ⟨w0, hw0⟩ := nonempty_frontier_iff.2 ⟨hne, hVne⟩
  have hw0V : w0 ∉ V := fun h => hw0.2 (by rwa [hVo.interior_eq])
  obtain ⟨v, hvV, hvlim⟩ := mem_closure_iff_seq_limit.1 hw0.1
  choose x hx hxv using fun n => hb.surjOn (hvV n)
  obtain ⟨ζ0, hζ0, ν, hν, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := x)
    fun n => Metric.ball_subset_closedBall (hx n)
  have h1 : Tendsto (fun n => f (pt (x (ν n)))) atTop (𝓝 (f (pt ζ0))) := by
    refine (hF ζ0 hζ0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    exact Eventually.of_forall fun n => Metric.ball_subset_closedBall (hx (ν n))
  have h2 : Tendsto (fun n => f (pt (x (ν n)))) atTop (𝓝 (pt w0)) := by
    have e : (fun n => f (pt (x (ν n)))) = fun n => pt (v (ν n)) := by
      funext n
      rw [hfV _ (hx _), hxv]
    rw [e]
    exact (hptc.tendsto w0).comp (hvlim.comp hν.tendsto_atTop)
  have h3 : f (pt ζ0) = pt w0 := tendsto_nhds_unique h1 h2
  have hζ1 : ‖ζ0‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hζ0) (not_lt.1 fun hlt => hw0V ?_)
    have hz : ζ0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
    rw [hfV _ hz] at h3
    have : φ ζ0 = w0 := OnePoint.coe_injective h3
    exact this ▸ hb.mapsTo hz
  have hev : ∀ᶠ z in 𝓝[Metric.closedBall (0 : ℂ) 1] ζ0, f (pt z) ≠ pole := by
    have : f (pt ζ0) ≠ pole := by rw [h3]; exact OnePoint.coe_ne_infty w0
    exact (hF ζ0 hζ0).eventually (isOpen_ne.mem_nhds this)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨ζ0, hζ1, δ, hδ, fun ζ hζ hd => ?_⟩
  have hζc : ζ ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have h4 : f (pt ζ) ≠ pole := hball ⟨by rwa [Metric.mem_ball, dist_eq_norm], hζc⟩
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h4
  refine ⟨w, ?_⟩
  have h5 : Tendsto (fun z => f (pt z)) (𝓝[Metric.ball 0 1] ζ) (𝓝 (pt w)) := by
    have := (hF ζ hζc).tendsto
    rw [show f (pt ζ) = pt w from hw.symm] at this
    exact this.mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  have hval : ContinuousAt value (pt w) := OnePoint.continuousAt_coe.2 continuousAt_id
  exact hval.tendsto.comp h5

/-- The same energy, computed in the disk. -/
lemma energy_plane {V K : Set ℂ} {φ h : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hb : BijOn φ (Metric.ball 0 1) V) (hVo : IsOpen V)
    (hG : ∀ a ∈ Metric.ball (0 : ℂ) 1, ∀ b ∈ Metric.ball (0 : ℂ) 1, a ≠ b →
      GreenKernel (win V) (φ a) (φ b) = gk a b)
    {ψ : ℂ → ℂ} (hψd : DifferentiableOn ℂ ψ V) (hψm : MapsTo ψ V (Metric.ball 0 1))
    (hψr : ∀ w ∈ V, φ (ψ w) = w) (hψl : ∀ a ∈ Metric.ball (0 : ℂ) 1, ψ (φ a) = a)
    (hK : IsCompact K) (hKne : K.Nonempty) (hKc : IsPreconnected K) (hKV : K ⊆ V)
    (hhd : DifferentiableOn ℂ h (ann (Real.exp (-s)) 1))
    (hhb : BijOn h (ann (Real.exp (-s)) 1) (V \ K)) :
    ENNReal.ofReal s = sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
      v = greenEnergy (win V) ν} := by
  classical
  set L := ψ '' K with hLdef
  have hψc : ContinuousOn ψ V := hψd.continuousOn
  have hL : IsCompact L := hK.image_of_continuousOn (hψc.mono hKV)
  have hLne : L.Nonempty := hKne.image ψ
  have hLc : IsPreconnected L := hKc.image ψ (hψc.mono hKV)
  have hLD : L ⊆ Metric.ball 0 1 := by
    rintro y ⟨k, hk, rfl⟩
    exact hψm (hKV hk)
  have hψinj : InjOn ψ V := fun a ha b hb' e => by rw [← hψr a ha, ← hψr b hb', e]
  have hcd : DifferentiableOn ℂ (ψ ∘ h) (ann (Real.exp (-s)) 1) :=
    hψd.comp hhd fun z hz => (hhb.mapsTo hz).1
  have hcb : BijOn (ψ ∘ h) (ann (Real.exp (-s)) 1) (Metric.ball 0 1 \ L) := by
    have h1 : BijOn ψ (V \ K) (Metric.ball 0 1 \ L) := by
      refine ⟨fun w hw => ⟨hψm hw.1, ?_⟩, hψinj.mono sdiff_subset, fun y hy => ?_⟩
      · rintro ⟨k, hk, e⟩
        exact hw.2 (hψinj (hKV hk) hw.1 e ▸ hk)
      · have h2 : φ y ∈ V := hb.mapsTo hy.1
        exact ⟨φ y, ⟨h2, fun hk => hy.2 ⟨φ y, hk, hψl y hy.1⟩⟩, hψl y hy.1⟩
    exact h1.comp hhb
  obtain ⟨hlow, l, hl, hlL, hlle⟩ := core hs hL hLne hLc hLD hcd hcb
  set Ψ := V.piecewise ψ 0 with hΨ
  have hΨm : Measurable Ψ := hψc.measurable_piecewise continuousOn_const hVo.measurableSet
  set Φ := (Metric.ball (0 : ℂ) 1).piecewise φ 0 with hΦ
  have hΦm : Measurable Φ := hφ.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hgreen : ∀ ν : Measure ℂ, IsProbabilityMeasure ν → ν Kᶜ = 0 →
      greenEnergy (win V) ν = en (ν.map Ψ) := by
    intro ν hν hνK
    have hae : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact hνK
    have e1 : en (ν.map Ψ) = ∫⁻ z, ∫⁻ w, kk (Ψ z) (Ψ w) ∂ν ∂ν := by
      unfold en
      rw [lintegral_map (pot_meas _) hΨm]
      refine lintegral_congr fun z => ?_
      unfold pot
      rw [lintegral_map (f := fun y => kk (Ψ z) y) (kk_meas.comp measurable_prodMk_left) hΨm]
    rw [e1]
    unfold greenEnergy
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with w hw
    have ez : Ψ z = ψ z := piecewise_eq_of_mem _ _ _ (hKV hz)
    have ew : Ψ w = ψ w := piecewise_eq_of_mem _ _ _ (hKV hw)
    rw [ez, ew]
    unfold kk
    by_cases hzw : z = w
    · rw [if_pos hzw, if_pos (congrArg ψ hzw)]
    · have hne : ψ z ≠ ψ w := fun e => hzw (hψinj (hKV hz) (hKV hw) e)
      have h3 := hG (ψ z) (hψm (hKV hz)) (ψ w) (hψm (hKV hw)) hne
      rw [hψr z (hKV hz), hψr w (hKV hw)] at h3
      rw [if_neg hzw, if_neg hne, h3]
  apply le_antisymm
  · refine le_sInf ?_
    rintro v ⟨ν, hν, hνK, rfl⟩
    rw [hgreen ν hν hνK]
    refine hlow _ ((Measure.isProbabilityMeasure_map_iff hΨm.aemeasurable).2 inferInstance) ?_
    rw [Measure.map_apply hΨm hL.measurableSet.compl]
    refine measure_mono_null (t := Kᶜ) (fun x hx hxK => hx ?_) hνK
    have ex : Ψ x = ψ x := piecewise_eq_of_mem _ _ _ (hKV hxK)
    rw [ex]
    exact mem_image_of_mem ψ hxK
  · have hback : ∀ y ∈ L, Φ y ∈ K ∧ Ψ (Φ y) = y := by
      rintro y ⟨k, hk, rfl⟩
      have h1 : Φ (ψ k) = φ (ψ k) := piecewise_eq_of_mem _ _ _ (hψm (hKV hk))
      rw [h1, hψr k (hKV hk)]
      exact ⟨hk, piecewise_eq_of_mem _ _ _ (hKV hk)⟩
    have hlae : ∀ᵐ y ∂l, y ∈ L := by rw [ae_iff]; exact hlL
    have hp : IsProbabilityMeasure (l.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 inferInstance
    have hK' : (l.map Φ) Kᶜ = 0 := by
      rw [Measure.map_apply hΦm hK.measurableSet.compl]
      refine measure_mono_null (t := Lᶜ) (fun y hy hyL => hy ?_) hlL
      exact (hback y hyL).1
    have hmm : (l.map Φ).map Ψ = l := by
      rw [Measure.map_map hΨm hΦm]
      have : Ψ ∘ Φ =ᵐ[l] id := hlae.mono fun y hy => (hback y hy).2
      rw [Measure.map_congr this, Measure.map_id]
    refine le_trans (sInf_le ⟨l.map Φ, hp, hK', rfl⟩) ?_
    rw [hgreen _ hp hK', hmm]
    exact hlle

/-- G3 of 80.1. The modulus is the least Green energy on the hull. -/
def Energy (M : OuterObservation) : Prop :=
  ∀ I : AnnularCut, I.marked → I.outer = M →
    ENNReal.ofReal I.modulus =
      sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν (pt ⁻¹' I.fill)ᶜ = 0 ∧
        v = greenEnergy (win (pt ⁻¹' M.region)) ν}

theorem energy_of_good {M : OuterObservation} (hM : M.good) : Energy M := by
  intro I hI hIM
  obtain ⟨-, hfill, hcomp, hmod, hext, -⟩ := hI
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hptinj : Function.Injective pt := OnePoint.coe_injective
  have hptemb : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set V := pt ⁻¹' M.region with hVdef
  -- the region misses the point at infinity
  have hpole : pole ∉ M.region := by
    intro h
    have h1 : pole ∈ (M.paths.1.trace ∪ M.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h
    refine h1 (Or.inl ?_)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hM.1⟩
  have hreg : M.region = pt '' V := by
    refine (image_preimage_eq_of_subset fun x hx => ?_).symm
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole (by rw [show pole = x from h.symm]; exact hx)
  -- the disk chart
  have hext0 : Extended M.diskChart disc M.region := hM.2.2.2.1
  have hu : IsUniformization M.diskChart (pt '' Metric.ball (0 : ℂ) 1) (pt '' V) := hreg ▸ hext0.1
  obtain ⟨hφd, hφb⟩ := chart_plane hu
  set φ := localCoord M.diskChart with hφdef
  have hfV : ∀ z ∈ Metric.ball (0 : ℂ) 1, M.diskChart (pt z) = pt (φ z) := by
    intro z hz
    obtain ⟨w, -, e⟩ := hu.2.2.1.mapsTo (mem_image_of_mem pt hz)
    show _ = pt (value (M.diskChart (pt z)))
    rw [← e]; rfl
  obtain ⟨ψ, hψd, hψm, hψr, hψl, hVo⟩ := IGBlueprint.Lib.N80GreenDisk.inverse hφd hφb
  have hVne : V ≠ univ := by
    intro h
    have h1 : Differentiable ℂ ψ := fun z => (hψd z (h ▸ mem_univ z)).differentiableAt (by
      rw [h]; exact univ_mem)
    have h2 : Bornology.IsBounded (range ψ) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (range_subset_iff.2 fun z => ?_)
      exact hψm (h ▸ mem_univ z)
    have h3 := h1.apply_eq_apply_of_bounded h2 (φ 0) (φ (1 / 2))
    have m0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have m1 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    rw [hψl 0 m0, hψl _ m1] at h3
    norm_num at h3
  obtain ⟨ζ0, hζ0, δ, hδ, harc⟩ := chart_arc hext0.2 hfV hφb hVo hVne
  have hGK : GreenKernel (win V) = Classical.epsilon (IGBlueprint.Lib.N80GreenDisk.IsGreen V) := by
    have e : points (win V) = V := hVo.interior_eq
    unfold GreenKernel
    rw [e]
    rfl
  have hG : ∀ a ∈ Metric.ball (0 : ℂ) 1, ∀ b ∈ Metric.ball (0 : ℂ) 1, a ≠ b →
      GreenKernel (win V) (φ a) (φ b) = gk a b := by
    intro a ha b hb hab
    rw [hGK]
    exact IGBlueprint.Lib.N80GreenDisk.green_eq hφd hφb hζ0 hδ harc a ha b hb hab
  -- the hull
  set X := pt ⁻¹' I.stub.trace with hXdef
  have hfillreg : I.fill ⊆ M.region := hIM ▸ hfill
  have hstubpole : pole ∉ I.stub.trace := by
    intro h
    refine hpole (hfillreg ?_)
    intro h1
    exact connectedComponentIn_subset _ _ h1 h
  have htr : pt '' X = I.stub.trace := by
    refine image_preimage_eq_of_subset fun x hx => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hstubpole (by rw [show pole = x from h.symm]; exact hx)
  have hXc : IsCompact X := by
    rw [hptemb.isInducing.isCompact_iff, htr]
    exact IGBlueprint.Lib.N19_2.isCompact_trace _
  have hXp : IsPreconnected X := by
    rw [← hptemb.isInducing.isPreconnected_image, htr]
    exact IGBlueprint.Lib.N80Hull.isPreconnected_trace _
  have hXne : X.Nonempty := by
    obtain ⟨x, hx⟩ := IGBlueprint.Lib.N80Hull.nonempty_trace I.stub
    rw [← htr] at hx
    exact image_nonempty.1 ⟨x, hx⟩
  obtain ⟨p, hp⟩ := IGBlueprint.Lib.N80Hull.preimage_unbounded hXc
  set K := pt ⁻¹' I.fill with hKdef
  have hKeq : K = (connectedComponentIn Xᶜ p)ᶜ := by
    rw [← hp, htr]
    rfl
  have hfillK : I.fill = pt '' K := by
    refine (image_preimage_eq_of_subset fun x hx => ?_).symm
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole (by rw [show pole = x from h.symm]; exact hfillreg hx)
  have hKc : IsCompact K := by
    rw [hptemb.isInducing.isCompact_iff, ← hfillK]
    exact hcomp
  have hKp : IsPreconnected K := by
    rw [hKeq]
    exact IGBlueprint.Lib.N80Hull.preconnected_compl_of_component hXc.isClosed hXp hXne p
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    refine ⟨x, ?_⟩
    rw [hKeq]
    intro h
    exact connectedComponentIn_subset _ _ h hx
  have hKV : K ⊆ V := fun x hx => hfillreg hx
  -- the chart of the ring
  have hIreg : I.region = pt '' (V \ K) := by
    show I.outer.region \ I.fill = _
    rw [hIM, image_sdiff hptinj, ← hreg, ← hfillK]
  have hu2 : IsUniformization I.map (pt '' AnnularCut.ring I.modulus) (pt '' (V \ K)) := hIreg ▸ hext.1
  obtain ⟨hgd, hgb⟩ := chart_plane hu2
  exact energy_plane hmod hφd hφb hVo hG hψd hψm hψr hψl hKc hKne hKp hKV hgd hgb

end IGBlueprint.PieceE
end Piece
