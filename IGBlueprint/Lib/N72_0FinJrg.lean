import IGBlueprint.Lib.N72_0FinJrf
import IGBlueprint.Lib.N21_3HadInt

/-!
# Node 72.0, JoinStep: a collar of the marked arc

`arcN α β ε` is a collar of the arc from `cis α` to `cis β`. If the two ends have characteristics for all times and the tip goes to `0`, a collar is off the whole
trace and in all domains (`exists_collar`). The images of the collar stay away from the driver, uniformly up to a finite time (`barrier`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N47_2Fin

variable {W : Angle} {α β ε : ℝ}

/-- The polar rectangle. -/
def plr (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * cis p.2

theorem continuous_plr : Continuous plr := by unfold plr cis; fun_prop

/-- The collar. -/
def arcN (α β ε : ℝ) : Set ℂ := plr '' (Ioo (1 - ε) 1 ×ˢ Ioo (α - ε) (β + ε))

/-- The closed collar. -/
def arcK (α β ε : ℝ) : Set ℂ := plr '' (Icc (1 - ε) 1 ×ˢ Icc (α - ε) (β + ε))

theorem isCompact_arcK (α β ε : ℝ) : IsCompact (arcK α β ε) := (isCompact_Icc.prod isCompact_Icc).image continuous_plr

theorem arcN_sub (α β ε : ℝ) : arcN α β ε ⊆ arcK α β ε := image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem ncis (t : ℝ) : ‖cis t‖ = 1 := mem_sphere_zero_iff_norm.1 (N28_1Fin.cis_mem_circle t)

theorem arcN_D (hε : ε ≤ 1) : arcN α β ε ⊆ D := by
  rintro _ ⟨p, hp, rfl⟩
  have h0 : 0 < p.1 := by linarith [hp.1.1]
  show plr p ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, plr, norm_mul, ncis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  exact hp.1.2

theorem arcN_conn (α β ε : ℝ) : IsPreconnected (arcN α β ε) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_plr.continuousOn

theorem cis_lip (s t : ℝ) : ‖cis s - cis t‖ ≤ |s - t| := by
  have h1 : cis s - cis t = cis t * (cis (s - t) - 1) := by
    unfold cis; rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)
  rw [h1, norm_mul, ncis, one_mul]
  unfold cis
  rwa [mul_comm ((s - t : ℝ) : ℂ) Complex.I]

/-- **A closed set off the arc is off a closed collar.** -/
theorem arc_room (hαβ : α ≤ β) {F : Set ℂ} (hF : IsClosed F) (h : ∀ x ∈ Icc α β, cis x ∉ F) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧ Disjoint (arcK α β ε) F := by
  have hc : Continuous cis := by unfold cis; fun_prop
  obtain ⟨δ, hδ, hs⟩ := (isCompact_Icc (a := α) (b := β)).image hc |>.exists_cthickening_subset_open hF.isOpen_compl (by
    rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num), min_le_right _ _, disjoint_left.2 ?_⟩
  rintro _ ⟨p, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ hz
  have l1 := min_le_left (δ / 2) (1 / 2 : ℝ)
  have hm : (projIcc α β hαβ p.2 : ℝ) ∈ Icc α β := (projIcc α β hαβ p.2).2
  refine hs (mem_cthickening_of_dist_le _ (cis (projIcc α β hαβ p.2 : ℝ)) δ _ ⟨_, hm, rfl⟩ ?_) hz
  have h5 : |p.2 - (projIcc α β hαβ p.2 : ℝ)| ≤ δ / 2 := by
    rw [coe_projIcc, abs_le]
    rcases le_total p.2 α with h | h
    · rw [min_eq_right (h.trans hαβ), max_eq_left h]; constructor <;> linarith
    rcases le_total p.2 β with h' | h'
    · rw [min_eq_right h', max_eq_right h]; constructor <;> linarith
    · rw [min_eq_left h', max_eq_right hαβ]; constructor <;> linarith
  have e : plr p - cis (projIcc α β hαβ p.2 : ℝ) = ((p.1 - 1 : ℝ) : ℂ) * cis p.2 + (cis p.2 - cis (projIcc α β hαβ p.2 : ℝ)) := by
    unfold plr; push_cast; ring
  rw [dist_eq_norm, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, ncis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have := (cis_lip p.2 (projIcc α β hαβ p.2 : ℝ)).trans h5
  linarith

/-- **A collar off the whole trace.** -/
theorem exists_collar (hA : AllGen W) (hl : Tendsto (radialTip W) atTop (𝓝 0)) {θ₁ θ₂ : ℝ → ℝ} (h₁ : ∀ T : ℝ≥0, IsChar W 0 T θ₁)
    (h₂ : ∀ T : ℝ≥0, IsChar W 0 T θ₂) (h12 : θ₁ 0 ≤ θ₂ 0) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧ (∀ t, radialTip W t ∉ arcK (θ₁ 0) (θ₂ 0) ε) ∧ ∀ t, arcN (θ₁ 0) (θ₂ 0) ε ⊆ radialDomain W t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 4 by rw [norm_zero]; norm_num)))
  let F : Set ℂ := radialTip W '' Icc 0 T ∪ closedBall 0 (1 / 4)
  have hF : IsClosed F := (isCompact_Icc.image hA.tip0).isClosed.union isClosed_closedBall
  obtain ⟨ε, h0, h1, h2⟩ := arc_room h12 hF fun x hx => by
    rintro (h | h)
    · exact (arc_free hA (h₁ T) (h₂ T) hx).1 h
    · rw [mem_closedBall_zero_iff, ncis] at h; norm_num at h
  have ht : ∀ t, radialTip W t ∈ F := fun t => by
    rcases le_total t T with h | h
    · exact Or.inl ⟨t, ⟨bot_le, h⟩, rfl⟩
    · exact Or.inr (mem_closedBall_zero_iff.2 (hT t h).le)
  have hoff : ∀ t, radialTip W t ∉ arcK (θ₁ 0) (θ₂ 0) ε := fun t h => disjoint_left.1 h2 h (ht t)
  refine ⟨ε, h0, h1, hoff, fun t => ?_⟩
  have hND : arcN (θ₁ 0) (θ₂ 0) ε ⊆ D \ radialTip W '' Icc 0 t := fun z hz => ⟨arcN_D (by linarith) hz, by
    rintro ⟨s, -, rfl⟩; exact hoff s (arcN_sub _ _ _ hz)⟩
  obtain ⟨-, N, hN, hNd⟩ := arc_free hA (h₁ t) (h₂ t) ⟨le_rfl, h12⟩
  have hc : Tendsto (fun r : ℝ => plr (r, θ₁ 0)) (𝓝[<] 1) (𝓝 (cis (θ₁ 0))) := by
    have h3 : Continuous fun r : ℝ => plr (r, θ₁ 0) := continuous_plr.comp (by fun_prop)
    have h4 := (h3.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa [plr] using h4
  obtain ⟨r, hr1, hr2⟩ := ((hc.eventually hN).and (Ioo_mem_nhdsLT (show 1 - ε < 1 by linarith))).exists
  have hz : plr (r, θ₁ 0) ∈ arcN (θ₁ 0) (θ₂ 0) ε := ⟨(r, θ₁ 0), ⟨hr2, by constructor <;> simp only <;> linarith⟩, rfl⟩
  have hzd := hNd ⟨hr1, arcN_D (by linarith) hz⟩
  have hU := (hA.gen0 t).2.2.2.2.2
  rw [hU] at hzd ⊢
  rw [connectedComponentIn_eq hzd]
  exact (arcN_conn _ _ _).subset_connectedComponentIn hz hND

/-! ### The images of the collar stay away from the driver -/

/-- A path whose speed is at most `M` far from `c` stays far from `c` for a short time. -/
theorem stay {f : ℝ → ℂ} {δ M A : ℝ} {c : ℂ} (hc : ContinuousOn f (Icc 0 δ)) (hM : 0 ≤ M)
    (hd : ∀ r ∈ Icc 0 δ, A ≤ ‖f r - c‖ → ∃ f', HasDerivWithinAt f f' (Icc 0 δ) r ∧ ‖f'‖ ≤ M) (h0 : A + M * δ < ‖f 0 - c‖) :
    ∀ r ∈ Icc 0 δ, A < ‖f r - c‖ := by
  by_contra! hno
  obtain ⟨r, hr, hrA⟩ := hno
  have hcn : ContinuousOn (fun r => ‖f r - c‖) (Icc 0 δ) := (hc.sub continuousOn_const).norm
  let S := {r ∈ Icc 0 δ | ‖f r - c‖ ≤ A}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset (hcn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hs := hS.sInf_mem ⟨r, hr, hrA⟩
  set s := sInf S
  have hδ : 0 ≤ δ := hr.1.trans hr.2
  have hlt : ∀ u ∈ Ico 0 s, A < ‖f u - c‖ := fun u hu => by
    by_contra! h
    exact absurd (csInf_le hS.bddBelow (show u ∈ S from ⟨⟨hu.1, hu.2.le.trans hs.1.2⟩, h⟩)) (not_le.2 hu.2)
  have h1 : ‖f s - f 0‖ ≤ M * (s - 0) := by
    have hcs : ContinuousOn f (Icc 0 s) := hc.mono (Icc_subset_Icc_right hs.1.2)
    choose! f' hf' using hd
    refine norm_image_sub_le_of_norm_deriv_right_le_segment (f' := f') hcs (fun u hu => ?_) (fun u hu => ?_) s ⟨hs.1.1, le_rfl⟩
    · have hu' : u ∈ Icc 0 δ := ⟨hu.1, hu.2.le.trans hs.1.2⟩
      exact (hf' u hu' (hlt u hu).le).1.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE (hu.2.trans_le hs.1.2)) (Icc_subset_Icc_left hu.1))
    · exact (hf' u ⟨hu.1, hu.2.le.trans hs.1.2⟩ (hlt u hu).le).2
  have h2 : ‖f 0 - c‖ ≤ ‖f s - c‖ + ‖f s - f 0‖ := by
    have := norm_sub_le (f s - c) (f s - f 0)
    rwa [show f s - c - (f s - f 0) = f 0 - c by ring] at this
  have h3 : M * (s - 0) ≤ M * δ := mul_le_mul_of_nonneg_left (by linarith [hs.1.2]) hM
  linarith [hs.2]

theorem speed {y : ℂ} (hy : y ∈ D) {w η : ℝ} (hη : 0 < η) (h : η ≤ ‖y - cis w‖) : ‖y * radQ (y * cis (-w))‖ ≤ 2 / η := by
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  have hc : cis w * cis (-w) = 1 := by unfold cis; rw [← Complex.exp_add]; simp
  have h1 : ‖1 - y * cis (-w)‖ = ‖y - cis w‖ := by
    rw [show 1 - y * cis (-w) = -((y - cis w) * cis (-w)) by rw [sub_mul, hc]; ring, norm_neg, norm_mul, ncis, mul_one]
  have h2 : ‖1 + y * cis (-w)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, ncis, mul_one]; linarith
  unfold radQ
  rw [norm_mul, norm_div, h1]
  calc ‖y‖ * (‖1 + y * cis (-w)‖ / ‖y - cis w‖) ≤ 1 * (2 / η) := by gcongr
    _ = 2 / η := one_mul _

/-- **The images of the collar stay away from the driver**, uniformly up to a finite time. -/
theorem barrier (hA : AllGen W) (hoff : ∀ t, radialTip W t ∉ arcK α β ε) (hdom : ∀ t, arcN α β ε ⊆ radialDomain W t) (T : ℝ≥0) :
    ∃ R > 0, ∀ s ≤ T, ∀ z ∈ arcN α β ε, R ≤ ‖radialMap W s z - cis (W s)‖ := by
  have hW := hA.cont
  let p : Set ℝ≥0 → Prop := fun S => ∃ R > 0, ∀ s ∈ S, ∀ z ∈ arcN α β ε, R ≤ ‖radialMap W s z - cis (W s)‖
  suffices h : p (Icc 0 T) by
    obtain ⟨R, hR, h⟩ := h; exact ⟨R, hR, fun s hs => h s ⟨bot_le, hs⟩⟩
  refine isCompact_Icc.induction_on (p := p) ⟨1, one_pos, fun s hs => hs.elim⟩ (fun S S' h ⟨R, hR, h'⟩ => ⟨R, hR, fun s hs => h' s (h hs)⟩)
    (fun S S' ⟨R, hR, h⟩ ⟨R', hR', h'⟩ => ⟨min R R', lt_min hR hR', fun s hs z hz => hs.elim (fun hs => (min_le_left _ _).trans (h s hs z hz))
      fun hs => (min_le_right _ _).trans (h' s hs z hz)⟩) fun t _ => ?_
  -- at the time `t`
  have hg := hA.gen0 t
  obtain ⟨η, hη, h5⟩ : ∃ η > 0, ∀ z ∈ arcN α β ε, 5 * η ≤ ‖radialMap W t z - cis (W t)‖ := by
    have hcl : cis (W t) ∈ closure D := RadSew.mem_closure_D_cis _
    have h1 : ∀ᶠ y in 𝓝[closure D] (cis (W t)), radialInv W t y ∈ (arcK α β ε)ᶜ :=
      (hg.1 _ hcl).eventually_mem ((isCompact_arcK _ _ _).isClosed.isOpen_compl.mem_nhds (hoff t))
    obtain ⟨e, he, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨e / 5, by positivity, fun z hz => ?_⟩
    by_contra! h3
    have hzd := hdom t hz
    obtain ⟨y, hy, rfl⟩ := hg.2.2.1.surjOn hzd
    rw [hg.2.2.2.1.1 hy] at h3
    exact h2 ⟨by rw [mem_ball, dist_eq_norm]; linarith, subset_closure hy⟩ (arcN_sub _ _ _ hz)
  set c := cis (W t)
  have hcW : Continuous fun s : ℝ≥0 => cis (W s) := (show Continuous cis by unfold cis; fun_prop).comp hW
  obtain ⟨e, he, hnear⟩ := Metric.eventually_nhds_iff.1 (hcW.continuousAt.eventually (ball_mem_nhds c hη) : ∀ᶠ s in 𝓝 t, cis (W s) ∈ ball c η)
  let δ := min (e / 2) (η ^ 2 / 2)
  have hδ : 0 < δ := lt_min (half_pos he) (by positivity)
  have d1 : δ ≤ e / 2 := min_le_left _ _
  have d2 : δ ≤ η ^ 2 / 2 := min_le_right _ _
  have hMδ : 1 / η * δ ≤ η / 2 := by
    calc 1 / η * δ ≤ 1 / η * (η ^ 2 / 2) := by gcongr
      _ = η / 2 := by field_simp
  refine ⟨ball t δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ), 2 * η, by positivity, fun s hs z hz => ?_⟩
  have hst : |(s : ℝ) - t| < δ := by rwa [mem_ball, NNReal.dist_eq] at hs
  -- one solution for all times near `t`
  obtain ⟨y, hy⟩ := hdom (t + 1 + s) hz
  have hread : ∀ u : ℝ≥0, u ≤ t + 1 + s → radialMap W u z = y u := fun u hu => N21_3.radialMap_eq_of_le hy hu
  have htle : t ≤ t + 1 + s := by rw [add_assoc]; exact le_self_add
  have h50 := h5 z hz
  rw [hread t htle] at h50
  rw [hread s le_add_self]
  have hyc : ContinuousOn y (Icc 0 ((t + 1 + s : ℝ≥0) : ℝ)) := fun u hu => (hy.2.2 u hu).continuousWithinAt
  have hsp : ∀ v : ℝ≥0, v ≤ t + 1 + s → |(v : ℝ) - t| ≤ δ → 3 * η ≤ ‖y v - c‖ → ‖y v * radQ (y v * cis (-W v))‖ ≤ 1 / η := fun v hv hvt h => by
    have h1 : ‖cis (W v) - c‖ < η := by
      have := hnear (y := v) (by rw [NNReal.dist_eq]; linarith)
      rwa [mem_ball, dist_eq_norm] at this
    have h2 : 2 * η ≤ ‖y v - cis (W v)‖ := by
      have := norm_sub_le (y v - cis (W v)) (c - cis (W v))
      rw [sub_sub_sub_cancel_right, norm_sub_rev c] at this
      linarith
    refine (speed (hy.2.1 ⟨v.2, hv⟩) (by positivity) h2).trans (le_of_eq ?_)
    field_simp
  have hfin : 3 * η < ‖y s - c‖ := by
    rcases le_total t s with hts | hts
    · have hd0 : (0 : ℝ) ≤ s - t := sub_nonneg.2 hts
      have hmem : ∀ r ∈ Icc (0 : ℝ) (s - t), (t : ℝ) + r ∈ Icc (0 : ℝ) ((t + 1 + s : ℝ≥0) : ℝ) := fun r hr => by
        push_cast; exact ⟨by linarith [hr.1, t.2], by linarith [hr.2, t.2]⟩
      have := stay (f := fun r : ℝ => y (t + r)) (δ := (s : ℝ) - t) (M := 1 / η) (A := 3 * η) (c := c)
        (hyc.comp (by fun_prop) hmem) (by positivity) (fun r hr hA => ⟨y (t + r) * radQ (y (t + r) * cis (-W ((t : ℝ) + r).toNNReal)), ?_, ?_⟩) ?_ (s - t) ⟨hd0, le_rfl⟩
      · rwa [add_sub_cancel] at this
      · have h1 := (hy.2.2 _ (hmem r hr)).scomp r ((hasDerivAt_id r).const_add (t : ℝ)).hasDerivWithinAt (s := Icc 0 ((s : ℝ) - t)) hmem
        rwa [one_smul] at h1
      · have h2 : ((((t : ℝ) + r).toNNReal : ℝ≥0) : ℝ) = t + r := Real.coe_toNNReal _ (hmem r hr).1
        have := hsp ((t : ℝ) + r).toNNReal (by rw [← NNReal.coe_le_coe, h2]; exact (hmem r hr).2) (by
          rw [h2, add_sub_cancel_left, abs_of_nonneg hr.1]; rw [abs_of_nonneg hd0] at hst; linarith [hr.2]) (by rw [h2]; exact hA)
        rwa [h2] at this
      · simp only [add_zero]
        rw [abs_of_nonneg hd0] at hst
        have : 1 / η * ((s : ℝ) - t) ≤ 1 / η * δ := by gcongr
        linarith
    · have hd0 : (0 : ℝ) ≤ t - s := sub_nonneg.2 hts
      have hmem : ∀ r ∈ Icc (0 : ℝ) (t - s), (t : ℝ) - r ∈ Icc (0 : ℝ) ((t + 1 + s : ℝ≥0) : ℝ) := fun r hr => by
        push_cast; exact ⟨by linarith [hr.2, s.2], by linarith [hr.1, s.2]⟩
      have := stay (f := fun r : ℝ => y (t - r)) (δ := (t : ℝ) - s) (M := 1 / η) (A := 3 * η) (c := c)
        (hyc.comp (by fun_prop) hmem) (by positivity) (fun r hr hA => ⟨(-1 : ℝ) • (y (t - r) * radQ (y (t - r) * cis (-W ((t : ℝ) - r).toNNReal))), ?_, ?_⟩) ?_ (t - s) ⟨hd0, le_rfl⟩
      · rwa [sub_sub_cancel] at this
      · exact (hy.2.2 _ (hmem r hr)).scomp r ((hasDerivAt_id r).const_sub (t : ℝ)).hasDerivWithinAt (s := Icc 0 ((t : ℝ) - s)) hmem
      · have h2 : ((((t : ℝ) - r).toNNReal : ℝ≥0) : ℝ) = t - r := Real.coe_toNNReal _ (hmem r hr).1
        have := hsp ((t : ℝ) - r).toNNReal (by rw [← NNReal.coe_le_coe, h2]; exact (hmem r hr).2) (by
          rw [h2, sub_sub_cancel_left, abs_neg, abs_of_nonneg hr.1]; rw [abs_sub_comm, abs_of_nonneg hd0] at hst; linarith [hr.2]) (by rw [h2]; exact hA)
        rw [h2] at this
        rwa [norm_smul, norm_neg, norm_one, one_mul]
      · simp only [sub_zero]
        rw [abs_sub_comm, abs_of_nonneg hd0] at hst
        have : 1 / η * ((t : ℝ) - s) ≤ 1 / η * δ := by gcongr
        linarith
  have h1 : ‖cis (W s) - c‖ < η := by
    have := hnear (y := s) (by rw [NNReal.dist_eq]; linarith)
    rwa [mem_ball, dist_eq_norm] at this
  have h2 := norm_sub_le (y s - cis (W s)) (c - cis (W s))
  rw [sub_sub_sub_cancel_right, norm_sub_rev c] at h2
  linarith

end IGBlueprint.Lib.N72_0Fin.Loj
