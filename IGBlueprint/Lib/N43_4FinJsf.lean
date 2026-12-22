import IGBlueprint.Lib.N43_4FinJcm
import InteractingSLE.Spec.Sec7.Lemma77RealTip

/-!
# Node 43.4: the seed is off the hull at the time of a contact

`seed_free`: let `c` be a real contact of a stage at a time `t₀`, and let the contacts before `t₀` accumulate at `t₀`. A connected set of the
half-plane which does not meet the first part of the stage and has `c` in its closure is off the hull at the time `t₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open QuantumZipper (fwdMapInv fwdHull)
open InteractingSLE (fillH)

variable {a : Stage} {T t₀ : ℝ≥0} {v : ℂ} {c : ℝ}

theorem drv_of (hW : Continuous a.W) (hW0 : a.W 0 = 0) : Continuous a.toDrive.realDriver ∧ a.toDrive.realDriver 0 = 0 := by
  refine ⟨hW.comp continuous_real_toNNReal, ?_⟩
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero, hW0]

theorem track_cpt (hg : a.generated) (r t : ℝ≥0) : IsCompact (a.η '' Icc r t) := isCompact_Icc.image (N4_3Start.eta_continuous hg)

/-- Off the hull and off the filled trace is the same. -/
theorem free_iff (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hT : (T : ℝ≥0∞) < a.life) :
    v ∈ H \ fwdHull a.toDrive.realDriver T ↔ v ∈ H \ fillH (a.η '' Icc 0 T) := by
  have hcl := (track_cpt hg 0 T).isClosed
  refine Iff.trans ?_ (InteractingSLE.HalfPlaneSep.mem_H_diff_fillH_of_isClosed hcl).symm
  constructor
  · intro h
    refine ⟨⟨h.1, cut_off hg hT h⟩, fun hb => ?_⟩
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    obtain ⟨K, -, hKc, hKs, hvK, y, hyK, hy⟩ := cut_join hg hW hW0 hT h M
    have := hM (hKc.isPreconnected.subset_connectedComponentIn hvK hKs hyK)
    rw [mem_closedBall_zero_iff] at this
    exact absurd hy (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    obtain ⟨M, hM⟩ := (track_cpt hg 0 T).isBounded.subset_closedBall 0
    obtain ⟨y, hy, hyM⟩ : ∃ y ∈ connectedComponentIn (H \ a.η '' Icc 0 T) v, M < ‖y‖ := by
      by_contra hcon
      push Not at hcon
      exact h2 ((isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset fun y hy => mem_closedBall_zero_iff.2 (hcon y hy))
    exact cut_free_of hg hW hT isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn h1) hy hM hyM

/-- A small set near a real point does not surround a point outside its ball. -/
theorem free_small {F : Set ℂ} (hF : IsCompact F) {ε : ℝ} (hFc : F ⊆ ball (c : ℂ) ε) (hv : v ∈ H) (hvc : ε ≤ dist v c) : v ∈ H \ fillH F := by
  have hv0 : 0 < v.im := hv
  let L : Set ℂ := (fun s : ℝ => (c : ℂ) + (s : ℂ) * (v - c)) '' Ici 1
  have hL : IsPreconnected L := (convex_Ici (1 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hd : ∀ s : ℝ, 1 ≤ s → dist ((c : ℂ) + (s : ℂ) * (v - c)) c = s * dist v c := fun s hs => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hpos : 0 < dist v c := dist_pos.2 fun e => by rw [e] at hv0; simp at hv0
  have hsub : L ⊆ H \ F := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : (1 : ℝ) ≤ s := hs
    refine ⟨?_, fun h => ?_⟩
    · show 0 < ((c : ℂ) + (s : ℂ) * (v - c)).im
      simp; positivity
    · have h1 : dist ((c : ℂ) + (s : ℂ) * (v - c)) c < ε := hFc h
      rw [hd s hs'] at h1
      nlinarith
  have hub : ¬ Bornology.IsBounded L := fun hb => by
    obtain ⟨M, hM⟩ := hb.subset_closedBall (c : ℂ)
    have h1 : (1 : ℝ) ≤ 1 + (|M| + 1) / dist v c := by
      have : 0 ≤ (|M| + 1) / dist v c := by positivity
      linarith
    have h2 := hM ⟨_, h1, rfl⟩
    rw [mem_closedBall, hd _ h1, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at h2
    linarith [le_abs_self M]
  refine InteractingSLE.HalfPlaneSep.subset_H_diff_fillH_of_not_isBounded hF.isClosed hL hub hsub ⟨1, self_mem_Ici, by simp⟩

/-- A later point of the trace is a limit of points off the hull. -/
theorem later_closure (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {r t : ℝ≥0} (hrt : r < t) (ht : (t : ℝ≥0∞) < a.life) :
    a.η t ∈ closure (H \ fwdHull a.toDrive.realDriver r) := by
  obtain ⟨S, V, γ, hr, hV, hV0, hγ, hVE, hγE⟩ := N4_6Zip.exists_global_prefix hg hW hW0 ht
  have ht0 : (0 : ℝ) < t := (NNReal.coe_nonneg r).trans_lt (NNReal.coe_lt_coe.2 hrt)
  have hinv : fwdMapInv V t = a.unzip t := InteractingSLE.fwdMapInv_eq_of_eqOn t.coe_nonneg hr hVE
  have h1 := hγ.tendsto_fwdMapInv_tip hV hV0 ht0.le
  have h2 : γ t = a.η t := by rw [hγE ⟨t.coe_nonneg, hr.le⟩]; show a.η (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  rw [hinv, h2] at h1
  have hne : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [InteractingSLE.closure_H]; show (0 : ℝ) ≤ (0 : ℂ).im; simp)
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h3 : a.unzip t z ∈ a.unzip t '' H := ⟨z, hz, rfl⟩
  have hd := drv_of hW hW0
  rw [show a.unzip t '' H = H \ fwdHull a.toDrive.realDriver t from QuantumZipper.RS.image_fwdMapInv_H hd.1 hd.2 t.coe_nonneg] at h3
  exact ⟨h3.1, fun h => h3.2 ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 hrt.le))⟩⟩

/-- **The seed is off the hull at the time of the contact.** -/
theorem seed_free (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hi : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life})
    (h0 : volume {x : ℝ | realPt x ∈ a.path.trace} = 0) (ht : (t₀ : ℝ≥0∞) < a.life) (ht0 : 0 < t₀) (hc : a.η t₀ = c)
    (hac : ∀ r < t₀, ∃ r' ∈ Ioo r t₀, (a.η r').im = 0) {Q : Set ℂ} (hQ : IsPreconnected Q) (hQs : Q ⊆ H \ a.η '' Icc 0 t₀) (hvQ : v ∈ Q)
    (hcQ : (c : ℂ) ∈ closure Q) : v ∈ H \ fwdHull a.toDrive.realDriver t₀ := by
  have hη := N4_3Start.eta_continuous hg
  have hl : ∀ r ≤ t₀, (r : ℝ≥0∞) < a.life := fun r hr => (ENNReal.coe_le_coe.2 hr).trans_lt ht
  -- off the hull at each earlier contact
  have hA : ∀ r < t₀, v ∈ H \ fwdHull a.toDrive.realDriver r := by
    intro r hr
    have hcr : (c : ℂ) ∉ a.η '' Icc 0 r := by
      rintro ⟨s, hs, e⟩
      have := hi (hl s (hs.2.trans hr.le)) ht (e.trans hc.symm)
      exact absurd (this ▸ hs.2) (not_le.2 hr)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (track_cpt hg 0 r).isClosed.isOpen_compl _ hcr
    -- a time in the half-plane, near the contact
    obtain ⟨s, hs, hsb⟩ : ∃ s < t₀, r < s ∧ ∀ u ∈ Icc s t₀, a.η u ∈ ball (c : ℂ) ε := by
      have h1 : ∀ᶠ u in 𝓝 t₀, a.η u ∈ ball (c : ℂ) ε := hη.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hc]; exact mem_ball_self hε))
      obtain ⟨l, u', hu', hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht0⟩ ⟨t₀ + 1, lt_add_of_pos_right _ one_pos⟩).1 h1
      obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hu'.1 hr)
      exact ⟨s, hs2, (le_max_right _ _).trans_lt hs1, fun u hu => hsub ⟨((le_max_left _ _).trans_lt hs1).trans_le hu.1, hu.2.trans_lt hu'.2⟩⟩
    obtain ⟨r', hr', hrH⟩ : ∃ r' ∈ Icc s t₀, a.η r' ∈ H := by
      by_contra hcon
      push Not at hcon
      have hre : ∀ u ∈ Icc s t₀, a.η u = ((a.η u).re : ℂ) := fun u hu => by
        have h1 : 0 ≤ (a.η u).im := hg.2.1 u (hl u hu.2).le
        have h2 : ¬ 0 < (a.η u).im := hcon u hu
        exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
      have hcon' : IsPreconnected ((fun u => (a.η u).re) '' Icc s t₀) :=
        isPreconnected_Icc.image _ (Complex.continuous_re.comp hη).continuousOn
      have hne : (a.η s).re ≠ (a.η t₀).re := fun e => by
        refine hs.ne (hi (hl s hs.le) ht ?_)
        rw [hre s ⟨le_rfl, hs.le⟩, hre t₀ ⟨hs.le, le_rfl⟩, e]
      have h3 := hcon'.ordConnected.uIcc_subset ⟨s, ⟨le_rfl, hs.le⟩, rfl⟩ ⟨t₀, ⟨hs.le, le_rfl⟩, rfl⟩
      have h4 : volume (uIcc (a.η s).re (a.η t₀).re) = 0 := by
        refine measure_mono_null (h3.trans ?_) h0
        rintro _ ⟨u, hu, rfl⟩
        have h5 := N42_1Fin.mem_path hg u
        rw [hre u hu] at h5; exact h5
      rw [uIcc, Real.volume_Icc, ENNReal.ofReal_eq_zero] at h4
      have h6 : (a.η s).re ⊔ (a.η t₀).re - (a.η s).re ⊓ (a.η t₀).re = |(a.η t₀).re - (a.η s).re| := max_sub_min_eq_abs _ _
      rw [h6] at h4
      exact hne (sub_eq_zero.1 (abs_nonpos_iff.1 h4)).symm
    have hr'l : r < r' := hsb.1.trans_le hr'.1
    have h1 := later_closure hg hW hW0 hr'l (hl r' hr'.2)
    set D : Set ℂ := ball (c : ℂ) ε ∩ H with hD
    have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
    have hDs : D ⊆ H \ a.η '' Icc 0 r := fun z hz => ⟨hz.2, hb hz.1⟩
    have hDo : IsOpen D := isOpen_ball.inter N1_2.isOpen_H
    obtain ⟨y, hyD, hyh⟩ := mem_closure_iff.1 h1 D hDo ⟨hsb.2 r' hr', hrH⟩
    obtain ⟨x, hxb, hxQ⟩ := mem_closure_iff.1 hcQ (ball (c : ℂ) ε) isOpen_ball (mem_ball_self hε)
    have hQr : Q ⊆ H \ a.η '' Icc 0 r := fun z hz => ⟨(hQs hz).1, fun h => (hQs hz).2 (image_mono (Icc_subset_Icc_right hr.le) h)⟩
    have hU : IsPreconnected (Q ∪ D) := hQ.union x hxQ ⟨hxb, (hQs hxQ).1⟩ hDc
    exact cut_conn_of hg (hl r hr.le) hU (union_subset hQr hDs) (Or.inr hyD) hyh (Or.inl hvQ)
  -- the last piece is small
  have hvH : v ∈ H := (hQs hvQ).1
  have hε : 0 < dist v c := dist_pos.2 fun e => by
    have h1 : 0 < v.im := hvH
    rw [e] at h1; simp at h1
  obtain ⟨r, hr, hrr, hrb⟩ : ∃ r < t₀, (a.η r).im = 0 ∧ a.η '' Icc r t₀ ⊆ ball (c : ℂ) (dist v c) := by
    have h1 : ∀ᶠ u in 𝓝 t₀, a.η u ∈ ball (c : ℂ) (dist v c) :=
      hη.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hc]; exact mem_ball_self hε))
    obtain ⟨l, u', hu', hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht0⟩ ⟨t₀ + 1, lt_add_of_pos_right _ one_pos⟩).1 h1
    obtain ⟨r, hr, hr'⟩ := hac l hu'.1
    refine ⟨r, hr.2, hr', ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hsub ⟨hr.1.trans_le hu.1, hu.2.trans_lt hu'.2⟩
  have h1 := (free_iff hg hW hW0 (hl r hr.le)).1 (hA r hr)
  have h2 := free_small (track_cpt hg r t₀) hrb hvH le_rfl
  have h3 := InteractingSLE.Sec7.H_diff_fillH_inter_subset_of_real (track_cpt hg 0 r) (track_cpt hg r t₀) (fun y hy => ?_) h1 h2
  · rw [← image_union, Icc_union_Icc_eq_Icc zero_le hr.le] at h3
    exact (free_iff hg hW hW0 ht).2 h3
  · obtain ⟨⟨s, hs, rfl⟩, s', hs', e⟩ := hy
    have := hi (hl s' hs'.2) (hl s (hs.2.trans hr.le)) e
    subst this
    rw [le_antisymm hs.2 hs'.1]; exact hrr

end IGBlueprint.Lib.N43_4Fin
