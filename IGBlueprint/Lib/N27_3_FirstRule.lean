import IGBlueprint.Lib.N27_3_Transport
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_3_ForceBounds
import IGBlueprint.Lib.N27_3_OneWitness
import IGBlueprint.Lib.N15_3Pole
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N27_1_FamilyStages
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_StageOrder

/-!
# Node 27.3: the contact rule at a first arrival

A first arrival of two interior rays is cut out by a clear pair in a small rational disk, where the
joint comparison carries both rays to a pair of boundary passages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- A gate line meets the point at infinity only at its end. -/
theorem ae_line_poleEnd {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) :
    ∀ᵐ h ∂b.law, N15_3P.PoleEnd (b.line k x θ h) := by
  obtain ⟨η, ζ, hF, hL⟩ := ae_line_flow hk hb x θ
  have hm := N42_1WordField.steps_mean_spec hb
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
      (ContinuousOn.locallyIntegrableOn
        (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
        QuantumZipper.isOpen_H.measurableSet)
  filter_upwards [hL, N5_2.ae_continuousOn hF,
    N5_2.ae_transient hk.1 (N5_2.word_ordered b k x θ) hF] with h e hc ht
  have hr : N5_2.Regular (η h) (ζ h) := ⟨hc, ht⟩
  rw [e, N5_2.completedTrace_eq]
  change N15_3P.PoleEnd (Curve.ofRaw (N5_2.rawOf (N5_2.ctFun (η h) (ζ h))))
  have hp (v : unitInterval) :
      N5_2.rawOf (N5_2.ctFun (η h) (ζ h)) v = N5_2.ctFun (η h) (ζ h) v :=
    N1_2.ofFun_spec (N5_2.continuousOn_ctFun hr) v
  have hfin : ∀ z : ℂ, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  have hlt : ∀ u : ℝ, u < 1 → N5_2.ctFun (η h) (ζ h) u ≠ pole := fun u hu => by
    simp only [N5_2.ctFun, if_pos hu]; exact hfin _
  by_cases hζ : ζ h = ⊤
  · refine N15_3P.poleEnd_ofRaw ?_ ?_ fun v hv => ?_
    · rw [hp]; exact hlt 0 zero_lt_one
    · rw [hp]
      show N5_2.ctFun (η h) (ζ h) 1 = pole
      simp [N5_2.ctFun, hζ]
    · rw [hp]; exact hlt v hv
  · intro t ht hpt
    have hmem : (Curve.ofRaw (N5_2.rawOf (N5_2.ctFun (η h) (ζ h)))).run t ∈
        (Curve.ofRaw (N5_2.rawOf (N5_2.ctFun (η h) (ζ h)))).trace :=
      ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    rw [N19_2.trace_ofRaw, hpt] at hmem
    obtain ⟨v, hv⟩ := hmem
    rw [hp] at hv
    unfold N5_2.ctFun at hv
    split_ifs at hv
    · exact hfin _ hv
    · exact hfin _ hv

theorem continuousOn_boundaryPassage {k θ : ℝ} {c : Curve} (hc : N15_3P.PoleEnd c) :
    ContinuousOn (boundaryPassage k θ c).pos (boundaryPassage k θ c).I := by
  show ContinuousOn (value ∘ c.run) (Ioo (0 : ℝ) 1)
  intro t ht
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hc t ⟨ht.1.le, ht.2⟩)
  have h1 : ContinuousAt value (c.run t) := by
    rw [← hz]; exact N1_1.continuousAt_value z
  exact (h1.comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt

theorem isConnected_compl_disk (c : ℂ) {r : ℝ} (hr : 0 < r) : IsConnected (ball c r)ᶜ := by
  have h : (ball c r)ᶜ
      = (fun p : ℝ × ℝ => c + p.1 * Complex.exp (p.2 * Complex.I)) '' (Ici r ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      refine ⟨(‖x - c‖, (x - c).arg), ⟨?_, mem_univ _⟩, ?_⟩
      · rw [mem_Ici, ← dist_eq_norm]
        exact not_lt.1 hx
      · simp only [Complex.norm_mul_exp_arg_mul_I]
        ring
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht' : r ≤ t := ht
      rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr.le.trans ht')]
      exact not_lt.2 ht'
  rw [h]
  refine (isConnected_Ici.prod isConnected_univ).image _ ?_
  exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
    c + p.1 * Complex.exp (p.2 * Complex.I)).continuousOn

def diskWin (c : ℂ) (r : ℝ) : Window := ⟨ball c r, isOpen_ball⟩

/-- Freshness at an isolated time persists to nearby times. -/
theorem fresh_near {U : Set ℂ} {a : Passage} (ha : Arc U a) {s τ : ℝ} (hsτ : s ≤ τ)
    (h : a.isolatedIn (a.I ∩ Iic τ) s) : ∀ᶠ r in 𝓝 s, a.fresh r := by
  obtain ⟨hloc, _, hiso⟩ := h
  obtain ⟨ρ, hρ, hloca, hinj⟩ := localArc_near hloc
  have hsub : Icc (s-ρ) (s+ρ) ⊆ a.I := fun y hy => by
    obtain ⟨d, hd, hI, _⟩ := hloca y hy
    exact hI ⟨by linarith, by linarith⟩
  have h1 := hiso (Ioo (s-ρ) (s+ρ)) (Ioo_mem_nhds (by linarith) (by linarith))
  have hca : ContinuousAt a.pos s := ha.cont.continuousAt
    (mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hsub)
  filter_upwards [hca.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h1),
    Ioo_mem_nhds (show s - ρ < s by linarith) (show s < s + ρ by linarith)] with r hr hrN
  have hrI : r ∈ Icc (s-ρ) (s+ρ) := Ioo_subset_Icc_self hrN
  refine ⟨hloca r hrI, ⟨hsub hrI, mem_Iic.2 le_rfl⟩, fun N' hN' => ?_⟩
  obtain ⟨O, hOsub, hOo, hrO⟩ := _root_.mem_nhds_iff.1 hN'
  have hK : IsClosed (a.pos '' (Icc (s-ρ) (s+ρ) \ O)) :=
    ((isCompact_Icc.diff hOo).image_of_continuousOn
      (ha.cont.mono (diff_subset.trans hsub))).isClosed
  have hsubset : a.pos '' ((a.I ∩ Iic r) \ N') ⊆
      closure (a.pos '' ((a.I ∩ Iic τ) \ Ioo (s-ρ) (s+ρ))) ∪ a.pos '' (Icc (s-ρ) (s+ρ) \ O) := by
    rintro _ ⟨y, ⟨⟨hyI, hyr⟩, hyN⟩, rfl⟩
    by_cases hy : y ∈ Ioo (s-ρ) (s+ρ)
    · exact Or.inr ⟨y, ⟨Ioo_subset_Icc_self hy, fun h => hyN (hOsub h)⟩, rfl⟩
    · refine Or.inl (subset_closure ⟨y, ⟨⟨hyI, ?_⟩, hy⟩, rfl⟩)
      have hyr' : y ≤ r := hyr
      have h2 : y ≤ s - ρ := by
        by_contra hn
        exact hy ⟨not_le.1 hn, hyr'.trans_lt hrN.2⟩
      show y ≤ τ
      linarith
  intro hmem
  rcases closure_minimal hsubset (isClosed_closure.union hK) hmem with h2 | ⟨y, ⟨hy, hyO⟩, e⟩
  · exact hr h2
  · have := hinj hy hrI e
    exact hyO (this ▸ hrO)

/-- A first arrival is the first arrival of a clear pair in a small disk with rational data. -/
theorem clear_pair {U : Window} {a b : Passage} (ha : Arc (points U) a) (hb : Arc (points U) b)
    {T s t : ℝ} (h : a.firstAt b T s t) {D : Set ℂ} (hD : Dense D) :
    ∃ (c : D) (n : ℕ) (l r m n' T' : ℝ), closedBall (c : ℂ) (1/((n : ℝ)+1)) ⊆ points U ∧
      ClearPair (diskWin c (1/((n : ℝ)+1))) a b l r m n' ∧ s ∈ Ioo l T' ∧ T' < r ∧
      t ∈ Ioo m n' ∧ a.firstAt b T' s t := by
  obtain ⟨hTI, hsT, hiso, hbt, hpos, hdis⟩ := h
  have hsI : s ∈ a.I := hiso.2.1.1
  have htI : t ∈ b.I := hbt.2.1.1
  obtain ⟨za, hza, hane⟩ := ha.tail
  obtain ⟨zb, hzb, hbne⟩ := hb.tail
  set z0 := a.pos s with hz0
  have h0a : 0 < dist z0 za := dist_pos.2 (hane s hsI)
  have h0b : 0 < dist z0 zb := dist_pos.2 (hpos ▸ hbne t htI)
  have hz0U : z0 ∈ points U := ha.mem s hsI
  obtain ⟨ρ0, hρ0, hρU⟩ := Metric.isOpen_iff.1 U.isOpen z0 hz0U
  set ρ := min ρ0 (min (dist z0 za) (dist z0 zb) / 2) with hρdef
  have hρ : 0 < ρ := lt_min hρ0 (by have := lt_min h0a h0b; linarith)
  have hρa : ρ ≤ dist z0 za / 2 :=
    (min_le_right _ _).trans (by have := min_le_left (dist z0 za) (dist z0 zb); linarith)
  have hρb : ρ ≤ dist z0 zb / 2 :=
    (min_le_right _ _).trans (by have := min_le_right (dist z0 za) (dist z0 zb); linarith)
  have far : ∀ (f : ℝ → ℂ) (w : ℂ) (x : ℝ), Tendsto f atBot (𝓝 w) → 0 < dist z0 w → ρ ≤ dist z0 w / 2 →
      ∃ u ≤ x, ρ < dist (f u) z0 := by
    intro f w x hf hw hρw
    have h1 : ∀ᶠ u in atBot, dist (f u) w < dist z0 w / 2 :=
      (tendsto_iff_dist_tendsto_zero.1 hf).eventually (gt_mem_nhds (by linarith))
    obtain ⟨u, hu, hux⟩ := (h1.and (eventually_le_atBot x)).exists
    refine ⟨u, hux, ?_⟩
    have h2 := dist_triangle z0 (f u) w
    rw [dist_comm z0 (f u)] at h2
    linarith
  obtain ⟨u0, hu0s, hu0⟩ := far a.pos za (s-1) hza h0a hρa
  obtain ⟨v0, hv0t, hv0⟩ := far b.pos zb (t-1) hzb h0b hρb
  have hu0I : u0 ∈ a.I := ha.down s hsI (show u0 ≤ s by linarith)
  have hv0I : v0 ∈ b.I := hb.down t htI (show v0 ≤ t by linarith)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ρ/2 by linarith)
  set q : ℝ := 1/((n : ℝ)+1) with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨c, hcD, hc⟩ := hD.exists_dist_lt z0 hq0
  have hz0V : z0 ∈ ball c q := hc
  have hsubρ : closedBall c q ⊆ ball z0 ρ := fun y hy => by
    have h1 : dist y c ≤ q := hy
    have h2 := dist_triangle y c z0
    rw [dist_comm c z0] at h2
    show dist y z0 < ρ
    linarith
  have hVρ : ∀ y ∈ ball c q, dist y z0 < ρ := fun y hy => hsubρ (ball_subset_closedBall hy)
  have hIa : a.I ∈ 𝓝 s := by
    obtain ⟨d, hd, hI, _⟩ := hiso.1
    exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI
  have hIb : b.I ∈ 𝓝 t := by
    obtain ⟨d, hd, hI, _⟩ := hbt.1
    exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI
  have hca : ContinuousAt a.pos s := ha.cont.continuousAt hIa
  have hcb : ContinuousAt b.pos t := hb.cont.continuousAt hIb
  have evA : ∀ᶠ r in 𝓝 s, a.fresh r ∧ a.pos r ∈ ball c q ∧ r ∈ a.I ∧ r < T := by
    filter_upwards [fresh_near ha hsT.le hiso,
      hca.preimage_mem_nhds (isOpen_ball.mem_nhds hz0V), hIa, Iio_mem_nhds hsT] with r h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨η0, hη0, hsubA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 evA
  rw [Real.closedBall_eq_Icc] at hsubA
  set η := min η0 (1/2) with hηdef
  have hη : 0 < η := lt_min hη0 (by norm_num)
  have hη1 : η ≤ 1/2 := min_le_right _ _
  have hIA : Icc (s-η) (s+η) ⊆ Icc (s-η0) (s+η0) :=
    Icc_subset_Icc (by linarith [min_le_left η0 (1/2)]) (by linarith [min_le_left η0 (1/2)])
  have hA : ∀ r ∈ Icc (s-η) (s+η), a.fresh r ∧ a.pos r ∈ ball c q ∧ r ∈ a.I ∧ r < T :=
    fun r hr => hsubA (hIA hr)
  have hl : z0 ∉ a.earlier (s-η) := by
    have h1 := hiso.2.2 (Ioi (s-η)) (Ioi_mem_nhds (by linarith))
    refine fun h => h1 (closure_mono (image_mono ?_) h)
    intro y hy
    have hy2 : y ≤ s-η := hy.2
    exact ⟨⟨hy.1, show y ≤ T by linarith⟩, not_lt.2 hy2⟩
  have hbz : b.pos t = z0 := hpos.symm
  have evB : ∀ᶠ r in 𝓝 t, b.fresh r ∧ b.pos r ∈ ball c q ∧ r ∈ b.I ∧ b.pos r ∉ a.earlier (s-η) := by
    have h1 : (a.earlier (s-η))ᶜ ∈ 𝓝 (b.pos t) := by
      rw [hbz]; exact isClosed_closure.isOpen_compl.mem_nhds hl
    filter_upwards [fresh_near hb le_rfl hbt,
      hcb.preimage_mem_nhds (isOpen_ball.mem_nhds (hbz ▸ hz0V)), hIb,
      hcb.preimage_mem_nhds h1] with r h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨κ0, hκ0, hsubB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 evB
  rw [Real.closedBall_eq_Icc] at hsubB
  set κ := min κ0 (1/2) with hκdef
  have hκ : 0 < κ := lt_min hκ0 (by norm_num)
  have hκ1 : κ ≤ 1/2 := min_le_right _ _
  have hIB : Icc (t-κ) (t+κ) ⊆ Icc (t-κ0) (t+κ0) :=
    Icc_subset_Icc (by linarith [min_le_left κ0 (1/2)]) (by linarith [min_le_left κ0 (1/2)])
  have hB : ∀ r ∈ Icc (t-κ) (t+κ), b.fresh r ∧ b.pos r ∈ ball c q ∧ r ∈ b.I ∧
      b.pos r ∉ a.earlier (s-η) := fun r hr => hsubB (hIB hr)
  set T' := s + η/2 with hT'
  have hT'mem : T' ∈ Icc (s-η) (s+η) := ⟨by linarith, by linarith⟩
  have hT'T : T' ≤ T := (hA T' hT'mem).2.2.2.le
  refine ⟨⟨c, hcD⟩, n, s-η, s+η, t-κ, t+κ, T', ?_, ⟨⟨⟨by linarith, fun r hr => (hA r hr).2.2.1,
    fun r hr => (hA r hr).1⟩, fun r hr => (hA r hr).2.1, u0, hu0I, by linarith, fun h => ?_⟩,
    ⟨⟨by linarith, fun r hr => (hB r hr).2.2.1, fun r hr => (hB r hr).1⟩,
      fun r hr => (hB r hr).2.1, v0, hv0I, by linarith, fun h => ?_⟩, ?_, ?_⟩,
    ⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, by linarith⟩, ?_⟩
  · exact hsubρ.trans ((ball_subset_ball (min_le_left _ _)).trans hρU)
  · exact (hu0.trans (hVρ _ h)).false
  · exact (hv0.trans (hVρ _ h)).false
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hmem
    have hIic : Iic (t-κ) ⊆ b.I := hb.down _ (hB _ ⟨le_rfl, by linarith⟩).2.2.1
    have e : b.I ∩ Iic (t-κ) = Iic (t-κ) := inter_eq_right.2 hIic
    unfold Passage.earlier at hmem
    rw [e] at hmem
    rcases closure_tail (hb.cont.mono hIic) hzb hmem with h1 | ⟨y, hy, hey⟩
    · have h2 := hVρ _ (hA x hx).2.1
      rw [show a.pos x = zb from h1, dist_comm] at h2
      linarith
    · have hyt : y < t := lt_of_le_of_lt (show y ≤ t-κ from hy) (by linarith)
      exact disjoint_left.1 hdis ⟨y, ⟨hIic hy, hyt⟩, hey⟩
        ⟨x, ⟨(hA x hx).2.2.1, (hA x hx).2.2.2.le⟩, rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hmem
    exact (hB x hx).2.2.2 hmem
  · refine ⟨(hA T' hT'mem).2.2.1, by linarith, ⟨hiso.1, ⟨hsI, show s ≤ T' by linarith⟩,
      fun N hN h => hiso.2.2 N hN (closure_mono (image_mono (diff_subset_diff_left
        (inter_subset_inter_right _ (Iic_subset_Iic.2 hT'T)))) h)⟩, hbt, hpos,
      hdis.mono_right (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hT'T)))⟩

/-- Every stage of a sampled ray carries a continuous tip logarithm. -/
theorem sample_logStage {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hk : flowing k) (hfits : b.fits (.flow k 0 0))
    (hSi : RaySample b (.flow k 0 0) P z θ h γ)
    (hExh : Exhausts (around b.U z) (exhauster (around b.U z))) :
    ∀ᵐ x ∂P, ∀ n, N27_1.logStage (exhauster (around b.U z) n) (γ x n) := by
  let p : Seed := .flow k 0 0
  have hp : p.good := by
    refine ⟨hk.1, ?_⟩
    simp [p, Seed.flow]
    linarith [hk.2]
  have hq : p.q < 4 := by simpa [p, Seed.flow] using hk.2
  by_cases htop : b.U = ⊤
  · simp only [RaySample, htop, ↓reduceIte] at hSi
    obtain ⟨_, _, e, heLaw, hseq⟩ := hSi
    have hsrc : ∀ᵐ a ∂p.rayLaw, N29_1.LogProps a ∧ Continuous a.tipLog :=
      (N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)
    have hent : ∀ᵐ q ∂entrance p, N29_1.LogProps q.1 ∧ Continuous q.1.tipLog :=
      ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog)
        measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
    have he : ∀ᵐ x ∂P, N29_1.LogProps (e x) ∧ Continuous (e x).tipLog :=
      ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hent)
    have har : around b.U z = ⊤ := by simp [around, htop]
    filter_upwards [he, hseq] with x hx hs n
    obtain ⟨j, _, hγx⟩ := hs
    change γ x = _ at hγx
    rw [hγx, har]
    exact ⟨e x, j, hx.1, hx.2, rfl⟩
  · simp only [RaySample, htop, ↓reduceIte] at hSi
    obtain ⟨hzU, _, hLaw⟩ := hSi
    set V := around b.U z with hV
    set mV := fun w => b.m (w + z) + θ * p.σ with hmV
    have hprop : properData V mV :=
      N25_1.properData_around hfits.1 hfits.2.1 htop hzU (θ * p.σ)
    have h22 := N25_1.n22_1_hyp p V mV hp hprop
    have hMax : Maximal p V mV (exhauster V) (maximal p V mV) := by
      obtain ⟨J, hJ, _⟩ := h22.2.2.1 (exhauster V) hExh
      exact Classical.epsilon_spec ⟨J, hJ⟩
    have hlev : ∀ n, ∀ᵐ y ∂maximal p V mV, N27_1.logStage (exhauster V n) (y.1 n) := fun n => by
      have h := N27_1.ProperStage hp hq hprop (hExh.1 n).1
      exact ae_of_ae_map (p := fun q => N27_1.logStage (exhauster V n) q.1) (hMax.2.2 n).1
        ((hMax.2.2 n).2.symm ▸ h)
    have hall := ae_all_iff.2 hlev
    exact ae_of_ae_map (p := fun y => ∀ n, N27_1.logStage (exhauster V n) (y.1 n)) hLaw.1
      (hLaw.2.symm ▸ hall)

/-- The two rays of an ordinary pair are almost surely arcs. -/
theorem ae_pair_arc {Ω : Type} [MeasurableSpace Ω] {d : Background} {k : ℝ} {P : Measure Ω}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld d.U} {γ : Ω → Fin 2 → Ray}
    (ho : OrdinaryFamily d k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ m, Arc (points d.U) (Passage.ray d.U (z m) (γ x m) k (θ m)) := by
  obtain ⟨h1, h2, h3⟩ := N25_1.ordinaryFamily_ray_regularity ho N25_1.n22_1_hyp
  obtain ⟨hk, hfits, _, _, hSam, _⟩ := ho
  have h4 : ∀ᵐ x ∂P, ∀ m, ∀ n,
      N27_1.logStage (exhauster (around d.U (z m)) n) (γ x m n) := by
    rw [ae_all_iff]
    intro m
    exact sample_logStage hk hfits (hSam m) (h3 m)
  filter_upwards [h1, h2, h4] with x hr hc hs m
  have hlog := N27_1.ClockLog (N27_1.StageOrder (h3 m) (hc m) (hr m)) (h3 m) (hs m)
  exact arc_ray hlog (hc m) (h3 m) (hr m)

theorem firstRule {k : ℝ} (hk : flowing k) (hj : Joint k)
    (hg : Typical k (fun g => {h | BoundedGap k g h ∧ Outcomes k g h})) : First k := by
  intro Ω _ d P z θ h γ ho
  set E : GatePair → Set HField := fun g => {H | (BoundedGap k g H ∧ Outcomes k g H) ∧
    N15_3P.PoleEnd (g.steps.line k g.x g.α H) ∧ N15_3P.PoleEnd (g.steps.line k g.y g.β H)}
    with hE
  have hT : Typical k E := fun g hgv => by
    filter_upwards [hg g hgv, ae_line_poleEnd hk hgv.1 g.x g.α,
      ae_line_poleEnd hk hgv.1 g.y g.β] with H h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have : Countable D := hDc.to_subtype
  have hJ : ∀ᵐ x ∂P, ∀ i : D × ℕ, closedBall (i.1 : ℂ) (1/((i.2 : ℝ)+1)) ⊆ points d.U →
      let a := fun m => Passage.ray d.U (z m) (γ x m) k (θ m)
      ∀ l r m n T s t, ClearPair (diskWin i.1 (1/((i.2 : ℝ)+1))) (a 0) (a 1) l r m n →
        s ∈ Ioo l T → T < r → t ∈ Ioo m n → (a 0).firstAt (a 1) T s t →
        Packet k E (restrictField (diskWin i.1 (1/((i.2 : ℝ)+1))) (h x)) (a 0) (a 1)
          l r m n T s t := by
    rw [ae_all_iff]
    intro i
    by_cases hi : closedBall (i.1 : ℂ) (1/((i.2 : ℝ)+1)) ⊆ points d.U
    swap
    · exact ae_of_all _ fun x h' => (hi h').elim
    have hr : (0 : ℝ) < 1/((i.2 : ℝ)+1) := by positivity
    have h1 := hj d P z θ h γ ho E hT (diskWin i.1 (1/((i.2 : ℝ)+1)))
      (fun y hy => hi (ball_subset_closedBall hy))
      ((isCompact_closedBall (i.1 : ℂ) _).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (isConnected_compl_disk _ hr)
    filter_upwards [h1] with x hx _
    exact hx
  have harcs := ae_pair_arc ho
  filter_upwards [hJ, harcs] with x hx harc
  intro a T s t hfa
  have h0 : Arc (points d.U) (a 0) := harc 0
  have h1 : Arc (points d.U) (a 1) := harc 1
  obtain ⟨c, n, l, r, m, n', T', hcU, hclear, hs, hr, ht, hfa'⟩ := clear_pair h0 h1 hfa hDd
  obtain ⟨g, H', C, e, f, j, u, v, hgv, hH, hC, -, hu, hv, hFa, hFb, hor⟩ :=
    hx (c, n) hcU l r m n' T' s t hclear hs hr ht hfa'
  obtain ⟨⟨hbd, hout⟩, hp1, hp2⟩ := hH
  have hi : InjOn C.map (points C.cap) := hC.2.2.2.1
  have hsur : s ∈ Ioo u r := ⟨hu.2, hs.2.trans hr⟩
  have htvn : t ∈ Ioo v n' := ⟨hv.2, ht.2⟩
  obtain ⟨δ, La, -⟩ := link_of_follows hi hFa hsur
  obtain ⟨ε, Lb, -⟩ := link_of_follows hi hFb htvn
  have hbound := force_bounds hk e (hbd e _ _ _ hor)
  obtain ⟨hneg, hzero, hposd⟩ := hout e _ _ _ hor
  obtain ⟨-, -, hgt, -, hsig⟩ := hor
  have hab : (a 0).pos s = (a 1).pos t := hfa.2.2.2.2.1
  have hAo : OrdConnected (g.first k H').I := show OrdConnected (Ioo (0 : ℝ) 1) from ordConnected_Ioo
  have hBo : OrdConnected (g.second k H').I :=
    show OrdConnected (Ioo (0 : ℝ) 1) from ordConnected_Ioo
  have hAc : ContinuousOn (g.first k H').pos (g.first k H').I := continuousOn_boundaryPassage hp1
  have hBc : ContinuousOn (g.second k H').pos (g.second k H').I := continuousOn_boundaryPassage hp2
  have hord : ∀ i : Fin 2, Arc (points d.U) (a i) → OrdConnected (a i).I := fun i hi =>
    ⟨fun x _ y hy w hw => hi.down y hy hw.2⟩
  refine rule_of_one (hord 0 h0) h0.cont (hord 1 h1) h1.cont
    (common_signed hk hC La Lb h0 h1 hab hsig) hbound
    (fun hd => common_crosses hk hC La Lb h0 h1 hab (hneg hd).1)
    (fun hd => common_output hk hi La Lb h0 h1 hAo hAc hBo hBc hsig.1.1 hsig.1.2.1 (hzero hd))
    (fun hd => ?_)
  have hmem : (f s, j t) ∈ (g.first k H').gateContacts (g.second k H') :=
    ⟨(hFa.2.2 s hsur).1, hgt, hsig.1.2.2⟩
  obtain ⟨g1, _, g3, _⟩ := hposd hd (f s, j t) hmem
  exact ⟨common_onSide hk hC La Lb h0 h1 hab g1,
    common_noCommon hi La Lb h0 h1 hAo hAc hBo hBc g3⟩

end IGBlueprint.Lib.N27_3
