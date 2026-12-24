import IGBlueprint.Lib.N78_MzjOpg

/-! Node 78.1, `opening`: three parts of the ribbon supply (`Lib/N78_1Opening.lean` of the other group, team/x2, 85702cb5, l. 5588 to 6543, text and names unchanged) -/

section
/-!
# Three parts of `ribbon_supply`

`recordMeasurable`, `refSupport_of_first` (from full support of the chordal law) and `refPaths`.
-/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.CurveMeas.sph_borel

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

/-! ## The record is measurable -/

theorem le_lastTime_iff (c : Curve) (x : Sph) {a : ℝ} (ha : 0 < a) :
    a ≤ lastTime c x ↔ ∃ t : unitInterval, a ≤ (t : ℝ) ∧ c.rep t = x := by
  have hb : BddAbove (c.times x) := ⟨1, fun t ht => ht.1.2⟩
  constructor
  · intro h
    have hne : (c.times x).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      unfold lastTime at h
      rw [hn, Real.sSup_empty] at h
      linarith
    have hc : IsClosed (c.times x) :=
      (N17_2Window.continuous_run c).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := x))
    have hk : IsCompact (c.times x) := isCompact_Icc.of_isClosed_subset hc fun t ht => ht.1
    obtain ⟨hI, hx⟩ := hk.sSup_mem hne
    exact ⟨⟨_, hI⟩, h, by rw [← N1_2.run_eq_rep]; exact hx⟩
  · rintro ⟨t, hat, hx⟩
    exact hat.trans (le_csSup hb ⟨t.2, by rw [N1_2.run_eq_rep]; exact hx⟩)

theorem measurable_lastTime (x : Sph) : Measurable fun c : Curve => lastTime c x := by
  refine measurable_of_Ici fun a => ?_
  rcases le_or_gt a 0 with ha | ha
  · have e : (fun c : Curve => lastTime c x) ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun c => ha.trans (Real.sSup_nonneg fun _ ht => ht.1.1)
    rw [e]
    exact MeasurableSet.univ
  · have hC : IsClosed {q : RawCurve × unitInterval | a ≤ (q.2 : ℝ) ∧ q.1 q.2 = x} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_eq continuous_eval continuous_const)
    have hlate : IsClosed {p : RawCurve | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ p t = x} := by
      have := isClosedMap_fst_of_compactSpace _ hC
      convert this using 1
      ext p
      simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
    have e : (fun c : Curve => lastTime c x) ⁻¹' Ici a =
        Curve.rep ⁻¹' {p : RawCurve | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ p t = x} := by
      ext c
      exact le_lastTime_iff c x ha
    rw [e]
    exact CurveRepMeasurable.measurable_rep hlate.measurableSet

theorem recordMeasurable : RecordMeasurable := by
  intro a b c d
  have hf : ∀ y : Sph, Measurable fun l : Curve => l.firstTime {y} := fun y =>
    N37_3.measurable_firstTime isClosed_singleton
  have h0 : Measurable fun l : Curve => l.between a b :=
    CurveMeas.measurable_part.comp (measurable_id.prodMk ((hf a).prodMk (hf b)))
  have ho : Measurable fun l : Curve => outerPart l c d :=
    CurveMeas.measurable_part.comp (measurable_id.prodMk ((measurable_lastTime c).prodMk (hf d)))
  have hp : Measurable fun l : Curve => pocketPart l c d :=
    (CurveMeas.measurable_part.comp
        (measurable_id.prodMk (measurable_const.prodMk (measurable_lastTime c)))).prodMk
      (CurveMeas.measurable_part.comp (measurable_id.prodMk ((hf d).prodMk measurable_const)))
  exact (h0.comp measurable_fst).prodMk ((ho.comp measurable_snd).prodMk (hp.comp measurable_snd))

/-! ## Facts on the chart of a chord -/

lemma T_symm_pt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HydroBdry.T.symm (pt z) = pt (QuantumZipper.CA.cayleyInv z) := by
  rw [Homeomorph.symm_apply_eq,
    HydroBdry.T_pt (HydroBdry.mem_H_ne (HydroBdry.bijOn_cayleyInv.mapsTo hz)),
    QuantumZipper.CA.cayley_cayleyInv (show z ≠ 1 by rintro rfl; simp at hz)]

/-- A half-plane chart read in the disc. -/
lemma disc_ext {f : SphereMap} {U : Region} (hf : Extended f half U) :
    Extended (f ∘ HydroBdry.T.symm) disc U := by
  refine HydroBdry.extended_comp hf ?_ SphereRiemann.isRegion_disc ?_
  · rw [← HydroBdry.T_image_half, image_image]
    simp
  · rintro z ⟨w, hw, hwz⟩
    have hz : z = w := (OnePoint.coe_injective hwz).symm
    subst hz
    refine ⟨_, T_symm_pt hw, ?_⟩
    have hd := (InteractingSLE.isConformalBijection_cayleyInv.1 z hw).differentiableAt
      (isOpen_ball.mem_nhds hw)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    show value (HydroBdry.T.symm (pt v)) = _
    rw [T_symm_pt hv]
    rfl

/-- A boundary point of the half plane maps to the boundary of the image. -/
lemma bdry_frontier {f : SphereMap} {U : Region} (hf : Extended f half U) {z : Sph}
    (hz : z ∈ closure half) (hz' : z ∉ half) : f z ∈ frontier U := by
  have h1 : HydroBdry.T z ∈ closure disc := by
    rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]
    exact mem_image_of_mem _ hz
  have h2 : HydroBdry.T z ∉ disc := by
    rw [← HydroBdry.T_image_half]
    rintro ⟨y, hy, hyz⟩
    exact hz' (HydroBdry.T.injective hyz ▸ hy)
  obtain ⟨w, hw, hwz⟩ := SphereRiemann.closure_disc_subset h1
  have hwc : HydroBdry.T z ∈ unitCircle := by
    refine ⟨w, ?_, hwz⟩
    rcases (mem_closedBall.1 hw).lt_or_eq with h | h
    · exact absurd ⟨w, mem_ball.2 h, hwz⟩ h2
    · exact mem_sphere.2 h
  have := ArcNonconstancy.mapsTo_frontier (disc_ext hf) hwc
  simpa using this

lemma T_tan {t : ℝ} (ht : t ∈ Ioo (-(2 * π)) 0) :
    HydroBdry.T (pt (Real.tan ((t + π) / 2))) = cpt t := by
  set θ := (t + π) / 2 with hθ
  obtain ⟨ha, hb⟩ := ht
  have hc : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by rw [hθ]; linarith, by rw [hθ]; linarith⟩).ne'
  have hw : ((Real.tan θ : ℝ) : ℂ) + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  rw [HydroBdry.T_pt hw]
  unfold cpt
  refine congrArg pt ?_
  show QuantumZipper.CA.cayley ((Real.tan θ : ℝ) : ℂ) = cis t
  unfold QuantumZipper.CA.cayley cis
  rw [div_eq_iff hw]
  have ht' : (t : ℂ) * Complex.I = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I - π * Complex.I := by
    rw [hθ]; push_cast; ring
  rw [ht', Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I, div_neg, div_one, Complex.exp_mul_I,
    Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_cos]
  set s := Complex.sin (θ : ℂ) with hs
  set c := Complex.cos (θ : ℂ) with hcc
  have hc0 : c ≠ 0 := by
    rw [hcc, ← Complex.ofReal_cos]
    exact_mod_cast hc
  have h : s ^ 2 + c ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have h1 : (c + s * Complex.I) * (s + c * Complex.I) = Complex.I := by
    linear_combination Complex.I * h + (s * c) * Complex.I_sq
  have e1 : s / c - Complex.I = (s - c * Complex.I) / c := by field_simp
  have e2 : s / c + Complex.I = (s + c * Complex.I) / c := by field_simp
  have key : s - c * Complex.I = -((c + s * Complex.I) * (c + s * Complex.I)) * (s + c * Complex.I) := by
    linear_combination (c + s * Complex.I) * h1 + s * Complex.I_sq
  rw [e1, e2, ← mul_div_assoc, key]

/-- A half-plane chart is not constant on an interval of the real line. -/
lemma no_const {f : SphereMap} {U : Region} (hf : Extended f half U) {a b : ℝ} (hab : a < b) (p : Sph) :
    ¬ ∀ x ∈ Ioo a b, f (pt x) = p := by
  intro h
  refine ArcNonconstancy.not_const_on_arc (disc_ext hf) (a := 2 * Real.arctan a - π)
    (b := 2 * Real.arctan b - π) (by linarith [Real.arctan_strictMono hab]) p fun t ht => ?_
  have htm : t ∈ Ioo (-(2 * π)) 0 := by
    constructor
    · linarith [ht.1, Real.neg_pi_div_two_lt_arctan a]
    · linarith [ht.2, Real.arctan_lt_pi_div_two b]
  rw [← T_tan htm]
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  have h1 : -(π / 2) < (t + π) / 2 := by linarith [ht.1, Real.neg_pi_div_two_lt_arctan a]
  have h2 : (t + π) / 2 < π / 2 := by linarith [ht.2, Real.arctan_lt_pi_div_two b]
  refine h _ ⟨?_, ?_⟩
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (Real.neg_pi_div_two_lt_arctan a) h2
      (by linarith [ht.1] : Real.arctan a < (t + π) / 2)
    rwa [Real.tan_arctan] at this
  · have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two h1 (Real.arctan_lt_pi_div_two b)
      (by linarith [ht.2] : (t + π) / 2 < Real.arctan b)
    rwa [Real.tan_arctan] at this

/-! ## Boundary arcs of chords -/

lemma zero_mem_bdry : pt 0 ∉ half := by
  rintro ⟨w, hw, h⟩
  have : w = 0 := OnePoint.coe_injective h
  rw [this] at hw
  exact lt_irrefl (0 : ℝ) hw

lemma pole_mem_bdry : pole ∉ half := by
  rintro ⟨w, -, h⟩
  exact OnePoint.coe_ne_infty w h

/-- A sub-arc of a simple chord which stays out of the half plane covers a real interval. -/
lemma bdry_interval {c : Curve} (hc : c.Simple) (hcl : c.trace ⊆ closure half) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : ∀ t ∈ Icc a b, c.run t ∉ half) :
    ∃ x y : ℝ, x < y ∧ ∀ z ∈ Ioo x y, ∃ t ∈ Icc a b, c.run t = pt z := by
  obtain ⟨a', b', haa, hab', hbb, hpole⟩ : ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ t ∈ Icc a' b', c.run t ≠ pole := by
    by_cases hp : ∃ t0 ∈ Icc a b, c.run t0 = pole
    · obtain ⟨t0, ht0, he⟩ := hp
      have uniq : ∀ t ∈ Icc a b, c.run t = pole → t = t0 := fun t ht h' =>
        hc ⟨ha.trans ht.1, ht.2.trans hb⟩ ⟨ha.trans ht0.1, ht0.2.trans hb⟩ (h'.trans he.symm)
      rcases le_or_gt t0 ((a + b) / 2) with h0 | h0
      · refine ⟨(a + 3 * b) / 4, b, by linarith, by linarith, le_rfl, fun t ht h' => ?_⟩
        have := uniq t ⟨by linarith [ht.1], ht.2⟩ h'
        linarith [ht.1]
      · refine ⟨a, (3 * a + b) / 4, le_rfl, by linarith, by linarith, fun t ht h' => ?_⟩
        have := uniq t ⟨ht.1, by linarith [ht.2]⟩ h'
        linarith [ht.2]
    · exact ⟨a, b, le_rfl, hab, le_rfl, fun t ht h' => hp ⟨t, ht, h'⟩⟩
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc haa hbb
  have hI : Icc a' b' ⊆ unitInterval := hsub.trans (Icc_subset_Icc ha hb)
  set X : ℝ → ℝ := fun t => (value (c.run t)).re with hX
  have hval : ∀ t ∈ Icc a' b', c.run t = pt (X t) := by
    intro t ht
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hpole t ht)
    have hv : value (c.run t) = w := by rw [← hw]; rfl
    have hwim : w.im = 0 := by
      have hcw : (pt w) ∈ closure half := by
        rw [show pt w = c.run t from hw]
        exact hcl ⟨t, hI ht, rfl⟩
      have h1 : w ∈ closure QuantumZipper.H := by
        have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
        rw [he.isInducing.closure_eq_preimage_closure_image]
        exact hcw
      have h2 : w ∉ QuantumZipper.H := fun hw' => h t (hsub ht) ⟨w, hw', hw⟩
      have h3 : closure QuantumZipper.H ⊆ {z : ℂ | 0 ≤ z.im} :=
        closure_minimal (fun z (hz : 0 < z.im) => hz.le) (isClosed_le continuous_const Complex.continuous_im)
      exact le_antisymm (not_lt.1 h2) (h3 h1)
    rw [← hw]
    refine congrArg pt ?_
    rw [hX]
    simp only [hv]
    exact Complex.ext (by simp) (by simp [hwim])
  have hXc : ContinuousOn X (Icc a' b') := by
    have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
    have h1 : ContinuousOn (fun t => ((X t : ℝ) : ℂ)) (Icc a' b') := by
      rw [he.isInducing.continuousOn_iff]
      exact (N17_2Window.continuous_run c).continuousOn.congr fun t ht => (hval t ht).symm
    exact (Complex.continuous_re.comp_continuousOn h1).congr fun t _ => (Complex.ofReal_re _).symm
  have hne : X a' ≠ X b' := by
    intro he
    have ha' : a' ∈ Icc a' b' := ⟨le_rfl, hab'.le⟩
    have hb' : b' ∈ Icc a' b' := ⟨hab'.le, le_rfl⟩
    exact hab'.ne (hc (hI ha') (hI hb') (by rw [hval a' ha', hval b' hb', he]))
  refine ⟨min (X a') (X b'), max (X a') (X b'), min_lt_max.2 hne, fun z hz => ?_⟩
  have hz' : z ∈ uIcc (X a') (X b') := Ioo_subset_Icc_self hz
  obtain ⟨t, ht, htz⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hab'.le]) hz'
  rw [uIcc_of_le hab'.le] at ht
  exact ⟨t, hsub ht, by rw [hval t ht, htz]⟩

/-- A chord which touches the boundary in no interval has no sub-arc outside the half plane. -/
lemma no_bdry_arc {c : Curve} (hc : c.Simple) (hcl : c.trace ⊆ closure half) (hL : noRealInterval c .left)
    (hR : noRealInterval c .right) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ¬ ∀ t ∈ Icc a b, c.run t ∉ half := by
  intro h
  obtain ⟨x, y, hxy, hz⟩ := bdry_interval hc hcl ha hab hb h
  have htr : Ioo x y ⊆ c.realTrace := by
    intro z hz'
    obtain ⟨t, ht, he⟩ := hz z hz'
    exact ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, he⟩
  have key : ∀ (s : IGBlueprint.Side), noRealInterval c s → ∀ u v : ℝ, u < v → Ioo u v ⊆ c.realTrace → Ioo u v ⊆ s.ray → False := by
    intro s hs u v huv h1 h2
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 huv
    have : z ∈ interior (c.realTrace ∩ s.ray) := interior_maximal (subset_inter h1 h2) isOpen_Ioo hz
    rw [hs] at this
    exact this
  rcases lt_or_ge 0 y with hy | hy
  · refine key .right hR (max x 0) y (max_lt hxy hy) ((Ioo_subset_Ioo_left (le_max_left _ _)).trans htr) ?_
    intro z hz
    show 0 < Side.sign .right * z
    have : 0 < z := (le_max_right x 0).trans_lt hz.1
    simpa [Side.sign] using this
  · refine key .left hL x y hxy htr ?_
    intro z hz
    show 0 < Side.sign .left * z
    have : z < 0 := hz.2.trans_le hy
    simpa [Side.sign] using this

/-! ## The second ribbon is in the support of its chord -/

/-- Between two times of a path which is a reparametrisation of a simple path, equal values force a constant. -/
lemma between_fibre {g r : RawCurve} (h : matchCost g r = 0) (hr : Function.Injective r) {u v w : unitInterval}
    (huv : u ≤ v) (hvw : v ≤ w) (he : g u = g w) : g v = g u := by
  have hx : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc g r e < 1 / ((n : ℝ) + 1) := fun n =>
    exists_mc_lt (by rw [h]; positivity)
  choose e he' using hx
  have hlim : ∀ x, Tendsto (fun n => r (e n x)) atTop (𝓝 (g x)) := fun x => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (dist_le_sdist _ _).trans ((le_mc g r (e n) x).trans (he' n).le)
  have hemb : IsClosedEmbedding r := r.continuous.isClosedEmbedding hr
  obtain ⟨s, hs⟩ : g u ∈ range r :=
    hemb.isClosed_range.mem_of_tendsto (hlim u) (.of_forall fun n => mem_range_self _)
  have htu : Tendsto (fun n => e n u) atTop (𝓝 s) := by
    rw [hemb.isInducing.tendsto_nhds_iff, hs]
    exact hlim u
  have htw : Tendsto (fun n => e n w) atTop (𝓝 s) := by
    rw [hemb.isInducing.tendsto_nhds_iff, hs, he]
    exact hlim w
  have htv : Tendsto (fun n => e n v) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htu htw (fun n => (e n).monotone huv) fun n => (e n).monotone hvw
  rw [← hs]
  exact tendsto_nhds_unique (hlim v) ((r.continuous.tendsto s).comp htv)

/-- Full support of the chordal law at the simple chords gives the model of a full ribbon in the support of its
reference. -/
theorem refSupport_of_first (p : PairParameters) (hp : p.good)
    (hFirst : ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt (chordal p.q p.word) A) :
    RefSupport p := by
  intro C R hv hfull ε hε
  obtain ⟨⟨hext, he0, he1⟩, hio, hcl, hef, hms, hm0, hm1, hmo⟩ := hv
  obtain ⟨⟨hopen, hends, c0, hc0s, hc0, hcm⟩, -, -⟩ := hfull
  set f := C.chart with hf
  have hfc : ContinuousOn f (closure half) := hext.2
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hUo : IsOpen C.outer := hext.1.2.1.1
  have hmaps : MapsTo f half C.outer := hext.1.2.2.1.mapsTo
  have h0cl : pt 0 ∈ closure half := hc0.2.2 ⟨0, ⟨le_rfl, zero_le_one⟩, hc0.1⟩
  have h1cl : pole ∈ closure half := hc0.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, hc0.2.1⟩
  have hent : C.entry ∉ C.outer := by
    have := bdry_frontier hext h0cl zero_mem_bdry
    rw [he0, hUo.frontier_eq] at this
    exact this.2
  have hext' : C.exit ∉ C.outer := by
    have := bdry_frontier hext h1cl pole_mem_bdry
    rw [he1, hUo.frontier_eq] at this
    exact this.2
  -- the model, read through the chart
  have hr0 : ∀ u, c0.rep u ∈ closure half := fun u => hc0.2.2 (N17_2Chart.rep_mem_trace c0 u)
  set g : RawCurve := N17_2Chart.comp f c0.rep hfc hr0 with hg
  have hmodel : C.model = Curve.ofRaw g := by
    rw [← hcm]
    exact N17_2Chart.map_eq hcc hc0.2.2 hfc
  have hrep0 : c0.rep 0 = pt 0 := (N17_2Chart.run_coe c0 0).symm.trans hc0.1
  have hrep1 : c0.rep 1 = pole := (N17_2Chart.run_coe c0 1).symm.trans hc0.2.1
  have hg0 : g 0 = C.entry := by
    show f (c0.rep 0) = C.entry
    rw [hrep0, he0]
  have hg1 : g 1 = C.exit := by
    show f (c0.rep 1) = C.exit
    rw [hrep1, he1]
  have hmc : matchCost g C.model.rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, ← hmodel, N17_2Chart.ofRaw_rep]
    exact dist_self C.model
  have hinj : Function.Injective C.model.rep := by
    intro a b hab
    refine Subtype.ext (hms a.2 b.2 ?_)
    rw [N17_2Chart.run_coe, N17_2Chart.run_coe, hab]
  have htr : C.model.trace = range g := by rw [hmodel, N19_2.trace_ofRaw]
  have hgin : ∀ u : unitInterval, g u ≠ C.entry → g u ≠ C.exit → g u ∈ C.model.openTrace := by
    intro u h0 h1
    obtain ⟨s, hs, hse⟩ : g u ∈ C.model.trace := htr ▸ mem_range_self u
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hse⟩
    · rintro rfl
      exact h0 (hse.symm.trans hm0)
    · rintro rfl
      exact h1 (hse.symm.trans hm1)
  have hrun0 : ∀ t (ht : t ∈ unitInterval), f (c0.run t) = g ⟨t, ht⟩ := fun t ht =>
    congrArg f (N17_2Chart.run_coe c0 ⟨t, ht⟩)
  -- the interior of the model chord is in the half plane
  have harc : ∀ (a b : ℝ) (y : Sph), 0 ≤ a → a < b → b ≤ 1 → y ∉ C.outer →
      (∀ t (ht : t ∈ unitInterval), t ∈ Icc a b → g ⟨t, ht⟩ = y) → False := by
    intro a b y ha hab hb hy h
    have hI : Icc a b ⊆ unitInterval := Icc_subset_Icc ha hb
    obtain ⟨x, z, hxz, hz⟩ := bdry_interval hc0s hc0.2.2 ha hab hb fun t ht hh =>
      hy (by rw [← h t (hI ht) ht, ← hrun0 t (hI ht)]; exact hmaps hh)
    refine no_const hext hxz y fun v hv => ?_
    obtain ⟨t, ht, he⟩ := hz v hv
    rw [← he, hrun0 t (hI ht), h t (hI ht) ht]
  have hint : ∀ t ∈ Ioo (0 : ℝ) 1, c0.run t ∈ half := by
    intro t ht
    by_contra hn
    have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht
    set u : unitInterval := ⟨t, htI⟩ with hu
    have hcl' : c0.run t ∈ closure half := hc0.2.2 ⟨t, htI, rfl⟩
    have hgu : g u ∉ C.outer := by
      have := bdry_frontier hext hcl' hn
      rw [hrun0 t htI, hUo.frontier_eq] at this
      exact this.2
    have : g u = C.entry ∨ g u = C.exit := by
      by_contra hc'
      rw [not_or] at hc'
      exact hgu (hio (hmo (hgin u hc'.1 hc'.2)))
    rcases this with h | h
    · refine harc 0 t C.entry le_rfl ht.1 ht.2.le hent fun s hs hsm => ?_
      have h0u : (0 : unitInterval) ≤ ⟨s, hs⟩ := hs.1
      have := between_fibre hmc hinj h0u (show (⟨s, hs⟩ : unitInterval) ≤ u from hsm.2) (hg0.trans h.symm)
      rw [this, hg0]
    · refine harc t 1 C.exit ht.1.le ht.2 le_rfl hext' fun s hs hsm => ?_
      have := between_fibre hmc hinj (show u ≤ ⟨s, hs⟩ from hsm.1) (show (⟨s, hs⟩ : unitInterval) ≤ 1 from hs.2)
        (h.trans hg1.symm)
      rw [this, h]
  -- near every point of the model chord the half plane goes into the inner region
  have hnear : ∀ q ∈ c0.trace, ∀ᶠ w in 𝓝 q, w ∈ half → f w ∈ C.inner := by
    rintro q ⟨s, hs, rfl⟩
    have h0e := eventually_nhdsWithin_iff.1 (eventually_sup.1 hends).1
    have h1e := eventually_nhdsWithin_iff.1 (eventually_sup.1 hends).2
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, show c0.run 0 = pt 0 from hc0.1]
      exact h0e
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, show c0.run 1 = pole from hc0.2.1]
      exact h1e
    have hh : c0.run s ∈ half := hint s ⟨h0, h1⟩
    have hop : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
    have hin : f (c0.run s) ∈ C.inner := by
      have hout : f (c0.run s) ∈ C.outer := hmaps hh
      have : f (c0.run s) ∈ C.model.openTrace := by
        rw [hrun0 s hs]
        refine hgin ⟨s, hs⟩ (fun h => hent ?_) fun h => hext' ?_
        · rw [← h, ← hrun0 s hs]; exact hout
        · rw [← h, ← hrun0 s hs]; exact hout
      exact hmo this
    have hat : ContinuousAt f (c0.run s) := hfc.continuousAt (mem_of_superset (hop.mem_nhds hh) subset_closure)
    filter_upwards [hat.preimage_mem_nhds (hopen.mem_nhds hin)] with w hw _ using hw
  set Z : Set Sph := closure (half ∩ f ⁻¹' C.innerᶜ) with hZ
  have hdis : Disjoint c0.trace Z := by
    rw [Set.disjoint_left]
    intro q hq hqZ
    obtain ⟨w, hw1, hw2⟩ := ((mem_closure_iff_frequently.1 hqZ).and_eventually (hnear q hq)).exists
    exact hw1.2 (hw2 hw1.1)
  obtain ⟨η, hη, hηd⟩ := hdis.exists_thickenings (N37_3.isCompact_trace c0) isClosed_closure
  obtain ⟨δ1, hδ1, hcomp⟩ := N17_2Chart.matchCost_comp_le hcc hfc (half_pos hε)
  set δ := min δ1 η with hδ
  -- the chordal law charges the chords near the model chord
  have hlam : 0 < lam p.q := by
    have := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  have hl : -2 < p.left := by
    have : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
    unfold PairParameters.left
    linarith
  have hrr : -2 < p.right := by
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    unfold PairParameters.right
    linarith
  have hw : p.word.legal := N15_5.legal_adjacent hl hrr
  obtain ⟨E, hEm, hEs, hE0⟩ := hFirst c0 hc0s hc0 δ (lt_min hδ1 hη)
  have hgood := N7_4.ae_simple_halfChord_legal (k := p.q) ⟨hp.1.1, hp.1.2.le⟩ hw
  obtain ⟨M, hMm, hMs, hM0⟩ := conull_part _ {c : Curve | c.Simple ∧ halfChord c} hgood
  have hae : AEMeasurable (fun c : Curve => c.map f) (chordal p.q p.word) :=
    N17_2Chart.aemeasurable_map hcc hfc (hgood.mono fun c hc => hc.2.2.2)
  have hDm : MeasurableSet {m : Curve | C.model.fd m < ε} := by
    rw [CurveBorel.ball_eq]
    exact Metric.isOpen_ball.measurableSet
  refine ⟨_, hDm, subset_rfl, ?_⟩
  show 0 < ((inChart f (chordal p.q p.word)).restrict {A | C.confined A}) {m | C.model.fd m < ε}
  rw [Measure.restrict_apply hDm]
  have hE' : 0 < chordal p.q p.word (E ∩ M) := by
    rw [measure_inter_conull hM0]
    exact hE0
  refine lt_of_lt_of_le hE' (le_trans (measure_mono ?_) (Measure.le_map_apply hae _))
  rintro c ⟨hcE, hcM⟩
  obtain ⟨-, hch⟩ := hMs hcM
  have hfd : c0.fd c < δ := hEs hcE
  have hr : ∀ u, c.rep u ∈ closure half := fun u => hch.2.2 (N17_2Chart.rep_mem_trace c u)
  have hmap : c.map f = Curve.ofRaw (N17_2Chart.comp f c.rep hfc hr) := N17_2Chart.map_eq hcc hch.2.2 hfc
  have hmcc : matchCost c0.rep c.rep < δ := by
    rw [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    exact hfd
  refine ⟨?_, ?_, ?_, ?_⟩
  · show C.model.fd (c.map f) < ε
    rw [hmodel, hmap, CurveBorel.fd_ofRaw]
    exact (hcomp _ _ hr0 hr (hmcc.trans_le (min_le_left _ _))).trans_lt (half_lt_self hε)
  · show (c.map f).start = C.entry
    rw [hmap, N4_3Rep.start_ofRaw]
    show f (c.rep 0) = C.entry
    rw [show c.rep 0 = pt 0 from (N17_2Chart.run_coe c 0).symm.trans hch.1, he0]
  · show (c.map f).finish = C.exit
    rw [hmap, N4_3Rep.finish_ofRaw]
    show f (c.rep 1) = C.exit
    rw [show c.rep 1 = pole from (N17_2Chart.run_coe c 1).symm.trans hch.2.1, he1]
  · show (c.map f).openTrace ⊆ C.inner ∪ C.endFlanks
    have h1 : (c.map f).openTrace ⊆ (c.map f).trace := image_mono Ioo_subset_Icc_self
    refine h1.trans ?_
    rw [hmap, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    show f (c.rep u) ∈ C.inner ∪ C.endFlanks
    set q := c.rep u with hq
    have hqcl : q ∈ closure half := hr u
    obtain ⟨e, he⟩ := exists_mc_lt (hmcc.trans_le (min_le_right _ _))
    have hqZ : q ∉ Z := by
      intro hqZ
      refine Set.disjoint_left.1 hηd ?_ (self_subset_thickening hη Z hqZ)
      refine Metric.mem_thickening_iff.2 ⟨c0.rep (e.symm u), N17_2Chart.rep_mem_trace c0 _, ?_⟩
      rw [dist_comm]
      have := (dist_le_sdist _ _).trans_lt ((le_mc c0.rep c.rep e (e.symm u)).trans_lt he)
      rwa [e.apply_symm_apply] at this
    have hop : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
    have hqc : q ∈ closure (half ∩ f ⁻¹' C.inner) := by
      rw [_root_.mem_closure_iff]
      intro V hV hqV
      obtain ⟨w, ⟨hwV, hwZ⟩, hwh⟩ := _root_.mem_closure_iff.1 hqcl (V ∩ Zᶜ) (hV.inter isClosed_closure.isOpen_compl)
        ⟨hqV, hqZ⟩
      refine ⟨w, hwV, hwh, ?_⟩
      by_contra h
      exact hwZ (subset_closure ⟨hwh, h⟩)
    have hfq : f q ∈ closure C.inner := by
      have h2 : ContinuousWithinAt f (half ∩ f ⁻¹' C.inner) q :=
        (hfc q hqcl).mono (inter_subset_left.trans subset_closure)
      exact closure_mono (image_subset_iff.2 inter_subset_right) (h2.mem_closure_image hqc)
    by_cases hqh : q ∈ half
    · left
      by_contra h
      exact hqZ (subset_closure ⟨hqh, h⟩)
    · right
      by_contra h
      have h3 := bdry_frontier hext hqcl hqh
      rw [hUo.frontier_eq] at h3
      exact h3.2 (hcl ⟨hfq, h⟩)

/-! ## The two reference chords -/

lemma meas_hits {G : Set Sph} (hG : IsClosed G) : MeasurableSet {m : Curve | ∃ u : unitInterval, m.rep u ∈ G} := by
  have hC : IsClosed {q : RawCurve × unitInterval | q.1 q.2 ∈ G} := hG.preimage continuous_eval
  have h : IsClosed {p : RawCurve | ∃ u : unitInterval, p u ∈ G} := by
    have := isClosedMap_fst_of_compactSpace _ hC
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  exact CurveRepMeasurable.measurable_rep h.measurableSet

/-- Curves with a sub-arc in the closed set `K` which is not a point. -/
lemma meas_arc {K : Set Sph} (hK : IsClosed K) : MeasurableSet {m : Curve | ∃ a b : unitInterval, a ≤ b ∧
    (∀ x ∈ Icc a b, m.rep x ∈ K) ∧ m.rep a ≠ m.rep b} := by
  set X : ℕ → Set RawCurve := fun n => {p | ∃ w : unitInterval × unitInterval, w.1 ≤ w.2 ∧
    (∀ s : unitInterval, p (projIcc 0 1 zero_le_one (w.1 + s * ((w.2 : ℝ) - w.1))) ∈ K) ∧
    1 / ((n : ℝ) + 1) ≤ dist (p w.1) (p w.2)} with hX
  have hXc : ∀ n, IsClosed (X n) := by
    intro n
    have hC : IsClosed {q : RawCurve × (unitInterval × unitInterval) | q.2.1 ≤ q.2.2 ∧
        (∀ s : unitInterval, q.1 (projIcc 0 1 zero_le_one (q.2.1 + s * ((q.2.2 : ℝ) - q.2.1))) ∈ K) ∧
        1 / ((n : ℝ) + 1) ≤ dist (q.1 q.2.1) (q.1 q.2.2)} := by
      refine (isClosed_le (by fun_prop) (by fun_prop)).inter (IsClosed.inter ?_ ?_)
      · have h : ∀ σ : unitInterval, IsClosed {q : RawCurve × (unitInterval × unitInterval) |
            q.1 (projIcc 0 1 zero_le_one (q.2.1 + σ * ((q.2.2 : ℝ) - q.2.1))) ∈ K} := by
          intro σ
          have h1 : Continuous fun q : RawCurve × (unitInterval × unitInterval) =>
              (q.2.1 : ℝ) + σ * ((q.2.2 : ℝ) - q.2.1) := by fun_prop
          have h2 : Continuous fun q : RawCurve × (unitInterval × unitInterval) =>
              (projIcc (0 : ℝ) 1 zero_le_one (q.2.1 + σ * ((q.2.2 : ℝ) - q.2.1)) : unitInterval) :=
            continuous_projIcc.comp h1
          have h3 : Continuous fun q : RawCurve × (unitInterval × unitInterval) =>
              q.1 (projIcc (0 : ℝ) 1 zero_le_one (q.2.1 + σ * ((q.2.2 : ℝ) - q.2.1))) :=
            continuous_eval.comp (continuous_fst.prodMk h2)
          exact hK.preimage h3
        refine cast (congrArg IsClosed ?_) (isClosed_iInter h)
        ext q
        exact mem_iInter
      · exact isClosed_le continuous_const
          ((continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
            (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have := isClosedMap_fst_of_compactSpace _ hC
    convert this using 1
    ext p
    simp only [hX, mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  have e : {m : Curve | ∃ a b : unitInterval, a ≤ b ∧ (∀ x ∈ Icc a b, m.rep x ∈ K) ∧ m.rep a ≠ m.rep b} =
      Curve.rep ⁻¹' ⋃ n, X n := by
    ext m
    simp only [mem_setOf_eq, mem_preimage, mem_iUnion, hX]
    have hseg : ∀ a b : unitInterval, a ≤ b → ((∀ x ∈ Icc a b, m.rep x ∈ K) ↔
        ∀ s : unitInterval, m.rep (projIcc 0 1 zero_le_one (a + s * ((b : ℝ) - a))) ∈ K) := by
      intro a b hab
      have hab' : (a : ℝ) ≤ b := hab
      have hmem : ∀ s : unitInterval, (a : ℝ) + s * ((b : ℝ) - a) ∈ Icc (a : ℝ) b := fun s => by
        obtain ⟨s0, s1⟩ := s.2
        constructor <;> nlinarith
      have hI : ∀ s : unitInterval, (a : ℝ) + s * ((b : ℝ) - a) ∈ unitInterval := fun s =>
        ⟨a.2.1.trans (hmem s).1, (hmem s).2.trans b.2.2⟩
      constructor
      · intro h s
        rw [projIcc_of_mem zero_le_one (hI s)]
        exact h _ (hmem s)
      · intro h x hx
        have hx1 : (a : ℝ) ≤ x := hx.1
        have hx2 : (x : ℝ) ≤ b := hx.2
        rcases hab'.eq_or_lt with he | he
        · have : x = a := Subtype.ext (le_antisymm (hx2.trans he.ge) hx1)
          have h0 := h 0
          rw [projIcc_of_mem zero_le_one (hI 0)] at h0
          rw [this]
          convert h0 using 2
          exact Subtype.ext (by simp)
        have hs : ((x : ℝ) - a) / ((b : ℝ) - a) ∈ unitInterval :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        have h0 := h ⟨_, hs⟩
        rw [projIcc_of_mem zero_le_one (hI _)] at h0
        convert h0 using 2
        refine Subtype.ext ?_
        have : (b : ℝ) - a ≠ 0 := (sub_pos.2 he).ne'
        show (x : ℝ) = a + ((x : ℝ) - a) / ((b : ℝ) - a) * ((b : ℝ) - a)
        rw [div_mul_cancel₀ _ this]
        ring
    constructor
    · rintro ⟨a, b, hab, h, hne⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact ⟨n, (a, b), hab, (hseg a b hab).1 h, hn.le⟩
    · rintro ⟨n, ⟨a, b⟩, hab, h, hd⟩
      exact ⟨a, b, hab, (hseg a b hab).2 h, dist_pos.1 (lt_of_lt_of_le (by positivity) hd)⟩
  rw [e]
  exact CurveRepMeasurable.measurable_rep (MeasurableSet.iUnion fun n => (hXc n).measurableSet)

/-- The chords of a chart which meet the boundary in no interval. -/
def goodChord (c : Curve) : Prop := c.Simple ∧ halfChord c ∧ noRealInterval c .left ∧ noRealInterval c .right

lemma ae_goodChord {q : ℝ} (hq : flowing q) {w : Word} (hw : w.legal) : ∀ᵐ c ∂chordal q w, goodChord c := by
  filter_upwards [N27_4.ae_noRealInterval_chordal hq hw .left, N27_4.ae_noRealInterval_chordal hq hw .right]
    with c h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.2⟩

/-- Confinement is measurable up to a null set for the image of a chordal law. -/
lemma confined_null (B : Ribbon) (hv : B.valid) (hopen : IsOpen B.inner) {q : ℝ} (hq : flowing q) {w : Word} (hw : w.legal) :
    NullMeasurableSet {A | B.confined A} (inChart B.chart (chordal q w)) := by
  obtain ⟨⟨hext, he0, he1⟩, hio, hcl, hef, hms, hm0, hm1, hmo⟩ := hv
  set f := B.chart with hf
  have hfc : ContinuousOn f (closure half) := hext.2
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hUo : IsOpen B.outer := hext.1.2.1.1
  have hmaps : MapsTo f half B.outer := hext.1.2.2.1.mapsTo
  have hgood := ae_goodChord hq hw
  have hae : AEMeasurable (fun c : Curve => c.map f) (chordal q w) :=
    N17_2Chart.aemeasurable_map hcc hfc (hgood.mono fun c hc => hc.2.1.2.2)
  have h0cl : pt 0 ∈ closure half := by
    have : pt 0 ∈ closure half := by
      have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
      have h0 : (0 : ℂ) ∈ closure QuantumZipper.H := by
        rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
        exact le_of_eq Complex.zero_im.symm
      exact image_closure_subset_closure_image he.continuous (mem_image_of_mem _ h0)
    exact this
  have h1cl : pole ∈ closure half := by
    have hm : ∀ n : ℕ, pt (((n : ℝ) + 1) * Complex.I) ∈ half := fun n =>
      ⟨_, show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im by
        rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity, by push_cast; rfl⟩
    have hinf : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have ht : Tendsto (fun n : ℕ => pt (((n : ℝ) + 1 : ℝ) * Complex.I)) atTop (𝓝 pole) := by
      have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h
      exact h.comp hinf
    refine mem_closure_of_tendsto ht (.of_forall fun n => ?_)
    have := hm n
    push_cast at this ⊢
    exact this
  have hent : B.entry ∉ B.outer := by
    have := bdry_frontier hext h0cl zero_mem_bdry
    rw [he0, hUo.frontier_eq] at this
    exact this.2
  have hext' : B.exit ∉ B.outer := by
    have := bdry_frontier hext h1cl pole_mem_bdry
    rw [he1, hUo.frontier_eq] at this
    exact this.2
  have hendsOut : ∀ y ∈ B.endFlanks, y ∉ B.outer := fun y hy => by
    have := hef hy
    rw [hUo.frontier_eq] at this
    exact this.2
  have hstart : B.entry ∈ closure B.inner := by
    have h := (N17_2Window.continuous_run B.model).continuousOn (s := closure (Ioo (0 : ℝ) 1))
    have : B.model.run 0 ∈ closure (B.model.run '' Ioo 0 1) :=
      h.image_closure ⟨0, by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact hm0 ▸ closure_mono hmo this
  have hfinish : B.exit ∈ closure B.inner := by
    have h := (N17_2Window.continuous_run B.model).continuousOn (s := closure (Ioo (0 : ℝ) 1))
    have : B.model.run 1 ∈ closure (B.model.run '' Ioo 0 1) :=
      h.image_closure ⟨1, by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact hm1 ▸ closure_mono hmo this
  obtain ⟨F, hFc, hF⟩ := hUo.exists_iUnion_isClosed.imp fun F h => And.intro h.1 h.2.2.1
  set N : Set Curve := {m | ∃ a b : unitInterval, a ≤ b ∧ (∀ x ∈ Icc a b, m.rep x ∈ B.outerᶜ) ∧ m.rep a ≠ m.rep b}
    with hN
  set S' : Set Curve := {m | m.start = B.entry} ∩ {m | m.finish = B.exit} ∩ {m | m.trace ⊆ closure B.inner} ∩
    ⋂ n, {m : Curve | ∃ u : unitInterval, m.rep u ∈ F n ∩ B.innerᶜ}ᶜ with hS'
  have hNm : MeasurableSet N := meas_arc hUo.isClosed_compl
  -- a chord which meets the boundary in no interval has an image with no arc outside the disk
  have hN0 : inChart f (chordal q w) N = 0 := by
    show (chordal q w).map (fun c => c.map f) N = 0
    rw [Measure.map_apply_of_aemeasurable hae hNm]
    refine measure_eq_zero_iff_ae_notMem.2 (hgood.mono fun c hc hcN => ?_)
    obtain ⟨a, b, hab, harc, hne⟩ := hcN
    obtain ⟨hcs, hch, hcL, hcR⟩ := hc
    have hr : ∀ u, c.rep u ∈ closure half := fun u => hch.2.2 (N17_2Chart.rep_mem_trace c u)
    set g : RawCurve := N17_2Chart.comp f c.rep hfc hr with hg
    set m : Curve := c.map f with hm
    have hmg : m = Curve.ofRaw g := N17_2Chart.map_eq hcc hch.2.2 hfc
    have hmc : matchCost m.rep g = 0 := by
      rw [← CurveBorel.fd_ofRaw, ← hmg, N17_2Chart.ofRaw_rep]
      exact dist_self m
    have hx : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc m.rep g e < 1 / ((n : ℝ) + 1) := fun n =>
      exists_mc_lt (by rw [hmc]; positivity)
    choose e he' using hx
    have hd : ∀ n x, dist (m.rep x) (g (e n x)) ≤ 1 / ((n : ℝ) + 1) := fun n x =>
      (dist_le_sdist _ _).trans ((le_mc m.rep g (e n) x).trans (he' n).le)
    obtain ⟨⟨α, β⟩, -, φ, hφ, ht⟩ := (isCompact_univ (X := unitInterval × unitInterval)).tendsto_subseq
      (x := fun n => (e n a, e n b)) fun _ => mem_univ _
    have htα : Tendsto (fun n => e (φ n) a) atTop (𝓝 α) := (continuous_fst.tendsto _).comp ht
    have htβ : Tendsto (fun n => e (φ n) b) atTop (𝓝 β) := (continuous_snd.tendsto _).comp ht
    have h1n : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hlim : ∀ (x γ : unitInterval), Tendsto (fun n => e (φ n) x) atTop (𝓝 γ) → m.rep x = g γ := by
      intro x γ hγ
      have h2 : Tendsto (fun n => g (e (φ n) x)) atTop (𝓝 (m.rep x)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1n
        rw [dist_comm]
        exact hd _ _
      exact tendsto_nhds_unique h2 ((g.continuous.tendsto γ).comp hγ)
    have hαβ : α < β := by
      refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' htα htβ fun n => (e (φ n)).monotone hab) fun h => hne ?_
      rw [hlim a α htα, hlim b β htβ, h]
    have hin : Ioo α β ⊆ {t | g t ∈ B.outerᶜ} := by
      intro t ht'
      have hev : ∀ᶠ n in atTop, (e (φ n)).symm t ∈ Icc a b := by
        filter_upwards [htα.eventually_lt_const ht'.1, htβ.eventually_const_lt ht'.2] with n h1 h2
        constructor
        · have := (e (φ n)).symm.monotone h1.le
          rwa [OrderIso.symm_apply_apply] at this
        · have := (e (φ n)).symm.monotone h2.le
          rwa [OrderIso.symm_apply_apply] at this
      have h3 : Tendsto (fun n => m.rep ((e (φ n)).symm t)) atTop (𝓝 (g t)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h1n
        have := hd (φ n) ((e (φ n)).symm t)
        rwa [OrderIso.apply_symm_apply] at this
      exact hUo.isClosed_compl.mem_of_tendsto h3 (hev.mono fun n hn => harc _ hn)
    have hαβ' : (α : ℝ) < β := hαβ
    set a' : ℝ := (2 * α + β) / 3 with ha'
    set b' : ℝ := (α + 2 * β) / 3 with hb'
    have ha0 : 0 ≤ a' := by rw [ha']; linarith [α.2.1, β.2.1]
    have hb1 : b' ≤ 1 := by rw [hb']; linarith [α.2.2, β.2.2]
    refine no_bdry_arc hcs hch.2.2 hcL hcR ha0 (show a' < b' by rw [ha', hb']; linarith) hb1 fun t htt hh => ?_
    have htI : t ∈ unitInterval := ⟨ha0.trans htt.1, htt.2.trans hb1⟩
    have h4 : g ⟨t, htI⟩ ∈ B.outerᶜ := hin
      ⟨show (α : ℝ) < t by have := htt.1; rw [ha'] at this; linarith,
        show t < (β : ℝ) by have := htt.2; rw [hb'] at this; linarith⟩
    refine h4 ?_
    show f (c.rep ⟨t, htI⟩) ∈ B.outer
    rw [← N17_2Chart.run_coe c ⟨t, htI⟩]
    exact hmaps hh
  -- outside these curves, confinement is a measurable condition
  have hS'm : MeasurableSet S' := by
    refine (((N1_1.measurable_start (measurableSet_singleton _)).inter
      (N1_1.measurable_finish (measurableSet_singleton _))).inter (meas_in isClosed_closure)).inter
      (MeasurableSet.iInter fun n => (meas_hits ((hFc n).inter ?_)).compl)
    exact hopen.isClosed_compl
  have hsub : S' ⊆ {A | B.confined A} := by
    rintro m ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, fun y hy => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hy
    have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs
    by_cases hin : m.run s ∈ B.inner
    · exact Or.inl hin
    refine Or.inr ?_
    by_contra hnf
    have hout : m.run s ∈ B.outer := hcl ⟨h3 ⟨s, hsI, rfl⟩, hnf⟩
    rw [← hF] at hout
    obtain ⟨n, hn⟩ := mem_iUnion.1 hout
    refine mem_iInter.1 h4 n ⟨⟨s, hsI⟩, ?_⟩
    rw [← N17_2Chart.run_coe m ⟨s, hsI⟩]
    exact ⟨hn, hin⟩
  have hsup : {A | B.confined A} ⊆ S' ∪ N := by
    rintro m ⟨h1, h2, h3⟩
    by_cases hmN : m ∈ N
    · exact Or.inr hmN
    refine Or.inl ?_
    have hopenTr : ∀ u : unitInterval, m.rep u ≠ B.entry → m.rep u ≠ B.exit → m.rep u ∈ m.openTrace := by
      intro u h4 h5
      refine ⟨u, ⟨lt_of_le_of_ne u.2.1 fun h => h4 ?_, lt_of_le_of_ne u.2.2 fun h => h5 ?_⟩,
        N17_2Chart.run_coe m u⟩
      · rw [← N17_2Chart.run_coe m u, ← h]
        exact h1
      · rw [← N17_2Chart.run_coe m u, h]
        exact h2
    have htrace : m.trace ⊆ closure B.inner := by
      rintro y ⟨s, hs, rfl⟩
      set u0 : unitInterval := ⟨s, hs⟩ with hu0
      rw [show m.run s = m.rep u0 from N17_2Chart.run_coe m u0]
      by_contra hn
      set T : Set unitInterval := {u | u ≤ u0 ∧ m.rep u ∈ closure B.inner} with hT
      have hTc : IsCompact T :=
        ((isClosed_le continuous_id continuous_const).inter
          (isClosed_closure.preimage m.rep.continuous)).isCompact
      have h0T : (0 : unitInterval) ∈ T :=
        ⟨u0.2.1, by rw [← N17_2Chart.run_coe m 0]; exact (show m.run 0 = B.entry from h1) ▸ hstart⟩
      obtain ⟨σ, hσT, hσ⟩ := hTc.exists_isGreatest ⟨_, h0T⟩
      have hσu : σ < u0 := lt_of_le_of_ne hσT.1 fun h => hn (h ▸ hσT.2)
      have hout : Ioc σ u0 ⊆ {u | m.rep u ∈ B.outerᶜ} := by
        intro u hu
        have hun : m.rep u ∉ closure B.inner := fun h => (not_le.2 hu.1) (hσ ⟨hu.2, h⟩)
        have hu' := hopenTr u (fun h => hun (h ▸ hstart)) fun h => hun (h ▸ hfinish)
        rcases h3 hu' with h | h
        · exact absurd (subset_closure h) hun
        · exact hendsOut _ h
      have hcl' : Icc σ u0 ⊆ {u | m.rep u ∈ B.outerᶜ} := by
        rw [← closure_Ioc hσu.ne]
        exact closure_minimal hout (hUo.isClosed_compl.preimage m.rep.continuous)
      refine hmN ⟨σ, u0, hσu.le, fun x hx => hcl' hx, fun h => hn ?_⟩
      exact h ▸ hσT.2
    refine ⟨⟨⟨h1, h2⟩, htrace⟩, mem_iInter.2 fun n => ?_⟩
    rintro ⟨u, huF, hui⟩
    have hout : m.rep u ∈ B.outer := by
      rw [← hF]
      exact mem_iUnion.2 ⟨n, huF⟩
    have hu' := hopenTr u (fun h => hent (h ▸ hout)) fun h => hext' (h ▸ hout)
    rcases h3 hu' with h | h
    · exact hui h
    · exact hendsOut _ h hout
  refine NullMeasurableSet.congr hS'm.nullMeasurableSet (HasSubset.Subset.eventuallyLE hsub |>.antisymm ?_)
  refine ae_le_set.2 (measure_mono_null (fun m hm => ?_) hN0)
  exact (hsup hm.1).resolve_left hm.2

theorem refPaths (p : PairParameters) (hp : p.good) : RefPaths p := by
  intro B hv hopen
  have hlam : 0 < lam p.q := by
    have := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  have hl : -2 < p.left := by
    have : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
    unfold PairParameters.left
    linarith
  have hrr : -2 < p.right := by
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    unfold PairParameters.right
    linarith
  have hw : p.word.legal := N15_5.legal_adjacent hl hrr
  have hcum : ∀ (s : IGBlueprint.Side) (r : ℝ), Word.bare.cum s r = 0 := fun s r => by
    cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hb : Word.bare.legal := by
    refine ⟨?_, fun s r _ => by rw [hcum]; norm_num⟩
    unfold Word.ordered InteractingSLE.IsOrderedForceWord
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hfin : ∀ w : Word, w.legal → IsFiniteMeasure (B.reference p.q w) := by
    intro w hw
    haveI := StageLaw.isProbabilityMeasure_chordal hp.1.1 hw.1
    unfold Ribbon.reference inChart
    infer_instance
  have hconf : ∀ w : Word, w.legal → ∀ᵐ m ∂B.reference p.q w, B.confined m := fun w hw =>
    ae_restrict_mem₀ (confined_null B hv hopen hp.1 hw)
  refine ⟨hfin _ hb, hfin _ hw, ?_, hconf _ hw⟩
  refine (hconf _ hb).and (ae_restrict_of_ae ?_)
  obtain ⟨⟨hext, he0, he1⟩, hio, hcl, hef, hms, hm0, hm1, hmo⟩ := hv
  set f := B.chart with hf
  have hfc : ContinuousOn f (closure half) := hext.2
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hUo : IsOpen B.outer := hext.1.2.1.1
  have hmaps : MapsTo f half B.outer := hext.1.2.2.1.mapsTo
  have hgood := N27_4.ae_interior_chord (k := p.q) hp.1 hb fun s => ⟨0, le_rfl, fun x _ => hcum s _⟩
  have hae : AEMeasurable (fun c : Curve => c.map f) (chordal p.q .bare) :=
    N17_2Chart.aemeasurable_map hcc hfc (hgood.mono fun c hc => hc.2.1.2.2)
  have hO : MeasurableSet {m : Curve | m.openTrace ⊆ B.outer} := by
    have h : ∀ n : ℕ, IsOpen {g : RawCurve | MapsTo g
        {u : unitInterval | 1 / ((n : ℝ) + 2) ≤ u ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)} B.outer} := fun n =>
      ContinuousMap.isOpen_setOf_mapsTo
        ((isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)).isCompact hUo
    have e : {m : Curve | m.openTrace ⊆ B.outer} = Curve.rep ⁻¹' ⋂ n : ℕ, {g : RawCurve | MapsTo g
        {u : unitInterval | 1 / ((n : ℝ) + 2) ≤ u ∧ (u : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)} B.outer} := by
      ext m
      simp only [mem_setOf_eq, mem_preimage, mem_iInter]
      constructor
      · intro hm n u hu
        have h0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
        exact hm ⟨u, ⟨h0.trans_le hu.1, hu.2.trans_lt (by linarith)⟩, N17_2Chart.run_coe m u⟩
      · rintro hm y ⟨s, hs, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hs.1 (sub_pos.2 hs.2))
        have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
        have h3 := (h2.trans_lt hn).le.trans (min_le_left _ _)
        have h4 := (h2.trans_lt hn).le.trans (min_le_right _ _)
        have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs
        rw [show m.run s = m.rep ⟨s, hsI⟩ from N17_2Chart.run_coe m ⟨s, hsI⟩]
        exact hm n ⟨h3, by show s ≤ 1 - 1 / ((n : ℝ) + 2); linarith⟩
    rw [e]
    exact CurveRepMeasurable.measurable_rep (MeasurableSet.iInter fun n => (h n).measurableSet)
  show ∀ᵐ m ∂(chordal p.q .bare).map (fun c => c.map f), m.openTrace ⊆ B.outer
  refine (ae_map_iff hae hO).2 (hgood.mono fun c hc => ?_)
  obtain ⟨hcs, hch, hint⟩ := hc
  have hr : ∀ u, c.rep u ∈ closure half := fun u => hch.2.2 (N17_2Chart.rep_mem_trace c u)
  set g : RawCurve := N17_2Chart.comp f c.rep hfc hr with hg
  have hmg : c.map f = Curve.ofRaw g := N17_2Chart.map_eq hcc hch.2.2 hfc
  have hrep0 : c.rep 0 = pt 0 := (N17_2Chart.run_coe c 0).symm.trans hch.1
  have hrep1 : c.rep 1 = pole := (N17_2Chart.run_coe c 1).symm.trans hch.2.1
  have hg0 : g 0 = B.entry := by
    show f (c.rep 0) = B.entry
    rw [hrep0, he0]
  have hg1 : g 1 = B.exit := by
    show f (c.rep 1) = B.exit
    rw [hrep1, he1]
  have hout : ∀ u : unitInterval, (u : ℝ) ∈ Ioo (0 : ℝ) 1 → g u ∈ B.outer := by
    intro u hu
    show f (c.rep u) ∈ B.outer
    rw [← N17_2Chart.run_coe c u]
    exact hmaps (hint hu)
  have hent : B.entry ∉ B.outer := by
    have := bdry_frontier hext (hch.2.2 ⟨0, ⟨le_rfl, zero_le_one⟩, hch.1⟩) zero_mem_bdry
    rw [he0, hUo.frontier_eq] at this
    exact this.2
  have hext' : B.exit ∉ B.outer := by
    have := bdry_frontier hext (hch.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, hch.2.1⟩) pole_mem_bdry
    rw [he1, hUo.frontier_eq] at this
    exact this.2
  have hne : B.entry ≠ B.exit := by
    intro h
    have h01 := hms ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (show B.model.run 0 = B.model.run 1 from hm0.trans (h.trans hm1.symm))
    exact zero_ne_one h01
  have hginj : Function.Injective g := by
    have hcase : ∀ u : unitInterval, u = 0 ∨ u = 1 ∨ (u : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      intro u
      rcases u.2.1.eq_or_lt with h | h
      · exact Or.inl (Subtype.ext h.symm)
      rcases u.2.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl (Subtype.ext h'))
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    intro u v huv
    rcases hcase u with hu | hu | hu <;> rcases hcase v with hv | hv | hv
    · rw [hu, hv]
    · rw [hu, hv, hg0, hg1] at huv; exact absurd huv hne
    · rw [hu, hg0] at huv; exact absurd (huv ▸ hout v hv) hent
    · rw [hu, hv, hg0, hg1] at huv; exact absurd huv.symm hne
    · rw [hu, hv]
    · rw [hu, hg1] at huv; exact absurd (huv ▸ hout v hv) hext'
    · rw [hv, hg0] at huv; exact absurd (huv ▸ hout u hu) hent
    · rw [hv, hg1] at huv; exact absurd (huv ▸ hout u hu) hext'
    · have h1 : f (c.run u) = f (c.run v) := by
        rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
        exact huv
      exact Subtype.ext (hcs u.2 v.2 (hext.1.2.2.1.injOn (hint hu) (hint hv) h1))
  have hms' : (c.map f).Simple := hmg ▸ N4_5B.simple_ofRaw fun u v h => hginj h
  have hstart : (c.map f).start = B.entry := by rw [hmg, N4_3Rep.start_ofRaw, hg0]
  have hfinish : (c.map f).finish = B.exit := by rw [hmg, N4_3Rep.finish_ofRaw, hg1]
  rintro y ⟨s, hs, rfl⟩
  have hsI : s ∈ unitInterval := Ioo_subset_Icc_self hs
  have htr : (c.map f).run s ∈ range g := by
    rw [← N19_2.trace_ofRaw, ← hmg]
    exact ⟨s, hsI, rfl⟩
  obtain ⟨u, hu⟩ := htr
  rw [← hu]
  refine hout u ⟨lt_of_le_of_ne u.2.1 fun h => ?_, lt_of_le_of_ne u.2.2 fun h => ?_⟩
  · have h' : u = 0 := Subtype.ext h.symm
    rw [h', hg0, ← hstart] at hu
    exact hs.1.ne' (hms' hsI ⟨le_rfl, zero_le_one⟩ hu.symm)
  · have h' : u = 1 := Subtype.ext h
    rw [h', hg1, ← hfinish] at hu
    exact hs.2.ne (hms' hsI ⟨zero_le_one, le_rfl⟩ hu.symm)


end IGBlueprint.E3

end
end
