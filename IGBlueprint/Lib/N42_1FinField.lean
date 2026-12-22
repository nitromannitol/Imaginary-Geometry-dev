import IGBlueprint.Lib.N42_1FinSame
import IGBlueprint.Lib.N42_1FinFibLaw
import IGBlueprint.Lib.N25_6FinRay
import InteractingSLE.Spec.Supplement.FlowDilateCov

/-!
# Node 42.1: the field of a word under the moves of the walk

* `field_char`, `map_eq_field`: the field of a word is given by its characters.
* `mean_turn`, `mean_root`, `mean_word`: the means of the words `turnW k w δ`, `v.atNewRoot k y` and of
  the first word.
* `map_turn`, `map_root`: a height added to the field, and a translation of the root.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L
open InteractingSLE (Chart)

variable {k : ℝ} {b : Steps} {w v : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω}
  [IsProbabilityMeasure κ] {Y : Ω → HField}

theorem field_char (k : ℝ) (w : Word) (φ : HTest) :
    ∫ T, cis (T φ) ∂w.field k = charGaussian (∫ z, w.mean k z * φ z) (gc IGBlueprint.H φ φ) := by
  simp only [cis_eq]
  rw [Word.field, N37_3.integral_exp_gffLaw (N37_3.locInt_mean k w), charGaussian]
  congr 1
  push_cast
  congr 1
  rw [show (hWin : Set ℂ) = IGBlueprint.H from rfl]
  ring

omit [IsProbabilityMeasure κ] in
theorem char_of_map (hY : Measurable Y) (h : κ.map Y = w.field k) (φ : HTest) :
    ∫ ω, cis (Y ω φ) ∂κ = charGaussian (∫ z, w.mean k z * φ z) (gc IGBlueprint.H φ φ) := by
  rw [← field_char, ← h, integral_map hY.aemeasurable]
  exact (measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable

theorem map_eq_field (hY : Measurable Y)
    (h : ∀ φ : HTest, ∫ ω, cis (Y ω φ) ∂κ = charGaussian (∫ z, w.mean k z * φ z) (gc IGBlueprint.H φ φ)) :
    κ.map Y = w.field k := by
  have := N7_1F.isProb_word k w
  have : IsProbabilityMeasure (κ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  refine N37_3.fld_ext fun φ => ?_
  have h1 := h φ
  rw [← field_char, ← integral_map (φ := Y) (f := fun T : HField => cis (T φ)) hY.aemeasurable
    (measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable] at h1
  simpa only [cis_eq] using h1

/-! ### Means -/

theorem marks_finite (w : Word) : (w.marks).Finite := N7_1H.finite_marks w

theorem mean_eq {g : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite) {m : ℂ → ℝ}
    (hm : InteractingSLE.IsBoundedHarmonicExtension g S m)
    (h : ∀ x, x ∉ S → x ∉ w.marks → w.heights k x = g x) : EqOn (w.mean k) m IGBlueprint.H := by
  have h1 := N37_3.mean_spec k w
  refine N37_3K0.eqOn_of_isBHE (g := g) (hS.union (marks_finite w)) hS ⟨h1.1, h1.2.1, fun x hx => ?_⟩ hm
  rw [← h x (fun h' => hx (Or.inl h')) fun h' => hx (Or.inr h')]
  exact h1.2.2 x fun h' => hx (Or.inr h')

theorem mean_turn (hk : 0 < k) (w : Word) (δ : ℝ) :
    EqOn ((turnW k w δ).mean k) (fun z => w.mean k z + δ * chi k) IGBlueprint.H := by
  have h1 := N37_3.mean_spec k w
  obtain ⟨C, hC⟩ := h1.2.1
  refine mean_eq (marks_finite w) (g := fun x => w.heights k x + δ * chi k)
    ⟨fun z hz => (h1.1 z hz).add (InnerProductSpace.harmonicAt_const _), ⟨C + |δ * chi k|, fun z hz =>
      (abs_add_le _ _).trans (by linarith [hC z hz])⟩, fun x hx => (h1.2.2 x hx).add_const _⟩ fun x hx _ => ?_
  exact turnW_heights hk w δ fun h0 => hx ((N7_1H.mem_marks w x).2 (Or.inl h0))

theorem mean_shift {g : ℝ → ℝ} {S : Set ℝ} {m : ℂ → ℝ} (y : ℝ)
    (hm : InteractingSLE.IsBoundedHarmonicExtension g S m) :
    InteractingSLE.IsBoundedHarmonicExtension (fun x => g (x + y)) {x | x + y ∈ S}
      fun z => m (z + (y : ℂ)) := by
  have hc := conf_shift y
  have h4 := (hm.comp_aff (a := 1) (m := y) one_pos (g' := fun x => g (x + y)) (S' := {x | x + y ∈ S})
    fun x hx => ⟨by rw [one_mul]; exact hx, by rw [one_mul]⟩).1
  obtain ⟨h1, ⟨C, hC⟩, h3⟩ := hm
  refine ⟨?_, ⟨C, fun z hz => hC _ (hc.maps hz)⟩, fun x hx => ?_⟩
  · convert h4 using 2 with z
    unfold InteractingSLE.FlowDilate.aff
    rw [one_smul]
  · have h5 : Tendsto (fun z : ℂ => z + (y : ℂ)) (𝓝[IGBlueprint.H] (x : ℂ))
        (𝓝[IGBlueprint.H] ((x + y : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hc.maps hz⟩
      rw [Complex.ofReal_add]
      exact ((continuous_id.add continuous_const).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
    exact (h3 (x + y) hx).comp h5

theorem mean_root (hk : 0 < k) (v : Word) (y : ℝ) :
    EqOn ((v.atNewRoot k y).mean k) (fun z => v.mean k (z + (y : ℂ))) IGBlueprint.H := by
  have hS : {x | x + y ∈ v.marks}.Finite := (marks_finite v).preimage (add_left_injective y).injOn
  refine mean_eq hS (mean_shift y (N37_3.mean_spec k v)) fun x hx hx' => ?_
  have h0 : x ≠ 0 := fun h => hx' ((N7_1H.mem_marks _ x).2 (Or.inl h))
  have h1 := N5_2Fin.heights_value hk (breaks_valid k v) y 0 h0 fun h => hx (breaks_iff.1 h)
  rw [zero_mul, add_zero] at h1
  exact h1

theorem mean_word (hk : 0 < k) (hb : b.valid) : EqOn ((b.word k 0 0).mean k) b.mean IGBlueprint.H := by
  refine mean_eq b.changes.finite_toSet (N25_6Fin.mean_spec hb) fun x hx hx' => ?_
  have h0 : x ≠ 0 := fun h => hx' ((N7_1H.mem_marks _ x).2 (Or.inl h))
  rw [N5_2Fin.heights_value hk hb 0 0 h0 (by rw [add_zero]; exact hx), zero_mul, add_zero, add_zero]

/-! ### The moves of a field -/

theorem measurable_shift (c : ℝ) : Measurable fun g : HField => shift g c :=
  N25_2.measurable_add_fld _

theorem map_turn (hk : 0 < k) (hY : Measurable Y) (h : κ.map Y = w.field k) (δ : ℝ) :
    κ.map (fun ω => shift (Y ω) (δ * chi k)) = (turnW k w δ).field k := by
  refine map_eq_field ((measurable_shift _).comp hY) fun φ => ?_
  have h1 : ∀ ω, cis (shift (Y ω) (δ * chi k) φ) = cis (δ * chi k * mass φ) * cis (Y ω φ) := fun ω => by
    rw [N25_2Pin.shift_apply, ← cis_add, add_comm]
  simp only [h1]
  rw [integral_const_mul, char_of_map hY h, charGaussian_eq, charGaussian_eq, ← mul_assoc, ← cis_add,
    N37_3K0.integral_eq_of_eqOn (mean_turn hk w δ)]
  congr 2
  have hi := N4_6FieldCompose.integrable_mul_test (U := hWin) (a := w.mean k)
    (fun z hz => ((N37_3.mean_spec k w).1 z hz).1.continuousAt.continuousWithinAt) φ
  have hi' : Integrable fun z => δ * chi k * φ z :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
  simp only [add_mul]
  rw [integral_add hi hi', integral_const_mul]
  unfold mass
  ring_nf

/-! ### Transport of tests -/

variable {f : ℂ → ℂ} {m : ℂ → ℝ}

theorem Conf.chart (hf : Conf f) (m : ℂ → ℝ) : (N4_5J.pchart f m).IsConformal :=
  N4_5J.isConformal_pchart hf.hol hf.maps hf.inj

/-- The transport of tests by a conformal map. -/
def Conf.push (hf : Conf f) : HTest →L[ℝ] HTest := Chart.pushTest (hf.chart fun _ => 0)

theorem Conf.coe_dom (hf : Conf f) (m : ℂ → ℝ) :
    ((N4_5J.pchart f m).dom : Set ℂ) = f '' IGBlueprint.H := (hf.chart m).coe_dom

theorem Conf.push_eq (hf : Conf f) (m : ℂ → ℝ) (φ : HTest) :
    Chart.pushTest (hf.chart m) φ = hf.push φ := by
  ext z
  unfold Conf.push
  rw [Chart.coe_pushTest, Chart.coe_pushTest, hf.coe_dom, hf.coe_dom]
  rfl

/-- The rule of a pullback by a conformal map. -/
theorem Conf.pull (hf : Conf f) (hm : ContinuousOn m IGBlueprint.H) (h : HField) (φ : HTest) :
    pullAdd hWin f m h φ = h (hf.push φ) + ∫ z, m z * φ z := by
  have h1 := N4_5J.pullAdd_eq_pchart (hf.chart m) hf.inj hm (-1) h
  simp only [neg_neg, one_mul] at h1
  have h2 : pullAdd hWin f m h = pullAdd hWin f (fun z => m z) h := rfl
  rw [h2, h1, Chart.chartTransport_apply (hf.chart m) (N4_5J.locInt_lift hf.inj hm), one_mul, zero_mul,
    add_zero, one_mul, N4_5J.integral_lift hf.inj, hf.push_eq]

theorem Conf.push_sub (hf : Conf f) (φ : HTest) : tsupport (hf.push φ : ℂ → ℝ) ⊆ f '' IGBlueprint.H := by
  have h := Chart.tsupport_pushTest_subset (hf.chart fun _ => 0) φ
  rwa [hf.coe_dom] at h

theorem Conf.push_surj (hf : Conf f) (ψ : HTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ f '' IGBlueprint.H) :
    ∃ φ, hf.push φ = ψ :=
  InteractingSLE.Chart.exists_pushTest_eq (hf.chart fun _ => 0) ψ (by rw [hf.coe_dom]; exact h)

theorem Conf.push_int (hf : Conf f) (φ : HTest) (g : ℂ → ℝ) :
    ∫ z, g z * hf.push φ z = ∫ z, g (f z) * φ z :=
  Chart.integral_mul_pushTest (hf.chart fun _ => 0) φ g

theorem Conf.isOpen (hf : Conf f) {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) : IsOpen (f '' V) :=
  SmallGammaGeodesics.CC.isOpen_image_conf hV (hf.hol.mono hVH) (hf.inj.mono hVH)

/-- The Green form in the image chart. -/
theorem Conf.push_cov (hf : Conf f) {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (φ ψ : HTest) :
    gc (f '' V) (hf.push φ) (hf.push ψ) = gc V φ ψ := by
  have hsub : f '' V ⊆ ((N4_5J.pchart f fun _ => 0).dom : Set ℂ) := by
    rw [hf.coe_dom]
    exact image_mono hVH
  have h1 := InteractingSLE.Restart.MarkovChart.zeroGFFTestCov_pushTest_chartPre (hf.chart fun _ => 0)
    (hf.isOpen hV hVH) (by rw [sdiff_eq_empty.2 hsub]; exact isOpen_empty) φ ψ
  refine h1.trans ?_
  have h2 : InteractingSLE.Restart.MarkovChart.chartPre (N4_5J.pchart f fun _ => 0) (f '' V) = V := by
    ext z
    constructor
    · rintro ⟨h3, z', h4, h5⟩
      exact hf.inj (hVH h4) h3 h5 ▸ h4
    · exact fun h3 => ⟨hVH h3, z, h3, rfl⟩
  rw [h2]

theorem Conf.meas_pull (hf : Conf f) (hm : ContinuousOn m IGBlueprint.H) :
    Measurable fun h : HField => pullAdd hWin f m h := by
  refine N37_3.measurable_fld_iff.2 fun φ => ?_
  simp only [hf.pull hm]
  exact (LQGMetric.measurable_distOn_apply (hf.push φ)).add_const _

theorem image_shift (y : ℝ) : (fun z : ℂ => z + (y : ℂ)) '' IGBlueprint.H = IGBlueprint.H := by
  refine subset_antisymm (image_subset_iff.2 (conf_shift y).maps) fun z hz => ⟨z - (y : ℂ), ?_, by ring⟩
  show 0 < (z - (y : ℂ)).im
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact hz

/-- A translation of the root. -/
theorem map_root (hk : 0 < k) (hY : Measurable Y) (h : κ.map Y = v.field k) (y : ℝ) :
    κ.map (fun ω => pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) (Y ω)) = (v.atNewRoot k y).field k := by
  have hc := conf_shift y
  refine map_eq_field ((hc.meas_pull continuousOn_const).comp hY) fun φ => ?_
  simp only [hc.pull continuousOn_const, zero_mul, integral_zero, add_zero]
  rw [char_of_map hY h, hc.push_int, N37_3K0.integral_eq_of_eqOn (mean_root hk v y)]
  have h1 := hc.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
  rw [show (fun z : ℂ => z + (y : ℂ)) '' QuantumZipper.H = IGBlueprint.H from image_shift y] at h1
  rw [h1]
  rfl

/-- The field of the first word. -/
theorem field_word (hk : 0 < k) (hb : b.valid) : (b.word k 0 0).field k = b.law := by
  have h1 : IsProbabilityMeasure ((b.word k 0 0).field k) := N7_1F.isProb_word k _
  refine Eq.symm ?_
  unfold Steps.law
  have h2 : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => ((N25_6Fin.mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have h3 : IsProbabilityMeasure (gffLaw hWin b.mean) := (N25_2.gff_gffLaw N37_3.hWin_adm h2).1
  refine N37_3.fld_ext fun φ => ?_
  rw [Word.field, N37_3.integral_exp_gffLaw h2, N37_3.integral_exp_gffLaw (N37_3.locInt_mean k _),
    N37_3K0.integral_eq_of_eqOn (mean_word hk hb)]

end IGBlueprint.Lib.N42_1Fin
