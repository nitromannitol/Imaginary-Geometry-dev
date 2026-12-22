import IGBlueprint.Lib.ExtWangWuLevelField
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N15_6

/-! # A scale-equivariant field graph

For a word with all marks at the origin the path is a function of the field, and this function can
be chosen to commute with every dilation at every field of a full-measure set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N61_1
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField dilField_apply)
open InteractingSLE (Chart)

theorem dilField_dilField {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 0 < a * b) (g : HField) :
    dilField ha (dilField hb g) = dilField hab g := by
  ext φ
  rw [dilField_apply, dilField_apply, dilField_apply]
  congr 1
  ext z
  rw [InteractingSLE.Sec7.Lemma725RefFull.pushTest_dilation_apply hb,
    InteractingSLE.Sec7.Lemma725RefFull.pushTest_dilation_apply ha,
    InteractingSLE.Sec7.Lemma725RefFull.pushTest_dilation_apply hab]
  push_cast
  rw [mul_assoc (a : ℂ)]
  ring

theorem dilation_comp (a b : ℝ) : dilation a ∘ dilation b = dilation (a * b) := by
  funext p
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * ((b : ℂ) * z)) = pt (((a * b : ℝ) : ℂ) * z)
    push_cast; rw [mul_assoc]

theorem map_dilation_dilation {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : Curve) :
    (c.map (dilation a)).map (dilation b) = c.map (dilation (b * a)) := by
  rw [map_comp_curve (continuous_dilation ha) (continuous_dilation hb), dilation_comp]

theorem map_dilation_one (c : Curve) : c.map (dilation 1) = c := by
  have : dilation 1 = id := by
    funext p
    cases p using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; simp
  rw [this, map_id_curve]

theorem measurable_dilField_exp :
    Measurable fun p : ℝ × HField => dilField (Real.exp_pos p.1) p.2 := by
  have hne : ∀ t : ℝ, ((Real.exp t : ℝ) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have hmH : ∀ t : ℝ, ∀ z : ℂ, z ∈ H ↔ z / ((Real.exp t : ℝ) : ℂ) ∈ H := fun t z => by
    show 0 < z.im ↔ 0 < (z / ((Real.exp t : ℝ) : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact ⟨fun h => div_pos h (Real.exp_pos t), fun h => (div_pos_iff_of_pos_right
      (Real.exp_pos t)).1 h⟩
  have h := N4_6FieldRandom.measurable_pullAdd_family (Ω := ℝ) (U := hWin) (V := hWin)
    (F := fun t z => z / ((Real.exp t : ℝ) : ℂ)) (G := fun t z => ((Real.exp t : ℝ) : ℂ) * z)
    (b := fun _ _ => 0) (fun t => (differentiable_id.div_const _).differentiableOn)
    (fun t x _ y _ h => (div_left_inj' (hne t)).1 h) (fun t z hz => (hmH t z).1 hz)
    (fun t => continuousOn_const) (fun t z _ => mul_div_cancel₀ z (hne t))
    (fun z => by
      by_cases hz : z ∈ H
      · convert MeasurableSet.univ using 1
        ext t
        refine ⟨fun _ => trivial, fun _ => ⟨((Real.exp t : ℝ) : ℂ) * z, ?_, ?_⟩⟩
        · refine (hmH t _).2 ?_
          rwa [mul_div_cancel_left₀ z (hne t)]
        · exact mul_div_cancel_left₀ z (hne t)
      · convert MeasurableSet.empty using 1
        ext t
        refine ⟨?_, fun h => h.elim⟩
        rintro ⟨y, hy, rfl⟩
        exact hz ((hmH t y).1 hy))
    (fun z => by fun_prop) measurable_const
  have he : (fun p : ℝ × HField => dilField (Real.exp_pos p.1) p.2) =
      fun p => pullAdd hWin (fun z => z / ((Real.exp p.1 : ℝ) : ℂ)) (fun _ => 0) p.2 :=
    funext fun p => dilField_eq_pull _ _
  rw [he]
  exact h

section CurveDil

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem measurable_map_dilation_exp :
    Measurable fun p : ℝ × Curve => p.2.map (dilation (Real.exp (-p.1))) := by
  have hc : ∀ t : ℝ, Continuous (dilation (Real.exp (-t))) := fun t =>
    continuous_dilation (Real.exp_pos _).ne'
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  have : CompactSpace (univ : Set Sph) := isCompact_iff_compactSpace.1 hK
  let f : ℝ → C((univ : Set Sph), Sph) := fun t =>
    ⟨fun z => dilation (Real.exp (-t)) z, (hc t).comp continuous_subtype_val⟩
  have hf : Measurable f := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    show Measurable fun t : ℝ => dilation (Real.exp (-t)) u
    obtain ⟨u, hu⟩ := u
    cases u using OnePoint.rec with
    | infty => exact measurable_const
    | coe z =>
      have : Continuous fun t : ℝ => pt (((Real.exp (-t) : ℝ) : ℂ) * z) :=
        OnePoint.continuous_coe.comp (by fun_prop)
      exact this.measurable
  have h1 := (N4_6RandomMap.measurable_rawImage hK ⟨pole, trivial⟩).comp
    ((hf.comp measurable_fst).prodMk (measurable_snd (α := ℝ) (β := Curve)))
  have he : (fun p : ℝ × Curve => p.2.map (dilation (Real.exp (-p.1)))) =
      fun p => Curve.ofRaw (N4_6RandomMap.rawImage (f p.1) p.2) :=
    funext fun p => (N4_6RandomMap.rawImage_eq hK (hc p.1).continuousOn (fun _ => rfl)
      (subset_univ _)).symm
  rw [he]
  exact CurveBorel.continuous_ofRaw.measurable.comp h1

end CurveDil

/-- The dilated reading of a function `J` of the field. -/
def dilRead (J : HField → Curve) (t : ℝ) (g : HField) : Curve :=
  (J (dilField (Real.exp_pos t) g)).map (dilation (Real.exp (-t)))

theorem measurable_dilRead {J : HField → Curve} (hJ : Measurable J) :
    Measurable fun p : ℝ × HField => dilRead J p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × HField => (p.1, J (dilField (Real.exp_pos p.1) p.2)) :=
    measurable_fst.prodMk (hJ.comp measurable_dilField_exp)
  have h2 := Measurable.comp (g := fun p : ℝ × Curve => p.2.map (dilation (Real.exp (-p.1))))
    (f := fun p : ℝ × HField => (p.1, J (dilField (Real.exp_pos p.1) p.2)))
    measurable_map_dilation_exp h1
  exact h2

theorem dilRead_dilField (J : HField → Curve) (t : ℝ) {k : ℝ} (hk : 0 < k) (g : HField) :
    dilRead J t (dilField hk g) = (dilRead J (t + Real.log k) g).map (dilation k) := by
  have hpos : 0 < Real.exp t * k := mul_pos (Real.exp_pos _) hk
  have he : Real.exp (t + Real.log k) = Real.exp t * k := by
    rw [Real.exp_add, Real.exp_log hk]
  have he' : dilField (Real.exp_pos (t + Real.log k)) g = dilField hpos g := by
    ext φ
    rw [dilField_apply, dilField_apply]
    congr 1
    ext z
    rw [InteractingSLE.Sec7.Lemma725RefFull.pushTest_dilation_apply (Real.exp_pos _),
      InteractingSLE.Sec7.Lemma725RefFull.pushTest_dilation_apply hpos, he]
  have he2 : k * Real.exp (-(t + Real.log k)) = Real.exp (-t) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log k), Real.exp_log hk]
    field_simp
  unfold dilRead
  rw [dilField_dilField _ hk hpos, he', map_dilation_dilation (Real.exp_pos _).ne' hk.ne', he2]

theorem isProb_coupled {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (coupled q w) := by
  obtain ⟨e, X, h, ⟨hX, ⟨F, B, hP, -⟩, -⟩, hm, hlaw⟩ := N37_3.coupled_spec hq hw
  rw [← hlaw]
  infer_instance

theorem isProb_field {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (w.field q) := by
  have := isProb_coupled hq hw
  rw [← N37_3.coupled_snd hq hw]
  infer_instance

theorem ae_dilRead_aux {μ : Measure (Curve × HField)} {J : HField → Curve}
    (hJae : ∀ᵐ p ∂μ, J p.2 = p.1) (k : ℝ) (hk : 0 < k)
    (hd : μ.map (fun p => (p.1.map (dilation k), dilField hk p.2)) = μ) :
    ∀ᵐ p ∂μ, J (dilField hk p.2) = p.1.map (dilation k) := by
  have hD : Measurable (fun p : Curve × HField => (p.1.map (dilation k), dilField hk p.2)) :=
    ((measurable_cmap (continuous_dilation hk.ne')).comp measurable_fst).prodMk
      ((measurable_dilField _).comp measurable_snd)
  have h1 := hJae
  rw [← hd] at h1
  exact ae_of_ae_map (p := fun p : Curve × HField => J p.2 = p.1) hD.aemeasurable h1

theorem measurable_section {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {f : X → Y → Z} (h : Measurable fun p : X × Y => f p.1 p.2) (t : X) :
    Measurable (f t) := h.comp measurable_prodMk_left

/-- The graph of a dilation-invariant pair law commutes with each dilation. -/
theorem ae_dilRead_of {μ : Measure (Curve × HField)} {J : HField → Curve} (hJ : Measurable J)
    (hJae : ∀ᵐ p ∂μ, J p.2 = p.1) (t : ℝ)
    (hd : μ.map (fun p => (p.1.map (dilation (Real.exp t)), dilField (Real.exp_pos t) p.2)) = μ) :
    ∀ᵐ g ∂μ.map Prod.snd, dilRead J t g = J g := by
  have h2 := ae_dilRead_aux hJae _ _ hd
  have hTt : Measurable (dilRead J t) := measurable_section (measurable_dilRead hJ) t
  have hSm := measurableSet_eq_fun hTt hJ
  refine (ae_map_iff (p := fun g : HField => dilRead J t g = J g)
    measurable_snd.aemeasurable hSm).2 ?_
  filter_upwards [h2, hJae] with p hp hp'
  have e1 : dilRead J t p.2 = (p.1.map (dilation (Real.exp t))).map (dilation (Real.exp (-t))) :=
    congrArg (fun c : Curve => c.map (dilation (Real.exp (-t)))) hp
  have e2 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [e1, hp', map_dilation_dilation (Real.exp_pos t).ne' (Real.exp_pos (-t)).ne', e2,
    map_dilation_one]

theorem paired_dil_self {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered)
    (hwd : ∀ k, wdil k w = w) (t : ℝ) :
    (paired q w).map (fun p => (p.1.map (dilation (Real.exp t)), dilField (Real.exp_pos t) p.2)) =
      paired q w :=
  (paired_dil hq hw (Real.exp_pos t)).trans (congrArg (paired q) (hwd _))

theorem ae_dilRead {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered)
    (hwd : ∀ k, wdil k w = w) (t : ℝ) :
    ∀ᵐ g ∂w.field q, dilRead (graphPath q w) t g = graphPath q w g := by
  have hG := N15_6.fieldGraph_graphPath hq hw
  have h := ae_dilRead_of hG.1 hG.2 t (paired_dil_self hq hw hwd t)
  exact (N37_3.paired_snd hq hw) ▸ h

/-- **The scale-equivariant graph.** -/
theorem exists_equivariant {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered)
    (hwd : ∀ k, wdil k w = w) :
    ∃ (G : HField → Curve) (E : Set HField),
      (∀ᵐ g ∂w.field q, g ∈ E ∧ G g = graphPath q w g) ∧
      ∀ g ∈ E, ∀ k, ∀ hk : 0 < k, dilField hk g ∈ E ∧ G (dilField hk g) = (G g).map (dilation k) := by
  have hG := N15_6.fieldGraph_graphPath hq hw
  have hfix := ae_dilRead hq hw hwd
  have := isProb_field hq hw
  have hS := measurableSet_eq_fun (measurable_dilRead hG.1)
    (hG.1.comp (measurable_snd (α := ℝ) (β := HField)))
  generalize graphPath q w = J at hG hfix hS ⊢
  have hall : ∀ᵐ g ∂w.field q, ∀ᵐ t ∂(volume : Measure ℝ), dilRead J t g = J g :=
    (Measure.ae_ae_comm hS).1 (Eventually.of_forall hfix)
  let E : Set HField := {g | ∃ y, ∀ᵐ t ∂(volume : Measure ℝ), dilRead J t g = y}
  let G : HField → Curve :=
    fun g => Classical.epsilon fun y => ∀ᵐ t ∂(volume : Measure ℝ), dilRead J t g = y
  have huniq : ∀ g y, (∀ᵐ t ∂(volume : Measure ℝ), dilRead J t g = y) → G g = y := by
    intro g y hy
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), dilRead J t g = G g :=
      Classical.epsilon_spec (p := fun y => ∀ᵐ t ∂(volume : Measure ℝ), dilRead J t g = y) ⟨y, hy⟩
    obtain ⟨t, h2, h3⟩ := (h1.and hy).exists
    exact h2.symm.trans h3
  refine ⟨G, E, ?_, fun g hg k hk => ?_⟩
  · filter_upwards [hall] with g hg
    exact ⟨⟨_, hg⟩, huniq g _ hg⟩
  · obtain ⟨y, hy⟩ := hg
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), dilRead J (t + Real.log k) g = y :=
      (measurePreserving_add_right volume (Real.log k)).quasiMeasurePreserving.ae hy
    have h2 : ∀ᵐ t ∂(volume : Measure ℝ), dilRead J t (dilField hk g) = y.map (dilation k) := by
      filter_upwards [h1] with t ht
      rw [dilRead_dilField, ht]
    exact ⟨⟨_, h2⟩, by rw [huniq _ _ h2, huniq g y hy]⟩

end IGBlueprint.Lib.ExtWangWuLevel
