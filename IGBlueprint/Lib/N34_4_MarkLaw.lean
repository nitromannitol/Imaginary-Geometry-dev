import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N27_1Law
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import Batteries.Tactic.OpenPrivate

/-!
# Node 34.4, the reading at the mark: the general pieces

Parameters of the flow seed; the continuous rays form a measurable set; almost sure statements about a value of a standard Borel
sample hold for the law of the value; whether a lens contains a given point is a Borel
property of its closed chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (fp)
open private chart_image_half from IGBlueprint.Lib.N29_8NameUnique

/-- The flow seed is good, of parameter below four, and the opening `π` lies in its range. -/
theorem seed_facts (k : ℝ) (hk : flowing k) :
    (fp k).good ∧ (fp k).q < 4 ∧ (3*π/2 - π/2 : ℝ) ∈ Ioo 0 ((fp k).r/(fp k).σ) := by
  obtain ⟨hchi, hper⟩ := flow_params k hk.1 hk.2
  refine ⟨N27_1.flow_good' hk, hk.2, ?_, ?_⟩
  · linarith [Real.pi_pos]
  · change _ < (Seed.flow k 0 0).r / chi k
    rw [hper, mul_div_cancel_right₀ _ hchi.ne']
    linarith [Real.pi_pos]

/-- The rays all of whose terms are continuous. `Ray` carries a product σ-algebra over all
times and is not standard Borel; this subset is. -/
def goodRays : Set Ray :=
  {a | ∀ n, Continuous (a n).U ∧ Continuous (a n).η ∧ Continuous (a n).X}

open Classical in
theorem goodRays_measurable : MeasurableSet goodRays := by
  have h : ∀ n, MeasurableSet {a : Ray |
      Continuous (a n).U ∧ Continuous (a n).η ∧ Continuous (a n).X} := by
    intro n
    have hb : Measurable (fun e : PlaneRay =>
        (e.U, e.X, e.η, decide (Continuous e.U ∧ Continuous e.η), decide (Continuous e.X))) :=
      comap_measurable _
    have h1 := (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp hb)))).comp (measurable_pi_apply (X := fun _ : ℕ => PlaneRay) n)
    have h2 := (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp hb)))).comp (measurable_pi_apply (X := fun _ : ℕ => PlaneRay) n)
    have := (h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton true))
    convert this using 1
    ext a
    simp [and_assoc]
  rw [show goodRays = ⋂ n, {a : Ray |
      Continuous (a n).U ∧ Continuous (a n).η ∧ Continuous (a n).X} by
    ext a; simp [goodRays]]
  exact MeasurableSet.iInter h

/-- The image of a Borel set in a standard Borel space is null measurable. -/
private theorem nullMeasurable_image {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {g : X → Y} (hg : Measurable g) {G : Set X}
    (hG : MeasurableSet G) (ν : Measure Y) [IsFiniteMeasure ν] :
    NullMeasurableSet (g '' G) ν := by
  letI := upgradeStandardBorel Y
  exact InteractingSLE.analyticSet_nullMeasurableSet (hG.analyticSet_image hg) ν

private theorem ae_map_borel {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → Y) (hg : Measurable g) (Q : Y → Prop) (hQ : ∀ᵐ x ∂μ, Q (g x)) :
    ∀ᵐ y ∂μ.map g, Q y := by
  obtain ⟨M, hsub, hM, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have hn := nullMeasurable_image hg hM.compl (μ.map g)
  have h0 : (μ.map g) (g '' Mᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hg.aemeasurable hn.compl]
    refine measure_mono_null (fun x hx => ?_) hM0
    by_contra hxM
    exact hx ⟨x, hxM, rfl⟩
  refine ae_iff.2 (measure_mono_null (fun y hy => ?_) h0)
  rintro ⟨x, hx, rfl⟩
  exact hy (by
    by_contra hQx
    exact hx (hsub hQx))

private theorem null_set_borel {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → Y) (hg : Measurable g) (S : Set Y) (E : Set X) (hE : NullMeasurableSet E μ)
    (h : ∀ᵐ x ∂μ, x ∈ E ↔ g x ∈ S) :
    ∃ S', MeasurableSet S' ∧ ∀ᵐ x ∂μ, g x ∈ S' ↔ g x ∈ S := by
  obtain ⟨E', hE', hEE⟩ := hE
  have hall : ∀ᵐ x ∂μ, (x ∈ E ↔ g x ∈ S) ∧ (x ∈ E ↔ x ∈ E') := by
    filter_upwards [h, hEE.mem_iff] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨M, hsub, hM, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hgood : ∀ x ∈ Mᶜ, (x ∈ E ↔ g x ∈ S) ∧ (x ∈ E ↔ x ∈ E') := fun x hx => by
    by_contra hc
    exact hx (hsub hc)
  obtain ⟨S', hS', hSS⟩ := nullMeasurable_image hg (hM.compl.inter hE') (μ.map g)
  refine ⟨S', hS', ?_⟩
  have h1 : ∀ᵐ x ∂μ, g x ∈ g '' (Mᶜ ∩ E') ↔ g x ∈ S' :=
    ae_of_ae_map hg.aemeasurable hSS.mem_iff
  have h2 : ∀ᵐ x ∂μ, x ∈ Mᶜ := by
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) hM0)
    by_contra hxM
    exact hx hxM
  filter_upwards [h1, h2] with x e1 e2
  rw [← e1]
  constructor
  · rintro ⟨x', ⟨hx', hxE⟩, e⟩
    have := hgood x' hx'
    exact e ▸ this.1.1 (this.2.2 hxE)
  · intro hxS
    have := hgood x e2
    exact ⟨x, ⟨e2, this.2.1 (this.1.2 hxS)⟩, rfl⟩

/-- On a standard Borel sample an almost sure statement about a value holds for its law,
when the values lie a.s. in an embedded standard Borel space. -/
theorem ae_map_standard {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → Y) (hg : Measurable g)
    (ι : Z → Y) (hι : MeasurableEmbedding ι) (hr : ∀ᵐ x ∂μ, g x ∈ range ι)
    (Q : Y → Prop) (hQ : ∀ᵐ x ∂μ, Q (g x)) : ∀ᵐ y ∂μ.map g, Q y := by
  obtain ⟨r, hrm, hrι⟩ := hι.exists_measurable_extend (g := id) measurable_id
    (fun _ => inferInstance)
  have hg' : Measurable (r ∘ g) := hrm.comp hg
  have he : ∀ᵐ x ∂μ, ι ((r ∘ g) x) = g x := by
    filter_upwards [hr] with x ⟨z, hz⟩
    have : r (ι z) = z := congrFun hrι z
    simp only [Function.comp_apply, ← hz, this]
  have hmap : μ.map g = (μ.map (r ∘ g)).map ι := by
    rw [Measure.map_map hι.measurable hg']
    exact Measure.map_congr (he.mono fun x hx => hx.symm)
  rw [hmap, hι.ae_map_iff]
  refine ae_map_borel μ (r ∘ g) hg' (fun z => Q (ι z)) ?_
  filter_upwards [he, hQ] with x e q
  rwa [e]

/-- A set of values whose preimage is null measurable has a Borel version along the sample. -/
theorem null_set_standard {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → Y) (hg : Measurable g)
    (ι : Z → Y) (hι : MeasurableEmbedding ι) (hr : ∀ᵐ x ∂μ, g x ∈ range ι)
    (S : Set Y) (E : Set X) (hE : NullMeasurableSet E μ)
    (h : ∀ᵐ x ∂μ, x ∈ E ↔ g x ∈ S) :
    ∃ S', MeasurableSet S' ∧ ∀ᵐ x ∂μ, g x ∈ S' ↔ g x ∈ S := by
  obtain ⟨r, hrm, hrι⟩ := hι.exists_measurable_extend (g := id) measurable_id
    (fun _ => inferInstance)
  have hg' : Measurable (r ∘ g) := hrm.comp hg
  have he : ∀ᵐ x ∂μ, ι ((r ∘ g) x) = g x := by
    filter_upwards [hr] with x ⟨z, hz⟩
    have : r (ι z) = z := congrFun hrι z
    simp only [Function.comp_apply, ← hz, this]
  have h' : ∀ᵐ x ∂μ, x ∈ E ↔ (r ∘ g) x ∈ ι ⁻¹' S := by
    filter_upwards [h, he] with x h1 e
    rw [mem_preimage, e]
    exact h1
  obtain ⟨S', hS', hSS⟩ := null_set_borel μ (r ∘ g) hg' (ι ⁻¹' S) E hE h'
  refine ⟨ι '' S', hι.measurableSet_image.2 hS', ?_⟩
  filter_upwards [hSS, he] with x h1 e
  rw [← e, hι.injective.mem_set_image]
  exact h1

/-- Whether a lens contains `m` is a Borel property of its closed chart. -/
theorem window_read (m : ℂ) (hm : m ≠ 0) :
    ∃ W : Set SphereMap, MeasurableSet W ∧ ∀ l : Lens, l.valid → ∀ F : SphereMap,
      EqOn F l.chart (closure half) → (F ∈ W ↔ m ∈ l.physical) := by
  let y : ℤ → ℂ := fun n => Complex.log m + n * (2*π*Complex.I)
  let q : ℤ → ℂ := fun n =>
    squeeze (y n).re + ((1-|squeeze (y n).re|)*squeeze (y n).im : ℝ)*Complex.I
  have hq : ∀ n, packed (y n) = pt (q n) := fun n => rfl
  let K : ℕ → Set ℂ := fun N => Metric.closedBall 0 N ∩ {z | 1/((N:ℝ)+1) ≤ z.im}
  have hK : ∀ N, IsCompact (K N) := fun N =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : ∀ N, K N ⊆ H := fun N z hz => by
    have h1 : (0:ℝ) < 1/((N:ℝ)+1) := by positivity
    exact lt_of_lt_of_le h1 hz.2
  have hD : ∀ N, ∃ D, D ⊆ K N ∧ D.Countable ∧ K N ⊆ closure D := fun N =>
    (TopologicalSpace.IsSeparable.of_separableSpace (K N)).exists_countable_dense_subset
  choose D hDK hDc hDd using hD
  let U : ℤ → ℕ → Set Sph := fun n j => pt '' Metric.ball (q n) (1/((j:ℝ)+1))
  have hU : ∀ n j, IsOpen (U n j) := fun n j =>
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have : BorelSpace Sph := ⟨rfl⟩
  refine ⟨⋃ n : ℤ, ⋃ N : ℕ, ⋂ j : ℕ, ⋃ d ∈ D N, {F | F (pt d) ∈ U n j}, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun j => MeasurableSet.biUnion (hDc N) fun d _ => ?_
    exact (hU n j).measurableSet.preimage (measurable_pi_apply (pt d))
  intro l hl F hF
  have hmem : ∀ d ∈ H, pt d ∈ closure half := fun d hd =>
    subset_closure (mem_image_of_mem pt hd)
  have hG : ContinuousOn (fun z => l.chart (pt z)) H :=
    hl.2.2.1.comp OnePoint.continuous_coe.continuousOn hmem
  have key : ∀ n, (∃ w ∈ H, l.chart (pt w) = pt (q n)) ↔ y n ∈ points l.dom := by
    intro n
    have e1 : (∃ w ∈ H, l.chart (pt w) = pt (q n)) ↔ pt (q n) ∈ l.chart '' half := by
      constructor
      · rintro ⟨w, hw, h⟩
        exact ⟨pt w, mem_image_of_mem _ hw, h⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
        exact ⟨w, hw, h⟩
    rw [e1, chart_image_half hl, ← hq]
    constructor
    · rintro ⟨y', hy', e⟩
      have := congrArg unpack e
      rw [N29_5.unpack_packed, N29_5.unpack_packed] at this
      exact this ▸ hy'
    · exact fun h => mem_image_of_mem _ h
  have hphys : m ∈ l.physical ↔ ∃ n, y n ∈ points l.dom := by
    constructor
    · rintro ⟨u, hu, hum⟩
      have : Complex.exp u = Complex.exp (Complex.log m) := by
        rw [Complex.exp_log hm]; exact hum
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
      exact ⟨n, by change Complex.log m + n * (2*π*Complex.I) ∈ points l.dom; rwa [← hn]⟩
    · rintro ⟨n, hn⟩
      refine ⟨y n, hn, ?_⟩
      change Complex.exp (Complex.log m + n * (2*π*Complex.I)) = m
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hm]
  rw [hphys]
  simp only [mem_iUnion, mem_iInter]
  refine exists_congr fun n => ?_
  rw [← key n]
  have hFl : ∀ N, ∀ d ∈ D N, F (pt d) = l.chart (pt d) := fun N d hd =>
    hF (hmem d (hKH N (hDK N hd)))
  constructor
  · rintro ⟨N, h⟩
    have h' : ∀ j, ∃ d ∈ D N, l.chart (pt d) ∈ U n j := fun j => by
      obtain ⟨d, hd, hU'⟩ := by simpa only [mem_iUnion] using h j
      exact ⟨d, hd, hFl N d hd ▸ hU'⟩
    choose d hd hdU using h'
    obtain ⟨w, hw, φ, hφ, hlim⟩ := (hK N).tendsto_subseq fun j => hDK N (hd j)
    refine ⟨w, hKH N hw, ?_⟩
    have h1 : Tendsto (fun j => l.chart (pt (d (φ j)))) atTop (𝓝 (l.chart (pt w))) := by
      refine (hG w (hKH N hw)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      exact Eventually.of_forall fun j => hKH N (hDK N (hd (φ j)))
    choose u hu hue using fun j => hdU j
    have h2 : Tendsto u atTop (𝓝 (q n)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun j => (Metric.mem_ball.1 (hu j)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have h3 : Tendsto (fun j => l.chart (pt (d (φ j)))) atTop (𝓝 (pt (q n))) := by
      have e : (fun j => l.chart (pt (d (φ j)))) = fun j => pt (u (φ j)) :=
        funext fun j => (hue (φ j)).symm
      rw [e]
      exact (OnePoint.continuous_coe.tendsto _).comp (h2.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h3
  · rintro ⟨w, hw, h⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, w ∈ K N := by
      have hw0 : 0 < w.im := hw
      obtain ⟨N1, h1⟩ := exists_nat_ge ‖w‖
      obtain ⟨N2, h2⟩ := exists_nat_one_div_lt hw0
      refine ⟨max N1 N2, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        exact h1.trans (by exact_mod_cast le_max_left N1 N2)
      · refine le_trans ?_ h2.le
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (le_max_right N1 N2))
    refine ⟨N, fun j => ?_⟩
    have hwU : l.chart (pt w) ∈ U n j :=
      h ▸ mem_image_of_mem pt (Metric.mem_ball_self (by positivity))
    have hev : ∀ᶠ z in 𝓝[H] w, l.chart (pt z) ∈ U n j :=
      (hG w hw).tendsto.eventually ((hU n j).mem_nhds hwU)
    have hne : (𝓝[D N] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hDd N hN)
    have hev' : ∀ᶠ z in 𝓝[D N] w, l.chart (pt z) ∈ U n j :=
      nhdsWithin_mono w (fun z hz => hKH N (hDK N hz)) hev
    obtain ⟨d, hdU, hd⟩ := (hev'.and self_mem_nhdsWithin).exists
    exact ⟨d, hd, show F (pt d) ∈ U n j from (hFl N d hd).symm ▸ hdU⟩

end IGBlueprint.Lib.N34_4
