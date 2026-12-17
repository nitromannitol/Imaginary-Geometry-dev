import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N17_2Big

/-!
# Node 19.2: the conditional laws charge only their own chambers

A disintegration `Given P F id K` is only an equality of joint measures on rectangles. For
countably many real coordinates `g` of the conditioning variable, the kernel at almost every
`x` charges only curves `c` with `g (F c) = g x` (`ae_coord`). A chamber with an open region is
determined by countably many real coordinates of its measurable structure (`code`,
`eq_of_code`): the distances of its two ends to a dense sequence, the distance function of the
complement of its region on that sequence, and the two recorded bits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N19_2

open IGBlueprint IGBlueprint.Lib.CurveBorel

/-! ### Coordinates of a disintegration -/

section Coord

variable {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]

theorem ae_coord {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Λ} {K : Λ → Measure Ω}
    (hF : Measurable F) (hK : Measurable K) (h : Given P F id K) {ι : Type} [Countable ι]
    (g : Λ → ι → ℝ) (hg : ∀ i, Measurable fun x => g x i) :
    ∀ᵐ x ∂P.map F, ∀ᵐ c ∂K x, ∀ i, g (F c) i = g x i := by
  have h1 : ∀ᵐ x ∂P.map F, ∀ (i : ι) (q : ℚ),
      K x (F ⁻¹' ((fun y => g y i) ⁻¹' Iio (q : ℝ))) =
        ((fun y => g y i) ⁻¹' Iio (q : ℝ)).indicator 1 x := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro q
    exact N17_2Mix.ae_given_preimage hF hK h ((hg i) measurableSet_Iio)
  filter_upwards [h1, h.2.2.2.1] with x hx hpx
  have h2 : ∀ (i : ι) (q : ℚ), ∀ᵐ c ∂K x, (g (F c) i < q ↔ g x i < q) := by
    intro i q
    have hS : MeasurableSet (F ⁻¹' ((fun y => g y i) ⁻¹' Iio (q : ℝ))) :=
      hF ((hg i) measurableSet_Iio)
    by_cases hq : g x i < q
    · have e := hx i q
      rw [indicator_of_mem (show x ∈ (fun y => g y i) ⁻¹' Iio (q : ℝ) from hq),
        Pi.one_apply] at e
      have hin : ∀ᵐ c ∂K x, c ∈ F ⁻¹' ((fun y => g y i) ⁻¹' Iio (q : ℝ)) := by
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff hS).2 e
      filter_upwards [hin] with c hc
      exact ⟨fun _ => hq, fun _ => hc⟩
    · have e := hx i q
      rw [indicator_of_notMem (show x ∉ (fun y => g y i) ⁻¹' Iio (q : ℝ) from hq)] at e
      have hout : ∀ᵐ c ∂K x, c ∉ F ⁻¹' ((fun y => g y i) ⁻¹' Iio (q : ℝ)) := by
        rw [ae_iff]
        simp only [not_not]
        exact e
      filter_upwards [hout] with c hc
      exact ⟨fun h' => absurd h' hc, fun h' => absurd h' hq⟩
  have h3 : ∀ᵐ c ∂K x, ∀ (i : ι) (q : ℚ), (g (F c) i < q ↔ g x i < q) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact h2 i
  filter_upwards [h3] with c hc i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact absurd ((hc i q).1 hq1) (not_lt.2 hq2.le)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact absurd ((hc i q).2 hq1) (not_lt.2 hq2.le)

end Coord

/-! ### Chambers by coordinates -/

theorem continuous_sdist_left (p : Sph) : Continuous fun z : Sph => sdist z p :=
  N17_2Moves.continuous_sdist.comp (continuous_id.prodMk continuous_const)

theorem measurable_sdist_left (p : Sph) : Measurable fun z : Sph => sdist z p :=
  haveI := PathMeasurable.sph_borel
  (continuous_sdist_left p).measurable

/-- The distance function of the complement, as in the measurable structure of chambers. -/
def dfn (U : Set Sph) (z : Sph) : ℝ := sInf {r | ∃ u ∈ Uᶜ, r = sdist z u}

theorem dfn_nonneg (U : Set Sph) (z : Sph) : 0 ≤ dfn U z :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact N17_2Far.sdist_nonneg z u)

theorem dfn_le {U : Set Sph} {z u : Sph} (hu : u ∈ Uᶜ) : dfn U z ≤ sdist z u :=
  csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact N17_2Far.sdist_nonneg z v⟩ ⟨u, hu, rfl⟩

theorem dfn_le_add {U : Set Sph} (hU : Uᶜ.Nonempty) (z z' : Sph) :
    dfn U z ≤ dfn U z' + sdist z z' := by
  have : dfn U z - sdist z z' ≤ dfn U z' := by
    refine le_csInf ?_ ?_
    · obtain ⟨u, hu⟩ := hU
      exact ⟨_, u, hu, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      have := dfn_le (z := z) hu
      have := sdist_triangle z z' u
      linarith
  linarith

theorem dfn_eq_zero {U : Set Sph} {z : Sph} (hz : z ∉ U) : dfn U z = 0 :=
  le_antisymm ((dfn_le (show z ∈ Uᶜ from hz)).trans (sdist_self z).le) (dfn_nonneg U z)

theorem continuous_sdist_right (p : Sph) : Continuous fun z : Sph => sdist p z :=
  N17_2Moves.continuous_sdist.comp (continuous_const.prodMk continuous_id)

theorem continuous_dfn {U : Set Sph} (hU : Uᶜ.Nonempty) : Continuous (dfn U) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have ht : Tendsto (fun z' => sdist z z') (𝓝 z) (𝓝 0) := by
    have := (continuous_sdist_right z).continuousAt (x := z)
    rwa [ContinuousAt, sdist_self] at this
  filter_upwards [ht (Iio_mem_nhds hε)] with z' hz'
  have h1 := dfn_le_add hU z z'
  have h2 := dfn_le_add hU z' z
  have h3 := sdist_comm z z'
  have h4 : sdist z z' < ε := hz'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem pos_dfn {U : Set Sph} (hU : IsOpen U) (hne : Uᶜ.Nonempty) {z : Sph} (hz : z ∈ U) :
    0 < dfn U z := by
  letI : MetricSpace Sph := sphMetric
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  refine lt_of_lt_of_le hr (le_csInf ?_ ?_)
  · obtain ⟨u, hu⟩ := hne
    exact ⟨_, u, hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    by_contra hlt
    push Not at hlt
    exact hu (hball (Metric.mem_ball.2 (by rw [dist_comm]; exact (dist_le_sdist z u).trans_lt hlt)))

theorem mem_iff_dfn {U : Set Sph} (hU : IsOpen U) (hne : Uᶜ.Nonempty) (z : Sph) :
    z ∈ U ↔ 0 < dfn U z :=
  ⟨pos_dfn hU hne, fun h => by
    by_contra hz
    rw [dfn_eq_zero hz] at h
    exact lt_irrefl _ h⟩

theorem eq_of_sdist_eq_zero {p p' : Sph} (h : sdist p' p = 0) : p = p' := by
  letI : MetricSpace Sph := sphMetric
  have h1 := dist_le_sdist p' p
  rw [h] at h1
  exact (dist_le_zero.1 h1).symm

/-- A dense sequence of the sphere. -/
def ds : ℕ → Sph :=
  haveI := sph_secondCountable
  TopologicalSpace.denseSeq Sph

theorem denseRange_ds : DenseRange ds :=
  haveI := sph_secondCountable
  TopologicalSpace.denseRange_denseSeq Sph

theorem eq_of_sdist_ds {p p' : Sph} (h : ∀ k, sdist p (ds k) = sdist p' (ds k)) : p = p' := by
  have he : (fun z => sdist p z) = fun z => sdist p' z :=
    Continuous.ext_on denseRange_ds (continuous_sdist_right p) (continuous_sdist_right p')
      (by rintro _ ⟨k, rfl⟩; exact h k)
  have h0 := congrFun he p
  simp only [sdist_self] at h0
  exact eq_of_sdist_eq_zero h0.symm

theorem eq_of_dfn_ds {U U' : Set Sph} (hU : IsOpen U) (hU' : IsOpen U') (hne : Uᶜ.Nonempty)
    (hne' : U'ᶜ.Nonempty) (h : ∀ k, dfn U (ds k) = dfn U' (ds k)) : U = U' := by
  have he : dfn U = dfn U' :=
    Continuous.ext_on denseRange_ds (continuous_dfn hne) (continuous_dfn hne')
      (by rintro _ ⟨k, rfl⟩; exact h k)
  ext z
  rw [mem_iff_dfn hU hne, mem_iff_dfn hU' hne', he]


/-- The countably many real coordinates of a chamber. -/
def code (C : Chamber) (jk : ℕ × ℕ) : ℝ :=
  match jk.1 with
  | 0 => sdist C.enter (ds jk.2)
  | 1 => sdist C.leave (ds jk.2)
  | 2 => dfn C.U (ds jk.2)
  | 3 => if decide (IsOpen C.U) then 1 else 0
  | _ => if decide (C.U = univ) then 1 else 0

theorem measurable_code (jk : ℕ × ℕ) : Measurable fun C : Chamber => code C jk := by
  have hT : Measurable (fun A : Chamber => ((fun z => sInf {r | ∃ u ∈ A.Uᶜ, r = sdist z u}),
      A.enter, A.leave, decide (IsOpen A.U), decide (A.U = univ))) := comap_measurable _
  have hd : Measurable fun A : Chamber => fun z => sInf {r | ∃ u ∈ A.Uᶜ, r = sdist z u} :=
    measurable_fst.comp hT
  have he : Measurable fun A : Chamber => A.enter := measurable_fst.comp (measurable_snd.comp hT)
  have hl : Measurable fun A : Chamber => A.leave :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hT))
  have ho : Measurable fun A : Chamber => decide (IsOpen A.U) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT)))
  have hu : Measurable fun A : Chamber => decide (A.U = univ) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT)))
  have hb : Measurable fun b : Bool => if b then (1 : ℝ) else 0 := measurable_from_top
  obtain ⟨j, k⟩ := jk
  rcases j with _ | _ | _ | _ | j
  · exact (measurable_sdist_left (ds k)).comp he
  · exact (measurable_sdist_left (ds k)).comp hl
  · exact (measurable_pi_apply (ds k)).comp hd
  · exact hb.comp ho
  · exact hb.comp hu

theorem bit_inj {p q : Prop} (h : (if decide p then (1 : ℝ) else 0) = if decide q then 1 else 0) :
    (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- **A chamber with an open region is determined by its coordinates.** -/
theorem eq_of_code {C C' : Chamber} (hC : IsOpen C.U) (h : ∀ jk, code C jk = code C' jk) :
    C = C' := by
  have hopen : IsOpen C'.U := (bit_inj (h (3, 0))).1 hC
  have huniv : C.U = univ ↔ C'.U = univ := bit_inj (h (4, 0))
  have hU : C.U = C'.U := by
    by_cases hu : C.U = univ
    · rw [hu, huniv.1 hu]
    · have hu' : C'.U ≠ univ := fun h' => hu (huniv.2 h')
      exact eq_of_dfn_ds hC hopen (nonempty_compl.2 hu) (nonempty_compl.2 hu') fun k => h (2, k)
  have he : C.enter = C'.enter := eq_of_sdist_ds fun k => h (0, k)
  have hl : C.leave = C'.leave := eq_of_sdist_ds fun k => h (1, k)
  cases C
  cases C'
  simp only at hU he hl
  rw [hU, he, hl]

end IGBlueprint.Lib.N19_2
