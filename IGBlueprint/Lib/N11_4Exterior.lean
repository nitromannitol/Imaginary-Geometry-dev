import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.N11_4ExtMeas
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N1_1Curve

/-!
# Node 11.4: the front of the departure against the replaced data

`departuresW` gives the exterior law only measurably in the crossing, for each replaced datum
separately. The comparison whose two sides are both the replaced datum of `A` has the same
exterior law, so the two restorations give: the law of the front under the data before is within
a fixed factor of the law of the front under the replaced data. The reference is then a function
of the replaced data only, and no measurability of the exterior law in the data is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Ext

open IGBlueprint.Lib.N11_4

/-- The law of the observed front of a departure under the data `d`. -/
def frontLaw (F : BoxData) (k : ℝ) (d : ChordData) : Measure Curve :=
  ((d.law k).restrict F.startEvent).map F.box.toW

theorem measurable_frontOf : Measurable BoxData.frontOf :=
  CurveMeas.measurable_join.comp ((N17_2Rev.continuous_rev.measurable.comp
    (measurable_fst.comp measurable_snd)).prodMk measurable_fst)

theorem sameReading_right {a b : ChordData} {u v : Sph} (h : a.sameReading b u v) :
    b.sameReading b v v := by
  rcases h with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨s, -, -, y, hy, -, hv, -⟩
  · exact Or.inl ⟨hv, hv⟩
  · exact Or.inr (Or.inl ⟨hv, hv⟩)
  · exact Or.inr (Or.inr ⟨s, y, hy, y, hy, hv, hv, rfl⟩)

/-- A point of the closed half plane which is not inside reads the same as itself. -/
theorem sameReading_boundary (d : ChordData) {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) :
    d.sameReading d u u := by
  induction u using OnePoint.rec with
  | infty => exact Or.inl ⟨rfl, rfl⟩
  | coe z =>
    have h0 : 0 ≤ z.im := N1_1.mem_closure_half hu
    have h1 : z.im = 0 := le_antisymm (not_lt.1 fun h => hn ⟨z, h, rfl⟩) h0
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [h1])
    by_cases hx : z.re = 0
    · have : (z : Sph) = pt 0 := by
        rw [← hz, hx]
        simp [pt]
      exact Or.inr (Or.inl ⟨this, this⟩)
    · have e : (z : Sph) = realPt z.re := by
        unfold realPt pt
        rw [hz]
      rcases lt_or_gt_of_ne hx with h | h
      · have hr : z.re ∈ Side.left.ray := by
          show 0 < Side.left.sign * z.re
          simp only [Side.sign, Side.select, ite_true]
          linarith
        exact Or.inr (Or.inr ⟨Side.left, z.re, hr, z.re, hr, e, e, rfl⟩)
      · have hr : z.re ∈ Side.right.ray := by
          show 0 < Side.right.sign * z.re
          simp [Side.sign, Side.select, h]
        exact Or.inr (Or.inr ⟨Side.right, z.re, hr, z.re, hr, e, e, rfl⟩)

/-- The core maps the boundary of the half plane off the half plane, away from the walls. -/
theorem core_boundary {n : ℕ} {P : Partition n} {N : ℕ} {B δ : ℝ} (hP : Partition.validW P N B δ)
    {z : Sph} (hz : z ∈ closure half) (hzn : z ∉ half) (hw : P.core z ∉ P.wall) :
    P.core z ∈ closure half ∧ P.core z ∉ half := by
  obtain ⟨-, -, hg, -, ⟨⟨⟨-, hc⟩, -, -⟩, hinj⟩, ⟨a, -, hcomp⟩, -⟩ := hP
  have hsub : P.common ⊆ half := by
    rw [hcomp]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have hzc : P.core z ∈ closure P.common := hc.image_closure ⟨z, hz, rfl⟩
  have hcl : P.core z ∈ closure half := closure_mono hsub hzc
  refine ⟨hcl, fun hmem => ?_⟩
  have hnot : P.core z ∉ P.common := by
    rintro ⟨y, hy, he⟩
    have : y = z := hinj (subset_closure hy) hz he
    exact hzn (this ▸ hy)
  have htr : IsCompact transverse := by
    have e : transverse = (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc 0 1 := by
      ext w
      constructor
      · rintro ⟨⟨-, hw1⟩, hw2⟩
        exact ⟨w.im, hw1, Complex.ext (by simp [hw2]) (by simp)⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨by simp, ?_⟩, by simp⟩
        simpa using ht
    rw [e]
    exact isCompact_Icc.image (by fun_prop)
  have hwall : IsClosed P.wall := by
    refine isClosed_iUnion_of_finite fun i => (htr.image_of_continuousOn ?_).isClosed
    exact (hg i).1.mono fun w hw => hw.1
  have hopen : IsOpen (half \ P.wall) := N17_2Far.isOpen_half.sdiff hwall
  obtain ⟨w, -, hwz⟩ := id hmem
  have hV : IsOpen ((fun v : ℂ => pt v) ⁻¹' (half \ P.wall)) :=
    hopen.preimage OnePoint.continuous_coe
  have hwV : w ∈ (fun v : ℂ => pt v) ⁻¹' (half \ P.wall) := by
    show pt w ∈ half \ P.wall
    rw [hwz]
    exact ⟨hmem, hw⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hV w hwV
  set W : Set Sph := (fun v : ℂ => pt v) '' Metric.ball w ρ with hW
  have hWo : IsOpen W := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hWc : IsPreconnected W :=
    (convex_ball w ρ).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hWs : W ⊆ half \ P.wall := image_subset_iff.2 hball
  have hzW : P.core z ∈ W := ⟨w, Metric.mem_ball_self hρ, hwz⟩
  obtain ⟨q, hqW, hqc⟩ := mem_closure_iff.1 hzc W hWo hzW
  rw [hcomp] at hqc hnot
  apply hnot
  rw [connectedComponentIn_eq hqc]
  exact hWc.subset_connectedComponentIn hqW hWs hzW

/-- Both sides replaced by the replaced datum of `A`. -/
def trivialC (A : Comparison 1) : Comparison 1 := ⟨fun _ => A.alt, A.S, A.keep⟩

theorem validW_trivialC {A : Comparison 1} {N : ℕ} {B δ : ℝ} (h : Comparison.validW A N B δ) :
    Comparison.validW (trivialC A) N B δ := by
  obtain ⟨hS, hk, ⟨-, hb, hp⟩, hv, -, hg⟩ := h
  refine ⟨hS, hk, ⟨fun _ _ => rfl, fun z hz hw => ?_, ?_⟩, fun _ => hv true,
    fun _ _ _ => rfl, fun i z hz => sameReading_right (hg i z hz)⟩
  · have := core_boundary (hv true) hz.1 hz.2 hw
    exact sameReading_boundary _ this.1 this.2
  · rcases hp with ⟨z, hz, -, h2⟩ | ⟨i, -, h2⟩
    · exact Or.inl ⟨z, hz, h2, h2⟩
    · exact Or.inr ⟨i, h2, h2⟩

theorem departureW_trivialC {F : BoxData} {A : Comparison 1} {r : Side → ℝ} {N : ℕ}
    {B δ H : ℝ} (h : departureW F A r N B δ H) (hl : A.alt.d.launch = F.point) :
    departureW F (trivialC A) r N B δ H := by
  obtain ⟨hv, hb, hs, -, hc, hy, hE⟩ := h
  have hrc : rCenter ∈ withRails := by
    refine ⟨by simp [rCenter], ?_⟩
    simp only [rCenter, Complex.div_ofNat_im, Complex.I_im, mem_Icc]
    norm_num
  refine ⟨validW_trivialC hv, fun i => ?_, fun _ => hs true, hl, hc, hy, hE⟩
  have e : A.before.place i rCenter = A.alt.place i rCenter := hv.2.2.2.2.1 i hrc
  show |level (A.alt.place i rCenter)| ≤ H
  rw [← e]
  exact hb i

theorem univ_joint_le {μ : Measure Curve} [IsFiniteMeasure μ] {K : Curve → Measure OutsideAux}
    (hK : Measurable K) (h1 : ∀ᵐ c ∂μ, K c univ ≤ 1) :
    joint μ K univ = ∫⁻ c, K c univ ∂μ ∧ joint μ K univ ≤ μ univ := by
  set K' : Curve → Measure OutsideAux := fun c => if K c univ ≤ 1 then K c else 0 with hK'
  have hm : Measurable K' :=
    Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hK)
      measurable_const) hK measurable_const
  let κ : Kernel Curve OutsideAux := ⟨K', hm⟩
  haveI : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun c => ?_⟩
    show K' c univ ≤ 1
    simp only [hK']
    split_ifs with h
    · exact h
    · simp
  have hae : ∀ᵐ c ∂μ, K' c = K c := by
    filter_upwards [h1] with c hc
    simp [hK', hc]
  have e : joint μ K = μ ⊗ₘ κ := by
    rw [Measure.compProd_eq_comp_prod]
    refine Measure.bind_congr_right ?_
    filter_upwards [hae] with c hc
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    show (K c).map (Prod.mk c) = (K' c).map (Prod.mk c)
    rw [hc]
  have e2 : joint μ K univ = ∫⁻ c, K c univ ∂μ := by
    rw [e, Measure.compProd_apply MeasurableSet.univ]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with c hc
    show K' c (Prod.mk c ⁻¹' univ) = K c univ
    rw [preimage_univ, hc]
  refine ⟨e2, e2 ▸ (lintegral_mono_ae h1).trans ?_⟩
  rw [lintegral_one]

/-- The departure stroke in front laws: a fixed factor between the data before and the replaced
data, mass of the replaced data from above and below, and locality. -/
theorem departure_front {F : BoxData} {k : ℝ} {r : Side → ℝ} {N : ℕ} {B δ H p M : ℝ}
    (h : departuresW F k r N B δ H p M) :
    IsFiniteMeasure (F.base k) ∧
    (∀ A, departureW F A r N B δ H → A.alt.d.launch = F.point →
      frontLaw F k A.before.d ≤
        ENNReal.ofReal (Real.exp (2 * M)) • frontLaw F k A.alt.d ∧
      frontLaw F k A.alt.d ≤
        ENNReal.ofReal (Real.exp (2 * M)) • frontLaw F k A.before.d ∧
      frontLaw F k A.alt.d univ ≤ ENNReal.ofReal (Real.exp M) * F.base k univ ∧
      ENNReal.ofReal p * F.base k {c | F.openRoute A r δ c} ≤
        ENNReal.ofReal (Real.exp M) * frontLaw F k A.alt.d univ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, departureW F A r N B δ H → departureW F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R →
          frontLaw F k A.before.d ≤
            ENNReal.ofReal (Real.exp ε) • frontLaw F k D.before.d ∧
          frontLaw F k D.before.d ≤
            ENNReal.ofReal (Real.exp ε) • frontLaw F k A.before.d := by
  obtain ⟨hfin, E, g, ok, hA, hloc⟩ := h
  have hfront : ∀ A, departureW F A r N B δ H → frontLaw F k A.before.d =
      ((F.ambient k A E).withDensity fun x => ENNReal.ofReal (Real.exp (g A x))).map
        BoxData.frontOf := by
    intro A hd
    exact ((hA A hd).2.2.2.2.2.1).symm
  refine ⟨hfin, fun A hd hl => ?_, fun ε hε => ?_⟩
  · have hd0 := departureW_trivialC hd hl
    obtain ⟨hE, -, hm, hok, hg, -⟩ := hA A hd
    obtain ⟨-, -, -, hok0, hg0, -⟩ := hA _ hd0
    have hamb : F.ambient k (trivialC A) E = F.ambient k A E := rfl
    rw [hamb] at hok0
    have e0 : frontLaw F k A.alt.d =
        ((F.ambient k A E).withDensity fun x =>
          ENNReal.ofReal (Real.exp (g (trivialC A) x))).map BoxData.frontOf :=
      hfront _ hd0
    have e1 := hfront A hd
    have hb : ∀ᵐ x ∂F.ambient k A E, |g A x| ≤ M ∧ |g (trivialC A) x| ≤ M := by
      filter_upwards [hok, hok0] with x hx hx0
      exact ⟨hg x hx.1, hg0 x hx0.1⟩
    have huniv : frontLaw F k A.alt.d univ =
        ∫⁻ x, ENNReal.ofReal (Real.exp (g (trivialC A) x)) ∂F.ambient k A E := by
      rw [e0, Measure.map_apply measurable_frontOf MeasurableSet.univ, preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hj := univ_joint_le (μ := F.base k) hE (hm.mono fun _ h => h.1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, e0]
      refine map_withDensity_le measurable_frontOf (hb.mono fun x hx => ?_)
      have := abs_le.1 hx.1
      have := abs_le.1 hx.2
      linarith
    · rw [e1, e0]
      refine map_withDensity_le measurable_frontOf (hb.mono fun x hx => ?_)
      have := abs_le.1 hx.1
      have := abs_le.1 hx.2
      linarith
    · rw [huniv]
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (g (trivialC A) x)) ∂F.ambient k A E
          ≤ ∫⁻ _, ENNReal.ofReal (Real.exp M) ∂F.ambient k A E :=
            lintegral_mono_ae (hb.mono fun x hx => ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (abs_le.1 hx.2).2))
        _ = ENNReal.ofReal (Real.exp M) * F.ambient k A E univ := lintegral_const _
        _ ≤ _ := mul_le_mul_right hj.2 _
    · have h1 : ENNReal.ofReal p * F.base k {c | F.openRoute A r δ c} ≤
          F.ambient k A E univ := by
        have hmeas : Measurable fun c => E A.alt.d c univ :=
          (Measure.measurable_coe MeasurableSet.univ).comp hE
        refine le_trans ?_ (le_of_le_of_eq
          (mul_meas_ge_le_lintegral₀ hmeas.aemeasurable (ENNReal.ofReal p)) hj.1.symm)
        refine mul_le_mul_right (measure_mono_ae ?_) _
        filter_upwards [hm] with c hc ho
        refine le_trans (ENNReal.ofReal_le_ofReal (hc.2 ho)) ?_
        rw [Measure.real, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hc.1)]
      refine h1.trans ?_
      rw [huniv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have : ∫⁻ _, (1 : ℝ≥0∞) ∂F.ambient k A E = F.ambient k A E univ := lintegral_one
      rw [← this]
      refine lintegral_mono_ae (hb.mono fun x hx => ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have := abs_le.1 hx.2
      linarith
  · obtain ⟨R, hR, hR'⟩ := hloc ε hε
    refine ⟨R, hR, fun A D hA' hD hdd hag => ?_⟩
    have hamb : F.ambient k D E = F.ambient k A E := by
      unfold BoxData.ambient
      rw [hdd]
    have hb : ∀ᵐ x ∂F.ambient k A E, |g A x - g D x| < ε := by
      have hDok := (hA D hD).2.2.2.1
      rw [hamb] at hDok
      filter_upwards [(hA A hA').2.2.2.1, hDok] with x hx hx'
      exact hR' A D hA' hD hdd hag x ⟨hx.1, hx'.1⟩
    rw [hfront A hA', hfront D hD, hamb]
    refine ⟨map_withDensity_le measurable_frontOf (hb.mono fun x hx => ?_),
      map_withDensity_le measurable_frontOf (hb.mono fun x hx => ?_)⟩
    · have := abs_lt.1 hx
      linarith
    · have := abs_lt.1 hx
      linarith

end IGBlueprint.Lib.N11_4Ext
