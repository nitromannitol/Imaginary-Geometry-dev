import IGBlueprint.S32Contour
import IGBlueprint.S34Projection
import IGBlueprint.Lib.N35_1Growth
import IGBlueprint.Lib.N21_2WindowMarginal
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N21_3Sph
import IGBlueprint.Lib.N24_5
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N29_1PlaneVersion
import IGBlueprint.Lib.N34_3_Orient
import IGBlueprint.Lib.N34_3_Parameters

/-! Node 35.1: the ray of an entrance law of the inversion fills an open set in every time
interval. This comes from nodes 32.2 and 34.5: the ray is the inversion of a contour of the
plane which covers area at unit speed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2

/-- The path comes close to every point of a rational ball between two rational times. -/
def Fills (η : ℝ → ℂ) (a b : ℚ) :=
  ∃ c₁ c₂ ρ : ℚ, 0 < ρ ∧ ∀ v₁ v₂ : ℚ,
    dist (⟨(v₁ : ℝ), (v₂ : ℝ)⟩ : ℂ) ⟨(c₁ : ℝ), (c₂ : ℝ)⟩ < (ρ : ℝ) → ∀ k : ℕ,
      ∃ t : ℚ, a ≤ t ∧ t ≤ b ∧ dist (η (t : ℝ)) ⟨(v₁ : ℝ), (v₂ : ℝ)⟩ < 1 / ((k : ℝ) + 1)

private theorem dense_rat_complex :
    DenseRange (fun v : ℚ × ℚ => (⟨(v.1 : ℝ), (v.2 : ℝ)⟩ : ℂ)) := by
  have h : DenseRange (fun v : ℚ × ℚ => ((v.1 : ℝ), (v.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous

theorem fills_iff {η : ℝ → ℂ} (hη : Continuous η) {a b : ℚ} (hab : a < b) :
    Fills η a b ↔ (interior (η '' Icc (a : ℝ) b)).Nonempty := by
  have hclosed : IsClosed (η '' Icc (a : ℝ) b) := (isCompact_Icc.image hη).isClosed
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  constructor
  · rintro ⟨c₁, c₂, ρ, hρ, h⟩
    set c : ℂ := ⟨(c₁ : ℝ), (c₂ : ℝ)⟩ with hc
    have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
    refine ⟨c, mem_interior.2 ⟨Metric.ball c ρ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hρ'⟩⟩
    intro w hw
    have hsub : Metric.ball c (ρ : ℝ) ∩ range (fun v : ℚ × ℚ => (⟨(v.1 : ℝ), (v.2 : ℝ)⟩ : ℂ)) ⊆
        η '' Icc (a : ℝ) b := by
      rintro _ ⟨hv, ⟨v, rfl⟩⟩
      rw [← hclosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨t, hat, htb, ht⟩ := h v.1 v.2 hv k
      refine ⟨η t, ⟨t, ⟨by exact_mod_cast hat, by exact_mod_cast htb⟩, rfl⟩, ?_⟩
      rw [dist_comm]
      exact ht.trans hk
    have := closure_mono hsub
    rw [hclosed.closure_eq] at this
    exact this (dense_rat_complex.open_subset_closure_inter Metric.isOpen_ball hw)
  · rintro ⟨z, hz⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    obtain ⟨v, hv⟩ := dense_rat_complex.exists_dist_lt z (half_pos hε)
    obtain ⟨ρ, hρ0, hρ⟩ := exists_rat_btwn (half_pos hε)
    refine ⟨v.1, v.2, ρ, by exact_mod_cast hρ0, fun v₁ v₂ hd k => ?_⟩
    set w : ℂ := ⟨(v₁ : ℝ), (v₂ : ℝ)⟩ with hw
    have hwmem : w ∈ η '' Icc (a : ℝ) b := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball]
      have := dist_triangle w ⟨(v.1 : ℝ), (v.2 : ℝ)⟩ z
      rw [dist_comm z] at hv
      linarith
    obtain ⟨t, ht, htw⟩ := hwmem
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hopen : IsOpen {s : ℝ | dist (η s) w < 1 / ((k : ℝ) + 1)} :=
      isOpen_lt (hη.dist continuous_const) continuous_const
    have htmem : t ∈ closure (Ioo (a : ℝ) b) := by
      rw [closure_Ioo hab'.ne]
      exact ht
    obtain ⟨s, hs, hsab⟩ := mem_closure_iff.1 htmem _ hopen (by change dist (η t) w < _; rw [htw, dist_self]; exact hk)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
      (hopen.inter (isOpen_Ioo (a := (a : ℝ)) (b := b))) ⟨s, hs, hsab⟩
    exact ⟨q, by exact_mod_cast hq.2.1.le, by exact_mod_cast hq.2.2.le, hq.1⟩

/-- A contour which covers area at unit speed fills an open set in every time interval. -/
theorem interior_contour {c : Contour} (hc : c.atArea) {s t : ℝ} (hst : s < t) :
    (interior (c.η '' Icc s t)).Nonempty := by
  obtain ⟨⟨hcont, hbot, htop⟩, hsurj, harea⟩ := hc
  have hinf : ∀ {l : Filter ℝ}, Tendsto (pt ∘ c.η) l (𝓝 pole) → ∀ R : ℝ, ∀ᶠ u in l, R < ‖c.η u‖ := by
    intro l h R
    have hn : (((↑) : ℂ → OnePoint ℂ) '' (Metric.closedBall 0 R)ᶜ ∪ {OnePoint.infty}) ∈
        𝓝 (OnePoint.infty : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem
        (i := Metric.closedBall (0 : ℂ) R) ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [h hn] with u hu
    rcases hu with ⟨w, hw, hwu⟩ | hu
    · have : w = c.η u := OnePoint.coe_injective hwu
      subst this
      simpa using hw
    · exact absurd (mem_singleton_iff.1 hu) (OnePoint.coe_ne_infty (c.η u))
  have hproper : IsProperMap c.η := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hcont, ?_⟩
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop (E := ℂ), tendsto_comap_iff, tendsto_sup]
    exact ⟨tendsto_atTop.2 fun R => (hinf hbot R).mono fun _ h => h.le,
      tendsto_atTop.2 fun R => (hinf htop R).mono fun _ h => h.le⟩
  have hF1 : IsClosed (c.η '' Iic s) := hproper.isClosedMap _ isClosed_Iic
  have hF2 : IsClosed (c.η '' Ici t) := hproper.isClosedMap _ isClosed_Ici
  have hmeas : ∀ a b : ℝ, MeasurableSet (c.η '' Icc a b) := fun a b =>
    (isCompact_Icc.image hcont).measurableSet
  have hfin : ∀ a b : ℝ, a ≤ b → volume (c.η '' Icc a b) = ENNReal.ofReal (b - a) := harea
  have hnull : ∀ a b d : ℝ, a ≤ b → b ≤ d → volume (c.η '' Icc a b ∩ c.η '' Icc b d) = 0 := by
    intro a b d hab hbd
    have h := measure_union_add_inter (μ := volume) (c.η '' Icc a b) (hmeas b d)
    rw [← image_union, Icc_union_Icc_eq_Icc hab hbd, hfin a d (hab.trans hbd), hfin a b hab,
      hfin b d hbd, ← ENNReal.ofReal_add (sub_nonneg.2 hab) (sub_nonneg.2 hbd),
      show b - a + (d - b) = d - a by ring] at h
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
  have h1 : volume (c.η '' Icc s t ∩ c.η '' Iic s) = 0 := by
    have hU : c.η '' Iic s = ⋃ n : ℕ, c.η '' Icc (s - n) s := by
      rw [← image_iUnion]
      congr 1
      ext u
      simp only [mem_Iic, mem_iUnion, mem_Icc]
      constructor
      · intro hu
        obtain ⟨n, hn⟩ := exists_nat_ge (s - u)
        exact ⟨n, by linarith, hu⟩
      · rintro ⟨_, _, h⟩
        exact h
    rw [hU, inter_iUnion]
    refine measure_iUnion_null fun n => ?_
    rw [inter_comm]
    exact hnull _ s t (by simp) hst.le
  have h2 : volume (c.η '' Icc s t ∩ c.η '' Ici t) = 0 := by
    have hU : c.η '' Ici t = ⋃ n : ℕ, c.η '' Icc t (t + n) := by
      rw [← image_iUnion]
      congr 1
      ext u
      simp only [mem_Ici, mem_iUnion, mem_Icc]
      constructor
      · intro hu
        obtain ⟨n, hn⟩ := exists_nat_ge (u - t)
        exact ⟨n, hu, by linarith⟩
      · rintro ⟨_, h, _⟩
        exact h
    rw [hU, inter_iUnion]
    exact measure_iUnion_null fun n => hnull s t _ hst.le (by simp)
  have hsub : (c.η '' Iic s ∪ c.η '' Ici t)ᶜ ⊆ c.η '' Icc s t := by
    intro w hw
    obtain ⟨u, rfl⟩ := hsurj w
    refine ⟨u, ⟨?_, ?_⟩, rfl⟩
    · by_contra h
      exact hw (Or.inl ⟨u, (not_le.1 h).le, rfl⟩)
    · by_contra h
      exact hw (Or.inr ⟨u, (not_le.1 h).le, rfl⟩)
  have hne : ((c.η '' Iic s ∪ c.η '' Ici t)ᶜ).Nonempty := by
    rw [nonempty_compl]
    intro huniv
    have h0 : volume (c.η '' Icc s t) = 0 := by
      refine measure_mono_null (t := (c.η '' Icc s t ∩ c.η '' Iic s) ∪
        (c.η '' Icc s t ∩ c.η '' Ici t)) (fun w hw => ?_) (measure_union_null h1 h2)
      rcases (huniv ▸ mem_univ w : w ∈ c.η '' Iic s ∪ c.η '' Ici t) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    rw [hfin s t hst.le, ENNReal.ofReal_eq_zero] at h0
    linarith
  exact hne.mono (interior_maximal hsub (hF1.union hF2).isOpen_compl)

/-- The inversion of the contour fills, starts at the origin and is unbounded. -/
theorem fills_of_projection {c : Contour} {e : Inward} {y : PlaneRay} (hc : c.atArea)
    (hf : e.fromContour 0 c) (hp : e.projects y) (hm : StrictMonoOn e.A e.I) :
    (∀ ε > 0, ∃ b : ℝ, ∀ s ≤ b, ‖y.η s‖ < ε) ∧ (∀ R : ℝ, ∃ s, R < ‖y.η s‖) ∧
      ∀ a b : ℝ, a < b → (interior (y.η '' Icc a b)).Nonempty := by
  obtain ⟨hI, hη, hchain⟩ := hf
  obtain ⟨⟨-, hdown, -, -, hAc, -, hAs, hne⟩, -⟩ := hchain
  have hc' := hc
  obtain ⟨⟨hcont, hbot, -⟩, hsurj, -⟩ := hc'
  set T := c.through 0 with hT
  have heq : ∀ t ∈ e.I, e.η t = c.η t := fun t ht => by rw [hη t ht, sub_zero]
  have h0 : ∀ t < T, c.η t ≠ 0 := by
    intro t ht
    have htI : t ∈ e.I := by rw [hI]; exact ht
    rw [← heq t htI]
    exact (hne t htI).1
  have hval : ∀ t ∈ e.I, y.η (e.A t) = (c.η t)⁻¹ := by
    intro t ht
    have hinc : e.increasingAt t := by
      refine ⟨ht, fun ⟨u, hu, v, hv, hut, htv, huv⟩ => ?_⟩
      exact absurd huv (hm hu hv (hut.trans htv)).ne
    have h := hp.2 t hinc
    have hz : c.η t ≠ 0 := h0 t (by rw [hI] at ht; exact ht)
    rw [heq t ht, N21_3.invert_pt, if_neg hz] at h
    exact (OnePoint.coe_injective h).symm
  have hsur : ∀ a : ℝ, ∃ t ∈ e.I, e.A t = a := fun a => by
    have : a ∈ e.A '' e.I := hAs ▸ mem_univ a
    exact this
  have hinf : ∀ R : ℝ, ∀ᶠ u in atBot, R < ‖c.η u‖ := by
    intro R
    have hn : (((↑) : ℂ → OnePoint ℂ) '' (Metric.closedBall 0 R)ᶜ ∪ {OnePoint.infty}) ∈
        𝓝 (OnePoint.infty : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem
        (i := Metric.closedBall (0 : ℂ) R) ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [hbot hn] with u hu
    rcases hu with ⟨w, hw, hwu⟩ | hu
    · have : w = c.η u := OnePoint.coe_injective hwu
      subst this
      simpa using hw
    · exact absurd (mem_singleton_iff.1 hu) (OnePoint.coe_ne_infty (c.η u))
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨t0, ht0⟩ := eventually_atBot.1 (hinf ε⁻¹)
    set t1 := min t0 (T - 1) with ht1
    have ht1I : t1 ∈ e.I := by
      rw [hI]
      exact lt_of_le_of_lt (min_le_right _ _) (sub_one_lt T)
    refine ⟨e.A t1, fun s hs => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hsur s
    have htt : t ≤ t1 := (hm.le_iff_le ht ht1I).1 hs
    have hlt := ht0 t (htt.trans (min_le_left _ _))
    rw [hval t ht, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hlt
  · intro R
    have hfib : (c.η ⁻¹' {(0 : ℂ)}).Nonempty := by
      obtain ⟨u, hu⟩ := hsurj 0
      exact ⟨u, hu⟩
    have hbdd : BddBelow (c.η ⁻¹' {(0 : ℂ)}) := by
      obtain ⟨t0, ht0⟩ := eventually_atBot.1 (hinf 0)
      refine ⟨t0, fun u hu => le_of_lt (lt_of_not_ge fun h => ?_)⟩
      have := ht0 u h
      rw [show c.η u = 0 from hu, norm_zero] at this
      exact lt_irrefl _ this
    have hzero : c.η T = 0 :=
      (isClosed_singleton.preimage hcont).csInf_mem hfib hbdd
    have hR : (0 : ℝ) < (|R| + 1)⁻¹ := by positivity
    have hnear : ∀ᶠ t in 𝓝[<] T, ‖c.η t‖ < (|R| + 1)⁻¹ := by
      refine nhdsWithin_le_nhds ?_
      have h := hcont.norm.tendsto T
      rw [hzero, norm_zero] at h
      exact h.eventually (gt_mem_nhds hR)
    obtain ⟨t, ht, htT⟩ := (hnear.and self_mem_nhdsWithin).exists
    have htI : t ∈ e.I := by rw [hI]; exact htT
    refine ⟨e.A t, ?_⟩
    rw [hval t htI, norm_inv]
    have hpos : 0 < ‖c.η t‖ := norm_pos_iff.2 (h0 t htT)
    have := lt_inv_of_lt_inv₀ hpos ht
    exact lt_of_le_of_lt (le_abs_self R) ((lt_add_one _).trans this)
  · intro a b hab
    obtain ⟨s, hs, hsa⟩ := hsur a
    obtain ⟨t, ht, htb⟩ := hsur b
    have hst : s < t := (hm.lt_iff_lt hs ht).1 (by rw [hsa, htb]; exact hab)
    have htT : t < T := by rw [hI] at ht; exact ht
    have hsubI : Icc s t ⊆ e.I := fun u hu => hdown t ht hu.2
    have hA : e.A '' Icc s t ⊆ Icc a b := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hsa ▸ (hm.le_iff_le hs (hsubI hu)).2 hu.1, htb ▸ (hm.le_iff_le (hsubI hu) ht).2 hu.2⟩
    obtain ⟨z, hz⟩ := interior_contour hc hst
    set O := interior (c.η '' Icc s t) with hO
    have hO0 : (0 : ℂ) ∉ O := by
      intro h
      obtain ⟨u, hu, hu0⟩ := interior_subset h
      exact h0 u (hu.2.trans_lt htT) hu0
    have hopen : IsOpen ({(0 : ℂ)}ᶜ ∩ Inv.inv ⁻¹' O) :=
      continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton isOpen_interior
    have hz0 : z ≠ 0 := fun h => hO0 (h ▸ hz)
    have hsub : ({(0 : ℂ)}ᶜ ∩ Inv.inv ⁻¹' O) ⊆ y.η '' Icc a b := by
      rintro w ⟨-, hw⟩
      obtain ⟨u, hu, huw⟩ := interior_subset hw
      refine ⟨e.A u, hA ⟨u, hu, rfl⟩, ?_⟩
      rw [hval u (hsubI hu), huw, inv_inv]
    have hmem : z⁻¹ ∈ ({(0 : ℂ)}ᶜ ∩ Inv.inv ⁻¹' O) :=
      ⟨inv_ne_zero hz0, by change (z⁻¹)⁻¹ ∈ O; rw [inv_inv]; exact hz⟩
    exact ⟨z⁻¹, interior_maximal hsub hopen hmem⟩

/-- The three properties of a path, written with rational times only. -/
def Spread (η : ℝ → ℂ) :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -(N : ℝ) → ‖η q‖ ≤ 1 / ((k : ℝ) + 1)) ∧
  (∀ n : ℕ, ∃ q : ℚ, (n : ℝ) < ‖η q‖) ∧ ∀ a b : ℚ, a < b → Fills η a b

theorem measurable_code_eta (t : ℝ) : Measurable (fun c : PlaneCode => (decodePlane c).η t) := by
  have h (f : PlaneCode → RealPathCode) (hf : Measurable f) :
      Measurable (fun c => decodeRealPath (f c) t) :=
    (measurable_pi_apply t).comp (measurable_decodeRealPath.comp hf)
  exact (Complex.measurable_ofReal.comp (h _ (measurable_fst.comp
    (measurable_snd.comp measurable_snd)))).add
    ((Complex.measurable_ofReal.comp (h _ (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))).mul measurable_const)

theorem measurable_fills (a b : ℚ) :
    Measurable (fun c : PlaneCode => Fills (decodePlane c).η a b) := by
  unfold Fills
  refine Measurable.exists fun c₁ => Measurable.exists fun c₂ => Measurable.exists fun ρ =>
    Measurable.and measurable_const (Measurable.forall fun v₁ => Measurable.forall fun v₂ =>
      Measurable.imp measurable_const (Measurable.forall fun k => Measurable.exists fun t =>
        Measurable.and measurable_const (Measurable.and measurable_const ?_)))
  exact measurableSet_setOfPred.1
    (measurableSet_lt ((measurable_code_eta t).dist measurable_const) measurable_const)

theorem measurable_spread : Measurable (fun c : PlaneCode => Spread (decodePlane c).η) := by
  unfold Spread
  refine Measurable.and ?_ (Measurable.and ?_ ?_)
  · refine Measurable.forall fun k => Measurable.exists fun N => Measurable.forall fun q =>
      Measurable.imp measurable_const ?_
    exact measurableSet_setOfPred.1 (measurableSet_le (measurable_code_eta q).norm measurable_const)
  · refine Measurable.forall fun n => Measurable.exists fun q => ?_
    exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_code_eta q).norm)
  · exact Measurable.forall fun a => Measurable.forall fun b =>
      Measurable.imp measurable_const (measurable_fills a b)

/-- **The entrance ray of the inversion is spread.** -/
theorem entrance_spread (h32_2 : type_of% @IGBlueprint.n32_2)
    (h34_5 : type_of% @IGBlueprint.n34_5) :
    ∀ᵐ q ∂entrance (ordinaryInversion 2), q.1 ∈ N20_0.planeCont ∧ Spread q.1.η := by
  have hk2 : flowing 2 := by
    have := (N34_3.Parameters 2 (by norm_num) le_rfl).1
    exact this
  have hper : (Seed.flow 2 0 0).r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  set s := Seed.flow 2 0 0 with hs
  have hgood : s.good := PlaneTurn.flow_good hk2
  have hrs : 0 < s.r := N21_2.seed_r_pos hgood
  have hp : (ordinaryInversion 2).good := by
    have := good_inversion
    exact this
  set p := ordinaryInversion 2 with hpd
  -- a whole plane field and the samples on it
  set P : Measure PlaneField := (Background.plane (period 2)).law with hP
  have hlaw : P = (wpField s.r).map ModField.rep := by
    rw [hP, ← hper]
    exact N28_3.plane_background_law hgood
  haveI : IsProbabilityMeasure P := by
    rw [hlaw]
    haveI : IsProbabilityMeasure (wpField s.r) := (N21_2.wpField_isWP s hgood).1
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hrs).aemeasurable).2
      inferInstance
  have hh : HasLawOn P (id : PlaneField → PlaneField) (Background.plane (period 2)).law :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  obtain ⟨F, hF⟩ := N29_1.exists_planeVersion_of_good hgood (by
    change (2 : ℝ) < 4
    norm_num)
  have hsample : ∀ (w : ℂ) (θ : ℝ), ∃ Y : PlaneField → Ray,
      RaySample (.plane (period 2)) s P w θ id Y := by
    intro w θ
    have h1 := N34_3.exists_sample_at hgood (P := P) (h := id) (by rw [hper]; exact hh) hF w θ
    rwa [hper] at h1
  have hfit : (Background.plane (period 2)).fits (.flow 2 0 0) := by
    refine ⟨Or.inr ⟨rfl, rfl, ?_⟩, ?_, fun _ => by rw [← hs, hper]; rfl⟩
    · change 0 < period 2
      exact hper ▸ hrs
    · exact isConnected_univ
  obtain ⟨zz, -, hdd⟩ := N34_3.exists_seedList 0
  choose YL hYL using fun i => hsample (zz i) (π/2)
  choose YR hYR using fun i => hsample (zz i) (-π/2)
  let L : PlaneField → ℕ → Ray := fun x i => YL i x
  let R : PlaneField → ℕ → Ray := fun x i => YR i x
  have hsl : planeSamples 2 (π/2) P zz id L := ⟨hk2, hfit, inferInstance, hh, hYL⟩
  have hsr : planeSamples 2 (-π/2) P zz id R := ⟨hk2, hfit, inferInstance, hh, hYR⟩
  have hreal := (h32_2 2 hk2).1.2 P zz id L R ⟨hdd, hsl, hsr⟩
  obtain ⟨-, hproj⟩ := h34_5 2 P zz (fun _ => 0) id (fun i => YL i) (fun i => YR i) hk2
    inferInstance (fun i => ⟨hfit, hh, hYL i⟩) (fun i => ⟨hfit, hh, hYR i⟩)
  obtain ⟨e, X, hX, -, -, hae, -⟩ := hproj 0
  have hcont : ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    have hXc : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
      ae_of_ae_map measurable_fst.aemeasurable
        (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono
          fun _ h => h.2.1)
    filter_upwards [hgen, hXc] with q hg hx
    exact ⟨⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg⟩, hx⟩
  have hcontP : ∀ᵐ x ∂P, X x ∈ N20_0.planeCont := by
    have h := hcont
    rw [← hX.2] at h
    exact ae_of_ae_map hX.1 h
  have hspreadP : ∀ᵐ x ∂P, Spread (decodePlane (encodePlane (X x))).η := by
    filter_upwards [hreal, hae, hcontP] with x hr hx hc
    have hmono : StrictMonoOn (e x).A (e x).I := hx.2.2.2 (by
      change (8 : ℝ) ≤ 16 / 2
      norm_num)
    have harea : (ordinaryContour 2 x).atArea := hr.1
    obtain ⟨h0, hunb, hfill⟩ := fills_of_projection harea hx.2.1 hx.2.2.1 hmono
    have hcη : Continuous (X x).η := hc.2 |> fun _ => hc.1.2
    rw [decodePlane_encode hc]
    refine ⟨fun k => ?_, fun n => ?_, fun a b hab => ?_⟩
    · obtain ⟨b, hb⟩ := h0 (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_ge (-b)
      exact ⟨N, fun q hq => (hb q (by linarith)).le⟩
    · obtain ⟨u, hu⟩ := hunb n
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
        (isOpen_lt continuous_const hcη.norm) ⟨u, hu⟩
      exact ⟨q, hq⟩
    · exact (fills_iff hcη hab).2 (hfill a b (by exact_mod_cast hab))
  have henc : Measurable (fun q : PlaneRay × WPField p.r => encodePlane q.1) :=
    measurable_encodePlane.comp measurable_fst
  have hS : MeasurableSet {q : PlaneRay × WPField p.r |
      Spread (decodePlane (encodePlane q.1)).η} :=
    (measurableSet_setOfPred.2 measurable_spread).preimage henc
  have hE : ∀ᵐ q ∂entrance p, Spread (decodePlane (encodePlane q.1)).η := by
    rw [← hX.2, ae_map_iff hX.1 hS]
    exact hspreadP
  filter_upwards [hE, hcont] with q hq hc
  rw [decodePlane_encode hc] at hq
  exact ⟨hc, hq⟩

end IGBlueprint.Lib.N35_1
