import IGBlueprint.Lib.N39_3FinCore
import IGBlueprint.Lib.N39_3FinTst
import IGBlueprint.Lib.N26_3FinCap

/-!
# Node 39.3: the assembly

`n39_3_of_steps`: the frozen statement from the seven steps of `N39_3FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin (tst tlaw tlaw_apply mem_base sig sig_prob sig_mem mem_buf buf_le exists_buf measurable_tst meas_some_image)

theorem bdd_base (R : RingDomain) : Bornology.IsBounded (points R.base) :=
  isBounded_iff_forall_norm_le.2 ⟨R.hi, fun _ hv => (mem_base.1 hv).2.le⟩

theorem compl_ne {W : Window} (hW : Bornology.IsBounded (points W)) : (points W)ᶜ.Nonempty := by
  rw [nonempty_compl]
  rintro h
  rw [h] at hW
  exact NormedSpace.unbounded_univ ℝ ℂ hW

theorem win_sdiff (D : Window) {E : Set ℂ} (hE : IsClosed E) : points (win (points D \ E)) = points D \ E :=
  (D.isOpen.sdiff hE).interior_eq

/-- An average which is at least `p` is at least `p / 2` on a set of weight `p / 2`. -/
theorem big_set {α : Type} [MeasurableSpace α] {σ : Measure α} [IsProbabilityMeasure σ] {u : α → ℝ≥0∞} (hu : Measurable u)
    (hu1 : ∀ x, u x ≤ 1) {p : ℝ≥0∞} (hp : p ≠ ∞) (h : p ≤ ∫⁻ x, u x ∂σ) : p / 2 ≤ σ {x | p / 2 ≤ u x} := by
  have hm : MeasurableSet {x | p / 2 ≤ u x} := measurableSet_le measurable_const hu
  have h1 : ∫⁻ x, u x ∂σ ≤ σ {x | p / 2 ≤ u x} + p / 2 := by
    calc ∫⁻ x, u x ∂σ ≤ ∫⁻ x, ({x | p / 2 ≤ u x}.indicator 1 x + p / 2) ∂σ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : p / 2 ≤ u x
          · rw [indicator_of_mem (show x ∈ {x | p / 2 ≤ u x} from hx)]
            exact (hu1 x).trans le_self_add
          · exact (not_le.1 hx).le.trans le_add_self
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hm]; simp
  have h2 : p / 2 + p / 2 ≤ σ {x | p / 2 ≤ u x} + p / 2 := by rw [ENNReal.add_halves]; exact h.trans h1
  exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hp (by norm_num))).1 h2

/-- The set of the good records of small cost inside the buffered window. -/
def inG (d : AnnularTrial) (g : ℂ → ℝ) (c : ℝ) (O : Set ℂ) : Set TrialRecord :=
  {x | x ∈ d.good ∧ rcost g x ≤ ENNReal.ofReal c ∧ x.2 ∈ some '' {a : Fork | a.union ⊆ O}}

theorem trial_zero (d : AnnularTrial) : d.trial ∅ 0 = tlaw d.observe d.V.base (sig d.center d.radius) (gffLaw d.A.base 0) := by
  have e : ∀ B' W' : Window, B' = d.A.base → W' = d.V.base →
      ((sig d.center d.radius).prod (gffLaw B' 0)).map (fun x => (x.1, tst d.observe W' x.1 x.2)) =
        tlaw d.observe d.V.base (sig d.center d.radius) (gffLaw d.A.base 0) := by
    rintro _ _ rfl rfl; rfl
  have e2 : ∀ R : RingDomain, win (points R.base \ ∅) = R.base := fun R => by
    rw [sdiff_empty]
    exact TopologicalSpace.Opens.ext R.base.isOpen.interior_eq
  exact e _ _ (e2 _) (e2 _)

/-- **Many good forks of small cost**, inside one buffered window off the obstacle. -/
theorem many (h1 : EnergyStep) (d : AnnularTrial) {θ : ℝ} (hd : d.setup θ) (h : d.onePoint) {c : ℝ} (hc : 0 < c)
    (hc2 : ∀ g : ℂ → ℝ, smooth g → HasCompactSupport g → tsupport g ⊆ points d.O.base →
      ∀ J : Set ℂ, IsCompact J → J.Nonempty → J ⊆ points d.V.base → cost g J ≤ ENNReal.ofReal c → ∀ x ∈ J, g x < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℝ, 0 < p ∧ ∀ E ⊆ closure (points d.A.base), IsCompact E → capacity d.O.base E < δ →
      ∃ g N, smooth g ∧ HasCompactSupport g ∧ tsupport g ⊆ points d.O.base ∧ IsOpen N ∧ E ⊆ N ∧ EqOn g (fun _ => 1) N ∧
        ∃ n : ℕ, MeasurableSet (inG d g c (points (AnnularTrial.buffered (win (points d.V.base \ E)) n))) ∧
          ENNReal.ofReal p ≤ d.trial ∅ 0 (inG d g c (points (AnnularTrial.buffered (win (points d.V.base \ E)) n))) := by
  obtain ⟨C, hC, hE⟩ := h1 d h
  obtain ⟨hVA, hAO, -, hr, -, -, hob, -, hgm, hGm, hGg, hgeo, -⟩ := hd
  have hpos := h.1
  have hprob : IsProbabilityMeasure (d.trial ∅ 0) := by
    have := sig_prob d.center hr
    have := prob_zero (adm_bdd (bdd_base d.A))
    have hVA' : d.V.base ≤ d.A.base := fun v hv => by
      have := mem_base.1 hv
      exact mem_base.2 ⟨hVA.2.2.1.trans this.1, this.2.trans hVA.2.2.2⟩
    rw [trial_zero]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (measurable_tst hob hVA')).aemeasurable).2 inferInstance
  set T := d.trial ∅ 0 with hT
  set p := (T d.good).toReal with hp
  have hp0 : 0 < p := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hpT : T d.good = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  refine ⟨c * p / (4 * π * C), by positivity, p / 4, by positivity, fun E hEA hEc hcap => ?_⟩
  have hEO : E ⊆ points d.O.base := by
    refine hEA.trans fun v hv => ?_
    have h2 : v ∈ {v : ℂ | d.A.lo ≤ ‖v‖ ∧ ‖v‖ ≤ d.A.hi} := closure_minimal
      (fun w (hw : w ∈ points d.A.base) => show d.A.lo ≤ ‖w‖ ∧ ‖w‖ ≤ d.A.hi from ⟨(mem_base.1 hw).1.le, (mem_base.1 hw).2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) hv
    exact mem_base.2 ⟨hAO.2.2.1.trans_le h2.1, h2.2.trans_lt hAO.2.2.2⟩
  have hne : {c | ∃ g, plateau E d.O.base g 1 ∧ c = energy (points d.O.base) g}.Nonempty := by
    obtain ⟨g, hg⟩ := N26_1Fin.exists_plateau hEc hEO
    exact ⟨_, g, hg, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hge⟩ := exists_lt_of_csInf_lt hne hcap
  have hz := N26_1Fin.zs_plateau hg
  obtain ⟨hgs, hgc, hgO, N, hN, hEN, hgN⟩ := hg
  obtain ⟨hrm, hrE⟩ := hE g hgs hgc
  have hen : ∫⁻ w, ‖fderiv ℝ g w‖ₑ ^ 2 ≤ ENNReal.ofReal (c * p / (2 * C)) := by
    have h3 := N26_3Fin.lintegral_grad hz
    have h4 : ∀ w, ‖fderiv ℝ g w‖ₑ ^ 2 = ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) := fun w => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [h4]
    rw [h3]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * π * energy (points d.O.base) g ≤ 2 * π * (c * p / (4 * π * C)) := by gcongr
      _ = _ := by field_simp; ring
  refine ⟨g, N, hgs, hgc, hgO, hN, hEN, hgN, ?_⟩
  set W := win (points d.V.base \ E) with hW
  have hWp : points W = points d.V.base \ E := win_sdiff _ hEc.isClosed
  have hWc : (points W)ᶜ.Nonempty := by
    rw [hWp]
    exact (compl_ne (bdd_base d.V)).mono (compl_subset_compl.2 sdiff_subset)
  have hm : ∀ n, MeasurableSet (inG d g c (points (AnnularTrial.buffered W n))) := fun n =>
    hGm.inter ((hrm measurableSet_Iic).inter (measurable_snd (meas_some_image (meas_inside (AnnularTrial.buffered W n).isOpen))))
  -- Markov
  have h5 : T {x | x ∈ d.good ∧ ENNReal.ofReal c < rcost g x} ≤ ENNReal.ofReal (p / 2) := by
    have h6 := mul_meas_ge_le_lintegral (μ := T.restrict d.good) hrm (ENNReal.ofReal c)
    have h7 := h6.trans (hrE.trans (mul_le_mul_right hen _))
    rw [← ENNReal.ofReal_mul hC.le, show C * (c * p / (2 * C)) = c * (p / 2) by field_simp, ENNReal.ofReal_mul hc.le] at h7
    have h8 := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h7
    refine le_trans ?_ h8
    rw [Measure.restrict_apply (measurableSet_le measurable_const hrm)]
    exact measure_mono fun x hx => ⟨hx.2.le, hx.1⟩
  have h9 : ENNReal.ofReal (p / 2) ≤ T (⋃ n, inG d g c (points (AnnularTrial.buffered W n))) := by
    have h10 : T d.good ≤ T {x | x ∈ d.good ∧ ENNReal.ofReal c < rcost g x} + T (⋃ n, inG d g c (points (AnnularTrial.buffered W n))) := by
      refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
      by_cases hxc : ENNReal.ofReal c < rcost g x
      · exact Or.inl ⟨hx, hxc⟩
      · right
        rw [not_lt] at hxc
        obtain ⟨-, a, ha, -, haV⟩ := hgeo x (hGg hx)
        have hJ : IsCompact a.union := isCompact_of_isClosed_isBounded (closed_union a) ((bdd_base d.V).subset haV)
        have hcost : cost g a.union ≤ ENNReal.ofReal c := by rw [rcost, ha] at hxc; exact hxc
        have hJW : a.union ⊆ points W := fun v hv => by
          rw [hWp]
          refine ⟨haV hv, fun hvE => ?_⟩
          have h11 := hc2 g hgs hgc hgO _ hJ ⟨v, hv⟩ haV hcost v hv
          rw [hgN (hEN hvE)] at h11
          norm_num at h11
        obtain ⟨n, hn⟩ := exists_buf hJ hWc hJW
        exact mem_iUnion.2 ⟨n, hx, hxc, a, hn, ha.symm⟩
    rw [hpT] at h10
    have h12 : ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) ≤
        ENNReal.ofReal (p / 2) + T (⋃ n, inG d g c (points (AnnularTrial.buffered W n))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact h10.trans (add_le_add_left h5 _)
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h12
  have hmono : Monotone fun n => inG d g c (points (AnnularTrial.buffered W n)) := by
    rintro i n hin x ⟨h13, h14, a, h15, h16⟩
    exact ⟨h13, h14, a, fun v hv => buf_mono W hin (h15 hv), h16⟩
  have h17 := tendsto_measure_iUnion_atTop (μ := T) hmono
  have h18 : ENNReal.ofReal (p / 4) < T (⋃ n, inG d g c (points (AnnularTrial.buffered W n))) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith) |>.trans_le h9
  obtain ⟨n, hn⟩ := (h17.eventually (lt_mem_nhds h18)).exists
  exact ⟨n, hm n, hn.le⟩

theorem law_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Window} {h : Ω → Fld D} {μ : Measure (Fld D)}
    (hh : HasLawOn P h μ) {S : Set (Fld D)} (hS : MeasurableSet S) : P {x | h x ∈ S} = μ S := by
  rw [← hh.2, Measure.map_apply_of_aemeasurable hh.1 hS]; rfl

theorem measurable_some' {α : Type} [MeasurableSpace α] : Measurable (some : α → Option α) := by
  refine measurable_generateFrom fun t ht => ?_
  rcases ht with rfl | ⟨A, hA, rfl⟩
  · convert MeasurableSet.empty
    ext a; simp
  · rwa [preimage_image_eq _ (Option.some_injective _)]

/-- **The assembly.** -/
theorem n39_3_of_steps (h1 : EnergyStep) (h2 : TraceStep) (h3 : ForkStep) (h4 : TestStep) (h5 : GaussStep) (h6 : CMStep)
    (h7 : LimStep) (θ : ℝ) (d : AnnularTrial) (hd : d.setup θ) (h : d.onePoint) : d.stable := by
  have hd' := hd
  obtain ⟨hVA, hAO, -, hr, -, -, hob, -, hgm, hGm, hGg, hgeo, -⟩ := hd'
  obtain ⟨c, hc, hT⟩ := h2 d.V d.A d.O hVA hAO
  obtain ⟨δ, hδ, p, hp, hmany⟩ := many h1 d hd h hc fun g a1 a2 a3 J a4 a5 a6 a7 => (hT g a1 a2 a3 J a4 a5 a6 a7).1
  have hVA' : d.V.base ≤ d.A.base := fun v hv => by
    have := mem_base.1 hv
    exact mem_base.2 ⟨hVA.2.2.1.trans this.1, this.2.trans hVA.2.2.2⟩
  have i0 := sig_prob d.center hr
  have hAd := adm_bdd (bdd_base d.A)
  have i1 := prob_zero hAd
  refine ⟨δ, hδ, fun L hL => ?_⟩
  obtain ⟨κ, hκ, hcore⟩ := core h5 h6 h7 (p / 2) L (by positivity) hL
  refine ⟨κ * (p / 2), by positivity, fun E hEA hEc hcap f hf hfL => ?_⟩
  obtain ⟨g, N, hgs, hgc, hgO, hN, hEN, hgN, n, hGm', hGp⟩ := hmany E hEA hEc hcap
  set W := win (points d.V.base \ E) with hW
  have hWp : points W = points d.V.base \ E := win_sdiff _ hEc.isClosed
  have hWc : (points W)ᶜ.Nonempty := by
    rw [hWp]
    exact (compl_ne (bdd_base d.V)).mono (compl_subset_compl.2 sdiff_subset)
  set U := AnnularTrial.buffered W n with hU
  set G := inG d g c (points U) with hG
  have hUW : U ≤ W := buf_le W n
  have hWA : W ≤ d.A.base := fun v hv => hVA' (hWp ▸ hv : v ∈ points d.V.base \ E).1
  have hUA : U ≤ d.A.base := hUW.trans hWA
  set WA := win (points d.A.base \ E) with hWAd
  have hWAp : points WA = points d.A.base \ E := win_sdiff _ hEc.isClosed
  have hWWA : W ≤ WA := fun v hv => by
    have h8 : v ∈ points d.V.base \ E := hWp ▸ hv
    change v ∈ points WA
    rw [hWAp]; exact ⟨hVA' h8.1, h8.2⟩
  have hWAle : WA ≤ d.A.base := fun v hv => (hWAp ▸ hv : v ∈ points d.A.base \ E).1
  have hfW : LocallyIntegrableOn f (points WA) := hf.mono_set hWAle
  have i2 : IsProbabilityMeasure (gffLaw WA f) :=
    N25_2.isProbabilityMeasure_gffLaw (adm_bdd ((bdd_base d.A).subset hWAle)) hfW
  -- the weight of the good seeds
  rw [trial_zero, tlaw_apply hob hVA' _ hGm'] at hGp
  have hum : Measurable fun z => gffLaw d.A.base 0 {h | (z, tst d.observe d.V.base z h) ∈ G} :=
    measurable_measure_prodMk_left ((measurable_fst.prodMk (measurable_tst hob hVA')) hGm')
  have hZ := big_set hum (fun _ => prob_le_one) ENNReal.ofReal_ne_top hGp
  have hhalf : ENNReal.ofReal p / 2 = ENNReal.ofReal (p / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hhalf] at hZ
  -- the bound for a good seed
  have key : ∀ z ∈ d.seeds, ENNReal.ofReal (p / 2) ≤ gffLaw d.A.base 0 {h | (z, tst d.observe d.V.base z h) ∈ G} →
      ENNReal.ofReal κ ≤ gffLaw WA f {k | (z, tst d.observe W z k) ∈ d.geometric} := by
    intro z hz hzp
    let S : Set Fork := {a | (z, some a) ∈ G}
    have hsome : Measurable (some : Fork → Option Fork) := measurable_some'
    have hS : MeasurableSet S := (measurable_const.prodMk hsome) hGm'
    have hSU : ∀ a ∈ S, a.union ⊆ points U := by
      rintro a ⟨-, -, b, hb, hab⟩
      exact Option.some_injective _ hab ▸ hb
    have hSg : ∀ a ∈ S, (z, some a) ∈ d.geometric := fun a ha => hGg ha.1
    have hev : ∀ k : Fld d.A.base, (z, tst d.observe d.V.base z k) ∈ G ↔ ∃ a ∈ S, tst d.observe d.V.base z k = some a := by
      intro k
      constructor
      · intro hk
        obtain ⟨b, hb, hab⟩ := hk.2.2
        change some b = tst d.observe d.V.base z k at hab
        rw [← hab] at hk
        exact ⟨b, hk, hab.symm⟩
      · rintro ⟨a, ha, hk⟩
        rw [hk]; exact ha
    have hevm : MeasurableSet {k : Fld d.A.base | (z, tst d.observe d.V.base z k) ∈ G} :=
      ((measurable_fst.prodMk (measurable_tst hob hVA')).comp (measurable_const.prodMk measurable_id)) hGm'
    obtain ⟨Ω, _, P, hh, X, _, F, K, C, hP, hhl, hK, hC, hCS, hCd⟩ := h3 θ d hd z hz S hS hSg
    have hPC : ENNReal.ofReal (p / 2) ≤ P {x | F x ∈ C} := by
      refine hzp.trans ?_
      rw [← law_event hhl hevm]
      refine measure_mono_ae ?_
      filter_upwards [hCS] with x hx hxG
      exact hx.2 ((hev _).1 hxG)
    have hU0 : (points U).Nonempty := by
      have h8 : P {x | F x ∈ C} ≠ 0 := fun h0 => by
        rw [h0] at hPC
        exact absurd hPC (not_le.2 (ENNReal.ofReal_pos.2 (by positivity)))
      obtain ⟨x, hxC, hx⟩ := ((frequently_ae_iff.2 h8).and_eventually hCd).exists
      obtain ⟨a, ha, -, -, hne, -⟩ := hx hxC
      exact hne.mono (hSU a ha)
    obtain ⟨hU1, hU2⟩ := buf_closure (W := W) n
    let Q : Set (Fld U) := (fun k => tstn d.observe W n z k) ⁻¹' (some '' S)
    have hQ : MeasurableSet Q := measurable_tstn hob n le_rfl z (meas_some_image hS)
    have h9 := hcore d.A.base E N U (bdd_base d.A) hEc hN hEN hU1 (hU2.trans fun v hv => ?_) hU0 P hh F K C hP hhl hK hC hPC ?_
      Q hQ ?_ f ⟨hf, hfL⟩
    · refine h9.trans (measure_mono fun k hk => ?_)
      obtain ⟨a, ha, hak⟩ := hk
      change some a = tstn d.observe W n z (restrictField U k) at hak
      rw [tstn_restrict n (hUW.trans hWWA)] at hak
      change (z, tst d.observe W z k) ∈ d.geometric
      rw [tstn_tst hak.symm]
      exact hSg a ha
    · have h10 : v ∈ points d.V.base \ E := hWp ▸ hv
      exact ⟨hVA' h10.1, h10.2⟩
    · filter_upwards [hCd] with x hx hxC
      obtain ⟨a, ha, -, hac, hane, M, hM⟩ := hx hxC
      have haV : a.union ⊆ points d.V.base := (hSU a ha).trans fun v hv => (hWp ▸ hUW hv : v ∈ points d.V.base \ E).1
      have hacost : cost g a.union ≤ ENNReal.ofReal c := ha.2.1
      exact ⟨a.union, M, hac.isClosed, hM, fun m ψ hψ hψ1 =>
        (hT g hgs hgc hgO a.union hac hane haV hacost).2 m ψ N hN hgN hψ hψ1⟩
    · have h11 : ∀ᵐ x ∂P, ∀ a, tst d.observe d.V.base z (hh x) = some a → a.union ⊆ points U →
          tstn d.observe W n z (hh x) = some a := by
        have := h4 θ d hd z hz E hEc n
        rw [← hhl.2] at this
        exact ae_of_ae_map hhl.1 this
      filter_upwards [hCS, h11] with x hx1 hx2 hxC
      obtain ⟨a, ha, hax⟩ := hx1.1 hxC
      refine ⟨a, ha, ?_⟩
      change some a = tstn d.observe W n z (restrictField U (hh x))
      rw [tstn_restrict n hUA, hx2 a hax (hSU a ha)]
  -- the integral over the seeds
  have htr : d.trial E f = tlaw d.observe W (sig d.center d.radius) (gffLaw WA f) := rfl
  rw [htr, tlaw_apply hob hWWA _ hgm, ENNReal.ofReal_mul hκ.le]
  set Z := {z | ENNReal.ofReal (p / 2) ≤ gffLaw d.A.base 0 {h | (z, tst d.observe d.V.base z h) ∈ G}} with hZd
  have hZm : MeasurableSet Z := measurableSet_le measurable_const hum
  calc ENNReal.ofReal κ * ENNReal.ofReal (p / 2) ≤ ENNReal.ofReal κ * sig d.center d.radius Z := by gcongr
    _ = ∫⁻ _ in Z, ENNReal.ofReal κ ∂sig d.center d.radius := by rw [setLIntegral_const]
    _ ≤ ∫⁻ z in Z, gffLaw WA f {k | (z, tst d.observe W z k) ∈ d.geometric} ∂sig d.center d.radius := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hZm, ae_restrict_of_ae (sig_mem d.center d.radius)] with z hz1 hz2
        exact key z hz2 hz1
    _ ≤ _ := setLIntegral_le_lintegral _ _

end IGBlueprint.Lib.N39_3Fin
