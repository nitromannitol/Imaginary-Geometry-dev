import IGBlueprint.Lib.N5_3Closed
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N19_2Geo

/-!
# Node 27.4: fixed points of the first arc of a tested path are missed

`early_pocket`: while a good chord has not returned to the real line, its times lie on the arc of
the first pocket on either side. `avoid_tests`: for the pair of 5.3, the resampled path misses
every point at which the given path enters a prescribed closed set during that first arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

variable {c y : Curve} {p : Pocket}

theorem half_isOpen : IsOpen half := by
  have : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ this

theorem realPt_not_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, he⟩
  have : z = (x : ℂ) := OnePoint.coe_injective he
  rw [this] at hz
  exact absurd hz (by show ¬ (0 < ((x : ℂ)).im); simp)

theorem tendsto_ray_zero (p : Pocket) (hp : p.ofChord c) :
    Tendsto (fun r : ℝ => p.chart (realPt (p.side.sign * r))) (𝓝[>] 0) (𝓝 p.entry) := by
  have h1 : Tendsto (fun r : ℝ => realPt (p.side.sign * r)) (𝓝[>] 0) (𝓝 (pt 0)) := by
    have h : Continuous fun r : ℝ => realPt (p.side.sign * r) := by
      refine OnePoint.continuous_coe.comp ?_
      fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [realPt] using this
  refine (chart_cont hp _ zero_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
  exact Eventually.of_forall fun r => N19_2.realPt_mem_closure _

theorem tendsto_ray_top (p : Pocket) (hp : p.ofChord c) :
    Tendsto (fun r : ℝ => p.chart (realPt (p.side.sign * r))) atTop (𝓝 p.exit) := by
  have h1 : Tendsto (fun r : ℝ => realPt (p.side.sign * r)) atTop (𝓝 pole) := by
    refine (OnePoint.tendsto_coe_infty (X := ℂ)).comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    cases p.side <;> simp [Side.sign]
  refine (chart_cont hp _ N17_2Chart.pole_mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
  exact Eventually.of_forall fun r => N19_2.realPt_mem_closure _

/-- **The pocket of the first arc.** -/
theorem early_pocket (hc : Good c) {t : ℝ} (h0 : 0 < t) (_h1 : t < 1)
    (hin : ∀ u ∈ Ioc 0 t, c.run u ∈ half) (σ : Side) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ t ∈ Ioo p.first p.last := by
  have hrun0 : c.run 0 = pt 0 := hc.2.1
  -- the curve after `t` stays off a neighbourhood of the origin
  have hK : IsClosed (c.run '' Icc t 1) :=
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have h0K : pt 0 ∉ c.run '' Icc t 1 := by
    rintro ⟨u, hu, he⟩
    have := hc.1 ⟨h0.le.trans hu.1, hu.2⟩ ⟨le_rfl, zero_le_one⟩ (he.trans hrun0.symm)
    linarith [hu.1]
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, realPt x ∉ c.run '' Icc t 1 := by
    have h : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    refine h.continuousAt.eventually (hK.isOpen_compl.mem_nhds ?_)
    simpa [realPt] using h0K
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hoff : ∀ x : ℝ, |x| < δ → ∀ u ∈ unitInterval, c.run u = realPt x → u = 0 := by
    intro x hx u hu he
    by_contra hne
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    rcases le_total u t with h | h
    · exact realPt_not_half x (he ▸ hin u ⟨hu0, h⟩)
    · exact hball (by rwa [Real.dist_eq, sub_zero]) ⟨u, ⟨h, hu.2⟩, he⟩
  set x : ℝ := σ.sign * (δ / 2) with hx
  have hxabs : |x| = δ / 2 := by
    rw [hx, abs_mul, abs_of_pos (half_pos hδ)]
    cases σ <;> simp [Side.sign]
  have hxray : x ∈ σ.ray := sign_ray σ (half_pos hδ)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hxabs
    linarith
  have hxt : realPt x ∉ c.trace := by
    rintro ⟨u, hu, he⟩
    have := hoff x (by rw [hxabs]; linarith) u hu he
    rw [this, hrun0] at he
    have : (0 : ℂ) = (x : ℂ) := OnePoint.coe_injective he
    exact hx0 (by exact_mod_cast this.symm)
  obtain ⟨p, hp, hb, hch, -⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hxt
  have hs : p.side = σ := by
    obtain ⟨x', hx', he⟩ := hp.2.2.2.2.2.1 hb
    have : x' = x := by
      have := OnePoint.coe_injective he
      exact_mod_cast this
    exact N8_1Fin.mem_ray_unique (this ▸ hx') hxray
  refine ⟨p, hp, hs, ?_, ?_⟩
  · -- the entry is real and close to the origin
    have hreal : ∀ r ∈ Ioc (0 : ℝ) 1, p.chart (realPt (p.side.sign * r)) ∈
        realPt '' Icc (-(δ / 2)) (δ / 2) := by
      intro r hr
      have hmem : p.chart (realPt (p.side.sign * r)) ∈ p.base :=
        mem_image_of_mem _ ⟨_, sign_ray _ hr.1, rfl⟩
      obtain ⟨a, ha, he⟩ := hp.2.2.2.2.2.1 hmem
      refine ⟨a, ?_, he⟩
      have h2 : reach p r = |a| := by
        unfold reach Pocket.atReal
        rw [← he]
        show |((a : ℂ)).re| = |a|
        rw [Complex.ofReal_re]
      have h3 : reach p 1 = δ / 2 := by
        unfold reach Pocket.atReal
        rw [mul_one, hch, ← hxabs]
        show |((x : ℂ)).re| = |x|
        rw [Complex.ofReal_re]
      have h4 : |a| ≤ δ / 2 := by
        rw [← h2, ← h3]
        exact (reach_mono hp).monotoneOn (mem_Ioi.2 hr.1) (mem_Ioi.2 one_pos) hr.2
      exact abs_le.1 h4
    have hcl : IsClosed (realPt '' Icc (-(δ / 2)) (δ / 2)) :=
      (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
    have hent : p.entry ∈ realPt '' Icc (-(δ / 2)) (δ / 2) := by
      refine hcl.mem_of_tendsto (tendsto_ray_zero p hp) ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
      exact hreal r hr
    obtain ⟨a, ha, he⟩ := hent
    rw [entry_eq hp] at he
    have := hoff a (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2]) p.first
      ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩ he.symm
    rw [this]; exact h0
  · by_contra hle
    have hlast : c.run p.last ∈ half :=
      hin _ ⟨lt_of_le_of_lt hp.1 hp.2.1, not_lt.1 hle⟩
    rw [← exit_eq hp] at hlast
    obtain ⟨r, hr, hr0⟩ := (((tendsto_ray_top p hp).eventually (half_isOpen.mem_nhds hlast)).and
      (eventually_gt_atTop 0)).exists
    have hmem : p.chart (realPt (p.side.sign * r)) ∈ p.base :=
      mem_image_of_mem _ ⟨_, sign_ray _ hr0, rfl⟩
    obtain ⟨a, -, he⟩ := hp.2.2.2.2.2.1 hmem
    exact realPt_not_half a (he ▸ hr)

section Test

variable (K : Set Sph) (q : ℚ)

/-- First time after `q` in `K`. -/
def hitAfter (c : Curve) : ℝ := sInf (insert 1 {t ∈ unitInterval | (q : ℝ) ≤ t ∧ c.run t ∈ K})

/-- The point met there. -/
def hitPoint (c : Curve) : Sph := c.run (hitAfter K q c)

variable {K} {q}

theorem hitAfter_eq {t : ℝ} (ht : t ∈ unitInterval) (hq : (q : ℝ) ≤ t)
    (hK : c.run t ∈ K) (hn : ∀ u ∈ Ico (q : ℝ) t, c.run u ∉ K) : hitAfter K q c = t := by
  refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr ⟨ht, hq, hK⟩)) (le_csInf (insert_nonempty _ _) ?_)
  · rintro u (rfl | hu)
    · exact zero_le_one
    · exact hu.1.1
  · rintro u (rfl | ⟨hu, hqu, hKu⟩)
    · exact ht.2
    · by_contra h
      exact hn u ⟨hqu, not_le.1 h⟩ hKu

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem hitAfter_le_iff (hK : IsClosed K) (c : Curve) (a : ℝ) :
    hitAfter K q c ≤ a ↔ 1 ≤ a ∨ ∃ t : unitInterval, (q : ℝ) ≤ t ∧ (t : ℝ) ≤ a ∧ c.rep t ∈ K := by
  set T := {t ∈ unitInterval | (q : ℝ) ≤ t ∧ c.run t ∈ K} with hT
  have hbdd : BddBelow (insert (1 : ℝ) T) := ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩
  have hTc : IsClosed (insert (1 : ℝ) T) := by
    refine isClosed_singleton.union ?_
    exact isClosed_Icc.inter ((isClosed_le continuous_const continuous_id).inter
      (hK.preimage (N17_2Window.continuous_run c)))
  constructor
  · intro h
    rcases hTc.csInf_mem (insert_nonempty _ _) hbdd with h1 | h1
    · exact Or.inl (h1 ▸ h)
    · refine Or.inr ⟨⟨_, h1.1⟩, h1.2.1, h, ?_⟩
      have := h1.2.2
      rw [N17_2Window.run_eq, projIcc_of_mem zero_le_one h1.1] at this
      exact this
  · rintro (h | ⟨t, hq, hta, hm⟩)
    · exact (csInf_le hbdd (Or.inl rfl)).trans h
    · refine (csInf_le hbdd (Or.inr ⟨t.2, hq, ?_⟩)).trans hta
      rw [N17_2Window.run_eq, projIcc_of_mem zero_le_one t.2]
      exact hm

theorem measurable_hitAfter (hK : IsClosed K) : Measurable (hitAfter K q) := by
  refine measurable_of_Iic fun a => ?_
  let S := {z : RawCurve | ∃ t : unitInterval, (q : ℝ) ≤ t ∧ (t : ℝ) ≤ a ∧ z t ∈ K}
  let C := {z : RawCurve × unitInterval | (q : ℝ) ≤ z.2 ∧ (z.2 : ℝ) ≤ a ∧ z.1 z.2 ∈ K}
  have hC : IsClosed C := by
    refine (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter ?_)
    exact hK.preimage (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
  have hS : IsClosed S := by
    have h := isClosedMap_fst_of_compactSpace C hC
    convert h using 1
    ext z
    simp only [S, C, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  have he : hitAfter K q ⁻¹' Iic a = {c : Curve | 1 ≤ a} ∪ (fun c : Curve => c.rep) ⁻¹' S := by
    ext c
    exact hitAfter_le_iff hK c a
  rw [he]
  exact (MeasurableSet.const _).union (CurveRepMeasurable.measurable_rep hS.measurableSet)

theorem measurable_hitPoint (hK : IsClosed K) : Measurable (hitPoint K q) := by
  have e : hitPoint K q = (fun z : RawCurve × ℝ => z.1 (projIcc 0 1 zero_le_one z.2)) ∘
      fun c : Curve => (c.rep, hitAfter K q c) := by
    funext c
    exact N17_2Window.run_eq _ _
  rw [e]
  have h : Continuous fun z : RawCurve × ℝ => z.1 (projIcc 0 1 zero_le_one z.2) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
  exact h.measurable.comp (CurveRepMeasurable.measurable_rep.prodMk (measurable_hitAfter hK))

theorem measurableSet_mem_trace : MeasurableSet {z : Sph × Curve | z.1 ∈ z.2.trace} := by
  let S := {z : Sph × RawCurve | ∃ t : unitInterval, z.2 t = z.1}
  let C := {z : (Sph × RawCurve) × unitInterval | z.1.2 z.2 = z.1.1}
  have hC : IsClosed C := isClosed_eq
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    (continuous_fst.comp continuous_fst)
  have hS : IsClosed S := by
    have h := isClosedMap_fst_of_compactSpace C hC
    convert h using 1
    ext z
    simp only [S, C, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]
  have he : {z : Sph × Curve | z.1 ∈ z.2.trace} = (fun z : Sph × Curve => (z.1, z.2.rep)) ⁻¹' S := by
    ext z
    show z.1 ∈ z.2.trace ↔ _
    rw [N19_2.trace_eq_range]
    rfl
  rw [he]
  exact (measurable_fst.prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd))
    hS.measurableSet

end Test

section Given

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable relation almost surely does not hold where the kernel gives its section no mass. -/
theorem ae_off_null [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hG : Given P F G K) {S : Set (X × Y)} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂P, K (F ω) (Prod.mk (F ω) ⁻¹' S) = 0 → (F ω, G ω) ∉ S := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  let N := {x | κ x (Prod.mk x ⁻¹' S) = 0}
  have hN : MeasurableSet N := (Kernel.measurable_kernel_prodMk_left hS) (measurableSet_singleton 0)
  have hNS : MeasurableSet ((Prod.fst ⁻¹' N) ∩ S) := (measurable_fst hN).inter hS
  have h0 : P.map (fun ω => (F ω, G ω)) ((Prod.fst ⁻¹' N) ∩ S) = 0 := by
    rw [hlaw, Measure.compProd_apply hNS, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hNS)]
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ N
    · exact measure_mono_null (fun y hy => hy.2) hx
    · show κ x _ = 0
      rw [show Prod.mk x ⁻¹' (Prod.fst ⁻¹' N ∩ S) = ∅ from
        eq_empty_of_forall_notMem fun y hy => hx hy.1, measure_empty]
  rw [Measure.map_apply_of_aemeasurable hFG hNS] at h0
  have h1 : ∀ᵐ ω ∂P, (F ω, G ω) ∉ (Prod.fst ⁻¹' N) ∩ S := by
    rw [ae_iff]
    simp only [not_not]
    exact h0
  filter_upwards [h1, ae_of_ae_map hG.1 hκK] with ω h2 h3 h4 h5
  refine h2 ⟨?_, h5⟩
  show κ (F ω) _ = 0
  rw [h3, h4]

end Given

/-- **The resampled path misses the first-entry points of a closed set**, during the first arc of
the given path. -/
theorem avoid_tests {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : ordinary k) {σ : Side} {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b)
    {A C : Ω → Curve} (hA : ∀ᵐ ω ∂P, Good (A ω)) {G : Ω → Y} [Nonempty Y]
    {R : Curve → Measure (Curve × Y) → Prop}
    (hR : ∀ c μ, R c μ → HolderLaw k w σ b c (μ.map Prod.fst))
    (hC : Conditional P A (fun ω => (C ω, G ω)) R) {K : Set Sph} (hK : IsClosed K) :
    ∀ᵐ ω ∂P, ∀ t ∈ Ioo (0 : ℝ) 1, (∀ u ∈ Ioc 0 t, (A ω).run u ∈ half) → (A ω).run t ∈ K →
      (∀ᶠ u in 𝓝[<] t, (A ω).run u ∉ K) → (A ω).run t ∉ (C ω).trace := by
  obtain ⟨Q, hG, hQ⟩ := hC
  let S : ℚ → Set (Curve × (Curve × Y)) := fun q => {z | hitPoint K q z.1 ∈ z.2.1.trace}
  have hS : ∀ q, MeasurableSet (S q) := fun q =>
    (((measurable_hitPoint hK).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)) measurableSet_mem_trace
  have h1 := ae_all_iff.2 fun q => ae_off_null hG (hS q)
  filter_upwards [h1, ae_of_ae_map hG.1 hQ, hA] with ω h2 h3 hgood t ht hin htK hbefore
  have hHL := hR _ _ h3
  obtain ⟨a, hat, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hbefore
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hat ht.1)
  have hz : hitPoint K q (A ω) = (A ω).run t := by
    unfold hitPoint
    rw [hitAfter_eq ⟨ht.1.le, ht.2.le⟩ hq2.le htK fun u hu =>
      ha ⟨(le_max_left _ _).trans_lt (hq1.trans_le hu.1), hu.2⟩]
  have h4 := h2 q
  refine fun hmem => h4 ?_ (show hitPoint K q (A ω) ∈ (C ω).trace from hz ▸ hmem)
  -- the pocket of the first arc
  obtain ⟨p, hp, hs, htp⟩ := early_pocket hgood ht.1 ht.2 hin σ
  obtain ⟨x, hx, hxt, -⟩ := arc_real hgood hp htp
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < p.side.opp.sign * 0 := hx
    simp at this
  obtain ⟨v, hv, hlaw⟩ := hHL.2.2.1 p hp hs
  obtain ⟨v', hv'l, hv'⟩ := pocket_word hp hw hb
  have hvl : v.legal := by
    refine ⟨hv.1, fun s r hr => ?_⟩
    rw [read_unique hv hv' (fun _ _ => rfl) s hr]
    exact hv'l.2 s r hr
  have h5 := N14_2.ordinary_polar hk hvl hx0
  rw [← hlaw.2] at h5
  have h6 := ae_of_ae_map hlaw.1 h5
  have h7 : ∀ᵐ y ∂(Q (A ω)).map Prod.fst, hitPoint K q (A ω) ∉ y.trace := by
    filter_upwards [h6, hHL.2.1] with y hy hpast
    rw [hz, ← hxt]
    exact avoid_closed hgood hpast hp hs (N19_2.realPt_mem_closure _) hy
  have h8 := ae_of_ae_map measurable_fst.aemeasurable h7
  rw [ae_iff] at h8
  simp only [not_not] at h8
  exact h8

end IGBlueprint.Lib.N27_4Fin
