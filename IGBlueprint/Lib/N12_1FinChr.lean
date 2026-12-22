import IGBlueprint.Lib.N12_1FinRem

/-!
# Node 12.1: both ends of a curve in charts

`tw n c`: the small stubs of `c` at both ends. `chart_tt`: two laws with the reference germs, read in two
charts which agree at both ends, have the same trivial tail. `kmap_aem`, `joint_kmap`: images of kernels.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N6_3 (stubSeq)
open IGBlueprint.Lib.N9_3Fin (Cht cht_exchange)

/-! ### Pulling back a trivial tail -/

section Pull

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {s : ℕ → X → Z} {s' : ℕ → Y → Z}

theorem Flt.pull (h : Flt s') {e : X → Y} (he : Measurable e) : Flt fun n x => s' n (e x) where
  meas n := (h.meas n).comp he
  fac n m hnm := by
    obtain ⟨g, hg, h1⟩ := h.fac n m hnm
    exact ⟨g, hg, fun x => h1 (e x)⟩

theorem TT.pull (h : Flt s') {e : X → Y} (he : Measurable e) {μ ν : Measure X}
    (ht : TT s' (μ.map e) (ν.map e)) : TT (fun n x => s' n (e x)) μ ν := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff he.aemeasurable).1 ht.1,
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).1 ht.2.1, fun B hB => ?_⟩
  choose D hD hDB using hB
  have hT := tl_limsup h hD
  have e1 : e ⁻¹' {x | ∃ᶠ n in atTop, s' n x ∈ D n} = B := by
    ext x
    have h1 : ∀ n, s' n (e x) ∈ D n ↔ x ∈ B := fun n => by rw [← hDB n]; rfl
    show (∃ᶠ n in atTop, s' n (e x) ∈ D n) ↔ x ∈ B
    simp only [h1]
    exact frequently_const
  have h2 := ht.2.2 _ hT
  rw [Measure.map_apply he (hT.measurable h), Measure.map_apply he (hT.measurable h), e1] at h2
  exact h2

end Pull

/-- The small stubs at both ends. -/
def tw (n : ℕ) (c : Curve) : Curve × Curve := two stubSeq stubSeq n (c, c.rev)

theorem flt_tw : Flt tw := (flt_st.two flt_st).pull measurable_ends

theorem rel_tw {c d : Curve} : Rel tw c d ↔ Rel stubSeq c d ∧ Rel stubSeq c.rev d.rev :=
  rel_two (z := (c, c.rev)) (w := (d, d.rev)) flt_st flt_st

theorem tw_map {f : SphereMap} (hf : Cht f) {c d : Curve} (hc : c ∈ SC) (hd : d ∈ SC) (h : Rel tw c d) :
    Rel tw (c.map f) (d.map f) := by
  obtain ⟨h1, h2⟩ := rel_tw.1 h
  refine rel_tw.2 ⟨sc_rel hf hc hd h1, ?_⟩
  rw [N3_2.rev_map isClosed_closure.isCompact hc.2 hf.cont, N3_2.rev_map isClosed_closure.isCompact hd.2 hf.cont]
  exact sc_rel hf (sc_rev hc) (sc_rev hd) h2

/-! ### Laws with the reference germs in charts -/

variable {k : ℝ} {s : Side}

/-- The law `Q` has the reference germs. -/
def HasRef (k : ℝ) (s : Side) (b t : ℝ) (Q : Measure Curve) : Prop :=
  (∀ᵐ c ∂Q, c ∈ SC) ∧ TT (two stubSeq stubSeq) (Q.map fun c => (c, c.rev)) ((refI k s b).prod (refT k s t))

theorem ref_chart (hk : ordinary k) {b t : ℝ} {f : SphereMap} (hf : Cht f) {Q : Measure Curve}
    (hQ : HasRef k s b t Q) : TT (two stubSeq stubSeq) ((inChart (cf f) Q).map fun c => (c, c.rev))
      ((inChart f (refI k s b)).prod (inChart f (refT k s t))) := by
  obtain ⟨hS, hT⟩ := hQ
  have i1 := refI_prob (s := s) hk.1 b
  have i2 := refT_prob (s := s) hk.1 t
  have hm := measurable_cf hf
  let F : Curve × Curve → Curve × Curve := fun z => (z.1.map (cf f), z.2.map (cf f))
  have hF : Measurable F := (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  have hSS : MeasurableSet (SC ×ˢ SC) := measurableSet_sc.prod measurableSet_sc
  have h1 := hT.map (flt_st.two flt_st) (flt_st.two flt_st) hF.aemeasurable hF.aemeasurable (S := SC ×ˢ SC)
    (ae_add_measure_iff.2 ⟨(ae_map_iff measurable_ends.aemeasurable hSS).2 (hS.mono fun c hc => ⟨hc, sc_rev hc⟩),
      (Measure.quasiMeasurePreserving_fst.ae (refI_sc hk b)).and
        (Measure.quasiMeasurePreserving_snd.ae (refT_sc hk t))⟩)
    (fun x hx y hy hr => by
      obtain ⟨r1, r2⟩ := (rel_two flt_st flt_st).1 hr
      refine (rel_two flt_st flt_st).2 ⟨?_, ?_⟩
      · show Rel stubSeq (x.1.map (cf f)) (y.1.map (cf f))
        rw [cf_map f hx.1.2, cf_map f hy.1.2]; exact sc_rel hf hx.1 hy.1 r1
      · show Rel stubSeq (x.2.map (cf f)) (y.2.map (cf f))
        rw [cf_map f hx.2.2, cf_map f hy.2.2]; exact sc_rel hf hx.2 hy.2 r2)
  have e1 : (Q.map fun c => (c, c.rev)).map F = (inChart (cf f) Q).map fun c => (c, c.rev) := by
    unfold inChart
    rw [Measure.map_map hF measurable_ends, Measure.map_map measurable_ends hm]
    refine Measure.map_congr (hS.mono fun c hc => ?_)
    show (c.map (cf f), c.rev.map (cf f)) = (c.map (cf f), (c.map (cf f)).rev)
    rw [N3_2.rev_map isClosed_closure.isCompact hc.2 (cf_cont hf).continuousOn]
  have e2 : ((refI k s b).prod (refT k s t)).map F = (inChart f (refI k s b)).prod (inChart f (refT k s t)) := by
    rw [law_cf f ((refI_sc hk b).mono fun _ h => h.2), law_cf f ((refT_sc hk t).mono fun _ h => h.2)]
    exact (Measure.map_prod_map _ _ hm hm).symm
  rwa [e1, e2] at h1

/-- **Two laws with the reference germs in two charts which agree at both ends.** -/
theorem chart_tt (hk : ordinary k) {b t : ℝ} {f f' : SphereMap} (hf : Cht f) (hf' : Cht f') (hL : LC2 f f')
    {Q Q' : Measure Curve} (hQ : HasRef k s b t Q) (hQ' : HasRef k s b t Q') :
    TT tw (inChart (cf f) Q) (inChart (cf f') Q') := by
  refine TT.pull (flt_st.two flt_st) measurable_ends ?_
  refine ((ref_chart hk hf hQ).trans ?_).trans (ref_chart hk hf' hQ').symm
  exact TT.prod flt_st flt_st (refI_chart hk b hf hf' hL.1) (refT_chart hk t hf hf' hL.2)

/-- The arc of a pass has the reference germs. -/
theorem arc_ref (hk : ordinary k) {v : Wall} (hv : v.valid) :
    HasRef k s v.bottom v.top (((passWord k s v).field k).map fun h => (upPass k s v h).arc) := by
  have hm := arc_aem hk s hv
  refine ⟨(ae_map_iff hm measurableSet_sc).2 ?_, ?_⟩
  · filter_upwards [N7_3Fin.two_good (s := s) hk hv] with h hh
    exact ⟨hh.1.2.2.1, hh.1.2.1.2.2⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_ends.aemeasurable hm]
    exact one_tt hk hv

/-- The critical chord has the reference germs. -/
theorem crit_ref (hk : ordinary k) : HasRef k s (avoid k + 2) (avoid k + 2) (adjLaw k (avoid k) (avoid k)) := by
  have ha := neg_two_lt_avoid hk.1
  have hb : 0 < avoid k + 2 := by linarith
  have hc := const_valid (avoid k + 2)
  have ht : (Wall.constant (avoid k + 2)).top = avoid k + 2 := by rw [top_list]; simp [Wall.constant]
  have e : adjLaw k (avoid k) (avoid k) = chordal k (passWord k s (Wall.constant (avoid k + 2))) := by
    rw [passWord_gw k s hc, ← adS_word]
    unfold adS
    rw [show -2 + (avoid k + 2) = avoid k by ring]
    cases s <;> rfl
  have hg := N3_2.good_adjacent hk ha ha
  have i1 := refI_prob (s := s) hk.1 (avoid k + 2)
  have i2 := refT_prob (s := s) hk.1 (avoid k + 2)
  have hp : IsProbabilityMeasure (adjLaw k (avoid k) (avoid k)) := adj_prob hk.1
  refine ⟨hg.mono fun c hc => ⟨hc.1, hc.2.2.2⟩, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff measurable_ends.aemeasurable).2 hp
  have h1 : TT (two stubSeq stubSeq) ((refI k s (avoid k + 2)).prod (refT k s (avoid k + 2)))
      ((refI k s (avoid k + 2)).prod (refT k s (avoid k + 2))) :=
    TT.prod flt_st flt_st (refI_tt hk.1 _) (by
      exact (refI_tt (s := s.opp) hk.1 (avoid k + 2)).map flt_st flt_st measurable_exch.aemeasurable
        measurable_exch.aemeasurable (S := SC) (ae_add_measure_iff.2 ⟨refI_sc hk _, refI_sc hk _⟩)
        fun x hx y hy hr => sc_rel cht_exchange hx hy hr)
  refine (TT.of_null (flt_st.two flt_st) (fun B hB => (h1.2.2 B hB).2) fun B hB h0 => ?_).symm
  rw [Measure.map_apply measurable_ends (hB.measurable (flt_st.two flt_st))]
  have h3 := two_null hk s hc hb (ht.symm ▸ hb) hB (by rw [ht]; exact h0)
  rw [← e] at h3
  have h4 : ∀ᵐ c ∂adjLaw k (avoid k) (avoid k), (c, c.rev) ∉ B := by
    filter_upwards [h3, hg] with c h5 h6 using h5 h6.2.2.1
  exact measure_mono_null (fun h hh => not_not.2 hh) h4

/-! ### Images of kernels -/

section Ker

variable {X Y C : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]

theorem kmap_aem {μ : Measure X} [IsFiniteMeasure μ] {K : Kernel X C} [IsMarkovKernel K] {T : X × C → Y}
    (hT : AEMeasurable T (μ ⊗ₘ K)) : AEMeasurable (fun x => (K x).map fun c => T (x, c)) μ ∧
      ∀ᵐ x ∂μ, AEMeasurable (fun c => T (x, c)) (K x) := by
  obtain ⟨T', hT', he⟩ := hT
  have h1 := Measure.ae_ae_of_ae_compProd he
  refine ⟨⟨fun x => (K x).map fun c => T' (x, c), ?_, h1.mono fun x hx => Measure.map_congr hx⟩,
    h1.mono fun x hx => ⟨_, hT'.comp measurable_prodMk_left, hx⟩⟩
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h2 : (fun x => ((K x).map fun c => T' (x, c)) B) = fun x => K x (Prod.mk x ⁻¹' (T' ⁻¹' B)) :=
    funext fun x => Measure.map_apply (hT'.comp measurable_prodMk_left) hB
  rw [h2]
  exact Kernel.measurable_kernel_prodMk_left (hT' hB)

theorem joint_kmap [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : Kernel X C} [IsMarkovKernel K]
    {T : X × C → Y} (hT : AEMeasurable T (μ ⊗ₘ K)) :
    joint μ (fun x => (K x).map fun c => T (x, c)) = (μ ⊗ₘ K).map fun z => (z.1, T z) := by
  obtain ⟨h1, h2⟩ := kmap_aem hT
  have hp : ∀ᵐ x ∂μ, IsProbabilityMeasure ((K x).map fun c => T (x, c)) :=
    h2.mono fun x hx => (Measure.isProbabilityMeasure_map_iff hx).2 inferInstance
  have hm : AEMeasurable (fun z : X × C => (z.1, T z)) (μ ⊗ₘ K) := measurable_fst.aemeasurable.prodMk hT
  ext B hB
  rw [(joint_apply h1 hp hB).2, Measure.map_apply_of_aemeasurable hm hB]
  obtain ⟨T', hT', he⟩ := hT
  have h3 : (fun z : X × C => (z.1, T z)) ⁻¹' B =ᵐ[μ ⊗ₘ K] (fun z : X × C => (z.1, T' z)) ⁻¹' B := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [he] with z hz
    show (z.1, T z) ∈ B ↔ (z.1, T' z) ∈ B
    rw [hz]
  rw [measure_congr h3, Measure.compProd_apply ((measurable_fst.prodMk hT') hB)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd he] with x hx
  rw [Measure.map_congr hx]
  exact Measure.map_apply (hT'.comp measurable_prodMk_left) (measurable_prodMk_left hB)

end Ker

end IGBlueprint.Lib.N12_1Fin
