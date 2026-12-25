import IGBlueprint.Lib.N76_5Earlier

/-! Lemma 76.5, far field: the compensation identity for a function of a bead and of the whole
configuration of the other beads. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BoundedContinuousFunction

namespace IGBlueprint.N765

/-- The positive times other than `t`. -/
def otherTimes (t : ℝ) : Set ℝ := Ioi 0 \ {t}

theorem measurableSet_otherTimes (t : ℝ) : MeasurableSet (otherTimes t) :=
  measurableSet_Ioi.diff (measurableSet_singleton t)

/-- The configuration of the beads at the positive times other than `t`. -/
def othersConfig (t : ℝ) (D : BeadSequence) : Measure (ℝ × Fld quantumStrip) :=
  Measure.sum fun n => if (D n).1 ∈ otherTimes t then Measure.dirac (beadPoint D n) else 0

theorem others_apply (D : BeadSequence) (t : ℝ) {B : Set (ℝ × Fld quantumStrip)}
    (hB : MeasurableSet B) : othersConfig t D B =
      ∑' n, if (D n).1 ∈ otherTimes t then B.indicator 1 (beadPoint D n) else 0 := by
  rw [othersConfig, Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  split_ifs with h
  · exact Measure.dirac_apply' _ hB
  · simp

theorem measurable_others_apply {α : Type*} [MeasurableSpace α] {d : α → BeadSequence}
    {t : α → ℝ} (hd : Measurable d) (ht : Measurable t) {B : Set (ℝ × Fld quantumStrip)}
    (hB : MeasurableSet B) : Measurable fun a => othersConfig (t a) (d a) B := by
  simp only [others_apply _ _ hB]
  refine Measurable.tsum fun n => ?_
  have hp : Measurable fun a => beadPoint (d a) n := (measurable_beadPoint n).comp hd
  refine Measurable.ite ?_ ((measurable_const.indicator hB).comp hp) measurable_const
  exact (measurableSet_lt measurable_const hp.fst).inter (measurableSet_eq_fun hp.fst ht).compl

theorem measurable_others {α : Type*} [MeasurableSpace α] {d : α → BeadSequence} {t : α → ℝ}
    (hd : Measurable d) (ht : Measurable t) :
    Measurable fun a => othersConfig (t a) (d a) :=
  Measure.measurable_of_measurable_coe _ fun _ hB => measurable_others_apply hd ht hB

/-- Configurations before time `t` live on positive times. -/
theorem others_compl (D : BeadSequence) (t : ℝ) :
    othersConfig t D (Ici (0 : ℝ) ×ˢ (univ : Set (Fld quantumStrip)))ᶜ = 0 := by
  have hm : MeasurableSet (Ici (0 : ℝ) ×ˢ (univ : Set (Fld quantumStrip)))ᶜ :=
    (measurableSet_Ici.prod MeasurableSet.univ).compl
  rw [others_apply _ _ hm, ENNReal.tsum_eq_zero]
  intro n
  split_ifs with h
  · have h1 : beadPoint D n ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Fld quantumStrip)) :=
      ⟨show (0 : ℝ) ≤ (D n).1 from (mem_Ioi.1 h.1).le, mem_univ _⟩
    exact indicator_of_notMem (notMem_compl_iff.2 h1) _
  · rfl

theorem beadConfig_others (S : Set (ℝ × Fld quantumStrip)) (hS : MeasurableSet S)
    (D : BeadSequence) (t : ℝ) {B : Set (ℝ × Fld quantumStrip)} (hB : MeasurableSet B) :
    beadConfig S D (otherTimes t ×ˢ univ ∩ B) = othersConfig t D (B ∩ S) := by
  have hT : MeasurableSet (otherTimes t ×ˢ (univ : Set (Fld quantumStrip))) :=
    (measurableSet_otherTimes _).prod MeasurableSet.univ
  rw [others_apply _ _ (hB.inter hS), beadConfig, Measure.restrict_apply (hT.inter hB),
    Measure.sum_apply _ ((hT.inter hB).inter hS)]
  refine tsum_congr fun n => ?_
  rw [Measure.dirac_apply' _ ((hT.inter hB).inter hS)]
  have e : beadPoint D n ∈ (otherTimes t ×ˢ univ : Set (ℝ × Fld quantumStrip)) ↔
      (D n).1 ∈ otherTimes t := by simp only [beadPoint, mem_prod, mem_univ, and_true]
  by_cases h1 : (D n).1 ∈ otherTimes t
  · rw [if_pos h1]
    by_cases h2 : beadPoint D n ∈ B ∩ S
    · rw [indicator_of_mem h2, indicator_of_mem (show beadPoint D n ∈
        (otherTimes t ×ˢ univ : Set (ℝ × Fld quantumStrip)) ∩ B ∩ S from ⟨⟨e.2 h1, h2.1⟩, h2.2⟩)]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 ⟨h.1.2, h.2⟩]
  · rw [if_neg h1, indicator_of_notMem fun h => h1 (e.1 h.1.1)]

attribute [local irreducible] othersConfig in
set_option maxHeartbeats 4000000 in
/-- **Compensation with the other beads.** The integrand at a bead may see every other bead. -/
theorem bead_compensation_others {γ W : ℝ} {P : Measure BeadSequence} (h : quantumWedge γ W P)
    (hsig : ∀ N, diskHeightLaw γ W N → SigmaFinite N) (hLib : LibraryPoisson) :
    ∃ N : Measure (Fld quantumStrip), diskHeightLaw γ W N ∧ BeadCounts P N ∧
      ∀ A : Set (ℝ × Fld quantumStrip), MeasurableSet A → A ⊆ Ioi 0 ×ˢ univ →
        ∀ φ : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞, Measurable φ →
          ∫⁻ D, ∑' n, A.indicator (fun x => φ (x, othersConfig x.1 D)) (beadPoint D n) ∂P =
            ∫⁻ x in A, ∫⁻ D, φ (x, othersConfig x.1 D) ∂P
              ∂(volume.restrict (Ioi 0)).prod N := by
  have hP : IsProbabilityMeasure P := h.1
  obtain ⟨N, hN, hcnt, hc⟩ := bead_compensation h
  refine ⟨N, hN, hcnt, fun A hA hA0 φ hφ => ?_⟩
  have := hsig N hN
  set I := (volume.restrict (Ioi (0 : ℝ))).prod N with hI
  set S : ℕ → Set (ℝ × Fld quantumStrip) := fun m => Icc (0 : ℝ) m ×ˢ spanningSets N m with hSdef
  have hSm : ∀ m, MeasurableSet (S m) := fun m =>
    measurableSet_Icc.prod (measurableSet_spanningSets N m)
  have hfin : ∀ m, I (S m) < ⊤ := by
    intro m
    rw [hI, hSdef, Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top)
      (measure_spanningSets_lt_top N m)
  have hSmono : Monotone S := fun m n hmn =>
    prod_mono (Icc_subset_Icc le_rfl (by exact_mod_cast hmn)) (monotone_spanningSets N hmn)
  have hSun : ⋃ m, S m = Ici (0 : ℝ) ×ˢ (univ : Set (Fld quantumStrip)) := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      exact ⟨hm.1.1, mem_univ _⟩
    · have h2 : x.2 ∈ ⋃ m, spanningSets N m := by rw [iUnion_spanningSets]; exact mem_univ _
      obtain ⟨m, hm⟩ := mem_iUnion.1 h2
      obtain ⟨k, hk⟩ := exists_nat_ge x.1
      exact mem_iUnion.2 ⟨max m k, ⟨hx.1, hk.trans (by exact_mod_cast le_max_right m k)⟩,
        monotone_spanningSets N (le_max_left m k) hm⟩
  -- finitely many counts, on a piece of finite intensity
  have key : ∀ (J : Finset {s : Set (ℝ × Fld quantumStrip) // MeasurableSet s}) (m₀ : ℕ)
      (B : Set (ℝ × Fld quantumStrip)), MeasurableSet B → B ⊆ S m₀ →
      ∀ g : (J → ℝ≥0∞) → ℝ≥0∞, Measurable g →
        ∫⁻ D, ∑' n, B.indicator (fun x => g fun i => othersConfig x.1 D i.1.1)
            (beadPoint D n) ∂P =
          ∫⁻ x in B, ∫⁻ D, g (fun i => othersConfig x.1 D i.1.1) ∂P ∂I := by
    intro J m₀ B hB hBm g hg
    have hBfin : I B < ⊤ := lt_of_le_of_lt (measure_mono hBm) (hfin m₀)
    have hstep : ∀ m, m₀ ≤ m → ∀ ψ : (J → ℝ≥0∞) → ℝ≥0∞, Measurable ψ →
        ∫⁻ D, ∑' n, B.indicator (fun x => ψ fun i => othersConfig x.1 D (i.1.1 ∩ S m))
            (beadPoint D n) ∂P =
          ∫⁻ x in B, ∫⁻ D, ψ (fun i => othersConfig x.1 D (i.1.1 ∩ S m)) ∂P ∂I := by
      intro m hm ψ hψ
      have hBS : B ⊆ S m := hBm.trans (hSmono hm)
      obtain ⟨hfinite, hrest⟩ := hc (S m) (hSm m) (hfin m)
      have : IsFiniteMeasure (I.restrict (S m)) := isFiniteMeasure_restrict.2 (hfin m).ne
      obtain ⟨L₀, hU, hM⟩ := hLib _ this
      let κ := finKernel (Y := ℝ × Fld quantumStrip)
      let F : ℝ × Fld quantumStrip → Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun x C =>
        B.indicator (fun x => ψ fun i => κ C (otherTimes x.1 ×ˢ univ ∩ i.1.1)) x
      have hZ : ∀ i : J, Measurable fun p : (ℝ × Fld quantumStrip) ×
          Measure (ℝ × Fld quantumStrip) => κ p.2 (otherTimes p.1.1 ×ˢ univ ∩ i.1.1) := by
        intro i
        have hT : MeasurableSet {q : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) ×
            (ℝ × Fld quantumStrip) | q.2 ∈ otherTimes q.1.1.1 ×ˢ univ ∩ i.1.1} := by
          have h1 : Measurable fun q : ((ℝ × Fld quantumStrip) ×
              Measure (ℝ × Fld quantumStrip)) × (ℝ × Fld quantumStrip) => q.2.1 := by fun_prop
          have h2 : Measurable fun q : ((ℝ × Fld quantumStrip) ×
              Measure (ℝ × Fld quantumStrip)) × (ℝ × Fld quantumStrip) => q.1.1.1 := by fun_prop
          have e : {q : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) ×
              (ℝ × Fld quantumStrip) | q.2 ∈ otherTimes q.1.1.1 ×ˢ univ ∩ i.1.1} =
              {q | 0 < q.2.1} ∩ {q | q.2.1 = q.1.1.1}ᶜ ∩ Prod.snd ⁻¹' i.1.1 := by
            ext q
            simp only [otherTimes, mem_setOf_eq, mem_inter_iff, mem_prod, mem_diff, mem_Ioi,
              mem_singleton_iff, mem_univ, and_true, mem_preimage, mem_compl_iff]
          rw [e]
          exact ((measurableSet_lt measurable_const h1).inter (measurableSet_eq_fun h1 h2).compl).inter
            (measurable_snd i.1.2)
        exact Kernel.measurable_kernel_prodMk_left
          (κ := κ.comap Prod.snd measurable_snd) hT
      have hF : Measurable fun p : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) =>
          F p.1 p.2 := by
        have e : (fun p : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) => F p.1 p.2) =
            (Prod.fst ⁻¹' B).indicator fun p =>
              ψ fun i => κ p.2 (otherTimes p.1.1 ×ˢ univ ∩ i.1.1) := rfl
        rw [e]
        exact (hψ.comp (measurable_pi_iff.2 hZ)).indicator (measurable_fst hB)
      have hval : ∀ (D : BeadSequence), beadConfig (S m) D univ < ⊤ → ∀ (t : ℝ) (i : J),
          κ (beadConfig (S m) D) (otherTimes t ×ˢ univ ∩ i.1.1) =
            othersConfig t D (i.1.1 ∩ S m) := by
        intro D hD t i
        rw [finKernel_eq hD]
        exact beadConfig_others _ (hSm m) D t i.1.2
      have hval' : ∀ (D : BeadSequence), beadConfig (S m) D univ < ⊤ →
          ∀ (x : ℝ × Fld quantumStrip) (i : J),
          κ (beadConfig (S m) D + Measure.dirac x) (otherTimes x.1 ×ˢ univ ∩ i.1.1) =
            othersConfig x.1 D (i.1.1 ∩ S m) := by
        intro D hD x i
        have h2 : (beadConfig (S m) D + Measure.dirac x) univ < ⊤ := by
          rw [Measure.add_apply, measure_univ (μ := Measure.dirac x)]
          exact ENNReal.add_lt_top.2 ⟨hD, ENNReal.one_lt_top⟩
        have hx : x ∉ otherTimes x.1 ×ˢ (univ : Set (Fld quantumStrip)) ∩ i.1.1 :=
          fun hx => hx.1.1.2 rfl
        have hw : MeasurableSet (otherTimes x.1 ×ˢ (univ : Set (Fld quantumStrip)) ∩ i.1.1) :=
          ((measurableSet_otherTimes _).prod MeasurableSet.univ).inter i.1.2
        rw [finKernel_eq h2, Measure.add_apply, Measure.dirac_apply' _ hw,
          indicator_of_notMem hx, add_zero]
        exact beadConfig_others _ (hSm m) D x.1 i.1.2
      have key := hrest L₀ hU hM F hF
      have e1 : ∫⁻ D, ∑' n, (S m).indicator (fun x => F x (beadConfig (S m) D)) (beadPoint D n) ∂P
          = ∫⁻ D, ∑' n, B.indicator
              (fun x => ψ fun i => othersConfig x.1 D (i.1.1 ∩ S m)) (beadPoint D n) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfinite] with D hD
        refine tsum_congr fun n => ?_
        by_cases h1 : beadPoint D n ∈ B
        · simp only [indicator_of_mem (hBS h1), F, indicator_of_mem h1, hval D hD]
        · by_cases h2 : beadPoint D n ∈ S m
          · simp only [indicator_of_mem h2, F, indicator_of_notMem h1]
          · rw [indicator_of_notMem h2, indicator_of_notMem h1]
      have e2 : ∫⁻ x in S m, ∫⁻ D, F x (beadConfig (S m) D + Measure.dirac x) ∂P ∂I =
          ∫⁻ x in B, ∫⁻ D, ψ (fun i => othersConfig x.1 D (i.1.1 ∩ S m)) ∂P ∂I := by
        have h1 : ∀ x, ∫⁻ D, F x (beadConfig (S m) D + Measure.dirac x) ∂P =
            B.indicator (fun x => ∫⁻ D,
              ψ (fun i => othersConfig x.1 D (i.1.1 ∩ S m)) ∂P) x := by
          intro x
          by_cases h1 : x ∈ B
          · rw [indicator_of_mem h1]
            refine lintegral_congr_ae ?_
            filter_upwards [hfinite] with D hD
            simp only [F, indicator_of_mem h1, hval' D hD]
          · simp only [F, indicator_of_notMem h1, lintegral_zero]
        simp_rw [h1]
        rw [lintegral_indicator hB, Measure.restrict_restrict hB, inter_eq_left.2 hBS]
      rw [← e1, ← e2]
      exact key
    -- the limit in the pieces
    set E : Set (BeadSequence × ℕ) := {p | beadPoint p.1 p.2 ∈ B} with hE
    set a : BeadSequence × ℕ → J → ℝ≥0∞ := fun p i =>
      othersConfig (p.1 p.2).1 p.1 i.1.1 with ha
    set b : (ℝ × Fld quantumStrip) × BeadSequence → J → ℝ≥0∞ := fun p i =>
      othersConfig p.1.1 p.2 i.1.1 with hb
    have hEm : MeasurableSet E :=
      (measurable_from_prod_countable_left fun n => measurable_beadPoint n) hB
    have ham : Measurable a := by
      refine measurable_from_prod_countable_left fun n => measurable_pi_iff.2 fun i => ?_
      have ht : Measurable fun D : BeadSequence => (D n).1 := (measurable_beadPoint n).fst
      exact measurable_others_apply measurable_id ht i.1.2
    have hbm : Measurable b := measurable_pi_iff.2 fun i =>
      measurable_others_apply measurable_snd measurable_fst.fst i.1.2
    set μ₁ := ((P.prod Measure.count).restrict E).map a with hμ₁
    set μ₂ := ((I.restrict B).prod P).map b with hμ₂
    have e₁ : ∀ ψ : (J → ℝ≥0∞) → ℝ≥0∞, Measurable ψ → ∫⁻ z, ψ z ∂μ₁ =
        ∫⁻ D, ∑' n, B.indicator (fun x => ψ fun i => othersConfig x.1 D i.1.1)
          (beadPoint D n) ∂P := by
      intro ψ hψ
      rw [hμ₁, lintegral_map hψ ham, ← lintegral_indicator hEm,
        lintegral_prod (E.indicator fun p => ψ (a p))
          (((hψ.comp ham).indicator hEm).aemeasurable)]
      refine lintegral_congr fun D => ?_
      rw [lintegral_count]
      rfl
    have : IsFiniteMeasure (I.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
    have e₂ : ∀ ψ : (J → ℝ≥0∞) → ℝ≥0∞, Measurable ψ → ∫⁻ z, ψ z ∂μ₂ =
        ∫⁻ x in B, ∫⁻ D, ψ (fun i => othersConfig x.1 D i.1.1) ∂P ∂I := by
      intro ψ hψ
      rw [hμ₂, lintegral_map hψ hbm, lintegral_prod (fun p => ψ (b p)) (hψ.comp hbm).aemeasurable]
    have hcont : ∀ f : (J → ℝ≥0∞) →ᵇ ℝ≥0, ∫⁻ z, f z ∂μ₁ = ∫⁻ z, f z ∂μ₂ := by
      intro f
      set ψ : (J → ℝ≥0∞) → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hψdef
      have hψ : Measurable ψ := f.continuous.measurable.coe_nnreal_ennreal
      set C : ℝ≥0∞ := (nndist f 0 : ℝ≥0∞) with hC
      have hψC : ∀ z, ψ z ≤ C := fun z => by
        have := BoundedContinuousFunction.NNReal.upper_bound f z
        exact ENNReal.coe_le_coe.2 this
      have hCt : C ≠ ⊤ := ENNReal.coe_ne_top
      have hlim : ∀ (D : BeadSequence) (t : ℝ),
          Tendsto (fun m => ψ fun i : J => othersConfig t D (i.1.1 ∩ S m)) atTop
            (𝓝 (ψ fun i => othersConfig t D i.1.1)) := by
        intro D t
        have h2 : Tendsto (fun m => fun i : J => othersConfig t D (i.1.1 ∩ S m)) atTop
            (𝓝 fun i => othersConfig t D i.1.1) := by
          refine tendsto_pi_nhds.2 fun i => ?_
          have h3 := tendsto_measure_iUnion_atTop (μ := othersConfig t D)
            (s := fun m => i.1.1 ∩ S m) (fun m n hmn => inter_subset_inter_right _ (hSmono hmn))
          rwa [← inter_iUnion, hSun, measure_inter_conull (others_compl D t)] at h3
        exact ENNReal.tendsto_coe.2 ((f.continuous.tendsto _).comp h2)
      have hbound : ∫⁻ D, ∑' n, B.indicator (fun _ => C) (beadPoint D n) ∂P ≠ ⊤ := by
        have := hstep m₀ le_rfl (fun _ => C) measurable_const
        rw [this]
        simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top hCt hBfin.ne
      have hm1 : ∀ m, Measurable fun D : BeadSequence => ∑' n,
          B.indicator (fun x => ψ fun i => othersConfig x.1 D (i.1.1 ∩ S m))
            (beadPoint D n) := by
        intro m
        refine Measurable.tsum fun n => ?_
        have ht : Measurable fun D : BeadSequence => (D n).1 := (measurable_beadPoint n).fst
        have hz : Measurable fun D : BeadSequence => fun i : J =>
            othersConfig (D n).1 D (i.1.1 ∩ S m) := measurable_pi_iff.2 fun i =>
          measurable_others_apply measurable_id ht (i.1.2.inter (hSm m))
        exact (hψ.comp hz).indicator (measurable_beadPoint n hB)
      have hL : Tendsto (fun m => ∫⁻ D, ∑' n,
          B.indicator (fun x => ψ fun i => othersConfig x.1 D (i.1.1 ∩ S m))
            (beadPoint D n) ∂P) atTop
          (𝓝 (∫⁻ D, ∑' n, B.indicator (fun x => ψ fun i => othersConfig x.1 D i.1.1)
            (beadPoint D n) ∂P)) := by
        refine tendsto_lintegral_of_dominated_convergence
          (fun D => ∑' n, B.indicator (fun _ => C) (beadPoint D n)) hm1 (fun m => ?_) hbound ?_
        · exact Eventually.of_forall fun D => ENNReal.tsum_le_tsum fun n =>
            indicator_le_indicator (hψC _)
        · have hbd : ∀ᵐ D ∂P, ∑' n, B.indicator (fun _ => C) (beadPoint D n) < ⊤ := by
            refine ae_lt_top ?_ hbound
            exact Measurable.tsum fun n =>
              measurable_const.indicator (measurable_beadPoint n hB)
          filter_upwards [hbd] with D hD
          have := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
            (F := fun m n => B.indicator
              (fun x => ψ fun i => othersConfig x.1 D (i.1.1 ∩ S m)) (beadPoint D n))
            (f := fun n => B.indicator
              (fun x => ψ fun i => othersConfig x.1 D i.1.1) (beadPoint D n))
            (fun n => B.indicator (fun _ => C) (beadPoint D n)) (fun _ => measurable_of_countable _)
            (fun m => Eventually.of_forall fun n => indicator_le_indicator (hψC _))
            (by rw [lintegral_count]; exact hD.ne)
            (Eventually.of_forall fun n => by
              by_cases h1 : beadPoint D n ∈ B
              · simp only [indicator_of_mem h1]
                exact hlim D _
              · simp only [indicator_of_notMem h1, tendsto_const_nhds])
          simpa only [lintegral_count] using this
      have hR : Tendsto (fun m => ∫⁻ x in B, ∫⁻ D,
            ψ (fun i => othersConfig x.1 D (i.1.1 ∩ S m)) ∂P ∂I) atTop
          (𝓝 (∫⁻ x in B, ∫⁻ D, ψ (fun i => othersConfig x.1 D i.1.1) ∂P ∂I)) := by
        have hj : ∀ m, Measurable fun p : (ℝ × Fld quantumStrip) × BeadSequence =>
            ψ fun i : J => othersConfig p.1.1 p.2 (i.1.1 ∩ S m) := fun m =>
          hψ.comp (measurable_pi_iff.2 fun i =>
            measurable_others_apply measurable_snd measurable_fst.fst (i.1.2.inter (hSm m)))
        have hj2 : ∀ (m : ℕ) (x : ℝ × Fld quantumStrip), Measurable fun D : BeadSequence =>
            ψ fun i : J => othersConfig x.1 D (i.1.1 ∩ S m) := fun m x =>
          hψ.comp (measurable_pi_iff.2 fun i =>
            measurable_others_apply measurable_id measurable_const (i.1.2.inter (hSm m)))
        refine tendsto_lintegral_of_dominated_convergence (fun _ => C)
          (fun m => (hj m).lintegral_prod_right') (fun m => ?_) ?_ ?_
        · exact Eventually.of_forall fun x => (lintegral_mono fun D => hψC _).trans (by simp)
        · rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_ne_top hCt hBfin.ne
        · refine Eventually.of_forall fun x => ?_
          refine tendsto_lintegral_of_dominated_convergence (fun _ => C)
            (fun m => hj2 m x)
            (fun m => Eventually.of_forall fun D => hψC _) (by simpa using hCt)
            (Eventually.of_forall fun D => hlim D _)
      rw [e₁ ψ hψ, e₂ ψ hψ]
      refine tendsto_nhds_unique (hL.congr' ?_) hR
      filter_upwards [eventually_ge_atTop m₀] with m hm
      exact hstep m hm ψ hψ
    have : IsFiniteMeasure μ₂ := by rw [hμ₂]; infer_instance
    have : IsFiniteMeasure μ₁ := by
      refine ⟨?_⟩
      have h1 := hcont (BoundedContinuousFunction.const _ 1)
      simp only [BoundedContinuousFunction.const_apply, ENNReal.coe_one, lintegral_const,
        one_mul] at h1
      rw [h1]; exact measure_lt_top _ _
    have e : μ₁ = μ₂ := ext_of_forall_lintegral_eq_of_IsFiniteMeasure hcont
    rw [← e₁ g hg, ← e₂ g hg, e]
  -- the identity of the two measures on a piece of finite intensity
  have piece_eq : ∀ (m₀ : ℕ) (B : Set (ℝ × Fld quantumStrip)), MeasurableSet B → B ⊆ S m₀ →
      ∫⁻ D, ∑' n, B.indicator (fun x => φ (x, othersConfig x.1 D)) (beadPoint D n) ∂P =
        ∫⁻ x in B, ∫⁻ D, φ (x, othersConfig x.1 D) ∂P ∂I := by
    intro m₀ B hB hBm
    have hBfin : I B < ⊤ := lt_of_le_of_lt (measure_mono hBm) (hfin m₀)
    have : IsFiniteMeasure (I.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
    set E : Set (BeadSequence × ℕ) := {p | beadPoint p.1 p.2 ∈ B} with hE
    set a : BeadSequence × ℕ → (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) := fun p =>
      (beadPoint p.1 p.2, othersConfig (p.1 p.2).1 p.1) with ha
    set b : (ℝ × Fld quantumStrip) × BeadSequence →
        (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) := fun p =>
      (p.1, othersConfig p.1.1 p.2) with hb
    have hEm : MeasurableSet E :=
      (measurable_from_prod_countable_left fun n => measurable_beadPoint n) hB
    have ham : Measurable a := by
      refine measurable_from_prod_countable_left fun n => ?_
      have ht : Measurable fun D : BeadSequence => (D n).1 := (measurable_beadPoint n).fst
      exact (measurable_beadPoint n).prodMk (measurable_others measurable_id ht)
    have hbm : Measurable b :=
      measurable_fst.prodMk (measurable_others measurable_snd measurable_fst.fst)
    set μ₁ := ((P.prod Measure.count).restrict E).map a with hμ₁
    set μ₂ := ((I.restrict B).prod P).map b with hμ₂
    have e₁ : ∀ ψ : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞,
        Measurable ψ → ∫⁻ z, ψ z ∂μ₁ =
        ∫⁻ D, ∑' n, B.indicator (fun x => ψ (x, othersConfig x.1 D)) (beadPoint D n) ∂P := by
      intro ψ hψ
      rw [hμ₁, lintegral_map hψ ham, ← lintegral_indicator hEm,
        lintegral_prod (E.indicator fun p => ψ (a p))
          (((hψ.comp ham).indicator hEm).aemeasurable)]
      refine lintegral_congr fun D => ?_
      rw [lintegral_count]
      rfl
    have e₂ : ∀ ψ : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞,
        Measurable ψ → ∫⁻ z, ψ z ∂μ₂ =
        ∫⁻ x in B, ∫⁻ D, ψ (x, othersConfig x.1 D) ∂P ∂I := by
      intro ψ hψ
      rw [hμ₂, lintegral_map hψ hbm, lintegral_prod (fun p => ψ (b p)) (hψ.comp hbm).aemeasurable]
    -- rectangles of a set of beads and finitely many counts
    let v : (J : Finset {s : Set (ℝ × Fld quantumStrip) // MeasurableSet s}) →
        Measure (ℝ × Fld quantumStrip) → J → ℝ≥0∞ := fun _ M i => M i.1.1
    have hv : ∀ J, Measurable (v J) := fun J =>
      measurable_pi_iff.2 fun i => Measure.measurable_coe i.1.2
    let cyl : Set (Set (Measure (ℝ × Fld quantumStrip))) :=
      {T | ∃ J : Finset {s : Set (ℝ × Fld quantumStrip) // MeasurableSet s},
        ∃ U : Set (J → ℝ≥0∞), MeasurableSet U ∧ T = v J ⁻¹' U}
    have hcylpi : IsPiSystem cyl := by
      rintro _ ⟨J, U, hU, rfl⟩ _ ⟨J', U', hU', rfl⟩ -
      refine ⟨J ∪ J', (fun w (i : J) => w ⟨i.1, Finset.mem_union_left _ i.2⟩) ⁻¹' U ∩
        (fun w (i : J') => w ⟨i.1, Finset.mem_union_right _ i.2⟩) ⁻¹' U', ?_, rfl⟩
      exact ((measurable_pi_iff.2 fun i => measurable_pi_apply _) hU).inter
        ((measurable_pi_iff.2 fun i => measurable_pi_apply _) hU')
    have hcylgen : (inferInstance : MeasurableSpace (Measure (ℝ × Fld quantumStrip))) =
        MeasurableSpace.generateFrom cyl := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · have h1 : @Measurable _ _ (MeasurableSpace.generateFrom cyl) _
            (id : Measure (ℝ × Fld quantumStrip) → Measure (ℝ × Fld quantumStrip)) := by
          refine @Measure.measurable_of_measurable_coe _ _ _ (MeasurableSpace.generateFrom cyl)
            id fun s hs => ?_
          intro U hU
          set F : Finset {s : Set (ℝ × Fld quantumStrip) // MeasurableSet s} := {⟨s, hs⟩} with hF
          have hmem : (⟨s, hs⟩ : {s : Set (ℝ × Fld quantumStrip) // MeasurableSet s}) ∈ F :=
            Finset.mem_singleton_self _
          have hm : Measurable fun w : F → ℝ≥0∞ => w ⟨⟨s, hs⟩, hmem⟩ := measurable_pi_apply _
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨F, (fun w : F → ℝ≥0∞ => w ⟨⟨s, hs⟩, hmem⟩) ⁻¹' U, hm hU, rfl⟩
        exact fun T hT => h1 hT
      · rintro _ ⟨J, U, hU, rfl⟩
        exact hv J hU
    have hrect : ∀ (C : Set (ℝ × Fld quantumStrip)), MeasurableSet C →
        ∀ T ∈ cyl, μ₁ (C ×ˢ T) = μ₂ (C ×ˢ T) := by
      rintro C hC _ ⟨J, U, hU, rfl⟩
      have hR : MeasurableSet (C ×ˢ (v J ⁻¹' U)) := hC.prod (hv J hU)
      have hg : Measurable (U.indicator (1 : (J → ℝ≥0∞) → ℝ≥0∞)) := measurable_const.indicator hU
      have hpt : ∀ (x : ℝ × Fld quantumStrip) (D : BeadSequence),
          (C ×ˢ (v J ⁻¹' U)).indicator
              (1 : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞)
              (x, othersConfig x.1 D) =
            C.indicator (fun x => U.indicator 1 fun i : J => othersConfig x.1 D i.1.1) x := by
        intro x D
        by_cases h1 : x ∈ C
        · rw [indicator_of_mem h1]
          by_cases h2 : (fun i : J => othersConfig x.1 D i.1.1) ∈ U
          · rw [indicator_of_mem h2, indicator_of_mem (show (x, othersConfig x.1 D) ∈
              C ×ˢ (v J ⁻¹' U) from ⟨h1, h2⟩)]
            rfl
          · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 h.2]
        · rw [indicator_of_notMem h1, indicator_of_notMem fun h => h1 h.1]
      have hk := key J m₀ (B ∩ C) (hB.inter hC) (inter_subset_left.trans hBm) _ hg
      rw [← lintegral_indicator_one hR, ← lintegral_indicator_one hR,
        e₁ _ (measurable_one.indicator hR), e₂ _ (measurable_one.indicator hR)]
      simp only [hpt]
      calc _ = ∫⁻ D, ∑' n, (B ∩ C).indicator
              (fun x => U.indicator 1 fun i : J => othersConfig x.1 D i.1.1)
              (beadPoint D n) ∂P := by
            simp only [indicator_indicator]
        _ = _ := hk
        _ = _ := by
          have h1 : ∀ x : ℝ × Fld quantumStrip, ∫⁻ D,
              C.indicator (fun x => U.indicator 1
                fun i : J => othersConfig x.1 D i.1.1) x ∂P =
              C.indicator (fun x => ∫⁻ D, U.indicator 1
                (fun i : J => othersConfig x.1 D i.1.1) ∂P) x := by
            intro x
            by_cases h1 : x ∈ C
            · simp only [indicator_of_mem h1]
            · simp only [indicator_of_notMem h1, lintegral_zero]
          simp_rw [h1]
          rw [lintegral_indicator hC, Measure.restrict_restrict hC, inter_comm]
    have huniv : (univ : Set (Measure (ℝ × Fld quantumStrip))) ∈ cyl :=
      ⟨∅, univ, MeasurableSet.univ, rfl⟩
    have : IsFiniteMeasure μ₂ := by rw [hμ₂]; infer_instance
    have : IsFiniteMeasure μ₁ := by
      refine ⟨?_⟩
      have h1 := hrect univ MeasurableSet.univ univ huniv
      rw [univ_prod_univ] at h1
      rw [h1]; exact measure_lt_top _ _
    have e : μ₁ = μ₂ := by
      refine ext_of_generate_finite (image2 (· ×ˢ ·) {C | MeasurableSet C} cyl) ?_ ?_ ?_ ?_
      · rw [← generateFrom_prod_eq (α := ℝ × Fld quantumStrip)
          (β := Measure (ℝ × Fld quantumStrip)) isCountablySpanning_measurableSet
          ⟨fun _ => univ, fun _ => huniv, iUnion_const _⟩,
          MeasurableSpace.generateFrom_measurableSet, ← hcylgen]
      · exact MeasurableSpace.isPiSystem_measurableSet.prod hcylpi
      · rintro _ ⟨C, hC, T, hT, rfl⟩
        exact hrect C hC T hT
      · have h1 := hrect univ MeasurableSet.univ univ huniv
        rwa [univ_prod_univ] at h1
    rw [← e₁ φ hφ, ← e₂ φ hφ, e]
  -- exhaustion
  have hAun : ⋃ m, A ∩ S m = A := by
    rw [← inter_iUnion, hSun]
    exact inter_eq_left.2 (hA0.trans (prod_mono Ioi_subset_Ici_self Subset.rfl))
  have hAm : Monotone fun m => A ∩ S m := fun m n hmn => inter_subset_inter_right _ (hSmono hmn)
  have hsup : ∀ (f : ℝ × Fld quantumStrip → ℝ≥0∞) x,
      A.indicator f x = ⨆ m, (A ∩ S m).indicator f x := by
    intro f x
    have := indicator_iUnion_apply (M := ℝ≥0∞) rfl (fun m => A ∩ S m) f x
    rwa [hAun] at this
  have hmeas : ∀ (m : ℕ), Measurable fun D : BeadSequence => ∑' n,
      (A ∩ S m).indicator (fun x => φ (x, othersConfig x.1 D)) (beadPoint D n) := by
    intro m
    refine Measurable.tsum fun n => ?_
    have ht : Measurable fun D : BeadSequence => (D n).1 := (measurable_beadPoint n).fst
    exact (hφ.comp ((measurable_beadPoint n).prodMk (measurable_others measurable_id ht))).indicator
      (measurable_beadPoint n (hA.inter (hSm m)))
  have hL : ∫⁻ D, ∑' n, A.indicator (fun x => φ (x, othersConfig x.1 D)) (beadPoint D n) ∂P
      = ⨆ m, ∫⁻ D, ∑' n,
        (A ∩ S m).indicator (fun x => φ (x, othersConfig x.1 D)) (beadPoint D n) ∂P := by
    rw [← lintegral_iSup hmeas fun m n hmn D => ENNReal.tsum_le_tsum fun k =>
      indicator_le_indicator_of_subset (hAm hmn) (fun _ => zero_le) _]
    refine lintegral_congr fun D => ?_
    have h1 := lintegral_iSup (μ := Measure.count) (f := fun m n =>
        (A ∩ S m).indicator (fun x => φ (x, othersConfig x.1 D)) (beadPoint D n))
      (fun _ => measurable_of_countable _)
      (fun m n hmn k => indicator_le_indicator_of_subset (hAm hmn) (fun _ => zero_le) _)
    simp only [lintegral_count] at h1
    rw [← h1]
    exact tsum_congr fun n => hsup _ _
  have hR : ∫⁻ x in A, ∫⁻ D, φ (x, othersConfig x.1 D) ∂P ∂I =
      ⨆ m, ∫⁻ x in A ∩ S m, ∫⁻ D, φ (x, othersConfig x.1 D) ∂P ∂I := by
    have hg : Measurable fun x : ℝ × Fld quantumStrip =>
        ∫⁻ D, φ (x, othersConfig x.1 D) ∂P := by
      have : Measurable fun p : (ℝ × Fld quantumStrip) × BeadSequence =>
          φ (p.1, othersConfig p.1.1 p.2) :=
        hφ.comp (measurable_fst.prodMk (measurable_others measurable_snd measurable_fst.fst))
      exact this.lintegral_prod_right'
    rw [← lintegral_indicator hA]
    have h1 : ∀ m, ∫⁻ x in A ∩ S m, ∫⁻ D, φ (x, othersConfig x.1 D) ∂P ∂I =
        ∫⁻ x, (A ∩ S m).indicator (fun x => ∫⁻ D, φ (x, othersConfig x.1 D) ∂P) x ∂I :=
      fun m => (lintegral_indicator (hA.inter (hSm m)) _).symm
    simp_rw [h1]
    rw [← lintegral_iSup (fun m => hg.indicator (hA.inter (hSm m)))
      fun m n hmn x => indicator_le_indicator_of_subset (hAm hmn) (fun _ => zero_le) _]
    exact lintegral_congr fun x => hsup _ _
  rw [hL, hR]
  exact iSup_congr fun m => piece_eq m _ (hA.inter (hSm m)) inter_subset_right

end IGBlueprint.N765
