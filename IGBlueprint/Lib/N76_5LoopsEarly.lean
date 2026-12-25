import IGBlueprint.Lib.N76_5LoopsBridge

/-! Under the wedge, overlapping beads occur at arbitrarily early times: one large bead after
little length gives a lower bound that does not depend on the time, and a zero-one law does the
rest. The only input on the disk law is the scaling of its shore lengths. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4 IGBlueprint.Lib.N76_4Poisson

def lmax (γ : ℝ) (k : Fld quantumStrip) : ℝ≥0∞ :=
  max (fieldLength γ .left k) (fieldLength γ .right k)

def lmin (γ : ℝ) (k : Fld quantumStrip) : ℝ≥0∞ :=
  min (fieldLength γ .left k) (fieldLength γ .right k)

theorem measurable_lmax (γ : ℝ) : Measurable (lmax γ) :=
  (measurable_fieldLength γ .left).max (measurable_fieldLength γ .right)

theorem measurable_lmin (γ : ℝ) : Measurable (lmin γ) :=
  (measurable_fieldLength γ .left).min (measurable_fieldLength γ .right)

/-- The shore lengths of a bead disk scale with exponent `α`. -/
structure DiskLengths (γ α : ℝ) (N : Measure (Fld quantumStrip)) : Prop where
  sigma : SigmaFinite N
  big : ∀ a > (0:ℝ), N {k | ENNReal.ofReal a < lmin γ k} =
    ENNReal.ofReal (a ^ (-α)) * N {k | 1 < lmin γ k}
  max : ∀ a > (0:ℝ), N {k | ENNReal.ofReal a < lmax γ k} =
    ENNReal.ofReal (a ^ (-α)) * N {k | 1 < lmax γ k}
  max_lt_top : N {k | 1 < lmax γ k} < ⊤
  min_pos : 0 < N {k | 1 < lmin γ k}

def WedgeDiskLengths : Prop :=
  ∀ (γ W : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
  ∀ (P : Measure BeadSequence) (N : Measure (Fld quantumStrip)), quantumWedge γ W P →
    diskHeightLaw γ W N → PoissonCounts P beadMeasure ((volume.restrict (Ioi (0:ℝ))).prod N) →
    ∃ α ∈ Ioo (0:ℝ) 1, DiskLengths γ α N

theorem lintegral_countLaw {r : ℝ≥0∞} (hr : r ≠ ⊤) : ∫⁻ x, x ∂countLaw r = r := by
  unfold countLaw
  rw [lintegral_map measurable_id' (measurable_of_countable _), lintegral_countable']
  set q := r.toNNReal with hq
  have h1 : ∀ n : ℕ, ((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure q {n+1} =
      r * poissonMeasure q {n} := by
    intro n
    have hr' : r = ENNReal.ofReal (q:ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal, hq, ENNReal.coe_toNNReal hr]
    rw [poissonMeasure_singleton, poissonMeasure_singleton, hr', ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul q.coe_nonneg]
    congr 1
    have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have : (n:ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have hone : ∑' n : ℕ, poissonMeasure q {n} = 1 := by
    have := lintegral_countable' (μ := poissonMeasure q) (fun _ => (1:ℝ≥0∞))
    simpa using this.symm
  rw [tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_add,
    tsum_congr h1, ENNReal.tsum_mul_left, hone, mul_one]

theorem countLaw_zero (r : ℝ≥0∞) : countLaw r {0} = ENNReal.ofReal (Real.exp (-r.toReal)) := by
  unfold countLaw
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
    ext n
    simp
  rw [this, poissonMeasure_singleton]
  simp [ENNReal.coe_toNNReal_eq_toReal]

section
variable {P : Measure BeadSequence} [IsProbabilityMeasure P] {ν : Measure (ℝ × Fld quantumStrip)}
  [SigmaFinite ν]

theorem counts_one (h : PoissonCounts P beadMeasure ν) {A : Set (ℝ × Fld quantumStrip)}
    (hA : MeasurableSet A) (hfin : ν A < ⊤) :
    P.map (fun D => beadMeasure D A) = countLaw (ν A) := by
  have h1 := h (Fin 1) (fun _ => A) (fun _ => hA) (fun i k hik => (hik (Subsingleton.elim i k)).elim)
    (fun _ => hfin)
  have hm : Measurable fun D (_ : Fin 1) => beadMeasure D A :=
    measurable_pi_iff.2 fun _ => (Measure.measurable_coe hA).comp measurable_beadMeasure
  have h2 := congrArg (Measure.map (Function.eval (0 : Fin 1))) h1
  rw [Measure.map_map (measurable_pi_apply _) hm, Measure.pi_map_eval] at h2
  have e : (Function.eval (0:Fin 1)) ∘ (fun D (_ : Fin 1) => beadMeasure D A)
      = fun D => beadMeasure D A := rfl
  rw [e] at h2
  simpa using h2

theorem bind_beadMeasure (h : PoissonCounts P beadMeasure ν) : P.bind beadMeasure = ν := by
  have hfin : ∀ A, MeasurableSet A → ν A < ⊤ → ∫⁻ D, beadMeasure D A ∂P = ν A := by
    intro A hA hf
    have e := counts_one h hA hf
    have := lintegral_map (μ := P) (f := fun x : ℝ≥0∞ => x)
      (g := fun D => beadMeasure D A) measurable_id'
      ((Measure.measurable_coe hA).comp measurable_beadMeasure)
    rw [e, lintegral_countLaw hf.ne] at this
    exact this.symm
  refine Measure.ext fun A hA => ?_
  rw [Measure.bind_apply hA measurable_beadMeasure.aemeasurable]
  have hmono : Monotone fun i => A ∩ spanningSets ν i := fun i j hij =>
    inter_subset_inter_right _ (monotone_spanningSets ν hij)
  have hU : ⋃ i, A ∩ spanningSets ν i = A := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have h1 : ∀ D, beadMeasure D A = ⨆ i, beadMeasure D (A ∩ spanningSets ν i) := fun D => by
    rw [← hmono.measure_iUnion, hU]
  simp_rw [h1]
  rw [lintegral_iSup (f := fun i D => beadMeasure D (A ∩ spanningSets ν i))
    (fun i => (Measure.measurable_coe (hA.inter (measurableSet_spanningSets ν i))).comp
      measurable_beadMeasure) (fun i j hij D => measure_mono (hmono hij))]
  conv_rhs => rw [← hU, hmono.measure_iUnion]
  exact iSup_congr fun i => hfin _ (hA.inter (measurableSet_spanningSets ν i))
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν i))

theorem campbell (h : PoissonCounts P beadMeasure ν) {f : ℝ × Fld quantumStrip → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ D, ∫⁻ x, f x ∂beadMeasure D ∂P = ∫⁻ x, f x ∂ν := by
  rw [← Measure.lintegral_bind measurable_beadMeasure.aemeasurable hf.aemeasurable,
    bind_beadMeasure h]

end

theorem lintegral_beadMeasure (D : BeadSequence) {f : ℝ × Fld quantumStrip → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂beadMeasure D = ∑' n, f ((D n).1, (D n).2.field) := by
  unfold beadMeasure
  rw [lintegral_sum_measure]
  exact tsum_congr fun n => lintegral_dirac' _ hf

theorem small_integral {γ α : ℝ} {N : Measure (Fld quantumStrip)} (hD : DiskLengths γ α N)
    (hα : α ∈ Ioo (0:ℝ) 1) {a : ℝ} (ha : 0 < a) :
    ∫⁻ k, (if lmax γ k ≤ ENNReal.ofReal a then lmax γ k else 0) ∂N ≤
      ENNReal.ofReal ((N {k | 1 < lmax γ k}).toReal * a ^ (1-α) / (1-α)) := by
  set c := (N {k | 1 < lmax γ k}).toReal with hc
  set g : Fld quantumStrip → ℝ :=
    fun k => if lmax γ k ≤ ENNReal.ofReal a then (lmax γ k).toReal else 0 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_le (measurable_lmax γ) measurable_const)
      (measurable_lmax γ).ennreal_toReal measurable_const
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg]
    split_ifs
    exacts [ENNReal.toReal_nonneg, le_rfl]
  have e : ∀ k, (if lmax γ k ≤ ENNReal.ofReal a then lmax γ k else 0) = ENNReal.ofReal (g k) := by
    intro k
    simp only [hg]
    split_ifs with h
    · rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)]
    · simp
  simp_rw [e]
  rw [lintegral_eq_lintegral_meas_lt N (Eventually.of_forall hg0) hgm.aemeasurable]
  have hb : ∀ u ∈ Ioi (0:ℝ), N {k | u < g k} ≤
      (Ioc 0 a).indicator (fun u => ENNReal.ofReal (c * u ^ (-α))) u := by
    intro u hu
    by_cases hua : u ≤ a
    · rw [indicator_of_mem (show u ∈ Ioc 0 a from ⟨hu, hua⟩)]
      have hsub : {k | u < g k} ⊆ {k | ENNReal.ofReal u < lmax γ k} := by
        intro k hk
        simp only [hg, mem_setOf_eq] at hk ⊢
        split_ifs at hk with h
        · exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hu)
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).2 hk
        · exact absurd hk (not_lt.2 (le_of_lt hu))
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [hD.max u hu, mul_comm c, ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hu) _), hc,
        ENNReal.ofReal_toReal hD.max_lt_top.ne]
    · have : {k | u < g k} = ∅ := by
        refine eq_empty_of_forall_notMem fun k hk => ?_
        simp only [hg, mem_setOf_eq] at hk
        split_ifs at hk with h
        · have := ENNReal.toReal_le_of_le_ofReal ha.le h
          linarith [not_le.1 hua]
        · exact absurd hk (not_lt.2 (le_of_lt hu))
      rw [this, measure_empty]
      exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioi hb).trans ?_
  rw [setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioi_self : Ioc (0:ℝ) a ⊆ Ioi 0)]
  have h1 : (-1:ℝ) < -α := by linarith [hα.2]
  have hint : IntegrableOn (fun u : ℝ => c * u ^ (-α)) (Ioc 0 a) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) h1).const_mul c
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 this
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · refine le_of_eq (congrArg _ ?_)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl h1),
      Real.zero_rpow (by linarith [hα.2]), show -α + 1 = 1 - α by ring]
    ring
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hu.1.le _)

/-- The zero-one law at time `0`. -/
theorem germ_zero_one {P : Measure BeadSequence} [IsProbabilityMeasure P]
    {ν : Measure (ℝ × Fld quantumStrip)} [SigmaFinite ν] (h : PoissonCounts P beadMeasure ν)
    {τ : ℕ → ℝ} (hτ : Antitone τ) (hτ0 : ∀ j, 0 < τ j) (hτlim : Tendsto τ atTop (𝓝 0))
    {G : Set BeadSequence} (hG : ∀ j, ∃ H : Set (Measure (ℝ × Fld quantumStrip)),
      MeasurableSet H ∧
      G =ᵐ[P] (fun D => (beadMeasure D).restrict (Ioo 0 (τ j) ×ˢ univ)) ⁻¹' H) :
    P G = 0 ∨ P G = 1 := by
  set S : ℕ → Set (ℝ × Fld quantumStrip) := fun j => Ioo 0 (τ j) ×ˢ univ with hS
  set T : ℕ → Set (ℝ × Fld quantumStrip) := fun j => Ici (τ j) ×ˢ univ with hT
  have hSm : ∀ j, MeasurableSet (S j) := fun j => measurableSet_Ioo.prod MeasurableSet.univ
  have hTm : ∀ j, MeasurableSet (T j) := fun j => measurableSet_Ici.prod MeasurableSet.univ
  have hres : ∀ {A : Set (ℝ × Fld quantumStrip)}, MeasurableSet A →
      Measurable fun D => (beadMeasure D).restrict A := fun hA =>
    (IGBlueprint.Lib.N76_4Poisson.measurable_restrict hA).comp measurable_beadMeasure
  set m : ℕ → MeasurableSpace BeadSequence := fun j =>
    MeasurableSpace.comap (fun D => (beadMeasure D).restrict (T j)) inferInstance with hm
  have hmle : ∀ j, m j ≤ (inferInstance : MeasurableSpace BeadSequence) := fun j =>
    (hres (hTm j)).comap_le
  have hmono : Monotone m := by
    intro i j hij
    have hsub : T i ⊆ T j := prod_mono (Ici_subset_Ici.2 (hτ hij)) Subset.rfl
    have e : (fun D => (beadMeasure D).restrict (T i)) =
        (fun μ : Measure (ℝ × Fld quantumStrip) => μ.restrict (T i)) ∘
          fun D => (beadMeasure D).restrict (T j) := by
      funext D
      simp only [Function.comp_apply]
      rw [Measure.restrict_restrict (hTm i), inter_eq_left.2 hsub]
    simp only [hm]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (IGBlueprint.Lib.N76_4Poisson.measurable_restrict (hTm i)).comap_le
  obtain ⟨H0, hH0, hG0⟩ := hG 0
  set G0 := (fun D => (beadMeasure D).restrict (S 0)) ⁻¹' H0 with hG0def
  have hG0m : MeasurableSet G0 := hres (hSm 0) hH0
  have hinf : MeasurableSet[⨆ j, m j] G0 := by
    have : Measurable[⨆ j, m j] fun D => (beadMeasure D).restrict (S 0) := by
      refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ j, m j) _ fun A hA => ?_
      have hAS := hA.inter (hSm 0)
      have hmonoA : Monotone fun j => A ∩ S 0 ∩ T j := fun i j hij =>
        inter_subset_inter_right _ (prod_mono (Ici_subset_Ici.2 (hτ hij)) Subset.rfl)
      have hU : ⋃ j, A ∩ S 0 ∩ T j = A ∩ S 0 := by
        rw [← inter_iUnion]
        refine inter_eq_left.2 fun x hx => mem_iUnion.2 ?_
        obtain ⟨j, hj⟩ := (hτlim.eventually (gt_mem_nhds hx.2.1.1)).exists
        exact ⟨j, hj.le, mem_univ _⟩
      have e : (fun D => (beadMeasure D).restrict (S 0) A) =
          fun D => ⨆ j, (beadMeasure D).restrict (T j) (A ∩ S 0) := by
        funext D
        rw [Measure.restrict_apply hA, ← congrArg (beadMeasure D) hU, hmonoA.measure_iUnion]
        exact iSup_congr fun j => (Measure.restrict_apply hAS).symm
      rw [e]
      letI : MeasurableSpace BeadSequence := ⨆ j, m j
      refine Measurable.iSup fun j => ?_
      exact ((Measure.measurable_coe hAS).comp (comap_measurable _)).mono (le_iSup m j) le_rfl
    exact this hH0
  have hkey : ∀ j V, MeasurableSet[m j] V → P (G0 ∩ V) = P G0 * P V := by
    intro j V hV
    obtain ⟨H, hH, hGj⟩ := hG j
    obtain ⟨V', hV', rfl⟩ := hV
    have hd : Disjoint (S j) (T j) :=
      disjoint_left.2 fun x h1 h2 => h1.1.2.not_ge h2.1
    have hsp := split measurable_beadMeasure h (hSm j) (hTm j) hd
    have hind : IndepFun (fun D => (beadMeasure D).restrict (S j))
        (fun D => (beadMeasure D).restrict (T j)) P :=
      (indepFun_iff_map_prod_eq_prod_map_map (hres (hSm j)).aemeasurable
        (hres (hTm j)).aemeasurable).2 hsp
    have e : G0 =ᵐ[P] (fun D => (beadMeasure D).restrict (S j)) ⁻¹' H := hG0.symm.trans hGj
    rw [measure_congr (e.inter (ae_eq_refl _)), measure_congr e]
    exact hind.measure_inter_preimage_eq_mul H V' hH hV'
  have hle : (⨆ j, m j) ≤ (inferInstance : MeasurableSpace BeadSequence) := iSup_le hmle
  set C : Set (Set BeadSequence) := {V | ∃ j, MeasurableSet[m j] V} with hC
  have hgen : (⨆ j, m j) = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun j V hV => MeasurableSpace.measurableSet_generateFrom ⟨j, hV⟩)
      (MeasurableSpace.generateFrom_le fun V ⟨j, hV⟩ => (le_iSup m j) V hV)
  have hpi : IsPiSystem C := by
    rintro U ⟨i, hU⟩ V ⟨j, hV⟩ -
    exact ⟨max i j, MeasurableSet.inter (hmono (le_max_left i j) U hU)
      (hmono (le_max_right i j) V hV)⟩
  have hfinal : (P.restrict G0) G0 = (P G0 • P) G0 := by
    refine ext_on_measurableSpace_of_generate_finite (inferInstance) C (fun V hV => ?_) hle hgen
      hpi (by simp) hinf
    obtain ⟨j, hV⟩ := hV
    rw [Measure.restrict_apply (hmle j V hV), inter_comm, hkey j V hV, Measure.smul_apply,
      smul_eq_mul]
  rw [Measure.restrict_apply hG0m, inter_self, Measure.smul_apply, smul_eq_mul] at hfinal
  rw [measure_congr hG0]
  change P G0 = 0 ∨ P G0 = 1
  by_cases h0 : P G0 = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    exact ((ENNReal.mul_right_inj h0 (measure_ne_top _ _)).1 (by rw [mul_one]; exact hfinal)).symm

theorem wedgeEarlyOverlaps_of (hN : WedgeDiskLengths) : WedgeEarlyOverlaps := by
  intro γ W hγ hW P hP
  have := hP.1
  obtain ⟨N, hNlaw, hpois⟩ := poisson_of_wedge γ W P hP
  obtain ⟨α, hα, hD⟩ := hN γ W hγ hW P N hP hNlaw hpois
  have := hD.sigma
  have hinj := hP.2.choose_spec.2.1
  set ν := (volume.restrict (Ioi (0:ℝ))).prod N with hν
  set c0 := (N {k | 1 < lmin γ k}).toReal with hc0
  set c1 := (N {k | 1 < lmax γ k}).toReal with hc1
  have hmin_top : N {k | 1 < lmin γ k} < ⊤ :=
    (measure_mono fun k (hk : 1 < lmin γ k) => hk.trans_le min_le_max).trans_lt hD.max_lt_top
  have hc0pos : 0 < c0 := ENNReal.toReal_pos hD.min_pos.ne' hmin_top.ne
  have hc1n : 0 ≤ c1 := ENNReal.toReal_nonneg
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hνI : ∀ (t : ℝ) (A : Set (Fld quantumStrip)),
      ν (Ioo 0 t ×ˢ A) = ENNReal.ofReal t * N A := by
    intro t A
    rw [hν, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioi_self), Real.volume_Ioo, sub_zero]
  -- no bead of infinite length
  have htop : N {k | lmax γ k = ⊤} = 0 := by
    have h1 : ∀ n : ℕ, N {k | lmax γ k = ⊤} ≤
        ENNReal.ofReal (((n:ℝ)+1) ^ (-α)) * N {k | 1 < lmax γ k} := by
      intro n
      rw [← hD.max _ (by positivity)]
      refine measure_mono fun k (hk : lmax γ k = ⊤) => ?_
      show ENNReal.ofReal ((n:ℝ)+1) < lmax γ k
      rw [hk]
      exact ENNReal.ofReal_lt_top
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (((n:ℝ)+1) ^ (-α)) *
        N {k | 1 < lmax γ k}) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => ((n:ℝ)+1) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα.1).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h4 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h3)
        (Or.inr hD.max_lt_top.ne)
      simpa using h4
    exact le_antisymm (ge_of_tendsto' h2 h1) zero_le
  have hfinlen : ∀ᵐ D ∂P, ∀ n, lmax γ (D n).2.field ≠ ⊤ := by
    have hm : MeasurableSet ((univ : Set ℝ) ×ˢ {k | lmax γ k = ⊤}) :=
      MeasurableSet.univ.prod (measurable_lmax γ (measurableSet_singleton _))
    have h0 : ν ((univ : Set ℝ) ×ˢ {k | lmax γ k = ⊤}) = 0 := by
      rw [hν, Measure.prod_prod, htop, mul_zero]
    have h1 : ∫⁻ D, beadMeasure D (univ ×ˢ {k | lmax γ k = ⊤}) ∂P = 0 := by
      rw [← Measure.bind_apply hm measurable_beadMeasure.aemeasurable, bind_beadMeasure hpois]
      exact h0
    rw [lintegral_eq_zero_iff
      (show Measurable fun D => beadMeasure D (univ ×ˢ {k | lmax γ k = ⊤}) from
        (Measure.measurable_coe hm).comp measurable_beadMeasure)] at h1
    filter_upwards [h1] with D hD0 n hn
    have h2 : Measure.dirac ((D n).1, (D n).2.field) (univ ×ˢ {k | lmax γ k = ⊤}) ≤
        beadMeasure D (univ ×ˢ {k | lmax γ k = ⊤}) := by
      unfold beadMeasure
      exact Measure.le_iff'.1 (Measure.le_sum (fun m => Measure.dirac ((D m).1, (D m).2.field)) n) _
    rw [hD0, Measure.dirac_apply' _ hm, indicator_of_mem (show ((D n).1, (D n).2.field) ∈
      univ ×ˢ {k | lmax γ k = ⊤} from ⟨mem_univ _, hn⟩)] at h2
    exact one_ne_zero (le_antisymm h2 zero_le)
  -- the small beads before time `t`
  set f : ℝ → ℝ → ℝ × Fld quantumStrip → ℝ≥0∞ := fun t a x =>
    if x.1 ∈ Ioo 0 t ∧ lmax γ x.2 ≤ ENNReal.ofReal a then lmax γ x.2 else 0 with hf
  have hfm : ∀ t a, Measurable (f t a) := fun t a =>
    Measurable.ite ((measurable_fst measurableSet_Ioo).inter
      (measurableSet_le ((measurable_lmax γ).comp measurable_snd) measurable_const))
      ((measurable_lmax γ).comp measurable_snd) measurable_const
  have hEf : ∀ t a : ℝ, 0 < a → ∫⁻ D, ∫⁻ x, f t a x ∂beadMeasure D ∂P ≤
      ENNReal.ofReal t * ENNReal.ofReal (c1 * a ^ (1-α) / (1-α)) := by
    intro t a ha
    rw [campbell hpois (hfm t a), hν, lintegral_prod _ (hfm t a).aemeasurable]
    set I := ∫⁻ k, (if lmax γ k ≤ ENNReal.ofReal a then lmax γ k else 0) ∂N with hI
    have e : ∀ s : ℝ, ∫⁻ k, f t a (s, k) ∂N = (Ioo 0 t).indicator (fun _ => I) s := by
      intro s
      by_cases hs : s ∈ Ioo 0 t
      · rw [indicator_of_mem hs]
        refine lintegral_congr fun k => ?_
        simp only [hf, hs, true_and]
      · rw [indicator_of_notMem hs]
        simp only [hf, hs, false_and, if_false, lintegral_zero]
    simp_rw [e]
    rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioi_self), Real.volume_Ioo, sub_zero, mul_comm]
    gcongr
    exact small_integral hD hα ha
  -- the choice of the constant
  set Q := 2 * c1 * 3 ^ α * (1 + c0) * Real.exp c1 / ((1-α) * c0) with hQ
  obtain ⟨K, hKQ, hK1⟩ : ∃ K : ℝ, Q < K ^ (1-α) ∧ 1 ≤ K :=
    (((tendsto_rpow_atTop h1α).eventually (eventually_gt_atTop Q)).and
      (eventually_ge_atTop 1)).exists
  have hK0 : 0 < K := one_pos.trans_le hK1
  set β := (3*K) ^ (-α) * c0 with hβ
  set p := (1 - Real.exp (-β)) * Real.exp (-c1) - 2 * c1 / ((1-α) * K) with hp
  have hβ0 : 0 < β := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hc0pos
  have hβc : β ≤ c0 := by
    refine mul_le_of_le_one_left hc0pos.le ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hα.1])
  have hp0 : 0 < p := by
    have h1 : β / (1+c0) ≤ 1 - Real.exp (-β) := by
      have h2 : Real.exp (-β) ≤ 1 / (1+β) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp β])
      have h3 : β / (1+c0) ≤ β / (1+β) :=
        div_le_div_of_nonneg_left hβ0.le (by linarith) (by linarith)
      have h4 : β / (1+β) = 1 - 1/(1+β) := by
        have : (1:ℝ) + β ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have h5 : 2 * c1 / ((1-α) * K) < β / (1+c0) * Real.exp (-c1) := by
      have hsplit : K ^ (1-α) * K ^ α = K := by
        rw [← Real.rpow_add hK0]
        simp
      have hKα : 0 < K ^ α := Real.rpow_pos_of_pos hK0 _
      have h3α : (0:ℝ) < 3 ^ α := Real.rpow_pos_of_pos (by norm_num) _
      have eβ : β = c0 / (3 ^ α * K ^ α) := by
        rw [hβ, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hK0.le,
          inv_mul_eq_div]
      rw [hQ, div_lt_iff₀ (mul_pos h1α hc0pos)] at hKQ
      rw [eβ, Real.exp_neg, div_lt_iff₀ (mul_pos h1α hK0)]
      have he := Real.exp_pos c1
      have h6 : c0 / (3 ^ α * K ^ α) / (1+c0) * (Real.exp c1)⁻¹ * ((1-α) * K) =
          K ^ (1-α) * ((1-α) * c0) / (3 ^ α * (1+c0) * Real.exp c1) := by
        have : (1:ℝ) + c0 ≠ 0 := by positivity
        field_simp
        linear_combination (-1) * hsplit
      rw [h6, lt_div_iff₀ (by positivity)]
      calc 2 * c1 * (3 ^ α * (1+c0) * Real.exp c1) = 2 * c1 * 3 ^ α * (1+c0) * Real.exp c1 := by
            ring
        _ < _ := hKQ
    have h7 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c1)).le
    rw [hp]
    linarith
  -- the lower bound at time `t`
  have hstep : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal p ≤ P {D | ∃ n, (D n).1 ∈ Ioo 0 t ∧ Straddles γ D n} := by
    intro t ht
    set a := t ^ (1/α) with hadef
    have ha : 0 < a := Real.rpow_pos_of_pos ht _
    have haα : a ^ α = t := by
      rw [hadef, ← Real.rpow_mul ht.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
    have h3K : 0 < 3 * K * a := by positivity
    set B : Set (ℝ × Fld quantumStrip) :=
      Ioo 0 t ×ˢ {k | ENNReal.ofReal (3*K*a) < lmin γ k} with hB
    set H : Set (ℝ × Fld quantumStrip) := Ioo 0 t ×ˢ
      {k | ENNReal.ofReal a < lmax γ k ∧ ¬ ENNReal.ofReal (3*K*a) < lmin γ k} with hH
    have hBm : MeasurableSet B := measurableSet_Ioo.prod
      (measurableSet_lt measurable_const (measurable_lmin γ))
    have hHm : MeasurableSet H := measurableSet_Ioo.prod
      ((measurableSet_lt measurable_const (measurable_lmax γ)).inter
        (measurableSet_lt measurable_const (measurable_lmin γ)).compl)
    have hνB : ν B = ENNReal.ofReal β := by
      have e : t * (3*K*a) ^ (-α) = (3*K) ^ (-α) := by
        rw [Real.mul_rpow (by positivity) ha.le, Real.rpow_neg ha.le α, haα, mul_left_comm,
          mul_inv_cancel₀ ht.ne', mul_one]
      rw [hB, hνI, hD.big _ h3K, ← ENNReal.ofReal_toReal hmin_top.ne, ← hc0,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h3K.le _), ← ENNReal.ofReal_mul ht.le, hβ, ← e]
      congr 1
      ring
    have hνH : ν H ≤ ENNReal.ofReal c1 := by
      refine (measure_mono (t := Ioo 0 t ×ˢ {k | ENNReal.ofReal a < lmax γ k})
        (prod_mono Subset.rfl fun k hk => hk.1)).trans (le_of_eq ?_)
      have e : t * a ^ (-α) = 1 := by
        rw [Real.rpow_neg ha.le, haα, mul_inv_cancel₀ ht.ne']
      rw [hνI, hD.max _ ha, ← ENNReal.ofReal_toReal hD.max_lt_top.ne, ← hc1,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← ENNReal.ofReal_mul ht.le,
        ← mul_assoc, e, one_mul]
    have hBfin : ν B < ⊤ := by rw [hνB]; exact ENNReal.ofReal_lt_top
    have hHfin : ν H < ⊤ := hνH.trans_lt ENNReal.ofReal_lt_top
    have hBH : Disjoint B H := disjoint_left.2 fun x h1 h2 => h2.2.2 h1.2
    set E1 : Set BeadSequence := {D | beadMeasure D B ≠ 0 ∧ beadMeasure D H = 0} with hE1
    set E2 : Set BeadSequence := {D | ENNReal.ofReal (K*a) ≤ ∫⁻ x, f t a x ∂beadMeasure D}
      with hE2
    have hP1 : ENNReal.ofReal ((1 - Real.exp (-β)) * Real.exp (-c1)) ≤ P E1 := by
      have hpair : Pairwise fun i k : Fin 2 => Disjoint (![B, H] i) (![B, H] k) := by
        intro i k hik
        fin_cases i <;> fin_cases k
        exacts [(hik rfl).elim, hBH, hBH.symm, (hik rfl).elim]
      have h2 := hpois (Fin 2) ![B, H] (fun i => by fin_cases i; exacts [hBm, hHm]) hpair
        (fun i => by fin_cases i; exacts [hBfin, hHfin])
      have hm : Measurable fun D (i : Fin 2) => beadMeasure D (![B, H] i) :=
        measurable_pi_iff.2 fun i => (Measure.measurable_coe
          (show MeasurableSet (![B, H] i) by fin_cases i; exacts [hBm, hHm])).comp
          measurable_beadMeasure
      have h3 := congrArg (fun μ => μ (univ.pi ![({0} : Set ℝ≥0∞)ᶜ, {0}])) h2
      rw [Measure.map_apply hm (MeasurableSet.univ_pi fun i => by
        fin_cases i; exacts [(measurableSet_singleton _).compl, measurableSet_singleton _]),
        Measure.pi_pi, Fin.prod_univ_two] at h3
      have e : (fun D (i : Fin 2) => beadMeasure D (![B, H] i)) ⁻¹'
          univ.pi ![({0} : Set ℝ≥0∞)ᶜ, {0}] = E1 := by
        ext D
        simp [hE1, Set.mem_pi, Fin.forall_fin_two]
      rw [e] at h3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3
      rw [h3, prob_compl_eq_one_sub (measurableSet_singleton _), countLaw_zero, countLaw_zero,
        hνB, ENNReal.toReal_ofReal hβ0.le]
      have h4 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_sub _ (Real.exp_pos _).le,
        ENNReal.ofReal_one]
      gcongr
      have := ENNReal.toReal_le_of_le_ofReal hc1n hνH
      linarith
    have hP2 : P E2 ≤ ENNReal.ofReal (2 * c1 / ((1-α) * K)) := by
      have hm : Measurable fun D => ∫⁻ x, f t a x ∂beadMeasure D :=
        (Measure.measurable_lintegral (hfm t a)).comp measurable_beadMeasure
      have h1 := meas_ge_le_lintegral_div (μ := P) hm.aemeasurable
        (ε := ENNReal.ofReal (K*a))
        (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      refine h1.trans ?_
      refine (ENNReal.div_le_div_right (hEf t a ha) _).trans ?_
      have e : t * (c1 * a ^ (1-α) / (1-α)) / (K*a) = c1 / ((1-α) * K) := by
        have e1 : t * a ^ (1-α) = a := by
          rw [← haα, ← Real.rpow_add ha]
          simp
        have : (1:ℝ) - α ≠ 0 := h1α.ne'
        field_simp
        linear_combination c1 * e1
      rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_div_of_pos (by positivity), e]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ c1 / ((1-α) * K) := div_nonneg hc1n (mul_pos h1α hK0).le
      rw [mul_div_assoc]
      linarith
    have hsub : ∀ᵐ D ∂P, D ∈ E1 \ E2 → ∃ n, (D n).1 ∈ Ioo 0 t ∧ Straddles γ D n := by
      have hBf : ∀ᵐ D ∂P, beadMeasure D B < ⊤ := by
        refine ae_lt_top ((Measure.measurable_coe hBm).comp measurable_beadMeasure) ?_
        rw [← Measure.bind_apply hBm measurable_beadMeasure.aemeasurable, bind_beadMeasure hpois]
        exact hBfin.ne
      filter_upwards [hBf, hfinlen, hinj] with D hBD hlen hin hDE
      obtain ⟨⟨hB0, hH0⟩, hsmall⟩ := hDE
      replace hsmall : ∫⁻ x, f t a x ∂beadMeasure D < ENNReal.ofReal (K*a) := not_le.1 hsmall
      set F : Set ℕ := {n | ((D n).1, (D n).2.field) ∈ B} with hF
      have hcount : beadMeasure D B = F.encard := by
        rw [beadMeasure_apply D hBm, ← Measure.count_apply (MeasurableSet.of_discrete),
          ← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count]
        rfl
      have hFfin : F.Finite := by
        rw [← Set.encard_ne_top_iff]
        intro h
        rw [hcount, h] at hBD
        exact lt_irrefl _ hBD
      have hFne : F.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h
        rw [hcount, h] at hB0
        simp at hB0
      obtain ⟨n, hnF, hfirst⟩ := Set.exists_min_image F (fun n => (D n).1) hFfin hFne
      have hnB : ((D n).1, (D n).2.field) ∈ B := hnF
      have hsum : ∫⁻ x, f t a x ∂beadMeasure D = ∑' m, f t a ((D m).1, (D m).2.field) :=
        lintegral_beadMeasure D (hfm t a)
      have hbef : ∀ s, sideMass γ D s (Ioo 0 (D n).1) ≤ ENNReal.ofReal (K*a) := by
        intro s
        refine le_trans (ENNReal.tsum_le_tsum fun m => ?_) (hsum ▸ hsmall.le)
        split_ifs with hm
        · have hmt : (D m).1 ∈ Ioo 0 t := ⟨hm.1, hm.2.trans hnB.1.2⟩
          have hmB : ((D m).1, (D m).2.field) ∉ B := fun h => (hfirst m h).not_gt hm.2
          have hmH : ((D m).1, (D m).2.field) ∉ H := by
            intro h
            have h2 : Measure.dirac ((D m).1, (D m).2.field) H ≤ beadMeasure D H := by
              unfold beadMeasure
              exact Measure.le_iff'.1
                (Measure.le_sum (fun j => Measure.dirac ((D j).1, (D j).2.field)) m) _
            rw [hH0, Measure.dirac_apply' _ hHm, indicator_of_mem h] at h2
            exact one_ne_zero (le_antisymm h2 zero_le)
          have hma : lmax γ (D m).2.field ≤ ENNReal.ofReal a := by
            by_contra hc
            exact hmH ⟨hmt, not_le.1 hc, fun h => hmB ⟨hmt, h⟩⟩
          simp only [hf]
          rw [if_pos ⟨hmt, hma⟩]
          cases s
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact zero_le
      have hlen_n : ∀ s, ENNReal.ofReal (3*K*a) < fieldLength γ s (D n).2.field ∧
          fieldLength γ s (D n).2.field ≠ ⊤ := by
        intro s
        have h1 : ENNReal.ofReal (3*K*a) < lmin γ (D n).2.field := hnB.2
        have h2 := hlen n
        cases s
        · exact ⟨h1.trans_le (min_le_left _ _), ne_top_of_le_ne_top h2 (le_max_left _ _)⟩
        · exact ⟨h1.trans_le (min_le_right _ _), ne_top_of_le_ne_top h2 (le_max_right _ _)⟩
      have hupto : ∀ s, sideMass γ D s (Ioc 0 (D n).1) =
          sideMass γ D s (Ioo 0 (D n).1) + fieldLength γ s (D n).2.field := by
        intro s
        have e : Ioc 0 (D n).1 = Ioo 0 (D n).1 ∪ {(D n).1} := (Ioo_union_right hnB.1.1).symm
        rw [e, sideMass_union γ D s (disjoint_singleton_right.2 right_notMem_Ioo)]
        congr 1
        unfold sideMass
        refine (tsum_eq_single n fun m hm => ?_).trans ?_
        · have : (D m).1 ∉ ({(D n).1} : Set ℝ) := fun h => hm (hin.1 h)
          simp [this]
        · rw [if_pos (mem_singleton _)]
          rfl
      have h1 : ∀ s, before γ D s n ≤ K*a := fun s =>
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hbef s)
      have h2 : ∀ s, 3*K*a < upTo γ D s n := by
        intro s
        have hfin : sideMass γ D s (Ioc 0 (D n).1) ≠ ⊤ := by
          rw [hupto s]
          exact ENNReal.add_ne_top.2
            ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbef s), (hlen_n s).2⟩
        refine (ENNReal.ofReal_lt_iff_lt_toReal h3K.le hfin).1 ?_
        rw [hupto s]
        exact (hlen_n s).1.trans_le le_add_self
      refine ⟨n, hnB.1, ?_⟩
      unfold Straddles
      have hKa : K*a < 3*K*a := by nlinarith [mul_pos hK0 ha]
      exact (max_le (h1 _) (h1 _)).trans_lt (hKa.trans (lt_min (h2 _) (h2 _)))
    have h1 : P E1 - P E2 ≤ P (E1 \ E2) := le_measure_diff
    refine le_trans ?_ (h1.trans (measure_mono_ae hsub))
    rw [hp, ENNReal.ofReal_sub _ (div_nonneg (by positivity) (mul_pos h1α hK0).le)]
    exact tsub_le_tsub hP1 hP2
  -- the germ
  set τ : ℕ → ℝ := fun k => 1/((k:ℝ)+1) with hτ
  have hτ0 : ∀ k, 0 < τ k := fun k => by positivity
  have hτa : Antitone τ := fun i j hij => by
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    simp only [hτ]
    gcongr
  have hτlim : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set E : ℕ → Set BeadSequence :=
    fun k => {D | ∃ n, (D n).1 ∈ Ioo 0 (τ k) ∧ Straddles γ D n} with hE
  set C : ℕ → Set BeadSequence :=
    fun k => {D | Crossing γ (τ k) (bridgeConfiguration (τ k) D)} with hC
  have hfin : ∀ᵐ D ∂P, ∀ t : ℝ, t ≤ 1 → ∀ s, sideMass γ D s (Ioo 0 t) ≠ ⊤ := by
    have h1 : ∀ᵐ D ∂P, ∫⁻ x, f 1 1 x ∂beadMeasure D < ⊤ := by
      refine ae_lt_top ((Measure.measurable_lintegral (hfm 1 1)).comp measurable_beadMeasure) ?_
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (hEf 1 1 one_pos)
    set B1 : Set (ℝ × Fld quantumStrip) := Ioo 0 1 ×ˢ {k | 1 < lmax γ k} with hB1
    have hB1m : MeasurableSet B1 := measurableSet_Ioo.prod
      (measurableSet_lt measurable_const (measurable_lmax γ))
    have h2 : ∀ᵐ D ∂P, beadMeasure D B1 < ⊤ := by
      refine ae_lt_top ((Measure.measurable_coe hB1m).comp measurable_beadMeasure) ?_
      rw [← Measure.bind_apply hB1m measurable_beadMeasure.aemeasurable, bind_beadMeasure hpois,
        hB1, hνI]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.max_lt_top.ne
    filter_upwards [h1, h2, hfinlen] with D hD1 hD2 hlen t ht s
    set F : Set ℕ := {n | ((D n).1, (D n).2.field) ∈ B1} with hF
    have hcount : beadMeasure D B1 = F.encard := by
      rw [beadMeasure_apply D hB1m, ← Measure.count_apply (MeasurableSet.of_discrete),
        ← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count]
      rfl
    have hFfin : F.Finite := by
      rw [← Set.encard_ne_top_iff]
      intro h
      rw [hcount, h] at hD2
      exact lt_irrefl _ hD2
    have hle : sideMass γ D s (Ioo 0 t) ≤
        (∫⁻ x, f 1 1 x ∂beadMeasure D) + ∑ n ∈ hFfin.toFinset, lmax γ (D n).2.field := by
      have hfin_sum : ∑ n ∈ hFfin.toFinset, lmax γ (D n).2.field =
          ∑' n, if n ∈ hFfin.toFinset then lmax γ (D n).2.field else 0 := by
        rw [tsum_eq_sum (s := hFfin.toFinset) fun n hn => if_neg hn]
        exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm
      rw [lintegral_beadMeasure D (hfm 1 1), hfin_sum, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun n => ?_
      split_ifs with h1 h2 h2
      all_goals
        have hlen' : (D n).2.length γ s univ ≤ lmax γ (D n).2.field := by
          cases s
          · exact le_max_left _ _
          · exact le_max_right _ _
      · exact hlen'.trans le_add_self
      · have hn1 : (D n).1 ∈ Ioo (0:ℝ) 1 := ⟨h1.1, h1.2.trans_le ht⟩
        have : lmax γ (D n).2.field ≤ ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one]
          refine not_lt.1 fun h => h2 ?_
          exact (hFfin.mem_toFinset).2 ⟨hn1, h⟩
        refine hlen'.trans (le_trans (le_of_eq ?_) le_self_add)
        simp only [hf]
        rw [if_pos ⟨hn1, this⟩]
      · exact zero_le
      · exact zero_le
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.add_ne_top.2 ⟨hD1.ne, ENNReal.sum_ne_top.2 fun n _ => hlen n⟩
  have hτ1 : ∀ k, τ k ≤ 1 := fun k => by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hτ]
    rw [div_le_one (by positivity)]
    linarith
  have hCE : ∀ k, C k =ᵐ[P] E k := by
    intro k
    rw [eventuallyEq_set]
    filter_upwards [hfin, hinj] with D h1 h2
    constructor
    · intro h
      exact straddles_of_crossing (fun s => h1 _ (hτ1 k) s) h2.1.injOn h
    · rintro ⟨n, hn, hs⟩
      exact crossing_of_straddles hn hs
  have hEa : Antitone E := fun i j hij D ⟨n, hn, hs⟩ =>
    ⟨n, Ioo_subset_Ioo_right (hτa hij) hn, hs⟩
  have hCm : ∀ k, MeasurableSet (C k) := fun k =>
    config_measurable (τ k) (measurableSet_crossing γ (τ k))
  have hEn : ∀ k, NullMeasurableSet (E k) P := fun k =>
    (hCm k).nullMeasurableSet.congr (hCE k)
  have hpos : ENNReal.ofReal p ≤ P (⋂ k, E k) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P) hEn hEa ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto' h1 fun k => hstep _ (hτ0 k)
  have h01 : P (⋂ k, E k) = 0 ∨ P (⋂ k, E k) = 1 := by
    refine germ_zero_one hpois hτa hτ0 hτlim fun j => ?_
    set S := Ioo (0:ℝ) (τ j) ×ˢ (univ : Set (Fld quantumStrip)) with hS
    refine ⟨⋂ k, {μ | Crossing γ (τ (k+j)) (μ.restrict (Ioo 0 (τ (k+j)) ×ˢ univ))},
      MeasurableSet.iInter fun k => IGBlueprint.Lib.N76_4Poisson.measurable_restrict
        (measurableSet_Ioo.prod MeasurableSet.univ) (measurableSet_crossing γ _), ?_⟩
    have e1 : (⋂ k, E k) = ⋂ k, E (k+j) := (hEa.iInter_nat_add j).symm
    have e2 : (fun D => (beadMeasure D).restrict S) ⁻¹'
        (⋂ k, {μ | Crossing γ (τ (k+j)) (μ.restrict (Ioo 0 (τ (k+j)) ×ˢ univ))}) =
        ⋂ k, C (k+j) := by
      rw [preimage_iInter]
      refine iInter_congr fun k => ?_
      ext D
      have hsub : Ioo (0:ℝ) (τ (k+j)) ×ˢ (univ : Set (Fld quantumStrip)) ⊆ S :=
        prod_mono (Ioo_subset_Ioo_right (hτa (Nat.le_add_left j k))) Subset.rfl
      simp only [hC, mem_preimage, mem_setOf_eq]
      rw [Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ),
        inter_eq_left.2 hsub, config_part]
      rfl
    rw [e1, e2]
    exact (EventuallyEq.countable_iInter fun k => hCE (k+j)).symm
  have hone : P (⋂ k, E k) = 1 := by
    refine h01.resolve_left fun h => ?_
    rw [h] at hpos
    exact (ENNReal.ofReal_pos.2 hp0).not_ge hpos
  have hae : ∀ᵐ D ∂P, D ∈ ⋂ k, E k :=
    (mem_ae_iff_prob_eq_one₀ (NullMeasurableSet.iInter hEn)).2 hone
  filter_upwards [hae] with D hD2 t ht
  obtain ⟨k, hk⟩ := (hτlim.eventually (gt_mem_nhds ht)).exists
  obtain ⟨n, hn, hs⟩ := mem_iInter.1 hD2 k
  exact ⟨n, Ioo_subset_Ioo_right hk.le hn, hs⟩

end IGBlueprint.N765
