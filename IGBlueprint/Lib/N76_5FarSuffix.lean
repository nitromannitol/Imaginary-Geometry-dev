import IGBlueprint.Lib.N76_5FarPalm
import IGBlueprint.Lib.N76_5FarScale
import IGBlueprint.Lib.N76_4Poisson

/-! Lemma 76.5, far field: the law of the beads after a bead, rescaled by the size of that bead.
By the compensation identity, independence of the beads before and after a time, and the scaling
of a wedge, it is the law of a wedge, independent of the bead and of the beads before it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4Poisson

/-- Two bead intensities with the same counts for one wedge are equal. -/
theorem far_intensity_unique {P : Measure BeadSequence} {N N' : Measure (Fld quantumStrip)}
    [SigmaFinite N] [SigmaFinite N'] (h : BeadCounts P N)
    (h' : PoissonCounts P beadMeasure ((volume.restrict (Ioi 0)).prod N'))
    [IsProbabilityMeasure P] : N = N' := by
  have key : ∀ B : Set (Fld quantumStrip), MeasurableSet B → N B < ⊤ → N' B < ⊤ → N B = N' B := by
    intro B hB hf hf'
    set A : Set (ℝ × Fld quantumStrip) := Ioc (0 : ℝ) 1 ×ˢ B with hA
    have hAm : MeasurableSet A := measurableSet_Ioc.prod hB
    have hv : (volume.restrict (Ioi (0 : ℝ))) (Ioc (0 : ℝ) 1) = 1 := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.2 (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0), Real.volume_Ioc]
      simp
    have e1 : (volume.restrict (Ioi 0)).prod N A = N B := by
      rw [hA, Measure.prod_prod, hv, one_mul]
    have e2 : (volume.restrict (Ioi 0)).prod N' A = N' B := by
      rw [hA, Measure.prod_prod, hv, one_mul]
    obtain ⟨hfin, hlaw⟩ := h A hAm (by rw [e1]; exact hf)
    have h1 := h' PUnit (fun _ => A) (fun _ => hAm)
      (fun i k hik => absurd (Subsingleton.elim i k) hik) (fun _ => by rw [e2]; exact hf')
    have h2 : P.map (fun D => beadMeasure D A) = countLaw (N' B) := by
      have h3 := congrArg (Measure.map fun f : PUnit → ℝ≥0∞ => f PUnit.unit) h1
      have hm : Measurable fun (D : BeadSequence) (_ : PUnit) => beadMeasure D A :=
        measurable_pi_iff.2 fun _ => (Measure.measurable_coe hAm).comp measurable_beadMeasure
      rw [Measure.map_map (measurable_pi_apply _) hm,
        (measurePreserving_eval (fun _ : PUnit => countLaw _) PUnit.unit).map_eq, e2] at h3
      exact h3
    have h4 : P.map (fun D => beadMeasure D A) = countLaw (N B) := by
      have hae : (fun D => beadMeasure D A) =ᵐ[P]
          (Nat.cast : ℕ → ℝ≥0∞) ∘ fun D => {n | beadPoint D n ∈ A}.encard.toNat := by
        filter_upwards [hfin] with D hD
        rw [beadMeasure_apply D hAm]
        have h5 : (∑' n, A.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞) ((D n).1, (D n).2.field))
            = Measure.count {n | beadPoint D n ∈ A} := by
          rw [← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count]
          rfl
        rw [h5, Measure.count_apply_finite _ hD, Function.comp_apply, ← Set.ncard_def,
          Set.ncard_eq_toFinset_card _ hD]
      rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable
        (measurable_of_countable _).aemeasurable hlaw.1, hlaw.2, e1]
      rfl
    have h6 : countLaw (N B) = countLaw (N' B) := h4.symm.trans h2
    have h7 := congrArg (fun m : Measure ℝ≥0∞ => m {0}) h6
    have h8 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
      ext n; simp
    simp only [countLaw] at h7
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), h8,
      poissonMeasure_singleton, poissonMeasure_singleton] at h7
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h7
    have h9 : Real.exp (-((N B).toNNReal : ℝ)) = Real.exp (-((N' B).toNNReal : ℝ)) :=
      (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 h7
    have h10 : (N B).toNNReal = (N' B).toNNReal :=
      NNReal.coe_injective (neg_injective (Real.exp_injective h9))
    rw [← ENNReal.coe_toNNReal hf.ne, ← ENNReal.coe_toNNReal hf'.ne, h10]
  refine Measure.ext fun B hB => ?_
  set S : ℕ → Set (Fld quantumStrip) := fun k => spanningSets N k ∩ spanningSets N' k with hS
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    (measurableSet_spanningSets N k).inter (measurableSet_spanningSets N' k)
  have hSmono : Monotone S := fun m n hmn =>
    inter_subset_inter (monotone_spanningSets N hmn) (monotone_spanningSets N' hmn)
  have hU : ⋃ k, B ∩ S k = B := by
    rw [← inter_iUnion, inter_eq_left]
    intro x _
    have h1 : x ∈ ⋃ k, spanningSets N k := by rw [iUnion_spanningSets]; trivial
    have h2 : x ∈ ⋃ k, spanningSets N' k := by rw [iUnion_spanningSets]; trivial
    obtain ⟨a, ha⟩ := mem_iUnion.1 h1
    obtain ⟨b, hb⟩ := mem_iUnion.1 h2
    exact mem_iUnion.2 ⟨max a b, monotone_spanningSets N (le_max_left _ _) ha,
      monotone_spanningSets N' (le_max_right _ _) hb⟩
  have hmono : Monotone fun k => B ∩ S k := fun m n hmn => inter_subset_inter_right _ (hSmono hmn)
  rw [← hU, hmono.measure_iUnion, hmono.measure_iUnion]
  refine iSup_congr fun k => key _ (hB.inter (hSm k)) ?_ ?_
  · exact (measure_mono (inter_subset_right.trans inter_subset_left)).trans_lt
      (measure_spanningSets_lt_top N k)
  · exact (measure_mono (inter_subset_right.trans inter_subset_right)).trans_lt
      (measure_spanningSets_lt_top N' k)

/-! ### Countably many sets which determine a bead configuration -/

variable (N : Measure (Fld quantumStrip)) [SigmaFinite N]

/-- The pieces of finite intensity. -/
def farS (k : ℕ) : Set (ℝ × Fld quantumStrip) := Iic (k : ℝ) ×ˢ spanningSets N k

/-- A countable family, closed under intersection, generating the σ-algebra of bead points. -/
def farC (p : Finset ℕ × ℕ) : Set (ℝ × Fld quantumStrip) :=
  farS N p.2 ∩ ⋂ i ∈ p.1, MeasurableSpace.natGeneratingSequence (ℝ × Fld quantumStrip) i

/-- The counts of a configuration on the family: the code of the configuration. -/
def farCounts (m : Measure (ℝ × Fld quantumStrip)) : Finset ℕ × ℕ → ℝ≥0∞ := fun p => m (farC N p)

theorem measurableSet_farS (k : ℕ) : MeasurableSet (farS N k) :=
  measurableSet_Iic.prod (measurableSet_spanningSets N k)

theorem measurableSet_farC (p : Finset ℕ × ℕ) : MeasurableSet (farC N p) :=
  (measurableSet_farS N _).inter (Finset.measurableSet_biInter _ fun i _ =>
    MeasurableSpace.measurableSet_natGeneratingSequence i)

theorem monotone_farS : Monotone (farS N) := fun m n hmn =>
  prod_mono (Iic_subset_Iic.2 (by exact_mod_cast hmn)) (monotone_spanningSets N hmn)

theorem iUnion_farS : ⋃ k, farS N k = univ := by
  refine eq_univ_of_forall fun x => ?_
  have h1 : x.2 ∈ ⋃ k, spanningSets N k := by rw [iUnion_spanningSets]; trivial
  obtain ⟨a, ha⟩ := mem_iUnion.1 h1
  obtain ⟨b, hb⟩ := exists_nat_ge x.1
  refine mem_iUnion.2 ⟨max a b, ?_, monotone_spanningSets N (le_max_left _ _) ha⟩
  exact hb.trans (by exact_mod_cast le_max_right a b)

theorem farS_finite (k : ℕ) : (volume.restrict (Ioi 0)).prod N (farS N k) < ⊤ := by
  rw [farS, Measure.prod_prod]
  refine ENNReal.mul_lt_top ?_ (measure_spanningSets_lt_top N k)
  rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  exact measure_Ioc_lt_top

theorem measurable_farCounts : Measurable (farCounts N) :=
  measurable_pi_iff.2 fun p => Measure.measurable_coe (measurableSet_farC N p)

/-- The code determines a configuration which is finite on the pieces. -/
theorem farCounts_injective {m m' : Measure (ℝ × Fld quantumStrip)}
    (hm : ∀ k, m (farS N k) < ⊤) (h : farCounts N m = farCounts N m') : m = m' := by
  set g := MeasurableSpace.natGeneratingSequence (ℝ × Fld quantumStrip) with hg
  have hS0 : ∀ k, farC N (∅, k) = farS N k := fun k => by simp [farC]
  have heq : ∀ p, m (farC N p) = m' (farC N p) := fun p => congrFun h p
  have hgen : (inferInstance : MeasurableSpace (ℝ × Fld quantumStrip))
      = MeasurableSpace.generateFrom (range (farC N)) := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · conv_lhs => rw [← MeasurableSpace.generateFrom_natGeneratingSequence
        (ℝ × Fld quantumStrip)]
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨i, rfl⟩
      have e : g i = ⋃ k, farC N ({i}, k) := by
        simp only [farC, Finset.mem_singleton, iInter_iInter_eq_left]
        rw [← iUnion_inter, iUnion_farS, univ_inter]
      rw [← hg, e]
      exact MeasurableSet.iUnion fun k =>
        MeasurableSpace.measurableSet_generateFrom (mem_range_self _)
    · rintro s ⟨p, rfl⟩
      exact measurableSet_farC N p
  have hpi : IsPiSystem (range (farC N)) := by
    rintro s ⟨p, rfl⟩ t ⟨q, rfl⟩ -
    refine ⟨(p.1 ∪ q.1, min p.2 q.2), ?_⟩
    have e : farS N (min p.2 q.2) = farS N p.2 ∩ farS N q.2 := by
      rcases le_total p.2 q.2 with h | h
      · rw [min_eq_left h, inter_eq_left.2 (monotone_farS N h)]
      · rw [min_eq_right h, inter_eq_right.2 (monotone_farS N h)]
    simp only [farC, e]
    ext x
    simp only [mem_inter_iff, mem_iInter, Finset.mem_union, or_imp, forall_and]
    tauto
  refine Measure.ext_of_generateFrom_of_iUnion (range (farC N)) (farS N) hgen hpi
    (iUnion_farS N) (fun k => ⟨(∅, k), hS0 k⟩) (fun k => (hm k).ne) ?_
  rintro s ⟨p, rfl⟩
  exact heq p

/-! ### The suffix -/

/-- The beads after time `t`, their times counted from `t` and rescaled by the size `j`. -/
def farSuffix (γ W t j : ℝ) (m : Measure (ℝ × Fld quantumStrip)) : Measure (ℝ × Fld quantumStrip) :=
  (m.restrict (Ioi t ×ˢ univ)).map fun q => farScale γ W j (q.1 - t, q.2)

theorem measurable_farShift (γ W t j : ℝ) :
    Measurable fun q : ℝ × Fld quantumStrip => farScale γ W j (q.1 - t, q.2) :=
  (measurable_farScale γ W j).comp ((measurable_fst.sub_const t).prodMk measurable_snd)

theorem measurable_farSuffix (γ W t j : ℝ) : Measurable (farSuffix γ W t j) :=
  (Measure.measurable_map _ (measurable_farShift γ W t j)).comp
    (Lib.N76_4Poisson.measurable_restrict (measurableSet_Ioi.prod MeasurableSet.univ))

/-- Time translation of the intensity after `t`. -/
theorem far_intensity_shift {γ W : ℝ} (hγ : 0 < γ) (hdisk : DiskReadings γ W)
    {N : Measure (Fld quantumStrip)} (hN : diskHeightLaw γ W N) {t j : ℝ} (ht : 0 < t)
    (hj : 0 < j) :
    (((volume.restrict (Ioi (0 : ℝ))).prod N).restrict (Ioi t ×ˢ univ)).map
        (fun q => farScale γ W j (q.1 - t, q.2)) = (volume.restrict (Ioi 0)).prod N := by
  have := (hdisk.2.2.2 N hN).1
  have h1 : ((volume.restrict (Ioi (0 : ℝ))).prod N).restrict (Ioi t ×ˢ univ)
      = (volume.restrict (Ioi t)).prod N := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi ht.le)]
  have h2 : (volume.restrict (Ioi t)).map (fun u : ℝ => u - t) = volume.restrict (Ioi 0) := by
    have h3 := (measurePreserving_sub_right volume t).restrict_preimage
      (measurableSet_Ioi (a := (0 : ℝ)))
    have e : (fun u : ℝ => u - t) ⁻¹' Ioi 0 = Ioi t := by
      ext u; simp [sub_pos]
    rw [e] at h3
    exact h3.map_eq
  have hm : Measurable fun u : ℝ => u - t := measurable_id.sub_const t
  have h4 : ((volume.restrict (Ioi t)).prod N).map (Prod.map (fun u : ℝ => u - t) id)
      = (volume.restrict (Ioi 0)).prod N := by
    rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
    exact congrArg (fun μ => Measure.prod μ N) h2
  have e : (fun q : ℝ × Fld quantumStrip => farScale γ W j (q.1 - t, q.2))
      = farScale γ W j ∘ Prod.map (fun u : ℝ => u - t) id := rfl
  rw [h1, e, ← Measure.map_map (measurable_farScale γ W j)
    (hm.prodMap measurable_id), h4, far_intensity_scale hγ hdisk hN hj]

/-- **The suffix is a wedge independent of the prefix.** -/
theorem far_split {γ W : ℝ} (hγ : 0 < γ) (hdisk : DiskReadings γ W)
    {N : Measure (Fld quantumStrip)} (hN : diskHeightLaw γ W N) {P : Measure BeadSequence}
    [IsProbabilityMeasure P]
    (hP : PoissonCounts P beadMeasure ((volume.restrict (Ioi 0)).prod N)) {t j : ℝ} (ht : 0 < t)
    (hj : 0 < j) :
    P.map (fun D => ((beadMeasure D).restrict (Ioo 0 t ×ˢ univ),
        farSuffix γ W t j (beadMeasure D))) =
      (P.map fun D => (beadMeasure D).restrict (Ioo 0 t ×ˢ univ)).prod (P.map beadMeasure) := by
  have := (hdisk.2.2.2 N hN).1
  set I := (volume.restrict (Ioi (0 : ℝ))).prod N with hI
  set S : Set (ℝ × Fld quantumStrip) := Ioo 0 t ×ˢ univ with hS
  set T : Set (ℝ × Fld quantumStrip) := Ioi t ×ˢ univ with hT
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hTm : MeasurableSet T := measurableSet_Ioi.prod MeasurableSet.univ
  have hd : Disjoint S T :=
    Disjoint.set_prod_left (disjoint_left.2 fun x (hx : x ∈ Ioo (0 : ℝ) t)
      (hx' : x ∈ Ioi t) => lt_asymm hx.2 hx') _ _
  set ψ : ℝ × Fld quantumStrip → ℝ × Fld quantumStrip :=
    fun q => farScale γ W j (q.1 - t, q.2) with hψ
  have hψm : Measurable ψ := measurable_farShift γ W t j
  have hR : ∀ U, MeasurableSet U → Measurable fun D => (beadMeasure D).restrict U := fun U hU =>
    (measurable_restrict hU).comp measurable_beadMeasure
  have h1 := split measurable_beadMeasure hP hSm hTm hd
  have h2 : P.map (fun D => ((beadMeasure D).restrict T).map ψ) = P.map beadMeasure := by
    have h3 : PoissonCounts P (fun D => ((beadMeasure D).restrict T).map ψ) I := by
      have h4 := (hP.restrict hTm).map hψm
      rwa [far_intensity_shift hγ hdisk hN ht hj] at h4
    exact law_unique ((Measure.measurable_map _ hψm).comp (hR T hTm)) measurable_beadMeasure h3 hP
  have hPS : IsProbabilityMeasure (P.map fun D => (beadMeasure D).restrict S) :=
    ⟨by rw [Measure.map_apply (hR S hSm) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hPT : IsProbabilityMeasure (P.map fun D => (beadMeasure D).restrict T) :=
    ⟨by rw [Measure.map_apply (hR T hTm) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h5 := congrArg (Measure.map (Prod.map id (Measure.map ψ))) h1
  rw [← Measure.map_prod_map _ _ measurable_id (Measure.measurable_map _ hψm), Measure.map_id,
    Measure.map_map (measurable_id.prodMap (Measure.measurable_map _ hψm))
      ((hR S hSm).prodMk (hR T hTm)),
    Measure.map_map (Measure.measurable_map _ hψm) (hR T hTm)] at h5
  rw [← h2]
  exact h5

/-! ### Measurability -/

theorem measurable_farScale_joint (γ W : ℝ) :
    Measurable fun z : ℝ × (ℝ × Fld quantumStrip) => farScale γ W z.1 z.2 := by
  refine Measurable.prodMk ((measurable_fst.pow_const _).mul measurable_snd.fst)
    (Lib.N25_2.measurable_fld_iff.2 fun φ => ?_)
  have e : ∀ c : ℝ, (regular quantumStrip fun _ => c) φ = c * ∫ z, φ z := fun c => by
    rw [Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _),
      integral_const_mul]
  have h : (fun z : ℝ × (ℝ × Fld quantumStrip) =>
      (z.2.2 + regular quantumStrip (fun _ => -(2 / γ) * Real.log z.1)) φ) =
      fun z => z.2.2 φ + (-(2 / γ) * Real.log z.1) * ∫ w, φ w := by
    funext z
    rw [← e]
    rfl
  change Measurable fun z : ℝ × (ℝ × Fld quantumStrip) =>
    (z.2.2 + regular quantumStrip (fun _ => -(2 / γ) * Real.log z.1)) φ
  rw [h]
  exact ((Lib.N25_2.measurable_fld_iff.1 measurable_id φ).comp measurable_snd.snd).add
    (((Real.measurable_log.comp measurable_fst).const_mul _).mul_const _)

/-- The size of a bead point. -/
def farSize (γ : ℝ) (x : ℝ × Fld quantumStrip) : ℝ := (beadLen γ .left x.2).toReal

theorem measurable_farSize (γ : ℝ) : Measurable (farSize γ) :=
  (measurable_beadLen γ .left).ennreal_toReal.comp measurable_snd

/-- The shore total before `t` of a configuration. -/
def farTotal (γ : ℝ) (s : Side) (t : ℝ) (m : Measure (ℝ × Fld quantumStrip)) : ℝ≥0∞ :=
  ⨆ q : ℚ, if (q : ℝ) < t then
    ∫⁻ y, beadLen γ s y.2 ∂(m.restrict (Ioo 0 (q : ℝ) ×ˢ univ)) else 0

theorem measurable_farTotal (γ : ℝ) (s : Side) :
    Measurable fun z : ℝ × Measure (ℝ × Fld quantumStrip) => farTotal γ s z.1 z.2 := by
  refine Measurable.iSup fun q => Measurable.ite
    (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact (Measure.measurable_lintegral ((measurable_beadLen γ s).comp measurable_snd)).comp
    ((Lib.N76_4Poisson.measurable_restrict (measurableSet_Ioo.prod MeasurableSet.univ)).comp measurable_snd)

theorem farTotal_eq (γ : ℝ) (s : Side) (t : ℝ) (m : Measure (ℝ × Fld quantumStrip)) :
    farTotal γ s t m = ∫⁻ y, beadLen γ s y.2 ∂(m.restrict (Ioo 0 t ×ˢ univ)) := by
  have hU : (Ioo 0 t ×ˢ (univ : Set (Fld quantumStrip)))
      = ⋃ q : {q : ℚ // (q : ℝ) < t}, Ioo 0 (q.1 : ℝ) ×ˢ univ := by
    ext y
    simp only [mem_prod, mem_Ioo, mem_univ, and_true, mem_iUnion]
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h1
      exact ⟨⟨q, hq'⟩, h0, hq⟩
    · rintro ⟨q, h0, h1⟩
      exact ⟨h0, h1.trans q.2⟩
  have hdir : Directed (· ⊆ ·) fun q : {q : ℚ // (q : ℝ) < t} =>
      Ioo 0 (q.1 : ℝ) ×ˢ (univ : Set (Fld quantumStrip)) := by
    refine Monotone.directed_le fun a b hab => ?_
    have hab' : (a.1 : ℝ) ≤ b.1 := by exact_mod_cast hab
    exact prod_mono (Ioo_subset_Ioo_right hab') Subset.rfl
  rw [hU, setLIntegral_iUnion_of_directed _ hdir, farTotal,
    iSup_subtype (p := fun q : ℚ => (q : ℝ) < t)]
  refine iSup_congr fun q => ?_
  split_ifs with h
  · rw [iSup_pos h]
  · rw [iSup_neg h, bot_eq_zero]

/-- The counts of the rescaled suffix, written with finite kernels, so that they are measurable
jointly in the bead and the configuration. -/
def farCnt (γ W : ℝ) (z : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) :
    Finset ℕ × ℕ → ℝ≥0∞ := fun p =>
  ⨆ k, finKernel (z.2.restrict (farS N k))
    {y | z.1.1 < y.1 ∧ farScale γ W (farSize γ z.1) (y.1 - z.1.1, y.2) ∈ farC N p}

set_option maxHeartbeats 2000000 in
attribute [local irreducible] farScale farSize farS farC in
theorem measurable_farCnt (γ W : ℝ) : Measurable (farCnt N γ W) := by
  refine measurable_pi_iff.2 fun p => Measurable.iSup fun k => ?_
  set κ : Kernel ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip))
      (ℝ × Fld quantumStrip) :=
    finKernel.comap (fun z => z.2.restrict (farS N k))
      ((Lib.N76_4Poisson.measurable_restrict (measurableSet_farS N k)).comp measurable_snd) with hκ
  have hφ : Measurable fun u : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip))
      × (ℝ × Fld quantumStrip) =>
      farScale γ W (farSize γ u.1.1) (u.2.1 - u.1.1.1, u.2.2) :=
    (measurable_farScale_joint γ W).comp
      (((measurable_farSize γ).comp measurable_fst.fst).prodMk
        ((measurable_snd.fst.sub measurable_fst.fst.fst).prodMk measurable_snd.snd))
  have hE : MeasurableSet {u : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip))
      × (ℝ × Fld quantumStrip) | u.1.1.1 < u.2.1 ∧
        farScale γ W (farSize γ u.1.1) (u.2.1 - u.1.1.1, u.2.2) ∈ farC N p} :=
    (measurableSet_lt measurable_fst.fst.fst measurable_snd.fst).inter
      (hφ (measurableSet_farC N p))
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hE

theorem farCnt_eq {γ W : ℝ} (x : ℝ × Fld quantumStrip) (m : Measure (ℝ × Fld quantumStrip))
    (hm : ∀ k, m (farS N k) < ⊤) :
    farCnt N γ W (x, m) = farCounts N (farSuffix γ W x.1 (farSize γ x) m) := by
  funext p
  set ψ : ℝ × Fld quantumStrip → ℝ × Fld quantumStrip :=
    fun y => farScale γ W (farSize γ x) (y.1 - x.1, y.2) with hψ
  have hψm : Measurable ψ := measurable_farShift γ W x.1 (farSize γ x)
  set E : Set (ℝ × Fld quantumStrip) := {y | x.1 < y.1 ∧ ψ y ∈ farC N p} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_fst).inter (hψm (measurableSet_farC N p))
  have h1 : farCounts N (farSuffix γ W x.1 (farSize γ x) m) p = m E := by
    rw [farCounts, farSuffix, Measure.map_apply hψm (measurableSet_farC N p),
      Measure.restrict_apply (hψm (measurableSet_farC N p))]
    congr 1
    ext y
    simp only [hE, mem_inter_iff, mem_preimage, mem_prod, mem_Ioi, mem_univ, and_true, true_and,
      mem_setOf_eq, and_comm, hψ]
  have h2 : ∀ k, finKernel (m.restrict (farS N k)) E = m (E ∩ farS N k) := fun k => by
    have h3 : (m.restrict (farS N k)) univ < ⊤ := by
      rw [Measure.restrict_apply_univ]; exact hm k
    rw [finKernel_eq h3, Measure.restrict_apply hEm]
  rw [h1]
  change (⨆ k, finKernel (m.restrict (farS N k)) E) = m E
  simp only [h2]
  have hmono : Monotone fun k => E ∩ farS N k := fun a b hab =>
    inter_subset_inter_right _ (monotone_farS N hab)
  rw [← hmono.measure_iUnion, ← inter_iUnion, iUnion_farS, inter_univ]

/-- **Compensation, the beads after the bead rescaled by its size.** -/
theorem far_palm {γ W : ℝ} {P : Measure BeadSequence} (hγ : 0 < γ) (hdisk : DiskReadings γ W)
    (h : quantumWedge γ W P) (hLib : LibraryPoisson) :
    ∃ (N : Measure (Fld quantumStrip)) (_ : SigmaFinite N), diskHeightLaw γ W N ∧
      PoissonCounts P beadMeasure ((volume.restrict (Ioi 0)).prod N) ∧
      ∀ A : Set (ℝ × Fld quantumStrip), MeasurableSet A →
        A ⊆ Ioi 0 ×ˢ {f | beadLen γ .left f ∈ Ioo 0 ⊤} →
        ∀ Φ : (ℝ × Fld quantumStrip) × (ℝ≥0∞ × ℝ≥0∞) × (Finset ℕ × ℕ → ℝ≥0∞) → ℝ≥0∞,
          Measurable Φ →
          ∫⁻ D, ∑' n, A.indicator (fun x => Φ (x, totals γ D x.1,
              farCounts N (farSuffix γ W x.1 (beadLen γ .left x.2).toReal (beadMeasure D))))
              (beadPoint D n) ∂P =
            ∫⁻ x in A, ∫⁻ D, ∫⁻ D', Φ (x, totals γ D x.1, farCounts N (beadMeasure D')) ∂P ∂P
              ∂(volume.restrict (Ioi 0)).prod N := by
  have hPp : IsProbabilityMeasure P := h.1
  obtain ⟨N', hN', hP'⟩ := poisson_of_wedge γ W P h
  obtain ⟨N, hN, hcnt, hc⟩ := bead_compensation_others h
    (fun N hN => (hdisk.2.2.2 N hN).1) hLib
  have := (hdisk.2.2.2 N hN).1
  have := (hdisk.2.2.2 N' hN').1
  have hNN : N = N' := far_intensity_unique hcnt hP'
  have hP : PoissonCounts P beadMeasure ((volume.restrict (Ioi 0)).prod N) := by rw [hNN]; exact hP'
  refine ⟨N, inferInstance, hN, hP, fun A hA hAsub Φ hΦ => ?_⟩
  set I := (volume.restrict (Ioi (0 : ℝ))).prod N with hI
  set φ : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun z =>
    Φ (z.1, (farTotal γ .left z.1.1 z.2, farTotal γ .right z.1.1 z.2), farCnt N γ W z) with hφ
  have hφm : Measurable φ := by
    have h1 : ∀ s : Side, Measurable fun z : (ℝ × Fld quantumStrip)
        × Measure (ℝ × Fld quantumStrip) => farTotal γ s z.1.1 z.2 := fun s =>
      (measurable_farTotal γ s).comp (measurable_fst.fst.prodMk measurable_snd)
    exact hΦ.comp (measurable_fst.prodMk
      (((h1 .left).prodMk (h1 .right)).prodMk (measurable_farCnt N γ W)))
  -- the pieces are finite for a.e. sequence
  have hfin : ∀ᵐ D ∂P, ∀ k, beadMeasure D (farS N k) < ⊤ := by
    refine ae_all_iff.2 fun k => ?_
    obtain ⟨hf, -⟩ := hcnt (farS N k) (measurableSet_farS N k) (farS_finite N k)
    filter_upwards [hf] with D hD
    rw [beadMeasure_apply D (measurableSet_farS N k)]
    have h5 : (∑' n, (farS N k).indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞)
        ((D n).1, (D n).2.field)) = Measure.count {n | beadPoint D n ∈ farS N k} := by
      rw [← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count]
      rfl
    rw [h5, Measure.count_apply_finite _ hD]
    exact ENNReal.natCast_lt_top _
  have hle : ∀ (D : BeadSequence) (t : ℝ) B, MeasurableSet B →
      othersConfig t D B ≤ beadMeasure D B := fun D t B hB => by
    rw [others_apply D t hB, beadMeasure_apply D hB]
    refine ENNReal.tsum_le_tsum fun n => ?_
    split_ifs
    · exact le_rfl
    · exact zero_le
  -- what the code reads is not changed by removing the bead at `t`
  have hsame : ∀ (D : BeadSequence) (t : ℝ), 0 < t → ∀ U : Set (ℝ × Fld quantumStrip),
      MeasurableSet U → (∀ y ∈ U, y.1 ≠ t ∧ 0 < y.1) →
      (othersConfig t D).restrict U = (beadMeasure D).restrict U := by
    intro D t _ U hU hUt
    refine Measure.ext fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB, others_apply D t (hB.inter hU),
      beadMeasure_apply D (hB.inter hU)]
    refine tsum_congr fun n => ?_
    by_cases h : beadPoint D n ∈ B ∩ U
    · have h' := hUt _ h.2
      rw [if_pos (show (D n).1 ∈ otherTimes t from ⟨h'.2, h'.1⟩)]
      rfl
    · have h' : ((D n).1, (D n).2.field) ∉ B ∩ U := h
      rw [indicator_of_notMem h, indicator_of_notMem h', ite_self]
  have hmain : ∀ (D : BeadSequence) (x : ℝ × Fld quantumStrip), x ∈ A →
      (∀ k, beadMeasure D (farS N k) < ⊤) →
      φ (x, othersConfig x.1 D) = Φ (x, totals γ D x.1,
        farCounts N (farSuffix γ W x.1 (farSize γ x) (beadMeasure D))) := by
    intro D x hx hD
    have ht : 0 < x.1 := (hAsub hx).1
    have hT : ∀ s, farTotal γ s x.1 (othersConfig x.1 D) = sideMass γ D s (Ioo 0 x.1) := by
      intro s
      have hm : Measurable fun y : ℝ × Fld quantumStrip => beadLen γ s y.2 :=
        (measurable_beadLen γ s).comp measurable_snd
      rw [farTotal_eq, hsame D x.1 ht _ (measurableSet_Ioo.prod MeasurableSet.univ)
        (fun y hy => ⟨hy.1.2.ne, hy.1.1⟩), ← lintegral_indicator
        (measurableSet_Ioo.prod MeasurableSet.univ), beadMeasure,
        lintegral_sum_measure, sideMass]
      refine tsum_congr fun n => ?_
      rw [lintegral_dirac' _ (hm.indicator (measurableSet_Ioo.prod MeasurableSet.univ))]
      by_cases h : (D n).1 ∈ Ioo 0 x.1
      · rw [indicator_of_mem (show ((D n).1, (D n).2.field) ∈
          Ioo 0 x.1 ×ˢ (univ : Set (Fld quantumStrip)) from ⟨h, mem_univ _⟩), if_pos h]
        rfl
      · rw [indicator_of_notMem (fun h' => h h'.1), if_neg h]
    have hS : farSuffix γ W x.1 (farSize γ x) (othersConfig x.1 D)
        = farSuffix γ W x.1 (farSize γ x) (beadMeasure D) := by
      unfold farSuffix
      rw [hsame D x.1 ht _ (measurableSet_Ioi.prod MeasurableSet.univ)
        (fun y hy => ⟨(mem_Ioi.1 hy.1).ne', ht.trans hy.1⟩)]
    have hC := farCnt_eq N (γ := γ) (W := W) x (othersConfig x.1 D) fun k =>
      (hle D x.1 _ (measurableSet_farS N k)).trans_lt (hD k)
    rw [hS] at hC
    simp only [hφ, hT, hC]
    rfl
  have h1 : ∫⁻ D, ∑' n, A.indicator (fun x => Φ (x, totals γ D x.1,
        farCounts N (farSuffix γ W x.1 (beadLen γ .left x.2).toReal (beadMeasure D))))
        (beadPoint D n) ∂P
      = ∫⁻ D, ∑' n, A.indicator (fun x => φ (x, othersConfig x.1 D)) (beadPoint D n) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with D hD
    refine tsum_congr fun n => ?_
    by_cases hx : beadPoint D n ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx, hmain D _ hx hD]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [h1, hc A hA (hAsub.trans (prod_mono_right (subset_univ _))) φ hφm]
  refine setLIntegral_congr_fun hA fun x hx => ?_
  have ht : 0 < x.1 := (hAsub hx).1
  have hj : 0 < farSize γ x := by
    have h := (hAsub hx).2
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  set g : Measure (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun u =>
    Φ (x, (∫⁻ y, beadLen γ .left y.2 ∂u.1, ∫⁻ y, beadLen γ .right y.2 ∂u.1),
      farCounts N u.2) with hg
  have hgm : Measurable g := by
    have h2 : ∀ s : Side, Measurable fun u : Measure (ℝ × Fld quantumStrip)
        × Measure (ℝ × Fld quantumStrip) => ∫⁻ y, beadLen γ s y.2 ∂u.1 := fun s =>
      (Measure.measurable_lintegral ((measurable_beadLen γ s).comp measurable_snd)).comp
        measurable_fst
    exact hΦ.comp (measurable_const.prodMk
      (((h2 .left).prodMk (h2 .right)).prodMk ((measurable_farCounts N).comp measurable_snd)))
  have hR : Measurable fun D => (beadMeasure D).restrict (Ioo 0 x.1 ×ˢ univ) :=
    (Lib.N76_4Poisson.measurable_restrict (measurableSet_Ioo.prod MeasurableSet.univ)).comp measurable_beadMeasure
  have hQ : Measurable fun D => farSuffix γ W x.1 (farSize γ x) (beadMeasure D) :=
    (measurable_farSuffix γ W x.1 (farSize γ x)).comp measurable_beadMeasure
  have hT : ∀ (D : BeadSequence) (s : Side),
      (∫⁻ y, beadLen γ s y.2 ∂((beadMeasure D).restrict (Ioo 0 x.1 ×ˢ univ)))
        = sideMass γ D s (Ioo 0 x.1) := by
    intro D s
    have hm : Measurable fun y : ℝ × Fld quantumStrip => beadLen γ s y.2 :=
      (measurable_beadLen γ s).comp measurable_snd
    rw [← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), beadMeasure,
      lintegral_sum_measure, sideMass]
    refine tsum_congr fun n => ?_
    rw [lintegral_dirac' _ (hm.indicator (measurableSet_Ioo.prod MeasurableSet.univ))]
    by_cases h : (D n).1 ∈ Ioo 0 x.1
    · rw [indicator_of_mem (show ((D n).1, (D n).2.field) ∈
        Ioo 0 x.1 ×ˢ (univ : Set (Fld quantumStrip)) from ⟨h, mem_univ _⟩), if_pos h]
      rfl
    · rw [indicator_of_notMem (fun h' => h h'.1), if_neg h]
  have h3 : ∫⁻ D, φ (x, othersConfig x.1 D) ∂P
      = ∫⁻ D, g ((beadMeasure D).restrict (Ioo 0 x.1 ×ˢ univ),
          farSuffix γ W x.1 (farSize γ x) (beadMeasure D)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with D hD
    rw [hmain D x hx hD]
    simp only [hg, hT]
    rfl
  rw [h3, ← lintegral_map hgm (hR.prodMk hQ), far_split hγ hdisk hN hP ht hj,
    lintegral_prod _ hgm.aemeasurable, lintegral_map hgm.lintegral_prod_right' hR]
  refine lintegral_congr fun D => ?_
  refine (lintegral_map (hgm.comp measurable_prodMk_left) measurable_beadMeasure).trans
    (lintegral_congr fun D' => ?_)
  simp only [Function.comp_apply, hg, hT]
  rfl

end IGBlueprint.N765
