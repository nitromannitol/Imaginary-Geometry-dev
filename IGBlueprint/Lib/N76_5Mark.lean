import IGBlueprint.Lib.N76_5Long
import IGBlueprint.Lib.N76_5Unique

/-! Step (5) of Lemma 76.5: the probability of a small bead next to the length mark, over the
window of the disk law (`BeadWindow`) and the Poisson facts of the library (`LibraryPoisson`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

/-- Beads whose two shores have lengths in `δ (4,5)` and `δ (8,9)`. -/
def beadWindow (γ δ : ℝ) : Set (Fld quantumStrip) :=
  {h | (beadLen γ .left h).toReal / δ ∈ Ioo 4 5 ∧ (beadLen γ .right h).toReal / δ ∈ Ioo 8 9}

/-- What is used of the disk law: the mass of a window scales, and is positive. -/
def BeadWindow (γ W : ℝ) : Prop :=
  ∀ N : Measure (Fld quantumStrip), diskHeightLaw γ W N →
    (∀ s (ε : ℝ≥0∞), 0 < ε → N {f | ε < beadLen γ s f} < ⊤) →
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ →
      N (beadWindow γ δ) = ENNReal.ofReal (δ ^ (2 * W / γ ^ 2 - 1) * c)

/-- Uniqueness of the Poisson law and the Mecke formula, for finite intensities. -/
def LibraryPoisson : Prop :=
  ∀ M : Measure (ℝ × Fld quantumStrip), IsFiniteMeasure M →
    ∃ L₀, PoissonUnique M L₀ ∧ MeckeIdentity M L₀

theorem sfinite_of_diskHeightLaw {γ W : ℝ} {N : Measure (Fld quantumStrip)}
    (hN : diskHeightLaw γ W N) : SFinite N := by
  obtain ⟨X, G, hX, hG, e⟩ := hN
  have := hX.1
  have := hG.1
  rw [e]; unfold diskSamples weight; infer_instance

theorem measurableSet_beadWindow (γ δ : ℝ) : MeasurableSet (beadWindow γ δ) :=
  (((measurable_beadLen γ .left).ennreal_toReal.div_const δ) measurableSet_Ioo).inter
    (((measurable_beadLen γ .right).ennreal_toReal.div_const δ) measurableSet_Ioo)

theorem measurable_totals (γ : ℝ) :
    Measurable fun p : ℝ × BeadSequence => totals γ p.2 p.1 := by
  have : ∀ s, Measurable fun p : ℝ × BeadSequence => sideMass γ p.2 s (Ioo 0 p.1) := by
    intro s
    refine Measurable.ennreal_tsum fun k => ?_
    have hp : Measurable fun p : ℝ × BeadSequence => beadPoint p.2 k :=
      (measurable_beadPoint k).comp measurable_snd
    exact Measurable.ite ((measurableSet_lt measurable_const hp.fst).inter
      (measurableSet_lt hp.fst measurable_fst)) ((measurable_beadLen γ s).comp hp.snd)
      measurable_const
  exact (this .left).prodMk (this .right)

/-- The shore totals before a bead for which the mark `ℓ` is next to the bead. -/
def markBox (δ ℓ : ℝ) : Set (ℝ × ℝ) := Ioo (ℓ - 2 * δ) (ℓ - δ) ×ˢ Ioo ℓ (ℓ + δ / 2)

theorem measurableSet_markBox (δ : ℝ) :
    MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1 ∈ markBox δ p.2} := by
  unfold markBox
  simp only [mem_prod, mem_Ioo, setOf_and]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_) <;>
    exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- The length of the set of marks which are next to totals `z`. -/
def markLen (δ : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  volume.restrict (Icc (1 : ℝ) 2) {ℓ | z ∈ markBox δ ℓ}

theorem measurable_markLen (δ : ℝ) : Measurable (markLen δ) :=
  measurable_measure_prodMk_left (measurableSet_markBox δ)

theorem markLen_bounds {q : ℝ → ℝ × ℝ → ℝ}
    (hc : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Ioi 0 ×ˢ univ))
    (hpos : ∀ T u v, 0 < T → 0 < u → 0 < v → 0 < q T (u, v)) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ENNReal.ofReal (m * (δ ^ 2 / 2)) ≤ ∫⁻ z, markLen δ z ∂weight volume (q t) ∧
      ∫⁻ z, markLen δ z ∂weight volume (q t) ≤ ENNReal.ofReal (C * (δ ^ 2 / 2)) := by
  set Q : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 3 with hQ
  have hK : IsCompact (Icc (1 : ℝ) 2 ×ˢ Q) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (Icc (1 : ℝ) 2 ×ˢ Q).Nonempty :=
    (nonempty_Icc.2 one_le_two).prod ((nonempty_Icc.2 (by norm_num)).prod
      (nonempty_Icc.2 (by norm_num)))
  have hcK : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Icc (1 : ℝ) 2 ×ˢ Q) :=
    hc.mono fun x hx => ⟨lt_of_lt_of_le one_pos hx.1.1, mem_univ _⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hcK
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne hcK
  have hp : ∀ x ∈ Icc (1 : ℝ) 2 ×ˢ Q, 0 < q x.1 x.2 := fun x hx =>
    hpos x.1 x.2.1 x.2.2 (lt_of_lt_of_le one_pos hx.1.1) (lt_of_lt_of_le one_half_pos hx.2.1.1)
      (lt_of_lt_of_le one_half_pos hx.2.2.1)
  refine ⟨q a.1 a.2, q b.1 b.2, hp a ha, hp b hb, fun t ht δ hδ hδ4 => ?_⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
  have hqt : Continuous (q t) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨ht0, mem_univ _⟩
  have hw : Measurable fun z => ENNReal.ofReal (q t z) := hqt.measurable.ennreal_ofReal
  have e : ∫⁻ z, markLen δ z ∂weight volume (q t) =
      ∫⁻ ℓ in Icc (1 : ℝ) 2, ∫⁻ z in markBox δ ℓ, ENNReal.ofReal (q t z) := by
    unfold weight
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (measurable_markLen δ)]
    set f : ℝ × ℝ → ℝ → ℝ≥0∞ := fun z ℓ =>
      {p : (ℝ × ℝ) × ℝ | p.1 ∈ markBox δ p.2}.indicator (fun p => ENNReal.ofReal (q t p.1)) (z, ℓ)
    have hf : Measurable (Function.uncurry f) :=
      (hw.comp measurable_fst).indicator (measurableSet_markBox δ)
    have e1 : ∀ z, ((fun z => ENNReal.ofReal (q t z)) * markLen δ) z =
        ∫⁻ ℓ in Icc (1 : ℝ) 2, f z ℓ := by
      intro z
      have hm : MeasurableSet {ℓ : ℝ | z ∈ markBox δ ℓ} :=
        measurable_prodMk_left (measurableSet_markBox δ)
      rw [Pi.mul_apply, markLen, ← lintegral_indicator_const hm]
      rfl
    have e2 : ∀ ℓ, ∫⁻ z, f z ℓ = ∫⁻ z in markBox δ ℓ, ENNReal.ofReal (q t z) := by
      intro ℓ
      have hm : MeasurableSet (markBox δ ℓ) := measurableSet_Ioo.prod measurableSet_Ioo
      rw [← lintegral_indicator hm]
      rfl
    simp_rw [e1]
    rw [lintegral_lintegral_swap hf.aemeasurable]
    simp_rw [e2]
  have hbox : ∀ ℓ ∈ Icc (1 : ℝ) 2, markBox δ ℓ ⊆ Q := by
    intro ℓ hℓ z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have := hℓ.1
    have := hℓ.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hvol : ∀ ℓ, volume (markBox δ ℓ) = ENNReal.ofReal (δ ^ 2 / 2) := by
    intro ℓ
    rw [markBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hone : volume (Icc (1 : ℝ) 2) = 1 := by rw [Real.volume_Icc]; norm_num
  have hbm : ∀ ℓ, MeasurableSet (markBox δ ℓ) := fun ℓ => measurableSet_Ioo.prod measurableSet_Ioo
  have key : ∀ c : ℝ, 0 ≤ c → ∫⁻ _ℓ in Icc (1 : ℝ) 2, ENNReal.ofReal c *
      ENNReal.ofReal (δ ^ 2 / 2) = ENNReal.ofReal (c * (δ ^ 2 / 2)) := by
    intro c hc0
    rw [setLIntegral_const, hone, mul_one, ENNReal.ofReal_mul hc0]
  rw [e, ← key _ (hp a ha).le, ← key _ (hp b hb).le]
  constructor
  · refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun ℓ hℓ => ?_)
    rw [← hvol ℓ, ← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_mem (hbm ℓ)).mono fun z hz => ?_)
    exact ENNReal.ofReal_le_ofReal
      (isMinOn_iff.1 hmin (t, z) ⟨ht, hbox ℓ hℓ hz⟩)
  · refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun ℓ hℓ => ?_)
    rw [← hvol ℓ, ← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_mem (hbm ℓ)).mono fun z hz => ?_)
    exact ENNReal.ofReal_le_ofReal
      (isMaxOn_iff.1 hmax (t, z) ⟨ht, hbox ℓ hℓ hz⟩)

theorem beadAt_iff (γ r ℓ : ℝ) (E : BeadSequence) (n : ℕ) :
    beadAt γ r E ℓ n ↔
      beadPoint E n ∈ Icc (1 : ℝ) 2 ×ˢ beadWindow γ (Real.exp (-γ * r / 2)) ∧
      beadTotals γ E (Ioo 0 (E n).1) ∈ markBox (Real.exp (-γ * r / 2)) ℓ := by
  have hδ : 0 < Real.exp (-γ * r / 2) := Real.exp_pos _
  set δ := Real.exp (-γ * r / 2) with hd
  set z := beadTotals γ E (Ioo 0 (E n).1) with hz
  have h1 : (ℓ - z.1) / δ ∈ Ioo (1 : ℝ) 2 ↔ z.1 ∈ Ioo (ℓ - 2 * δ) (ℓ - δ) := by
    simp only [mem_Ioo, lt_div_iff₀ hδ, div_lt_iff₀ hδ, one_mul]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have h2 : (z.2 - ℓ) / δ ∈ Ioo (0 : ℝ) (1 / 2) ↔ z.2 ∈ Ioo ℓ (ℓ + δ / 2) := by
    simp only [mem_Ioo, lt_div_iff₀ hδ, div_lt_iff₀ hδ, zero_mul]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  change ((E n).1 ∈ Icc (1 : ℝ) 2 ∧ (ℓ - z.1) / δ ∈ Ioo (1 : ℝ) 2 ∧
      (z.2 - ℓ) / δ ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (beadLen γ .left (E n).2.field).toReal / δ ∈ Ioo (4 : ℝ) 5 ∧
      (beadLen γ .right (E n).2.field).toReal / δ ∈ Ioo (8 : ℝ) 9) ↔
    ((E n).1 ∈ Icc (1 : ℝ) 2 ∧ ((beadLen γ .left (E n).2.field).toReal / δ ∈ Ioo (4 : ℝ) 5 ∧
      (beadLen γ .right (E n).2.field).toReal / δ ∈ Ioo (8 : ℝ) 9)) ∧
    (z.1 ∈ Ioo (ℓ - 2 * δ) (ℓ - δ) ∧ z.2 ∈ Ioo ℓ (ℓ + δ / 2))
  rw [h1, h2]
  tauto

/-- **Step (5).** -/
theorem markProbability_of
    (hdisk : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ ^ 2 / 2) → DiskReadings γ W)
    (hBW : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ ^ 2 / 2) → BeadWindow γ W)
    (hLib : LibraryPoisson) : MarkProbability := by
  intro γ W P D q K S
  set R := (zipperOrientedLaw γ W).prod P with hR
  set M := R.map D with hM
  have hwedge : quantumWedge γ W M := S.hLaw
  have hMp : IsProbabilityMeasure M := hwedge.1
  have hfin : ∀ N, diskHeightLaw γ W N → BeadCounts M N →
      ∀ s (ε : ℝ≥0∞), 0 < ε → N {f | ε < beadLen γ s f} < ⊤ := by
    intro N hN hc s ε hε
    have := ((hdisk γ W S.hγ S.hW).2.2.2 N hN).1
    exact long_shore_lt_top hc S.hq s hε
  obtain ⟨N, hN, hcnt, htot⟩ := bead_compensation_totals hwedge hfin hLib
  obtain ⟨c, hc, hwin⟩ := hBW γ W S.hγ S.hW N hN (hfin N hN hcnt)
  have : SFinite N := sfinite_of_diskHeightLaw hN
  obtain ⟨m, C, hm, hC, hb⟩ := markLen_bounds S.hq.1 S.hq.2.2.2
  refine ⟨m * c / 2, C * c / 2, by positivity, by positivity, ?_⟩
  have hδ0 : Tendsto (fun r => Real.exp (-γ * r / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun r : ℝ => r * (γ / 2)) atTop atTop :=
      tendsto_id.atTop_mul_const (half_pos S.hγ.1)
    exact (tendsto_neg_atTop_atBot.comp h1).congr fun r => by simp only [Function.comp]; ring
  filter_upwards [hδ0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with r hr
  set δ := Real.exp (-γ * r / 2) with hd
  have hδ : 0 < δ := Real.exp_pos _
  set A : Set (ℝ × Fld quantumStrip) := Icc (1 : ℝ) 2 ×ˢ beadWindow γ δ with hAdef
  have hA : MeasurableSet A := measurableSet_Icc.prod (measurableSet_beadWindow γ δ)
  obtain ⟨m₀, hm₀⟩ := ENNReal.exists_inv_nat_lt
    (a := ENNReal.ofReal (4 * δ)) (by rw [Ne, ENNReal.ofReal_eq_zero]; linarith)
  have hAm : A ⊆ piece γ m₀ := by
    intro x hx
    refine ⟨⟨zero_le_one.trans hx.1.1, hx.1.2⟩, Or.inl ?_⟩
    have h1 : 4 * δ < (beadLen γ .left x.2).toReal := (lt_div_iff₀ hδ).1 hx.2.1.1
    have h2 : ENNReal.ofReal (4 * δ) < beadLen γ .left x.2 :=
      ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by linarith) h1)).2 h1).trans_le
        ENNReal.ofReal_toReal_le
    exact lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) (hm₀.trans h2)
  -- the two sides of the compensation identity
  set φ : ℝ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ := fun y => markLen δ (y.2.1.toReal, y.2.2.toReal) with hφd
  have hφ : Measurable φ := (measurable_markLen δ).comp
    ((measurable_snd.fst.ennreal_toReal).prodMk measurable_snd.snd.ennreal_toReal)
  have key := htot m₀ A hA hAm φ hφ
  have hIA : (volume.restrict (Ioi (0 : ℝ))).prod N A =
      ENNReal.ofReal (δ ^ (2 * W / γ ^ 2 - 1) * c) := by
    rw [hAdef, Measure.prod_prod, hwin δ hδ, Measure.restrict_apply measurableSet_Icc,
      show Icc (1 : ℝ) 2 ∩ Ioi 0 = Icc (1 : ℝ) 2 from inter_eq_left.2
        (fun t (ht : t ∈ Icc (1 : ℝ) 2) => show (0 : ℝ) < t from lt_of_lt_of_le one_pos ht.1),
      Real.volume_Icc]
    norm_num
  have hlaw : ∀ t ∈ Icc (1 : ℝ) 2, ∫⁻ E, φ (t, totals γ E t) ∂M =
      ∫⁻ z, markLen δ z ∂weight volume (q t) := by
    intro t ht
    have h1 := S.hq.2.1 t (lt_of_lt_of_le one_pos ht.1)
    rw [← h1.2, lintegral_map' (measurable_markLen δ).aemeasurable h1.1]
    rfl
  -- the left side is the probability of the event
  have hfinR : IsFiniteMeasure R := by
    refine ⟨?_⟩
    have h1 := measure_univ (μ := M)
    rw [hM, Measure.map_apply_of_aemeasurable S.hD .univ, preimage_univ] at h1
    rw [h1]; exact ENNReal.one_lt_top
  set U := volume.restrict (Icc (1 : ℝ) 2) with hU
  have hUn : normalize U = U := by
    have : U univ = 1 := by
      rw [hU, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
    unfold normalize; rw [this, inv_one, one_smul]
  set D' := S.hD.mk D with hD'
  have hD'm : Measurable D' := S.hD.measurable_mk
  have hMD : M = R.map D' := Measure.map_congr S.hD.ae_eq_mk
  set T : BeadSequence → ℕ → Set ℝ := fun E n =>
    {ℓ | beadPoint E n ∈ A ∧ beadTotals γ E (Ioo 0 (E n).1) ∈ markBox δ ℓ} with hT
  set SS : Set (BeadSequence × ℝ) := ⋃ n, {p | p.2 ∈ T p.1 n} with hSS
  have hbt : ∀ n, Measurable fun E : BeadSequence => beadTotals γ E (Ioo 0 (E n).1) := by
    intro n
    have h1 : Measurable fun E : BeadSequence => totals γ E (E n).1 :=
      (measurable_totals γ).comp ((measurable_beadPoint n).fst.prodMk measurable_id)
    exact h1.fst.ennreal_toReal.prodMk h1.snd.ennreal_toReal
  have hTm : ∀ n, MeasurableSet {p : BeadSequence × ℝ | p.2 ∈ T p.1 n} := by
    intro n
    have h1 : Measurable fun p : BeadSequence × ℝ => beadPoint p.1 n :=
      (measurable_beadPoint n).comp measurable_fst
    have h2 : Measurable fun p : BeadSequence × ℝ =>
        (beadTotals γ p.1 (Ioo 0 (p.1 n).1), p.2) :=
      ((hbt n).comp measurable_fst).prodMk measurable_snd
    exact (h1 hA).inter (h2 (measurableSet_markBox δ))
  have hSSm : MeasurableSet SS := MeasurableSet.iUnion hTm
  have hev : marked γ W P (event γ r D) = (M.prod U) SS := by
    have hmk : marked γ W P = R.prod U := by unfold marked; rw [← hR, hUn]
    have h1 : (R.prod U) (event γ r D) = (R.prod U) (Prod.map D' id ⁻¹' SS) := by
      refine measure_congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae S.hD.ae_eq_mk] with x hx
      refine propext ?_
      change smallBead γ r (D x.1) x.2 ↔ (D' x.1, x.2) ∈ SS
      rw [hx, hSS, mem_iUnion]
      exact exists_congr fun n => beadAt_iff γ r x.2 (D' x.1) n
    rw [hmk, h1, ← Measure.map_apply (hD'm.prodMap measurable_id) hSSm,
      ← Measure.map_prod_map R U hD'm measurable_id, Measure.map_id, ← hMD]
  have hsum : (M.prod U) SS =
      ∫⁻ E, ∑' n, A.indicator (fun x => φ (x.1, totals γ E x.1)) (beadPoint E n) ∂M := by
    rw [Measure.prod_apply hSSm]
    refine lintegral_congr_ae ?_
    obtain ⟨_, _, _, hinj, -⟩ := hwedge
    filter_upwards [hinj] with E hE
    have hm : ∀ n, MeasurableSet (T E n) := fun n => measurable_prodMk_left (hTm n)
    have e1 : Prod.mk E ⁻¹' SS = ⋃ n, T E n := by
      ext ℓ; simp [hSS]
    have hd : Pairwise (Function.onFun Disjoint fun n => T E n ∩ Icc (1 : ℝ) 2) := by
      intro n k hnk
      refine disjoint_left.2 fun ℓ h1 h2 => hnk ?_
      exact beadAt_unique (zero_le_one.trans h1.2.1) hE.1
        ((beadAt_iff γ r ℓ E n).2 h1.1) ((beadAt_iff γ r ℓ E k).2 h2.1)
    rw [e1, hU, Measure.restrict_apply (MeasurableSet.iUnion hm), iUnion_inter,
      measure_iUnion hd fun n => (hm n).inter measurableSet_Icc]
    refine tsum_congr fun n => ?_
    rw [← Measure.restrict_apply (hm n)]
    by_cases h1 : beadPoint E n ∈ A
    · rw [indicator_of_mem h1]
      have : T E n = {ℓ | beadTotals γ E (Ioo 0 (E n).1) ∈ markBox δ ℓ} := by
        ext ℓ; simp [hT, h1]
      rw [this]
      rfl
    · rw [indicator_of_notMem h1]
      have : T E n = ∅ := by
        ext ℓ; simp [hT, h1]
      rw [this, measure_empty]
  have hbounds : ENNReal.ofReal (m * (δ ^ 2 / 2)) * ENNReal.ofReal (δ ^ (2 * W / γ ^ 2 - 1) * c) ≤
        marked γ W P (event γ r D) ∧
      marked γ W P (event γ r D) ≤
        ENNReal.ofReal (C * (δ ^ 2 / 2)) * ENNReal.ofReal (δ ^ (2 * W / γ ^ 2 - 1) * c) := by
    rw [hev, hsum, key, ← hIA, ← setLIntegral_const, ← setLIntegral_const]
    constructor
    · refine lintegral_mono_ae ((ae_restrict_mem hA).mono fun x hx => ?_)
      rw [hlaw x.1 hx.1]
      exact (hb x.1 hx.1 δ hδ hr).1
    · refine lintegral_mono_ae ((ae_restrict_mem hA).mono fun x hx => ?_)
      rw [hlaw x.1 hx.1]
      exact (hb x.1 hx.1 δ hδ hr).2
  have hpow : δ ^ (1 + 2 * W / γ ^ 2) = δ ^ 2 * δ ^ (2 * W / γ ^ 2 - 1) := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]; congr 1; push_cast; ring
  have he : 0 < δ ^ (2 * W / γ ^ 2 - 1) := Real.rpow_pos_of_pos hδ _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hbounds
  have htop : marked γ W P (event γ r D) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbounds.2
  constructor
  · have h1 := (ENNReal.ofReal_le_iff_le_toReal htop).1 hbounds.1
    refine le_of_eq_of_le ?_ h1
    rw [hpow]; ring
  · have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hbounds.2
    refine h1.trans_eq ?_
    rw [hpow]; ring

end IGBlueprint.N765
