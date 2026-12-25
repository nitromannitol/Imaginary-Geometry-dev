import Mathlib
import IGBlueprint.Lib.N76_1

/-!
# A2, part A: vague limits of sequences of measures on an open set

`Vg U m μ` is the body of `QuantumZipper.IsVagueLimitOn`, `IsVagueLimitOnR` (and of the limit in `dyadicVague`) on any proper metric
space. Uniqueness, restriction to a smaller open set, gluing over a countable cover (`Vg.glue`), and the passage of a continuous
factor to the limit (`Vg.weyl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S03A2

variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

def Vg (U : Set X) (m : ℕ → Measure X) (μ : Measure X) : Prop :=
  μ Uᶜ = 0 ∧ (∀ K, IsCompact K → K ⊆ U → μ K < ⊤) ∧
    ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → Tendsto (fun k => ∫ z, f z ∂(m k)) atTop (𝓝 (∫ z, f z ∂μ))

/-- Finite on compact sets, for large indices. -/
def LocFin (U : Set X) (m : ℕ → Measure X) : Prop := ∀ K, IsCompact K → K ⊆ U → ∀ᶠ j in atTop, m j K < ⊤

variable {U V : Set X} {m m' : ℕ → Measure X} {μ ν : Measure X}

theorem Vg.unique (hU : IsOpen U) (h : Vg U m μ) (h' : Vg U m ν) : μ = ν := by
  refine IGBlueprint.Lib.N76_1.vague_unique hU (m := fun _ => μ) ⟨h.1, fun B hB hc => h.2.1 B hc hB, fun f _ _ _ => tendsto_const_nhds⟩
    ⟨h'.1, fun B hB hc => h'.2.1 B hc hB, fun f hf hfc hfD => ?_⟩
  rw [← tendsto_nhds_unique (h.2.2 f hf hfc hfD) (h'.2.2 f hf hfc hfD)]
  exact tendsto_const_nhds

theorem integral_restrict_tsupport {f : X → ℝ} {K : Set X} (hK : tsupport f ⊆ K) (μ : Measure X) :
    ∫ x in K, f x ∂μ = ∫ x, f x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => image_eq_zero_of_notMem_tsupport fun h => hx (hK h)

theorem Vg.restrict (h : Vg U m μ) (hV : IsOpen V) (hVU : V ⊆ U) : Vg V m (μ.restrict V) := by
  refine ⟨?_, fun K hK hKV => (Measure.restrict_apply_le _ _).trans_lt (h.2.1 K hK (hKV.trans hVU)), fun f hf hfc hfV => ?_⟩
  · rw [Measure.restrict_apply hV.measurableSet.compl]; simp
  · rw [integral_restrict_tsupport hfV]
    exact h.2.2 f hf hfc (hfV.trans hVU)

theorem Vg.congr (h : Vg U m μ) (he : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ j in atTop, (m j).restrict K = (m' j).restrict K) :
    Vg U m' μ := by
  refine ⟨h.1, h.2.1, fun f hf hfc hfU => (h.2.2 f hf hfc hfU).congr' ?_⟩
  filter_upwards [he _ hfc.isCompact hfU] with j hj
  rw [← integral_restrict_tsupport subset_rfl (m j), hj, integral_restrict_tsupport subset_rfl]

theorem integrable_cc {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {μ : Measure X} {K : Set X}
    (hKf : tsupport f ⊆ K) (h : μ K < ⊤) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  have h1 : IntegrableOn f K μ :=
    Measure.integrableOn_of_bounded h.ne hf.aestronglyMeasurable (ae_of_all _ hC)
  exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport f).trans hKf)).1 h1

/-! ## Gluing -/

theorem Vg.compat {V' : Set X} (hV : IsOpen V) (hV' : IsOpen V') (h : Vg V m μ) (h' : Vg V' m ν) :
    μ.restrict (V ∩ V') = ν.restrict (V ∩ V') :=
  (h.restrict (hV.inter hV') inter_subset_left).unique (hV.inter hV') (h'.restrict (hV.inter hV') inter_subset_right)

/-- The glued measure. -/
def glued (V : ℕ → Set X) (μ : ℕ → Measure X) : Measure X := Measure.sum fun i => (μ i).restrict (disjointed V i)

theorem glued_restrict {V : ℕ → Set X} {μ : ℕ → Measure X} (hV : ∀ i, IsOpen (V i)) (h : ∀ i, Vg (V i) m (μ i)) (i : ℕ) :
    (glued V μ).restrict (V i) = μ i := by
  have hD : ∀ k, MeasurableSet (disjointed V k) := fun k => MeasurableSet.disjointed (fun n => (hV n).measurableSet) k
  ext B hB
  have hBV := hB.inter (hV i).measurableSet
  rw [Measure.restrict_apply hB, glued, Measure.sum_apply _ hBV]
  have e : ∀ k, (μ k).restrict (disjointed V k) (B ∩ V i) = μ i (B ∩ V i ∩ disjointed V k) := fun k => by
    rw [Measure.restrict_apply hBV]
    have h1 := (h k).compat (hV k) (hV i) (h i)
    have h2 := congrArg (fun ρ : Measure X => ρ (B ∩ V i ∩ disjointed V k)) h1
    have h3 : B ∩ V i ∩ disjointed V k ⊆ V k ∩ V i := fun x hx => ⟨disjointed_subset V k hx.2, hx.1.2⟩
    simp only [Measure.restrict_apply (hBV.inter (hD k)), inter_eq_left.2 h3] at h2
    exact h2
  simp only [e]
  rw [← measure_iUnion (fun a b hab => ((disjoint_disjointed V) hab).mono inter_subset_right inter_subset_right)
    (fun k => hBV.inter (hD k)), ← inter_iUnion, iUnion_disjointed,
    inter_eq_left.2 (inter_subset_right.trans (subset_iUnion V i))]
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc μ i B ≤ μ i (B ∩ V i ∪ (V i)ᶜ) := measure_mono fun x hx => by
        by_cases h : x ∈ V i
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
    _ ≤ μ i (B ∩ V i) + μ i (V i)ᶜ := measure_union_le _ _
    _ = μ i (B ∩ V i) := by rw [(h i).1, add_zero]

/-- **Gluing.** Local vague limits on a countable open cover are the restrictions of one vague limit. -/
theorem Vg.glue {V : ℕ → Set X} {μ : ℕ → Measure X} (hV : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ U) (hUV : U ⊆ ⋃ i, V i)
    (hm : LocFin U m) (h : ∀ i, Vg (V i) m (μ i)) : Vg U m (glued V μ) := by
  have hr := glued_restrict hV h
  have hcov : ∀ K : Set X, IsCompact K → K ⊆ U → ∃ t : Finset ℕ, K ⊆ ⋃ i ∈ t, V i := fun K hK hKU =>
    hK.elim_finite_subcover V hV (hKU.trans hUV)
  refine ⟨?_, fun K hK hKU => ?_, fun f hf hfc hfU => ?_⟩
  · have hU : MeasurableSet U := by
      rw [subset_antisymm hUV (iUnion_subset hVU)]; exact (isOpen_iUnion hV).measurableSet
    rw [glued, Measure.sum_apply _ hU.compl, ENNReal.tsum_eq_zero]
    exact fun i => le_antisymm ((Measure.restrict_apply_le _ _).trans ((measure_mono (compl_subset_compl.2 (hVU i))).trans_eq (h i).1)) zero_le
  · obtain ⟨t, ht⟩ := hcov K hK hKU
    obtain ⟨L, hL, hLV, rfl⟩ := hK.finite_compact_cover t V (fun i _ => hV i) ht
    refine (measure_biUnion_finset_le t L).trans_lt (ENNReal.sum_lt_top.2 fun i _ => ?_)
    have h1 := (h i).2.1 (L i) (hL i) (hLV i)
    rwa [← hr i, Measure.restrict_eq_self _ (hLV i)] at h1
  · obtain ⟨t, ht⟩ := hcov _ hfc.isCompact hfU
    obtain ⟨n, hn⟩ := t.exists_nat_subset_range
    have ht' : tsupport f ⊆ ⋃ i : Fin n, V i := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, Finset.mem_range.1 (hn hi)⟩, hxi⟩
    obtain ⟨χ, hχs, hχ1, -, hχc⟩ := exists_continuous_sum_one_of_isOpen_isCompact (fun i : Fin n => hV i) hfc.isCompact ht'
    have hs : ∀ i, tsupport (fun x => χ i x * f x) ⊆ V i := fun i => (tsupport_mul_subset_left).trans (hχs i)
    have hs' : ∀ i, tsupport (fun x => χ i x * f x) ⊆ tsupport f := fun i => tsupport_mul_subset_right
    have hc : ∀ i, Continuous fun x => χ i x * f x := fun i => (χ i).continuous.mul hf
    have hcc : ∀ i, HasCompactSupport fun x => χ i x * f x := fun i => hfc.mul_left
    have hsum : ∀ x, f x = ∑ i, χ i x * f x := fun x => by
      by_cases hx : x ∈ tsupport f
      · have := hχ1 hx
        simp only [Finset.sum_apply, Pi.one_apply] at this
        rw [← Finset.sum_mul, this, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hint : ∀ ρ : Measure X, ρ (tsupport f) < ⊤ → ∫ x, f x ∂ρ = ∑ i, ∫ x, χ i x * f x ∂ρ := fun ρ hρ => by
      rw [← integral_finsetSum _ fun i _ => integrable_cc (hc i) (hcc i) (hs' i) hρ]
      exact integral_congr_ae (ae_of_all _ hsum)
    have hfin : glued V μ (tsupport f) < ⊤ := by
      obtain ⟨L, hL, hLV, hLe⟩ := hfc.isCompact.finite_compact_cover t V (fun i _ => hV i) ht
      rw [hLe]
      refine (measure_biUnion_finset_le t L).trans_lt (ENNReal.sum_lt_top.2 fun i _ => ?_)
      have h1 := (h i).2.1 (L i) (hL i) (hLV i)
      rwa [← hr i, Measure.restrict_eq_self _ (hLV i)] at h1
    rw [hint _ hfin]
    have hlim : Tendsto (fun j => ∑ i : Fin n, ∫ x, χ i x * f x ∂(m j)) atTop (𝓝 (∑ i : Fin n, ∫ x, χ i x * f x ∂glued V μ)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      rw [← integral_restrict_tsupport (hs i) (glued V μ), hr i]
      exact (h i).2.2 _ (hc i) (hcc i) (hs i)
    refine hlim.congr' ?_
    filter_upwards [hm _ hfc.isCompact hfU] with j hj using (hint _ hj).symm

/-! ## A continuous factor -/

/-- The approximants `m'` have the density `D' ≈ w D` where `m` has the density `D`, uniformly on compact sets. -/
def Near (U : Set X) (w : X → ℝ) (ρ : Measure X) (m m' : ℕ → Measure X) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → ∀ ε > 0, ∀ᶠ j in atTop, ∃ D D' : X → ℝ, Measurable D ∧ Measurable D' ∧ (∀ x, 0 ≤ D x) ∧ (∀ x, 0 ≤ D' x) ∧
    (m j).restrict K = (ρ.restrict K).withDensity (fun x => ENNReal.ofReal (D x)) ∧
    (m' j).restrict K = (ρ.restrict K).withDensity (fun x => ENNReal.ofReal (D' x)) ∧
    ∀ᵐ x ∂ρ, x ∈ K → |D' x - w x * D x| ≤ ε * D x

theorem integral_dens {ρ : Measure X} {D : X → ℝ} (hD : Measurable D) (h0 : ∀ x, 0 ≤ D x) (f : X → ℝ) :
    ∫ x, f x ∂ρ.withDensity (fun x => ENNReal.ofReal (D x)) = ∫ x, D x * f x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [ENNReal.toReal_ofReal (h0 x)])

theorem continuous_mul_supp {f w : X → ℝ} (hf : Continuous f) (hU : IsOpen U) (hfU : tsupport f ⊆ U) (hw : ContinuousOn w U) :
    Continuous fun x => w x * f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hw.continuousAt (hU.mem_nhds hx)).mul hf.continuousAt
  · have h1 : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hx (hfU h)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h1] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

theorem Vg.weyl (hU : IsOpen U) {w : X → ℝ} (hw : ContinuousOn w U) (hw0 : ∀ x, 0 ≤ w x) {ρ : Measure X} (h : Vg U m μ)
    (hm : LocFin U m) (H : Near U w ρ m m') : Vg U m' (μ.withDensity fun x => ENNReal.ofReal (w x)) := by
  have hμU : μ.restrict U = μ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact h.1)
  have hwm : AEMeasurable w μ := by rw [← hμU]; exact hw.aemeasurable hU.measurableSet
  refine ⟨withDensity_absolutelyContinuous _ _ h.1, fun K hK hKU => ?_, fun f hf hfc hfU => ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKU)
    rw [withDensity_apply _ hK.measurableSet]
    refine (setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x hx))).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.2.1 K hK hKU)
  · have hFc := continuous_mul_supp hf hU hfU hw
    have hFs : tsupport (fun x => w x * f x) ⊆ tsupport f := tsupport_mul_subset_right
    have hFcc : HasCompactSupport fun x => w x * f x := hfc.mul_left
    have hF := h.2.2 _ hFc hFcc (hFs.trans hfU)
    have habs : tsupport (fun x => |f x|) ⊆ tsupport f :=
      closure_mono fun x hx => by simpa using hx
    have hacc : HasCompactSupport fun x => |f x| := hfc.isCompact.of_isClosed_subset (isClosed_tsupport _) habs
    have hA := h.2.2 _ hf.abs hacc (habs.trans hfU)
    set A := ∫ x, |f x| ∂μ with hAdef
    have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
    have e1 : ∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (w x)) = ∫ x, w x * f x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hwm.ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [ENNReal.toReal_ofReal (hw0 x)])
    rw [e1]
    have hz : Tendsto (fun j => ∫ x, f x ∂(m' j) - ∫ x, w x * f x ∂(m j)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      set δ := ε / (2 * (A + 1)) with hδ
      have hδ0 : 0 < δ := by positivity
      filter_upwards [H _ hfc.isCompact hfU δ hδ0, hm _ hfc.isCompact hfU, hA.eventually (gt_mem_nhds (lt_add_one A))]
        with j ⟨D, D', hD, hD', h0, h0', hDe, hDe', hle⟩ hj hAj
      set K := tsupport f with hK
      have hKm : MeasurableSet K := (isClosed_tsupport f).measurableSet
      have hDi : Integrable D (ρ.restrict K) := by
        refine ⟨hD.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hDe,
          Measure.restrict_apply_univ]
        exact hj
      obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
      have hDa : Integrable (fun x => D x * |f x|) (ρ.restrict K) :=
        hDi.mul_bdd (c := C) hf.abs.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hC x)
      obtain ⟨C', hC'⟩ := hFcc.exists_bound_of_continuous hFc
      have hDw : Integrable (fun x => D x * (w x * f x)) (ρ.restrict K) :=
        hDi.mul_bdd (c := C') hFc.aestronglyMeasurable (ae_of_all _ hC')
      have hle' : ∀ᵐ x ∂ρ.restrict K, ‖D' x * f x - D x * (w x * f x)‖ ≤ δ * (D x * |f x|) := by
        filter_upwards [(ae_restrict_iff' hKm).2 hle] with x hx
        rw [show D' x * f x - D x * (w x * f x) = (D' x - w x * D x) * f x by ring, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      have hd : Integrable (fun x => D' x * f x - D x * (w x * f x)) (ρ.restrict K) :=
        (hDa.const_mul δ).mono' ((hD'.mul hf.measurable).sub (hD.mul hFc.measurable)).aestronglyMeasurable hle'
      have hD'f : Integrable (fun x => D' x * f x) (ρ.restrict K) := (hd.add hDw).congr (ae_of_all _ fun x => by simp)
      rw [dist_zero_right, ← integral_restrict_tsupport (K := K) subset_rfl (m' j), ← integral_restrict_tsupport (K := K) hFs (m j),
        hDe, hDe', integral_dens hD h0, integral_dens hD' h0', ← integral_sub hD'f hDw]
      refine (norm_integral_le_of_norm_le (hDa.const_mul δ) hle').trans_lt ?_
      rw [integral_const_mul, ← integral_dens hD h0, ← hDe, integral_restrict_tsupport habs]
      calc δ * ∫ x, |f x| ∂(m j) ≤ δ * (A + 1) := mul_le_mul_of_nonneg_left hAj.le hδ0.le
        _ = ε / 2 := by rw [hδ]; field_simp
        _ < ε := half_lt_self hε
    simpa using hz.add hF

end MoT.S03A2
