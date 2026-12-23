import IGBlueprint.Lib.N11_3FinCtgB
import IGBlueprint.Lib.N11_1RepAsmC
import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1FinOne
import IGBlueprint.Lib.N11_1FinStp
import IGBlueprint.Lib.N11_1FinFin
import IGBlueprint.Lib.N11_1FinCap
import IGBlueprint.Lib.N11_1RepConv
import IGBlueprint.Lib.N11_1RepRead
import IGBlueprint.Lib.N11_1RepNear
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! # Node 11.3: contiguity of the laws in the gates

`ctg_row`: finitely many tests are enough. `exists_ctg`: the version of `N11_1RepNear.exists_af` for `Ctg`. `contig`: the law of
the field in the gates given a record is contiguous to the law before the curve, with a constant which depends only on
the parameters. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
open InteractingSLE.LocalExt
open IGBlueprint.Lib.N11_1FinAff (Gs)
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinDec (Van mb)
open IGBlueprint.Lib.N11_1FinCap (Mv)

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_1RepNear

variable {n : ℕ}

/-- **It is enough to look at finitely many tests.** -/
theorem ctg_row {Q Q' : Measure (Row n)} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {c : ℝ}
    (h : ∀ (N : ℕ) (x : Fin N → Fin n × Test slab), Ctg c (Q.map (vals x)) (Q'.map (vals x))) : Ctg c Q Q' := by
  intro L K hL hK A hA
  set F : ℕ → MeasurableSpace (Row n) := fun m => MeasurableSpace.comap (vals (ix n m)) inferInstance with hF
  set C : Set (Set (Row n)) := {s | ∃ m, MeasurableSet[F m] s} with hC
  have hmono : Monotone F := fun m m' hm => by
    refine measurable_iff_comap_le.1 ?_
    exact @measurable_pi_iff _ _ _ (MeasurableSpace.comap (vals (ix n m')) inferInstance) _ _ |>.2
      fun a => ix_meas (n := n) (m := m') _ _ ((finProdFinEquiv.symm a).2.2.trans_le hm)
  have hsup : ⨆ m, F m = (inferInstance : MeasurableSpace (Row n)) := by
    refine le_antisymm (iSup_le fun m => (measurable_vals _).comap_le) ?_
    refine iSup_le fun i => ?_
    rw [LQGMetric.distOn_measurableSpace_eq_comap, MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    refine @measurable_pi_iff _ _ _ (⨆ m, MeasurableSpace.comap (vals (ix n m)) inferInstance) _ _ |>.2
      fun j => ?_
    have h3 := ix_meas (n := n) (m := Nat.pair j.1 j.2 + 1) i (Nat.pair j.1 j.2) (Nat.lt_succ_self _)
    rw [Nat.unpair_pair] at h3
    exact h3.mono (le_iSup (fun m => MeasurableSpace.comap (vals (ix n m)) inferInstance) _) le_rfl
  have hle : ∀ m, F m ≤ (inferInstance : MeasurableSpace (Row n)) := fun m => (measurable_vals _).comap_le
  have hgen : (inferInstance : MeasurableSpace (Row n)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s ⟨m, hs⟩ => hle m s hs)
    rw [← hsup]
    exact iSup_le fun m s hs => MeasurableSpace.measurableSet_generateFrom ⟨m, hs⟩
  have hring : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty _ (F 0)⟩, fun s t ⟨a, ha⟩ ⟨b, hb⟩ => ?_, fun s t ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    · exact ⟨max a b, @MeasurableSet.union _ (F (max a b)) _ _ (hmono (le_max_left a b) _ ha) (hmono (le_max_right a b) _ hb)⟩
    · exact ⟨max a b, @MeasurableSet.diff _ (F (max a b)) _ _ (hmono (le_max_left a b) _ ha) (hmono (le_max_right a b) _ hb)⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hK1 : 0 < 1 + K := by linarith
  have hd : (0 : ℝ≥0∞) < ε / ENNReal.ofReal (1 + K) :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofReal_ne_top
  obtain ⟨B, ⟨m, hB⟩, hAB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := Q + Q') hring
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 ⟨0, @MeasurableSet.univ _ (F 0)⟩, by simp⟩ hgen hA hd
  obtain ⟨B', hB', rfl⟩ := hB
  set D := symmDiff (vals (ix n m) ⁻¹' B') A with hD
  have h1 := h _ (ix n m) L K hL hK B' hB'
  rw [Measure.map_apply (measurable_vals _) hB', Measure.map_apply (measurable_vals _) hB'] at h1
  have h2 : Q' A ≤ Q' (vals (ix n m) ⁻¹' B') + Q' D := (measure_mono fun x hx => by
    by_cases hx' : x ∈ vals (ix n m) ⁻¹' B'
    · exact Or.inl hx'
    · exact Or.inr (Or.inr ⟨hx, hx'⟩)).trans (measure_union_le _ _)
  have h3 : Q (vals (ix n m) ⁻¹' B') ≤ Q A + Q D := (measure_mono fun x hx => by
    by_cases hx' : x ∈ A
    · exact Or.inl hx'
    · exact Or.inr (Or.inl ⟨hx, hx'⟩)).trans (measure_union_le _ _)
  have h4 : ENNReal.ofReal K * Q D + Q' D ≤ ε := by
    have h5 : ENNReal.ofReal K * Q D + Q' D ≤ ENNReal.ofReal (1 + K) * (Q + Q') D := by
      rw [Measure.add_apply, mul_add]
      refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _) (le_mul_of_one_le_left (zero_le) ?_)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine h5.trans ((mul_le_mul_right hAB.le _).trans ?_)
    rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 hK1).ne' ENNReal.ofReal_ne_top]
  calc Q' A ≤ _ := h2.trans (add_le_add_left h1 _)
    _ ≤ ENNReal.ofReal (c / L) + ENNReal.ofReal (Real.exp L / K) + ENNReal.ofReal K * (Q A + Q D) + Q' D := by gcongr
    _ = ENNReal.ofReal (c / L) + ENNReal.ofReal (Real.exp L / K) + ENNReal.ofReal K * Q A + (ENNReal.ofReal K * Q D + Q' D) := by
        rw [mul_add]; ring
    _ ≤ _ := by gcongr

variable {N : ℕ} {D D' V : Set ℂ}

/-- **Two Gaussian vectors.** -/
theorem ctg_span {Q Q' : Measure (Fin N → ℝ)} {g : Fin N → HTest} (hV : IsOpen V) (hD : IsOpen D)
    (hD' : IsOpen D') (hDH : D ⊆ QuantumZipper.H) (hDH' : D' ⊆ QuantumZipper.H) (hVD : V ⊆ D) (hVD' : V ⊆ D')
    (hg : ∀ a, tsupport (g a) ⊆ V) {μ μ' : Fin N → ℝ}
    (hQ : Gs Q μ fun v => greenCov D (Lam g v) (Lam g v))
    (hQ' : Gs Q' μ' fun v => greenCov D' (Lam g v) (Lam g v)) {τ τ' d : ℝ} (hd : 0 ≤ d)
    (hτ : ∀ (r : ℕ) (Φ : Fin r → HTest), (∀ i, ∃ v, Φ i = Lam g v) →
      (∀ i j, greenCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
      ∑ i, (greenCov D (Φ i) (Φ i) - greenCov V (Φ i) (Φ i)) ≤ τ)
    (hτ' : ∀ (r : ℕ) (Φ : Fin r → HTest), (∀ i, ∃ v, Φ i = Lam g v) →
      (∀ i j, greenCov V (Φ i) (Φ j) = if i = j then 1 else 0) →
      ∑ i, (greenCov D' (Φ i) (Φ i) - greenCov V (Φ i) (Φ i)) ≤ τ')
    (hm : ∀ v, (∑ j, v j * (μ j - μ' j)) ^ 2 ≤ d * greenCov V (Lam g v) (Lam g v)) :
    Ctg (τ + τ' + d) Q Q' := by
  have hVH := hVD.trans hDH
  have hk : ∀ {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (v w : Fin N → ℝ),
      cvf hD hDH g v w = cvf hD hDH g w v := fun hD hDH v w => zeroGFFTestCov_comm hD hDH _ _
  have hz : ∀ v, cvf hV hVH g v v = 0 → Lam g v = 0 := fun v h => zero_of_cov hV hVH (Lam_supp hg v) h
  have hz0 : ∀ {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H), greenCov D (0 : HTest) (0 : HTest) = 0 :=
    fun hD hDH => by
      have := zeroGFFTestCov_smul_left hD hDH 0 (0 : HTest) 0
      rwa [zero_smul, zero_mul] at this
  refine gauss_ctg (cvf hV hVH g) (cvf hD hDH g - cvf hV hVH g) (cvf hD' hDH' g - cvf hV hVH g)
    (m := μ) (m' := μ') (hk hV hVH) (fun v w => ?_) (fun v w => ?_)
    (fun v => InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hV hVH _) (fun v => ?_) (fun v => ?_) ?_ ?_
    (fun v hv => ?_) hd (fun r v ho => ?_) (fun r v ho => ?_) hm
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hk hD hDH v w,
      hk hV hVH v w]
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, hk hD' hDH' v w,
      hk hV hVH v w]
  · exact sub_nonneg.2 (N11_1FinRec.cov_mono hD hDH hV hVD _)
  · exact sub_nonneg.2 (N11_1FinRec.cov_mono hD' hDH' hV hVD' _)
  · convert hQ using 2 with v
    simp only [LinearMap.sub_apply, cvf_apply]; ring
  · convert hQ' using 2 with v
    simp only [LinearMap.sub_apply, cvf_apply]; ring
  · have h0 := hz v hv
    constructor
    · simp only [LinearMap.sub_apply, cvf_apply, h0, hz0 hD hDH, hz0 hV hVH, sub_self]
    · simp only [LinearMap.sub_apply, cvf_apply, h0, hz0 hD' hDH', hz0 hV hVH, sub_self]
  · exact hτ r (fun i => Lam g (v i)) (fun i => ⟨_, rfl⟩) ho
  · exact hτ' r (fun i => Lam g (v i)) (fun i => ⟨_, rfl⟩) ho

variable {P P' : Partition n} {B δ k : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

end IGBlueprint.Lib.N11_3Fin
