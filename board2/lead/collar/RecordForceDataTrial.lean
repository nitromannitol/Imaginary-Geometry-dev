import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1ProtectedChartGeometry

/-! A protected record has continuous adapted retained force paths and
an adapted continuous omitted-force drift up to its closed horizon. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.MartChar.RealFlow

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    {w : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {nL nR mL mR : ℕ}

theorem record_force_data (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) {a l r : ℝ} (hl : l<0) (hr : 0<r)
    {K : Set ℂ} {φ : ℂ → ℂ}
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K φ)
    (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (hL : ∀ i, xL (eL i)∈Icc l 0) (hR : ∀ i, xR (eR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range eL → xL i≤l) (hRo : ∀ i, i∉range eR → r≤xR i) :
    let X := fun t : ℝ => fun ω => retainedRecordForces xL xR eL eR (w · ω) t.toNNReal
    let R := fun t : ℝ => fun ω => remoteRecordDrift xL ρL xR ρR eL eR (w · ω) t.toNNReal
    (∀ i, Adapted F (fun t : ℝ≥0 => fun ω => X t ω i)) ∧
    (∀ ω i, Continuous (fun t => X t ω i)) ∧
    (∀ ω i t, t∈Icc 0 (σ ω:ℝ) →
      X t ω i∈Icc (gmap (fun u : ℝ => w u.toNNReal ω) t l).re (gmap (fun u : ℝ => w u.toNNReal ω) t r).re) ∧
    Adapted F (fun t : ℝ≥0 => R t) ∧ (∀ ω, ContinuousOn (R · ω) (Icc 0 (σ ω:ℝ))) ∧
    (∀ ω t, t∈Icc 0 (σ ω:ℝ) → ∀ i, i∉range eL → w t.toNNReal ω≠recordLeft (xL i) (w · ω) t.toNNReal) ∧
    (∀ ω t, t∈Icc 0 (σ ω:ℝ) → ∀ i, i∉range eR → w t.toNNReal ω≠recordRight (xR i) (w · ω) t.toNNReal) := by
  classical
  intro X R
  have hreal (ω : Ω) : Continuous (fun t : ℝ => w t.toNNReal ω) := (hc ω).comp continuous_real_toNNReal
  have hf (ω : Ω) := canonical_force_bounds (hreal ω) (by simpa using h0 ω) (σ ω).coe_nonneg hl hr
    (p ω).leftFlow (p ω).rightFlow
  have hXe (t : ℝ≥0) (ω : Ω) : X t ω=retainedRecordForces xL xR eL eR (w · ω) t := by
    simp [X,Real.toNNReal_coe]
  have hLe (ω : Ω) (t : ℝ) (ht : 0≤t) (i : Fin nL) :
      recordLeft (xL i) (w · ω) t.toNNReal =
        -rightImg (fun u : ℝ => -w u.toNNReal ω) (-xL i) t := by
    unfold recordLeft
    rw [Real.coe_toNNReal _ ht]
    rfl
  have hRe (ω : Ω) (t : ℝ) (ht : 0≤t) (i : Fin nR) :
      recordRight (xR i) (w · ω) t.toNNReal =
        rightImg (fun u : ℝ => w u.toNNReal ω) (xR i) t := by
    unfold recordRight
    rw [Real.coe_toNNReal _ ht]
    rfl
  have hXm : ∀ i, Adapted F (fun t : ℝ≥0 => fun ω => X t ω i) := by
    intro i t
    cases i with
    | inl i =>
      simpa only [hXe,retainedRecordForces,Sum.elim_inl] using adapted_recordLeft hw hc (xL (eL i)) t
    | inr i =>
      simpa only [hXe,retainedRecordForces,Sum.elim_inr] using adapted_recordRight hw hc (xR (eR i)) t
  have hXc : ∀ ω i, Continuous (fun t => X t ω i) := by
    intro ω i
    cases i with
    | inl i => exact (recordLeft_continuous (hc ω) (xL (eL i))).comp continuous_real_toNNReal
    | inr i => exact (recordRight_continuous (hc ω) (xR (eR i))).comp continuous_real_toNNReal
  have hXI : ∀ ω i t, t∈Icc 0 (σ ω:ℝ) →
      X t ω i∈Icc (gmap (fun u : ℝ => w u.toNNReal ω) t l).re (gmap (fun u : ℝ => w u.toNNReal ω) t r).re := by
    intro ω i t ht
    have hgap := (hf ω).1 t ht
    cases i with
    | inl i =>
      change recordLeft (xL (eL i)) (w · ω) t.toNNReal∈_
      rw [hLe ω t ht.1]
      have h := (hf ω).2.1 _ (hL i) t ht
      exact ⟨h.1,h.2.trans hgap.2.le⟩
    | inr i =>
      change recordRight (xR (eR i)) (w · ω) t.toNNReal∈_
      rw [hRe ω t ht.1]
      have h := (hf ω).2.2.1 _ (hR i) t ht
      exact ⟨hgap.1.le.trans h.1,h.2⟩
  have hNL (ω : Ω) (t : ℝ) (ht : t∈Icc 0 (σ ω:ℝ)) (i : Fin nL) (hi : i∉range eL) :
      w t.toNNReal ω≠recordLeft (xL i) (w · ω) t.toNNReal := by
    obtain ⟨δ,hδ,hsep⟩ := (hf ω).2.2.2
    rw [hLe ω t ht.1]
    have h := (hsep t ht).1 _ (hLo i hi)
    intro he
    linarith
  have hNR (ω : Ω) (t : ℝ) (ht : t∈Icc 0 (σ ω:ℝ)) (i : Fin nR) (hi : i∉range eR) :
      w t.toNNReal ω≠recordRight (xR i) (w · ω) t.toNNReal := by
    obtain ⟨δ,hδ,hsep⟩ := (hf ω).2.2.2
    rw [hRe ω t ht.1]
    have h := (hsep t ht).2 _ (hRo i hi)
    intro he
    linarith
  have hRm : Adapted F (fun t : ℝ≥0 => R t) := by
    intro t
    change Measurable[F t] (fun ω => remoteRecordDrift xL ρL xR ρR eL eR (w · ω) (t:ℝ).toNNReal)
    rw [Real.toNNReal_coe]
    unfold remoteRecordDrift
    exact (Finset.measurable_sum _ fun i _ => measurable_const.div ((hw t).sub
      (adapted_recordLeft hw hc (xL i) t))).add
      (Finset.measurable_sum _ fun i _ => measurable_const.div ((hw t).sub
      (adapted_recordRight hw hc (xR i) t)))
  have hRc (ω : Ω) : ContinuousOn (R · ω) (Icc 0 (σ ω:ℝ)) := by
    unfold R remoteRecordDrift
    refine (continuousOn_finsetSum _ fun i hi => continuousOn_const.div
      ((hreal ω).continuousOn.sub ((recordLeft_continuous (hc ω) (xL i)).comp continuous_real_toNNReal).continuousOn)
      (fun t ht => sub_ne_zero.2 (hNL ω t ht i (Finset.mem_filter.1 hi).2))).add ?_
    exact continuousOn_finsetSum _ fun i hi => continuousOn_const.div
      ((hreal ω).continuousOn.sub ((recordRight_continuous (hc ω) (xR i)).comp continuous_real_toNNReal).continuousOn)
      (fun t ht => sub_ne_zero.2 (hNR ω t ht i (Finset.mem_filter.1 hi).2))
  exact ⟨hXm,hXc,hXI,hRm,hRc,hNL,hNR⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_force_data
