import IGBlueprint.Lib.N29_4CanonicalArg
import IGBlueprint.Lib.N4_1LiveChart
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE QuantumZipper

/-- Joint force mean continuity on a fixed surviving original domain. -/
theorem surviving_force_continuous {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : ∀ t, a.exterior t = H \ fwdHull (fun r : ℝ => W r.toNNReal) (a.cap t))
    (q : ℝ) {w : Word} (hw : w.legal) (b : ℝ) (T : ℝ≥0) :
    Continuous (fun p : Iic T × a.exterior T => a.forceMean q w b p.1 (W (a.cap p.1)) 0 p.2) := by
  let u := fun (p : Iic T × a.exterior T) => (p.1 : ℝ≥0)
  let z := fun (p : Iic T × a.exterior T) => (p.2 : ℂ)
  have hu : Continuous u := continuous_subtype_val.comp continuous_fst
  have hz : Continuous z := continuous_subtype_val.comp continuous_snd
  have hg := (actual_joint_read ha T).1
  have hc : Continuous (fun p => (a.cap (u p) : ℝ)) :=
    NNReal.continuous_coe.comp ((n29_3 a ha).2.2.1.comp hu)
  have hv : ∀ p : Iic T × a.exterior T, z p ∈ a.exterior (u p) :=
    fun p => exterior_antitone ha p.1.2 p.2.2
  have harg (v : (Iic T × a.exterior T) → ℝ) (hvc : Continuous v) :
      Continuous (fun p => (a.g (u p) (z p)-(v p:ℂ)).arg) := by
    apply continuousOn_arg.comp_continuous (hg.sub (continuous_ofReal.comp hvc))
    intro p
    have hG := (actual_mapOut ha (u p)).1.2.mapsTo (by rw [←exterior_eq_fill ha]; exact hv p : z p ∈ H \ fillH (a.track (u p)))
    exact Or.inr (by simpa using (ne_of_gt (show 0 < (a.g (u p) (z p)).im from hG)))
  have hsum (s : Side) : Continuous (fun p => a.weightedArgs w s (u p) (a.g (u p) (z p))) := by
    unfold HalfPath.weightedArgs
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul (harg _ ((mark_continuous ha (by
      cases s
      · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
      · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i)).comp hu))
  have hlog : Continuous (fun p => a.argDeriv (u p) (z p)) := by
    have hL := (continuousOn_liveLog (hW.comp continuous_real_toNNReal)).comp_continuous (hc.prodMk hz)
      (fun p => ⟨(a.cap (u p)).coe_nonneg,by exact (hK (u p)) ▸ hv p⟩)
    exact (continuous_im.comp hL).congr fun p => (actual_arg_eq_log ha hW hW0 hK (u p) (hv p)).symm
  have hD := harg (fun p => W (a.cap (u p))) (hW.comp ((n29_3 a ha).2.2.1.comp hu))
  have hres : Continuous (fun p : Iic T × a.exterior T => b - (Real.sqrt q)⁻¹ *
      (2*(a.g (u p) (z p)-(W (a.cap (u p)):ℂ)).arg +
        (a.weightedArgs w .left (u p) (a.g (u p) (z p)) + a.weightedArgs w .right (u p) (a.g (u p) (z p)))) -
      chi q * a.argDeriv (u p) (z p)) :=
    (continuous_const.sub (continuous_const.mul ((continuous_const.mul hD).add ((hsum .left).add (hsum .right))))).sub
      (continuous_const.mul hlog)
  simpa [HalfPath.forceMean,u,z] using hres

/-- A jointly continuous integrand on a compact product, vanishing outside
its spatial compact set, has continuous integral in the time parameter. -/
theorem compact_test_integral {T : ℝ≥0} {K : Set ℂ} (hcompact : IsCompact K) {f : ℝ≥0 → ℂ → ℝ}
    (hf : Continuous (fun p : Iic T × K => f p.1 p.2))
    (hzero : ∀ t : ℝ≥0, ∀ z ∉ K, f t z = 0) :
    ContinuousOn (fun t => ∫ z, f t z) (Iic T) := by
  have hc : ContinuousOn (fun p : ℝ≥0 × ℂ => f p.1 p.2) (Iic T ×ˢ K) := by
    let j : (Iic T ×ˢ K) → (Iic T × K) := fun p => (⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩)
    have hj : Continuous j := by
      exact ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p : Iic T ×ˢ K => p.2.1)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p : Iic T ×ˢ K => p.2.2))
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.comp hj
  have hT : IsCompact (Iic T) := by
    rw [←show Icc (0:ℝ≥0) T = Iic T from by ext t; simp]
    exact isCompact_Icc
  obtain ⟨B,hB⟩ := (hT.prod hcompact).exists_bound_of_continuousOn hc
  have hI (t : ℝ≥0) : (∫ z, f t z) = ∫ z in K, f t z := by
    rw [←integral_indicator hcompact.isClosed.measurableSet]
    exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ K <;> simp [hz,hzero t z])
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact hcompact.measure_lt_top⟩
  intro t ht
  rw [ContinuousWithinAt,tendsto_congr' (Eventually.of_forall hI),hI]
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨hs,hz⟩)).aestronglyMeasurable hcompact.isClosed.measurableSet)
  · refine ⟨B,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem hcompact.isClosed.measurableSet] with z hz
    exact hB (s,z) ⟨hs,hz⟩
  · filter_upwards [ae_restrict_mem hcompact.isClosed.measurableSet] with z hz
    exact (hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,hz⟩) t ht).tendsto


/-- Restrict a continuous two-variable function to a smaller spatial domain. -/
theorem continuous_restrict_second {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {K E : Set B} (hKE : K ⊆ E) {f : A → B → ℝ}
    (hf : Continuous (fun p : A × E => f p.1 p.2)) : Continuous (fun p : A × K => f p.1 p.2) := by
  let j : A × K → A × E := fun p => (p.1,Set.inclusion hKE p.2)
  have hj : Continuous j := continuous_fst.prodMk ((continuous_inclusion hKE).comp continuous_snd)
  exact hf.comp hj

/-- Integrating the jointly continuous force mean against a surviving
compactly supported test is continuous in time up to that cut. -/
theorem surviving_test_continuous {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0)
    (hK : ∀ t, a.exterior t = H \ fwdHull (fun r : ℝ => W r.toNNReal) (a.cap t))
    (q : ℝ) {w : Word} (hw : w.legal) (b : ℝ) (T : ℝ≥0) (φ : HTest)
    (hφ : a.survives φ T) :
    ContinuousOn (fun t => ∫ z, a.forceMean q w b t (W (a.cap t)) 0 z * φ z) (Iic T) := by
  let K := tsupport (φ : ℂ → ℝ)
  let f := fun (t : ℝ≥0) (z : ℂ) => a.forceMean q w b t (W (a.cap t)) 0 z * φ z
  have hC : Continuous (fun p : Iic T × a.exterior T => f p.1 p.2) :=
    (surviving_force_continuous ha hW hW0 hK q hw b T).mul
      (φ.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hc := continuous_restrict_second (A := Iic T) (K := K) (E := a.exterior T)
    (f := fun t z => f t z) hφ hC
  exact compact_test_integral φ.hasCompactSupport hc (fun t z hz => by simp [f,image_eq_zero_of_notMem_tsupport hz])

end IGBlueprint.Lib.N29_4
