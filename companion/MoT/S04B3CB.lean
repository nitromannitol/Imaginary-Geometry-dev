import IGBlueprint.S76QuantumData
import MoT.POIAF
import MoT.SrfRad

/-!
# 4.B3c, part B: duration and path as one measurable function of the marks

`n` is a point measure on the space of the points (label, path, lifetime). `dur n` is the sum of the lifetimes, `before v n` the sum of the lifetimes
with label less than `v`, and `val q n` the sum of the values of the excursions at the time `q - before v n`; `read n` is the duration with the values at a
dense sequence of times. For the law of a Poisson process of σ-finite intensity `read` is a.e. measurable (`aemeasurable_read`). Two variables
(duration, path) which are read in this way from two point processes of the same law have the same law (`identDistrib_of_read`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.POIA
open scoped NNReal ENNReal Classical

namespace MoT.S04B3C

/-- The points (label, (path, lifetime)). -/
abbrev Pt : Type := ℝ≥0 × (C(ℝ≥0, ℝ) × ℝ≥0)

/-- The sum of the lifetimes. -/
def dur (n : Measure Pt) : ℝ≥0∞ := ∫⁻ p, (p.2.2 : ℝ≥0∞) ∂n

/-- The sum of the lifetimes with label less than `v`. -/
def before (v : ℝ≥0) (n : Measure Pt) : ℝ≥0∞ := ∫⁻ p, (if p.1 < v then (p.2.2 : ℝ≥0∞) else 0) ∂n

/-- The value of the concatenated path at the time `q`. -/
def val (q : ℝ≥0) (n : Measure Pt) : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (p.2.1 ((q : ℝ≥0∞) - before p.1 n).toNNReal) ∂n

/-- The duration, and the values at a dense sequence of times. -/
def read (n : Measure Pt) : ℝ≥0 × (ℕ → ℝ) := ((dur n).toNNReal, fun k => (val (TopologicalSpace.denseSeq ℝ≥0 k) n).toReal)

/-- The same numbers for a pair (duration, path). -/
def coords (z : ℝ≥0 × C(ℝ≥0, ℝ)) : ℝ≥0 × (ℕ → ℝ) := (z.1, fun k => z.2 (TopologicalSpace.denseSeq ℝ≥0 k))

theorem measurableEmbedding_coords : MeasurableEmbedding coords := by
  refine Measurable.measurableEmbedding ?_ ?_
  · exact measurable_fst.prodMk (measurable_pi_iff.2 fun k => (ContinuousMap.measurable_eval _).comp measurable_snd)
  · rintro ⟨d, f⟩ ⟨d', f'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 (ContinuousMap.coe_injective ?_)
    refine (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer f.continuous f'.continuous ?_
    exact h2

theorem identDistrib_of_read {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : Ω → Measure Pt} {F₁ F₂ : Ω → ℝ≥0 × C(ℝ≥0, ℝ)}
    (h : IdentDistrib N₁ N₂ P P) (hr : AEMeasurable read (P.map N₁)) (h1 : ∀ᵐ ω ∂P, coords (F₁ ω) = read (N₁ ω))
    (h2 : ∀ᵐ ω ∂P, coords (F₂ ω) = read (N₂ ω)) : IdentDistrib F₁ F₂ P P := by
  have hJ := measurableEmbedding_coords
  have hr2 : AEMeasurable read (P.map N₂) := by rw [← h.map_eq]; exact hr
  have m1 : AEMeasurable (coords ∘ F₁) P := (hr.comp_aemeasurable h.aemeasurable_fst).congr (h1.mono fun ω hω => hω.symm)
  have m2 : AEMeasurable (coords ∘ F₂) P := (hr2.comp_aemeasurable h.aemeasurable_snd).congr (h2.mono fun ω hω => hω.symm)
  have a1 := hJ.aemeasurable_comp_iff.1 m1
  have a2 := hJ.aemeasurable_comp_iff.1 m2
  refine ⟨a1, a2, ?_⟩
  have e1 : (P.map F₁).map coords = (P.map N₁).map read := by
    rw [AEMeasurable.map_map_of_aemeasurable hJ.measurable.aemeasurable a1, AEMeasurable.map_map_of_aemeasurable hr h.aemeasurable_fst]
    exact Measure.map_congr h1
  have e2 : (P.map F₂).map coords = (P.map N₂).map read := by
    rw [AEMeasurable.map_map_of_aemeasurable hJ.measurable.aemeasurable a2, AEMeasurable.map_map_of_aemeasurable hr2 h.aemeasurable_snd]
    exact Measure.map_congr h2
  have e3 : (P.map F₁).map coords = (P.map F₂).map coords := by rw [e1, e2, h.map_eq]
  rw [← hJ.comap_map (P.map F₁), e3, hJ.comap_map]

/-! ## Measurability -/

section Meas

variable (M : Measure Pt) [SigmaFinite M]

/-- `∫ f(z, p) n(dp)`, written with the finite kernels `nrm`, so that it is measurable in `(z, n)`. -/
def intk {Z : Type*} (f : Z → Pt → ℝ≥0∞) (z : Z) (n : Measure Pt) : ℝ≥0∞ :=
  ∑' j, n (bl M j) * ∫⁻ p, f z p ∂nrm (bl M j) (measurableSet_bl j) n

variable {M}

theorem intk_eq {Z : Type*} (f : Z → Pt → ℝ≥0∞) (z : Z) {n : Measure Pt} (hn : ∀ j, n (bl M j) ≠ ⊤) : intk M f z n = ∫⁻ p, f z p ∂n := by
  rw [lintegral_bl (M := M) n]
  exact tsum_congr fun j => lintegral_nrm _ (hn j) _

theorem measurable_intk {Z : Type*} [MeasurableSpace Z] {f : Z × Measure Pt → Pt → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : Z × Measure Pt => intk M f q q.2 := by
  refine Measurable.tsum fun j => ?_
  refine ((Measure.measurable_coe (measurableSet_bl j)).comp measurable_snd).mul ?_
  exact Measurable.lintegral_kernel_prod_right' (κ := (nrm (bl M j) (measurableSet_bl j)).comap Prod.snd measurable_snd) hf

theorem aemeasurable_read {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure Pt} (h : Lev.IsPoisson N M P)
    (hN : AEMeasurable N P) : AEMeasurable read (P.map N) := by
  have hfin : ∀ᵐ n ∂P.map N, ∀ j, n (bl M j) ≠ ⊤ := by
    refine ae_all_iff.2 fun j => ?_
    have hs : MeasurableSet {n : Measure Pt | n (bl M j) ≠ ⊤} :=
      (measurableSet_singleton (⊤ : ℝ≥0∞)).compl.preimage (Measure.measurable_coe (measurableSet_bl j))
    refine (ae_map_iff hN hs).2 ?_
    filter_upwards [natCast_aux h (measurableSet_bl (M := M) j) (bl_ne_top j)] with ω ⟨k, hk⟩
    rw [hk]; exact ENNReal.natCast_ne_top k
  -- the version of `before`
  let b' : ℝ≥0 × Measure Pt → ℝ≥0∞ := fun q => intk M (fun (q : ℝ≥0 × Measure Pt) p => if p.1 < q.1 then (p.2.2 : ℝ≥0∞) else 0) q q.2
  have hb' : Measurable b' := by
    refine measurable_intk ?_
    exact Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.fst) measurable_snd.snd.snd.coe_nnreal_ennreal measurable_const
  let d' : Unit × Measure Pt → ℝ≥0∞ := fun q => intk M (fun (_ : Unit × Measure Pt) p => (p.2.2 : ℝ≥0∞)) q q.2
  have hd' : Measurable d' := measurable_intk measurable_snd.snd.snd.coe_nnreal_ennreal
  let v' : ℝ≥0 → Unit × Measure Pt → ℝ≥0∞ := fun t q =>
    intk M (fun (q : Unit × Measure Pt) p => ENNReal.ofReal (p.2.1 ((t : ℝ≥0∞) - b' (p.1, q.2)).toNNReal)) q q.2
  have hv' : ∀ t, Measurable (v' t) := fun t => by
    refine measurable_intk ?_
    have h1 : Measurable fun z : (Unit × Measure Pt) × Pt => ((t : ℝ≥0∞) - b' (z.2.1, z.1.2)).toNNReal :=
      (measurable_const.sub (hb'.comp (measurable_snd.fst.prodMk measurable_fst.snd))).ennreal_toNNReal
    have h2 : Measurable fun z : (Unit × Measure Pt) × Pt => (z.2.2.1, ((t : ℝ≥0∞) - b' (z.2.1, z.1.2)).toNNReal) :=
      measurable_snd.snd.fst.prodMk h1
    exact ENNReal.measurable_ofReal.comp (measurable_eval_path.comp h2)
  have hu : Measurable fun n : Measure Pt => ((), n) := measurable_const.prodMk measurable_id
  refine ⟨fun n => ((d' ((), n)).toNNReal, fun k => (v' (TopologicalSpace.denseSeq ℝ≥0 k) ((), n)).toReal), ?_, ?_⟩
  · exact (hd'.comp hu).ennreal_toNNReal.prodMk (measurable_pi_iff.2 fun k => ((hv' _).comp hu).ennreal_toReal)
  · filter_upwards [hfin] with n hn
    have e1 : d' ((), n) = dur n := intk_eq _ _ hn
    have e2 : ∀ w, b' (w, n) = before w n := fun w => intk_eq _ _ hn
    have e3 : ∀ t, v' t ((), n) = val t n := fun t => by
      refine (intk_eq _ _ hn).trans ?_
      simp only [e2]; rfl
    simp only [read, e1, e3]

end Meas

end MoT.S04B3C
