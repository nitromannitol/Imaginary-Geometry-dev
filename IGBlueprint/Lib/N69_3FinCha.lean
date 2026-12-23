import IGBlueprint.Lib.N69_3FinDat
import IGBlueprint.Lib.N69_3FinRun
import IGBlueprint.Lib.N62_5FinRec

/-!
# Node 69.3: the charts of the copies are measurable in the record

`code a`: the stem, the index, the two ports and the seam of an arrival. **`exists_charts`**: one family of charts which is measurable in the code, and which is
the map `toD u a (cpyN a i)` from the half-plane of a copy to the disk for every slit `a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (HP)
open IGBlueprint.Lib.N62_2Fin (Nice exists_hyd measurableSet_nice)
open IGBlueprint.Lib.N69_2Fin (cpyN srcR gapR gapV srcV_R gapV_R meas_srcR meas_gapR)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The code of an arrival: stem, index, ports, seam. -/
abbrev Cod : Type := Curve × ℤ × ℝ × ℝ × ℝ

def code (a : Arrival) : Cod := (a.stem, a.index, a.port .left, a.port .right, a.seam)

/-- The slit chart, for all curves. -/
theorem exists_vee : ∃ V : Curve → HP → HP, (∀ c, Continuous (V c)) ∧ (∀ z, Measurable fun c => V c z) ∧
    ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), N62_7Fin.Slit A z x e p → ∀ w : HP, ((V A w : HP) : ℂ) = N59_2Fin.hf A w := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_hyd
  have hm : ∀ c ∈ Nice, ∀ w : HP, Ψ c w ∈ H := fun c hc w => ((hΨ c hc).1.2.mapsTo w.2).1
  refine ⟨fun c w => if h : c ∈ Nice then ⟨Ψ c w, hm c h w⟩ else w, fun c => ?_, fun z => ?_, fun A z x p e S w => ?_⟩
  · by_cases h : c ∈ Nice
    · simp only [dite_eq_left h]
      exact ((hΨ c h).1.1.continuousOn.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _
    · simp only [dite_eq_right h]; exact continuous_id
  · refine (MeasurableEmbedding.subtype_coe QuantumZipper.isOpen_H.measurableSet).measurable_comp_iff.1 ?_
    have e : (Subtype.val ∘ fun c => if h : c ∈ Nice then (⟨Ψ c z, hm c h z⟩ : HP) else z) = fun c => if c ∈ Nice then Ψ c z else (z : ℂ) := by
      funext c; show ((dite _ _ _ : HP) : ℂ) = _; split_ifs <;> rfl
    exact e ▸ Measurable.ite measurableSet_nice (hΨm z) measurable_const
  · have hn := N62_5Fin.slit_nice S
    have h1 := hΨ A hn
    show ((if h : A ∈ Nice then (⟨Ψ A w, hm A h w⟩ : HP) else w : HP) : ℂ) = _
    rw [dite_eq_left hn]
    exact N62_5Fin.psi_slit S h1.1.2.mapsTo h1.2 w.2

/-- The coordinate change of a copy, for all numbers. -/
def mvZ (b : Prop) [Decidable b] (e s : ℝ) (z : ℂ) : ℂ := (if b then z else (e : ℂ) * z / ((e : ℂ) + z)) + s

theorem mvZ_mem (b : Prop) [Decidable b] {e : ℝ} (he : e ≠ 0) (s : ℝ) {z : ℂ} (hz : z ∈ H) : mvZ b e s z ∈ H := by
  have h0 : 0 < z.im := hz
  have h1 : (e : ℂ) + z ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  show 0 < (mvZ b e s z).im
  unfold mvZ
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  split_ifs
  · exact h0
  · rw [Complex.div_im]
    have h2 : 0 < Complex.normSq ((e : ℂ) + z) := Complex.normSq_pos.2 h1
    have h3 : 0 < e ^ 2 := by positivity
    have e1 : ((e : ℂ) * z).im * ((e : ℂ) + z).re / Complex.normSq ((e : ℂ) + z) - ((e : ℂ) * z).re * ((e : ℂ) + z).im / Complex.normSq ((e : ℂ) + z)
        = e ^ 2 * z.im / Complex.normSq ((e : ℂ) + z) := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]; ring
    rw [e1]; positivity

def mvH (b : Prop) [Decidable b] (e s : ℝ) (z : HP) : HP := if h : e ≠ 0 then ⟨mvZ b e s z, mvZ_mem b h s z.2⟩ else z

theorem mvH_cont (b : Prop) [Decidable b] (e s : ℝ) : Continuous (mvH b e s) := by
  unfold mvH
  by_cases h : e ≠ 0
  · simp only [dite_eq_left h]
    refine Continuous.subtype_mk ?_ _
    unfold mvZ
    refine Continuous.add ?_ continuous_const
    split_ifs
    · exact continuous_subtype_val
    · refine (continuous_const.mul continuous_subtype_val).div (continuous_const.add continuous_subtype_val) fun z h => ?_
      have h1 : 0 < (z : ℂ).im := z.2
      have := congrArg Complex.im h; simp at this; linarith
  · simp only [dite_eq_right h]; exact continuous_id

theorem mvH_meas (b : Prop) [Decidable b] (z : HP) : Measurable fun p : ℝ × ℝ => mvH b p.1 p.2 z := by
  refine Measurable.dite (s := {p : ℝ × ℝ | p.1 ≠ 0}) (f := fun p => (⟨mvZ b p.1.1 p.1.2 z, mvZ_mem b p.2 _ z.2⟩ : HP)) (g := fun _ => z) ?_ measurable_const
    (measurable_fst (measurableSet_singleton (0 : ℝ)).compl)
  refine Measurable.subtype_mk ?_
  unfold mvZ
  have h1 : Measurable fun p : {p : ℝ × ℝ | p.1 ≠ 0} => ((p.1.1 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (measurable_fst.comp measurable_subtype_coe)
  have h2 : Measurable fun p : {p : ℝ × ℝ | p.1 ≠ 0} => ((p.1.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (measurable_snd.comp measurable_subtype_coe)
  refine Measurable.add ?_ h2
  split_ifs
  · exact measurable_const
  · exact (h1.mul_const _).div (h1.add_const _)

/-- Two families which are continuous in the point and measurable in the parameter. -/
theorem meas_comp {Y Z X : Type} [MeasurableSpace Y] [MeasurableSpace Z] [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] {V : Z → HP → X} (hc : ∀ c, Continuous (V c)) (hm : ∀ z, Measurable fun c => V c z) {f : Y → Z} (hf : Measurable f) {m : Y → HP}
    (h : Measurable m) : Measurable fun y => V (f y) (m y) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun z c => V c z) hc hm).comp (h.prodMk hf)

/-- **The charts of the copies are measurable in the code.** -/
theorem exists_charts {u : ℂ} (hu : u ∈ H) (i : ℕ) : ∃ F : Cod → SphereMap, Charts F ∧
    ∀ a : Arrival, N62_7Fin.Slit a.stem a.z a.x a.port a.seam → EqOn (F (code a)) (toD u a (cpyN a i)) half := by
  obtain ⟨V, hVc, hVm, hV⟩ := exists_vee
  have hRc : Continuous fun z : HP => roundOut u (pt z) :=
    ((N47_3Fin.roundOut_cont hu).mono subset_closure).comp_continuous (OnePoint.continuous_coe.comp continuous_subtype_val) fun z => ⟨_, z.2, rfl⟩
  let n : ℤ → ℕ := fun m => min i m.natAbs
  let M : Cod → HP → HP := fun y => mvH (n y.2.1 = y.2.1.natAbs) (gapR y.2.1 (n y.2.1) y.2.2.1 y.2.2.2.1 y.2.2.2.2) (srcR y.2.1 (n y.2.1) y.2.2.1 y.2.2.2.1 y.2.2.2.2)
  have hMm : ∀ z, Measurable fun y => M y z := fun z =>
    N62_7Fin.glue (n := fun y : Cod => y.2.1) (measurable_fst.comp measurable_snd)
      (W := fun m y => mvH (n m = m.natAbs) (gapR m (n m) y.2.2.1 y.2.2.2.1 y.2.2.2.2) (srcR m (n m) y.2.2.1 y.2.2.2.1 y.2.2.2.2) z) fun m =>
        (mvH_meas _ z).comp ((meas_gapR m _ (by fun_prop) (by fun_prop) (by fun_prop)).prodMk (meas_srcR m _ (by fun_prop) (by fun_prop) (by fun_prop)))
  let G : Cod → HP → Sph := fun y z => roundOut u (pt (V y.1 (M y z)))
  let F : Cod → SphereMap := fun y q => if h : 0 < (value q).im then G y ⟨value q, h⟩ else pole
  have hF : ∀ y (z : HP), F y (pt z) = G y z := fun y z => dite_eq_left (show 0 < (value (pt (z : ℂ))).im from z.2)
  refine ⟨F, ⟨fun y => ?_, fun z => ?_⟩, fun a hz q hq => ?_⟩
  · have h1 : Continuous fun z : HP => F y (pt z) := by
      simp only [hF]; exact hRc.comp ((hVc _).comp (mvH_cont _ _ _))
    rw [continuousOn_iff_continuous_restrict]
    have h2 : Continuous fun q : half => (⟨value q.1, by obtain ⟨_, z, hz, rfl⟩ := q; exact hz⟩ : HP) := by
      refine Continuous.subtype_mk ?_ _
      have h3 : ContinuousOn value {pole}ᶜ := fun x hx => (N59_2Fin.continuousAt_value' hx).continuousWithinAt
      exact h3.comp_continuous continuous_subtype_val fun q => by obtain ⟨_, z, hz, rfl⟩ := q; exact OnePoint.coe_ne_infty _
    refine (h1.comp h2).congr fun q => ?_
    obtain ⟨_, z, hz, rfl⟩ := q; rfl
  · simp only [hF]
    exact hRc.measurable.comp (meas_comp hVc hVm measurable_fst (hMm z))
  · obtain ⟨z, hzH, rfl⟩ := hq
    have hg := N69_2Fin.gap_ne (i := cpyN a i) hz.mid
    have e1 : gapR a.index (cpyN a i) (a.port .left) (a.port .right) a.seam = gapV a (cpyN a i) := (gapV_R rfl).symm
    have e2 : srcR a.index (cpyN a i) (a.port .left) (a.port .right) a.seam = srcV a (cpyN a i) := (srcV_R rfl).symm
    have e3 : ((M (code a) ⟨z, hzH⟩ : HP) : ℂ) = localCoord (Rm a (cpyN a i)) z := by
      show ((mvH (cpyN a i = a.index.natAbs) (gapR a.index (cpyN a i) (a.port .left) (a.port .right) a.seam)
        (srcR a.index (cpyN a i) (a.port .left) (a.port .right) a.seam) ⟨z, hzH⟩ : HP) : ℂ) = _
      rw [e1, e2]; unfold mvH; rw [dite_eq_left hg]
      show mvZ _ _ _ z = _
      rw [N69_2Fin.Rm_coord hg hzH, N33_1FinBd.coord_target hzH]; rfl
    rw [hF _ ⟨z, hzH⟩]
    show roundOut u (pt (V a.stem (M (code a) ⟨z, hzH⟩))) = roundOut u (a.stem.hydroChart (Rm a (cpyN a i) (pt z)))
    rw [hV _ _ _ _ _ hz, e3, ((N69_2Fin.Rm_mob hg).at hzH).1, N59_2Fin.hydroChart_pt hz.hy (le_of_lt ((N69_2Fin.Rm_mob hg).at hzH).2)]

end IGBlueprint.Lib.N69_3Fin
