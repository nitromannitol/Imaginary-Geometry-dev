import IGBlueprint.Lib.N12_2FinSel
import IGBlueprint.Lib.N12_2FinCha
import IGBlueprint.Lib.N11_3FinMea
import IGBlueprint.Lib.N47_2FinLawRstFam

/-!
# Node 12.2: the records are measurable

`meas_middle`, `meas_missing`, `meas_record`, `meas_ends`, `meas_obs`, `meas_observe`: the maps of a copy.
`lint_joint`: integrals against `joint`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem meas_outward (e : End) : Measurable e.outward := by
  cases e
  · exact measurable_id
  · exact N12_1Fin.measurable_rev

theorem gate_closed {A : ArcLabel} (h : A.B.valid) (e : End) (d : ℝ) : IsClosed (A.gate e d) :=
  ((N11_3Fin.v_closed h).isCompact.image (N61_1.continuous_dilation (Real.exp_pos _).ne')).isClosed

theorem level_closed (e : End) (d : ℝ) : IsClosed (extendedLevel e d) := N14_1.isClosed_atLevel _

theorem meas_cutTo (e : End) {Z : Region} (hZ : IsClosed Z) : Measurable fun c : Curve => c.cutTo e Z :=
  N12_1Fin.measurable_rev.comp (N11_3Fin.meas_rest (N12_1Fin.measurable_rev.comp (meas_outward e)) hZ)

theorem meas_ends' {g : PairOfCuts} (hg : ∀ e, IsClosed (g e)) : Measurable fun c : Curve => c.ends g :=
  measurable_pi_iff.2 fun e => meas_cutTo e (hg e)

theorem meas_between {g : PairOfCuts} (hg : ∀ e, IsClosed (g e)) : Measurable fun c : Curve => c.betweenCuts g :=
  N47_2FinLaw.meas_between measurable_id (N1_1.measurable_finish.comp (meas_cutTo _ (hg _)))
    (N1_1.measurable_finish.comp (meas_cutTo _ (hg _)))

theorem meas_walkArc (s : Side) (i : Bool) : Measurable fun w : Walks => walkArc w s i := by
  have h1 : Measurable fun w : Walks => WalkSide s w := by
    cases s
    · exact measurable_fst
    · exact measurable_snd
  cases i
  · exact N8_1Fin.measurable_shield.comp h1
  · exact measurable_fst.comp h1

theorem meas_all {Ω : Type} [MeasurableSpace Ω] {f : Ω → Side → Bool → Curve} (h : ∀ s i, Measurable fun ω => f ω s i) :
    Measurable fun ω => allWalks (f ω) :=
  ((h _ _).prodMk (N12_1Fin.measurable_rev.comp (h _ _))).prodMk ((h _ _).prodMk (N12_1Fin.measurable_rev.comp (h _ _)))

section Copy

variable (S : Sys k p) (C : Copy S.A)

theorem mCut_closed (D : ℝ) (out : Bool) (e : End) : IsClosed (C.mCut S.L D out e) := by
  refine gate_closed ?_ _ _
  exact ((S.av e).1 _).1

theorem wCut_closed (D : ℝ) (s : Side) (i : Bool) (e : End) : IsClosed (C.wCut p S.L D s i e) := by
  show IsClosed (if e.activePart (p.wall s) i then (C.edges e s).gate e _ else extendedLevel e _)
  split_ifs with h
  · refine gate_closed ((S.av e).2.1 _ s ?_).1 _ _
    cases i
    · exact h
    · exact ne_of_gt h
  · exact level_closed _ _

theorem meas_middle (D : ℝ) (out : Bool) : Measurable (C.middle S.L D out) := meas_between (mCut_closed S C D out)

theorem meas_missing (D : ℝ) (out : Bool) : Measurable (C.missing S.L D out) := meas_ends' (mCut_closed S C D out)

theorem meas_record (D : ℝ) : Measurable fun w : Walks => w.record (C.wCut p S.L D) :=
  meas_all fun s i => (meas_between (wCut_closed S C D s i)).comp (meas_walkArc s i)

theorem meas_wends (D : ℝ) : Measurable fun w : Walks => w.ends (C.wCut p S.L D) :=
  measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => (meas_ends' (wCut_closed S C D s i)).comp (meas_walkArc s i)

theorem meas_obs (D : ℝ) : Measurable (S.obs D C) :=
  ((meas_middle S C D false).comp measurable_fst).prodMk
    (((meas_record S C D).comp (measurable_fst.comp measurable_snd)).prodMk
      ((meas_middle S C D true).comp (measurable_snd.comp measurable_snd)))

theorem meas_observe (D : ℝ) : Measurable (C.observe p S.L D) :=
  (((meas_record S C D).comp measurable_fst).prodMk ((meas_middle S C D true).comp measurable_snd)).prodMk
    (((meas_wends S C D).comp measurable_fst).prodMk ((meas_missing S C D true).comp measurable_snd))

end Copy

/-! ### Joint laws -/

section Joint

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable family of finite measures is an s-finite kernel. -/
theorem sfin {κ : Kernel X Y} (h : ∀ x, IsFiniteMeasure (κ x)) : IsSFiniteKernel κ := by
  have hm : Measurable fun x => κ x univ := κ.measurable_coe .univ
  set A : ℕ → Set X := fun n => {x | ⌊(κ x univ).toReal⌋₊ = n} with hA
  have mA : ∀ n, MeasurableSet (A n) := fun n => (Nat.measurable_floor.comp hm.ennreal_toReal) (measurableSet_singleton n)
  have e : κ = Kernel.sum fun n => Kernel.piecewise (mA n) κ 0 := by
    ext x B hB
    rw [Kernel.sum_apply' _ _ hB, tsum_eq_single ⌊(κ x univ).toReal⌋₊]
    · rw [Kernel.piecewise_apply', ite_eq_left (show x ∈ A _ from rfl)]
    · intro n hn
      rw [Kernel.piecewise_apply', ite_eq_right (show x ∉ A n from fun h => hn h.symm)]; rfl
  have hf : ∀ n, IsFiniteKernel (Kernel.piecewise (mA n) κ 0) := fun n => by
    refine ⟨n + 1, by exact_mod_cast ENNReal.natCast_lt_top (n + 1), fun x => ?_⟩
    rw [Kernel.piecewise_apply']
    split_ifs with hx
    · have h1 := Nat.lt_floor_add_one (κ x univ).toReal
      rw [show ⌊(κ x univ).toReal⌋₊ = n from hx] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top (κ x) univ)]
      exact (ENNReal.ofReal_le_ofReal h1.le).trans (by rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]; simp)
    · simp
  rw [e]
  infer_instance

theorem meas_mk {K : X → Measure Y} (hK : Measurable K) (hf : ∀ x, IsFiniteMeasure (K x)) :
    Measurable fun x => (K x).map (Prod.mk x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h : ∀ x, (K x).map (Prod.mk x) B = K x (Prod.mk x ⁻¹' B) := fun x => Measure.map_apply measurable_prodMk_left hB
  simp only [h]
  have : IsSFiniteKernel (⟨K, hK⟩ : Kernel X Y) := sfin hf
  exact Kernel.measurable_kernel_prodMk_left (κ := (⟨K, hK⟩ : Kernel X Y)) hB

theorem lint_joint {μ : Measure X} {K : X → Measure Y} (hK : AEMeasurable (fun x => (K x).map (Prod.mk x)) μ) {f : X × Y → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ z, f z ∂joint μ K = ∫⁻ x, ∫⁻ y, f (x, y) ∂K x ∂μ := by
  unfold joint
  rw [Measure.lintegral_bind hK hf.aemeasurable]
  exact lintegral_congr fun x => lintegral_map hf measurable_prodMk_left

theorem meas_joint {Z : Type} [MeasurableSpace Z] {F : Z → Measure X} (hF : Measurable F) {K : X → Measure Y} (hK : Measurable K)
    (hf : ∀ x, IsFiniteMeasure (K x)) : Measurable fun z => joint (F z) K :=
  (Measure.measurable_bind' (meas_mk hK hf)).comp hF

end Joint

end IGBlueprint.Lib.N12_2Fin
