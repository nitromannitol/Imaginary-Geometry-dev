import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.Sk03Bridge

/-!
# The join of Section 3, part A: Lemmas 3.1, 3.2, 3.3 from the pieces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc

/-- A measure with a positive continuous density keeps sets of positive mass. -/
theorem lint_pos {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {m : Measure X} {A S : Set X}
    (hS : MeasurableSet S) (hAS : A ⊆ S) (hA : 0 < m A) {f : X → ℝ} (hf : ContinuousOn f S) (c : ℝ) :
    0 < ∫⁻ x in A, ENNReal.ofReal (Real.exp (c * f x)) ∂m := by
  have h1 : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * f x))) (m.restrict A) := by
    have h2 : AEMeasurable f (m.restrict A) :=
      (hf.aemeasurable hS).mono_measure (Measure.restrict_mono hAS le_rfl)
    exact (Real.measurable_exp.comp_aemeasurable (h2.const_mul c)).ennreal_ofReal
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h2 := (lintegral_eq_zero_iff' h1).1 h0
  have h3 : ∀ᵐ x ∂m.restrict A, False := h2.mono fun x hx => by
    have : 0 < ENNReal.ofReal (Real.exp (c * f x)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
    exact this.ne' hx
  have h4 : m.restrict A = 0 := by simpa using h3
  exact hA.ne' (Measure.restrict_eq_zero.1 h4)

/-- A conformal map is open and carries Borel sets to Borel sets. -/
theorem conf_open {ψ : ℂ → ℂ} {V U : Window} (hψ : Conf ψ V U) {B : Set ℂ} (hB : B ⊆ points V) (ho : IsOpen B) : IsOpen (ψ '' B) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hd : HasStrictDerivAt ψ (deriv ψ z) z :=
    ((hψ.diff.analyticAt (V.isOpen.mem_nhds (hB hz))).hasStrictFDerivAt).hasStrictDerivAt
  rw [← hd.map_nhds_eq (hψ.deriv_ne (hB hz))]
  exact image_mem_map (ho.mem_nhds hz)

theorem conf_borel {ψ : ℂ → ℂ} {V U : Window} (hψ : Conf ψ V U) {B : Set ℂ} (hB : B ⊆ points V) (hm : MeasurableSet B) :
    MeasurableSet (ψ '' B) :=
  hm.image_of_continuousOn_injOn (hψ.diff.continuousOn.mono hB) (hψ.inj.mono hB)

/-- **The rule of the area** from 3.A2, 3.A4 and the support. -/
theorem AreaGood.rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} (H : AreaGood γ h)
    (hs : diffuseSupport (points U) (qArea γ h)) : AreaRule γ U h := by
  intro u hu V ψ hψ
  obtain ⟨H1, h1⟩ := MoT.S03A2M.area_add hγ H hu
  obtain ⟨H2, h2⟩ := MoT.S03A4.area_chart hγ H1 hψ
  have key : ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ (h + regular U u)) B =
      ∫⁻ z in ψ '' B, ENNReal.ofReal (Real.exp (γ * u z)) ∂qArea γ h := fun B hB hBm => by
    rw [h2 B hB hBm, h1, withDensity_apply _ (conf_borel hψ hB hBm)]
  refine ⟨H2.lim, ⟨fun x => ?_, fun B hB ho hne => ?_⟩, key⟩
  · by_cases hx : x ∈ points V
    · rw [key {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact setLIntegral_measure_zero _ _ (hs.1 _)
    · exact measure_mono_null (singleton_subset_iff.2 hx) H2.lim.1
  · rw [key B hB ho.measurableSet]
    have hsub : ψ '' B ⊆ points U := (image_mono hB).trans (mapsTo_iff_image_subset.1 hψ.maps)
    exact lint_pos U.isOpen.measurableSet hsub (hs.2 _ hsub (conf_open hψ hB ho) (hne.image ψ)) hu γ

/-- The image of a nonempty open set of the line under a continuous injective function contains a nonempty open set. -/
theorem image_open_line {g : ℝ → ℝ} {B : Set ℝ} (ho : IsOpen B) (hne : B.Nonempty) (hc : ContinuousOn g B) (hi : InjOn g B) :
    ∃ A ⊆ g '' B, IsOpen A ∧ A.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho x hx
  have hs : Icc x (x + r / 2) ⊆ B := fun y hy => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hle : x ≤ x + r / 2 := by linarith
  have h1 : uIcc (g x) (g (x + r / 2)) ⊆ g '' B := by
    refine (intermediate_value_uIcc (by rw [uIcc_of_le hle]; exact hc.mono hs)).trans ?_
    rw [uIcc_of_le hle]; exact image_mono hs
  have hne' : g x ≠ g (x + r / 2) := fun h => by
    have := hi hx (hs (right_mem_Icc.2 hle)) h
    linarith
  refine ⟨Ioo (min (g x) (g (x + r / 2))) (max (g x) (g (x + r / 2))), Ioo_subset_Icc_self.trans h1, isOpen_Ioo,
    nonempty_Ioo.2 (min_lt_max.2 hne')⟩

/-- **The rule of the length** from 3.A2, 3.A4 and the support. -/
theorem EdgeGood.rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h)
    (hs : diffuseSupport J (edgeLen γ J h)) : EdgeRule γ U J h := by
  intro u hu V ψ I g hψ
  obtain ⟨H1, h1⟩ := MoT.Sk03.A2d_of hγ hJ H hu
  obtain ⟨hc, hi, H2, h2⟩ := MoT.S03A4.edge_chart hγ hJ H1 hψ
  have hgJ : MapsTo g I J := fun x hx => (hψ.2.2 x hx).1
  have key : ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ (h + regular U u)) B =
      ∫⁻ x in g '' B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂edgeLen γ J h := fun B hB hBm => by
    rw [h2 B hB hBm, h1, withDensity_apply _ (hBm.image_of_continuousOn_injOn (hc.mono hB) (hi.mono hB))]
  refine ⟨H2.lim, ⟨fun x => ?_, fun B hB ho hne => ?_⟩, key⟩
  · by_cases hx : x ∈ I
    · rw [key {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]
      exact setLIntegral_measure_zero _ _ (hs.1 _)
    · exact measure_mono_null (singleton_subset_iff.2 hx) H2.lim.1
  · rw [key B hB ho.measurableSet]
    have hsub : g '' B ⊆ J := (image_mono hB).trans (mapsTo_iff_image_subset.1 hgJ)
    obtain ⟨A, hA, hAo, hAn⟩ := image_open_line ho hne (hc.mono hB) (hi.mono hB)
    have hu' : ContinuousOn (fun x : ℝ => u x) J :=
      hu.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩
    exact lint_pos hJ.1.measurableSet hsub ((hs.2 A (hA.trans hsub) hAo hAn).trans_le (measure_mono hA)) hu' (γ / 2)

/-- The limit along dyadic circles is unique. -/
theorem dyadic_unique {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {U : Set X} (hU : IsOpen U)
    {m : ℝ → Measure X} {μ ν : Measure X} (hμ : dyadicVague U m μ) (hν : dyadicVague U m ν) : μ = ν := by
  refine Lib.N76_1.vague_unique hU (m := fun _ => μ) ⟨hμ.1, hμ.2.1, fun f _ _ _ => tendsto_const_nhds⟩
    ⟨hν.1, hν.2.1, fun f hf hfc hfD => ?_⟩
  rw [← tendsto_nhds_unique (hμ.2.2.2 f hf hfc hfD) (hν.2.2.2 f hf hfc hfD)]
  exact tendsto_const_nhds

theorem area_eq_areaLimit {γ : ℝ} {U : Window} {h : Fld U} (H : dyadicVague (points U) (localArea γ h) (qArea γ h)) :
    qArea γ h = areaLimit γ h := by
  have he : ∃ μ, dyadicVague (points U) (localArea γ h) μ := ⟨_, H⟩
  have h1 : dyadicVague (points U) (localArea γ h) (areaLimit γ h) := by
    unfold areaLimit dyadicMeasure
    rw [dite_eq_left he]; exact he.choose_spec
  exact dyadic_unique U.isOpen H h1

end MoT.Sk03
