import IGBlueprint.Lib.N11_1WidRAsmB
import IGBlueprint.Lib.N11_1WidRTop
import IGBlueprint.Lib.N11_4RfcLus
import Mathlib.MeasureTheory.SetAlgebra

/-! # Node 11.4, `FacFullR`: the ratio with the density, and Borel tools

* `exists_ratioR`: `Wid.N11_1Rep.exists_ratio` before the affinities are taken: for almost every record the laws in the gates differ by the density of the
  laws before the curve. Any everywhere positive and finite version `D` of this density may be used.
* `exists_dens`: for two measurable families of equivalent laws the density can be chosen jointly measurable, positive and finite.
* `meas_dens`: the equation `c • μ = ν.withDensity D` is a Borel condition on the parameter. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sfr
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinAff (Pos ratio)
open IGBlueprint.Lib.N11_1FinDefs (pull_meas)
open IGBlueprint.Lib.Wid (Tall)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs initial measurable_obs)
open IGBlueprint.Lib.Wid.N11_1Rep (Law finite_records joint_eq all)

/-! ### The ratio -/

section ratio
variable [Tall] {n N : ℕ} {k δ B : ℝ}

theorem prob_initial (k : ℝ) {P : Wid.Partition n} (hP : P.valid N B δ) : IsProbabilityMeasure (initial k P) := by
  have : IsProbabilityMeasure (P.d.w.field k) := N7_1F.isProb_word k _
  exact (Measure.isProbabilityMeasure_map_iff (measurable_obs hP).aemeasurable).2 this

/-- What is true for almost every row before the curve is true for almost every row beside a record. -/
theorem ae_joint (hk : 0 < k) {P : Wid.Partition n} (hP : P.valid N B δ) {S : PrefixStop}
    (h1 : NullMeasurableSet {c | P.confined S c} (chordal k P.d.w))
    (h2 : AEMeasurable (P.read S) ((chordal k P.d.w).restrict {c | P.confined S c})) {p : Row n → Prop} (h : ∀ᵐ y ∂initial k P, p y) :
    ∀ᵐ q ∂Wid.N11_1FinDefs.joint k P S, p q.2 := by
  have ho : Measurable (obs k P) := measurable_obs hP
  have hw : P.d.w.ordered := hP.1.1.1
  have a : AEMeasurable (fun q : Stage × HField => (P.read S q.1.path, obs k P q.2)) ((coupled k P.d.w).restrict {q | P.confined S q.1.path}) :=
    AEMeasurable.prodMk (pull_meas hk hw h1 h2).2.1 (ho.comp measurable_snd).aemeasurable
  refine ae_of_ae_map measurable_snd.aemeasurable (p := p) ?_
  unfold Wid.N11_1FinDefs.joint
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a]
  have e : (coupled k P.d.w).map (fun q : Stage × HField => obs k P q.2) = initial k P := by
    unfold initial
    rw [← N4_1.coupled_snd' hk hw, Measure.map_map ho measurable_snd]
    rfl
  have h3 : ((coupled k P.d.w).restrict {q | P.confined S q.1.path}).map (fun q : Stage × HField => obs k P q.2) ≤ initial k P := by
    rw [← e]; exact Measure.map_mono Measure.restrict_le_self (ho.comp measurable_snd)
  exact h3.absolutelyContinuous.ae_le h

/-- **The ratio of the two experiments, with the density.** -/
theorem exists_ratioR (hk : ordinary k) (hδ : 0 < δ) {C : Wid.Comparison n} (hC : C.valid N B δ) {D : Row n → ℝ≥0∞} (hD : Pos D)
    (e₁ : initial k (C.A true) = (initial k (C.A false)).withDensity D) :
    ∃ (g : Curve → ℝ) (K : Bool → Curve → Measure HField), logDensity (C.law k true) (C.law k false) g ∧
      ∀ᵐ c ∂C.law k false, (∀ t, ∃ m, Law k (C.A t) c (K t c) m) ∧
        ENNReal.ofReal (Real.exp (g c)) • (K true c).map (obs k (C.A true)) = ((K false c).map (obs k (C.A false))).withDensity D := by
  have hv := hC.2.2.2.1
  have hrd := fun t => all.read all.conv k δ B n N hk hδ (C.A t) C.S (hv t) hC.1
  choose h1 h2 h3 K hK d f using hrd
  obtain ⟨D', hD', z1, z2⟩ := Wid.N11_1Rep.exchange all.start all.one all.step all.fin all.cap hk hδ hC h1 h2
  have := prob_initial k (hv false)
  have hDD : D' =ᵐ[initial k (C.A false)] D := (withDensity_eq_iff_of_sigmaFinite hD'.1.aemeasurable hD.1.aemeasurable).1 (z1.symm.trans e₁)
  rw [withDensity_congr_ae (ae_joint hk.1 (hv false) (h1 false) (h2 false) hDD)] at z2
  have fin := fun t => finite_records hk.1 (hv t) C.S
  rw [joint_eq hk.1 (hv true) (h1 true) (h2 true) (d true), joint_eq hk.1 (hv false) (h1 false) (h2 false) (d false)] at z2
  have hKm := fun t => Kernel.IsMarkovKernel.map (K t) (measurable_obs (k := k) (hv t))
  obtain ⟨r1, r2, r3⟩ := ratio hD z2
  set r : Curve → ℝ≥0∞ := fun e => ∫⁻ y, D y ∂((K false).map (obs k (C.A false))) e with hr
  have hac : (C.A true).records k C.S ≪ (C.A false).records k C.S := by
    rw [r2]; exact withDensity_absolutelyContinuous _ _
  have hac' : (C.A false).records k C.S ≪ (C.A true).records k C.S := by
    rw [r2]; exact withDensity_absolutelyContinuous' r1.aemeasurable (r3.mono fun e he => he.1)
  have hle : C.law k false ≪ (C.A false).records k C.S := Measure.restrict_le_self.absolutelyContinuous
  have hx : ∀ e, r e ≠ 0 → r e ≠ ∞ → ENNReal.ofReal (Real.exp (Real.log (r e).toReal)) = r e := fun e h h' => by
    rw [Real.exp_log (ENNReal.toReal_pos h h'), ENNReal.ofReal_toReal h']
  refine ⟨fun e => Real.log (r e).toReal, fun t => K t, ⟨Real.measurable_log.comp r1.ennreal_toReal, ⟨hac.restrict _, hac'.restrict _⟩, ?_⟩, hle.ae_le ?_⟩
  · unfold Wid.Comparison.law IGBlueprint.weight
    rw [r2, restrict_withDensity hC.2.1]
    refine withDensity_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [r3] with e he
    exact (hx e he.1 he.2.1).symm
  · filter_upwards [r3, f false, hac'.ae_le (f true)] with e he hf0 hf1
    refine ⟨fun t => by cases t; exacts [hf0, hf1], ?_⟩
    have h4 := he.2.2
    rw [Kernel.map_apply _ (measurable_obs (hv _)), Kernel.map_apply _ (measurable_obs (hv _))] at h4
    have h5 : r e = ∫⁻ y, D y ∂((K false e).map (obs k (C.A false))) := by
      show ∫⁻ y, D y ∂((K false).map (obs k (C.A false))) e = _
      rw [Kernel.map_apply _ (measurable_obs (hv _))]
    rw [hx e he.1 he.2.1, h5]
    exact h4

/-- The laws before the curve have a density. -/
theorem init_equiv (hk : ordinary k) (hδ : 0 < δ) {C : Wid.Comparison n} (hC : C.valid N B δ) :
    initial k (C.A true) ≪ initial k (C.A false) ∧ initial k (C.A false) ≪ initial k (C.A true) := by
  have hv := hC.2.2.2.1
  have hrd := fun t => all.read all.conv k δ B n N hk hδ (C.A t) C.S (hv t) hC.1
  choose h1 h2 h3 K hK d f using hrd
  obtain ⟨D, hD, z1, -⟩ := Wid.N11_1Rep.exchange all.start all.one all.step all.fin all.cap hk hδ hC h1 h2
  rw [z1]
  exact ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' hD.1.aemeasurable (ae_of_all _ fun y => (hD.2 y).1)⟩

end ratio

/-! ### Borel tools -/

section borel
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **A jointly measurable density**, positive and finite everywhere. -/
theorem exists_dens [MeasurableSpace.CountablyGenerated Y] {μ ν : X → Measure Y} (hμ : Measurable μ) (hν : Measurable ν)
    [∀ x, IsProbabilityMeasure (μ x)] [∀ x, IsProbabilityMeasure (ν x)] (h : ∀ x, μ x ≪ ν x ∧ ν x ≪ μ x) :
    ∃ D : X × Y → ℝ≥0∞, Measurable D ∧ ∀ x, Pos (fun y => D (x, y)) ∧ μ x = (ν x).withDensity fun y => D (x, y) := by
  let K : Kernel X Y := ⟨μ, hμ⟩
  let L : Kernel X Y := ⟨ν, hν⟩
  have : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x))⟩
  have : IsMarkovKernel L := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (ν x))⟩
  let g : X × Y → ℝ≥0∞ := fun q => Kernel.rnDeriv K L q.1 q.2
  have hg : Measurable g := Kernel.measurable_rnDeriv K L
  have hS : MeasurableSet {q | g q ≠ 0 ∧ g q ≠ ∞} := (hg (measurableSet_singleton 0).compl).inter (hg (measurableSet_singleton ∞).compl)
  have hD : Measurable fun q => if g q ≠ 0 ∧ g q ≠ ∞ then g q else 1 := Measurable.ite hS hg measurable_const
  refine ⟨_, hD, fun x => ⟨⟨hD.comp measurable_prodMk_left, fun y => ?_⟩, ?_⟩⟩
  · by_cases hy : g (x, y) ≠ 0 ∧ g (x, y) ≠ ∞
    · simp only [ite_eq_left hy]; exact hy
    · simp only [ite_eq_right hy]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (μ x) (ν x) (h x).1]
    refine withDensity_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x), Measure.rnDeriv_lt_top (μ x) (ν x), Measure.rnDeriv_pos' (h x).2]
      with y h1 h2 h3
    have h4 : g (x, y) = (μ x).rnDeriv (ν x) y := h1
    rw [ite_eq_left (by rw [h4]; exact ⟨h3.ne', h2.ne⟩), h4]

/-- Two laws of which the first is finite agree if they agree on a countable algebra. -/
theorem eq_iff_alg [MeasurableSpace.CountablyGenerated Y] {μ ν : Measure Y} [IsFiniteMeasure μ] :
    μ = ν ↔ ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y), μ s = ν s := by
  refine ⟨fun h s _ => by rw [h], fun h => ?_⟩
  have hA := isSetAlgebra_generateSetAlgebra (𝒜 := MeasurableSpace.countableGeneratingSet Y)
  exact ext_of_generate_finite _ (by rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet])
    (fun s hs t ht _ => hA.inter_mem hs ht) h (h _ hA.univ_mem)

/-- **The equation with the density is a Borel condition.** -/
theorem meas_dens [MeasurableSpace.CountablyGenerated Y] {μ ν : X → Measure Y} (hμ : Measurable μ) (hν : Measurable ν)
    [∀ x, IsProbabilityMeasure (μ x)] [∀ x, IsProbabilityMeasure (ν x)] {c : X → ℝ} (hc : Measurable c) {D : X × Y → ℝ≥0∞} (hD : Measurable D) :
    MeasurableSet {x | ENNReal.ofReal (c x) • μ x = (ν x).withDensity fun y => D (x, y)} := by
  let L : Kernel X Y := ⟨ν, hν⟩
  have : IsMarkovKernel L := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (ν x))⟩
  let M : Kernel X Y := L.withDensity fun x y => D (x, y)
  have hM : ∀ x, M x = (ν x).withDensity fun y => D (x, y) := fun x => Kernel.withDensity_apply L (f := fun x y => D (x, y)) hD x
  have e : {x | ENNReal.ofReal (c x) • μ x = (ν x).withDensity fun y => D (x, y)} =
      ⋂ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y), {x | ENNReal.ofReal (c x) * μ x s = M x s} := by
    ext x
    have : IsFiniteMeasure (ENNReal.ofReal (c x) • μ x) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    simp only [mem_iInter, mem_ofPred_eq]
    rw [← hM x, eq_iff_alg]
    rfl
  rw [e]
  refine MeasurableSet.biInter (countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet)) fun s hs => ?_
  have ms : MeasurableSet s := by
    rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := Y), ← generateFrom_generateSetAlgebra_eq]
    exact MeasurableSpace.measurableSet_generateFrom hs
  exact measurableSet_eq_fun (hc.ennreal_ofReal.mul ((Measure.measurable_coe ms).comp hμ)) (M.measurable_coe ms)

end borel

end IGBlueprint.Lib.N11_4Sfr
