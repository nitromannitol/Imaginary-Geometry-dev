import IGBlueprint.Lib.N11_4SdmLaw

/-! # Node 11.4, the middle of a walk: one stroke in one gate

`Fk k δ C σ x KK`: the record `σ` (a curve in the domain) is the picture of a record of the comparison `C` which is good for 11.1, with the log
density `x` and the laws `KK` of the field. `gate_stage`: for a Borel family of comparisons the law of the stroke in the first domain has
a Borel log density to the law in the second one, and almost all strokes are good. `mix_ana`: the same for an additional condition. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_1FinAff (af Pos)
open IGBlueprint.Lib.N11_1Wid (tallC tallC_valid tall_law)
open IGBlueprint.Lib.Wid (Tall Hh)
open IGBlueprint.Lib.Wid.N11_1Rep (Law)

/-- `σ` is the picture of a good record. -/
def Fk [Tall] (k δ : ℝ) (C : Comparison 1) (σ : Curve) (x : ℝ) (KK : Bool → Measure HField) : Prop :=
  ∃ (e : Curve) (m : Bool → ℂ → ℝ), e.trace ⊆ closure half ∧ C.before.physical e = σ ∧ FacR k (tallC C δ) e x KK m

/-- Measures with positive finite weights have the same null sets. -/
theorem ae_weight {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {g : Y → ℝ} (hg : Measurable g) {p : Y → Prop} :
    (∀ᵐ y ∂weight μ fun y => Real.exp (g y), p y) ↔ ∀ᵐ y ∂μ, p y := by
  have m : Measurable fun y => ENNReal.ofReal (Real.exp (g y)) := (Real.measurable_exp.comp hg).ennreal_ofReal
  refine Iff.trans (ae_withDensity_iff m) ?_
  exact ⟨fun h => h.mono fun y hy => hy (by simpa using Real.exp_pos _), fun h => h.mono fun y hy _ => hy⟩

theorem weight_weight {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) :
    weight (weight μ fun y => Real.exp (f y)) (fun y => Real.exp (g y)) = weight μ fun y => Real.exp (g y + f y) := by
  have m : ∀ {f : Y → ℝ}, Measurable f → Measurable fun y => ENNReal.ofReal (Real.exp (f y)) := fun h => (Real.measurable_exp.comp h).ennreal_ofReal
  refine (withDensity_mul μ (m hf) (m hg)).symm.trans ?_
  show _ = μ.withDensity fun y => ENNReal.ofReal (Real.exp (g y + f y))
  congr 1
  funext y
  show ENNReal.ofReal _ * ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm]

section
variable [Tall] {k δ B : ℝ} {N : ℕ} (hH : Hh * min δ 1 = 1) (hδ : 0 < δ)
include hH hδ

/-- The density of a Borel family of comparisons. -/
theorem dens_fam (hk : ordinary k) {Z : Type} [MeasurableSpace Z] {V : Set Z} {C : Z → Comparison 1}
    (hC : ∀ z ∈ V, Comparison.validW (C z) N B δ) {Lw : Bool → Kernel Z Curve} [∀ t, IsFiniteKernel (Lw t)] (hL : ∀ q ∈ V, ∀ t, (C q).law k t = Lw t q) :
    ∃ g : Z × Curve → ℝ, Measurable g ∧ ∀ z ∈ V, logDensity ((C z).law k true) ((C z).law k false) fun e => g (z, e) := by
  let g : Z × Curve → ℝ := fun y => Real.log (Kernel.rnDeriv (Lw true) (Lw false) y.1 y.2).toReal
  have mg : Measurable g := Real.measurable_log.comp (Kernel.measurable_rnDeriv (Lw true) (Lw false)).ennreal_toReal
  refine ⟨g, mg, fun z hz => ?_⟩
  have vC := N11_3Rmu.valid'_of hδ (hC z hz)
  obtain ⟨g', ok, K, m, hg', -⟩ := Wid.N11_1Rep.exists_ratio Wid.N11_1Rep.all hk (div_pos hδ Wid.Hh_pos) (tallC_valid hH hδ vC)
  rw [tall_law hH hδ vC hk, tall_law hH hδ vC hk] at hg'
  obtain ⟨a1, a2, a3⟩ := hg'
  refine ⟨mg.comp measurable_prodMk_left, a2, ?_⟩
  rw [hL z hz, hL z hz] at a3
  have b1 : (Lw true z).rnDeriv (Lw false z) =ᵐ[Lw false z] fun e => ENNReal.ofReal ((Real.exp ∘ g') e) := by
    rw [a3]
    exact Measure.rnDeriv_withDensity _ (Real.measurable_exp.comp a1).ennreal_ofReal
  have b2 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := Lw true) (η := Lw false) (a := z)
  rw [hL z hz, hL z hz]
  refine a3.trans (withDensity_congr_ae ?_)
  filter_upwards [b1, b2] with e h1 h2
  show ENNReal.ofReal (Real.exp (g' e)) = ENNReal.ofReal (Real.exp (Real.log (Kernel.rnDeriv (Lw true) (Lw false) z e).toReal))
  rw [h2, h1, Function.comp_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- **One stroke in one gate.** -/
theorem gate_stage (HF : FacFullR) (hk : ordinary k) (hB : 0 < B) {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} (hV : Ana V)
    {C : Z → Comparison 1} (hC : ∀ z ∈ V, Comparison.validW (C z) N B δ) (hF : Fam V C)
    {Lw : Bool → Kernel Z Curve} (fin : ∀ t, IsFiniteKernel (Lw t)) (hL : ∀ q ∈ V, ∀ t, (C q).law k t = Lw t q)
    {ph rd : Z × Curve → Curve} (mp : Measurable ph) (mr : Measurable rd)
    (hp : ∀ q ∈ V, (∀ e : Curve, e.trace ⊆ closure half → ph (q, e) = (C q).before.physical e) ∧ ∀ᵐ e ∂(C q).law k false, rd (q, ph (q, e)) = e) :
    ∃ (γ : Z × Curve → ℝ) (G : Set (Z × Curve)), Measurable γ ∧ Ana G ∧ (∀ y ∈ G, y.1 ∈ V ∧ ∃ KK, Fk k δ (C y.1) y.2 (-γ y) KK) ∧
      ∀ q ∈ V, ((C q).law k false).map (C q).before.physical =
          weight (((C q).law k true).map (C q).before.physical) (fun σ => Real.exp (γ (q, σ))) ∧
        ∀ᵐ σ ∂((C q).law k false).map (C q).before.physical, (q, σ) ∈ G := by
  obtain ⟨g, mg, hg⟩ := dens_fam hH hδ hk hC hL
  obtain ⟨G, aG, h1, h2⟩ := HF k δ B N hk hδ hB hH Z V C hV hC hF g mg hg
  have m1 : Measurable fun y : Z × Curve => (y.1, rd y) := measurable_fst.prodMk mr
  have m2 : Measurable fun y : Z × Curve => ph (y.1, rd y) := mp.comp m1
  refine ⟨fun y => -g (y.1, rd y), (fun y => (y.1, rd y)) ⁻¹' G ∩ {y | ph (y.1, rd y) = y.2}, (mg.comp m1).neg,
    (aG.preimage m1).inter (measurableSet_eq_fun m2 measurable_snd).ana, ?_, fun q hq => ?_⟩
  · rintro ⟨q, σ⟩ ⟨h3, h4⟩
    obtain ⟨hq, K, m, hf⟩ := h1 _ h3
    have hh : (rd (q, σ)).trace ⊆ closure half := (hf.1 false).half
    refine ⟨hq, K, rd (q, σ), m, hh, ((hp q hq).1 _ hh).symm.trans h4, ?_⟩
    rw [neg_neg]
    exact hf
  · obtain ⟨p1, p2⟩ := hp q hq
    have hh : ∀ᵐ e ∂(C q).law k false, e.trace ⊆ closure half := (h2 q hq).mono fun e he => by
      obtain ⟨-, K, m, hf⟩ := h1 _ he
      exact (hf.1 false).half
    have ac := (hg q hq).2.1.1
    have hh' : ∀ᵐ e ∂(C q).law k true, e.trace ⊆ closure half := ac.ae_le hh
    have mq : Measurable fun e => ph (q, e) := mp.comp measurable_prodMk_left
    have e0 : ((C q).law k false).map (C q).before.physical = ((C q).law k false).map fun e => ph (q, e) :=
      Measure.map_congr (hh.mono fun e he => (p1 e he).symm)
    have e1 : ((C q).law k true).map (C q).before.physical = ((C q).law k true).map fun e => ph (q, e) :=
      Measure.map_congr (hh'.mono fun e he => (p1 e he).symm)
    have p2' : ∀ᵐ e ∂(C q).law k true, rd (q, ph (q, e)) = e := ac.ae_le p2
    have mrq : Measurable fun σ => rd (q, σ) := mr.comp measurable_prodMk_left
    have fm := flip_map (f := fun e => ph (q, e)) (r := fun σ => rd (q, σ)) mq mrq (hg q hq) p2'
    rw [e0, e1]
    refine ⟨fm, ?_⟩
    have : IsFiniteMeasure ((C q).law k false) := by rw [hL q hq]; infer_instance
    refine ae_map_ana mq (S := {σ | (q, σ) ∈ (fun y : Z × Curve => (y.1, rd y)) ⁻¹' G ∩ {y | ph (y.1, rd y) = y.2}})
      (((aG.preimage m1).inter (measurableSet_eq_fun m2 measurable_snd).ana).preimage (measurable_prodMk_left (x := q))) ?_
    filter_upwards [p2, h2 q hq] with e h3 h4
    refine ⟨?_, ?_⟩
    · show (q, rd (q, ph (q, e))) ∈ G
      rwa [h3]
    · show ph (q, rd (q, ph (q, e))) = ph (q, e)
      rw [h3]

omit hH hδ in
/-- The two worlds of a good record. -/
theorem Fk.tilt (h1 : PairStep) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hk : ordinary k) (hB : 0 < B) {C : Comparison 1} (hC : Comparison.validW C N B δ)
    {σ : Curve} {x : ℝ} {KK : Bool → Measure HField} (h : Fk k δ C σ (-x) KK) :
    Tilt (ini₀ k δ C true) (ini₀ k δ C false) (ob k δ C true (KK true)) (ob k δ C false (KK false)) x := by
  obtain ⟨e, m, -, -, hl, D, hD, d1, d2⟩ := h
  obtain ⟨c, -, hc⟩ := obs_pair hH hδ h1 hk hB N
  have := (hc C C hC hC (fun _ _ => rfl) (fun q hq => side_read hδ hC hC (fun q hq => ?_) false false q hq) true true _ _ _ _ _ _ (hl true)
    (law_zero hH hδ hk hC true)).1.1
  · have := Tilt.symm' (x := -x) this hD d1 d2
    rwa [neg_neg] at this
  · obtain ⟨-, -, -, h4, -⟩ := (N11_3Rmu.valid'_of hδ hC).2.2.2.1 false |>.2.2.1 0
    obtain ⟨s, x, -, e, -⟩ := h4 q hq
    have e' : C.before.gate 0 q = realPt x := e
    rw [e']
    exact N11_4Ext.sameReading_boundary _ (N2_9.realPt_mem_closure_half x) (N15_6P.realPt_not_half x)

end

end IGBlueprint.Lib.N11_4Sdm
