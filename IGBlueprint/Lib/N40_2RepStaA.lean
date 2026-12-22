import IGBlueprint.Lib.N40_2RepTurnB
import IGBlueprint.Lib.N40_2RepNull
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N21_2FinObs

/-!
# Node 40.2, repaired form: tools for the start of the origin ray

`ae_exists_lift`: if the conditional law is the image under `red` of a law on a larger space, then almost every sample has a
preimage under `red` in a given set of full conditional mass. `RadEq`: a Borel relation which implies the equality of two
radial paths. `stR m z`: the state which is read from the record `z` of the past, with `m` more turns.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N29_1 (ExteriorRecord)

theorem ae_base {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → A}
    (hF : AEMeasurable F P) {κ : Kernel A Y} [IsMarkovKernel κ] {S : Set (A × Y)} (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂P, ∀ᵐ y ∂κ (F ω), (F ω, y) ∈ S) : ∀ᵐ z ∂P.map F, ∀ᵐ y ∂κ z, (z, y) ∈ S := by
  have hM : MeasurableSet {z | κ z (Prod.mk z ⁻¹' Sᶜ) = 0} :=
    (Kernel.measurable_kernel_prodMk_left hS.compl) (measurableSet_singleton 0)
  exact (ae_map_iff hF hM).2 h

/-- A property of almost every sample of the conditional law holds for almost every sample. -/
theorem ae_given {Ω A Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → A} {G : Ω → Y} {L : A → Measure Y} (hG : Given P F G L) {S : Set (A × Y)}
    (hS : MeasurableSet S) (h : ∀ᵐ ω ∂P, ∀ᵐ y ∂L (F ω), (F ω, y) ∈ S) : ∀ᵐ ω ∂P, (F ω, G ω) ∈ S := by
  obtain ⟨κ, hκ, hκL⟩ := N1_1.exists_markov_version hG.2.2.1 hG.2.2.2.1
  refine N1_1.ae_of_given hG hS ?_
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ y ∂κ (F ω), (F ω, y) ∈ S := by
    filter_upwards [h, ae_of_ae_map hG.1 hκL] with ω h2 h3
    rw [h3]; exact h2
  filter_upwards [ae_base hG.1 hS h1, hκL] with z h2 h3
  rw [← h3]; exact h2

/-- **Samples of a reduced conditional law lift to a set of full mass.** -/
theorem ae_exists_lift {Ω A D B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace B]
    [MeasurableSpace C] [StandardBorelSpace B] [Nonempty B] [Nonempty D] [Nonempty C] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → A} {G : Ω → D} {H : Ω → C} {L : A → Measure (D × B)} {red : B → C}
    (hr : Measurable red) (hd : MeasurableSet {x : B × C | red x.1 = x.2})
    (hG : Given P F (fun ω => (G ω, H ω)) fun z => (L z).map fun x => (x.1, red x.2))
    (hL : AEMeasurable L (P.map F)) (hp : ∀ᵐ z ∂P.map F, IsProbabilityMeasure (L z))
    {S : Set (A × (D × B))} (hS : MeasurableSet S) (h : ∀ᵐ ω ∂P, ∀ᵐ y ∂L (F ω), (F ω, y) ∈ S) :
    ∀ᵐ ω ∂P, ∃ b, red b = H ω ∧ (F ω, (G ω, b)) ∈ S := by
  have hμ : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  obtain ⟨κ, hκ, hκL⟩ := N1_1.exists_markov_version hL hp
  obtain ⟨κ', hκ', hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hT : Measurable fun x : D × B => (x.1, red x.2) := measurable_fst.prodMk (hr.comp measurable_snd)
  have h1 : P.map (fun ω => (F ω, (G ω, H ω))) =
      ((P.map F) ⊗ₘ κ).map fun x : A × (D × B) => (x.1, (x.2.1, red x.2.2)) := by
    rw [hlaw]
    have h2 : κ' =ᵐ[P.map F] κ.map fun x : D × B => (x.1, red x.2) := by
      filter_upwards [hκL, hκK] with z h3 h4
      rw [h4, Kernel.map_apply _ hT, h3]
    rw [Measure.compProd_congr h2, Measure.compProd_map hT]
    rfl
  let Ψ : A × (D × B) → ((A × D) × C) × B := fun x => (((x.1, x.2.1), red x.2.2), x.2.2)
  have hΨ : Measurable Ψ := ((measurable_fst.prodMk measurable_snd.fst).prodMk (hr.comp measurable_snd.snd)).prodMk
    measurable_snd.snd
  let J := ((P.map F) ⊗ₘ κ).map Ψ
  have hJ : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  have hM : Measurable fun x : A × (D × B) => (x.1, (x.2.1, red x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (hr.comp measurable_snd.snd))
  have hR : Measurable fun x : A × (D × C) => ((x.1, x.2.1), x.2.2) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hF3 : AEMeasurable (fun ω => (F ω, (G ω, H ω))) P := hG.1.prodMk hG.2.1
  have h3 : J.fst = P.map fun ω => ((F ω, G ω), H ω) := by
    have e1 : P.map (fun ω => ((F ω, G ω), H ω)) =
        (P.map fun ω => (F ω, (G ω, H ω))).map fun x => ((x.1, x.2.1), x.2.2) :=
      (AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hF3).symm
    rw [e1, h1, Measure.map_map hR hM]
    exact Measure.map_map measurable_fst hΨ
  let Q : Set (((A × D) × C) × B) := {x | (x.1.1.1, (x.1.1.2, x.2)) ∈ S ∧ red x.2 = x.1.2}
  have hQ : MeasurableSet Q :=
    ((measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd)) hS).inter
      ((measurable_snd.prodMk measurable_fst.snd) hd)
  have h4 : ∀ᵐ x ∂J, x ∈ Q := by
    refine (ae_map_iff hΨ.aemeasurable hQ).2 ?_
    have h5 : ∀ᵐ x ∂(P.map F) ⊗ₘ κ, x ∈ S := by
      rw [Measure.ae_compProd_iff (p := fun x => x ∈ S) hS]
      refine ae_base hG.1 hS ?_
      filter_upwards [h, ae_of_ae_map hG.1 hκL] with z h6 h7
      rw [h7]; exact h6
    exact h5.mono fun x hx => ⟨hx, rfl⟩
  rw [← J.disintegrate J.condKernel] at h4
  have h5 := Measure.ae_ae_of_ae_compProd h4
  rw [h3] at h5
  have h6 := ae_of_ae_map ((hG.1.prodMk hG.2.1.fst).prodMk hG.2.1.snd) h5
  filter_upwards [h6] with ω hω
  obtain ⟨b, hb, hb'⟩ := hω.exists
  exact ⟨b, hb', hb⟩

/-! ### Equality of radial paths -/

/-- A Borel relation which implies equality. -/
def RadEq : Set (Radial × Radial) :=
  {x | x.1 ∈ N21_3.Cset ∧ x.2 ∈ N21_3.Cset ∧ x.1.life = x.2.life ∧
    (∀ s : ℚ, x.1.W (s : ℝ).toNNReal = x.2.W (s : ℝ).toNNReal) ∧
    ∀ (i : ℕ) (s : ℚ), x.1.V i (s : ℝ).toNNReal = x.2.V i (s : ℝ).toNNReal}

theorem measurableSet_RadEq : MeasurableSet RadEq := by
  have hW (t : ℝ≥0) := N21_2Fin.measurable_radW t
  have hV (i : ℕ) (t : ℝ≥0) := N21_2Fin.measurable_radV i t
  have hl := N21_2Fin.measurable_radlife
  refine (measurable_fst N21_3.measurableSet_Cset).inter ((measurable_snd N21_3.measurableSet_Cset).inter
    ((measurableSet_eq_fun (hl.comp measurable_fst) (hl.comp measurable_snd)).inter (MeasurableSet.inter ?_ ?_)))
  · exact measurableSet_setOfPred.2 (Measurable.forall fun s => measurableSet_setOfPred.1
      (measurableSet_eq_fun ((hW _).comp measurable_fst) ((hW _).comp measurable_snd)))
  · exact measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.forall fun s => measurableSet_setOfPred.1
      (measurableSet_eq_fun ((hV i _).comp measurable_fst) ((hV i _).comp measurable_snd)))

theorem radEq_refl {d : Radial} (h : d ∈ N21_3.Cset) : (d, d) ∈ RadEq := ⟨h, h, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem eq_of_rat {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s : ℚ, f (s : ℝ).toNNReal = g (s : ℝ).toNNReal) : f = g := by
  have h1 : (fun x : ℝ => f x.toNNReal) = fun x : ℝ => g x.toNNReal :=
    Rat.denseRange_cast.equalizer (hf.comp continuous_real_toNNReal) (hg.comp continuous_real_toNNReal) (funext h)
  funext t
  simpa using congrFun h1 t

theorem eq_of_radEq {d d' : Radial} (h : (d, d') ∈ RadEq) : d = d' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨W, V, l⟩ := d
  obtain ⟨W', V', l'⟩ := d'
  have e1 : W = W' := eq_of_rat h1.1 h2.1 h4
  have e2 : V = V' := funext fun i => eq_of_rat (h1.2 i) (h2.2 i) (h5 i)
  have e3 : l = l' := h3
  rw [e1, e2, e3]

/-! ### The state from the record -/

/-- The state at the time `s`, read from the record; `m` counts the turns of the lift. -/
def stR (ρ s : ℝ) (m : ℤ) (z : ExteriorRecord) : St :=
  (fun t => -z.2.2.w + m * fullTurn + N21_2Fin.liftInc (fun r => (z.2.1 r).1) s t, fun t => (z.2.1 t).2.1, s, [],
    CircleWord.reciprocal (z.2.2.w - m * fullTurn) (RMk.headV z.2.2 - m * fullTurn) ρ)

theorem measurable_stR (ρ s : ℝ) (m : ℤ) : Measurable (stR ρ s m) := by
  have hz : Measurable fun z : ExteriorRecord => z.2.2 := measurable_snd.snd
  have hc : Measurable fun z : ExteriorRecord => fun r => (z.2.1 r).1 :=
    Measurable.of_eval fun r => ((measurable_pi_apply r).comp measurable_snd.fst).fst
  refine (Measurable.of_eval fun t => ?_).prodMk ((Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_snd.fst).snd.fst).prodMk (measurable_const.prodMk
      (measurable_const.prodMk ((N20_0.measurable_reciprocalWord ρ).comp
        (((RMk.measurable_cw.comp hz).sub_const _).prodMk ((RMk.measurable_headV.comp hz).sub_const _))))))
  exact ((RMk.measurable_cw.comp hz).neg.add_const _).add ((N21_2Fin.measurable_liftInc s t).comp hc)

theorem tw_reciprocal (c w v ρ : ℝ) : tw c (CircleWord.reciprocal w v ρ) = CircleWord.reciprocal (w + c) (v + c) ρ := rfl

/-- The state from the record is the state of a lift of the ray. -/
theorem stR_eq {e : PlaneRay} (hU : Continuous e.U) (ρ s : ℝ) {m i : ℤ} (h : (e.addIndex i).U s = -e.w s + m * fullTurn) :
    stR ρ s m (e.record ρ s) =
      (((e.addIndex i).absolute s).U, ((e.addIndex i).absolute s).X, s, [], (e.addIndex i).lifted ρ s) := by
  have h' : e.U s + i * fullTurn = -e.w s + m * fullTurn := h
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (Prod.ext rfl (Prod.ext rfl ?_)))
  · show -e.w s + m * fullTurn + N21_2Fin.liftInc (fun r => cis (e.U (min r s))) s t = e.U (min s t) + i * fullTurn
    rw [N21_2Fin.liftInc_cis (u := fun r => e.U (min r s)) (hU.comp (continuous_id.min continuous_const)), min_self,
      min_comm t s]
    linarith
  · show e.X (min t s) = e.X (min s t)
    rw [min_comm]
  · show CircleWord.reciprocal (e.w s - m * fullTurn) (e.v s - m * fullTurn) ρ =
      CircleWord.reciprocal (-(e.U s + i * fullTurn)) (-(e.U s + i * fullTurn + e.X s)) ρ
    have e1 : e.w s - m * fullTurn = -(e.U s + i * fullTurn) := by rw [h']; ring
    have e2 : e.v s - m * fullTurn = -(e.U s + i * fullTurn + e.X s) := by
      rw [h']; unfold PlaneRay.v; ring
    rw [e1, e2]

end IGBlueprint.Lib.N40_2Rep
