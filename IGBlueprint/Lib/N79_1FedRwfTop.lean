import IGBlueprint.Lib.N79_1FedRwfMov
import IGBlueprint.Lib.N79_1FedRwfCod
import IGBlueprint.Lib.N79_1FedRwdSml
import IGBlueprint.Lib.N79_1FedPsdMea
import IGBlueprint.S05

/-!
# `RawFlat` of node 79.1: the assembly

`line_given`: the law of the line of angle 0 and its field given the line of angle `θ`, with the root at 0, from node 5.3. `fibre_law`: this law is the image of the
conditional law of the whole field. `rawFlat_of_parts`: `RawFlat` from the five parts of `N79_1FedRwfPts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRwf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd
open IGBlueprint.AnnularCut (halfDisc)

attribute [-instance] curveTopology

/-- **The conditional law of a function of the point.** -/
theorem fibre_law {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hF : Measurable F) (hG : Measurable G) (h : Given P F G K) :
    ∀ᵐ c ∂P.map F, (condDistrib id F P c).map G = K c := by
  obtain ⟨κ, hκ, hκK, hp⟩ := N1_1.map_pair_eq_compProd h
  have e1 : P.map F ⊗ₘ (condDistrib id F P).map G = P.map F ⊗ₘ κ := by
    rw [← hp, Measure.compProd_map hG, compProd_map_condDistrib hF.aemeasurable aemeasurable_id, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have : IsMarkovKernel ((condDistrib id F P).map G) := Kernel.IsMarkovKernel.map _ hG
  filter_upwards [Kernel.ae_eq_of_compProd_eq e1, hκK] with c h1 h2
  rw [← h2, ← h1, Kernel.map_apply _ hG]

/-- The value of the condition holds in the fibre. -/
theorem fibre_eq {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} (hF : Measurable F) (hX : MeasurableSet {z : X × X | z.1 = z.2}) {Q : Ω → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ c ∂P.map F, ∀ᵐ ω ∂condDistrib id F P c, F ω = c ∧ Q ω := by
  refine Measure.ae_ae_of_ae_compProd (p := fun q : X × Ω => F q.2 = q.1 ∧ Q q.2) ?_
  rw [compProd_map_condDistrib hF.aemeasurable aemeasurable_id]
  have h1 : ∀ᵐ q ∂P.map fun ω => (F ω, id ω), F q.2 = q.1 :=
    (ae_map_iff (hF.prodMk measurable_id).aemeasurable (hX.preimage ((hF.comp measurable_snd).prodMk measurable_fst))).2 (.of_forall fun _ => rfl)
  have h2 : (P.map fun ω => (F ω, id ω)).map Prod.snd = P := by
    rw [Measure.map_map measurable_snd (hF.prodMk measurable_id)]; exact Measure.map_id
  rw [← h2] at h
  exact h1.and (ae_of_ae_map measurable_snd.aemeasurable h)

/-- The angle is a constant added to the field. -/
theorem shift_angle (q x θ : ℝ) (h : HField) : N79Transfer.shift q x θ h = IGBlueprint.shift (N79Transfer.shift q x 0 h) (θ * chi q) := by
  have h1 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := fun z => z + (x : ℂ)) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
    (N79Transfer.mapsTo_shift x) (g := fun _ => 0 * chi q) (g' := fun _ => θ * chi q) continuousOn_const 0 (-(θ * chi q)) (fun z _ => by ring) h
  have h0 : IGBlueprint.shift h 0 = h := by
    ext φ; rw [N21_2Fin.shift_apply, zero_mul, add_zero]
  rw [h0, zero_sub, neg_neg] at h1
  exact h1

theorem shift_back (h : HField) (a : ℝ) : IGBlueprint.shift (IGBlueprint.shift h a) (-a) = h := by
  ext φ; rw [N21_2Fin.shift_apply, N21_2Fin.shift_apply]; ring

/-- The line of angle `θ` with the root at 0. -/
def ln (q : ℝ) (b : Steps) (x θ : ℝ) (h : HField) : Curve := graphPath q (b.word q x θ) (N79Transfer.shift q x θ h)

theorem ln_meas {q : ℝ} (hq : 0 < q) (b : Steps) (x θ : ℝ) : Measurable (ln q b x θ) :=
  (N15_6.fieldGraph_graphPath hq (N5_2.word_ordered b q x θ)).1.comp (N79Transfer.measurable_shift q x θ)

/-- **The line of angle 0 given the line of angle `θ`**, from node 5.3. -/
theorem line_given {q : ℝ} (hq : flowing q) {b : Steps} (hb : b.valid) (hc : Const b) {x θ : ℝ} (hθ : θ ≠ 0) (r0 : (b.word q x 0).ready) (r1 : (b.word q x θ).ready) :
    ∃ (s : Side) (β : ℝ), -2 < β ∧ Conditional b.law (ln q b x θ) (fun h => (ln q b x 0 h, N79Transfer.shift q x 0 h)) (ReadsSecond q s (b.word q x 0) β) := by
  have hP := HalfDiscLine.prob_steps hb
  have l0 := legal_of_const hq.1 hb hc r0
  have l1 := legal_of_const hq.1 hb hc r1
  have hχ := N27_3K7.chi_pos hq
  have hlm := N5_3.lam_pos hq.1
  have p0 : PathOf q (b.word q x 0) b.law (N79Transfer.shift q x 0) (ln q b x 0) := N14_1.pathOf_graphPath hq.1 l0.1 (N79Transfer.field_law hq.1 hb x 0 r0).1
  have p1 : PathOf q (b.word q x θ) b.law (N79Transfer.shift q x θ) (ln q b x θ) := N14_1.pathOf_graphPath hq.1 l1.1 (N79Transfer.field_law hq.1 hb x θ r1).1
  have hh : ∀ y, y ∉ (b.word q x 0).marks → y ∉ (b.word q x θ).marks → (b.word q x θ).heights q y = (b.word q x 0).heights q y + θ * chi q := fun y h1 h2 => by
    rw [N5_2Fin.word_heights hq.1 hb _ _ h1, N5_2Fin.word_heights hq.1 hb _ _ h2]; ring
  rcases lt_or_gt_of_ne hθ with h | h
  · have hd : 0 < -(θ * chi q) := by nlinarith
    refine ⟨.left, -(θ * chi q) / lam q - 2, by linarith [div_pos hd hlm], ?_⟩
    refine (n5_3 b.law hP q (-(θ * chi q)) ⟨hq.1, hq.2.le⟩ hd _ _ l0 l1 (fun y hy => ?_) (fun e => absurd e hq.2.ne) (N79Transfer.shift q x 0) (ln q b x 0) (ln q b x θ) p0 ?_).2
    · rw [hh y (fun h => hy (.inl h)) fun h => hy (.inr h)]; ring
    · have : (fun ω => IGBlueprint.shift (N79Transfer.shift q x 0 ω) (-(-(θ * chi q)))) = N79Transfer.shift q x θ := funext fun ω => by rw [neg_neg, ← shift_angle]
      rw [this]; exact p1
  · have hd : 0 < θ * chi q := mul_pos h hχ
    refine ⟨.right, θ * chi q / lam q - 2, by linarith [div_pos hd hlm], ?_⟩
    have e : (fun ω => IGBlueprint.shift (N79Transfer.shift q x θ ω) (-(θ * chi q))) = N79Transfer.shift q x 0 := funext fun ω => by rw [shift_angle q x θ, shift_back]
    have := (n5_3 b.law hP q (θ * chi q) ⟨hq.1, hq.2.le⟩ hd _ _ l1 l0 (fun y hy => hh y (fun h => hy (.inr h)) fun h => hy (.inl h)) (fun e => absurd e hq.2.ne)
      (N79Transfer.shift q x θ) (ln q b x θ) (ln q b x 0) p1 (by rw [e]; exact p0)).1
    simpa only [congrFun e] using this

/-- **`RawFlat` from the five parts.** -/
theorem rawFlat_of_parts (g1 : ChartPart) (g2 : BranchPart) (g3 : ArcPart) (g4 : LinePart) (g5 : EventPart) : RawFlat := by
  intro q hq V hV b hb hc x θ hθ r0 r1 o ρ hρ D _
  have hP := HalfDiscLine.prob_steps hb
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have l1 := legal_of_const hq.1 hb hc r1
  have f0 : ∀ h, b.line q x 0 h = (ln q b x 0 h).map (translate (x : ℂ)) := (N79Transfer.field_law hq.1 hb x 0 r0).2
  have f1 : ∀ h, b.line q x θ h = (ln q b x θ h).map (translate (x : ℂ)) := (N79Transfer.field_law hq.1 hb x θ r1).2
  obtain ⟨s, β, hβ, K, hG, hR⟩ := line_given hq hb hc hθ r0 r1
  have mM := ln_meas hq.1 b x θ
  have mL : Measurable fun h => (ln q b x 0 h, N79Transfer.shift q x 0 h) := (ln_meas hq.1 b x 0).prodMk (N79Transfer.measurable_shift q x 0)
  set g : Curve → ℕ → ℝ := fun c => code (wallOf (c.map (translate (x : ℂ))) o ρ) with hg
  have mg : Measurable g := (code_meas o ρ).comp (N17_2Chart.continuous_mapCurve (tr_cont x)).measurable
  have hX : MeasurableSet {z : (ℕ → ℝ) × (ℕ → ℝ) | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hC : MeasurableSet {z : Curve × Curve | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  -- the wall line is good
  have hgood : ∀ᵐ c ∂b.law.map (ln q b x θ), N4_5I.Good c := by
    have p1 := N14_1.pathOf_graphPath hq.1 l1.1 (N79Transfer.field_law hq.1 hb x θ r1).1
    have e : b.law.map (ln q b x θ) = chordal q (b.word q x θ) := by
      rw [← N15_6.paired_fst hq.1 l1.1, ← p1.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p1.1]; rfl
    rw [e]; exact N4_5I.C3a q _ ⟨hq.1, hq.2.le⟩ r1 l1
  -- no common arc, with the root at 0
  have hsimp : ∀ᵐ h ∂b.law, Apart (ln q b x 0 h) (ln q b x θ h) ∧ (ln q b x 0 h).Simple := by
    have h1 := ae_of_ae_map (N79Transfer.field_law hq.1 hb x 0 r0).1.1 (((N79Transfer.field_law hq.1 hb x 0 r0).1.2).symm ▸ N79_1PosSta.ae_graph hq r0)
    filter_upwards [g3 q hq b hb hc x θ hθ r0 r1, h1] with h h2 h3
    replace h3 : (ln q b x 0 h).Simple ∧ _ := h3
    refine ⟨fun u v hu huv hv => ?_, h3.1⟩
    obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock h3.1 (tr_cont x).continuousOn
    have hst : φ u < φ v := by
      refine lt_of_le_of_ne (hφ.mono ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv.le) fun e => ?_
      have := h3.1 ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ (tr_inj x ((hr u ⟨hu, huv.le.trans hv⟩).symm.trans (e ▸ hr v ⟨hu.trans huv.le, hv⟩)))
      exact huv.ne this
    obtain ⟨t, ht, hn⟩ := h2 (φ u) (φ v) (hφ.maps ⟨hu, huv.le.trans hv⟩).1 hst (hφ.maps ⟨hu.trans huv.le, hv⟩).2
    obtain ⟨σ, hσ, rfl⟩ := hφ.surj ⟨(hφ.maps ⟨hu, huv.le.trans hv⟩).1.trans ht.1.le, ht.2.le.trans (hφ.maps ⟨hu.trans huv.le, hv⟩).2⟩
    refine ⟨σ, ⟨lt_of_not_ge fun h => ht.1.not_ge (hφ.mono hσ ⟨hu, huv.le.trans hv⟩ h), lt_of_not_ge fun h => ht.2.not_ge (hφ.mono ⟨hu.trans huv.le, hv⟩ hσ h)⟩,
      fun h4 => hn ?_⟩
    rw [f0, f1, hr σ hσ, N6_3Fin.map_trace_of (tr_cont x)]
    exact ⟨_, h4, rfl⟩
  have key : ∀ᵐ c ∂b.law.map (ln q b x θ), ∀ᵐ h ∂condDistrib id (ln q b x θ) b.law c, ValueGood q V (shoreVal q s β) b x θ o ρ (D (g c)) h := by
    filter_upwards [hgood, hR, fibre_law mM mL hG, fibre_eq mM hC hsimp] with c k1 k2 k3 k4
    by_cases hd : (D (g c)).On (wallOf (c.map (translate (x : ℂ))) o ρ) o ρ
    swap
    · filter_upwards [k4] with h h1 h2
      rw [f1, h1.1] at h2; exact absurd h2 hd
    have h1 : ∀ᵐ k ∂K c, Apart k.1 c := by
      rw [← k3]
      refine AeFactor.ae_map_of_aemeasurable mL.aemeasurable ?_
      filter_upwards [k4] with h h1
      exact h1.1 ▸ h1.2.1
    have h2 := door_good g1 g2 g4 hq hV (legal_of_const hq.1 hb hc r0) hβ k1 k2 h1 (on_base hd)
    rw [← k3] at h2
    filter_upwards [ae_of_ae_map mL.aemeasurable h2, k4] with h h3 h4 h5 τ hτ h6
    rw [f0] at h6 ⊢
    obtain ⟨σ, hσ, h7, h8⟩ := at_base h4.2.2 hτ h6
    exact fit_move hd h8 (h3 σ hσ h7)
  have W := Wallwise.of_fine (S := fun κ h => ValueGood q V (shoreVal q s β) b x θ o ρ (D κ) h) mM mg (fun κ μ _ => g5 q hq V hV _ b hb x θ o ρ (D κ) μ) key hX
  have e : (fun h => g (ln q b x θ h)) = fun h => code (wallOf (b.line q x θ h) o ρ) := funext fun h => by rw [f1]
  rw [e] at W
  exact ⟨W.1, W.2.mono fun κ h => h.mono fun ω h1 => h1.turn⟩

end IGBlueprint.Lib.N79_1FedRwf
