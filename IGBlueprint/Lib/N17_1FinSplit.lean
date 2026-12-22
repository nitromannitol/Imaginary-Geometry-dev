import IGBlueprint.Lib.N17_1FinPair
import IGBlueprint.Lib.N17_1FinCond
import IGBlueprint.Lib.N17_1FinMix
import IGBlueprint.Lib.CondKernelAe
import IGBlueprint.Lib.AeFactor
import IGBlueprint.S17CutData

/-!
# Node 17.1: the past and the future given their arms

`past_split`, `fut_split`: the past is given by a kernel over a chord with the outgoing word, the future by a
kernel over a chord with the word `(k-4; 0, -k/2)`; under these kernels the pieces in the gaps are
independent critical chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N15_1 (walksPast fixed_walks)

variable {K : ℝ}

theorem land_range {B : Curve} {y : ℝ} (hB : N15_6P.Land B y) :
    ∀ z ∈ B.trace, z ∈ half ∪ realPt '' Ici 0 ∨ z = realPt y := by
  rintro z ⟨t, ht, rfl⟩
  rcases ht.2.lt_or_eq with h1 | h1
  · exact Or.inl (hB.range ⟨t, ⟨ht.1, h1⟩, rfl⟩)
  · exact Or.inr (by rw [h1]; exact hB.finish)

theorem land_real {B : Curve} {y : ℝ} (hB : N15_6P.Land B y) : ∀ x < 0, realPt x ∈ B.trace → x = y := by
  intro x hx hm
  rcases land_range hB _ hm with (⟨q, hq, e⟩ | ⟨q, hq, e⟩) | h1
  · have h2 : (0 : ℝ) < q.im := hq
    rw [show q = (x : ℂ) from OnePoint.coe_injective e] at h2
    simp at h2
  · rw [N9_8.realPt_injective e] at hq
    exact absurd hq (not_le.2 hx)
  · exact N9_8.realPt_injective h1

/-- An arm is determined by its escaping path. -/
theorem esc_inj {A A' : Curve} (h : landed A) (h' : landed A')
    (e : (escaping A).finiteTrace = (escaping A').finiteTrace) : A = A' := by
  obtain ⟨w, hw, hf, hL⟩ := land_of h
  obtain ⟨w', hw', hf', hL'⟩ := land_of h'
  have et : (escaping A).trace = (escaping A').trace := by
    rw [trace_of_finite (esc_good h).2, trace_of_finite (esc_good h').2, e]
  have hle : ∀ {B B' : Curve} {y y' : ℝ}, N15_6P.Land B y → N15_6P.Land B' y' → y < -1 → y' < -1 →
      (escaping B).trace = (escaping B').trace → y ≤ y' := by
    intro B B' y y' hB hB' hy hy' et
    have h1 : realPt y ∈ (escaping B').trace := by
      rw [← et, esc_trace hB]; exact Or.inr (Or.inr ⟨y, mem_Iic.2 le_rfl, rfl⟩)
    rw [esc_trace hB'] at h1
    rcases h1 with h1 | h1 | ⟨x, hx, h1⟩
    · exact (land_real hB' y (by linarith) h1).le
    · exact absurd h1 (OnePoint.coe_ne_infty _)
    · rw [← N9_8.realPt_injective h1]; exact hx
  obtain rfl : w = w' := le_antisymm (hle hL hL' hw hw' et) (hle hL' hL hw' hw et.symm)
  have hsub : ∀ {B B' : Curve}, N15_6P.Land B w → N15_6P.Land B' w →
      (escaping B).trace = (escaping B').trace → B.trace ⊆ B'.trace := by
    intro B B' hB hB' et z hz
    have h1 : z ∈ (escaping B').trace := by rw [← et, esc_trace hB]; exact Or.inl hz
    rw [esc_trace hB'] at h1
    rcases h1 with h1 | rfl | ⟨x, hx, rfl⟩
    · exact h1
    · rcases land_range hB _ hz with (⟨q, -, e⟩ | ⟨q, -, e⟩) | h1
      · exact absurd e (OnePoint.coe_ne_infty _)
      · exact absurd e (OnePoint.coe_ne_infty _)
      · exact absurd h1.symm (OnePoint.coe_ne_infty _)
    · rw [land_real hB x (lt_of_le_of_lt hx (by linarith)) hz, ← hB'.finish]; exact finish_mem B'
  exact ext_trace hL.simple hL'.simple (hL.start.trans hL'.start.symm)
    ((hsub hL hL' et).antisymm (hsub hL' hL et.symm))

/-- The second arm is determined by its wall. -/
theorem wall_inj {B B' : Curve} (h : Back B) (h' : Back B')
    (e : (wallB B).finiteTrace = (wallB B').finiteTrace) : B = B' := by
  have et : (wallB B).trace = (wallB B').trace := by
    rw [trace_of_finite h.wall.2, trace_of_finite h'.wall.2, e]
  have hsub : ∀ {C C' : Curve}, Back C → Back C' → (wallB C).trace = (wallB C').trace → C.trace ⊆ C'.trace := by
    intro C C' hC hC' et z hz
    have h1 : down z ∈ (wallB C').trace := by rw [← et, hC.trace]; exact ⟨z, Or.inr hz, rfl⟩
    rw [hC'.trace] at h1
    obtain ⟨z', h2, h3⟩ := h1
    rw [← inj_down h3]
    rcases h2 with ⟨s, hs, rfl⟩ | h2
    · rcases hs.1.lt_or_eq with h4 | rfl
      · exact absurd (inj_down h3 ▸ hz) (hC.clear s h4 hs.2)
      · rw [← pt_zero_real, ← hC'.good.2.1]; exact start_mem C'
    · exact h2
  exact ext_trace h.good.1 h'.good.1 (h.good.2.1.trans h'.good.2.1.symm)
    ((hsub h h' et).antisymm (hsub h' h et.symm))

/-! ### The kernels -/

section Frame

variable {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- The conditional laws given the walks as a kernel. -/
def walkKer (k : ℝ) (b : Steps) (P : Measure Ω) [IsProbabilityMeasure P] (E : History Ω) : Kernel Ω Ω :=
  Kernel.comap (condExpKernel P (walksPast k b E ⊓ ‹MeasurableSpace Ω›)) id (measurable_id'' inf_le_right)

theorem walkKer_apply (k : ℝ) (ω : Ω) : walkKer k b P E ω = condExpKernel P (walksPast k b E) ω :=
  (CondKernelAe.condExpKernel_apply_inf ω).symm

/-- **A frame given its left arm.** -/
theorem frame_split (hK : narrow K) (F : Frame K b w P h X E) (hv : ∀ᵐ ω ∂P, Lined K b E ω)
    {W : Curve → Curve} {good : Curve → Prop} {A : Ω → Curve} (hA : AEMeasurable A P)
    (hinj : ∀ a a', good a → good a' → (W a).finiteTrace = (W a').finiteTrace → a = a')
    (hg : ∀ᵐ ω ∂P, good (A ω) ∧ Front (W (A ω)) (alongRay .right) ((X ω).path.map exchange) ∧
      (W (A ω)).finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
      (alongRay .right).finiteTrace = boundaryWalkSet (dual K) b E .right ω)
    {p : Curve × Curve → Prop} (hp : ∀ᵐ ω ∂P, p (A ω, (X ω).path.map exchange)) :
    ∃ θ : Kernel Curve Curve, IsMarkovKernel θ ∧
      (P.map A ⊗ₘ θ).map Prod.snd = inChart exchange (chordal K w) ∧
      (∀ᵐ a ∂P.map A, independentPieces (θ a) {C | C.gap (W a) (alongRay .right)}
        (fun C => inChart C.chart (critical K))) ∧ ∀ᵐ z ∂P.map A ⊗ₘ θ, p z := by
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hc : AEMeasurable (fun ω => (X ω).path.map exchange) P := hex.comp_aemeasurable F.meas
  set A' := hA.mk A with hA'
  set c' := hc.mk _ with hc'
  have eA := hA.ae_eq_mk
  have ec := hc.ae_eq_mk
  have hη : walkKer (dual K) b P E ∘ₘ P = P := by
    ext S hS
    rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable,
      ← CondKernelAe.lintegral_condExpKernel (m := walksPast (dual K) b E) hS]
    exact lintegral_congr fun ω => by rw [walkKer_apply]
  have hmk : IsMarkovKernel (walkKer (dual K) b P E) := by unfold walkKer; infer_instance
  obtain ⟨θ, h1, h2, h3⟩ := kernel_fine (P := P) hA.measurable_mk hc.measurable_mk (walkKer (dual K) b P E) hη
    (by
      filter_upwards [fixed_walks F.hist, hg, eA,
        CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) (hg.and eA)] with ω₀ h1 h2 h3 h4
      rw [walkKer_apply]
      filter_upwards [h1, h4] with ω h5 ⟨h6, h7⟩
      rw [← h7, ← h3]
      exact hinj _ _ h6.1 h2.1 (h6.2.2.1.trans (h5.2.trans h2.2.2.1.symm)))
    (R := fun a μ => independentPieces μ {C | C.gap (W a) (alongRay .right)}
      (fun C => inChart C.chart (critical K)))
    (fun x ρ hρ hρ' => by
      have : IsMarkovKernel ((walkKer (dual K) b P E).map c') := Kernel.IsMarkovKernel.map _ hc.measurable_mk
      exact mix_pieces _ hρ')
    (by
      filter_upwards [comp_kernel hK F hv, hg, eA,
        CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) ec] with ω₀ h1 h2 h3 h4
      rw [Kernel.map_apply _ hc.measurable_mk, walkKer_apply]
      obtain ⟨h5, h6⟩ := h1 _ _ _ h2.2.1.order h2.2.2.1 h2.2.2.2
      rw [← h3]
      refine ⟨fun C hC => ?_, fun n f hf hD => ?_⟩
      · refine ⟨(measurable_piece C).aemeasurable, ?_⟩
        rw [Measure.map_map (measurable_piece C) hc.measurable_mk]
        refine Eq.trans (Measure.map_congr ?_) (h5 C hC).2
        filter_upwards [h4] with ω h7
        show C.piece (hc.mk _ ω) = _
        rw [← h7]
      · have h7 := (h6 n f hf hD).congr (g := fun i ω => (f i).piece (c' ω)) fun i => by
          filter_upwards [h4] with ω h8
          show (f i).piece _ = (f i).piece (c' ω)
          rw [hc', ← h8]
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h7 ⊢
        intro S sets hsets
        rw [Measure.map_apply hc.measurable_mk
          (Finset.measurableSet_biInter _ fun i hi => measurable_piece _ (hsets i hi))]
        refine Eq.trans ?_ ((h7 S hsets).trans (Finset.prod_congr rfl fun i hi => ?_))
        · congr 1
          ext ω; simp [hc']
        · rw [Measure.map_apply hc.measurable_mk (measurable_piece _ (hsets i hi))]
          rfl)
  have hAA : P.map A = P.map A' := Measure.map_congr eA
  have hprob : IsProbabilityMeasure (P.map A') :=
    (Measure.isProbabilityMeasure_map_iff hA.measurable_mk.aemeasurable).2 inferInstance
  refine ⟨θ, h1, ?_, ?_⟩
  · rw [hAA, ← h2, Measure.map_map measurable_snd (hA.measurable_mk.prodMk hc.measurable_mk)]
    show P.map c' = _
    rw [inChart, ← F.law, AEMeasurable.map_map_of_aemeasurable hex.aemeasurable F.meas]
    exact (Measure.map_congr ec).symm
  · rw [hAA]
    have h4 : ∀ᵐ z ∂P.map A' ⊗ₘ θ, p z := by
      rw [← h2]
      refine AeFactor.ae_map_of_ae (hA.measurable_mk.prodMk hc.measurable_mk) ?_
      filter_upwards [hp, eA, ec] with ω h5 h6 h7
      show p (hA.mk A ω, hc.mk _ ω)
      rw [← h6, ← h7]; exact h5
    exact ⟨h3, h4⟩

/-! ### The data on the connectors -/

theorem past_lined (hK : narrow K) (F : Frame K (pastSteps K) (pastWord K) P h X E) :
    ∀ᵐ ω ∂P, Lined K (pastSteps K) E ω := by
  obtain ⟨A, -, -, h3⟩ := past_front hK F
  filter_upwards [h3] with ω ⟨h4, _, _, h5, h6⟩
  obtain ⟨y, hy, -, hL⟩ := land_of h4
  refine ⟨fun p hp _ => ?_, fun p hp hR ho => ?_⟩
  · rw [← h6, ray_finite] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact past_near (by linarith [show (0 : ℝ) ≤ x from hx, Complex.ofReal_re x])
  · have h7 : ∃ x : ℝ, p = x := by
      rcases hp with (h | h) | h
      · exact ⟨0, by rw [show p = _ from h]; rfl⟩
      · exact absurd h ho
      · obtain ⟨a, -, x, -, e⟩ := mem_iUnion₂.1 h
        exact ⟨x, e.symm⟩
    obtain ⟨x, rfl⟩ := h7
    have hx : x < 0 := by
      by_contra hx
      exact hR (by rw [← h6, ray_finite]; exact ⟨x, not_lt.1 hx, rfl⟩)
    refine past_far ?_
    rw [Complex.ofReal_re]
    rw [← h5] at hp
    have h8 : realPt x ∈ (escaping (A ω)).trace := hp
    rw [esc_trace hL] at h8
    rcases h8 with h8 | h8 | ⟨q, hq, h8⟩
    · rw [land_real hL x hx h8]; exact hy
    · exact absurd h8 (OnePoint.coe_ne_infty _)
    · rw [← N9_8.realPt_injective h8]; exact lt_of_le_of_lt hq hy

theorem fut_lined (hK : narrow K) (F : Frame K (futSteps K) w P h X E) :
    ∀ᵐ ω ∂P, Lined K (futSteps K) E ω := by
  obtain ⟨B, -, -, h3⟩ := fut_front hK F
  filter_upwards [h3] with ω ⟨_, _, _, h6, h7⟩
  have hr : ∀ x : ℝ, (x : ℂ) ∈ boundaryWalkSet (dual K) (futSteps K) E .right ω ↔ 0 ≤ x := fun x => by
    rw [← h6, ray_finite]
    exact ⟨fun ⟨y, hy, e⟩ => Complex.ofReal_injective e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  refine ⟨fun p hp ho => ?_, fun p hp hR ho => ?_⟩
  · rw [← h6, ray_finite] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    show (if x < -1 then _ else if x < 0 then _ else _) = _
    rw [ite_eq_right (not_lt.2 (by linarith [show (0 : ℝ) ≤ x from hx])), ite_eq_right (not_lt.2 hx)]
  · obtain ⟨x, hx, rfl⟩ := h7 p hp fun h => ho (by
      rwa [ordOf, show -Side.left.sign * Real.pi / 2 = Real.pi / 2 by simp [Side.sign]])
    refine fut_mid ⟨hx.1, lt_of_not_ge fun h => hR ((hr x).2 h)⟩

end Frame

/-! ### The past and the future -/

/-- **The past given its left arm.** -/
theorem past_split (hK : narrow K) : ∃ θ : Kernel Curve Curve, IsMarkovKernel θ ∧
    (chordal (dual K) (outgoing (dual K)) ⊗ₘ θ).map Prod.snd = inChart exchange (chordal K (pastWord K)) ∧
    (∀ᵐ A ∂chordal (dual K) (outgoing (dual K)),
      independentPieces (θ A) {C | C.gap (escaping A) (alongRay .right)} fun C => inChart C.chart (critical K)) ∧
    ∀ᵐ z ∂chordal (dual K) (outgoing (dual K)) ⊗ₘ θ,
      landed z.1 ∧ Edge z.2 ∧ Front (escaping z.1) (alongRay .right) z.2 := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK.1 past_valid (past_legal hK) (past_word hK0)
  obtain ⟨A, h1, h2, h3⟩ := past_front hK F
  rw [← h2]
  exact frame_split hK F (past_lined hK F) h1 (fun _ _ => esc_inj)
    (h3.mono fun _ h => ⟨h.1, h.2.2⟩) (p := fun z => landed z.1 ∧ Edge z.2 ∧ Front (escaping z.1) (alongRay .right) z.2)
    (h3.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

/-- **The future given its left arm.** -/
theorem fut_split (hK : narrow K) : ∃ θ : Kernel Curve Curve, IsMarkovKernel θ ∧
    (chordal (dual K) (endw (dual K) 1) ⊗ₘ θ).map Prod.snd = inChart exchange (chordal K (futWord K)) ∧
    (∀ᵐ B ∂chordal (dual K) (endw (dual K) 1),
      independentPieces (θ B) {C | C.gap (wallB B) (alongRay .right)} fun C => inChart C.chart (critical K)) ∧
    ∀ᵐ z ∂chordal (dual K) (endw (dual K) 1) ⊗ₘ θ, Back z.1 ∧ Front (wallB z.1) (alongRay .right) z.2 := by
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK.1 fut_valid (fut_legal hK) (fut_word hK)
  obtain ⟨B, h1, h2, h3⟩ := fut_front hK F
  rw [← h2]
  exact frame_split hK F (fut_lined hK F) h1 (fun _ _ => wall_inj)
    (h3.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (p := fun z => Back z.1 ∧ Front (wallB z.1) (alongRay .right) z.2)
    (h3.mono fun _ h => ⟨h.1, h.2.1⟩)

end IGBlueprint.Lib.N17_1Fin
