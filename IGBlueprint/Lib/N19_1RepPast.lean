import IGBlueprint.Lib.N19_1RepArc
import IGBlueprint.Lib.N19_1RepMove
import IGBlueprint.Lib.N19_1CorKer
import IGBlueprint.Lib.N17_1FinSplit
import IGBlueprint.Lib.N17_1FinCut
import IGBlueprint.Lib.N17_1FinProd
import IGBlueprint.Lib.N19_1RepComp

/-!
# Node 19.1, repaired: the past given its arc

`PastLaw K w a μ`: under `μ` the pieces in the gaps of the arc `a` are independent chords with readings of the critical
weight on the arc and of the old weights on the old boundary. `past_law`: the past given its arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N19_1Cor IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (Front walkKer walkKer_apply kernel_fine mix_pieces measurable_piece esc_inj tn
  gap_half)
open IGBlueprint.Lib.N15_1 (walksPast fixed_walks)
open IGBlueprint.Lib.N16_1Fin (stopAt mob)

variable {K : ℝ} {w : Word}

/-- The points of the old boundary at which the weights are read. -/
def Dq (K : ℝ) (w : Word) : Set ℝ := range ((↑) : ℚ → ℝ) \ (insert 0 (insert (-1) (pastS K w 1).changes) : Set ℝ)

theorem dense_Dq : Dense (Dq K w) :=
  Rat.denseRange_cast.sdiff_finite (((Finset.finite_toSet _).insert _).insert _)

theorem Dq_ne {y : ℝ} (h : y ∈ Dq K w) : y ≠ 0 ∧ y ≠ -1 ∧ y ∉ (pastS K w 1).changes :=
  ⟨fun e => h.2 (Or.inl e), fun e => h.2 (Or.inr (Or.inl e)), fun e => h.2 (Or.inr (Or.inr e))⟩

/-- The old weight in the coordinate of the arc. -/
def wq (w : Word) (q : ℝ) : ℝ := wt w (und q)

theorem rd_of_reads {f : SphereMap} {v : Word} (h : Reads K w 1 f v) : Rd K (crit K) (wq w) (Dq K w) f v := by
  obtain ⟨J, hJ, hr⟩ := h.read
  refine ⟨h.fill, J, hJ, fun s r hs hn => ?_⟩
  obtain ⟨p, h1, h2, h3⟩ := hr s r hs hn
  rw [← h1]
  refine ⟨fun hp => h2 (N17_2Chart.mem_half.1 hp).ne', ?_⟩
  rintro _ hy he
  obtain ⟨⟨q, rfl⟩, -⟩ := id hy
  obtain ⟨y1, y2, y3⟩ := Dq_ne hy
  obtain ⟨h4, h5⟩ := h3 q y1 y3 (OnePoint.coe_injective he)
  rw [inv_one] at h4 h5
  rw [h5, ← wt_ray w h4]; rfl

/-- The law of the pieces of the past. -/
def PastLaw (K : ℝ) (w : Word) (a : Curve) (μ : Measure Curve) : Prop :=
  (∀ C ∈ gaps a, ∃ v, Rd K (crit K) (wq w) (Dq K w) C.chart v ∧ HasLawOn μ C.piece (chordIn C.chart K v)) ∧
  ∀ n : ℕ, ∀ f : Fin n → Chamber, Function.Injective f → (∀ i, f i ∈ gaps a) → iIndepFun (fun i => (f i).piece) μ

open scoped Classical in
/-- A chosen law of the piece in a gap. -/
def pick (K : ℝ) (w : Word) (C : Chamber) : Measure Curve :=
  if h : ∃ v, Rd K (crit K) (wq w) (Dq K w) C.chart v then chordIn C.chart K h.choose else 0

theorem pick_eq (hK : 0 < K) {a : Curve} {C : Chamber} (hC : C ∈ gaps a) {v : Word}
    (h : Rd K (crit K) (wq w) (Dq K w) C.chart v) : chordIn C.chart K v = pick K w C := by
  have h1 : ∃ v, Rd K (crit K) (wq w) (Dq K w) C.chart v := ⟨v, h⟩
  have hf : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec (show C.gap _ _ from hC).1
  rw [pick, dite_eq_left h1, chordIn, chordIn, h.law_eq hK h1.choose_spec hf (gap_half hC) dense_Dq]

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

theorem rep_split (hK : 4 < K) (hw : w.filling K) (F : N17_1Fin.Frame K (pastS K w 1) (pastW K w 1) P h X E)
    {A : Ω → Curve} (hA : AEMeasurable A P)
    (hg : ∀ᵐ ω ∂P, ArcOK w (A ω) ∧ Edge 1 ((X ω).path.map exchange) ∧
      Front (escaping (A ω)) (alongRay .right) ((X ω).path.map exchange) ∧
      (escaping (A ω)).finiteTrace = boundaryWalkSet (dual K) (pastS K w 1) E .left ω ∧
      (alongRay .right).finiteTrace = boundaryWalkSet (dual K) (pastS K w 1) E .right ω) :
    ∃ θ : Kernel Curve Curve, IsMarkovKernel θ ∧
      (P.map A ⊗ₘ θ).map Prod.snd = P.map (fun ω => (X ω).path.map exchange) ∧
      (∀ᵐ a ∂P.map A, PastLaw K w a (θ a)) ∧
      ∀ᵐ z ∂P.map A ⊗ₘ θ, ArcOK w z.1 ∧ Edge 1 z.2 ∧ Front (escaping z.1) (alongRay .right) z.2 := by
  have hK0 : 0 < K := by linarith
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hc : AEMeasurable (fun ω => (X ω).path.map exchange) P := hex.comp_aemeasurable F.meas
  set A' := hA.mk A with hA'
  set c' := hc.mk _ with hc'
  have eA := hA.ae_eq_mk
  have ec := hc.ae_eq_mk
  have hη : walkKer (dual K) (pastS K w 1) P E ∘ₘ P = P := by
    ext S hS
    rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable,
      ← CondKernelAe.lintegral_condExpKernel (m := walksPast (dual K) (pastS K w 1) E) hS]
    exact lintegral_congr fun ω => by rw [walkKer_apply]
  have hmk : IsMarkovKernel (walkKer (dual K) (pastS K w 1) P E) := by unfold walkKer; infer_instance
  obtain ⟨θ, h1, h2, h3⟩ := kernel_fine (P := P) hA.measurable_mk hc.measurable_mk
    (walkKer (dual K) (pastS K w 1) P E) hη
    (by
      filter_upwards [fixed_walks F.hist, hg, eA,
        CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) (pastS K w 1) E) (hg.and eA)] with ω₀ h1 h2 h3 h4
      rw [walkKer_apply]
      filter_upwards [h1, h4] with ω h5 ⟨h6, h7⟩
      rw [← h7, ← h3]
      exact esc_inj h6.1.land h2.1.land (h6.2.2.2.1.trans (h5.2.trans h2.2.2.2.1.symm)))
    (R := fun a μ => (∀ C ∈ gaps a, ∃ v, Rd K (crit K) (wq w) (Dq K w) C.chart v) ∧
      independentPieces μ (gaps a) (pick K w))
    (fun x ρ hρ hρ' => by
      have : IsMarkovKernel ((walkKer (dual K) (pastS K w 1) P E).map c') := Kernel.IsMarkovKernel.map _ hc.measurable_mk
      exact ⟨hρ'.exists.choose_spec.1, mix_pieces _ (hρ'.mono fun _ h => h.2)⟩)
    (by
      filter_upwards [past_pieces hK hw one_pos F, hg, eA,
        CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) (pastS K w 1) E) ec] with ω₀ h1 h2 h3 h4
      rw [Kernel.map_apply _ hc.measurable_mk, walkKer_apply]
      obtain ⟨h5, h6⟩ := h1 _ _ _ h2.2.2.1.order h2.2.2.2.1 h2.2.2.2.2
      rw [← h3]
      refine ⟨fun C hC => (h5 C hC).imp fun v hv => rd_of_reads hv.1, fun C hC => ?_, fun n f hf hD => ?_⟩
      · obtain ⟨v, hv, h7⟩ := h5 C hC
        refine ⟨(measurable_piece C).aemeasurable, ?_⟩
        rw [Measure.map_map (measurable_piece C) hc.measurable_mk, ← pick_eq hK0 hC (rd_of_reads hv)]
        refine Eq.trans (Measure.map_congr ?_) h7.2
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
  refine ⟨θ, h1, ?_, ?_, ?_⟩
  · rw [hAA, ← h2, Measure.map_map measurable_snd (hA.measurable_mk.prodMk hc.measurable_mk)]
    exact (Measure.map_congr ec).symm
  · rw [hAA]
    filter_upwards [h3] with a ⟨h4, h5, h6⟩
    refine ⟨fun C hC => ?_, h6⟩
    obtain ⟨v, hv⟩ := h4 C hC
    exact ⟨v, hv, by rw [pick_eq hK0 hC hv]; exact h5 C hC⟩
  · rw [hAA, ← h2]
    refine AeFactor.ae_map_of_ae (hA.measurable_mk.prodMk hc.measurable_mk) ?_
    filter_upwards [hg, eA, ec] with ω h5 h6 h7
    show ArcOK w (hA.mk A ω) ∧ Edge 1 (hc.mk _ ω) ∧ Front (escaping (hA.mk A ω)) (alongRay .right) (hc.mk _ ω)
    rw [← h6, ← h7]; exact ⟨h5.1, h5.2.1, h5.2.2.1⟩

/-- **The past given its arc.** -/
theorem past_law (hK : 4 < K) (hw : w.filling K) : ∃ (m : Measure Curve) (_ : IsProbabilityMeasure m)
    (θ : Kernel Curve Curve), IsMarkovKernel θ ∧
      (m ⊗ₘ θ).map Prod.snd = (chordal K w).map (fun c => ((stopAt 1).cut c).map tn) ∧
      (∀ᵐ a ∂m, PastLaw K w a (θ a)) ∧
      ∀ᵐ z ∂m ⊗ₘ θ, ArcOK w z.1 ∧ Edge 1 z.2 ∧ Front (escaping z.1) (alongRay .right) z.2 := by
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_past hK hw one_pos
  obtain ⟨A, h1, h2⟩ := rep_front hK hw F
  obtain ⟨θ, h3, h4, h5⟩ := rep_split hK hw F h1 h2
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hm : Measurable fun c : Curve => (c.through {realPt (-1)}).map (mob 1⁻¹) :=
    (N61_1.measurable_cmap (N16_1Fin.continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  refine ⟨P.map A, (Measure.isProbabilityMeasure_map_iff h1).2 inferInstance, θ, h3, ?_, h5⟩
  have e : P.map (fun ω => (X ω).path.map exchange) = (P.map fun ω => (X ω).path).map fun c => c.map exchange :=
    (AEMeasurable.map_map_of_aemeasurable hex.aemeasurable F.meas).symm
  rw [h4, e, F.law, ← ret_law hK hw one_pos, Measure.map_map hex hm]
  congr 1
  funext c
  show ((c.through {realPt (-1)}).map (mob 1⁻¹)).map exchange = _
  rw [inv_one, N17_1Fin.tn_map]; rfl

end IGBlueprint.Lib.N19_1Rep
