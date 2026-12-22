import IGBlueprint.Lib.N17_3FinPair

/-!
# Node 17.3: a counterflow given its two walls

`frame_pair`: a frame whose walls are read off a pair of curves is given by a kernel over the law of the pair.
`duo`: the field whose counterflow has the word `(a; b)`, with the words of its two walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N15_1 (walksPast fixed_walks)
open QuantumZipper (chiC)
open InteractingSLE.Sec7.StripSysField

variable {K : ℝ} {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- The walls of a frame. -/
def Walls (K : ℝ) (b : Steps) (X : Ω → Stage) (E : History Ω) (A : Ω → Curve × Curve) (ω : Ω) : Prop :=
  Good (A ω).1 ∧ Good (A ω).2 ∧ Front (A ω).1 (A ω).2 ((X ω).path.map exchange) ∧
    (A ω).1.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
    (A ω).2.finiteTrace = boundaryWalkSet (dual K) b E .right ω

/-- **A frame given its two walls.** -/
theorem frame_pair (hK : narrow K) (F : N17_1Fin.Frame K b w P h X E) (hv : ∀ᵐ ω ∂P, Lined K b E ω)
    {A : Ω → Curve × Curve} (hA : AEMeasurable A P) (hg : ∀ᵐ ω ∂P, Walls K b X E A ω) :
    ∃ θ : Kernel (Curve × Curve) Curve, IsMarkovKernel θ ∧
      (P.map A ⊗ₘ θ).map Prod.snd = inChart exchange (chordal K w) ∧
      (∀ᵐ a ∂P.map A, independentPieces (θ a) {C | C.gap a.1 a.2} (fun C => inChart C.chart (critical K))) ∧
      ∀ᵐ z ∂P.map A ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2 := by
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
      refine Prod.ext ?_ ?_
      · exact chord_ext h6.1.1 h2.1.1 h6.1.2 h2.1.2 (h6.2.2.2.1.trans (h5.2.trans h2.2.2.2.1.symm))
      · exact chord_ext h6.2.1.1 h2.2.1.1 h6.2.1.2 h2.2.1.2 (h6.2.2.2.2.trans (h5.1.trans h2.2.2.2.2.symm)))
    (R := fun a μ => independentPieces μ {C | C.gap a.1 a.2} (fun C => inChart C.chart (critical K)))
    (fun x ρ hρ hρ' => by
      have : IsMarkovKernel ((walkKer (dual K) b P E).map c') := Kernel.IsMarkovKernel.map _ hc.measurable_mk
      exact mix_pieces _ hρ')
    (by
      filter_upwards [comp_kernel hK F hv, hg, eA,
        CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) ec] with ω₀ h1 h2 h3 h4
      rw [Kernel.map_apply _ hc.measurable_mk, walkKer_apply]
      obtain ⟨h5, h6⟩ := h1 _ _ _ h2.2.2.1.order h2.2.2.2.1 h2.2.2.2.2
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
    have h4 : ∀ᵐ z ∂P.map A' ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2 := by
      rw [← h2]
      refine AeFactor.ae_map_of_ae (hA.measurable_mk.prodMk hc.measurable_mk) ?_
      filter_upwards [hg, eA, ec] with ω h5 h6 h7
      show frontierOrder (hA.mk A ω).1 (hA.mk A ω).2 (hc.mk _ ω)
      rw [← h6, ← h7]; exact h5.2.2.1.order
    exact ⟨h3, h4⟩

theorem exch_exch (c : Curve) : (c.map exchange).map exchange = c := by
  have hu : IsCompact (univ : Set Sph) := isCompact_univ
  have he := N17_2Rev.continuous_exchange.continuousOn (s := univ)
  rw [N17_2Chart.map_map hu hu (subset_univ _) he (mapsTo_univ _ _) he]
  exact (N17_2Chart.map_congr (subset_univ _) fun z _ => N3_2.exchange_exchange z).trans (N1_1.map_id c)

/-- The reversed reflection of a chord read from `∞`. -/
theorem star_exchange (c : Curve) : starPath (c.map exchange) = (starPath c).map exchange := by
  have hu : IsCompact (univ : Set Sph) := isCompact_univ
  have he := N17_2Rev.continuous_exchange.continuousOn (s := univ)
  have ha := N3_2.continuous_antiExchange.continuousOn (s := univ)
  show (c.map exchange).rev.map antiExchange = (c.rev.map antiExchange).map exchange
  rw [show (c.map exchange).rev = c.rev.map exchange from turn_map (r := true) hu (subset_univ _) he,
    N17_2Chart.map_map hu hu (subset_univ _) he (mapsTo_univ _ _) ha,
    N17_2Chart.map_map hu hu (subset_univ _) ha (mapsTo_univ _ _) he]
  refine N17_2Chart.map_congr (subset_univ _) fun z _ => ?_
  show antiExchange (exchange z) = exchange (antiExchange z)
  rw [anti_comm]; rfl

theorem scaled_adj (hK : narrow K) (a b : ℝ) : Scaled (adjLaw K a b) := by
  have hK0 : 0 < K := by linarith [hK.1]
  exact ⟨fun c hc => N16_1Fin.adj_dil hK0 hc, N3_2.ae_trace hK0 (N3_2.ordered_adj _ _)⟩

/-- **Reversal of a counterflow whose pair of walls has an invariant law.** -/
theorem chord_star (hK : narrow K) (F : N17_1Fin.Frame K b w P h X E) (hv : ∀ᵐ ω ∂P, Lined K b E ω)
    {A : Ω → Curve × Curve} (hA : AEMeasurable A P) (hg : ∀ᵐ ω ∂P, Walls K b X E A ω)
    (hΛ : (P.map A).map (Prod.map starPath starPath) = P.map A) (hcrit : (critical K).map starPath = critical K) :
    (chordal K w).map starPath = chordal K w := by
  obtain ⟨θ, hθ, h1, h2, h3⟩ := frame_pair hK F hv hA hg
  have hp : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff hA).2 inferInstance
  have h4 := walls_rev (scaled_adj hK _ _) hcrit hΛ θ h2 h3
  rw [h1] at h4
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hS := measurable_starPath
  have h5 := congrArg (fun μ : Measure Curve => μ.map fun c => c.map exchange) h4
  simp only [inChart] at h5
  rw [Measure.map_map hS hex, Measure.map_map hex (hS.comp hex), Measure.map_map hex hex] at h5
  have e1 : (fun c : Curve => c.map exchange) ∘ starPath ∘ (fun c : Curve => c.map exchange) = starPath := by
    funext c
    show (starPath (c.map exchange)).map exchange = _
    rw [star_exchange, exch_exch]
  have e2 : (fun c : Curve => c.map exchange) ∘ (fun c : Curve => c.map exchange) = id := funext exch_exch
  rwa [e1, e2, Measure.map_id] at h5

/-! ### The field of two constants -/

/-- The data whose counterflow has the word `(a; b)`. -/
def duo (K a b : ℝ) : Steps :=
  ⟨fun x => if x < 0 then sleLambda K * (crit K + 1 - b) else sleLambda K * (a - crit K - 1), {0}⟩

variable {l r : ℝ}

theorem duo_left {x : ℝ} (hx : x < 0) : (duo K l r).value x = sleLambda K * (crit K + 1 - r) := ite_eq_left hx
theorem duo_right {x : ℝ} (hx : 0 < x) : (duo K l r).value x = sleLambda K * (l - crit K - 1) :=
  ite_eq_right (not_lt.2 hx.le)

theorem duo_word (hK : 0 < K) :
    flowWord K (returnData (Real.pi * chiC (dual K)) (chiC (dual K)) (duo K l r).value)
      (returnExcept (duo K l r).changes) 0 = .adjacent l r := by
  have hl := lam_pos hK
  have hc := chi_crit hK
  rw [N16_1Fin.flowWord_two (A := -(sleLambda K * (l + 1))) (B := sleLambda K * (r + 1)) ?_ ?_]
  · have h1 : -(-(sleLambda K * (l + 1)) + 0 * chiC K) / sleLambda K - 1 = l := by field_simp; ring
    have h2 : (sleLambda K * (r + 1) + 0 * chiC K) / sleLambda K - 1 = r := by field_simp; ring
    rw [h1, h2]
  · intro y hy
    rw [ret_neg hy, duo_right (neg_pos.2 (inv_lt_zero.2 hy)), hc]; ring
  · intro y hy
    rw [ret_pos hy, duo_left (neg_lt_zero.2 (inv_pos.2 hy)), hc]; ring

/-- The words of the two walks. -/
theorem wall_word (s : Side) : (duo K l r).word (dual K) 0 (ang s) =
    .adjacent (-(sleLambda K * (crit K + 1 - r) + ang s * chiC (dual K)) / sleLambda (dual K) - 1)
      ((sleLambda K * (l - crit K - 1) + ang s * chiC (dual K)) / sleLambda (dual K) - 1) :=
  N16_1Fin.flowWord_two (fun _ hx => duo_left hx) fun _ hx => duo_right hx

theorem wall_legal (hK : narrow K) (s : Side) (hl : crit K ≤ l) (hr : crit K ≤ r) (hl' : s = .right → crit K < l)
    (hr' : s = .left → crit K < r) :
    -2 < -(sleLambda K * (crit K + 1 - r) + ang s * chiC (dual K)) / sleLambda (dual K) - 1 ∧
      -2 < (sleLambda K * (l - crit K - 1) + ang s * chiC (dual K)) / sleLambda (dual K) - 1 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h0 := lam_pos hK0
  have hk := lam_pos (dual_pos' hK0)
  have h1 := half_chi hK0
  have hχ : 0 < Real.pi / 2 * chiC (dual K) := by
    have h2 := chi_crit hK0
    have : Real.pi / 2 * chiC (dual K) = (crit K + 2) * sleLambda K / 2 := by rw [← h2]; ring
    rw [this]; have := crit_gt hK; have : 0 < crit K + 2 := by linarith
    positivity
  have h4 : sleLambda K * (crit K + 1 - r) ≤ sleLambda K := by nlinarith
  have h5 : -sleLambda K ≤ sleLambda K * (l - crit K - 1) := by nlinarith
  have h6 : sleLambda K * (crit K + 1 - r) + ang s * chiC (dual K) < sleLambda (dual K) := by
    cases s
    · have : sleLambda K * (crit K + 1 - r) < sleLambda K := by nlinarith [hr' rfl]
      have e : ang .left * chiC (dual K) = Real.pi / 2 * chiC (dual K) := by simp [ang, Side.sign]
      rw [e]; linarith
    · have e : ang .right * chiC (dual K) = -(Real.pi / 2 * chiC (dual K)) := by simp [ang, Side.sign]; ring
      rw [e]; linarith
  have h7 : -sleLambda (dual K) < sleLambda K * (l - crit K - 1) + ang s * chiC (dual K) := by
    cases s
    · have e : ang .left * chiC (dual K) = Real.pi / 2 * chiC (dual K) := by simp [ang, Side.sign]
      rw [e]; linarith
    · have : -sleLambda K < sleLambda K * (l - crit K - 1) := by nlinarith [hl' rfl]
      have e : ang .right * chiC (dual K) = -(Real.pi / 2 * chiC (dual K)) := by simp [ang, Side.sign]; ring
      rw [e]; linarith
  constructor
  · have : -1 < -(sleLambda K * (crit K + 1 - r) + ang s * chiC (dual K)) / sleLambda (dual K) := by
      rw [lt_div_iff₀ hk]; linarith
    linarith
  · have : -1 < (sleLambda K * (l - crit K - 1) + ang s * chiC (dual K)) / sleLambda (dual K) := by
      rw [lt_div_iff₀ hk]; linarith
    linarith

end IGBlueprint.Lib.N17_3Fin
