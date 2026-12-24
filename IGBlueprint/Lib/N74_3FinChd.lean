import IGBlueprint.Lib.N74_3FinDefs
import IGBlueprint.Lib.N17_3Fin
import IGBlueprint.Lib.N19_3Fin

/-!
# Node 74.3: the critical chord is reversible, and conjugation

`chordStep`: below eight this is 17.3 at the critical weights, at eight it is 19.3, where the complement of the weights zero has the weights
zero. `fr`: the reversed chord in the exchanged chart of another scale. `conjStep`: the argument of 74.0, for every `q > 0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_2Fin (E meas_E)

theorem map_exch (P : Measure Curve) : (P.map fun c => c.map exchange).map (fun c => c.map exchange) = P := by
  have me := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  rw [Measure.map_map me me]
  have h6 : (fun c : Curve => c.map exchange) ∘ (fun c => c.map exchange) = id := funext fun c => by
    show (c.map exchange).map exchange = c
    rw [N73_1Fin.map_map_univ _ N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange,
      show exchange ∘ exchange = id from funext N3_2.exchange_exchange,N61_1.map_id_curve]
  rw [h6,Measure.map_id]

theorem map_E (P : Measure Curve) : P.map E = (backwards P).map fun c => c.map exchange :=
  (Measure.map_map (N61_1.measurable_cmap N17_2Rev.continuous_exchange) N15_8Fin.measurable_rev).symm

theorem crit_eight : criticalPair 8 = .adjacent 0 0 := by
  unfold criticalPair crit; norm_num

theorem compl_eight : (Word.adjacent 0 0).complement 8 = .adjacent 0 0 := by
  have h : crit 8 = 0 := by unfold crit; norm_num
  unfold Word.complement Word.complementSide Word.total Word.adjacent
  simp [Word.atSide,Side.select,h]

/-- **The critical chord is reversible.** -/
theorem chordStep : ChordStep := by
  intro K h4 h8
  rw [map_E]
  rcases h8.lt_or_eq with h | rfl
  · have h1 := (N17_3Fin.n17_3 K (crit K) (crit K) ⟨h4,h⟩ le_rfl le_rfl).1.1
    change backwards (crl K) = inChart exchange (crl K) at h1
    rw [h1]
    exact map_exch _
  · have hc : -2 < crit 8 := by unfold crit; norm_num
    have hfl : (criticalPair 8).filling 8 := ⟨N7_1.legal_adj hc hc,fun s r hr => by
      unfold criticalPair
      rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl⟩
    have hn : (criticalPair 8).nonneg := fun s r hr => by
      rw [crit_eight,N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl
    have h1 := N19_3Fin.n19_3 8 le_rfl _ hfl hn half (pt 0) pole id N17_2Close.stripChart_id
    have h2 : chordIn id 8 (criticalPair 8) = crl 8 := by
      unfold chordIn inChart
      rw [show (fun c : Curve => c.map id) = id from funext N61_1.map_id_curve,Measure.map_id]
    rw [h2] at h1
    rw [h1,show (criticalPair 8).complement 8 = criticalPair 8 by rw [crit_eight,compl_eight]]
    exact map_exch _

/-- The reversed chord in the exchanged chart of the scale `r`. -/
def fr (r : ℝ) (b : Curve) : Curve := (E b).map (dilation r)

theorem meas_fr {r : ℝ} (hr : 0 < r) : Measurable (fr r) := (N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')).comp meas_E

/-- **The law of the reversed chord.** -/
theorem law_fr {K r : ℝ} (h4 : 4 < K) (h8 : K ≤ 8) (hr : 0 < r) : (crl K).map (fr r) = crl K := by
  have h1 : (crl K).map (fr r) = ((crl K).map E).map fun c => c.map (dilation r) :=
    (Measure.map_map (N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')) meas_E).symm
  rw [h1,chordStep K h4 h8]
  exact N77_2Fin.adj_scale (by linarith) _ _ hr

/-! ### Conjugation -/

open IGBlueprint.Lib.N20_0 IGBlueprint.Lib.OneRad IGBlueprint.Lib.RadTransfer QuantumZipper.RS IGBlueprint.Lib.N74_0Fin

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem ae_ray {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ᵐ r ∂wpLaw q ρ μ, r.generated ∧ Tendsto r.η atTop (Bornology.cobounded ℂ) := by
  filter_upwards [(N73_1Fin.wp_law μ hq hρ).2.1,(N20_1.n20_1_from_planeLaw q ρ μ hq hρ (N20_0.exists_planeLaw hq hρ)).2] with e h1 h2
  exact ⟨h1.1,N24_5.tendsto_cobounded_of_pt h2⟩

theorem trace_eq {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : wpTrace q ρ μ = (wpLaw q ρ μ).map N24_5.pathM :=
  Measure.map_congr ((ae_ray μ hq hρ).mono fun _ h => N24_5.path_eq_pathM (N24_5.mem_regSet h.1 h.2))

/-- **Conjugation changes the sign of the drift**, for every `q > 0`. -/
theorem conjStep : ConjStep := by
  intro q ρ μ hq hρ
  obtain ⟨W,hW,hB,hW0⟩ := exists_wiener
  have := circleAngleLaw_probability
  let Q := (W.prod W).prod circleAngleLaw
  obtain ⟨R,m1,c1,r1,-,g1⟩ := exists_entranceRay_version (μ := μ) hq hρ hB hW0
  obtain ⟨S,m2,c2,r2,-,g2⟩ := exists_entranceRay_version (μ := -μ) hq hρ hB hW0
  have l1 : wpLaw q ρ μ = Q.map R := planeLaw_unique hq hρ (N73_1Fin.wp_law μ hq hρ) (entranceRay_planeLaw hq hρ hB hW0 m1 c1 r1 g1)
  have l2 : wpLaw q ρ (-μ) = Q.map S := planeLaw_unique hq hρ (N73_1Fin.wp_law (-μ) hq hρ) (entranceRay_planeLaw hq hρ hB hW0 m2 c2 r2 g2)
  have hT := mp_neg hB hW0 (turn ρ)
  have a1 := ae_ray μ hq hρ
  have a2 := ae_ray (-μ) hq hρ
  rw [l1] at a1
  rw [l2] at a2
  have b1 := ae_of_ae_map m1.aemeasurable a1
  have b2 := hT.quasiMeasurePreserving.ae (ae_of_ae_map m2.aemeasurable a2)
  have b3 := hT.quasiMeasurePreserving.ae r2
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hN := mp_path hB hW0
  have k1 := ae_entranceGap_allCuts (μ := μ) hq hρ measurable_bilateralNoise continuous_bilateralNoise hBr
  have k2 := (hN.prod hN).quasiMeasurePreserving.ae
    (ae_entranceGap_allCuts (μ := -μ) hq hρ measurable_bilateralNoise continuous_bilateralNoise hBr)
  have hf : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) Q (W.prod W) := measurePreserving_fst
  have k3 := hf.quasiMeasurePreserving.ae (k1.and k2)
  have hc : Measurable conjugateCurve := N61_1.measurable_cmap continuous_star
  have hP := N24_5.measurable_pathM
  rw [trace_eq μ hq hρ,trace_eq (-μ) hq hρ,l1,l2,Measure.map_map hc hP,Measure.map_map (hc.comp hP) m1,Measure.map_map hP m2]
  have hT' : Q = Q.map (negSample (turn ρ)) := hT.map_eq.symm
  conv_rhs => rw [hT']
  rw [Measure.map_map (hP.comp m2) hT.measurable]
  refine Measure.map_congr ?_
  filter_upwards [b1,b2,b3,r1,k3] with p g h e f ⟨u,v⟩
  show conjugateCurve (N24_5.pathM (R p)) = N24_5.pathM (S (negSample (turn ρ) p))
  rw [←N24_5.path_eq_pathM (N24_5.mem_regSet g.1 g.2),←N24_5.path_eq_pathM (N24_5.mem_regSet h.1 h.2)]
  refine path_conj g.1 g.2 (tip_conj g.1 h.1 fun t => ?_)
  rw [e,f]
  refine driver_conj hρ (gap_conj hρ (B := fun t => bilateralNoise t p.1) u fun s => ?_) t
  have := v s
  simp only [entranceFuture,noise_neg] at this
  exact this

end IGBlueprint.Lib.N74_3Fin
