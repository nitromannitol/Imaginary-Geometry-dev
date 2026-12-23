import IGBlueprint.Lib.N42_4FinDefs
import IGBlueprint.Lib.N42_3FinSlt
import IGBlueprint.Lib.N38_3FinDet
import IGBlueprint.Lib.N33_1FinFil
import IGBlueprint.Lib.N33_1FinAsm
import IGBlueprint.Lib.N18_1FinCou
import IGBlueprint.Lib.N40_4FinWrd
import IGBlueprint.Lib.N48_1FinReal
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N9_2Path

/-!
# Node 42.4: the chord of a gap

`gap_law`: the shifted field of a gap has the outward data of the critical pair. `chordStep`: the chord of a gap lies in the closed
half-plane, is the closure of its points in the open half-plane, and for `8 ≤ K` it fills the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_3Fin (chord chord_drv outer_valid hK_dual)

variable {K : ℝ}

theorem crit_gt (hK : 4 < K) : -2 < crit K := by unfold crit; linarith

theorem crit_legal (hK : 4 < K) : (criticalPair K).legal := N7_1.legal_adj (crit_gt hK) (crit_gt hK)

theorem crit_filling (hK : 4 < K) : (criticalPair K).filling K :=
  ⟨crit_legal hK, fun s r hr => by
    show (Word.adjacent (crit K) (crit K)).cum s r ≤ crit K
    rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl⟩

theorem gchord_eq (K : ℝ) (g : HField) : gchord K g = chord K (criticalPair K) (shift g (π * chi (dual K))) := rfl

/-- The outward data of the critical pair, at every point but the origin. -/
theorem outer_crit (hK : 4 < K) {y : ℝ} (hy : y ≠ 0) :
    ((criticalPair K).outerSteps K).value y = (gapHeights (dual K)).value y + π * chi (dual K) := by
  have hK0 : 0 < K := by linarith
  have hk := (hK_dual hK).1
  have e1 : lam K = lam (dual K) * dual K / 4 := by
    rw [← N7_4Fin.lp_eq hk]; unfold lp; rw [N18_1Fin.dual_dual hK0]
  have e2 : π * chi (dual K) = (2 - dual K / 2) * lam (dual K) := N16_1Fin.pi_chi hk
  have e3 : dual K * K = 16 := by unfold dual; field_simp
  have e4 : lp (dual K) = lam (dual K) * dual K / 4 := N7_4Fin.lp_eq hk
  have key : -(lam K * (1 + crit K)) + π * chi (dual K) = lp (dual K) := by
    rw [e2, e4, e1]; unfold crit
    linear_combination (-(1 / 8) * lam (dual K)) * e3
  show -(criticalPair K).heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) =
    ((if y < 0 then lp (dual K) else -lp (dual K)) - π * chi (dual K)) + π * chi (dual K)
  rcases lt_or_gt_of_ne hy with h | h
  · have h1 : -y⁻¹ ∈ Side.right.ray := N29_7Fin.mem_ray.1.2 (neg_pos.2 (inv_lt_zero.2 h))
    rw [N48_1Fin.pair_heights K .right _ h1, ite_eq_left h, ite_eq_left h]
    show -(1 : ℝ) * _ * _ + _ = _
    linarith
  · have h1 : -y⁻¹ ∈ Side.left.ray := N29_7Fin.mem_ray.2.2 (neg_neg_of_pos (inv_pos.2 h))
    rw [N48_1Fin.pair_heights K .left _ h1, ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le)]
    show -(-1 : ℝ) * _ * _ + _ = _
    linarith

theorem height_valid {b : Steps} (hb : b.valid) (c : ℝ) : (b.withHeight c).valid := fun y hy => by
  filter_upwards [hb y hy] with z hz
  show b.value z + c = b.value y + c
  rw [hz]

/-- A constant added to the field is added to the data. -/
theorem law_height {b : Steps} (hb : b.valid) (c : ℝ) : b.law.map (fun g => shift g c) = (b.withHeight c).law := by
  obtain ⟨h1, h2⟩ := N47_2Fin.gff_of_law hb
  exact N47_2Fin.law_of_gff (height_valid hb c) (N14_1.gff_boundary_shift h2 c)

/-- **The shifted field of a gap has the outward data of the critical pair.** -/
theorem gap_law (hK : 4 < K) : (gapHeights (dual K)).law.map (fun g => shift g (π * chi (dual K))) =
    ((criticalPair K).outerSteps K).law := by
  rw [law_height (N40_4Fin.heights_valid _)]
  exact N47_2Fin.law_congr (height_valid (N40_4Fin.heights_valid _) _) outer_valid (finite_singleton 0)
    fun y hy => (outer_crit hK hy).symm

theorem meas_shift (c : ℝ) : Measurable fun g : HField => shift g c := N25_2.measurable_add_fld _

/-! ### The trace -/

theorem nice_dense {a : Stage} (h : N16_1Fin.Nice a) : a.path.trace ⊆ closure (a.path.trace ∩ pt '' H) := by
  have hT := N9_2Path.trace_path h.1
  have h1 : ∀ t : ℝ≥0, pt (a.η t) ∈ a.path.trace := fun t => by
    rw [hT]
    refine ⟨t / (1 + t), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩
    have h2 : (t : ℝ) / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    unfold Stage.fromTime
    rw [ite_eq_left h2]
    congr 2
    have h3 : (1 : ℝ) + t ≠ 0 := by positivity
    have : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
    rw [this, Real.toNNReal_coe]
  have h2 : ∀ t : ℝ≥0, pt (a.η t) ∈ closure (a.path.trace ∩ pt '' H) := fun t => by
    have h3 : ∃ᶠ u in 𝓝 t, pt (a.η u) ∈ a.path.trace ∩ pt '' H := by
      rw [frequently_iff]
      intro U hU
      obtain ⟨v, hv, hvU⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t + 1, by simp⟩
      obtain ⟨u, hu, hu0⟩ := N38_3Fin.off_real h.2.2.1 h.2.2.2 h.trace hv
      exact ⟨u, hvU ⟨hu.1.le, hu.2⟩, h1 u, a.η u, hu0, rfl⟩
    exact mem_closure_of_frequently_of_tendsto h3 ((OnePoint.continuous_coe.comp h.cont).tendsto t)
  intro z hz
  rw [hT] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  unfold Stage.fromTime
  split_ifs with h3
  · exact h2 _
  · rw [show a.endPoint = pole from ite_eq_left h.2.1]
    exact isClosed_closure.mem_of_tendsto (h.1.2.2.2 h.2.1) (Eventually.of_forall h2)

theorem nice_ok {a : Stage} (h : N16_1Fin.Nice a) : (a.path.map exchange).trace ⊆ closure half ∧
    (a.path.map exchange).trace ⊆ closure ((a.path.map exchange).trace ∩ pt '' H) := by
  have h1 : (a.path.map exchange).trace = exchange '' a.path.trace := N6_3Fin.map_trace_of N17_2Rev.continuous_exchange _
  have h2 : (a.path.map exchange).trace ⊆ closure ((a.path.map exchange).trace ∩ pt '' H) := by
    rw [h1]
    refine (image_mono (nice_dense h)).trans ((image_closure_subset_closure_image N17_2Rev.continuous_exchange).trans
      (closure_mono ?_))
    rintro _ ⟨z, ⟨h3, h4⟩, rfl⟩
    exact ⟨mem_image_of_mem _ h3, N17_2Raw.mapsTo_exchange_half h4⟩
  exact ⟨h2.trans (closure_mono inter_subset_right), h2⟩

/-- **The chord fills the half-plane for `8 ≤ K`.** -/
theorem full_ae (hK : 8 ≤ K) : ∀ᵐ g ∂(gapHeights (dual K)).law, (gchord K g).trace = closure half := by
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  have ho := (crit_legal hK4).1
  have h1 : ∀ᵐ c ∂chordal K (criticalPair K), c.trace = closure half := by
    have := N33_1Fin.fills K hK (criticalPair K) (crit_filling hK4) half (pt 0) pole id N17_2Close.stripChart_id
    rwa [N33_1Fin.chordIn_id] at this
  rw [← N4_5ZT.paired_fst hK0 ho] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  have h3 : ∀ᵐ x ∂paired K (criticalPair K), (graphPath K (criticalPair K) x.2).trace = closure half := by
    filter_upwards [h2, (N15_6.fieldGraph_graphPath hK0 ho).2] with x a1 a2
    rw [a2]; exact a1
  have h4 : ∀ᵐ ω ∂((criticalPair K).outerSteps K).law, (chord K (criticalPair K) ω).trace = closure half := by
    have hk := hK_dual hK4
    have hb : ((criticalPair K).outerSteps K).valid := outer_valid
    have := N40_1Fin.prob_b hk.1 hb
    have hh := N42_3Fin.hasData_law (w := criticalPair K) (K := K) hb
    have hcf := InteractingSLE.Theorem14.GW4Traverse.isCenteredCounterflowDriver_cfDrv GFFField.theorem12Param hk.1
      ((criticalPair K).outerSteps K).value ((criticalPair K).outerSteps K).changes N2_3.theorem13 hb hh
    have p4 := N33_1FinBd.counterflow_pair hk.1 (N17_1Fin.dual_dual hK0) hb hh hcf (N42_3Fin.inW_legal hK0 (crit_legal hK4)) rfl
    rw [N42_3Fin.paired_inW hK0 (crit_legal hK4)] at p4
    rw [← p4.2] at h3
    filter_upwards [ae_of_ae_map p4.1 h3] with ω h6
    have h7 : (graphPath K (criticalPair K) (signedIn (dual K) ω)).trace = closure half := by
      rw [N42_3Fin.signedIn_eq]; exact h6
    show ((graphPath K (criticalPair K) (signedIn (dual K) ω)).map exchange).trace = _
    rw [N6_3Fin.map_trace_of N17_2Rev.continuous_exchange, h7]
    refine Subset.antisymm (image_subset_iff.2 N17_2Raw.mapsTo_exchange) fun z hz =>
      ⟨exchange z, N17_2Raw.mapsTo_exchange hz, N3_2.exchange_exchange z⟩
  rw [← gap_law hK4] at h4
  exact ae_of_ae_map (meas_shift _).aemeasurable h4

/-- **The chord of a gap.** -/
theorem chordStep : ChordStep := by
  intro K hK
  obtain ⟨W, ζ, -, h1⟩ := chord_drv (w := criticalPair K) hK (crit_legal hK)
  rw [← gap_law hK] at h1
  have h2 : ∀ᵐ g ∂(gapHeights (dual K)).law, 8 ≤ K → (gchord K g).trace = closure half := by
    by_cases h : 8 ≤ K
    · exact (full_ae h).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h' => absurd h' h
  filter_upwards [ae_of_ae_map (meas_shift _).aemeasurable h1, h2] with g ⟨_, a, a1, _, a3⟩ b
  rw [gchord_eq] at b ⊢
  rw [a3] at b ⊢
  exact ⟨(nice_ok a1).1, (nice_ok a1).2, fun h w hw => (b h).symm ▸ subset_closure ⟨w, hw, rfl⟩⟩

end IGBlueprint.Lib.N42_4Fin
