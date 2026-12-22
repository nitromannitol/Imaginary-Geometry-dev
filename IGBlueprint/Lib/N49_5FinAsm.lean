import IGBlueprint.Lib.N49_5FinDefs
import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N47_2FinLawDis

/-!
# Node 49.5: the assembly

`statement_of`: the statement from 35.3 and the six steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {u : ℂ}

theorem branching_of (hK : narrow K) (hw : w = .bare ∨ w = criticalPair K) : w.branching K := by
  obtain ⟨h1, h2⟩ := hK
  rcases hw with rfl | rfl
  · exact N36_2Fin.bare_branching h1
  · have hc : (-2 : ℝ) < crit K := by unfold crit; linarith
    refine ⟨N7_1.legal_adj hc hc, fun e r hr => ?_⟩
    rw [criticalPair, N3_2.cum_adjacent_side _ _ _ hr]
    unfold crit
    cases e <;> simp only [Side.select] <;> norm_num <;> linarith

theorem lab_ae {v : ℂ} (h : earlyBanks K w v) : ∀ᵐ g ∂w.field K, Lab K w v g := by
  obtain ⟨h1, -, h3⟩ := h
  filter_upwards [h1.2.2, h3] with g a b
  exact ⟨a.1, b.1, b.2.1, b.2.2⟩

theorem toOut_cont (hv : u ∈ H) : Continuous (toOut u) :=
  N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hv)

/-- The two ends and the trace of a bank below the cover. -/
theorem bank_map {g : HField} (h : Lab K w u g) (hv : u ∈ H) (s : Side) :
    ((geometricBanks K w u g s).map (coverOut u)).start = pt (-u⁻¹) ∧ ((geometricBanks K w u g s).map (coverOut u)).finish = pole ∧
      ((geometricBanks K w u g s).map (coverOut u)).trace = coverOut u '' (geometricBanks K w u g s).trace := by
  have hc : ContinuousOn (coverOut u) (geometricBanks K w u g s).trace :=
    (toOut_cont hv).comp_continuousOn (h.shape.2.2.2.2.2.1.mono (N47_2Fin.walk_closed s))
  obtain ⟨a, b, c⟩ := N59_2Fin.map_facts' (N19_2.isCompact_trace _) subset_rfl hc
  refine ⟨?_, ?_, c⟩
  · rw [a, (h.ord.1 s).2.1, h.shape.2.1]
    have h0 := N62_7Fin.cover_zero (N62_7Fin.dual_seed hv).1
    rwa [(N62_7Fin.dual_seed hv).2] at h0
  · rw [b, (h.ord.1 s).2.2, h.shape.1.2.1]
    show exchange (coverIn u pole) = pole
    rw [N56_9Fin.coverIn_pole hv, N59_2Fin.exchange_zero]

theorem seed_near {g : HField} (h : Lab K w u g) (hv : u ∈ H) {s : Side} {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {x : ℂ} {ε : ℝ}
    (h1 : (((((geometricBanks K w u g s).map (coverOut u)).part 0 q).map exchange).trace ⊆ pt '' Metric.ball x ε)) : ‖u - x‖ < ε := by
  set Y := (geometricBanks K w u g s).map (coverOut u) with hY
  have hs : (Y.part 0 q).start = pt (-u⁻¹) := by
    rw [← (bank_map h hv s).1]
    exact N1_1J.part_start Y 0 q
  have h2 := N59_2Fin.map_facts' (N19_2.isCompact_trace (Y.part 0 q)) subset_rfl N17_2Rev.continuous_exchange.continuousOn
  obtain ⟨y, hy, e⟩ := h1 (h2.2.2 ▸ mem_image_of_mem _ (N15_8Fin.start_mem (Y.part 0 q)))
  have hu0 : -u⁻¹ ≠ 0 := fun h0 => by
    have := (N62_7Fin.dual_seed hv).1
    rw [h0] at this; exact lt_irrefl (0 : ℝ) this
  rw [hs, N59_2Fin.exchange_of_ne hu0, (N62_7Fin.dual_seed hv).2] at e
  rw [← OnePoint.coe_injective e, ← dist_eq_norm]
  exact hy

/-- **The assembly.** -/
theorem statement_of (hP : PathStep) (hC : CutStep) (hG : GeoStep) (hU : UniqStep) (hL : LimStep) (hR : ProdStep) (h35 : Open35_3) :
    Statement := by
  intro K w z u hK hw hz hu A hB hT
  have hwb := branching_of hK hw
  rcases hT with ⟨⟨i, rfl⟩, h⟩ | ⟨j, hj⟩
  · exact ⟨hB i, h⟩
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  -- the labels tend to `u`
  obtain ⟨g₀, hg₀, hl₀⟩ := (hj.and (ae_all_iff.2 fun i => lab_ae (hB i))).exists
  have hnear : ∀ᶠ n : ℕ in atTop, z (j n) ≠ u ∧ ‖z (j n) - u‖ < 1 / ((n : ℝ) + 1) := by
    filter_upwards [hg₀] with n hn
    refine ⟨hn.1, ?_⟩
    obtain ⟨-, -, -, -, -, p, hp, q, hq, -, -, -, h1, -⟩ := hn.2 .left
    exact seed_near (hl₀ (j n)) (hzH _) hq h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hnear
  set v : ℕ → ℂ := fun n => z (j (n + N)) with hvdef
  have hv : ∀ n, v n ∈ H ∧ v n ≠ u := fun n => ⟨hzH _, (hN _ (Nat.le_add_left N n)).1⟩
  have hε : Tendsto (fun n : ℕ => 1 / (((n + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) N).2 tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hN _ (Nat.le_add_left N n)).2.le) hε
  have key : ∀ᵐ g ∂w.field K, ∃ Z : BankPair, Z = geometricBanks K w u g ∧ (∀ s, (Z s).map (coverOut u) = A g s) ∧
      properShape K w u g Z ∧ Z.ordered (fullLift K w u g) ∧
      (∀ C ∈ Z.disks, ∀ s, BackwardsOn (fullLift K w u g) (Z.across C s)) ∧
      (∀ s, Tendsto (fun n => (geometricBanks K w (v n) g s).fd (Z s)) atTop (𝓝 0)) ∧
      Tendsto (fun n => (fullLift K w (v n) g).fd (fullLift K w u g)) atTop (𝓝 0) ∧
      (∀ C ∈ Z.disks, ∀ᶠ n in atTop, Link u (v n) Z (fullLift K w u g) (geometricBanks K w (v n) g) (fullLift K w (v n) g) C) ∧
      ∀ s, (A g s).through (frontier half) = (outwardArrival K w u (s.θ + π) g).stem := by
    filter_upwards [hP h35 K w hK hwb u hu v hv, hC h35 K w hK hwb z hz hB u hu v hv hlim, ae_all_iff.2 fun n => lab_ae (hB (j (n + N))), hj]
      with g h1 h2 h3 h4
    have h5 : ∀ᶠ n in atTop, ∀ s, markedMerge K w u (v n) g (A g s) s (pt '' Metric.ball u (1 / (((n + N : ℕ) : ℝ) + 1))) :=
      ((tendsto_add_atTop_nat N).eventually h4).mono fun n hn => hn.2
    obtain ⟨Z, a1, a2, a3, a4, a5, a6, a7⟩ := hG K w u v g (A g) hu hv hlim h3 h1 h2 ⟨_, hε, h5⟩
    obtain ⟨n, hn⟩ := h5.exists
    exact ⟨Z, hU K w u g Z _ a2 (Classical.epsilon_spec ⟨Z, a2⟩), a1, a2, a3, a4, a5, a6, a7, fun s => (hn s).2.2.1⟩
  have hmB : AEMeasurable (geometricBanks K w u) (w.field K) := aemeasurable_pi_iff.2 fun s =>
    hL _ (fun n g => geometricBanks K w (v n) g s) _ (fun n => (aemeasurable_pi_iff.1 (hB (j (n + N))).1.1) s) (by
      filter_upwards [key] with g hg
      obtain ⟨Z, e, -, -, -, -, h, -⟩ := hg
      rw [← e]; exact h s)
  have hmX : AEMeasurable (fullLift K w u) (w.field K) :=
    hL _ (fun n g => fullLift K w (v n) g) _ (fun n => (hB (j (n + N))).1.2.1) (by
      filter_upwards [key] with g hg
      obtain ⟨Z, e, -, -, -, -, -, h, -⟩ := hg
      exact h)
  refine ⟨⟨⟨hmB, hmX, ?_⟩, ?_, ?_⟩, ?_⟩
  · filter_upwards [key] with g hg
    obtain ⟨Z, e, -, h, -⟩ := hg
    rw [← show Z = IGBlueprint.geometricBanks K w u g from e]
    exact ⟨h, fun Z' h' => hU K w u g _ _ h' h⟩
  · refine hR K w u v hK hwb hu hv hlim (fun n => ⟨(hB (j (n + N))).1, (hB (j (n + N))).2.1⟩) hmB hmX ?_
    filter_upwards [key] with g hg
    obtain ⟨Z, e, -, h1, -, -, h2, -, h3, -⟩ := hg
    rw [← e]; exact ⟨h1, h2, h3⟩
  · filter_upwards [key] with g hg
    obtain ⟨Z, e, h0, -, h1, h2, -, -, -, h3⟩ := hg
    rw [← show Z = IGBlueprint.geometricBanks K w u g from e]
    exact ⟨h1, h2, fun s => by rw [h0 s]; exact h3 s⟩
  · filter_upwards [key] with g hg
    obtain ⟨Z, e, h0, -⟩ := hg
    rw [← show Z = IGBlueprint.geometricBanks K w u g from e]; exact h0

end IGBlueprint.Lib.N49_5Fin
