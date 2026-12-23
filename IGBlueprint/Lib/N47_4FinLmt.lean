import IGBlueprint.Lib.N47_4FinLim

/-!
# Node 47.4: exhaustion by the late bands, and the limits of variances and means
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (gc)

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {Y : ℕ → BankPair} {X' : ℕ → Curve} {τ : ℕ → Sph} {V : ℕ → Region}

/-- The variances of an exhaustion converge. -/
theorem gc_exh {O : Set ℂ} {On : ℕ → Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) (hn : ∀ n, IsOpen (On n)) (hs : ∀ n, On n ⊆ O)
    (hK : ∀ M ⊆ O, IsCompact M → ∀ᶠ n in atTop, M ⊆ On n) (φ : HTest) : Tendsto (fun n => gc (On n) φ φ) atTop (𝓝 (gc O φ φ)) := by
  have e1 := InteractingSLE.LocalSets.ofReal_zeroGFFTestCov_eq_iSup hO hOH φ
  have e2 := fun n => InteractingSLE.LocalSets.ofReal_zeroGFFTestCov_eq_iSup (hn n) ((hs n).trans hOH) φ
  have h1 : Tendsto (fun n => ENNReal.ofReal (gc (On n) φ φ)) atTop (𝓝 (ENNReal.ofReal (gc O φ φ))) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => ?_⟩
    · show ∀ᶠ n in atTop, a < ENNReal.ofReal (QuantumZipper.zeroGFFTestCov (On n) φ φ)
      have ha' : a < ENNReal.ofReal (QuantumZipper.zeroGFFTestCov O φ φ) := ha
      rw [e1] at ha'
      obtain ⟨f, ha1⟩ := lt_iSup_iff.1 ha'
      obtain ⟨hf, ha2⟩ := lt_iSup_iff.1 ha1
      filter_upwards [hK _ hf.1.2.2 hf.1.2.1.isCompact] with n hh
      rw [e2 n]
      exact ha2.trans_le (le_iSup₂_of_le f ⟨⟨hf.1.1, hf.1.2.1, hh⟩, hf.2⟩ le_rfl)
    · exact (ENNReal.ofReal_le_ofReal (N42_1Fin.cov_mono (hn n) hO (hs n) hOH φ)).trans_lt ha
  have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
  rw [ENNReal.toReal_ofReal (N42_1Fin.cov_nonneg hO hOH φ)] at h2
  refine h2.congr fun n => ?_
  exact ENNReal.toReal_ofReal (N42_1Fin.cov_nonneg (hn n) ((hs n).trans hOH) φ)

/-- The target is in no cell; a compact set of cells is away from it. -/
theorem Rnd.away {X : Curve} (h : Rnd K u Z X (pt 0)) {T : Chamber} (hT : T ∈ Z.disks) (hTl : T.leave = pt 0) {f : SphereMap} (hf : Z.fits T f) {M : Set ℂ}
    (hM : IsClosed M) (hMO : M ⊆ Ot u Z) : ∃ s > 0, ∀ ξ ∈ H, localCoord (toOut u ∘ f) ξ ∈ M → s < ‖ξ‖ := by
  have h0 : (0 : ℂ) ∈ closure H := clH.2 (by simp)
  have hc := h.chart_cont hT hf 0 h0
  have hn : localCoord (toOut u ∘ f) 0 ∉ M := fun hh => by
    obtain ⟨x, hx, e⟩ := hMO hh
    have e1 : pt (localCoord (toOut u ∘ f) 0) = toOut u (f (pt 0)) := N17_2Chart.pt_value (h.chart_fin hT hf h0)
    rw [e1, hf.1.1.2.1, hTl] at e
    have e2 := N64_6Fin.out_injective h.hu e
    rw [e2] at hx
    have h1 : pt 0 ∈ (Z .left).trace := by rw [← h.start .left]; exact N47_2Fin.run_mem _ ⟨le_rfl, zero_le_one⟩
    exact Set.disjoint_left.1 h.occ_rim hx (Or.inl h1)
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin (hM.isOpen_compl.mem_nhds hn))
  refine ⟨δ / 2, half_pos hδ, fun ξ hξ hh => ?_⟩
  by_contra hlt
  push Not at hlt
  exact h1 ⟨by rw [mem_ball_zero_iff]; linarith, subset_closure hξ⟩ hh

namespace Lat

variable (L : Lat K w u Z X Y X' τ V)
include L

/-- A cell of the limit which is not the last one is a cell of every late band. -/
theorem other {C : Chamber} (hC : C ∈ Z.disks) (hl : C.leave ≠ pt 0) (n : ℕ) : C.leave ∉ disc ∧ C ∈ (Y n).disks := by
  have h1 : C.leave ∉ disc := fun hd => hl (L.lim.inner hC.2.1 hd)
  exact ⟨h1, (L.lim.toBnd.move (L.band n).toBnd (L.inn n) (L.join n) hC h1).1⟩

/-- **All cells of the limit have good data.** -/
theorem cells : ∀ C ∈ Z.disks, ∃ R : RoundCell, R.valid K w u Z C ∧ Strong R u Z := by
  intro C hC
  by_cases hl : C.leave = pt 0
  · obtain ⟨T, hT, hTl, R, h1, h2, -⟩ := L.last
    rw [L.lim.last_uniq hC hT hl hTl]; exact ⟨R, h1, h2⟩
  · obtain ⟨h1, h2⟩ := L.other hC hl 0
    obtain ⟨R, h3, h4⟩ := L.good 0 C h2
    have hJ : ∀ s, Joined (V 0) (Y 0 s) (Z s) := fun s => (L.join 0 s).symm
    exact ⟨R, (L.band 0).valid_move L.lim (L.inn 0) hJ h2 h1 h3, L.lim.strong_move (L.band 0) (L.inn 0) (L.join 0) hC h1 h3.1 h4⟩

theorem sub_Ot (n : ℕ) : Ot u (Y n) ⊆ Ot u Z := fun _ hζ => image_mono (L.lim.toBnd.occ_sub (L.sub n)) hζ

/-- **The cells of the late bands exhaust those of the limit.** -/
theorem exh {M : Set ℂ} (hM : IsCompact M) (hMO : M ⊆ Ot u Z) : ∀ᶠ n in atTop, M ⊆ Ot u (Y n) := by
  obtain ⟨T, hT, hTl, R, h1, -, -⟩ := L.last
  obtain ⟨z₀, hz₀, hn, e₀⟩ := h1.2.1
  obtain ⟨s, hs, h2⟩ := L.lim.away hT hTl h1.1 hM.isClosed hMO
  have hs' : 0 < min s (1 / 2) := lt_min hs (by norm_num)
  filter_upwards [L.stage hT hTl h1.1 hz₀ hn e₀ hs' ((min_le_right _ _).trans_lt (by norm_num))] with n hst ζ hζ
  obtain ⟨-, T', Q, A⟩ := hst
  obtain ⟨C, hC, h3⟩ := mem_Ot.1 (hMO hζ)
  by_cases hl : C.leave = pt 0
  · rw [L.lim.last_uniq hC hT hl hTl] at h3
    obtain ⟨ξ, hξ, rfl⟩ := (mem_cell L.lim hT h1.1).1 h3
    have h4 : min s (1 / 2) < ‖ξ‖ := (min_le_left _ _).trans_lt (h2 ξ hξ hζ)
    refine mem_Ot.2 ⟨T', A.mem, (mem_cell (L.band n) A.mem A.valid.1).2 ⟨_, A.tr.up ξ hξ h4, ?_⟩⟩
    exact (congrArg (fun x => value (toOut u x)) (A.fac ξ ⟨subset_closure hξ, h4⟩)).symm
  · exact mem_Ot.2 ⟨C, (L.other hC hl n).2, h3⟩

/-- **The variances converge.** -/
theorem green (φ : HTest) : Tendsto (fun n => gc (Ot u (Y n)) φ φ) atTop (𝓝 (gc (Ot u Z) φ φ)) :=
  gc_exh (Ot_open L.lim) (Ot_H L.lim) (fun n => Ot_open (L.band n)) L.sub_Ot (fun _ hMO hM => L.exh hM hMO) φ

theorem mean_cont {mf : ℂ → ℝ} (hm : MeanOf K w u Z mf) : ContinuousOn mf (Ot u Z) := fun ζ hζ => by
  obtain ⟨C, hC, h1⟩ := mem_Ot.1 hζ
  obtain ⟨R, h2, -⟩ := L.cells C hC
  exact (hm.harm L.lim hC h2 ζ h1).1.continuousAt.continuousWithinAt

theorem mean_cont' {n : ℕ} {mf : ℂ → ℝ} (hm : MeanOf K w u (Y n) mf) : ContinuousOn mf (Ot u (Y n)) := fun ζ hζ => by
  obtain ⟨C, hC, h1⟩ := mem_Ot.1 hζ
  obtain ⟨R, h2, -⟩ := L.good n C hC
  exact (hm.harm (L.band n) hC h2 ζ h1).1.continuousAt.continuousWithinAt

/-- **The means converge** on tests in the cells. -/
theorem pair {mf : ℕ → ℂ → ℝ} (hm : ∀ n, MeanOf K w u (Y n) (mf n)) {m : ℂ → ℝ} (hmZ : MeanOf K w u Z m) (φ : HTest) (hφ : tsupport (φ : ℂ → ℝ) ⊆ Ot u Z) :
    Tendsto (fun n => ∫ z, mf n z * φ z) atTop (𝓝 (∫ z, m z * φ z)) := by
  have hM : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  obtain ⟨T, hT, hTl, R, h1, h1S, h2⟩ := L.last
  obtain ⟨c1, c2⟩ := h2 mf hm
  obtain ⟨s, hs, h3⟩ := L.lim.away hT hTl h1.1 hM.isClosed hφ
  have hoth : ∀ C ∈ Z.disks, C.leave ≠ pt 0 → ∀ ζ, pt ζ ∈ toOut u '' C.U → ∀ n, mf n ζ = m ζ := fun C hC hl ζ hζ n => by
    obtain ⟨R', h4, -⟩ := L.cells C hC
    obtain ⟨h5, h6⟩ := L.other hC hl n
    obtain ⟨ξ, hξ, rfl⟩ := (mem_cell L.lim hC h4.1).1 hζ
    have h7 := L.lim.valid_move (L.band n) (L.inn n) (L.join n) hC h5 h4
    exact (hm n C h6 R' h7 ξ hξ).trans (hmZ C hC R' h4 ξ hξ).symm
  have hlast : ∀ {ζ}, ζ ∈ Ot u Z → (∃ C ∈ Z.disks, C.leave ≠ pt 0 ∧ pt ζ ∈ toOut u '' C.U) ∨ ∃ ξ ∈ H, localCoord (R.chart u) ξ = ζ := fun {ζ} hζ => by
    obtain ⟨C, hC, h4⟩ := mem_Ot.1 hζ
    by_cases hl : C.leave = pt 0
    · rw [L.lim.last_uniq hC hT hl hTl] at h4
      exact Or.inr ((mem_cell L.lim hT h1.1).1 h4)
    · exact Or.inl ⟨C, hC, hl, h4⟩
  set M := 2 * (lam K * (crit K + 3)) + |chi (dual K)| with eM
  have hM0 : 0 ≤ M := by
    have h4 : 0 < lam K := N17_1Fin.lam_pos (by linarith [L.hK])
    have h5 : 0 < crit K + 3 := by unfold crit; linarith [L.hK]
    positivity
  -- bounds
  have hbd : ∀ᶠ n in atTop, ∀ z ∈ tsupport (φ : ℂ → ℝ), |mf n z - m z| ≤ M := by
    filter_upwards [c2 s hs] with n hn z hz
    rcases hlast (hφ hz) with ⟨C, hC, hl, h4⟩ | ⟨ξ, hξ, rfl⟩
    · rw [hoth C hC hl z h4 n, sub_self, abs_zero]; exact hM0
    · rw [hmZ T hT R h1 ξ hξ]; exact hn ξ hξ (h3 ξ hξ hz)
  have hpt : ∀ z ∈ tsupport (φ : ℂ → ℝ), Tendsto (fun n => mf n z) atTop (𝓝 (m z)) := fun z hz => by
    rcases hlast (hφ hz) with ⟨C, hC, hl, h4⟩ | ⟨ξ, hξ, rfl⟩
    · exact tendsto_const_nhds.congr fun n => (hoth C hC hl z h4 n).symm
    · rw [hmZ T hT R h1 ξ hξ]; exact c1 ξ hξ
  -- continuity of the products
  have hφc : Continuous (φ : ℂ → ℝ) := φ.continuous
  have hprod : ∀ {O : Set ℂ} {g : ℂ → ℝ}, IsOpen O → ContinuousOn g O → tsupport (φ : ℂ → ℝ) ⊆ O → Continuous fun z => g z * φ z := fun {O g} hO hg hs => by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · exact (hg.continuousAt (hO.mem_nhds (hs hz))).mul hφc.continuousAt
    · have h4 : (fun z => g z * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact continuousAt_const.congr h4.symm
  have hmc := hprod (Ot_open L.lim) (L.mean_cont hmZ) hφ
  have hint : Integrable fun z => (|m z * φ z| + M * |φ z|) := by
    have k1 : HasCompactSupport fun z => m z * φ z := φ.hasCompactSupport.mul_left
    have k2 : HasCompactSupport fun z => |φ z| := φ.hasCompactSupport.comp_left (g := fun x : ℝ => |x|) abs_zero
    exact (hmc.integrable_of_hasCompactSupport k1).abs.add ((hφc.abs.integrable_of_hasCompactSupport k2).const_mul M)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint (ae_of_all _ fun z => ?_)
  · filter_upwards [L.exh hM hφ] with n hn using (hprod (Ot_open (L.band n)) (L.mean_cont' (hm n)) hn).aestronglyMeasurable
  · filter_upwards [hbd] with n hn
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have e : mf n z * φ z = m z * φ z + (mf n z - m z) * φ z := by ring
      rw [e, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hn z hz) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  · by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · exact (hpt z hz).mul_const _
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp

end Lat

end IGBlueprint.Lib.N47_4Fin
