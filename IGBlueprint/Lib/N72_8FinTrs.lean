import IGBlueprint.Lib.N72_8FinTrsTal
import IGBlueprint.Lib.N72_8FinTcsAe

/-!
# Node 72.8, `SeenReal`, part 2: the restart (`restStep`)

A sample which runs through a real point of a ride is cut at a good time with the tip in the half-plane, shortly before the contact: the rest is a sample of the given full set
`E'`, and a `Tail` in the chart of the ride after the chart of the past (`Trs.tail_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample later Carrier)
open IGBlueprint.Lib.N72_8Fin.Tlg (Smp)
open IGBlueprint.Lib.N72_8Fin.Tsn (FullS StS)

namespace Trs

/-- The carrier of the samples whose path is the one of a stage in `E`. -/
theorem carrier_of {k : ℝ} (hk : flowing k) {E : Set StS} (hE : FullS k E) :
    ∃ C : Set Sample, Carrier k C ∧ ∀ w c g, (w, (c, g)) ∈ C → ∃ Y : Stage, (w, (Y, g)) ∈ E ∧ Y.path = c := by
  obtain ⟨C, -, -, -, h1, -, -⟩ := Tlg.exists_both hk
  refine ⟨C ∩ Tcs.curE k E, ⟨h1.1.inter (Tcs.measurableSet_curE hE.1), fun p hp => h1.2.1 p hp.1, fun w hw => ?_⟩, fun w c g h => Tcs.curE_spec h.2⟩
  filter_upwards [h1.2.2 w hw, Tcs.full_curE hk hE hw] with z a b using ⟨a, b⟩

/-- **A good time with the tip in the half-plane** between two times. -/
theorem good_time {k : ℝ} {C : Set Sample} {w : Word} {X : Stage} {h : HField} (hX : Smp C k w X h) {p q : ℝ≥0} (hpq : p < q) (hq : (q : ℝ≥0∞) < X.life) :
    ∃ s, p < s ∧ s < q ∧ X.η s ∈ H ∧ Rid.Good C k w X h s := by
  obtain ⟨u, h1, h2, h3⟩ := hX.base.leaves p q hpq hq
  obtain ⟨d, hd, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((Rid.tr_cont hX.base.reg).continuousAt.eventually (N59_2Fin.isOpen_uh.mem_nhds
    (show N43_1Fin.tr X u ∈ H by show X.η _ ∈ H; rw [Real.toNNReal_coe]; exact h3)))
  have a1 : (p : ℝ) < u := h1
  have a2 : (u : ℝ) < q := h2
  have a0 : (0 : ℝ) ≤ p := p.coe_nonneg
  obtain ⟨s, hs, hG⟩ := Rid.exists_ae (a := (p : ℝ)) (b := q) (hX.ae.mono fun s hs _ => hs) (lt_min a2 (show (u : ℝ) < u + d by linarith)) a1.le (min_le_left _ _)
  have b0 : 0 < s := a0.trans_lt (a1.trans hs.1)
  have b1 : s < q := hs.2.trans_le (min_le_left _ _)
  have b2 : s < u + d := hs.2.trans_le (min_le_right _ _)
  have b3 : s.toNNReal < q := (Real.toNNReal_lt_iff_lt_coe b0.le).2 b1
  exact ⟨s.toNNReal, (Real.lt_toNNReal_iff_coe_lt).2 (a1.trans hs.1), b3, h4 s (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], b2⟩),
    hG (Real.toNNReal_pos.2 b0) ((ENNReal.coe_lt_coe.2 b3).trans hq)⟩

end Trs

namespace Tsn

/-- **The restart.** -/
theorem restStep : RestStep := by
  intro k hk E' hE'
  obtain ⟨C, hC, hCE⟩ := Trs.carrier_of hk hE'
  obtain ⟨E, hE, hS⟩ := Tlg.exists_smp hk hC
  refine ⟨E, hE, fun w Y h hY W hW g A t Φ a a₀ x₀ ρ ε κ ht Rd => ?_⟩
  have hX := hS w Y h hY
  obtain ⟨τ, D, hτ⟩ := N62_8Fin.stage_clock hX.base.reg hX.base.life 0
  -- the window
  have hε := Rd.eps
  obtain ⟨l₀, i1, i2⟩ := exists_between (max_lt (show t - ε < t by linarith) ht.1)
  obtain ⟨l, i3, i4⟩ := exists_between i2
  obtain ⟨r, i5, i6⟩ := exists_between (lt_min (show t < t + ε by linarith) ht.2)
  have j1 : t - ε < l₀ := (le_max_left _ _).trans_lt i1
  have j2 : 0 < l₀ := (le_max_right _ _).trans_lt i1
  have j3 : r < t + ε := i6.trans_le (min_le_left _ _)
  have j4 : r < 1 := i6.trans_le (min_le_right _ _)
  have hI : Icc l₀ r ⊆ Icc (t - ε) (t + ε) := Icc_subset_Icc j1.le j3.le
  have hI' : Icc l r ⊆ Icc l₀ r := Icc_subset_Icc i3.le le_rfl
  have mI : ∀ o ∈ Icc l₀ r, κ o ∈ Ico (0 : ℝ) 1 := fun o ho => ⟨(Rd.mem (hI ho)).1.le, (Rd.mem (hI ho)).2⟩
  have m0 : l₀ ∈ Icc l₀ r := ⟨le_rfl, by linarith⟩
  have ml : l ∈ Icc l₀ r := ⟨i3.le, by linarith⟩
  -- the restart time
  obtain ⟨s, s1, s2, s3, R, s4⟩ := Trs.good_time hX (D.mono (mI _ m0) (mI _ ml) (Rd.mono (hI m0) (hI ml) i3)) (D.lt _ (mI _ ml))
  have Cu : Trs.Cut w Y s := ⟨hX.base.reg, hX.base.ready.1, R.pos, R.lt, s3⟩
  obtain ⟨Z, hZ, hZp⟩ := hCE _ _ _ s4
  have hp : Z.path = (later Y w s).path := hZp.trans (N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift)
  have hb : ∀ q ∈ Icc s (τ (κ r)), Y.η q ∈ ball (x₀ : ℂ) ρ := fun q hq => by
    obtain ⟨o, ho, e⟩ := intermediate_value_Icc (m0.2) (D.cont.comp (Rd.clk.mono hI) mI) ⟨s1.le.trans hq.1, hq.2⟩
    obtain ⟨z, z1, z2, -⟩ := Rd.run o (hI ho)
    rw [hτ _ (mI o ho)] at z2
    have e' : τ (κ o) = q := e
    rw [e'] at z2
    rw [OnePoint.coe_injective z2]; exact z1.2
  obtain ⟨Ψ, α, N, κ', h1, h2⟩ := Trs.tail_of hk hX Cu R hp hW Rd D hτ (j2.trans i3) i4 i5 j4 (hI'.trans hI) s2 hb
  exact ⟨_, Z, _, hZ, Ψ, α, N, κ', l, r, h1, h2⟩

end Tsn

end IGBlueprint.Lib.N72_8Fin
