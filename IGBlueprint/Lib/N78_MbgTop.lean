import IGBlueprint.Lib.N78_MbgLat
import IGBlueprint.Lib.N78_MldTxt
import IGBlueprint.Lib.N78_MldArc
import IGBlueprint.Lib.N78_MldBeg

/-!
# Node 78.1: `CatchLineStep`

The boundary line comes to the end `x` of the merged seed line through the half-plane (`ae_arc`), so it is at later times at points `y` of the real line beyond `x`, as near
as one likes (`ae_lat_graph`). Next to such a contact it runs along the line from a rational point next to `y` (`N79_1Cov.cover_times`), and this point is beyond `x` too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mbg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom IGBlueprint.Lib.N78_Mld

theorem mirror_rp (r : ℝ) : mirror (realPt r) = realPt (-r) := by
  show pt (-(starRingEnd ℂ) (r:ℂ)) = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_neg]; rfl

/-- Contacts after `T`, on the side away from the origin. -/
theorem later {X : Curve} (h1 : Lat X) (h2 : Lat (X.map mirror)) {T x u : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hx : x ≠ 0) (e : X.run T = realPt x)
    (hu : u ∈ Ico 0 T) (hH : ∀ r ∈ Ico u T, X.run r ∈ half) : ∀ ε > 0, ∃ t ∈ Ioo T (T + ε), t < 1 ∧ ∃ y : ℝ, 0 < x * (y - x) ∧ X.run t = realPt y := by
  intro ε hε
  rcases lt_or_gt_of_ne hx with h | h
  · have hm : ∀ s, (X.map mirror).run s = mirror (X.run s) := fun s => by
      rw [N1_1.map_eq_cmap N1_1.iso_mirror X]; exact N1_3.run_cmap N1_1.iso_mirror X s
    obtain ⟨t, ht, ht1, y, hy, h3⟩ := h2 T hT (-x) (by linarith) (by rw [hm, e, mirror_rp])
      ⟨u, hu, fun r hr => by rw [hm]; exact (ExtYu.mem_mirror_half _).2 (hH r hr)⟩ ε hε
    refine ⟨t, ht, ht1, -y, mul_pos_of_neg_of_neg h (by linarith), ?_⟩
    have h4 := congrArg mirror h3
    rwa [hm, mirror_rp, N1_1.mirror_mirror] at h4
  · obtain ⟨t, ht, ht1, y, hy, h3⟩ := h1 T hT x h e ⟨u, hu, hH⟩ ε hε
    exact ⟨t, ht, ht1, y, mul_pos h (by linarith), h3⟩

/-- The word of the moving path (`N78_Mld.moving_adjacent`, whose module rests on a file with open theorems). -/
theorem moving_word {p : PairParameters} (hp : p.good) (j : Bool) : ∃ l r : ℝ, -2 < l ∧ -2 < r ∧ movingWord p j = .adjacent l r := by
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have h1 := div_pos hp.2.1 hlam
  have h2 := div_pos (sub_pos.2 hp.2.2) hlam
  cases j
  · exact ⟨p.left, p.right, by unfold PairParameters.left; linarith, by unfold PairParameters.right; linarith, rfl⟩
  · refine ⟨p.swap.left, p.swap.right, ?_, ?_, rfl⟩
    · have : 0 < (p.r - (p.r - p.d)) / lam p.q := by rw [sub_sub_cancel]; exact h1
      show -2 < (p.r - (p.r - p.d)) / lam p.q - 2; linarith
    · show -2 < (p.r - p.d) / lam p.q - 2; linarith

/-- **`CatchLineStep`.** -/
theorem catchLineStep : CatchLineStep := by
  intro p hp j z hz
  obtain ⟨l, r, hl, hr, hw'⟩ := moving_word hp j
  have hq := hp.1
  have hw := moving_legal hp j
  rw [hw'] at hw ⊢
  set w : Word := .adjacent l r with hwd
  have hb : (N7_1H.stepsOf p.q w).valid := N7_1H.stepsOf_valid _ _
  have hrd := ready_steps hq hw
  have g1 := N43_2Fin.ae_fine_half (θ := 0) hq hb hz
  have g2 := N79_1Cov.cover_times hq hb hrd
  have g3 := N79_1Clo.markHalf p.q hq _ hb 0 0 hrd
  rw [law_eq] at g1 g2 g3
  filter_upwards [ae_arc hq hw hz, ae_stem (w := w) hq hz, g1, g2, g3, ae_lat_graph hq hl hr, ae_chordX hq hw] with h hA hst hg hC hM' hLat hXc hM hG ε hε
  rw [N65_1Fin.ArmS.line_zero hq.1 hw.1 h] at hC hM'
  set X := graphPath p.q w h with hX
  set a := arr p.q w z h with ha
  have hfin : (seedCurve p.q w z 0 h).finish = realPt a.x := by rw [← hst]; exact hG.1.1.2.2
  obtain ⟨x, T, u, f, hA⟩ := hA hM (by rw [hfin]; exact OnePoint.coe_ne_infty _)
  have hxa : a.x = x := by exact_mod_cast OnePoint.coe_injective (hfin.symm.trans hA.finish)
  have hx : x ≠ 0 := fun h0 => by
    have := hG.2.2
    rw [hxa, h0, mul_zero] at this
    exact lt_irrefl _ this
  rw [hxa]
  have hT : T ∈ Ioo (0:ℝ) 1 := ⟨hA.start.1.trans hA.start.2, hA.time⟩
  have hP := N43_2Fin.path_of_fine hg
  have hhalf : ∀ s ∈ Ico u T, X.run s ∈ half := fun s hs => by rw [(hA.clock s hs).2]; exact ⟨_, hP.maps (hA.clock s hs).1, rfl⟩
  have hlat := later hLat.1 hLat.2 hT hx hA.last ⟨hA.start.1.le, hA.start.2⟩ hhalf
  -- a later contact `y` next to `x`
  have hO : IsOpen (pt '' ball (x:ℂ) (ε / 3)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨δ, hδ, hb1⟩ := Metric.isOpen_iff.1 (hO.preimage (N17_2Window.continuous_run X)) T
    (by show X.run T ∈ pt '' ball (x:ℂ) (ε / 3); rw [hA.last]; exact ⟨(x:ℂ), mem_ball_self (by positivity), rfl⟩)
  obtain ⟨τ, hτ, hτ1, y, hy, ey⟩ := hlat δ hδ
  have hτ' : τ ∈ Ioo (0:ℝ) 1 := ⟨hT.1.trans hτ.1, hτ1⟩
  set ρ := |y - x| with hρd
  have hρ : 0 < ρ := abs_pos.2 fun h0 => by rw [h0, mul_zero] at hy; exact lt_irrefl _ hy
  have hρε : ρ < ε / 3 := by
    obtain ⟨v, hv, e⟩ := hb1 (show τ ∈ ball T δ by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])
    rw [ey] at e
    rw [OnePoint.coe_injective e, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hv
    exact hv
  obtain ⟨x', k1, k2, k3, c, c', t, t', l1, l2, l3, l4, -, l5, l6, l7, l8⟩ := hC.2 τ hτ' y ey (hM' τ hτ' y ey) ρ hρ (τ + 1) (by linarith)
  set B := (N7_1H.stepsOf p.q w).line p.q x' 0 h with hB
  have hxx : |(x':ℝ) - x| < 2 * ρ := by
    have := abs_sub_le (x':ℝ) y x
    linarith
  refine ⟨x', ?_, by linarith, k2, ?_⟩
  · have h1 : x * (y - x) = |x| * ρ := by rw [hρd, ← abs_mul, abs_of_pos hy]
    have h2 : -(|x| * |(x':ℝ) - y|) ≤ x * (x' - y) := by rw [← abs_mul]; exact neg_abs_le _
    have h3 : |x| * |(x':ℝ) - y| < |x| * ρ := mul_lt_mul_of_pos_left k1 (abs_pos.2 hx)
    have h4 : x * ((x':ℝ) - x) = x * (y - x) + x * (x' - y) := by ring
    rw [h4]; linarith
  -- the common arc, after the time `T`
  have hft : B.firstTime (N79_1Cov.discOut x' ρ) ≤ 1 := N6_1C.firstTime_le_one _ _
  have ht'1 : t' ≤ 1 := l7.trans hft
  have hcc : c < c' := l2.trans l3
  have e1 : X.run '' Icc c c' = B.run '' Icc t t' := by
    rw [← N15_1.trace_part X l1 hcc.le l4, l8, N15_1.trace_part B l5 l6.le ht'1]
  have e2 : X.run c = B.run t := by rw [← N47_3Fin.run_part_zero X c c', l8, N47_3Fin.run_part_zero]
  have e3 : X.run c' = B.run t' := by rw [← N47_3Fin.run_part_one X c c', l8, N47_3Fin.run_part_one]
  set σ := max c T
  set m := (τ + c') / 2
  have hσm : σ < m := max_lt (by simp only [m]; linarith) (by simp only [m]; linarith [hτ.1])
  have hmc : m < c' := by simp only [m]; linarith
  have hσ0 : 0 ≤ σ := l1.trans (le_max_left _ _)
  obtain ⟨α, α', a1, a2, a3, a4, a5⟩ := sub_arc hC.1 k3 l1 hcc.le l4 l5 l6.le ht'1 e1 e2 (le_max_left c T) hσm hmc.le
  have ha' : α' < t' := by
    refine lt_of_le_of_ne a3 fun h0 => ?_
    have h1 : B.run α' ∈ X.run '' Icc σ m := by rw [a5]; exact ⟨α', ⟨a2.le, le_rfl⟩, rfl⟩
    obtain ⟨s, hs, h2⟩ := h1
    have h3 := hC.1 ⟨hσ0.trans hs.1, hs.2.trans (hmc.le.trans l4)⟩ ⟨l1.trans hcc.le, l4⟩ (by rw [h2, h0, e3])
    linarith [hs.2]
  have hAE : afterEnd X (seedCurve p.q w z 0 h) = X.part T 1 := by
    unfold afterEnd
    have hTX : realPt x ∈ X.trace := ⟨T, Ioo_subset_Icc_self hT, hA.last⟩
    obtain ⟨m1, m2⟩ := first_at hTX (by rw [hXc.2.1]; exact OnePoint.coe_ne_infty _)
    rw [hA.finish, hC.1 ⟨m1.1, m1.2.le⟩ (Ioo_subset_Icc_self hT) (m2.trans hA.last.symm)]
  have sA : (X.part T 1).Simple := N4_5B.simple_part hC.1 hT.1.le hT.2 le_rfl
  obtain ⟨γ, γ', b1, b2, b3, b4, b5⟩ := sub_arc hC.1 sA hT.1.le hT.2.le le_rfl le_rfl zero_le_one le_rfl
    (by rw [← N15_1.trace_part X hT.1.le hT.2.le le_rfl]; rfl) (N47_3Fin.run_part_zero X T 1).symm (le_max_right c T) hσm (hmc.le.trans l4)
  rw [hAE]
  refine ⟨α, α', γ, γ', l5.trans a1, a2, a3.trans ht'1, b1, b2, b3, a4.symm.trans b4, a5.symm.trans b5, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 : B.run s ∉ N79_1Cov.discOut x' ρ := fun h2 =>
    not_le.2 ((hs.2.trans_lt ha').trans_le l7) (csInf_le (N6_1C.bdd_first B _) (mem_insert_of_mem _ ⟨⟨hs.1, hs.2.trans (a3.trans ht'1)⟩, h2⟩))
  obtain ⟨v, ⟨-, hv⟩, e⟩ := not_not.1 h1
  refine ⟨v, ?_, e⟩
  rw [mem_ball, dist_eq_norm]
  have h3 : v - (x:ℂ) = (v - ((x':ℝ):ℂ)) + (((x':ℝ) - x : ℝ) : ℂ) := by push_cast; ring
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

end IGBlueprint.Lib.N78_Mbg
