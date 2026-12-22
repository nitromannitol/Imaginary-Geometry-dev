import IGBlueprint.Lib.N18_1FinMlt
import IGBlueprint.Lib.N18_1FinCouCore
import IGBlueprint.Lib.N9_4FinCnjD

/-!
# Node 18.1: the change of the mean under reversal

A critical path and its reversal are approximated by the same big chords, read in the two directions
(`Evt.flip_scene`). The two pocket charts at a point differ by the inversion, so their arguments differ by an explicit
angle. On the left the angle of the point in the pocket chart tends to zero. In the limit this gives the
change of the mean (`flip_left`, `flip_right`), and `meanFlip : MeanFlip K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_1F (J)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open QuantumZipper (H fwdHull fwdMap logDerivFwd)

variable {K : ℝ} {a a' : Stage} {z : ℂ}

section Metric

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- Reversal is continuous in the Fréchet distance. -/
theorem fd_flip {c : Curve} {y : ℕ → Curve} (h : Tendsto (fun n => (y n).fd c) atTop (𝓝 0)) :
    Tendsto (fun n => (changeEnds (y n)).fd (changeEnds c)) atTop (𝓝 0) := by
  have h1 : Tendsto y atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.2 h
  exact tendsto_iff_dist_tendsto_zero.1 ((N9_4Fin.continuous_ends.tendsto c).comp h1)

end Metric

theorem offTr_flip {c : Curve} (hz : z ∈ offTr c) : J z ∈ offTr (changeEnds c) := by
  refine ⟨N7_1F.J_mem hz.1, fun h => hz.2 ?_⟩
  have h' : pt (J z) ∈ (changeEnds c).trace := h
  have hz0 := N9_5Fin.ne_zero hz.1
  rw [N6_6Pocket.trace_changeEnds, show pt (J z) = exchange (pt z) from (N6_3.exchange_pt hz0).symm] at h'
  obtain ⟨x, hx, he⟩ := h'
  have hi : x = pt z := by
    have := congrArg exchange he
    rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
  show pt z ∈ c.trace
  rwa [← hi]

/-- **The two scenes of a point and its image under the inversion.** -/
theorem Evt.flip_scene (hE : Evt K a) (hE' : Evt K a') (hc : a'.path = changeEnds a.path) (hS : SwallowAll)
    (hz : z ∈ offTr a.path) : ∃ b p ζ b' q,
      Setup K a z (closing a z).toReal b p ζ (sideOf a.path z) ∧
      Setup K a' (J z) (closing a' (J z)).toReal b' q (fun n => J (ζ n)) (sideOf a.path z).opp ∧
      ∀ n, (q n).arg (J (ζ n)) = 2 * π - 2 * z.arg + (p n).arg (ζ n) - 2 * (J (ζ n)).arg := by
  obtain ⟨g, hg, hd⟩ := exists_approx hE.good
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev_side hE.good hg hd hz)
  have hM := fun n => (bigFlip _ (hg (n + N))).1
  choose g' hg' hp' using fun n => (bigFlip _ (hg (n + N))).2
  have hside : ∀ n, sideOf (gPath (g (n + N))) z = sideOf a.path z := fun n => by
    unfold sideOf; rw [(hN (n + N) (Nat.le_add_left _ _)).2]
  choose ζ hζ hco using fun n => exists_coord (hM n) hz.1 (hN (n + N) (Nat.le_add_left _ _)).1
  choose q hq using fun n => (fine_middle (hM n)).mate (sideOf a.path z)
  simp only [hside] at hco
  have hsp := fun n => N15_5Fin.spec_side (hq n).fst
  have hd1 : Tendsto (fun n => (gPath (g (n + N))).fd a.path) atTop (𝓝 0) := hd.comp (tendsto_add_atTop_nat N)
  obtain ⟨b, hb⟩ := hE.setup hS hz (g := fun n => g (n + N)) (fun n => hg _) hd1 (fun n => (hq n).fst.1) hsp hζ hco
  have hz' : J z ∈ offTr a'.path := hc ▸ offTr_flip hz
  have hJJ := fun n => N7_1F.J_J (N9_5Fin.ne_zero (hζ n))
  obtain ⟨b', hb'⟩ := hE'.setup hS hz' (g := g') hg' (by simpa only [hp', hc] using fd_flip hd1)
    (p := q) (ζ := fun n => J (ζ n)) (s := (sideOf a.path z).opp)
    (fun n => by rw [hp']; exact (hq n).snd.1) (fun n => by rw [(hq n).side, hsp]) (fun n => N7_1F.J_mem (hζ n))
    (fun n => by rw [N9_5Fin.coord_flip (hq n) (N7_1F.J_mem (hζ n)), hJJ, hco])
  refine ⟨b, _, ζ, b', q, hb, hb', fun n => ?_⟩
  rw [N9_5Fin.arg_flip (hq n) (N7_1F.J_mem (hζ n))]
  unfold N9_5Fin.turnArg
  rw [hJJ, hco]

/-- The limit of the means, from a uniform estimate before the closing time. -/
theorem Evt.lim_near (hE : Evt K a) (hS : SwallowAll) (hz : z ∈ offTr a.path) {m v C q : ℝ}
    (hm : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s z) (toClose a z) (𝓝 m))
    (hq : q < (closing a z).toReal)
    (h : ∀ t, q ≤ t → t < (closing a z).toReal → |N4_5W.stageMean K (cw K) a t.toNNReal z - v| ≤ C) :
    |m - v| ≤ C := by
  have := toClose_neBot hE.fine hz
  refine le_of_tendsto (hm.sub_const v).abs ((hE.late hS hz hq).mono fun s hs => ?_)
  have := h s hs.1 hs.2
  rwa [Real.toNNReal_coe] at this

/-- The size of the errors. -/
def err (K : ℝ) : ℝ := cst K + |chi K| + 2 * |chi K| + 3

theorem err_pos (K : ℝ) : 0 < err K := by
  have := mul_nonneg (lam_nonneg K) (by positivity : (0 : ℝ) ≤ 2 + 2 * |crit K|)
  unfold err cst; positivity

theorem err_bound {m σ L A ε : ℝ} (h1 : |m - (σ - chi K * L)| ≤ (cst K + |chi K|) * ε) (h2 : |A + L| ≤ 2 * ε)
    (hε : 0 < ε) : |chi K * A - (m - σ)| < err K * ε := by
  have e : chi K * A - (m - σ) = chi K * (A + L) - (m - (σ - chi K * L)) := by ring
  rw [e]
  have h3 : |chi K * (A + L)| ≤ |chi K| * (2 * ε) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  refine (abs_sub _ _).trans_lt ((add_le_add h3 h1).trans_lt ?_)
  unfold err; nlinarith

namespace Setup

variable {T : ℝ} {b : ℕ → Stage} {p : ℕ → Pocket} {ζ : ℕ → ℂ}

/-- **The arguments of the pocket charts on the left.** -/
theorem arg_left (S : Setup K a z (closing a z).toReal b p ζ .left) (hE : Evt K a) (hS : SwallowAll) (hM : MarkNear)
    (hz : z ∈ offTr a.path) {m : ℝ}
    (hm : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s z) (toClose a z) (𝓝 m)) :
    Tendsto (fun n => chi K * (p n).arg (ζ n)) atTop (𝓝 (m + lam K)) ∧
      Tendsto (fun n => (ζ n).arg) atTop (𝓝 0) := by
  have key : ∀ ε > 0, ∀ᶠ n in atTop, |chi K * (p n).arg (ζ n) - (m + lam K)| < ε ∧ |(ζ n).arg| < ε := by
    intro ε hε
    have hδ : 0 < ε / err K := div_pos hε (err_pos K)
    have hδe : err K * (ε / err K) = ε := mul_div_cancel₀ _ (err_pos K).ne'
    obtain ⟨q, -, hq, r₀, hr, h1, h2⟩ := S.near_left arcLeft hM hδ
    have h3 := hE.lim_near hS hz hm hq fun t ht htT => h1 t ht htT z (by rwa [dist_self])
    filter_upwards [h2] with n ⟨h4, h5⟩
    have h6 := err_bound h3 h4 hδ
    rw [hδe, sub_neg_eq_add] at h6
    refine ⟨h6, ?_⟩
    rw [abs_of_pos (arg_mem (S.mem n)).1]
    refine h5.trans_lt ?_
    calc 2 * (ε / err K) < err K * (ε / err K) := by
          have := mul_nonneg (lam_nonneg K) (by positivity : (0 : ℝ) ≤ 2 + 2 * |crit K|)
          refine mul_lt_mul_of_pos_right ?_ hδ
          unfold err cst
          linarith [abs_nonneg (chi K)]
      _ = ε := hδe
  constructor
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n hn => by rw [Real.dist_eq]; exact hn.1
  · exact Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n hn => by
      rw [Real.dist_eq, sub_zero]; exact hn.2

/-- **The arguments of the pocket charts on the right.** -/
theorem arg_right (S : Setup K a z (closing a z).toReal b p ζ .right) (hE : Evt K a) (hS : SwallowAll)
    (hz : z ∈ offTr a.path) {m : ℝ}
    (hm : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s z) (toClose a z) (𝓝 m)) :
    Tendsto (fun n => chi K * (p n).arg (ζ n)) atTop (𝓝 (m - lam K)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : 0 < ε / err K := div_pos hε (err_pos K)
  have hδe : err K * (ε / err K) = ε := mul_div_cancel₀ _ (err_pos K).ne'
  obtain ⟨q, -, hq, r₀, hr, h1, h2⟩ := S.near_right arcRight hδ
  have h3 := hE.lim_near hS hz hm hq fun t ht htT => h1 t ht htT z (by rwa [dist_self])
  filter_upwards [h2] with n h4
  have h6 := err_bound h3 h4 hδ
  rw [hδe] at h6
  rw [Real.dist_eq]; exact h6

end Setup

open Classical in
/-- **The change of the mean**, for one path and its reversal. -/
theorem Evt.flip_mean (hK : 0 < K) (hE : Evt K a) (hE' : Evt K a') (hc : a'.path = changeEnds a.path)
    (hS : SwallowAll) (hM : MarkNear) (hz : z ∈ offTr a.path) {m m' : ℝ}
    (hm : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s z) (toClose a z) (𝓝 m))
    (hm' : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a' s (J z)) (toClose a' (J z)) (𝓝 m')) :
    m - 2 * N9_5Fin.lift K z - m' = if onLeft a.path (fromH z) then -2 * lp K else 2 * lp K := by
  have hz' : J z ∈ offTr a'.path := hc ▸ offTr_flip hz
  obtain ⟨b, p, ζ, b', q, S, S', he⟩ := hE.flip_scene hE' hc hS hz
  have hl := N9_5Fin.lam_eq hK
  unfold N9_5Fin.lift
  by_cases h : onLeft a.path (fromH z)
  · have hs : sideOf a.path z = .left := ite_eq_left h
    rw [hs] at S S'
    obtain ⟨h1, h2⟩ := S.arg_left hE hS hM hz hm
    have h3 := S'.arg_right hE' hS hz' hm'
    have h4 : Tendsto (fun n => chi K * (q n).arg (J (ζ n))) atTop
        (𝓝 (m + lam K + chi K * (2 * 0 - 2 * z.arg))) := by
      refine (h1.add (((h2.const_mul 2).sub_const (2 * z.arg)).const_mul (chi K))).congr fun n => ?_
      rw [he n, N9_5Fin.arg_J (S.mem n)]; ring
    have h5 := tendsto_nhds_unique h3 h4
    rw [ite_eq_left h]
    linarith
  · have hs : sideOf a.path z = .right := ite_eq_right h
    rw [hs] at S S'
    have h1 := S.arg_right hE hS hz hm
    obtain ⟨h3, h2⟩ := Setup.arg_left S' hE' hS hM hz' hm'
    have h4 : Tendsto (fun n => chi K * (q n).arg (J (ζ n))) atTop
        (𝓝 (m - lam K + chi K * (2 * π - 2 * z.arg - 2 * 0))) := by
      refine (h1.add (((h2.const_mul 2).const_sub (2 * π - 2 * z.arg)).const_mul (chi K))).congr fun n => ?_
      rw [he n]; ring
    have h5 := tendsto_nhds_unique h3 h4
    rw [ite_eq_right h]
    linarith

/-- **The change of the mean under reversal.** -/
theorem meanFlip (hS : SwallowAll) (hM : MarkNear) {K : ℝ} (hK : narrow K) : MeanFlip K := by
  intro M h
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨G, hGm, -, hmap, hp⟩ := exists_line_reader hK0 (ordered_cw K) (sum_neg K hK) (sum_neg' K hK)
  have h1 : ∀ᵐ c ∂chordal K (cw K), ∃ a, Evt K a ∧ a.path = c ∧ ∀ z ∈ offTr a.path,
      Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s z) (toClose a z) (𝓝 (M a.path z)) := by
    filter_upwards [hp, ae_of_ae_map hGm.aemeasurable (hmap.symm ▸ (ae_evt hK).and h)] with c h2 h3
    exact ⟨G c, h3.1, h2, h3.2⟩
  have h2 := ae_of_ae_map N17_2Rev.measurable_changeEnds.aemeasurable ((crit_flip hK).symm ▸ h1)
  filter_upwards [h1, h2] with c ⟨a, hE, ha, hm⟩ ⟨a', hE', ha', hm'⟩ z hz
  subst ha
  have hz' : J z ∈ offTr a'.path := ha' ▸ offTr_flip hz
  have := hE.flip_mean hK0 hE' ha' hS hM hz (hm z hz) (hm' _ hz')
  rwa [ha'] at this

end IGBlueprint.Lib.N18_1Fin
