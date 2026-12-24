import IGBlueprint.Lib.N78_MvpTie
import IGBlueprint.Lib.N78_KmcLip
import IGBlueprint.Lib.N78_KmvCnd
import IGBlueprint.Lib.N29_7TerminalMean

/-!
# Node 78.1, `PathWideStep'`: one run whose means have limits

`Lims`: the means of the run have a limit at the closing time of each point off the path. Then `flowMean` is this limit (`env_of`) and it is harmonic
off the path (`harm_of`: the means are uniformly Lipschitz on small discs).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N18_1Fin (toClose closing_const eventually_lt_close)
open IGBlueprint.Lib.N4_5CompactMeanLimit (disjoint_hull)
open IGBlueprint.Lib.N4_5K (offTr)

variable {k : ℝ} {w : Word} {a : Stage}

/-- The means of the run have limits off the path. -/
def Lims (k : ℝ) (w : Word) (a : Stage) : Prop :=
  ∀ z ∈ offTr a.path, ∃ l : ℝ, Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 l)

theorem lim_flow (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hL : Lims k w a) {z : ℂ} (hz : z ∈ offTr a.path) :
    Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 (flowMean k w a.path z)) := by
  obtain ⟨l, h1⟩ := hL z hz
  rwa [flowMean_free hF h hl hz.1 h1]

theorem env_of (hF : Facts w a) (hR : Reg w a) (ho : w.ordered) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hL : Lims k w a) :
    N78_Mvp.Env k w a (flowMean k w a.path) :=
  ⟨hF, hR, ho, hl, fun z hz => ⟨toClose a z, close_neBot hF hl hz.1, le_rfl, lim_flow hF h hl hL hz⟩⟩

/-- **`flowMean` is harmonic off the path.** -/
theorem harm_of (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) (hL : Lims k w a) :
    Harmonic (H \ a.path.finiteTrace) (flowMean k w a.path) := by
  intro z hz
  have hz : z ∈ (offTr a.path : Set ℂ) := hz
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (offTr a.path).isOpen z hz
  set r : ℝ := δ / 8 with hr
  have hr0 : 0 < r := by positivity
  have hsub : ball z (2 * (4 * r)) ⊆ (offTr a.path : Set ℂ) := by rwa [show 2 * (4 * r) = δ by rw [hr]; ring]
  have hsub4 : ball z (4 * r) ⊆ (offTr a.path : Set ℂ) := (ball_subset_ball (by linarith)).trans hsub
  have hzb : z ∈ ball z (2 * (4 * r)) := mem_ball_self (by positivity)
  have hne : (toClose a z).NeBot := close_neBot hF hl hz.1
  have hcg : (toClose a z).IsCountablyGenerated := by unfold toClose; infer_instance
  obtain ⟨C, hC0, hLip⟩ := N78_Kmc.mean_lip k w
  have hoff : ∀ {s : ℝ≥0}, (s : ℝ≥0∞) < N4_5ClosingMean.closing a z → ball z (2 * (4 * r)) ⊆ QuantumZipper.H \ QuantumZipper.fwdHull (drv a) s :=
    fun hs x hx => ⟨N4_5K.offTr_sub _ (hsub hx), Set.disjoint_left.1 (disjoint_hull hF.gen (convex_ball z _).isPreconnected hsub hzb hs) hx⟩
  have hcl : ∀ y ∈ ball z (4 * r), toClose a y = toClose a z := fun y hy => by
    unfold toClose
    rw [closing_const hF.gen (convex_ball z (4 * r)).isPreconnected hsub4 hy (mem_ball_self (by positivity))]
  have hM : ∀ᶠ s in toClose a z, |N4_5W.stageMean k w a s z| ≤ |flowMean k w a.path z| + 1 :=
    ((lim_flow hF h hl hL hz).abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨s, hs⟩ := exists_seq_tendsto (toClose a z)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually ((eventually_lt_close (a := a) z).and hM))
  set M : ℝ := |flowMean k w a.path z| + 1 + C / (4 * r) * (4 * r) with hMd
  have hs' : Tendsto (fun n => s (n + N)) atTop (toClose a z) := hs.comp (tendsto_add_atTop_nat N)
  have hbd : ∀ n, ∀ y ∈ ball z (4 * r), |N4_5W.stageMean k w a (s (n + N)) y| ≤ M := fun n y hy => by
    obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left _ _)
    have h3 := hLip (cont_drv hF) (s (n + N)) (by positivity : 0 < 4 * r) (hoff h1) hy (mem_ball_self (by positivity))
    have h4 : ‖y - z‖ ≤ 4 * r := by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le
    have h5 : C / (4 * r) * ‖y - z‖ ≤ C / (4 * r) * (4 * r) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 := abs_sub_abs_le_abs_sub (N4_5W.stageMean k w a (s (n + N)) y) (N4_5W.stageMean k w a (s (n + N)) z)
    rw [hMd]; linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbd 0 z (mem_ball_self (by positivity)))
  obtain ⟨f, h1, h2⟩ := N29_7.Mean.harmonic_uniform_limit z hr0 (fun n => N4_5W.stageMean k w a (s (n + N))) (fun n => by
      have h3 := InteractingSLE.Sec7.SideHeight.harmonicOnNhd_couplingMean (κ := k) (cont_drv hF) (s (n + N)).coe_nonneg
        (N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () (s (n + N))).1
      exact fun x hx => h3 x (hoff (hN (n + N) (Nat.le_add_left _ _)).1 (ball_subset_ball (by linarith) hx)))
    (C := M ^ 2 * (volume (closedBall z (3 * r))).toReal) (fun n => by
      have hfin : volume (closedBall z (3 * r)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
      calc ∫⁻ x in closedBall z (3 * r), ENNReal.ofReal (N4_5W.stageMean k w a (s (n + N)) x ^ 2)
          ≤ ∫⁻ x in closedBall z (3 * r), ENNReal.ofReal (M ^ 2) := by
            refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbd n x (closedBall_subset_ball (by linarith) hx)) 2
        _ = _ := by rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hfin])
    ((ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun x hx => by
      have hx' := closedBall_subset_ball (show 3 * r < 4 * r by linarith) hx
      exact ⟨_, (hcl x hx' ▸ lim_flow hF h hl hL (hsub4 hx')).comp hs'⟩))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h2 z (mem_ball_self hr0))
  filter_upwards [ball_mem_nhds z hr0] with y hy
  have hy' : y ∈ ball z (4 * r) := ball_subset_ball (by linarith) hy
  exact tendsto_nhds_unique ((hcl y hy' ▸ lim_flow hF h hl hL (hsub4 hy')).comp hs') (h1.tendsto_at (ball_subset_closedBall hy))

end IGBlueprint.Lib.N78_Mvc
