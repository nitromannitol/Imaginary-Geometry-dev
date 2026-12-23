import IGBlueprint.Lib.N34_5FinChDefs
import IGBlueprint.Lib.N34_5FinPinDk
import IGBlueprint.Lib.N34_5FinPrjGeo

/-!
# Node 34.5, step `WallStep`: the walls of the disk at a mark

`mark_lens`: the lens of a mark which is visited before the target exists. `Frame.mob`: the boundary values in the half-plane, through the
explicit map `Pin.mob` of the disk. `chart_lift`: the chart of a lens is the exponential of the lifted map, up to the two open half
lines. `wallStep`: the clocks of the two walls (`Pin.walls_of`) read on the two arcs of the circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_6Fin (exp_line)
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH ofReal_clH)
open IGBlueprint.Lib.N25_1Fin (norm_cis cis_add cis_neg cis_zero)

variable {k u₀ : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ}

/-- **The lens of a mark** which is visited before the target. -/
theorem mark_lens (hS : Sites q u) (G : Geo k q L R c) (h : c.through (q i) < c.through u) :
    (lns k (L i) (R i) (q i) u).atWalls k (wls (L i) (R i)) .right ∧
      u ∈ points ((lns k (L i) (R i) (q i) u).window (q i)) := by
  have hu := (G.prj_act hS i).1 h
  have h1 : ∃ l : Lens, l.atWalls k (wls (L i) (R i)) .right ∧ l.scaled ∧ u ∈ points (l.window (q i)) := by
    rcases le_or_gt k 2 with hk | hk
    · obtain ⟨⟨l, hl, hs⟩, h2⟩ := G.one hk i
      exact ⟨l, hl, hs, by rw [(h2 l hl).1]; exact hu⟩
    · obtain ⟨l, hl, hs, h2⟩ := (G.many hk i .right).2.1 _ ⟨u, hu, rfl⟩
      exact ⟨l, hl, hs, by rw [h2]; exact mem_connectedComponentIn hu⟩
  have hp : ∀ l : Lens, u ∈ points (l.window (q i)) ↔ u - q i ∈ l.physical := fun l => by
    rw [N34_5FinPrj.points_window]
    exact ⟨fun ⟨x, hx, he⟩ => by rw [← he]; simpa using hx, fun h => ⟨_, h, sub_add_cancel _ _⟩⟩
  obtain ⟨l, h2, h3, h4⟩ := h1
  have h5 := Classical.epsilon_spec (p := fun l : Lens => l.atWalls k (wls (L i) (R i)) .right ∧ l.scaled ∧ u - q i ∈ l.physical)
    ⟨l, h2, h3, (hp l).1 h4⟩
  exact ⟨h5.1, (hp _).2 h5.2.2⟩

theorem mem_cl_D {ω : ℂ} : ω ∈ closure D ↔ ‖ω‖ ≤ 1 := by
  rw [show closure D = closedBall 0 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff]

/-- **The boundary values in the half-plane.** -/
theorem Frame.mob {g : SphereMap} {f : ℂ → ℂ} {G : ℂ → Sph} {w v : ℝ} {T : SphereMap} (F : Frame g u f G w v T) :
    ∃ a ∈ H, cis v * a = cis w * star a ∧
      ∀ ω ∈ closure D, ω ≠ cis v → pt (Pin.mob v a ω) ∈ closure half ∧ T (pt (Pin.mob v a ω)) = pt ω ∧
        G ω = translate (-u) (g (pt (Pin.mob v a ω))) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, h0⟩ := F.strip.1.1.1.2.2.1.surjOn (mem_image_of_mem pt (show (0 : ℂ) ∈ D from mem_ball_self one_pos))
  obtain ⟨h1, h2⟩ := N34_5FinDsk.strip_mob F.strip ha h0
  have hcl : MapsTo (fun ω => pt (Pin.mob v a ω)) (closure D ∩ {ω | ω ≠ cis v}) (closure half) := fun ω hω => by
    refine N4_5.pt_mem_closure_half ?_
    rw [Pin.mob_im hω.2]
    have h3 : 0 ≤ 1 - ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω, mem_cl_D.1 hω.1]
    have := Pin.im_pos ha
    positivity
  have hD : ∀ ω ∈ D, T (pt (Pin.mob v a ω)) = pt ω := fun ω hω => by
    have h3 : ‖ω‖ < 1 := mem_ball_zero_iff.1 hω
    have h4 : ‖cis (-v) * ω‖ < 1 := by rwa [norm_mul, norm_cis, one_mul]
    have h5 : Pin.mob v a ω = N34_5FinDsk.bom a (cis (-v) * ω) := Pin.mob_bom.resolve_right fun h => by
      rw [← sub_eq_zero.1 h, norm_one] at h4; exact lt_irrefl _ h4
    rw [h5, h1 _ (N34_5FinDsk.im_bom ha h4), N34_5FinDsk.mob_bom ha h4, ← mul_assoc, ← cis_add, add_neg_cancel, cis_zero, one_mul]
  have hT : EqOn (fun ω => T (pt (Pin.mob v a ω))) pt (closure D ∩ {ω | ω ≠ cis v}) := by
    have hv : cis v ∉ D := fun h => by
      have := mem_ball_zero_iff.1 h
      rw [norm_cis] at this; exact lt_irrefl _ this
    refine EqOn.of_subset_closure (s := D) (fun ω hω => hD ω hω)
      (F.strip.1.1.2.comp (OnePoint.continuous_coe.comp_continuousOn (Pin.mob_cont.mono inter_subset_right)) hcl)
      OnePoint.continuous_coe.continuousOn (fun ω hω => ⟨subset_closure hω, fun h => hv (h ▸ hω)⟩) inter_subset_left
  refine ⟨a, ha, ?_, fun ω hω hne => ⟨hcl ⟨hω, hne⟩, hT ⟨hω, hne⟩, ?_⟩⟩
  · have h5 := N34_5FinDsk.den_ne (a := a) (z := 0) ha le_rfl
    have h6 : star a ≠ 0 := fun h => h5 (by rw [show (starRingEnd ℂ) a = star a from rfl, h, sub_zero])
    rw [h2]
    unfold N34_5FinDsk.mob
    rw [show (starRingEnd ℂ) a = star a from rfl]
    field_simp
    ring
  · obtain ⟨ω', -, h3, h4⟩ := F.bdry _ (hcl ⟨hω, hne⟩)
    rw [← h4, OnePoint.coe_injective (h3.symm.trans (hT ⟨hω, hne⟩))]

/-- The chart of a lens up to the two open half lines. -/
theorem chart_lift {l : Lens} (h : LiftOK l) (z : ℂ) {ζ : ℂ} (hζ : ζ ∈ closure H \ {0}) :
    l.chartAt z (pt ζ) = pt (Complex.exp (l.liftMap ζ) + z) := by
  show translate z (expPacked (l.chart (pt ζ))) = _
  rw [h.chart ζ hζ, N34_5FinPrj.expPacked_pk]
  rfl

/-- **The boundary values of the chart at a mark on the two arcs.** -/
theorem arcs {l : Lens} (h : LiftOK l) {z : ℂ} {f : ℂ → ℂ} {G : ℂ → Sph} {w v : ℝ} {T : SphereMap}
    (F : Frame (l.chartAt z) u f G w v T) : ∃ B : ℝ → ℝ, ContinuousOn B (Ioo v (v + 2 * π)) ∧ StrictMonoOn B (Ioo v (v + 2 * π)) ∧
      ∀ a ∈ Ioo v (v + 2 * π), (0 < B a ↔ w < a) ∧ (B a < 0 ↔ a < w) ∧
        (B a ≠ 0 → G (cis a) = pt (Complex.exp (l.liftMap (B a : ℝ)) + z - u)) := by
  obtain ⟨a, ha, he, h1⟩ := F.mob
  have hg : w - v ∈ Ioo 0 fullTurn := ⟨by linarith [F.gap.2], by unfold fullTurn; linarith [F.gap.1]⟩
  refine ⟨Pin.bdv v a, ?_, fun x hx y hy hxy => Pin.bdv_lt ha hx.1 hxy hy.2, fun x hx => ?_⟩
  · have hs : ∀ s ∈ Ioo v (v + 2 * π), Real.sin ((s - v) / 2) ≠ 0 := fun s hs => (Pin.sin_pos hs.1 hs.2).ne'
    unfold Pin.bdv
    exact continuousOn_const.sub (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) hs))
  · obtain ⟨h2, h3⟩ := Pin.bdv_sign ha he hg hx.1 hx.2
    refine ⟨h2, h3, fun h4 => ?_⟩
    have h5 := (h1 (cis x) (mem_cl_D.2 (norm_cis x).le) (Pin.ne_iff.1 (Pin.ne_of_arc hx.1 hx.2))).2.2
    rw [Pin.mob_cis hx.1 hx.2, chart_lift h z ⟨ofReal_clH _, by simpa using h4⟩] at h5
    rw [h5, sub_eq_add_neg]
    rfl

/-- The points of the two rays from a mark are on the past of the mark. -/
theorem ray_past {e e' : ℂ → PlaneRay} {S : Set ℂ} {T : ℂ → ℝ} (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S)
    (F : Full e e' S c T) {v : ℂ} (hv : v ∈ S) (t : ℝ) : pth e v t ∈ c.η '' Iic (T v) ∧ pth e' v t ∈ c.η '' Iic (T v) := by
  obtain ⟨d, hd⟩ := W.alt v hv
  rw [N32_3Fin.past_eq W (dense_dy.mono hD) F hv hd]
  exact (N32_3Fin.ray_closure W hv hd t).1

theorem srv_miss {t : ℝ} {p : ℂ} (h : p ∈ c.η '' Iic t) : p - u ∉ Srv (cen c u) t := fun h1 => by
  obtain ⟨s, hs, rfl⟩ := h
  exact connectedComponentIn_subset _ _ h1 ⟨s, hs, rfl⟩

/-- **The walls of the disk at a mark.** -/
theorem wallStep : WallStep := by
  intro k u q L R c e e' _ hS hG W F hL hR i hi f G w v T hF hf
  have hm := mem_range_self (f := q) i
  obtain ⟨m, hm'⟩ := hL i
  obtain ⟨n, hn⟩ := hR i
  have h1 := (mark_lens hS hG hi).1
  set l := lns k (L i) (R i) (q i) u
  rw [hm', hn, wls_eq (W.nL _ hm)] at h1
  obtain ⟨hok, τ, σ, hw⟩ := Pin.walls_of (W.nL _ hm) (W.nR _ hm) h1
  obtain ⟨B, hBc, hBm, hB⟩ := arcs hok hF
  have g1 := hF.gap.1
  have g2 := hF.gap.2
  refine ⟨hF.cont, hF.val, hF.gap, ⟨fun a => τ (B (a + 2 * π)), ?_, ?_, ?_⟩, ⟨fun a => σ (B a), ?_, ?_, ?_⟩, fun t => ?_⟩
  · refine hw.rc.comp (hBc.comp (by fun_prop) fun a ha => ⟨by linarith [ha.1], by linarith [ha.2]⟩) fun a ha => ?_
    exact (hB (a + 2 * π) ⟨by linarith [ha.1], by linarith [ha.2]⟩).1.2 (by linarith [ha.1])
  · intro a ha b hb hab
    have ma : a + 2 * π ∈ Ioo v (v + 2 * π) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have mb : b + 2 * π ∈ Ioo v (v + 2 * π) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    exact hw.rm ((hB _ ma).1.2 (by linarith [ha.1])) ((hB _ mb).1.2 (by linarith [hb.1])) (hBm ma mb (by linarith))
  · intro a ha
    have ma : a + 2 * π ∈ Ioo v (v + 2 * π) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h2 := (hB _ ma).1.2 (by linarith [ha.1])
    have h3 := (hB _ ma).2.2 h2.ne'
    have h4 : cis (a + 2 * π) = cis a := by simpa using N34_5FinDsk.cis_turn a 1
    rw [h4, hw.right _ h2, exp_line (W.nR _ hm)] at h3
    exact h3
  · exact hw.lc.comp (hBc.mono fun a ha => ⟨ha.1, by linarith [ha.2]⟩) fun a ha =>
      (hB a ⟨ha.1, by linarith [ha.2]⟩).2.1.2 ha.2
  · intro a ha b hb hab
    have ma : a ∈ Ioo v (v + 2 * π) := ⟨ha.1, by linarith [ha.2]⟩
    have mb : b ∈ Ioo v (v + 2 * π) := ⟨hb.1, by linarith [hb.2]⟩
    exact hw.la ((hB _ ma).2.1.2 ha.2) ((hB _ mb).2.1.2 hb.2) (hBm ma mb hab)
  · intro a ha
    have ma : a ∈ Ioo v (v + 2 * π) := ⟨ha.1, by linarith [ha.2]⟩
    have h2 := (hB _ ma).2.1.2 ha.2
    have h3 := (hB _ ma).2.2 h2.ne
    rw [hw.left _ h2, exp_line (W.nL _ hm)] at h3
    exact h3
  · rw [hf]
    exact ⟨srv_miss (ray_past W hS.dy F hm t).1, srv_miss (ray_past W hS.dy F hm t).2⟩

end IGBlueprint.Lib.N34_5Fin
