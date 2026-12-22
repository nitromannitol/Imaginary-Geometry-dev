import IGBlueprint.Lib.N28_2Visit

/-! 28.2, prescribed: visibility at every point of a ray gives every return
with a helper started from the prescribed list. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_5

theorem prescribed {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4)
    (hr : Sites p.q R) (hs : ShortHelpers p.q) (h : AllVisits p R) : representsReturns p := by
  intro b hfits P θ hP hlaw hS z hz B hB
  -- the countably many configurations
  let cd : (ℚ × ℚ × ℚ) → ℂ := fun d => (d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I
  let DW : (ℚ × ℚ × ℚ) → Window := fun d => win (ball (cd d) (d.2.2 : ℝ))
  let BW : (ℚ × ℚ × ℚ) → ℝ → Window := fun c n => win (ball (cd c) (n * (c.2.2 : ℝ)))
  let sh : (ℚ × ℚ × ℚ) → ℤ → Sheet := fun c j' => ⟨0, turnLog (cd c) 0 (5 * (c.2.2 : ℝ)) j'⟩
  let Adm : (ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ) → Prop := fun d c =>
    0 < (d.2.2 : ℝ) ∧ 0 < (c.2.2 : ℝ) ∧
      closure (ball (cd d) (d.2.2 : ℝ)) ⊆ ball (cd c) (3 * (c.2.2 : ℝ)) ∧
      closedBall (cd c) (5 * (c.2.2 : ℝ)) ⊆ points b.U ∧
      (0 : ℂ) ∉ closedBall (cd c) (5 * (c.2.2 : ℝ))
  have hcomp : ∀ (w : ℂ) (r : ℝ), IsCompact (closure (ball w r)) := fun w r =>
    (isCompact_closedBall w r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hpts : ∀ (w : ℂ) (r : ℝ), points (win (ball w r)) = ball w r := fun _ _ =>
    isOpen_ball.interior_eq
  have hall : ∀ᵐ x ∂P, ∀ i : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) × ℤ × ℤ, Adm i.1 i.2.1 →
      ∀ s, Ray.live (around b.U 0) x.2 s →
        N27_5.Visible R (restrictField (DW i.1) ((sh i.2.1 i.2.2.2).field (BW i.2.1 5) p x.1))
          (Passage.fromRay b.U 0 x.2 p θ i.2.2.1) s →
        (sh i.2.1 i.2.2.2).marked b.U x.2 s i.2.2.1 →
        Ray.atPoint b.U 0 x.2 s ∈ points (DW i.1) →
        helperAt x.1 x.2 p θ s i.2.2.1 z B := by
    rw [ae_all_iff]
    rintro ⟨d, c, j, j'⟩
    by_cases ha : Adm d c
    swap
    · exact ae_of_all _ fun _ h => (ha h).elim
    obtain ⟨hdr, hε, hDc, hcU, h0⟩ := ha
    have hin : ∀ m n : ℝ, m < n → insideCompactly (BW c m) (BW c n) := by
      intro m n hmn
      refine ⟨?_, ?_⟩
      · rw [show points (BW c m) = _ from hpts _ _]
        exact hcomp _ _
      · rw [show points (BW c m) = _ from hpts _ _, show points (BW c n) = _ from hpts _ _]
        exact closure_ball_subset_closedBall.trans
          (closedBall_subset_ball (mul_lt_mul_of_pos_right hmn hε))
    have hdisk : ∀ m : ℝ, 0 < m → Disk (BW c m) := fun m hm =>
      ⟨cd c, m * (c.2.2 : ℝ), mul_pos hm hε, hpts _ _⟩
    have hDE : insideCompactly (DW d) (BW c 3) := by
      refine ⟨?_, ?_⟩
      · rw [show points (DW d) = _ from hpts _ _]
        exact hcomp _ _
      · rw [show points (DW d) = _ from hpts _ _, show points (BW c 3) = _ from hpts _ _]
        exact hDc
    have hWU : insideCompactly (BW c 5) b.U := by
      refine ⟨?_, ?_⟩
      · rw [show points (BW c 5) = _ from hpts _ _]
        exact hcomp _ _
      · rw [show points (BW c 5) = _ from hpts _ _]
        exact closure_ball_subset_closedBall.trans hcU
    have h1 := visit_helper hp hk hr hs hfits P θ hP hlaw hS z hz B hB
      (DW d) (BW c 3) (BW c 4) (BW c 5) ⟨cd d, _, hdr, hpts _ _⟩ (hdisk 3 (by norm_num))
      (hdisk 4 (by norm_num)) (hdisk 5 (by norm_num)) hDE (hin 3 4 (by norm_num))
      (hin 4 5 (by norm_num)) hWU (sh c j') rfl (turnLog_over h0 j') j
    exact h1.mono fun x hx _ => hx
  have hseen := h b P θ Prod.fst Prod.snd hfits hP ⟨measurable_fst.aemeasurable, hlaw⟩ hS
  filter_upwards [hall, hseen] with x hx hsx
  intro s hlive j
  set x0 : ℂ := Ray.atPoint b.U 0 x.2 s with hx0
  -- the point of the visit is in the domain and off the centre
  obtain ⟨D1, l1, -, hD1U, hD1x, -, hz1, hover1, -, -⟩ := hsx s hlive j 1 one_pos
  have hx0U : x0 ∈ points b.U := hD1U.2 (subset_closure hD1x)
  have hx00 : x0 ≠ 0 := by
    intro e
    have h1 := hover1.2 x0 hD1x
    rw [hz1, sub_zero, e] at h1
    exact Complex.exp_ne_zero _ h1
  obtain ⟨δ, hδ, hδsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (b.U.isOpen.mem_nhds hx0U) (isOpen_compl_singleton.mem_nhds hx00))
  obtain ⟨ε, hε0, hεδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 8 by positivity)
  obtain ⟨cx, hcx1, hcx2⟩ := exists_rat_btwn (show x0.re - (ε : ℝ) / 3 < x0.re + ε / 3 by
    linarith)
  obtain ⟨cy, hcy1, hcy2⟩ := exists_rat_btwn (show x0.im - (ε : ℝ) / 3 < x0.im + ε / 3 by
    linarith)
  set c : ℚ × ℚ × ℚ := (cx, cy, ε) with hc
  have hcx0 : dist (cd c) x0 < ε := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : (cd c - x0).re = cx - x0.re := by simp [cd, hc]
    have h2 : (cd c - x0).im = cy - x0.im := by simp [cd, hc]
    have h3 : |(cx : ℝ) - x0.re| < ε / 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h4 : |(cy : ℝ) - x0.im| < ε / 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [h1, h2]
    linarith
  -- the seen disk, its sheet and its branch
  obtain ⟨D, l, ⟨qx, qy, qr, hqr, hDp⟩, hDU, hDx, hDε, hlz, hlo, hlm, hvis⟩ :=
    hsx s hlive j (ε : ℝ) hε0
  set d : ℚ × ℚ × ℚ := (qx, qy, qr) with hd
  have hDeq : D = DW d := TopologicalSpace.Opens.ext (hDp.trans (hpts _ _).symm)
  have hDcl : closure (points D) ⊆ closedBall x0 ε :=
    (closure_mono hDε).trans closure_ball_subset_closedBall
  have hbig : closedBall (cd c) (5 * (ε : ℝ)) ⊆ closedBall x0 δ := by
    refine closedBall_subset_closedBall' ?_
    linarith
  have hadm : Adm d c := by
    refine ⟨show (0 : ℝ) < (qr : ℝ) by exact_mod_cast hqr, hε0, ?_,
      fun w hw => (hδsub (hbig hw)).1, fun hw => (hδsub (hbig hw)).2 rfl⟩
    have h1 : points D = ball (cd d) (d.2.2 : ℝ) := hDp
    rw [← h1]
    refine hDcl.trans (closedBall_subset_ball' ?_)
    rw [dist_comm]
    change (ε : ℝ) + dist (cd c) x0 < 3 * (ε : ℝ)
    linarith
  have hx0W : x0 ∈ ball (cd c) (5 * (ε : ℝ)) := by
    rw [mem_ball, dist_comm]
    linarith
  have hexp0 : Complex.exp (l.log x0) + 0 = x0 := by
    rw [add_zero, hlo.2 x0 hDx, hlz, sub_zero]
  obtain ⟨j', hj'⟩ := turnLog_branch (c := cd c) (z := (0 : ℂ)) (r := 5 * (ε : ℝ))
    hadm.2.2.2.2 hx0W hexp0
  have hsho : (sh c j').«over» (BW c 5) := turnLog_over hadm.2.2.2.2 j'
  have hDW : D ≤ BW c 5 := by
    intro w hw
    show w ∈ points (BW c 5)
    rw [show points (BW c 5) = _ from hpts _ _]
    have h1 : w ∈ closedBall x0 (ε : ℝ) := hDcl (subset_closure hw)
    rw [mem_closedBall] at h1
    rw [mem_ball]
    have h2 := dist_triangle w x0 (cd c)
    rw [dist_comm x0] at h2
    linarith
  have hshD : (sh c j').«over» D := over_mono hsho hDW
  have heq : EqOn l.log (sh c j').log (points D) := by
    intro w hw
    have hconv : Convex ℝ (points D) := by rw [hDp]; exact convex_ball _ _
    let γ : ℝ → ℂ := fun t => AffineMap.lineMap x0 w t
    have hγc : Continuous γ := AffineMap.lineMap_continuous
    have hγ : MapsTo γ (Icc (0 : ℝ) 1) (points D) := fun t ht =>
      hconv.lineMap_mem hDx hw ht
    have h0 : γ 0 = x0 := AffineMap.lineMap_apply_zero _ _
    have h1 : γ 1 = w := AffineMap.lineMap_apply_one _ _
    have h2 := lift_eqOn (f := fun t => l.log (γ t)) (g := fun t => (sh c j').log (γ t))
      isPreconnected_Icc (hlo.1.continuousOn.comp hγc.continuousOn hγ)
      (hshD.1.continuousOn.comp hγc.continuousOn hγ)
      (fun t ht => by
        rw [hlo.2 _ (hγ ht), hshD.2 _ (hγ ht), hlz])
      (left_mem_Icc.2 zero_le_one)
      (by
        change l.log (γ 0) = (sh c j').log (γ 0)
        rw [h0]
        exact hj'.symm)
      (right_mem_Icc.2 zero_le_one)
    simpa only [h1] using h2
  have hvis' : N27_5.Visible R (restrictField D ((sh c j').field (BW c 5) p x.1))
      (Passage.fromRay b.U 0 x.2 p θ j) s := by
    have hWU : BW c 5 ≤ b.U := by
      intro w hw
      change w ∈ points (BW c 5) at hw
      rw [show points (BW c 5) = _ from hpts _ _] at hw
      exact hadm.2.2.2.1 (ball_subset_closedBall hw)
    rw [read_restrict (sh c j') p hsho hWU hDW x.1,
      ← sheet_field_congr p x.1 hlo hshD heq]
    exact hvis
  have hmark : (sh c j').marked b.U x.2 s j := by
    have h1 := hlm
    unfold Sheet.marked at h1
    rw [hlz] at h1
    unfold Sheet.marked
    change (sh c j').log x0 = deck j (Ray.logPath (around b.U 0) x.2 s)
    change l.log x0 = deck j (Ray.logPath (around b.U 0) x.2 s) at h1
    rw [← h1]
    exact hj'
  subst hDeq
  exact hx (d, c, j, j') hadm s hlive hvis' hmark hDx

end IGBlueprint.Lib.N28_2
