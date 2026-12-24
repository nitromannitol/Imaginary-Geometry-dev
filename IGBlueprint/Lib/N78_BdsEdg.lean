import IGBlueprint.Lib.N78_BdsPts
import IGBlueprint.Lib.N78_BdsMon
import IGBlueprint.Lib.N78_DecEdg

/-!
# 78.1, `boundary_steps`: the boundary of the region as a function of the angle

`up e m z`: the disk chart at `exp (i z)`, for `z` in the upper half plane; its values at the real axis are `edge`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3 N78_Dec
open QuantumZipper (H)

variable {e : Exp} {m : Curve × Curve}

/-- The chart at `exp (i z)`. -/
def up (e : Exp) (m : Curve × Curve) (z : ℂ) : Sph := (Datum.bare e m).diskChart (pt (Complex.exp (Complex.I * z)))

/-- The region of the two lines. -/
def Rg (m : Curve × Curve) : Region := connectedComponentIn (m.1.trace ∪ m.2.trace)ᶜ (pt 0)

theorem norm_up (z : ℂ) : ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]; simp

theorem up_real (y : ℝ) : up e m y = Datum.edge e m y := by
  unfold up Datum.edge cis; rw [mul_comm]

theorem cont_up (h : Fine e m) : ContinuousOn (up e m) {z | 0 ≤ z.im} := by
  refine (disk_spec h).ext.2.comp (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun z => Complex.exp (Complex.I * z))).continuousOn
    fun z hz => pt_mem_cl.2 ?_
  rw [norm_up]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 hz)

theorem cont_edge (h : Fine e m) : Continuous (Datum.edge e m) := by
  have h1 : Continuous fun y : ℝ => up e m y := (cont_up h).comp_continuous Complex.continuous_ofReal fun y => by simp
  simpa only [up_real] using h1

theorem tendsto_up (h : Fine e m) (s : ℝ) : Tendsto (up e m) (𝓝[H] (s : ℂ)) (𝓝 (Datum.edge e m s)) := by
  rw [← up_real]
  exact ((cont_up h) s (by simp)).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => show 0 ≤ z.im from hz.le)

theorem up_mem (h : Fine e m) {z : ℂ} (hz : z ∈ H) : up e m z ∈ Rg m := by
  refine (disk_spec h).ext.1.2.2.1.mapsTo (pt_mem_disc.2 ?_)
  rw [norm_up]; exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hz)

theorem isOpen_Rg (m : Curve × Curve) : IsOpen (Rg m) :=
  ((N77_4Cht.trace_compact m.1).union (N77_4Cht.trace_compact m.2)).isClosed.isOpen_compl.connectedComponentIn

theorem Rg_off (m : Curve × Curve) : Disjoint (Rg m) (m.1.trace ∪ m.2.trace) :=
  Set.disjoint_left.2 fun _ hz => connectedComponentIn_subset _ _ hz

theorem pole_off (h : Fine e m) : pole ∉ Rg m := fun hp => Set.disjoint_left.1 (Rg_off m) hp h.pole_mem

theorem up_ne (h : Fine e m) {z : ℂ} (hz : z ∈ H) : up e m z ≠ pole := fun he => pole_off h (he ▸ up_mem h hz)

/-- The boundary values are not in the region. -/
theorem edge_off (h : Fine e m) (y : ℝ) : Datum.edge e m y ∉ Rg m :=
  circle_reg h (disk_spec h) (norm_cis y)

/-- The boundary lies on the two lines. -/
theorem edge_mem (h : Fine e m) (y : ℝ) : Datum.edge e m y ∈ m.1.trace ∪ m.2.trace := by
  have h1 : Datum.edge e m y ∈ closure (Rg m) := by
    have : NeBot (𝓝[H] (y : ℂ)) := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      show (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]; simp
    exact mem_closure_of_tendsto (tendsto_up h y) (by filter_upwards [self_mem_nhdsWithin] with z hz using up_mem h hz)
  by_contra h2
  have hF := ((N77_4Cht.trace_compact m.1).union (N77_4Cht.trace_compact m.2)).isClosed
  have h3 : IsOpen (connectedComponentIn (m.1.trace ∪ m.2.trace)ᶜ (Datum.edge e m y)) := hF.isOpen_compl.connectedComponentIn
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 _ h3 (mem_connectedComponentIn h2)
  have h4 : Rg m = connectedComponentIn (m.1.trace ∪ m.2.trace)ᶜ (Datum.edge e m y) :=
    (connectedComponentIn_eq hz2).trans (connectedComponentIn_eq hz1).symm
  exact edge_off h y (h4 ▸ mem_connectedComponentIn h2)

/-- The chart is holomorphic and univalent on small half disks. -/
theorem up_holo (h : Fine e m) (x : ℝ) : DifferentiableOn ℂ (fun z => value (up e m z)) (H ∩ ball (x : ℂ) 1) ∧
    InjOn (up e m) (H ∩ ball (x : ℂ) 1) := by
  obtain ⟨g1, g2⟩ := holo (disk_spec h).ext (pole_off h)
  have hm : ∀ z ∈ H ∩ ball (x : ℂ) 1, Complex.exp (Complex.I * z) ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_up]; exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hz.1)
  refine ⟨g1.comp (by fun_prop : Differentiable ℂ fun z => Complex.exp (Complex.I * z)).differentiableOn hm, fun z hz w hw hzw => ?_⟩
  have h1 := g2 (hm z hz) (hm w hw) (congrArg value hzw)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : z = w + n * (2 * Real.pi) := by
    have : Complex.I * z = Complex.I * (w + n * (2 * Real.pi)) := by rw [hn]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero this
  have h3 : ‖z - w‖ < 2 := by
    have h4 := dist_triangle_right z w (x : ℂ)
    rw [dist_eq_norm] at h4
    linarith [mem_ball.1 hz.2, mem_ball.1 hw.2]
  have h5 : z - w = ((n * (2 * Real.pi) : ℝ) : ℂ) := by rw [h2]; push_cast; ring
  rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h3
  have h6 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
  have h7 : n = 0 := by rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h6
  rw [h2, h7]; simp

/-- **No arc of angles is mapped to one point.** -/
theorem edge_not_const (h : Fine e m) {x r : ℝ} (hr : 0 < r) {w : Sph} (hw : w ≠ pole) (hc : ∀ s ∈ Ioo (x - r) (x + r), Datum.edge e m s = w) : False := by
  obtain ⟨g1, g2⟩ := up_holo h x
  have hsub : H ∩ ball (x : ℂ) (min r 1) ⊆ H ∩ ball (x : ℂ) 1 := inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  refine no_const (lt_min hr one_pos) (g1.mono hsub) (fun a ha b hb hab => g2 (hsub ha) (hsub hb) ?_) (w := value w) fun s hs => ?_
  · rw [← pt_value (up_ne h ha.1), ← pt_value (up_ne h hb.1)]; exact congrArg pt hab
  · have h1 := tendsto_up h s
    rw [hc s ⟨by linarith [hs.1, min_le_left r 1], by linarith [hs.2, min_le_left r 1]⟩] at h1
    exact (value_cont hw).tendsto.comp h1

end IGBlueprint.Lib.N78_Bds
