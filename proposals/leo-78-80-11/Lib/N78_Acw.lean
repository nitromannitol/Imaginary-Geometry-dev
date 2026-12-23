import IGBlueprint.Lib.N78_1FinOnc
import IGBlueprint.Lib.N78_1FinMac
import IGBlueprint.Lib.N78_StubHull
import IGBlueprint.Lib.N78_MemberCut
import IGBlueprint.Lib.N77_5RayMeas

/-!
# 78.1, `access_once`

The second path visits its access point first at the access time, at all levels `u - k`. `cut_of_stub` gives a cut at such a level once there is a good
outer observation whose region contains the filled stub: both of its lines go once round the circle of radius `R` and then to infinity (`ringLine`), so
that the region is the disk of radius `R`. The mark of this cut is visited once (`onceStep`), at the access time (`N78_MacFin.access_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Acw

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_CrossPath (startPt)
open IGBlueprint.Lib.N78_SexFin (CutOf PairOf)

/-- The inverted line: once round the circle of radius `1/R`, and on to 0. -/
def loop (R t : ℝ) : ℂ := ((min 1 (2 - 2 * t) / R : ℝ) : ℂ) * cis (4 * π * t)

theorem continuous_loop (R : ℝ) : Continuous (loop R) :=
  (Complex.continuous_ofReal.comp ((continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id))).div_const R)).mul
    (N78_Member.continuous_cis.comp (continuous_const.mul continuous_id))

/-- Once round the circle of radius `R` and then to infinity. -/
def ringLine (R : ℝ) : Curve := Curve.ofFun fun t => invert (pt (loop R t))

theorem continuous_ring (R : ℝ) : Continuous fun t => invert (pt (loop R t)) :=
  SphereTopology.continuous_invert.comp (OnePoint.continuous_coe.comp (continuous_loop R))

theorem ring_trace (R : ℝ) : (ringLine R).trace = range fun u : unitInterval => invert (pt (loop R u)) := by
  unfold ringLine
  rw [N1_1.ofFun_eq_rawOf (continuous_ring R).continuousOn, N4_7Dim.trace_ofRaw]
  rfl

theorem ring_finish (R : ℝ) : (ringLine R).finish = pole := by
  unfold ringLine
  rw [N1_1.ofFun_eq_rawOf (continuous_ring R).continuousOn, N4_3Rep.finish_ofRaw]
  show invert (pt (loop R 1)) = pole
  have : loop R 1 = 0 := by simp [loop]
  rw [this]; simp [invert]

/-- The line is off the open disk. -/
theorem ring_off {R : ℝ} (hR : 0 < R) : Disjoint (pt '' ball (0:ℂ) R) (ringLine R).trace := by
  rw [ring_trace, disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨⟨t, ht⟩, e⟩
  have e : invert (pt (loop R t)) = pt z := e
  have hr : 0 ≤ min 1 (2 - 2 * t) := le_min zero_le_one (by linarith [ht.2])
  have hn : ‖loop R t‖ = min 1 (2 - 2 * t) / R := by
    rw [loop, norm_mul, N78_Member.norm_cis', mul_one, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr hR.le)]
  by_cases h0 : loop R t = 0
  · have h1 : invert (pt (loop R t)) = pole := if_pos h0
    rw [h1] at e
    exact OnePoint.infty_ne_coe _ e
  · have h1 : invert (pt (loop R t)) = pt (loop R t)⁻¹ := if_neg h0
    rw [h1] at e
    have h2 : ‖z‖ < R := mem_ball_zero_iff.1 hz
    rw [← OnePoint.coe_injective e, norm_inv] at h2
    have h3 : 0 < ‖loop R t‖ := norm_pos_iff.2 h0
    have h4 : ‖loop R t‖ ≤ R⁻¹ := by
      rw [hn, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_pos.2 hR).le (min_le_left _ _)
    have h5 := inv_anti₀ h3 h4
    rw [inv_inv] at h5
    exact absurd h2 (not_lt.2 h5)

/-- The line covers the circle. -/
theorem ring_on {R : ℝ} (hR : 0 < R) : pt '' sphere (0:ℂ) R ⊆ (ringLine R).trace := by
  rw [ring_trace]
  rintro _ ⟨z, hz, rfl⟩
  have hz : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
  have hπ := Real.pi_pos
  have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have ha : (R:ℂ) * cis (Complex.arg z) = z := by rw [← hz]; exact Complex.norm_mul_exp_arg_mul_I z
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have t2 : 0 ≤ (2 * π - Complex.arg z) / (4 * π) := div_nonneg (by linarith) (by positivity)
  have key : ∀ t : ℝ, t ∈ Icc (0:ℝ) (1/2) → cis (4 * π * t) = cis (-Complex.arg z) →
      invert (pt (loop R t)) = pt z := fun t ht h => by
    have h3 : loop R t = (R:ℂ)⁻¹ * cis (-Complex.arg z) := by
      rw [loop, h, min_eq_left (by linarith [ht.2]), one_div, Complex.ofReal_inv]
    have hc : cis (-Complex.arg z) = (cis (Complex.arg z))⁻¹ := by
      simp only [cis]; rw [← Complex.exp_neg]; push_cast; ring_nf
    have h4 : loop R t = z⁻¹ := by rw [h3, hc, ← mul_inv, ha]
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact hR.ne hz
    have h5 : invert (pt (loop R t)) = pt (loop R t)⁻¹ := if_neg (by rw [h4]; exact inv_ne_zero hz0)
    rw [h5, h4, inv_inv]
  rcases le_or_gt (Complex.arg z) 0 with h | h
  · have t3 : (-Complex.arg z) / (4 * π) ∈ Icc (0:ℝ) (1/2) :=
      ⟨div_nonneg (by linarith) (by positivity), by rw [div_le_iff₀ (by positivity)]; linarith⟩
    exact ⟨⟨_, t3.1, t3.2.trans (by norm_num)⟩, key _ t3 (by rw [mul_div_cancel₀ _ (by positivity)])⟩
  · have t3 : (2 * π - Complex.arg z) / (4 * π) ∈ Icc (0:ℝ) (1/2) :=
      ⟨t2, by rw [div_le_iff₀ (by positivity)]; linarith⟩
    refine ⟨⟨_, t3.1, t3.2.trans (by norm_num)⟩, key _ t3 ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    simp only [cis]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩

/-- The observation with both lines `ringLine R`. -/
def far (R : ℝ) : OuterObservation := { N78_Member.outer with paths := (ringLine R, ringLine R) }

theorem far_region {R : ℝ} (hR : 0 < R) : (far R).region = pt '' ball (0:ℂ) R := by
  show connectedComponentIn ((ringLine R).trace ∪ (ringLine R).trace)ᶜ (pt 0) = _
  rw [union_self]
  have h0 : pt 0 ∈ pt '' ball (0:ℂ) R := mem_image_of_mem _ (mem_ball_self hR)
  have h1 : pt '' ball (0:ℂ) R ⊆ connectedComponentIn (ringLine R).traceᶜ (pt 0) :=
    ((convex_ball (0:ℂ) R).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn h0
      (disjoint_left.1 (ring_off hR))
  have hc : IsClosed (pt '' closedBall (0:ℂ) R) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  refine Subset.antisymm ?_ h1
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    hc.isOpen_compl (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) (fun x hx => ?_) ⟨pt 0, h1 h0, h0⟩
  by_contra hn
  rw [mem_union, not_or, mem_compl_iff, not_not] at hn
  obtain ⟨h2, z, hz, rfl⟩ := hn
  refine connectedComponentIn_subset _ _ hx (ring_on hR (mem_image_of_mem _ ?_))
  exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz)
    (not_lt.1 fun h => h2 (mem_image_of_mem _ (mem_ball_zero_iff.2 h))))

/-- The chart of the disk of radius `R`. -/
def farChart (R : ℝ) : SphereMap := fun x => if x ∈ closure disc then pt ((R:ℂ) * value x) else pole

theorem farChart_pt (R : ℝ) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : farChart R (pt z) = pt ((R:ℂ) * z) := by
  have : pt z ∈ closure disc := by rw [N78_Member.Slit.closure_disc]; exact mem_image_of_mem _ hz
  unfold farChart
  rw [if_pos this]
  rfl

theorem farChart_spec {R : ℝ} (hR : 0 < R) : farChart R (pt 0) = pt 0 ∧ Extended (farChart R) disc (far R).region ∧
    0 < (deriv (localCoord (farChart R)) 0).re ∧ (deriv (localCoord (farChart R)) 0).im = 0 ∧
    ∀ z ∉ closure disc, farChart R z = pole := by
  have hco : EqOn (localCoord (farChart R)) (fun z => (R:ℂ) * z) (ball 0 1) := fun z hz => by
    show value (farChart R (pt z)) = _
    rw [farChart_pt R (ball_subset_closedBall hz)]; rfl
  have hder : deriv (localCoord (farChart R)) 0 = R := by
    rw [Filter.EventuallyEq.deriv_eq (hco.eventuallyEq_of_mem (ball_mem_nhds _ one_pos))]
    simp
  have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine ⟨by rw [farChart_pt R (mem_closedBall_self zero_le_one), mul_zero], ?_, by rw [hder]; simpa using hR,
    by rw [hder]; simp, fun z hz => if_neg hz⟩
  have hcont : ContinuousOn (farChart R) (closure disc) := by
    have h1 : ContinuousOn (fun x => pt ((R:ℂ) * value x)) (closure disc) := by
      rw [N78_Member.Slit.closure_disc]
      exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul N78_Member.continuousOn_value_pt)
    exact h1.congr fun x hx => if_pos hx
  rw [far_region hR]
  refine ⟨⟨N78_Member.isRegion_disc, N78_Member.isRegion_pt isOpen_ball ((convex_ball _ _).isConnected ⟨0, mem_ball_self hR⟩),
    ⟨?_, ?_, ?_⟩, hcont.mono subset_closure, ?_⟩, hcont⟩
  · rintro x ⟨z, hz, rfl⟩
    rw [farChart_pt R (ball_subset_closedBall hz)]
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith [mem_ball_zero_iff.1 hz]
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ e
    rw [farChart_pt R (ball_subset_closedBall ha), farChart_pt R (ball_subset_closedBall hb)] at e
    rw [mul_left_cancel₀ hR' (OnePoint.coe_injective e)]
  · rintro y ⟨w, hw, rfl⟩
    have h2 : (R:ℂ)⁻¹ * w ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR, mul_one]
      exact mem_ball_zero_iff.1 hw
    exact ⟨_, mem_image_of_mem _ h2, by rw [farChart_pt R (ball_subset_closedBall h2), mul_inv_cancel_left₀ hR']⟩
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hz
    obtain rfl := OnePoint.coe_injective e
    exact (differentiableAt_id.const_mul (R:ℂ)).congr_of_eventuallyEq (hco.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw))

/-- **A good outer observation whose region is a disk as large as one likes.** -/
theorem far_good {R : ℝ} (hR : 0 < R) : (far R).good := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6⟩ := N78_Member.outer_good
  obtain ⟨c1, c2, c3, c4, c5⟩ := Classical.epsilon_spec (p := fun f : SphereMap => f (pt 0) = pt 0 ∧ Extended f disc (far R).region ∧
    0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧ ∀ z ∉ closure disc, f z = pole) ⟨_, farChart_spec hR⟩
  exact ⟨ring_finish R, ring_finish R, c1, c2, c3, c4, c5, h1, h2, h3, h4, h5, h6⟩

/-- A filled stub is in a disk. -/
theorem hull_bounded {A : Curve} (hg : stubGeometry A) (s : ℝ) : ∃ R : ℝ, 0 < R ∧ stubHull (orderedPrefix A s) ⊆ pt '' ball (0:ℂ) R := by
  have hc : IsClosed (orderedPrefix A s).trace := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have hp : pole ∉ (orderedPrefix A s).trace := by
    obtain ⟨q, hq, hv⟩ := N23_1.prefix_raw_values hg.2.1 s
    show pole ∉ ((coordinateRay A).prefixTo s).trace
    rw [hq, N4_7Dim.trace_ofRaw]
    rintro ⟨u, hu⟩
    rw [hv u] at hu
    exact OnePoint.coe_ne_infty _ hu
  have ho : IsOpen (connectedComponentIn (orderedPrefix A s).traceᶜ pole) := hc.isOpen_compl.connectedComponentIn
  have hm : pole ∈ connectedComponentIn (orderedPrefix A s).traceᶜ pole := mem_connectedComponentIn hp
  have hK : IsCompact (pt ⁻¹' stubHull (orderedPrefix A s)) := by
    have := (OnePoint.isOpen_iff_of_mem hm).1 ho
    exact this.2
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact (hx hm).elim
  | coe z => exact mem_image_of_mem _ (ball_subset_ball (le_max_left _ _) (hR hx))

/-- **A cut at every level where the tip is single.** -/
theorem exists_cut {A : Curve} (hA : A ∈ properCurves) (hg : stubGeometry A) {s : ℝ} (hs : singleTip A s) : ∃ I : AnnularCut, CutOf I A s := by
  obtain ⟨R, hR, hF⟩ := hull_bounded hg s
  obtain ⟨I, -, h1, h2, h3, h4, h5, -⟩ := N78_StubHull.cut_of_stub A hg (N77_5RayMeas.tendsto_ray hA hg) s hs (far R) (far_good hR)
    (hF.trans (far_region hR).ge)
  exact ⟨I, h1, h2, h3, h4, h5⟩

end IGBlueprint.Lib.N78_Acw

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_SexFin (CutOf PairOf)
open IGBlueprint.Lib.N78_CrossPath (startPt)

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **`access_once`**: at the levels `u - k` the second path is at its access point for the first time at the access time. -/
theorem access_once (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ) :
    ∀ᵐ x ∂P, ∀ k ≤ n,
      x.2.firstTime {x.2.run (accessTime (u - (k:ℝ)) x)} = accessTime (u - (k:ℝ)) x := by
  have h : ∀ᵐ x ∂P, ∀ k : ℕ, x.2.firstTime {x.2.run (accessTime (u - (k:ℝ)) x)} = accessTime (u - (k:ℝ)) x := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [Lib.N78_MacFin.pair_ae p P hP _ (tip_level hu k) (onceStep p P hp hP u hu k)] with x hx
    obtain ⟨⟨a, b, hab⟩, honce⟩ := hx
    obtain ⟨I, hC⟩ := Lib.N78_Acw.exists_cut hab.first hab.geo hab.tip
    obtain ⟨t, ht⟩ := honce I hC
    have h6 := Lib.N78_MacFin.access_eq hC hab ht
    have h7 : I.fill = stubHull (orderedPrefix x.1 (u - (k : ℝ))) := by rw [← hC.stub]; rfl
    rw [h7] at h6
    have h8 : x.2.firstTime {startPt I true} = accessTime (u - (k:ℝ)) x := h6
    have hm : t ∈ x.2.times (startPt I true) := by rw [ht]; rfl
    have h9 := (Lib.N47_4Fin.run_firstTime_mem (Y := x.2) (A := {startPt I true}) isClosed_singleton hm.1 hm.2).1
    rw [← h8, show x.2.run (x.2.firstTime {startPt I true}) = startPt I true from h9]
  exact h.mono fun x hx k _ => hx k

end IGBlueprint.E3
