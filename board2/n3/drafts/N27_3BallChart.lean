import IGBlueprint.Lib.N27_3LocalGraph
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N4_6Component
import IGBlueprint.Lib.N4_6ChartMeas
import IGBlueprint.Lib.N4_6ChartInverse
import IGBlueprint.Lib.N4_6ReceiveInverse
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N4_6BoundaryCode
import IGBlueprint.Lib.N4_6FlaredChoice
import IGBlueprint.Lib.N4_6TurnGraph
import IGBlueprint.Lib.N1_1RestartJoin

/-!
# Node 27.3 — Measurable Physical Ball-Slit Conformal Charts (`N27_3BallChart`)

Strict standard-only geometric & measurability module (zero `sorry`s) providing the
shared measurable normalized Riemann maps for a rational ball `B = Metric.ball c r`
minus one or two stopped traces (used by BOTH Persistence and First-Contact Localization):

1. `isSimplyConnected_component_ball_diff`: for ANY `B = Metric.ball c r` (`0 < r`) and
   closed set `K ⊆ ℂ` such that every point of `K` lies in a connected subset of `K`
   meeting `Bᶜ` (in particular, 1 curve `c₁.finiteTrace` with `c₁.start ∉ B` OR 2 curves
   `c₁.finiteTrace ∪ c₂.finiteTrace` with `c₁.start, c₂.start ∉ B`), every connected
   component `connectedComponentIn (B \ K) a` is simply connected.
2. `exists_ballSlit_chart_one` & `ballSlit_chart_one_eq`: jointly measurable normalized
   disk chart `(Φ, Ψ) : Curve → ℂ → ℂ` for `connectedComponentIn (B \ pt ⁻¹' c.trace) a`,
   depending ONLY on `pt ⁻¹' c.trace ∩ B`.
3. `exists_ballSlit_chart_two` & `ballSlit_chart_two_eq`: jointly measurable normalized
   disk chart `(Φ, Ψ) : (Curve × Curve) → ℂ → ℂ` for
   `connectedComponentIn (B \ (pt ⁻¹' c₁.trace ∪ pt ⁻¹' c₂.trace)) a`, depending ONLY on
   `(pt ⁻¹' c₁.trace ∪ pt ⁻¹' c₂.trace) ∩ B`.
4. `exists_ballSlit_receive_family`: packages `receiveInverse` + `exists_normalized_physical_lift_code`
   for any measurable family of disk inverses `Ψ` and unit rotations `β, γ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical ComplexOrder
open InteractingSLE SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib N4_6Component N4_6ChartMeas N4_6ChartInverse
open N4_6ReceiveInverse N4_6LiftCode N4_6BoundaryCode N4_1Transfer

/-! ## Section 1: Simple connectivity of components of `ball c r \ K` -/

/-- `(Metric.ball (c : ℂ) r)ᶜ` is connected and unbounded for every `r > 0`. -/
private theorem isConnected_compl_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r)ᶜ ∧ ¬ Bornology.IsBounded (Metric.ball c r)ᶜ := by
  have hS_conn : IsConnected (Metric.sphere c r) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) c hr.le
  have hS_sub : Metric.sphere c r ⊆ (Metric.ball c r)ᶜ := fun z hz => by
    simp only [mem_compl_iff, Metric.mem_ball, not_lt]
    exact (Metric.mem_sphere.1 hz).ge
  have hconn : IsConnected (Metric.ball c r)ᶜ := by
    refine ⟨⟨c + (r : ℂ), by simp [Metric.mem_ball, dist_eq_norm, Complex.norm_real, abs_of_pos hr]⟩, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U V hU hV hsub hdisj
    -- First `sphere c r` lies wholly in `U` or wholly in `V`:
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hS_conn.isPreconnected) U V hU hV
        (hS_sub.trans hsub) (hdisj.mono_left hS_sub) with hSU | hSV
    · left
      intro z hz
      -- Radial ray `t ↦ c + t • (z - c)` for `t ∈ [r / ‖z - c‖, 1]` lies in `(ball c r)ᶜ` and meets `sphere c r ⊆ U`!
      have hnorm : r ≤ ‖z - c‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hpos : 0 < ‖z - c‖ := hr.trans_le hnorm
      let ray : ℝ → ℂ := fun t => c + (t : ℂ) * (z - c)
      have hray_cont : ContinuousOn ray (Icc (r / ‖z - c‖) 1) := by
        unfold ray; fun_prop
      have hray_sub : ray '' Icc (r / ‖z - c‖) 1 ⊆ (Metric.ball c r)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, ray, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, not_lt]
        have ht0 : 0 ≤ t := (div_nonneg hr.le hpos.le).trans ht.1
        rw [abs_of_nonneg ht0]
        exact (div_le_iff₀ hpos).1 ht.1
      have hray_conn : IsPreconnected (ray '' Icc (r / ‖z - c‖) 1) :=
        isPreconnected_Icc.image ray hray_cont
      have hray_start : ray (r / ‖z - c‖) ∈ U := hSU (by
        rw [Metric.mem_sphere, dist_eq_norm, show ray (r / ‖z - c‖) - c = ((r / ‖z - c‖ : ℝ) : ℂ) * (z - c) by simp [ray],
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le hpos.le),
          div_mul_cancel₀ _ hpos.ne'])
      have hray_end : ray 1 = z := by simp [ray]
      rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hray_conn) U V hU hV
          (hray_sub.trans hsub) (hdisj.mono_left hray_sub) with hRU | hRV
      · exact hRU ⟨1, ⟨(div_le_one hpos).2 hnorm, le_rfl⟩, hray_end⟩
      · exfalso
        have hmem_V : ray (r / ‖z - c‖) ∈ V := hRV ⟨r / ‖z - c‖, ⟨le_rfl, (div_le_one hpos).2 hnorm⟩, rfl⟩
        exact Set.disjoint_left.1 hdisj (hray_sub ⟨r / ‖z - c‖, ⟨le_rfl, (div_le_one hpos).2 hnorm⟩, rfl⟩)
          ⟨hray_start, hmem_V⟩
    · right
      intro z hz
      have hnorm : r ≤ ‖z - c‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hpos : 0 < ‖z - c‖ := hr.trans_le hnorm
      let ray : ℝ → ℂ := fun t => c + (t : ℂ) * (z - c)
      have hray_cont : ContinuousOn ray (Icc (r / ‖z - c‖) 1) := by unfold ray; fun_prop
      have hray_sub : ray '' Icc (r / ‖z - c‖) 1 ⊆ (Metric.ball c r)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩
        simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, ray, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, not_lt]
        rw [abs_of_nonneg ((div_nonneg hr.le hpos.le).trans ht.1)]
        exact (div_le_iff₀ hpos).1 ht.1
      have hray_conn := isPreconnected_Icc.image ray hray_cont
      have hray_start : ray (r / ‖z - c‖) ∈ V := hSV (by
        rw [Metric.mem_sphere, dist_eq_norm, show ray (r / ‖z - c‖) - c = ((r / ‖z - c‖ : ℝ) : ℂ) * (z - c) by simp [ray],
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le hpos.le),
          div_mul_cancel₀ _ hpos.ne'])
      rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hray_conn) U V hU hV
          (hray_sub.trans hsub) (hdisj.mono_left hray_sub) with hRU | hRV
      · exfalso
        have hmem_U : ray (r / ‖z - c‖) ∈ U := hRU ⟨r / ‖z - c‖, ⟨le_rfl, (div_le_one hpos).2 hnorm⟩, rfl⟩
        exact Set.disjoint_left.1 hdisj (hray_sub ⟨r / ‖z - c‖, ⟨le_rfl, (div_le_one hpos).2 hnorm⟩, rfl⟩)
          ⟨hmem_U, hray_start⟩
      · exact hRV ⟨1, ⟨(div_le_one hpos).2 hnorm, le_rfl⟩, by simp [ray]⟩
  refine ⟨hconn, fun hbdd => ?_⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall c
  have hmem : c + ((max r R + 1 : ℝ) : ℂ) ∈ (Metric.ball c r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, not_lt]
    rw [abs_of_pos (by linarith [le_max_left r R])]
    linarith [le_max_left r R]
  have hle := Metric.mem_closedBall.1 (hR hmem)
  simp only [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at hle
  rw [abs_of_pos (by linarith [le_max_left r R])] at hle
  linarith [le_max_right r R]

/-- **Simple connectivity of every component of `ball c r \ K`**:
If `K ⊆ ℂ` is closed and every point of `K` lies in a connected subset of `K` meeting
`(ball c r)ᶜ` (in particular, 1 or 2 curves starting outside `ball c r`), then for any
`a ∈ ball c r \ K`, `connectedComponentIn (ball c r \ K) a` is simply connected! -/
theorem isSimplyConnected_component_ball_diff {c : ℂ} {r : ℝ} (hr : 0 < r)
    {K : Set ℂ} (hK : IsClosed K)
    (hK_conn : ∀ z ∈ K, ∃ S ⊆ K, IsConnected S ∧ z ∈ S ∧ (S ∩ (Metric.ball c r)ᶜ).Nonempty)
    {a : ℂ} (ha : a ∈ Metric.ball c r \ K) :
    IsSimplyConnected (connectedComponentIn (Metric.ball c r \ K) a) := by
  set U := connectedComponentIn (Metric.ball c r \ K) a
  have hUo : IsOpen U := (Metric.isOpen_ball.sdiff hK).connectedComponentIn
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 ha
  have hF_sub : (Metric.ball c r)ᶜ ∪ K ⊆ Uᶜ := by
    rw [← Set.compl_diff]
    exact compl_subset_compl.2 (connectedComponentIn_subset _ _)
  obtain ⟨hBc_conn, hBc_unb⟩ := isConnected_compl_ball c hr
  -- First, `(ball c r)ᶜ ∪ K` is connected and unbounded!
  have hFK_conn : IsConnected ((Metric.ball c r)ᶜ ∪ K) := by
    refine ⟨hBc_conn.nonempty.mono subset_union_left, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro A B hA hB hsub hdisj
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hBc_conn.isPreconnected) A B hA hB
        (subset_union_left.trans hsub) (hdisj.mono_left subset_union_left) with hBA | hBB
    · left
      rintro z (hz | hz)
      · exact hBA hz
      · obtain ⟨S, hSK, hSc, hzS, ⟨w, hwS, hwB⟩⟩ := hK_conn z hz
        have hS_sub : S ⊆ (Metric.ball c r)ᶜ ∪ K := hSK.trans subset_union_right
        rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hSc.isPreconnected) A B hA hB
            (hS_sub.trans hsub) (hdisj.mono_left hS_sub) with hSA | hSB
        · exact hSA hzS
        · exfalso; exact Set.disjoint_left.1 hdisj (Or.inl hwB) ⟨hBA hwB, hSB hwS⟩
    · right
      rintro z (hz | hz)
      · exact hBB hz
      · obtain ⟨S, hSK, hSc, hzS, ⟨w, hwS, hwB⟩⟩ := hK_conn z hz
        have hS_sub : S ⊆ (Metric.ball c r)ᶜ ∪ K := hSK.trans subset_union_right
        rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hSc.isPreconnected) A B hA hB
            (hS_sub.trans hsub) (hdisj.mono_left hS_sub) with hSA | hSB
        · exfalso; exact Set.disjoint_left.1 hdisj (Or.inl hwB) ⟨hSA hwS, hBB hwB⟩
        · exact hSB hzS
  have hFK_unb : ¬ Bornology.IsBounded ((Metric.ball c r)ᶜ ∪ K) :=
    fun hb => hBc_unb (hb.subset subset_union_left)
  -- Apply `isSimplyConnected_of_forall_not_isBounded`:
  refine LocalSets.isSimplyConnected_of_forall_not_isBounded hUo hUc fun w hw => ?_
  by_cases hwF : w ∈ (Metric.ball c r)ᶜ ∪ K
  · exact fun hb => hFK_unb (hb.subset (hFK_conn.isPreconnected.subset_connectedComponentIn hwF hF_sub))
  · have hwBK : w ∈ Metric.ball c r \ K := by
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hwF
      exact hwF
    set U' := connectedComponentIn (Metric.ball c r \ K) w
    have hU'o : IsOpen U' := (Metric.isOpen_ball.sdiff hK).connectedComponentIn
    have hU'c : IsConnected U' := isConnected_connectedComponentIn_iff.2 hwBK
    have hU'_disj : Disjoint U U' := by
      rw [Set.disjoint_left]
      intro z hzU hzU'
      have h1 : U = connectedComponentIn (Metric.ball c r \ K) z := connectedComponentIn_eq hzU
      have h2 : U' = connectedComponentIn (Metric.ball c r \ K) z := connectedComponentIn_eq hzU'
      exact hw (h1.trans h2.symm ▸ mem_connectedComponentIn hwBK)
    have hclU'_sub : closure U' ⊆ Uᶜ :=
      closure_minimal hU'_disj.subset_compl_left hUo.isClosed_compl
    -- Since `U' ⊆ ball c r` is bounded and nonempty, `frontier U'` is nonempty and lies in `(ball c r)ᶜ ∪ K`!
    have hfr_ne : (frontier U').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hclop : IsClopen U' := ⟨frontier_eq_empty_iff.1 hempty |>.2, hU'o⟩
      have hU'_univ : U' = univ := isClopen_iff.1 hclop |>.resolve_left hU'c.nonempty.ne_empty
      have hbdd_univ : Bornology.IsBounded (univ : Set ℂ) :=
        hU'_univ ▸ Metric.isBounded_ball.subset ((connectedComponentIn_subset _ _).trans diff_subset)
      exact hBc_unb (hbdd_univ.subset (subset_univ _))
    obtain ⟨p, hp_fr⟩ := hfr_ne
    have hp_not_BK : p ∉ Metric.ball c r \ K := by
      intro hpBK
      have hp_comp : U' = connectedComponentIn (Metric.ball c r \ K) p := by
        have hopen_comp := (Metric.isOpen_ball.sdiff hK).connectedComponentIn (x := p)
        have hmem_p : p ∈ connectedComponentIn (Metric.ball c r \ K) p := mem_connectedComponentIn hpBK
        obtain ⟨q, hqU', hqP⟩ := mem_closure_iff.1 (frontier_subset_closure hp_fr) _ hopen_comp hmem_p
        exact (connectedComponentIn_eq hqU').trans (connectedComponentIn_eq hqP).symm
      exact (hU'o.frontier_eq ▸ hp_fr).2 (hp_comp ▸ mem_connectedComponentIn hpBK)
    have hp_F : p ∈ (Metric.ball c r)ᶜ ∪ K := by
      by_contra hnot; exact hp_not_BK (by simpa [mem_union, not_or] using hnot)
    have hclU'_conn : IsConnected (closure U') := hU'c.closure
    have hunion_conn : IsConnected (closure U' ∪ ((Metric.ball c r)ᶜ ∪ K)) :=
      hclU'_conn.union hFK_conn ⟨p, frontier_subset_closure hp_fr, hp_F⟩
    have hunion_sub : closure U' ∪ ((Metric.ball c r)ᶜ ∪ K) ⊆ Uᶜ :=
      union_subset hclU'_sub hF_sub
    have hw_mem : w ∈ closure U' ∪ ((Metric.ball c r)ᶜ ∪ K) :=
      Or.inl (subset_closure (mem_connectedComponentIn hwBK))
    exact fun hb => hFK_unb (hb.subset (subset_union_right.trans
      (hunion_conn.isPreconnected.subset_connectedComponentIn hw_mem hunion_sub)))

/-! ## Section 2: Measurable normalized ball-slit charts (1 curve and 2 curves) -/

/-- Open complement of a curve's finite trace inside a ball `B`. -/
def ballOffOne (B : Set ℂ) (c : Curve) : Set ℂ := B ∩ pt ⁻¹' c.traceᶜ

/-- Open complement of two curves' finite traces inside a ball `B`. -/
def ballOffTwo (B : Set ℂ) (c₁ c₂ : Curve) : Set ℂ := B ∩ pt ⁻¹' (c₁.trace ∪ c₂.trace)ᶜ

theorem isOpen_ballOffOne {B : Set ℂ} (hB : IsOpen B) (c : Curve) :
    IsOpen (ballOffOne B c) :=
  hB.inter ((N19_2.isCompact_trace c).isClosed.isOpen_compl.preimage OnePoint.continuous_coe)

theorem isOpen_ballOffTwo {B : Set ℂ} (hB : IsOpen B) (c₁ c₂ : Curve) :
    IsOpen (ballOffTwo B c₁ c₂) :=
  hB.inter (((N19_2.isCompact_trace c₁).union
    (N19_2.isCompact_trace c₂)).isClosed.isOpen_compl.preimage OnePoint.continuous_coe)

theorem measurableSet_ballOffOne {B : Set ℂ} {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {c : Curve | K ⊆ ballOffOne B c} := by
  by_cases hKB : K ⊆ B
  · have he : {c : Curve | K ⊆ ballOffOne B c} = {c : Curve | Disjoint c.trace (pt '' K)} := by
      ext c; simp only [mem_setOf_eq, disjoint_left, mem_image, ballOffOne]
      constructor
      · intro h _ htr ⟨z, hz, rfl⟩; exact (h hz).2 htr
      · intro h z hz; exact ⟨hKB hz, fun htr => h htr ⟨z, hz, rfl⟩⟩
    rw [he]
    exact measurableSet_disjoint_trace (hK.image OnePoint.continuous_coe)
  · have he : {c : Curve | K ⊆ ballOffOne B c} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ h => hKB (h.trans inter_subset_left)
    rw [he]; exact MeasurableSet.empty

theorem measurableSet_ballOffTwo {B : Set ℂ} {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {p : Curve × Curve | K ⊆ ballOffTwo B p.1 p.2} := by
  have he : {p : Curve × Curve | K ⊆ ballOffTwo B p.1 p.2} =
      {c : Curve | K ⊆ ballOffOne B c} ×ˢ {c : Curve | K ⊆ ballOffOne B c} := by
    ext ⟨c₁, c₂⟩
    simp only [mem_setOf_eq, mem_prod, ballOffTwo, ballOffOne, subset_def, mem_inter_iff,
      mem_preimage, mem_compl_iff, mem_union, not_or]
    exact ⟨fun h => ⟨fun z hz => ⟨(h z hz).1, (h z hz).2.1⟩, fun z hz => ⟨(h z hz).1, (h z hz).2.2⟩⟩,
      fun ⟨h1, h2⟩ z hz => ⟨(h1 z hz).1, (h1 z hz).2, (h2 z hz).2⟩⟩
  rw [he]
  exact (measurableSet_ballOffOne hK).prod (measurableSet_ballOffOne hK)

/-- Simple connectivity of `connectedComponentIn (ballOffOne (ball c r) γ) a` whenever
`γ.start ∉ pt '' ball c r`, `pole ∉ γ.trace`, and `a ∈ ballOffOne (ball c r) γ`. -/
theorem isSimplyConnected_ballOffOne {c : ℂ} {r : ℝ} (hr : 0 < r) {γ : Curve}
    (hstart : γ.start ∉ pt '' Metric.ball c r) (hpole : pole ∉ γ.trace)
    {a : ℂ} (ha : a ∈ ballOffOne (Metric.ball c r) γ) :
    IsSimplyConnected (connectedComponentIn (ballOffOne (Metric.ball c r) γ) a) := by
  have hK_eq : ballOffOne (Metric.ball c r) γ = Metric.ball c r \ (pt ⁻¹' γ.trace) := by
    ext z; simp [ballOffOne]
  rw [hK_eq] at ha ⊢
  have hK_cl : IsClosed (pt ⁻¹' γ.trace) :=
    (N19_2.isCompact_trace γ).isClosed.preimage OnePoint.continuous_coe
  have hK_conn : IsConnected (pt ⁻¹' γ.trace) := by
    have htr_eq : pt '' (pt ⁻¹' γ.trace) = γ.trace := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hw
        have hwne : w ≠ pole := fun h => hpole (h ▸ hw)
        exact ⟨value w, by rwa [pt_value_eq_self hwne], pt_value_eq_self hwne⟩
    have hrun_eq : pt ⁻¹' γ.trace = (value ∘ γ.run) '' unitInterval := by
      ext z; constructor
      · intro hz
        obtain ⟨t, ht, htz⟩ := hz
        exact ⟨t, ht, by simp [Function.comp_def, htz]⟩
      · rintro ⟨t, ht, rfl⟩
        have hne : γ.run t ≠ pole := fun h => hpole (h ▸ ⟨t, ht, rfl⟩)
        change pt (value (γ.run t)) ∈ γ.trace
        rw [pt_value_eq_self hne]; exact ⟨t, ht, rfl⟩
    have hcont : ContinuousOn (value ∘ γ.run) unitInterval := fun t ht =>
      (N4_5.continuousAt_value (fun h => hpole (h ▸ ⟨t, ht, rfl⟩))).comp_continuousWithinAt
        (Curve.continuous_run γ).continuousWithinAt
    rw [hrun_eq]
    exact isConnected_Icc.image _ hcont
  have hstart_ne : γ.start ≠ pole := fun h => hpole (h ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hstart_mem : value γ.start ∈ pt ⁻¹' γ.trace ∩ (Metric.ball c r)ᶜ := by
    refine ⟨by change pt (value γ.start) ∈ γ.trace; rw [pt_value_eq_self hstart_ne]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
      fun hb => hstart ⟨value γ.start, hb, pt_value_eq_self hstart_ne⟩⟩
  exact isSimplyConnected_component_ball_diff hr hK_cl
    (fun z hz => ⟨pt ⁻¹' γ.trace, Subset.rfl, hK_conn, hz, ⟨value γ.start, hstart_mem⟩⟩) ha

/-- Simple connectivity of `connectedComponentIn (ballOffTwo (ball c r) γ₁ γ₂) a` whenever
`γ₁.start, γ₂.start ∉ pt '' ball c r`, `pole ∉ γ₁.trace`, `pole ∉ γ₂.trace`,
and `a ∈ ballOffTwo (ball c r) γ₁ γ₂`. -/
theorem isSimplyConnected_ballOffTwo {c : ℂ} {r : ℝ} (hr : 0 < r) {γ₁ γ₂ : Curve}
    (hstart₁ : γ₁.start ∉ pt '' Metric.ball c r) (hstart₂ : γ₂.start ∉ pt '' Metric.ball c r)
    (hpole₁ : pole ∉ γ₁.trace) (hpole₂ : pole ∉ γ₂.trace)
    {a : ℂ} (ha : a ∈ ballOffTwo (Metric.ball c r) γ₁ γ₂) :
    IsSimplyConnected (connectedComponentIn (ballOffTwo (Metric.ball c r) γ₁ γ₂) a) := by
  have hK_eq : ballOffTwo (Metric.ball c r) γ₁ γ₂ = Metric.ball c r \ (pt ⁻¹' γ₁.trace ∪ pt ⁻¹' γ₂.trace) := by
    ext z; simp [ballOffTwo, mem_union]
  rw [hK_eq] at ha ⊢
  have hcl : ∀ γ : Curve, IsClosed (pt ⁻¹' γ.trace) := fun γ =>
    (N19_2.isCompact_trace γ).isClosed.preimage OnePoint.continuous_coe
  have hconn_one : ∀ γ : Curve, pole ∉ γ.trace → γ.start ∉ pt '' Metric.ball c r →
      IsConnected (pt ⁻¹' γ.trace) ∧ (pt ⁻¹' γ.trace ∩ (Metric.ball c r)ᶜ).Nonempty := fun γ hp hs => by
    have hrun_eq : pt ⁻¹' γ.trace = (value ∘ γ.run) '' unitInterval := by
      ext z; constructor
      · rintro ⟨t, ht, htz⟩; exact ⟨t, ht, by simp [Function.comp_def, htz]⟩
      · rintro ⟨t, ht, rfl⟩
        have hne : γ.run t ≠ pole := fun h => hp (h ▸ ⟨t, ht, rfl⟩)
        change pt (value (γ.run t)) ∈ γ.trace
        rw [pt_value_eq_self hne]; exact ⟨t, ht, rfl⟩
    have hcont : ContinuousOn (value ∘ γ.run) unitInterval := fun t ht =>
      (N4_5.continuousAt_value (fun h => hp (h ▸ ⟨t, ht, rfl⟩))).comp_continuousWithinAt
        (Curve.continuous_run γ).continuousWithinAt
    have hsn : γ.start ≠ pole := fun h => hp (h ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    refine ⟨hrun_eq ▸ isConnected_Icc.image _ hcont, ⟨value γ.start, ?_, fun hb => hs ⟨value γ.start, hb, pt_value_eq_self hsn⟩⟩⟩
    change pt (value γ.start) ∈ γ.trace; rw [pt_value_eq_self hsn]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨hc1, hne1⟩ := hconn_one γ₁ hpole₁ hstart₁
  obtain ⟨hc2, hne2⟩ := hconn_one γ₂ hpole₂ hstart₂
  exact isSimplyConnected_component_ball_diff hr ((hcl γ₁).union (hcl γ₂))
    (fun z hz => by
      rcases hz with h1 | h2
      · exact ⟨pt ⁻¹' γ₁.trace, subset_union_left, hc1, h1, hne1⟩
      · exact ⟨pt ⁻¹' γ₂.trace, subset_union_right, hc2, h2, hne2⟩) ha

/-- **Jointly measurable normalized disk chart and inverse for 1 curve in a ball**:
Produces total Borel maps `Φ, Ψ : Curve → ℂ → ℂ` that give the unique normalized Riemann
bijection `connectedComponentIn (ballOffOne (ball c r) γ) a ≃ ball 0 1` and its inverse
whenever `γ.start ∉ pt '' ball c r`, `pole ∉ γ.trace`, and `a ∈ ballOffOne (ball c r) γ`! -/
theorem exists_ballSlit_chart_one {c : ℂ} {r : ℝ} (hr : 0 < r) (a : ℂ) (haB : a ∈ Metric.ball c r) :
    ∃ Φ Ψ : Curve → ℂ → ℂ,
      Measurable (fun p : Curve × ℂ => Φ p.1 p.2) ∧
      Measurable (fun p : Curve × ℂ => Ψ p.1 p.2) ∧
      ∀ γ : Curve, γ.start ∉ pt '' Metric.ball c r → pole ∉ γ.trace →
        a ∈ ballOffOne (Metric.ball c r) γ →
        let U := connectedComponentIn (ballOffOne (Metric.ball c r) γ) a
        IsConformalBijection (Φ γ) U (Metric.ball 0 1) ∧ Φ γ a = 0 ∧ 0 < deriv (Φ γ) a ∧
          (∀ z ∉ U, Φ γ z = 0) ∧ IsConformalBijection (Ψ γ) (Metric.ball 0 1) U ∧
          (∀ z ∈ U, Ψ γ (Φ γ z) = z) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, Φ γ (Ψ γ z) = z) := by
  let B := Metric.ball c r
  let E : Set Curve := {γ | γ.start ∉ pt '' B ∧ pole ∉ γ.trace ∧ a ∈ ballOffOne B γ}
  have hE_start : MeasurableSet {γ : Curve | γ.start ∉ pt '' B} := by
    have hcl : IsClosed (pt '' B)ᶜ := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl
    exact (N1_1.measurable_start) hcl.measurableSet
  have hE_pole : MeasurableSet {γ : Curve | pole ∉ γ.trace} := by
    simpa only [disjoint_singleton_right] using measurableSet_disjoint_trace (isCompact_singleton (x := pole))
  have hE_a : MeasurableSet {γ : Curve | a ∈ ballOffOne B γ} := by
    simpa only [singleton_subset_iff] using measurableSet_ballOffOne (B := B) (isCompact_singleton (x := a))
  have hE : MeasurableSet E := hE_start.inter (hE_pole.inter hE_a)
  let Udom : Curve → Set ℂ := fun γ => if γ ∈ E then connectedComponentIn (ballOffOne B γ) a else B
  have hUdom_open : ∀ γ, IsOpen (Udom γ) := fun γ => by
    dsimp only [Udom]; split_ifs
    · exact (isOpen_ballOffOne Metric.isOpen_ball γ).connectedComponentIn
    · exact Metric.isOpen_ball
  have hUdom_conn : ∀ γ, IsConnected (Udom γ) := fun γ => by
    dsimp only [Udom]; split_ifs with h
    · exact isConnected_connectedComponentIn_iff.2 h.2.2
    · exact (convex_ball c r).isConnected ⟨a, haB⟩
  have hUdom_sc : ∀ γ, IsSimplyConnected (Udom γ) := fun γ => by
    dsimp only [Udom]; split_ifs with h
    · exact isSimplyConnected_ballOffOne hr h.1 h.2.1 h.2.2
    · exact (convex_ball c r).isSimplyConnected ⟨a, haB⟩
  have hUdom_ne_univ : ∀ γ, Udom γ ≠ univ := fun γ he => by
    have hsub : Udom γ ⊆ B := by
      dsimp only [Udom]; split_ifs
      · exact (connectedComponentIn_subset _ _).trans inter_subset_left
      · exact Subset.rfl
    have := (isConnected_compl_ball c hr).2
    exact this (Metric.isBounded_ball.subset (he ▸ subset_univ _ |>.trans (by rw [← he]; exact hsub)))
  have hUdom_a : ∀ γ, a ∈ Udom γ := fun γ => by
    dsimp only [Udom]; split_ifs with h
    · exact mem_connectedComponentIn h.2.2
    · exact haB
  have hUdom_obs : ∀ z r₀, MeasurableSet {γ : Curve | Metric.closedBall z r₀ ⊆ Udom γ} := fun z r₀ => by
    have he : {γ : Curve | Metric.closedBall z r₀ ⊆ Udom γ} =
        (E ∩ {γ | Metric.closedBall z r₀ ⊆ connectedComponentIn (ballOffOne B γ) a}) ∪
        (Eᶜ ∩ {γ | Metric.closedBall z r₀ ⊆ B}) := by
      ext γ; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, Udom]
      by_cases hγ : γ ∈ E <;> simp [hγ]
    rw [he]
    exact (hE.inter (measurable_compact_component (fun γ => isOpen_ballOffOne Metric.isOpen_ball γ)
      (fun _ hK => measurableSet_ballOffOne hK) a (isCompact_closedBall z r₀))).union
      (hE.compl.inter (MeasurableSet.const _))
  obtain ⟨Φ, hΦ, hΦ_zero, hΦ_ptm⟩ :=
    exists_measurable_normalizedChart hUdom_open hUdom_conn hUdom_sc hUdom_ne_univ hUdom_a hUdom_obs
  have hΦm : Measurable (fun p : Curve × ℂ => Φ p.1 p.2) :=
    measurable_eval hUdom_open hUdom_obs hΦ_ptm (fun γ => (hΦ γ).1.1.continuousOn) hΦ_zero
  have hD : MeasurableSet {p : Curve × ℂ | p.2 ∈ Udom p.1} :=
    measurableSet_domain_prod hUdom_open hUdom_obs
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_measurable_chart_inverse hD hΦm (fun γ => (hΦ γ).1.2.injOn)
  refine ⟨Φ, Ψ, hΦm, hΨm, fun γ hs hp ha => ?_⟩
  have hγE : γ ∈ E := ⟨hs, hp, ha⟩
  have hUeq : Udom γ = connectedComponentIn (ballOffOne B γ) a := if_pos hγE
  obtain ⟨hcb, h0, hd⟩ := hΦ γ
  rw [hUeq] at hcb h0 hd
  have hz : ∀ z ∉ connectedComponentIn (ballOffOne B γ) a, Φ γ z = 0 := fun z hz =>
    hΦ_zero γ z (hUeq.symm ▸ hz)
  have hleft : ∀ z ∈ connectedComponentIn (ballOffOne B γ) a, Ψ γ (Φ γ z) = z := fun z hz =>
    hΨ γ z (hUeq.symm ▸ hz)
  have hUo : IsOpen (connectedComponentIn (ballOffOne B γ) a) :=
    (isOpen_ballOffOne Metric.isOpen_ball γ).connectedComponentIn
  have hΨ_inv := isConformalBijection_invFunOn hUo hcb
  have heq : EqOn (Function.invFunOn (Φ γ) (connectedComponentIn (ballOffOne B γ) a)) (Ψ γ) (Metric.ball 0 1) := by
    intro w hw; obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
    rw [hleft z hz, hcb.2.injOn.leftInvOn_invFunOn hz]
  refine ⟨hcb, h0, hd, hz, ⟨hΨ_inv.1.congr heq.symm, hΨ_inv.2.congr heq⟩, hleft, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
  rw [hleft z hz]

/-- **Uniqueness of the normalized 1-curve ball-slit chart**:
If two curves `γ₁, γ₂` have the EXACT SAME trace intersection inside `ball c r`,
then their connected components, normalized disk charts `Φ γ₁ = Φ γ₂`, and inverses
`Ψ γ₁ = Ψ γ₂` on `ball 0 1` are **LITERALLY IDENTICAL**! -/
theorem ballSlit_chart_one_eq {c : ℂ} {r : ℝ} {a : ℂ} {Φ Ψ : Curve → ℂ → ℂ} {γ₁ γ₂ : Curve}
    (hsame : pt ⁻¹' γ₁.trace ∩ Metric.ball c r = pt ⁻¹' γ₂.trace ∩ Metric.ball c r)
    (ha₁ : a ∈ ballOffOne (Metric.ball c r) γ₁)
    (h1 : let U := connectedComponentIn (ballOffOne (Metric.ball c r) γ₁) a
      IsConformalBijection (Φ γ₁) U (Metric.ball 0 1) ∧ Φ γ₁ a = 0 ∧ 0 < deriv (Φ γ₁) a ∧
        (∀ z ∉ U, Φ γ₁ z = 0) ∧ (∀ z ∈ U, Ψ γ₁ (Φ γ₁ z) = z) ∧ (∀ w ∈ Metric.ball 0 1, Φ γ₁ (Ψ γ₁ w) = w))
    (h2 : let U := connectedComponentIn (ballOffOne (Metric.ball c r) γ₂) a
      IsConformalBijection (Φ γ₂) U (Metric.ball 0 1) ∧ Φ γ₂ a = 0 ∧ 0 < deriv (Φ γ₂) a ∧
        (∀ z ∉ U, Φ γ₂ z = 0) ∧ (∀ z ∈ U, Ψ γ₂ (Φ γ₂ z) = z) ∧ (∀ w ∈ Metric.ball 0 1, Φ γ₂ (Ψ γ₂ w) = w)) :
    connectedComponentIn (ballOffOne (Metric.ball c r) γ₁) a =
      connectedComponentIn (ballOffOne (Metric.ball c r) γ₂) a ∧
    Φ γ₁ = Φ γ₂ ∧ EqOn (Ψ γ₁) (Ψ γ₂) (Metric.ball 0 1) := by
  have hoff : ballOffOne (Metric.ball c r) γ₁ = ballOffOne (Metric.ball c r) γ₂ := by
    ext z; simp only [ballOffOne, mem_inter_iff, mem_preimage, mem_compl_iff]
    constructor
    · rintro ⟨hzB, hnot⟩
      refine ⟨hzB, fun h2' => hnot ?_⟩
      exact (hsame.symm ▸ (⟨h2', hzB⟩ : z ∈ pt ⁻¹' γ₂.trace ∩ Metric.ball c r)).1
    · rintro ⟨hzB, hnot⟩
      refine ⟨hzB, fun h1' => hnot ?_⟩
      exact (hsame ▸ (⟨h1', hzB⟩ : z ∈ pt ⁻¹' γ₁.trace ∩ Metric.ball c r)).1
  have hUeq : connectedComponentIn (ballOffOne (Metric.ball c r) γ₁) a =
      connectedComponentIn (ballOffOne (Metric.ball c r) γ₂) a := by rw [hoff]
  have hΦeq : Φ γ₁ = Φ γ₂ :=
    normalized_chart_eq (isOpen_ballOffOne Metric.isOpen_ball γ₁).connectedComponentIn
      (mem_connectedComponentIn ha₁) h1.1 (hUeq ▸ h2.1) h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2.1 (hUeq ▸ h2.2.2.2.1)
  refine ⟨hUeq, hΦeq, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := h1.1.2.surjOn hw
  rw [h1.2.2.2.2.1 z hz, hΦeq, h2.2.2.2.2.1 z (hUeq ▸ hz)]

/-- **Jointly measurable normalized disk chart and inverse for 2 curves in a ball**:
Produces total Borel maps `Φ, Ψ : (Curve × Curve) → ℂ → ℂ` for
`connectedComponentIn (ballOffTwo (ball c r) γ₁ γ₂) a`! -/
theorem exists_ballSlit_chart_two {c : ℂ} {r : ℝ} (hr : 0 < r) (a : ℂ) (haB : a ∈ Metric.ball c r) :
    ∃ Φ Ψ : (Curve × Curve) → ℂ → ℂ,
      Measurable (fun p : (Curve × Curve) × ℂ => Φ p.1 p.2) ∧
      Measurable (fun p : (Curve × Curve) × ℂ => Ψ p.1 p.2) ∧
      ∀ γ₁ γ₂ : Curve,
        γ₁.start ∉ pt '' Metric.ball c r → γ₂.start ∉ pt '' Metric.ball c r →
        pole ∉ γ₁.trace → pole ∉ γ₂.trace →
        a ∈ ballOffTwo (Metric.ball c r) γ₁ γ₂ →
        let U := connectedComponentIn (ballOffTwo (Metric.ball c r) γ₁ γ₂) a
        IsConformalBijection (Φ (γ₁, γ₂)) U (Metric.ball 0 1) ∧ Φ (γ₁, γ₂) a = 0 ∧
          0 < deriv (Φ (γ₁, γ₂)) a ∧ (∀ z ∉ U, Φ (γ₁, γ₂) z = 0) ∧
          IsConformalBijection (Ψ (γ₁, γ₂)) (Metric.ball 0 1) U ∧
          (∀ z ∈ U, Ψ (γ₁, γ₂) (Φ (γ₁, γ₂) z) = z) ∧
          (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ (γ₁, γ₂) (Ψ (γ₁, γ₂) w) = w) := by
  let B := Metric.ball c r
  let E : Set (Curve × Curve) :=
    {p | p.1.start ∉ pt '' B ∧ p.2.start ∉ pt '' B ∧ pole ∉ p.1.trace ∧ pole ∉ p.2.trace ∧
      a ∈ ballOffTwo B p.1 p.2}
  have hcl : IsClosed (pt '' B)ᶜ := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl
  have hE_s1 : MeasurableSet {p : Curve × Curve | p.1.start ∉ pt '' B} :=
    (N1_1.measurable_start.comp measurable_fst) hcl.measurableSet
  have hE_s2 : MeasurableSet {p : Curve × Curve | p.2.start ∉ pt '' B} :=
    (N1_1.measurable_start.comp measurable_snd) hcl.measurableSet
  have hE_p1 : MeasurableSet {p : Curve × Curve | pole ∉ p.1.trace} := by
    have := measurableSet_disjoint_trace (isCompact_singleton (x := pole))
    exact measurable_fst (by simpa only [disjoint_singleton_right] using this)
  have hE_p2 : MeasurableSet {p : Curve × Curve | pole ∉ p.2.trace} := by
    have := measurableSet_disjoint_trace (isCompact_singleton (x := pole))
    exact measurable_snd (by simpa only [disjoint_singleton_right] using this)
  have hE_a : MeasurableSet {p : Curve × Curve | a ∈ ballOffTwo B p.1 p.2} := by
    simpa only [singleton_subset_iff] using measurableSet_ballOffTwo (B := B) (isCompact_singleton (x := a))
  have hE : MeasurableSet E := hE_s1.inter (hE_s2.inter (hE_p1.inter (hE_p2.inter hE_a)))
  let Udom : Curve × Curve → Set ℂ := fun p =>
    if p ∈ E then connectedComponentIn (ballOffTwo B p.1 p.2) a else B
  have hUdom_open : ∀ p, IsOpen (Udom p) := fun p => by
    dsimp only [Udom]; split_ifs
    · exact (isOpen_ballOffTwo Metric.isOpen_ball p.1 p.2).connectedComponentIn
    · exact Metric.isOpen_ball
  have hUdom_conn : ∀ p, IsConnected (Udom p) := fun p => by
    dsimp only [Udom]; split_ifs with h
    · exact isConnected_connectedComponentIn_iff.2 h.2.2.2.2
    · exact (convex_ball c r).isConnected ⟨a, haB⟩
  have hUdom_sc : ∀ p, IsSimplyConnected (Udom p) := fun p => by
    dsimp only [Udom]; split_ifs with h
    · exact isSimplyConnected_ballOffTwo hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    · exact (convex_ball c r).isSimplyConnected ⟨a, haB⟩
  have hUdom_ne_univ : ∀ p, Udom p ≠ univ := fun p he => by
    have hsub : Udom p ⊆ B := by
      dsimp only [Udom]; split_ifs
      · exact (connectedComponentIn_subset _ _).trans inter_subset_left
      · exact Subset.rfl
    exact (isConnected_compl_ball c hr).2
      (Metric.isBounded_ball.subset (he ▸ subset_univ _ |>.trans (by rw [← he]; exact hsub)))
  have hUdom_a : ∀ p, a ∈ Udom p := fun p => by
    dsimp only [Udom]; split_ifs with h
    · exact mem_connectedComponentIn h.2.2.2.2
    · exact haB
  have hUdom_obs : ∀ z r₀, MeasurableSet {p : Curve × Curve | Metric.closedBall z r₀ ⊆ Udom p} := fun z r₀ => by
    have he : {p : Curve × Curve | Metric.closedBall z r₀ ⊆ Udom p} =
        (E ∩ {p | Metric.closedBall z r₀ ⊆ connectedComponentIn (ballOffTwo B p.1 p.2) a}) ∪
        (Eᶜ ∩ {p | Metric.closedBall z r₀ ⊆ B}) := by
      ext p; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, Udom]
      by_cases hp : p ∈ E <;> simp [hp]
    rw [he]
    exact (hE.inter (measurable_compact_component (fun p => isOpen_ballOffTwo Metric.isOpen_ball p.1 p.2)
      (fun _ hK => measurableSet_ballOffTwo hK) a (isCompact_closedBall z r₀))).union
      (hE.compl.inter (MeasurableSet.const _))
  obtain ⟨Φ, hΦ, hΦ_zero, hΦ_ptm⟩ :=
    exists_measurable_normalizedChart hUdom_open hUdom_conn hUdom_sc hUdom_ne_univ hUdom_a hUdom_obs
  have hΦm : Measurable (fun q : (Curve × Curve) × ℂ => Φ q.1 q.2) :=
    measurable_eval hUdom_open hUdom_obs hΦ_ptm (fun p => (hΦ p).1.1.continuousOn) hΦ_zero
  have hD : MeasurableSet {q : (Curve × Curve) × ℂ | q.2 ∈ Udom q.1} :=
    measurableSet_domain_prod hUdom_open hUdom_obs
  letI : StandardBorelSpace (Curve × Curve) := StandardBorelSpace.prod
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_measurable_chart_inverse hD hΦm (fun p => (hΦ p).1.2.injOn)
  refine ⟨Φ, Ψ, hΦm, hΨm, fun γ₁ γ₂ hs1 hs2 hp1 hp2 ha => ?_⟩
  have hpE : (γ₁, γ₂) ∈ E := ⟨hs1, hs2, hp1, hp2, ha⟩
  have hUeq : Udom (γ₁, γ₂) = connectedComponentIn (ballOffTwo B γ₁ γ₂) a := if_pos hpE
  obtain ⟨hcb, h0, hd⟩ := hΦ (γ₁, γ₂)
  rw [hUeq] at hcb h0 hd
  have hz : ∀ z ∉ connectedComponentIn (ballOffTwo B γ₁ γ₂) a, Φ (γ₁, γ₂) z = 0 := fun z hz =>
    hΦ_zero (γ₁, γ₂) z (hUeq.symm ▸ hz)
  have hleft : ∀ z ∈ connectedComponentIn (ballOffTwo B γ₁ γ₂) a, Ψ (γ₁, γ₂) (Φ (γ₁, γ₂) z) = z := fun z hz =>
    hΨ (γ₁, γ₂) z (hUeq.symm ▸ hz)
  have hUo : IsOpen (connectedComponentIn (ballOffTwo B γ₁ γ₂) a) :=
    (isOpen_ballOffTwo Metric.isOpen_ball γ₁ γ₂).connectedComponentIn
  have hΨ_inv := isConformalBijection_invFunOn hUo hcb
  have heq : EqOn (Function.invFunOn (Φ (γ₁, γ₂)) (connectedComponentIn (ballOffTwo B γ₁ γ₂) a))
      (Ψ (γ₁, γ₂)) (Metric.ball 0 1) := by
    intro w hw; obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
    rw [hleft z hz, hcb.2.injOn.leftInvOn_invFunOn hz]
  refine ⟨hcb, h0, hd, hz, ⟨hΨ_inv.1.congr heq.symm, hΨ_inv.2.congr heq⟩, hleft, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hcb.2.surjOn hw
  rw [hleft z hz]

/-! ## Section 3: Measurable half-plane chart & derivative lift package -/

/-- Given any jointly measurable disk-inverse family `Ψ : Ω → ℂ → ℂ` and measurable
unit-circle rotation parameters `β, γ : Ω → ℂ`, constructs the jointly measurable
half-plane family `P ω := receiveInverse (β ω) (γ ω) (Ψ ω)` together with its jointly
measurable normalized derivative lift `θ : Ω → ℂ → ℝ` (normalized at `I`). -/
theorem exists_ballSlit_receive_family {Ω : Type*} [MeasurableSpace Ω]
    {Ψ : Ω → ℂ → ℂ} (hΨm : Measurable fun p : Ω × ℂ => Ψ p.1 p.2)
    {β γ : Ω → ℂ} (hβm : Measurable β) (hγm : Measurable γ) :
    ∃ (P : Ω → ℂ → ℂ) (θ : Ω → ℂ → ℝ),
      (∀ ω, P ω = receiveInverse (β ω) (γ ω) (Ψ ω)) ∧
      Measurable (fun p : Ω × ℂ => P p.1 p.2) ∧
      Measurable (fun p : Ω × ℂ => θ p.1 p.2) ∧
      (∀ ω, DifferentiableOn ℂ (P ω) QuantumZipper.H → InjOn (P ω) QuantumZipper.H →
        Lift QuantumZipper.H (P ω) (θ ω) ∧ θ ω Complex.I = Complex.arg (deriv (P ω) Complex.I)) := by
  let P : Ω → ℂ → ℂ := fun ω => receiveInverse (β ω) (γ ω) (Ψ ω)
  have hPm : Measurable fun p : Ω × ℂ => P p.1 p.2 :=
    measurable_receiveInverse hΨm hβm hγm
  obtain ⟨θ, hθm, hθ⟩ := exists_normalized_physical_lift_code hPm
  exact ⟨P, fun ω z => θ (ω, z), fun _ => rfl, hPm, hθm, hθ⟩

end IGBlueprint.Lib.N27_3
