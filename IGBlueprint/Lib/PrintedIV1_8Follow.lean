import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N29_12FinGood
import IGBlueprint.Lib.N30_4FinIni
import IGBlueprint.RegularStarts

/-!
# A line is locally a flow line of the field (Theorem 1.8): the property for the plane field

For one window the whole path of a line is read from the field of a larger window. Almost surely
every inner point of that path has around it a piece of a line of the same angle started at a
rational point of a given travel disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.Lib.PrintedIV1_8

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_1Fin

/-! ## The clock of a path on the unit interval -/

theorem clock {Y : ℝ → ℂ} (cY : ContinuousOn Y (Icc (0 : ℝ) 1))
    (hm : ∀ a b : unitInterval, a < b → ∃ q ∈ Icc a b,
      N27_3Fin.arcRaw Y 0 1 zero_le_one cY q ≠ N27_3Fin.arcRaw Y 0 1 zero_le_one cY a) :
    ∃ E : unitInterval ≃o unitInterval,
      (∀ q, (arc Y 0 1).run (E q) = pt (Y q)) ∧
      ∀ a b : unitInterval, a ≤ b → (arc Y 0 1).part (E a) (E b) = arc Y a b := by
  obtain ⟨E, hE, _, _, _, hrun⟩ := N30_1RawClock.exists_raw_clock
    (p := N27_3Fin.arcRaw Y 0 1 zero_le_one cY) hm
  rw [← arc_eq zero_le_one cY] at hrun
  have hq : ∀ q : unitInterval, (arc Y 0 1).run (E q) = pt (Y q) := by
    intro q
    refine (hrun q).trans ?_
    show pt (Y (0 + (1 - 0) * (q : ℝ))) = pt (Y q)
    rw [sub_zero, one_mul, zero_add]
  refine ⟨hE.orderIsoOfSurjective _ E.surjective, hq, fun a b hab => ?_⟩
  show (arc Y 0 1).part (E a) (E b) = arc Y a b
  have hrun' := hq
  let X : ℝ → ℂ := fun s => Y (E.symm (projIcc 0 1 zero_le_one s))
  have hX : ∀ q : I, X (E q) = Y q := fun q => by simp [X]
  have hcX : ContinuousOn X univ := by
    refine cY.comp (Continuous.continuousOn ?_) fun s _ => (E.symm _).2
    exact continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)
  have h1 : (arc Y 0 1).part (E a) (E b) = arc X (E a) (E b) := by
    refine N17_2Chart.ofFun_congr fun q => ?_
    have hm : (E a : ℝ) + ((E b : ℝ) - E a) * q ∈ Icc (0 : ℝ) 1 := by
      have : (E a : ℝ) ≤ E b := hE.monotone hab
      constructor
      · nlinarith [(E a).2.1, q.2.1]
      · nlinarith [(E b).2.2, q.2.1, q.2.2]
    obtain ⟨c, hc⟩ := E.surjective ⟨_, hm⟩
    have hc' : (E a : ℝ) + ((E b : ℝ) - E a) * q = (E c : I) := by rw [hc]
    show (arc Y 0 1).run _ = pt (X _)
    rw [hc', hrun', hX]
  show (arc Y 0 1).part (E a) (E b) = _
  rw [h1]
  rcases hab.lt_or_eq with hlt | rfl
  · have hlt' : (a : ℝ) < b := hlt
    let sg : ℝ → ℝ := fun s => (E (projIcc 0 1 zero_le_one s) : I)
    have hsg : ∀ q : I, sg q = E q := fun q => by simp [sg]
    have hfol : Fol Y X a b sg := by
      refine ⟨(continuous_subtype_val.comp (E.continuous.comp continuous_projIcc)).continuousOn,
        fun p hp q hq hpq => ?_, fun q hq => ?_⟩
      · have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hp.1, hp.2.trans b.2.2⟩
        have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hq.1, hq.2.trans b.2.2⟩
        have e1 := hsg ⟨p, hp'⟩
        have e2 := hsg ⟨q, hq'⟩
        rw [show sg p = _ from e1, show sg q = _ from e2]
        exact hE (show (⟨p, hp'⟩ : I) < ⟨q, hq'⟩ from hpq)
      · have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hq.1, hq.2.trans b.2.2⟩
        rw [show sg q = _ from hsg ⟨q, hq'⟩, hX]
    have := arc_of_fol hlt' (cY.mono (Icc_subset_Icc a.2.1 b.2.2)) (hcX.mono (subset_univ _)) hfol
    rw [hsg, hsg] at this
    exact this.symm
  · refine N17_2Chart.ofFun_congr fun q => ?_
    simp [hX]

/-! ## The property in one window -/

/-- Around the inner parameter `α` there is a part of `C` which is a part of the graph, in the disk `D`, of a
line started at a rational point of `D`, read from the field of the window `N`. -/
def Locally (k c0 : ℝ) {N : Window} (f : Fld N) (D : TravelDisk) (C : Curve) (α δ : ℝ) : Prop :=
  ∃ j, rs j ∈ points D.inside ∧ ∃ β1 β2 : unitInterval,
    α - δ < β1 ∧ (β1 : ℝ) < α ∧ α < β2 ∧ (β2 : ℝ) < α + δ ∧ ∃ c1 c2 : ℝ, 0 < c1 ∧ c1 < c2 ∧ c2 < 1 ∧
      C.part β1 β2 = ((D.graph k (rs j) (reduceField (sd k).r
        (moveField (around D.collar (rs j)) (rs j) c0 f))).map (translate (rs j))).part c1 c2

/-- The path of the line from `z` which is read in the levels `V`, `O` has the property at every inner point of
every rational disk which lies, with its double, in the window of the field. -/
def Followed {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (c0 : ℝ) (V O : Window) (z : ℂ) {N : Window}
    (f : Fld N) : Prop :=
  let C := (lg hk hG V O (reduceField (sd k).r (moveField O z c0 f))).map (translate z)
  ∀ (m : ℕ) (ρ : ℚ), 0 < (ρ : ℝ) → points (TravelDisk.collar ⟨rs m, ρ⟩) ⊆ points N →
    ∀ α : unitInterval, 0 < (α : ℝ) → (α : ℝ) < 1 → ∀ p : ℂ, C.run α = pt p →
      p ∈ points (TravelDisk.inside ⟨rs m, ρ⟩) → ∀ δ > 0, Locally k c0 f ⟨rs m, ρ⟩ C α δ

theorem points_win_ball (c : ℂ) (R : ℝ) : points (IGBlueprint.ballWin c R) = Metric.ball c R :=
  Metric.isOpen_ball.interior_eq

theorem points_inside (D : TravelDisk) : points D.inside = Metric.ball D.z D.r :=
  points_win_ball _ _

/-- The field of a moved window is read from the field of `N` which contains it. -/
theorem read_part {k : ℝ} (hk : flowing k) {N W : Window} (hne : (points N).Nonempty) {z : ℂ}
    (hW : ∀ w ∈ points W, w + z ∈ points N) (c : ℝ) (g : PlaneField) :
    (nf (sd k).r z c g).part W = reduceField (sd k).r (moveField W z c (pf k N g)) :=
  (part_eq hk hW c g).trans (fc_move hW (pf_congr hk hne g))

/-- The two readings of one plane field in one travel disk. -/
theorem ae_disk {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (θ : ℝ) (w : ℂ) (D : TravelDisk) (hr : 0 < D.r) (hw : w ∈ points D.inside) :
    ∀ᵐ g ∂plaw (sd k), D.graph k w ((nf (sd k).r w (θ * (sd k).σ) g).part (around D.collar w)) =
      (ray F θ w g).exitPath (around D.inside w) := by
  obtain ⟨hP, hW, hOW⟩ := travel_windows hr hw
  have h1 := IGBlueprint.Lib.N30_4Fin.ae_spc_plane hk hP hW hOW (spc_graph hk hG D hP hW hOW) (spc_lg hk hG hP hW hOW)
  rw [← law_nf (good hk) w (θ * (sd k).σ)] at h1
  have h2 := ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1
  have h3 := ae_read (good hk) hF w (θ * (sd k).σ) (ae_lg hk hG hP)
  filter_upwards [h2, h3] with g a b
  exact a.trans b

theorem ae_followed {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (h28 : Frozen28_2) (θ : ℝ) {V O N : Window} (hP : Pr V O) {z : ℂ}
    (hW : ∀ w ∈ points O, w + z ∈ points N) (hne : (points N).Nonempty) :
    ∀ᵐ g ∂plaw (sd k), Followed hk hG (θ * (sd k).σ) V O z (pf k N g) := by
  have hdisk : ∀ᵐ g ∂plaw (sd k), ∀ (j m : ℕ) (ρ : ℚ), 0 < (ρ : ℝ) →
      rs j ∈ points (TravelDisk.inside ⟨rs m, ρ⟩) →
      (TravelDisk.graph ⟨rs m, ρ⟩ k (rs j)
          ((nf (sd k).r (rs j) (θ * (sd k).σ) g).part (around (TravelDisk.collar ⟨rs m, ρ⟩) (rs j)))) =
        (ray F θ (rs j) g).exitPath (around (TravelDisk.inside ⟨rs m, ρ⟩) (rs j)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun ρ => ?_
    by_cases h : 0 < (ρ : ℝ) ∧ rs j ∈ points (TravelDisk.inside ⟨rs m, ρ⟩)
    · exact (ae_disk hk hG hF θ _ _ h.1 h.2).mono fun g hg _ _ => hg
    · exact Eventually.of_forall fun g h1 h2 => (h ⟨h1, h2⟩).elim
  have hj : ∀ᵐ g ∂plaw (sd k), ∀ j, Nice (ray F θ (rs j) g) := ae_all_iff.2 fun j => ae_ray hk hF θ _
  have hline := ae_read (good hk) hF z (θ * (sd k).σ) (ae_lg hk hG hP)
  filter_upwards [hdisk, hj, hline, ae_ray hk hF θ z, ae_gd frozen27_3 frozen27_5 h28 hk hG hF θ z] with
    g hdisk hj hline hz hgd
  intro m ρ hρ hsub α hα0 hα1 p hp hpin δ hδ
  set C := (lg hk hG V O (reduceField (sd k).r (moveField O z (θ * (sd k).σ) (pf k N g)))).map (translate z)
    with hCd
  set e := ray F θ z g with he
  set T := e.exitTime V with hT
  set Z := pos e z with hZ
  set Y := ini z Z T with hY
  have hC : C = arc Y 0 1 := by
    have h1 : lg hk hG V O (reduceField (sd k).r (moveField O z (θ * (sd k).σ) (pf k N g))) = e.exitPath V := by
      rw [← read_part hk hne hW]
      exact hline
    rw [hCd, h1]
    exact exit_arc hz V z
  have cY : Continuous Y := ini_continuous (hz.ridge z) T
  obtain ⟨E, hE, hEpart⟩ := clock cY.continuousOn
    (arc_moves zero_lt_one cY.continuousOn fun q hq => ini_arc (hz.ridge z) hq.1)
  set q := E.symm α with hq
  have hEq : E q = α := E.apply_symm_apply α
  have hE0 : E 0 = 0 := E.map_bot
  have hE1 : E 1 = 1 := E.map_top
  have hq0 : 0 < (q : ℝ) := by
    have : (0 : unitInterval) < q := by
      rw [← E.lt_iff_lt, hE0, hEq]; exact hα0
    exact this
  have hq1 : (q : ℝ) < 1 := by
    have : q < (1 : unitInterval) := by
      rw [← E.lt_iff_lt, hE1, hEq]; exact hα1
    exact this
  set s := T + Real.log q with hs
  have hsT : s < T := by
    have := Real.log_neg hq0 hq1
    linarith
  have hps : p = Z s := by
    have h1 : pt p = pt (Y q) := by
      rw [← hp, hC, ← hEq]; exact hE q
    rw [OnePoint.coe_injective h1, hY, ini_pos hq0]
  rw [points_inside] at hpin
  obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball p hpin
  obtain ⟨j, u, u', huu, -, ⟨εg, hεg, sg, hsg, hfol⟩, himg⟩ := hgd.cov 0 s (ε0/2) (by linarith)
  set ej := ray F θ (rs j) g with hej
  set Zj := pos ej (rs j) with hZj
  have himg' : ∀ v ≤ u', Zj v ∈ Metric.ball p (ε0/2) := fun v hv => by
    rw [hps]; exact himg ⟨v, hv, rfl⟩
  have hsmall : Metric.closedBall p (ε0/2) ⊆ points (TravelDisk.inside ⟨rs m, ρ⟩) := by
    rw [points_inside]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hrsj : rs j ∈ points (TravelDisk.inside ⟨rs m, ρ⟩) := by
    refine hsmall (Metric.isClosed_closedBall.mem_of_tendsto ((hj j).ridge (rs j)).bot ?_)
    filter_upwards [eventually_le_atBot u'] with v hv
    exact Metric.ball_subset_closedBall (himg' v hv)
  refine ⟨j, hrsj, ?_⟩
  set T' := ej.exitTime (around (TravelDisk.inside ⟨rs m, ρ⟩) (rs j)) with hT'
  have huT : u' < T' := by
    have hb : Bornology.IsBounded (points (TravelDisk.inside ⟨rs m, ρ⟩)) := by
      rw [points_inside]; exact Metric.isBounded_ball
    have h1 := (exit_facts (hj j) hrsj hb).2
    refine lt_of_not_ge fun h => h1 (hsmall (Metric.ball_subset_closedBall (himg' T' h)))
  set Yj := ini (rs j) Zj T' with hYj
  have cYj : Continuous Yj := ini_continuous ((hj j).ridge (rs j)) T'
  obtain ⟨Ej, -, hEjpart⟩ := clock cYj.continuousOn
    (arc_moves zero_lt_one cYj.continuousOn fun q hq => ini_arc ((hj j).ridge (rs j)) hq.1)
  -- the clock of the path near the point
  let f : ℝ → ℝ := fun t => (E (projIcc 0 1 zero_le_one (Real.exp (t - T))) : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp
    (E.continuous.comp (continuous_projIcc.comp (by fun_prop)))
  have hfs : f s = α := by
    have : Real.exp (s - T) = q := by
      rw [hs, add_sub_cancel_left, Real.exp_log hq0]
    show (E (projIcc 0 1 zero_le_one (Real.exp (s - T))) : ℝ) = α
    rw [this, projIcc_val, hEq]
  have hsgc : ContinuousAt sg s := hfol.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hnear : ∀ᶠ t in 𝓝 s, f t ∈ Ioo ((α : ℝ) - δ) (α + δ) ∧ t < T ∧ t ∈ Ioo (s - εg) (s + εg) ∧ sg t < u' := by
    refine (hf.continuousAt.eventually_mem (Ioo_mem_nhds ?_ ?_)).and ((eventually_lt_nhds hsT).and
      ((show ∀ᶠ t in 𝓝 s, t ∈ Ioo (s - εg) (s + εg) from Ioo_mem_nhds (by linarith) (by linarith)).and
        (hsgc.eventually_lt_const (by rw [hsg]; exact huu))))
    · rw [hfs]; linarith
    · rw [hfs]; linarith
  obtain ⟨η, hη, hηp⟩ := Metric.eventually_nhds_iff.1 hnear
  set s1 := s - η/2 with hs1
  set s2 := s + η/2 with hs2
  have h1 := hηp (show dist s1 s < η by
    rw [Real.dist_eq, hs1, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  have h2 := hηp (show dist s2 s < η by
    rw [Real.dist_eq, hs2, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have h12 : s1 < s2 := by linarith
  have mk : ∀ t < T, Real.exp (t - T) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  set a1 : unitInterval := ⟨_, mk s1 h1.2.1⟩ with ha1
  set a2 : unitInterval := ⟨_, mk s2 h2.2.1⟩ with ha2
  have ha12 : a1 < a2 := Real.exp_lt_exp.2 (by linarith)
  have hf1 : (E a1 : ℝ) = f s1 := by
    show _ = (E (projIcc 0 1 zero_le_one (Real.exp (s1 - T))) : ℝ)
    rw [projIcc_of_mem zero_le_one (mk s1 h1.2.1)]
  have hf2 : (E a2 : ℝ) = f s2 := by
    show _ = (E (projIcc 0 1 zero_le_one (Real.exp (s2 - T))) : ℝ)
    rw [projIcc_of_mem zero_le_one (mk s2 h2.2.1)]
  have ha1q : a1 < q := by
    show Real.exp (s1 - T) < (q : ℝ)
    conv_rhs => rw [← Real.exp_log hq0]
    exact Real.exp_lt_exp.2 (by linarith)
  have hqa2 : q < a2 := by
    show (q : ℝ) < Real.exp (s2 - T)
    conv_lhs => rw [← Real.exp_log hq0]
    exact Real.exp_lt_exp.2 (by linarith)
  have hb1 : (E a1 : ℝ) < α := by
    rw [← hEq]; exact E.strictMono ha1q
  have hb2 : (α : ℝ) < E a2 := by
    rw [← hEq]; exact E.strictMono hqa2
  refine ⟨E a1, E a2, by rw [hf1]; exact h1.1.1, hb1, hb2, by rw [hf2]; exact h2.1.2, ?_⟩
  -- the times of the second line
  have hsub12 : Icc s1 s2 ⊆ Icc (s - εg) (s + εg) := Icc_subset_Icc h1.2.2.1.1.le h2.2.2.1.2.le
  have hfol12 : Fol Z Zj s1 s2 sg := ⟨hfol.cont.mono hsub12, hfol.mono.mono hsub12, fun r hr => hfol.pos r (hsub12 hr)⟩
  have hsg12 : sg s1 < sg s2 := hfol12.mono (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h12
  have hsgu : sg s2 < T' := h2.2.2.2.trans huT
  have mkj : ∀ t < T', Real.exp (t - T') ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  set d1 : unitInterval := ⟨_, mkj (sg s1) (hsg12.trans hsgu)⟩ with hd1
  set d2 : unitInterval := ⟨_, mkj (sg s2) hsgu⟩ with hd2
  have hd12 : d1 < d2 := Real.exp_lt_exp.2 (by linarith)
  have hd0 : (0 : unitInterval) < d1 := Real.exp_pos _
  have hd21 : d2 < (1 : unitInterval) := by
    show Real.exp (sg s2 - T') < 1
    exact Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨Ej d1, Ej d2, ?_, Ej.strictMono hd12, ?_, ?_⟩
  · have h : Ej 0 < Ej d1 := Ej.strictMono hd0
    rw [show Ej 0 = 0 from Ej.map_bot] at h
    exact h
  · have h : Ej d2 < Ej 1 := Ej.strictMono hd21
    rw [show Ej 1 = 1 from Ej.map_top] at h
    exact h
  have hR : (TravelDisk.graph ⟨rs m, ρ⟩ k (rs j) (reduceField (sd k).r
      (moveField (around (TravelDisk.collar ⟨rs m, ρ⟩) (rs j)) (rs j) (θ * (sd k).σ) (pf k N g)))).map
        (translate (rs j)) = arc Yj 0 1 := by
    have hWj : ∀ w ∈ points (around (TravelDisk.collar ⟨rs m, ρ⟩) (rs j)), w + rs j ∈ points N :=
      fun w hw => hsub (N25_1Fin.mem_around.1 hw)
    rw [← read_part hk hne hWj, hdisk j m ρ hρ hrsj]
    exact exit_arc (hj j) _ _
  rw [hR, hEjpart d1 d2 hd12.le, hC, hEpart a1 a2 ha12.le]
  have hZc : Continuous Z := (hz.ridge z).cont
  have hZjc : Continuous Zj := ((hj j).ridge (rs j)).cont
  have e1 : arc Y a1 a2 = arc Z s1 s2 := by
    have l1 : T + Real.log (a1 : ℝ) = s1 := by
      show T + Real.log (Real.exp (s1 - T)) = s1
      rw [Real.log_exp]; ring
    have l2 : T + Real.log (a2 : ℝ) = s2 := by
      show T + Real.log (Real.exp (s2 - T)) = s2
      rw [Real.log_exp]; ring
    have h := arc_of_fol (show (a1 : ℝ) < a2 from ha12) cY.continuousOn hZc.continuousOn
      (fol_ini (z := z) (x := Z) (T := T) (b := (a2 : ℝ)) (Real.exp_pos _))
    rw [l1, l2] at h
    exact h
  have e2 : arc Z s1 s2 = arc Zj (sg s1) (sg s2) :=
    arc_of_fol h12 hZc.continuousOn hZjc.continuousOn hfol12
  have e3 : arc Yj d1 d2 = arc Zj (sg s1) (sg s2) := by
    have l1 : T' + Real.log (d1 : ℝ) = sg s1 := by
      show T' + Real.log (Real.exp (sg s1 - T')) = sg s1
      rw [Real.log_exp]; ring
    have l2 : T' + Real.log (d2 : ℝ) = sg s2 := by
      show T' + Real.log (Real.exp (sg s2 - T')) = sg s2
      rw [Real.log_exp]; ring
    have h := arc_of_fol (show (d1 : ℝ) < d2 from hd12) cYj.continuousOn hZjc.continuousOn
      (fol_ini (z := rs j) (x := Zj) (T := T') (b := (d2 : ℝ)) (Real.exp_pos _))
    rw [l1, l2] at h
    exact h
  rw [e1, e2, e3]

end IGBlueprint.Lib.PrintedIV1_8
