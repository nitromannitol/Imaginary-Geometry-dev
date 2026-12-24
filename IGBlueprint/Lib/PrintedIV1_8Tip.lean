import IGBlueprint.Lib.PrintedIV1_8Out
import IGBlueprint.Lib.PrintedIV1_8Follow

/-!
# The printed continuation from a tip (Theorem 1.8)

The line is continued from every tip which is off the other observed lines, also after earlier contacts:
it starts as the flow line of the field given the observed sets and is locally a flow line of the field
until it meets another line or the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_4Fin
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.PrintedIV1_8
open IGBlueprint.Lib

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- Around the time `t`, after the tip time `s`, line `i` is a piece of a flow line of the
field with the angle of the line, started at a rational point of a rational travel disk which
misses the other lines. -/
def followsNear (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (s t : ℝ) : Prop :=
  let V := around d.b.U (d.z i)
  ∃ (D : TravelDisk) (w : ℂ) (a b c c' : ℝ),
    0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer d.b.U ∧
    Disjoint (points D.outer) (r.others x i) ∧ ratPoint w ∧ w ∈ points D.inside ∧
    s < a ∧ a < t ∧ t < b ∧
    (∀ v ∈ Icc a b, tipFree r x i v ∧ r.position x i v ∈ points D.inside) ∧
    0 < c ∧ c < c' ∧ c' < 1 ∧
    let g := moveField (around D.collar w) w (d.θ i * d.p.σ) (r.field x)
    let f := D.graph d.p.q w (reduceField (Seed.flow d.p.q 0 0).r g)
    ((Ray.atClock V (r.γ x i) b).portion a b).map (translate (d.z i)) =
      (f.map (translate w)).part c c'

/-! ## The path of a line up to the exit of a window -/

theorem map_arc {η : ℝ → ℂ} (hη : Continuous η) (z : ℂ) {a b : ℝ} (hab : a ≤ b) :
    (arc η a b).map (translate z) = arc (fun v => η v + z) a b := by
  have h1 : Continuous fun v => η v + z := hη.add continuous_const
  rw [arc_eq hab hη.continuousOn, N17_2Chart.map_ofRaw isCompact_univ
    (fun _ => mem_univ _) (N30_2Trace.continuous_translate z).continuousOn]
  exact (N17_2Chart.ofFun_eq fun q => rfl).symm

theorem survey_path {p : Seed} {A V : Window} {γ : Ray} (hrg : Rg p A γ) (h0 : (0 : ℂ) ∈ points V)
    (hV : insideCompactly V A) (z : ℂ) :
    ∃ (N : ℕ) (T : ℝ), T ≤ Ray.endTime A γ N ∧ (γ N).η T ∉ points V ∧ Continuous (γ N).η ∧
      Tendsto (γ N).η atBot (𝓝 0) ∧
      ((Ray.stop A V γ).exitPath V).map (translate z) = arc (ini z (fun v => (γ N).η v + z) T) 0 1 := by
  obtain ⟨N, hN⟩ := exists_level hrg.ex hV
  have hstop := hrg.stop_eq h0 hV (subset_closure.trans hN)
  have hNout : (γ N).η ((γ N).exitTime (exhauster A N)) ∉ points V :=
    fun h1 => (hrg.adm N).leaves.1 (hN (subset_closure h1))
  have hNW : Leaves V (γ N) := leaves_of h0 (hrg.adm N).tendsto (hrg.adm N).continuous_η ⟨_, hNout⟩
  set T := (γ N).exitTime V with hT
  have hTe : T ≤ Ray.endTime A γ N := N22_1Fin.exitTime_le h0 (hrg.adm N).tendsto hNout
  have hout : (γ N).η T ∉ points V := hNW.1
  have hc : Continuous (γ N).η := (hrg.adm N).continuous_η
  have hb : Tendsto (γ N).η atBot (𝓝 0) := (hrg.adm N).tendsto
  refine ⟨N, T, hTe, hout, hc, hb, ?_⟩
  have hT1 : (Ray.stop A V γ).exitTime V = T := by
    rw [hstop]; exact N22_1Fin.exitTime_congr (SamePast.absolute (γ N) _) hNW le_rfl
  have hpre : (Ray.stop A V γ).exitPath V = (γ N).prefixTo T := by
    unfold PlaneRay.exitPath
    rw [hT1]
    refine N29_6Fin.prefixTo_congr (T := T) (fun u hu => ?_) le_rfl
    rw [hstop]
    show (γ N).η (min T u) = (γ N).η u
    rw [min_eq_right hu]
  have h1 : (γ N).prefixTo T = arc (ini 0 (γ N).η T) 0 1 := by
    unfold PlaneRay.prefixTo arc
    refine N17_2Chart.ofFun_congr fun q => ?_
    show (if (q : ℝ) ≤ 0 then pt 0 else pt ((γ N).η (T + Real.log q))) = pt (ini _ _ _ _)
    rw [zero_add, sub_zero, one_mul]
    unfold ini
    split_ifs <;> rfl
  have h2 : Continuous (ini 0 (γ N).η T) := ini_continuous' hc hb T
  rw [hpre, h1, map_arc h2 z zero_le_one]
  congr 1
  funext v
  unfold ini
  split_ifs <;> simp

/-! ## The property of the plane field for a background -/

theorem ae_follow_bg {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (h28 : Frozen28_2) (θ : ℝ) {b : Background} (hb : b.fits (sd k))
    {V O N : Window} (hP : Pr V O) {z : ℂ} (hW : ∀ w ∈ points O, w + z ∈ points N)
    (hne : (points N).Nonempty) (hN : insideCompactly N b.U) :
    ∀ᵐ h ∂b.law, PrintedIV1_8.Followed hk hG (θ * (sd k).σ) V O z (pf k N h) := by
  have h1 := ae_followed hk hG hF h28 θ hP hW hne
  rcases bg_cases hb with ⟨htop, U, mf, rfl, hU, hm, -⟩ | ⟨-, rfl⟩
  · rw [show (Background.proper U mf).law = gffLaw U mf from ite_eq_right htop]
    exact ae_local hk hU hm hN hne (p := fun f => PrintedIV1_8.Followed hk hG (θ * (sd k).σ) V O z f) h1
  · exact h1

/-! ## The flow line around a later time -/

theorem disk_window {p : ℂ} {δ ρ : ℝ} {w : ℂ} (hw : dist w p < ρ / 2) (hρ : 6 * ρ < δ) {R : ℝ}
    (hR : R ≤ 3 * ρ) : Metric.closedBall w R ⊆ Metric.closedBall p δ := by
  intro y hy
  have hρ0 : 0 < ρ := by linarith [dist_nonneg (x := w) (y := p)]
  rw [Metric.mem_closedBall] at hy ⊢
  linarith [dist_triangle y w p]

omit [MeasurableSpace Ω] in
/-- The deterministic part: the property of the plane field for the windows which occur gives the
property of the line around a later time. -/
theorem follows_of {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (hp : d.p = sd k)
    {r : SurveyRun d m Ω} {x : Ω} (H : Reg r x) {i : Fin n} {s t : ℝ} (hst : s < t)
    (hfree : ∀ v ∈ Icc s t, tipFree r x i v)
    (hfol : ∀ (nn : ℕ) (S : Finset (ℕ × ℕ)),
      let V := exhauster (around d.b.U (d.z i)) nn
      let O := around (N28_4Fin.cw S) (d.z i)
      Pr V O → insideCompactly (N28_4Fin.cw S) d.b.U → (points (N28_4Fin.cw S)).Nonempty →
      PrintedIV1_8.Followed hk hG (d.θ i * (sd k).σ) V O (d.z i) (pf k (N28_4Fin.cw S) (r.h x)) ∧
      lg hk hG V O (reduceField (sd k).r (moveField O (d.z i) (d.θ i * (sd k).σ) (r.h x))) =
        (Ray.stop (around d.b.U (d.z i)) V (r.γ x i)).exitPath V) :
    followsNear r x i s t := by
  set z := d.z i with hz
  set U := d.b.U with hUd
  set A := around U z with hA
  set γ := r.γ x i with hγ
  have hrg : Rg d.p A γ := H.rg i
  obtain ⟨hlt, hat, hot⟩ := hfree t ⟨hst.le, le_rfl⟩
  have hlive : Ray.live A γ t := hlt
  obtain ⟨N0, hN0⟩ := id hlive
  -- the level which contains the line up to the time `t`
  set nn := N0 + 1 with hnn
  set V := exhauster A nn with hVd
  have hex := (hrg.ex.1 nn)
  have h0V : (0 : ℂ) ∈ points V := hex.1.1
  have hVc : IsConnected (points V) := hex.1.2.1
  have hVA : insideCompactly V A := hex.1.2.2
  have hclos : closure (points (exhauster A N0)) ⊆ points V := (hrg.ex.1 N0).2.2
  have hη0 : ∀ v ≤ Ray.endTime A γ N0, (γ N0).η v ∈ points V := by
    intro v hv
    rcases hv.lt_or_eq with h | rfl
    · exact hclos (subset_closure ((hrg.adm N0).1.2.1 v h))
    · exact hclos ((N28_2Fin.walks_of_rg hrg).atExit N0)
  have hread : ∀ (N : ℕ) (v : ℝ), v ≤ Ray.endTime A γ N → (Ray.atClock A γ v).η v = (γ N).η v :=
    fun N v hv => ((N28_2Fin.walks_of_rg hrg).read hv).2
  have hlive' : ∀ (N : ℕ) (v : ℝ), v ≤ Ray.endTime A γ N → Ray.live A γ v := fun N v hv => ⟨N, hv⟩
  obtain ⟨N, T, hTe, hTout, hηc, hηb, hpath⟩ := survey_path hrg h0V hVA z
  have htT : t < T := by
    by_contra hcon
    have h1 : (Ray.atClock A γ t).η T = (Ray.atClock A γ T).η T := past_eq hrg (not_lt.1 hcon) hlive
    have h2 : (Ray.atClock A γ t).η T = (γ N0).η T :=
      (past_eq hrg (not_lt.1 hcon) hlive).trans (hread N0 T ((not_lt.1 hcon).trans hN0))
    exact hTout (by rw [← hread N T hTe, ← h1, h2]; exact hη0 T ((not_lt.1 hcon).trans hN0))
  set Z : ℝ → ℂ := fun v => (γ N).η v + z with hZd
  have hZc : Continuous Z := hηc.add continuous_const
  have hpos : ∀ v ≤ T, r.position x i v = Z v := fun v hv =>
    congrArg (· + z) (hread N v (hv.trans hTe))
  set p := Z t with hpd
  have hpV : (γ N).η t ∈ points V := by
    have h1 : (γ N).η t = (γ N0).η t := (hread N t (htT.le.trans hTe)).symm.trans (hread N0 t hN0)
    rw [h1]; exact hη0 t hN0
  have hpU : p ∈ points U := mem_around.1 (hVA.2 (subset_closure hpV))
  have hpo : p ∉ r.others x i := by
    have h := hot
    rw [hpos t htT.le] at h
    exact h
  obtain ⟨δ0, hδ0, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((U.isOpen.inter (H.closed_others i).isOpen_compl).mem_nhds ⟨hpU, hpo⟩)
  -- the window of the field
  set K : Set ℂ := (fun w => w + z) '' closure (points V) ∪ Metric.closedBall p δ0 with hKd
  have hK : IsCompact K := (hVA.1.image ((continuous_id.add continuous_const : Continuous fun w : ℂ => w + z))).union (isCompact_closedBall _ _)
  have hKc : IsConnected K := by
    refine IsConnected.union ⟨p, ⟨_, subset_closure hpV, rfl⟩, Metric.mem_closedBall_self hδ0.le⟩
      (hVc.closure.image _ ((continuous_id.add continuous_const : Continuous fun w : ℂ => w + z)).continuousOn) ?_
    exact (convex_closedBall p δ0).isConnected ⟨p, Metric.mem_closedBall_self hδ0.le⟩
  have hKU : K ⊆ points U := by
    rintro w (⟨y, hy, rfl⟩ | hw)
    · exact mem_around.1 (hVA.2 hy)
    · exact (hball hw).1
  obtain ⟨S, hKS, hSc, hSU⟩ := N28_4Fin.exists_cw hK hKc U.isOpen hKU
  set N' := N28_4Fin.cw S with hN'
  set O := around N' z with hOd
  have hN'U : insideCompactly N' U := ⟨N28_4Fin.compact_cw S, hSU⟩
  have hOeq : points O = (fun w => w - z) '' points N' := by
    ext w
    rw [hOd, mem_around]
    exact ⟨fun h => ⟨_, h, add_sub_cancel_right w z⟩, fun ⟨y, hy, hyw⟩ => by rw [← hyw, sub_add_cancel]; exact hy⟩
  have hOc : IsConnected (points O) := by
    rw [hOeq]; exact hSc.image _ ((continuous_id.sub continuous_const : Continuous fun w : ℂ => w - z)).continuousOn
  have hOk : IsCompact (closure (points O)) := by
    have h1 : closure (points O) ⊆ (fun w => w - z) '' closure (points N') := by
      rw [hOeq]
      exact closure_minimal (image_mono subset_closure)
        ((N28_4Fin.compact_cw S).image ((continuous_id.sub continuous_const : Continuous fun w : ℂ => w - z))).isClosed
    exact ((N28_4Fin.compact_cw S).image ((continuous_id.sub continuous_const : Continuous fun w : ℂ => w - z))).of_isClosed_subset isClosed_closure h1
  have hVO : insideCompactly V O := by
    refine ⟨hVA.1, fun w hw => mem_around.2 (hKS (Or.inl ⟨w, hw, rfl⟩))⟩
  have hPr : Pr V O := ⟨h0V, hVc, hOc, hVO, hOk⟩
  obtain ⟨hF, hlg⟩ := hfol nn S hPr hN'U hSc.nonempty
  -- the path of the line in this window
  have hW : ∀ w ∈ points O, w + z ∈ points N' := fun w hw => mem_around.1 hw
  have hmove : ∀ (W : Window), (∀ w ∈ points W, w + z ∈ points N') → ∀ (c : ℝ),
      reduceField (sd k).r (moveField W z c (pf k N' (r.h x))) =
        reduceField (sd k).r (moveField W z c (r.h x)) := by
    intro W hWz c
    rw [← fc_move hWz (pf_congr hk hSc.nonempty (r.h x))]
    have h1 := move_restrict (U := U) (V := W) (O := N') (W := W) (z := z) (c := c)
      (subset_closure.trans hN'U.2) le_rfl (fun w hw => hN'U.2 (subset_closure (hWz w hw))) hWz (r.h x)
    rw [h1, N21_2.restrictField_self]
  set C := (lg hk hG V O (reduceField (sd k).r (moveField O z (d.θ i * (sd k).σ) (pf k N' (r.h x))))).map
    (translate z) with hCd
  set Y := ini z Z T with hYd
  have hCY : C = arc Y 0 1 := by
    rw [hCd, hmove O hW, hlg]
    exact hpath
  have cY : Continuous Y := ini_continuous' hZc (by simpa [hZd] using hηb.add_const z) T
  -- the line is not constant on any interval
  have hnc : ∀ v1 v2 : ℝ, v1 < v2 → v2 ≤ T → ¬ ∀ v ∈ Icc v1 v2, (γ N).η v = (γ N).η v1 := by
    intro v1 v2 h12 h2T hcon
    have l2 : v2 ≤ Ray.endTime A γ N := h2T.trans hTe
    have l1 : v1 ≤ Ray.endTime A γ N := h12.le.trans l2
    have himg : ∀ v ≤ T, (Ray.atClock A γ v).η '' Iic v = (γ N).η '' Iic v := fun v hv =>
      image_congr fun u hu => (past_eq hrg hu (hlive' N v (hv.trans hTe))).trans
        (hread N u (le_trans hu (hv.trans hTe)))
    have htr : (Ray.atClock A γ v2).trace v2 = (Ray.atClock A γ v1).trace v1 := by
      show insert 0 ((Ray.atClock A γ v2).η '' Iic v2) = insert 0 ((Ray.atClock A γ v1).η '' Iic v1)
      rw [himg v2 h2T, himg v1 (h12.le.trans h2T)]
      congr 1
      refine Subset.antisymm ?_ (image_mono (Iic_subset_Iic.2 h12.le))
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total u v1 with h | h
      · exact ⟨u, h, rfl⟩
      · exact ⟨v1, self_mem_Iic, (hcon u ⟨h, hu⟩).symm⟩
    have d1 := disk_of_rg hrg (hlive' N v1 l1)
    have d2 := disk_of_rg hrg (hlive' N v2 l2)
    rw [htr] at d2
    have h0 : (0 : ℂ) ∈ (Ray.atClock A γ v1).trace v1 := mem_insert _ _
    exact h12.ne (N26_1.reciprocalDisk_time_unique h0 d1 d2)
  have hm : ∀ a b : unitInterval, a < b → ∃ q ∈ Icc a b,
      N27_3Fin.arcRaw Y 0 1 zero_le_one cY.continuousOn q ≠
        N27_3Fin.arcRaw Y 0 1 zero_le_one cY.continuousOn a := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    have hab' : (a : ℝ) < b := hab
    have ha0 : 0 ≤ (a : ℝ) := a.2.1
    set q0 : ℝ := ((a : ℝ) + b) / 2 with hq0d
    have hq00 : 0 < q0 := by rw [hq0d]; linarith
    have hq0b : q0 < b := by rw [hq0d]; linarith
    have haq0 : (a : ℝ) < q0 := by rw [hq0d]; linarith
    have hb1 : (b : ℝ) ≤ 1 := b.2.2
    have hb0 : 0 < (b : ℝ) := hq00.trans hq0b
    have hval : ∀ q : ℝ, (a : ℝ) ≤ q → q ≤ b → Y q = Y a := by
      intro q h1 h2
      have h3 := hcon ⟨q, ha0.trans h1, h2.trans hb1⟩ ⟨h1, h2⟩
      have h4 : pt (Y (0 + (1 - 0) * q)) = pt (Y (0 + (1 - 0) * (a : ℝ))) := h3
      rw [sub_zero, one_mul, one_mul, zero_add, zero_add] at h4
      exact OnePoint.coe_injective h4
    have hY : ∀ v ∈ Icc (T + Real.log q0) (T + Real.log b), (γ N).η v + z = Y a := by
      intro v hv
      have h1 : q0 ≤ Real.exp (v - T) := by
        rw [← Real.exp_log hq00]; exact Real.exp_le_exp.2 (by linarith [hv.1])
      have h2 : Real.exp (v - T) ≤ b := by
        conv_rhs => rw [← Real.exp_log hb0]
        exact Real.exp_le_exp.2 (by linarith [hv.2])
      rw [← hval _ (haq0.le.trans h1) h2, hYd, ini_pos (Real.exp_pos _), Real.log_exp,
        add_sub_cancel]
    have hlog : Real.log q0 < Real.log b := Real.log_lt_log hq00 hq0b
    have hbT : T + Real.log b ≤ T := by linarith [Real.log_nonpos hb0.le hb1]
    refine hnc (T + Real.log q0) (T + Real.log b) (by linarith) hbT fun v hv => ?_
    exact add_right_cancel ((hY v hv).trans (hY _ (left_mem_Icc.2 (by linarith))).symm)
  obtain ⟨E, hE, hEpart⟩ := clock cY.continuousOn hm
  set q := Real.exp (t - T) with hqd
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set qI : unitInterval := ⟨q, hq0.le, hq1.le⟩ with hqI
  set α := E qI with hα
  have hE0 : E 0 = 0 := E.map_bot
  have hE1 : E 1 = 1 := E.map_top
  have hα0 : 0 < (α : ℝ) := by
    have h : E 0 < E qI := E.strictMono (show (0 : unitInterval) < qI from hq0)
    rw [hE0] at h
    exact h
  have hα1 : (α : ℝ) < 1 := by
    have h : E qI < E 1 := E.strictMono (show qI < (1 : unitInterval) from hq1)
    rw [hE1] at h
    exact h
  have hCα : C.run α = pt p := by
    rw [hCY, hα, hE qI]
    show pt (Y q) = pt (Z t)
    rw [hYd, ini_pos hq0, hqd, Real.log_exp, add_sub_cancel]
  -- the disk
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show δ0 / 8 < δ0 / 7 by linarith)
  have hρ0 : 0 < (ρ : ℝ) := lt_trans (by linarith) hρ1
  have h6 : 6 * (ρ : ℝ) < δ0 := by linarith
  obtain ⟨mm, hmm⟩ := rs_dense.exists_dist_lt p (show (0 : ℝ) < ρ / 2 by linarith)
  have hmp : dist (rs mm) p < ρ / 2 := by rwa [dist_comm]
  set D : TravelDisk := ⟨rs mm, ρ⟩ with hD
  have hDb : ∀ R : ℝ, R ≤ 3 * ρ → Metric.closedBall (rs mm) R ⊆ Metric.closedBall p δ0 :=
    fun R hR => disk_window hmp h6 hR
  have hcollar : points D.collar ⊆ points N' := by
    intro y hy
    have h1 : y ∈ Metric.ball (rs mm) (2 * ρ) := by
      rw [← points_win_ball]; exact hy
    exact hKS (Or.inr (hDb (2 * ρ) (by linarith) (Metric.ball_subset_closedBall h1)))
  have hpD : p ∈ points D.inside := by
    rw [points_inside]
    show dist p (rs mm) < ρ
    linarith
  -- the times near `t`
  have hnear : ∀ᶠ v in 𝓝 t, s < v ∧ v < T ∧ Z v ∈ points D.inside :=
    (eventually_gt_nhds hst).and ((eventually_lt_nhds htT).and
      (hZc.continuousAt.eventually_mem (D.inside.isOpen.mem_nhds hpD)))
  obtain ⟨η1, hη1, hη1p⟩ := Metric.eventually_nhds_iff.1 hnear
  set η := η1 / 2 with hηd
  have hη : 0 < η := by rw [hηd]; linarith
  have hIcc : ∀ v, |v - t| ≤ η → s < v ∧ v < T ∧ Z v ∈ points D.inside := fun v hv =>
    hη1p (show dist v t < η1 by rw [Real.dist_eq]; rw [hηd] at hv; linarith)
  have hEs : ContinuousAt (fun β => (E.symm β : ℝ)) α :=
    (continuous_subtype_val.comp E.symm.continuous).continuousAt
  have hEα : (E.symm α : ℝ) = q := by rw [hα, E.symm_apply_apply]
  have hg : ContinuousAt (fun β => T + Real.log (E.symm β)) α :=
    continuousAt_const.add (hEs.log (by rw [hEα]; exact hq0.ne'))
  obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.1 hg η hη
  have hgα : T + Real.log (E.symm α) = t := by
    rw [hEα, hqd, Real.log_exp, add_sub_cancel]
  obtain ⟨j, hj, β1, β2, h1, h2, h3, h4, c1, c2, hc1, hc12, hc2, hpart⟩ :=
    hF mm ρ hρ0 hcollar α hα0 hα1 p hCα hpD δ hδ
  set a := T + Real.log (E.symm β1) with had
  set b := T + Real.log (E.symm β2) with hbd
  have hclose : ∀ β : unitInterval, (α : ℝ) - δ < β → (β : ℝ) < α + δ →
      |T + Real.log (E.symm β) - t| < η ∧ 0 < (E.symm β : ℝ) := by
    intro β l u
    have h := hδp (show dist β α < δ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩)
    rw [hgα, Real.dist_eq] at h
    refine ⟨h, lt_of_le_of_ne (E.symm β).2.1 fun h0 => ?_⟩
    rw [← h0, Real.log_zero, add_zero] at h
    have h5 := (hIcc (t + η) (by rw [add_sub_cancel_left, abs_of_pos hη])).2.1
    linarith [le_abs_self (T - t)]
  have hβ2 : (β1 : ℝ) < α + δ := by linarith
  have hβ1 : (α : ℝ) - δ < β2 := by linarith
  obtain ⟨ha1, ha0⟩ := hclose β1 h1 hβ2
  obtain ⟨hb1, hb0⟩ := hclose β2 hβ1 h4
  have haq : (E.symm β1 : ℝ) < q := by
    rw [← hEα]
    exact E.symm.strictMono (show β1 < α from h2)
  have hqb : q < (E.symm β2 : ℝ) := by
    rw [← hEα]
    exact E.symm.strictMono (show α < β2 from h3)
  have htlog : T + Real.log q = t := by rw [hqd, Real.log_exp, add_sub_cancel]
  have hat' : a < t := by
    have := Real.log_lt_log ha0 haq
    linarith
  have htb : t < b := by
    have := Real.log_lt_log hq0 hqb
    linarith
  have hsa : s < a := (hIcc a ha1.le).1
  have hbT : b < T := (hIcc b hb1.le).2.1
  have hab : ∀ v ∈ Icc a b, tipFree r x i v ∧ r.position x i v ∈ points D.inside := by
    intro v hv
    have hvt : |v - t| ≤ η := by
      rw [abs_le]
      exact ⟨by linarith [(abs_lt.1 ha1).1, hv.1], by linarith [(abs_lt.1 hb1).2, hv.2]⟩
    obtain ⟨hsv, hvT, hvD⟩ := hIcc v hvt
    have hvD' : r.position x i v ∈ points D.inside := by rw [hpos v hvT.le]; exact hvD
    refine ⟨?_, hvD'⟩
    rcases le_total v t with h | h
    · exact hfree v ⟨hsv.le, h⟩
    · refine ⟨hlive' N v (hvT.le.trans hTe), fun u hu => (hat u hu).imp id fun ⟨t', h8, h9⟩ =>
        ⟨t', h8.trans h, h9⟩, ?_⟩
      have h1 : r.position x i v ∈ Metric.ball (rs mm) ρ := by
        have h2 := hvD'
        rwa [points_inside] at h2
      exact (hball (hDb ρ (by linarith) (Metric.ball_subset_closedBall h1))).2
  have hout : points D.outer ⊆ Metric.ball (rs mm) (3 * ρ) := by
    intro y hy
    rw [← points_win_ball]; exact hy
  have hocl : closure (points D.outer) ⊆ Metric.closedBall p δ0 :=
    (closure_mono hout).trans (Metric.closure_ball_subset_closedBall.trans (hDb _ le_rfl))
  have hins : insideCompactly D.outer U :=
    ⟨(isCompact_closedBall p δ0).of_isClosed_subset isClosed_closure hocl,
      hocl.trans fun y hy => (hball hy).1⟩
  have hdis : Disjoint (points D.outer) (r.others x i) :=
    disjoint_left.2 fun y hy => (hball (hocl (subset_closure hy))).2
  have hratq : ∀ nn : ℕ, ratPoint (rs nn) := fun nn => by
    refine ⟨((exists_surjective_nat (ℚ × ℚ)).choose nn).1,
      ((exists_surjective_nat (ℚ × ℚ)).choose nn).2, ?_⟩
    exact Complex.ext (by simp [rs, ratC]) (by simp [rs, ratC])
  refine ⟨D, rs j, a, b, c1, c2, hρ0, hratq mm, ⟨ρ, rfl⟩, hins, hdis, hratq j, hj, hsa, hat', htb, hab,
    hc1, hc12, hc2, ?_⟩
  intro g f
  -- the field
  have hWj : ∀ w ∈ points (around D.collar (rs j)), w + rs j ∈ points N' :=
    fun w hw => hcollar (mem_around.1 hw)
  have hfield : reduceField (sd k).r (moveField (around D.collar (rs j)) (rs j) (d.θ i * (sd k).σ)
      (pf k N' (r.h x))) = reduceField (sd k).r g := by
    have h1 : reduceField (sd k).r (moveField (around D.collar (rs j)) (rs j) (d.θ i * (sd k).σ)
        (pf k N' (r.h x))) = reduceField (sd k).r (moveField (around D.collar (rs j)) (rs j)
        (d.θ i * (sd k).σ) (r.h x)) := by
      rw [← fc_move hWj (pf_congr hk hSc.nonempty (r.h x))]
      have h2 := move_restrict (U := U) (V := around D.collar (rs j)) (O := N')
        (W := around D.collar (rs j)) (z := rs j) (c := d.θ i * (sd k).σ)
        (subset_closure.trans hN'U.2) le_rfl (fun w hw => hN'U.2 (subset_closure (hWj w hw))) hWj (r.h x)
      rw [h2, N21_2.restrictField_self]
    have h3 : g = shift (moveField (around D.collar (rs j)) (rs j) (d.θ i * (sd k).σ) (r.h x))
        (((-r.origin x : ℤ) : ℝ) * (sd k).r) := by
      show moveField _ _ (d.θ i * d.p.σ) (r.field x) = _
      rw [N30_4Fin.field_shift, hp]
      exact IGBlueprint.Lib.N27_1Q4.move_shift
        (fun w hw => hN'U.2 (subset_closure (hWj w hw))) _ _
    rw [h1, h3, IGBlueprint.Lib.N28_4Fin.reduce_shift_int]
  have hf : f = D.graph k (rs j) (reduceField (sd k).r (moveField (around D.collar (rs j)) (rs j)
      (d.θ i * (sd k).σ) (pf k N' (r.h x)))) := by
    rw [hfield]
    show D.graph d.p.q (rs j) (reduceField (Seed.flow d.p.q 0 0).r g) = _
    rw [hp]
    rfl
  rw [hf, ← hpart]
  change _ = C.part β1 β2
  rw [hCY]
  have e0 : arc Y (E.symm β1) (E.symm β2) = arc Z a b := by
    have h12 : (E.symm β1 : ℝ) < E.symm β2 := haq.trans hqb
    exact arc_of_fol h12 cY.continuousOn hZc.continuousOn (fol_ini (z := z) (x := Z) (T := T) ha0)
  have e1 : (arc Y 0 1).part β1 β2 = arc Z a b := by
    have h := hEpart (E.symm β1) (E.symm β2) (E.symm.monotone (le_of_lt (show β1 < β2 from h2.trans h3)))
    rw [E.apply_symm_apply, E.apply_symm_apply] at h
    rw [h, e0]
  rw [e1]
  have e2 : (Ray.atClock A γ b).portion a b = arc (γ N).η a b := by
    refine N17_2Chart.ofFun_congr fun u => ?_
    have hu : a + (b - a) * u ≤ b := by
      nlinarith [u.2.2, sub_nonneg.2 (hat'.trans htb).le]
    have hbe : b ≤ Ray.endTime A γ N := hbT.le.trans hTe
    exact congrArg pt ((past_eq hrg hu (hlive' N b hbe)).trans (hread N _ (hu.trans hbe)))
  show ((Ray.atClock A γ b).portion a b).map (translate z) = _
  rw [e2, map_arc hηc z (hat'.trans htb).le]

/-- The printed sentence of Theorem 1.8. On the event that the tip is off the other lines, the
continuation up to its first hit of them or of the boundary is the flow line, from the tip, of the
field given the observed sets. It starts as that flow line (`outgoingFree`, read in the cap chart
at the tip), and at every later time before the hit it is locally a flow line of the field
(`followsNear`). This is the printed sentence only together with the fact that two lines of the
field do not separate after a shared stretch. -/
theorem free_tip_print (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ i s, tipFree r x i s → (r.current x i s ∨ ∃ q : ℚ, s = q) →
      outgoingFree r x i s ∧
      ∀ t, s < t → (∀ v ∈ Icc s t, tipFree r x i v) → followsNear r x i s t := by
  obtain ⟨k, hp⟩ : ∃ k, d.p = sd k := ⟨_, ho⟩
  have hfit := fit_of_legal hr hc
  have hs := hfit.1
  have hk : flowing k := by
    have h1 := hs.1
    have h2 := hs.2.1
    rw [hp] at h1 h2
    exact ⟨h1.1, h2⟩
  have hf := hs.2.2.2
  have hbf : d.b.fits (sd k) := hp ▸ hf.1
  have hlaw := hf.2.2.1
  have hgr := IGBlueprint.n28_3 k 0 0 hk (by linarith [chi_pos' hk])
  have hG : PlaneGraph (sd k) := hgr.2.2.1
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  obtain ⟨F, hF⟩ := (graph28_3 frozen27_5 h28 hk).2.1
  have hall : ∀ᵐ x ∂P, ∀ (i : Fin n) (nn : ℕ) (S : Finset (ℕ × ℕ)),
      let V := exhauster (around d.b.U (d.z i)) nn
      let O := around (N28_4Fin.cw S) (d.z i)
      Pr V O → insideCompactly (N28_4Fin.cw S) d.b.U → (points (N28_4Fin.cw S)).Nonempty →
      PrintedIV1_8.Followed hk hG (d.θ i * (sd k).σ) V O (d.z i) (pf k (N28_4Fin.cw S) (r.h x)) ∧
      lg hk hG V O (reduceField (sd k).r (moveField O (d.z i) (d.θ i * (sd k).σ) (r.h x))) =
        (Ray.stop (around d.b.U (d.z i)) V (r.γ x i)).exitPath V := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun nn => ae_all_iff.2 fun S => ?_
    dsimp only
    set V := exhauster (around d.b.U (d.z i)) nn with hV
    set O := around (N28_4Fin.cw S) (d.z i) with hO
    by_cases h : Pr V O ∧ insideCompactly (N28_4Fin.cw S) d.b.U ∧ (points (N28_4Fin.cw S)).Nonempty
    swap
    · exact Eventually.of_forall fun x h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
    obtain ⟨hP, hN, hne⟩ := h
    have hW : ∀ w ∈ points O, w + d.z i ∈ points (N28_4Fin.cw S) := fun w hw => mem_around.1 hw
    have h1 := ae_follow_bg hk hG hF h28 (d.θ i) hbf hP hW hne hN
    have h2 : ∀ᵐ x ∂P, PrintedIV1_8.Followed hk hG (d.θ i * (sd k).σ) V O (d.z i) (pf k (N28_4Fin.cw S) (r.h x)) :=
      ae_of_ae_map (p := fun h => PrintedIV1_8.Followed hk hG (d.θ i * (sd k).σ) V O (d.z i) (pf k (N28_4Fin.cw S) h))
        hlaw.1 (by rw [hlaw.2]; exact h1)
    have hsample : RaySample d.b (sd k) P (d.z i) (d.θ i) r.h (fun x => r.γ x i) := hp ▸ hf.2.2.2.1 i
    obtain ⟨R, hR0, hR⟩ := hP.2.2.2.2.isBounded.subset_ball_lt 0 (0 : ℂ)
    have hW' : properData (IGBlueprint.ballWin (0 : ℂ) R) fun _ => 0 := by
      obtain ⟨hgr', htop, hcon⟩ := IGBlueprint.Lib.N28_2Fin.disc_facts (q := (0 : ℂ)) hR0
      refine ⟨hgr', hcon, ?_, htop, fun y _ => InnerProductSpace.harmonicAt_const 0⟩
      rw [points_win_ball]
      exact Metric.mem_ball_self hR0
    have hOW : insideCompactly O (IGBlueprint.ballWin (0 : ℂ) R) := by
      refine ⟨hP.2.2.2.2, ?_⟩
      rw [points_win_ball]
      exact hR
    have hOA : insideCompactly O (around d.b.U (d.z i)) := by
      refine ⟨hP.2.2.2.2, fun w hw => mem_around.2 (hN.2 ?_)⟩
      exact map_mem_closure (f := fun w : ℂ => w + d.z i) (by fun_prop) hw hW
    have h3 := IGBlueprint.Lib.N30_4Fin.ae_sample_read hk hbf hsample hP hW' hOW (spc_lg hk hG hP hW' hOW) hOA
    filter_upwards [h2, h3] with x a b
    exact fun _ _ _ => ⟨a, b⟩
  filter_upwards [free_tip_full P r hr hc ho, ae_reg hfit, hall] with x h1 H h2
  intro i s hs1 hcase
  exact ⟨h1 i s hs1 hcase, fun t hst hfree => follows_of hk hG hp H hst hfree (h2 i)⟩

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.free_tip_germ
#print axioms IGBlueprint.PrintedIV.free_tip_full
#print axioms IGBlueprint.PrintedIV.free_tip_print
