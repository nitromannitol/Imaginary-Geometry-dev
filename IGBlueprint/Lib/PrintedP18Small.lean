import IGBlueprint.Lib.PrintedP18SmallAe

/-!
# IG IV, Theorem 1.8: the line read in a travel disk as small as one likes

`small_of_rel`: at every live time the line runs along a flow line of a travel disk with rational
data which lies in a given neighbourhood of its position, on a time interval as short as one likes.
The other lines do not enter. This is the argument of `follows_of_rel` with any neighbourhood.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_4Fin
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.PrintedIV1_8 IGBlueprint.Lib

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

omit [MeasurableSpace Ω] in
/-- **The line in a small travel disk at a live time.** -/
theorem small_of_rel {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (hp : d.p = sd k)
    {r : SurveyRun d m Ω} {x : Ω} (H : N30_5Fin.Rel r x) {i : Fin n} {s t t' : ℝ} (hst : s < t)
    (htt : t < t') (hlt : Ray.live (around d.b.U (d.z i)) (r.γ x i) t) {G : Set ℂ}
    (hGo : G ∈ 𝓝 (r.position x i t))
    (hfol : ∀ (nn : ℕ) (S : Finset (ℕ × ℕ)), LineFollowed hk hG r x i nn S) :
    followsSmall r x i G s t t' := by
  set z := d.z i with hz
  set U := d.b.U with hUd
  set A := around U z with hA
  set γ := r.γ x i with hγ
  have hrg : Rg d.p A γ := H.rg i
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
  have hGp : G ∈ 𝓝 p := by
    have h := hGo
    rw [hpos t htT.le] at h
    exact h
  obtain ⟨δ0, hδ0, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (U.isOpen.mem_nhds hpU) hGp)
  -- the window of the field
  set K : Set ℂ := (fun w => w + z) '' closure (points V) ∪ Metric.closedBall p δ0 with hKd
  have hK : IsCompact K :=
    (hVA.1.image ((continuous_id.add continuous_const : Continuous fun w : ℂ => w + z))).union
      (isCompact_closedBall _ _)
  have hKc : IsConnected K := by
    refine IsConnected.union ⟨p, ⟨_, subset_closure hpV, rfl⟩, Metric.mem_closedBall_self hδ0.le⟩
      (hVc.closure.image _ (continuous_id.add continuous_const :
        Continuous fun w : ℂ => w + z).continuousOn) ?_
    exact (convex_closedBall p δ0).isConnected ⟨p, Metric.mem_closedBall_self hδ0.le⟩
  have hKU : K ⊆ points U := by
    rintro w (⟨y, hy, rfl⟩ | hw)
    · exact mem_around.1 (hVA.2 hy)
    · exact (hball hw).1
  obtain ⟨S, hKS, hSc, hSU⟩ := N28_4Fin.exists_cw hK hKc U.isOpen hKU
  set N' := N28_4Fin.cw S with hN'
  set O := around N' z with hOd
  have hN'U : insideCompactly N' U := ⟨N28_4Fin.compact_cw S, hSU⟩
  obtain ⟨hOc, hOk⟩ := around_facts z hSc (N28_4Fin.compact_cw S)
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
      (subset_closure.trans hN'U.2) le_rfl (fun w hw => hN'U.2 (subset_closure (hWz w hw))) hWz
      (r.h x)
    rw [h1, N21_2.restrictField_self]
  set C := (lg hk hG V O
    (reduceField (sd k).r (moveField O z (d.θ i * (sd k).σ) (pf k N' (r.h x))))).map
    (translate z) with hCd
  set Y := ini z Z T with hYd
  have hCY : C = arc Y 0 1 := by
    rw [hCd, hmove O hW, hlg]
    exact hpath
  have cY : Continuous Y := ini_continuous' hZc (by simpa [hZd] using hηb.add_const z) T
  -- the line is not constant on any interval
  have hnc : ∀ v1 v2 : ℝ, v1 < v2 → v2 ≤ T → ¬ ∀ v ∈ Icc v1 v2, (γ N).η v = (γ N).η v1 :=
    fun v1 v2 h12 h2T => ray_not_const hrg h12 (h2T.trans hTe)
  have hm := ini_moves (η := (γ N).η) (z := z) cY hnc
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
  have hnear : ∀ᶠ v in 𝓝 t, s < v ∧ v < T ∧ Z v ∈ points D.inside ∧ v < t' :=
    (eventually_gt_nhds hst).and ((eventually_lt_nhds htT).and
      ((hZc.continuousAt.eventually_mem (D.inside.isOpen.mem_nhds hpD)).and
        (eventually_lt_nhds htt)))
  obtain ⟨η1, hη1, hη1p⟩ := Metric.eventually_nhds_iff.1 hnear
  set η := η1 / 2 with hηd
  have hη : 0 < η := by rw [hηd]; linarith
  have hIcc : ∀ v, |v - t| ≤ η → s < v ∧ v < T ∧ Z v ∈ points D.inside ∧ v < t' := fun v hv =>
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
  have hbt : b < t' := (hIcc b hb1.le).2.2.2
  have hab : ∀ v ∈ Icc a b, Ray.live A γ v ∧ r.position x i v ∈ points D.inside := by
    intro v hv
    have hvt : |v - t| ≤ η := by
      rw [abs_le]
      exact ⟨by linarith [(abs_lt.1 ha1).1, hv.1], by linarith [(abs_lt.1 hb1).2, hv.2]⟩
    obtain ⟨-, hvT, hvD, -⟩ := hIcc v hvt
    exact ⟨hlive' N v (hvT.le.trans hTe), by rw [hpos v hvT.le]; exact hvD⟩
  have hout : points D.outer ⊆ Metric.ball (rs mm) (3 * ρ) := by
    intro y hy
    rw [← points_win_ball]; exact hy
  have hocl : closure (points D.outer) ⊆ Metric.closedBall p δ0 :=
    (closure_mono hout).trans (Metric.closure_ball_subset_closedBall.trans (hDb _ le_rfl))
  have hins : insideCompactly D.outer U :=
    ⟨(isCompact_closedBall p δ0).of_isClosed_subset isClosed_closure hocl,
      hocl.trans fun y hy => (hball hy).1⟩
  have hsub : points D.outer ⊆ G := fun y hy => (hball (hocl (subset_closure hy))).2
  have hratq : ∀ nn : ℕ, ratPoint (rs nn) := fun nn => by
    refine ⟨((exists_surjective_nat (ℚ × ℚ)).choose nn).1,
      ((exists_surjective_nat (ℚ × ℚ)).choose nn).2, ?_⟩
    exact Complex.ext (by simp [rs, ratC]) (by simp [rs, ratC])
  refine ⟨D, rs j, a, b, c1, c2, hρ0, hratq mm, ⟨ρ, rfl⟩, hins, hsub, hratq j, hj, hsa, hat', htb,
    hbt, hab, hc1, hc12, hc2, ?_⟩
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
        (subset_closure.trans hN'U.2) le_rfl (fun w hw => hN'U.2 (subset_closure (hWj w hw))) hWj
        (r.h x)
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
    have h := hEpart (E.symm β1) (E.symm β2)
      (E.symm.monotone (le_of_lt (show β1 < β2 from h2.trans h3)))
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

/-- **Almost surely the line is read in small travel disks at every live time.** -/
theorem ae_followsSmall (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s t t' : ℝ) (G : Set ℂ), s < t → t < t' →
      Ray.live (around d.b.U (d.z i)) (r.γ x i) t → G ∈ 𝓝 (r.position x i t) →
      followsSmall r x i G s t t' := by
  obtain ⟨k, hp, hk, hG, h⟩ := ae_lineFollowed P r hr ho
  filter_upwards [ae_rel_of_legal P r hr, h] with x H hx
  exact fun i s t t' G hst htt hl hGo => small_of_rel hk hG hp H hst htt hl hGo (hx i)

end IGBlueprint.PrintedIV
