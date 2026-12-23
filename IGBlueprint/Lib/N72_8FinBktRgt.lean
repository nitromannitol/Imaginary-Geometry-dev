import IGBlueprint.Lib.N72_8FinBktSim
import IGBlueprint.Lib.N72_8FinBktFnd
import IGBlueprint.Lib.N72_7FinFckTst
import IGBlueprint.Lib.N72_7FinFfl
import IGBlueprint.Lib.N72_7FinFdeIni
import IGBlueprint.Lib.N72_7FinFdeWlk

/-!
# Node 72.8, `BackTurn`: the new program comes to `q`

`Come k θ m s C T y q P`: seen from the target `∓m`, the strand `θ` of the state `C` comes at the time `T`, before its end, to the point `y` of the side `s`, where its weight is `k - 4`;
in the plane of the old program this is the point `q`, and the strand is on `P`.
`come_of`: one state. `right_come`: the right version of `BackTurn` (the line is `y ≥ m`), for a countable set of plans.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Bkt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu IGBlueprint.Lib.N72_7Fin.Fpl
open IGBlueprint.Lib.N7_3Fin (realPt_inj)
open IGBlueprint.Lib.N72_7Fin.Fot (up cu Arrives)

/-- **The strand `θ` of the state `C` comes to `y`**, on the side `s`; the target is `-m` for the right side and `m` for the left side. -/
structure Come (k θ m : ℝ) (s : Side) (C : Outward) (T : ℝ≥0) (y q : ℝ) (P : Curve) : Prop where
  run : C.state.runs k θ
  pos : 0 < T
  lt : (T : ℝ≥0∞) < (C.state.strand k θ).life
  tip : (C.state.strand k θ).η T = (y : ℂ)
  side : y ∈ s.ray
  wt : ∃ ρ > 0, ∀ v : ℝ, |v - y| < ρ → (C.state.turn k θ).cum s |v| = k - 4
  free : ∀ z : ℝ, m < s.sign * z → realPt z ∉ C.state.past.trace
  at_ : ∃ x : ℝ, m < s.sign * x ∧ C.state.chart (realPt y) = realPt x ∧ targetMap (-(s.sign * m)) (realPt x) = realPt q
  tr : ∀ t ≤ T, targetMap (-(s.sign * m)) (C.state.chart (pt ((C.state.strand k θ).η t))) ∈ P.trace

variable {k φ θ m e κ : ℝ} {b b' : Steps} {U V : BoundaryPlan}

theorem mv_real {x : ℝ} (hx : e + κ * x ≠ 0) : mv e κ (realPt x) = realPt (mr e κ x) := by
  have h1 : (e : ℂ) + κ * (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have h2 : mv e κ (pt (x : ℂ)) = pt (M e κ (x : ℂ)) := mv_pt h1
  rw [M_real] at h2
  exact h2

theorem targ_real {x : ℝ} (hx : m + x ≠ 0) : targetMap m (realPt x) = realPt (mr m 1 x) := by
  have h1 : (x : ℂ) ≠ -(m : ℂ) := fun h => hx (by
    have : x = -m := by exact_mod_cast h
    rw [this]; ring)
  show targetMap m (pt (x : ℂ)) = _
  rw [N44_2Fin.target_pt h1]
  unfold mr
  show _ = pt (((m * (1 * x) / (m + 1 * x) : ℝ)) : ℂ)
  push_cast; rw [one_mul]

theorem left_ray {y : ℝ} (h : y < 0) : y ∈ Side.left.ray := by show 0 < Side.left.sign * y; simp [Side.sign, h]

/-- **The weight beyond the target.** -/
theorem wt_left (hk : 0 < k) (hφ : (φ - θ) * chi k = lam k * (k - 2)) {c c' : SwitchState} (hl : Lnk k φ m c c' e κ) (ho : (c'.turn k θ).ordered) {v : ℝ}
    (hv : e + κ * v < 0) : (c'.turn k θ).cum .left |v| = k - 4 := by
  have he := hl.pe
  have hκ := hl.pk
  have hvn : v < 0 := by nlinarith
  obtain ⟨E, hE, hh1⟩ := hr_turn hk hl θ
  obtain ⟨F, hF, hF1⟩ := hl.far
  have hG : {x | e + κ * x < 0 ∧ mr e κ x ∈ F}.Finite := by
    refine Set.Finite.of_finite_image (f := mr e κ) (hF.subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro x hx z hz hxz
      have h4 : (e : ℂ) + κ * x ≠ 0 := by exact_mod_cast hx.1.ne
      have h5 : (e : ℂ) + κ * z ≠ 0 := by exact_mod_cast hz.1.ne
      exact Complex.ofReal_injective (M_inj he.ne' hκ.ne' h4 h5 (by rw [M_real, M_real, hxz]))
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_generic (c'.turn k θ) (left_ray hvn) ((hE.union (marks_fin (c'.turn k θ))).union hG)
  have hxl : x < v := by simpa [Side.sign] using hx2
  have hx5 : e + κ * x < 0 := by nlinarith
  have h7 := lt_mr he hx5
  have h6 := cum_heights hk ho hx1 (fun h => hx3 (Or.inl (Or.inr h)))
  have h8 : (c.turn k θ).heights k (mr e κ x) = -lam k := by
    rw [turn_eq, turnW_heights hk _ _ (he.trans h7).ne', hF1 _ (fun h => hx3 (Or.inr ⟨hx5, h⟩)) h7]
    linear_combination -hφ
  rw [hx4, hh1 x (fun h => hx3 (Or.inl (Or.inl h))), ite_eq_left hx5, h8, ← N72_7Fin.Fpl.lam_chi hk] at h6
  rw [h6]
  have h0 := (N7_3Fin.lam_pos hk).ne'
  simp only [Side.sign]; field_simp; ring

/-- **One state of the new program.** -/
theorem come_of (hk : flowing k) (hk2 : 2 < k) (hm : 0 < m) (hφ : (φ - θ) * chi k = lam k * (k - 2)) {c c' : Outward} (h : St k b U c) (h' : St k b' V c')
    (hs : Safe m c) (hl : Lnk k φ m c.state c'.state e κ) (hr : c.state.runs k θ)
    (hf : Fl e κ (c.state.turn k θ) (c'.state.turn k θ) (c.state.strand k θ) (c'.state.strand k θ)) {T : ℝ≥0} {y q : ℝ} (hmq : m < q)
    (hT : (T : ℝ≥0∞) ≤ (c.state.strand k θ).life) (hy : e < y) (hTy : (c.state.strand k θ).η T = (y : ℂ)) (hq : c.state.chart (realPt y) = realPt q)
    (hav : ∀ t < T, ∀ x : ℝ, e ≤ x → (c.state.strand k θ).η t ≠ (x : ℂ)) :
    ∃ (T' : ℝ≥0) (y' : ℝ), Come k θ m .left c' T' y' q (c.state.past.join (((c.state.strand k θ).segment T).map c.state.chart)) := by
  obtain ⟨T', y', hT', hM, hp, hy', hneg, hyy⟩ := vst_any hk hl hf hT hy hTy hav
  obtain ⟨⟨-, _, f1⟩, ⟨o2, _, f2⟩, -, -⟩ := hf
  have he := hl.pe
  have hκ := hl.pk
  have hyn : y' < 0 := by nlinarith
  have g := (h.live hs.1).1.geo
  have g' := (h'.live hl.live').1.geo
  have hwt := fun v hv => wt_left (v := v) hk.1 hφ hl o2 hv
  have hsub := N47_3Fin.seg_sub f1.reg hT
  have hj : c.state.past.finish = (((c.state.strand k θ).segment T).map c.state.chart).start := by
    rw [(N7_3Fin.map_facts hsub g.cont).1, N47_3Fin.seg_start f1.reg, g.tip]
  have hneq : -((Side.left).sign * m) = m := by simp [Side.sign]
  have ctm : Continuous (targetMap m) := (N33_1FinBd.mob_target hm.ne').cont
  have hpt : ∀ z ∈ c'.state.past.trace, targetMap m z ∈ c.state.past.trace := fun z hz => by
    rw [← hl.past, (N7_3Fin.map_facts g'.sub ctm.continuousOn).2.2]; exact ⟨z, hz, rfl⟩
  have hc : targetMap m (c'.state.chart (realPt y')) = realPt q := by
    rw [hl.chart _ (N7_3Fin.realPt_mem y'), mv_real hneg.ne, ← hyy, hq]
  refine ⟨T', y', (turn_ready h h' hl θ).1 hr, hp, ?_, hy', left_ray hyn, ⟨-(e + κ * y') / κ, div_pos (neg_pos.2 hneg) hκ, fun v hv => hwt v ?_⟩, fun z hz hz' => ?_, ?_, fun t ht => ?_⟩
  · refine (f2.thr T' hT').1 ((ready_tip f2.reg o2 hp hT' (left_ray hyn) hy').2 ?_)
    rw [hwt y' hneg]; linarith
  · have h1 := (abs_lt.1 hv).2
    rw [lt_div_iff₀ hκ] at h1
    nlinarith
  · have hz1 : z < -m := by simp only [Side.sign] at hz; linarith
    have h1 := hpt _ hz'
    rw [targ_real (by linarith)] at h1
    exact hs.2 _ (lt_mr hm (by linarith : m + 1 * z < 0)).le h1
  · rw [hneq]
    rcases g'.bd .left y' (left_ray hyn) with h1 | ⟨x, hx, h1⟩
    · have h2 := hpt _ h1
      rw [hc] at h2
      exact absurd h2 (hs.2 q hmq.le)
    · rw [h1] at hc
      refine ⟨x, ?_, h1, hc⟩
      have h2 : m + x ≠ 0 := fun h0 => by
        have h3 : (x : ℂ) = -(m : ℂ) := by
          have : x = -m := by linarith
          rw [this]; push_cast; rfl
        have h4 : targetMap m (realPt x) = pole := ite_eq_left h3
        rw [h4] at hc
        exact OnePoint.coe_ne_infty _ hc.symm
      rw [targ_real h2] at hc
      have h3 := realPt_inj hc
      by_contra h4
      simp only [Side.sign] at h4
      have h5 : 0 < m + 1 * x := by
        rcases lt_or_gt_of_ne h2 with h6 | h6 <;> linarith
      have := mr_lt hm h5
      linarith
  · rw [hneq]
    obtain ⟨σ, -, hσ, -, hσT, hσm⟩ := hM
    have h1 : ((t : ℝ≥0) : ℝ≥0∞) ≤ (c'.state.strand k θ).life := (ENNReal.coe_le_coe.2 ht).trans hT'
    rw [hl.chart _ (N8_4Fin.half_pt.2 (f2.reg.gen.2.1 _ h1)), ← hσm t ⟨zero_le, ht⟩, N7_3Fin.trace_join hj, (N7_3Fin.map_facts hsub g.cont).2.2]
    refine Or.inr ⟨_, mem_segment f1.reg T ?_, rfl⟩
    rw [← hσT]; exact hσ.monotoneOn ⟨zero_le, ht⟩ ⟨zero_le, le_rfl⟩ ht

/-- **The right version**, for a countable set of plans. -/
theorem right_come {s : Side} {u : BoundaryPlan} (hk : flowing k) (hk2 : 2 < k) (hb : b.valid) (hU : (up u θ s).valid) (ha : b.permits k (up u θ s))
    (hθ : ∀ i ∈ u, i.θ < θ + π) (hm : 0 < m) (hF : ∀ y : ℝ, m ≤ y → y ∉ b.changes ∧ b.reading k θ .right y = -2) :
    ∃ (b' : Steps) (v : ℕ → BoundaryPlan), b'.valid ∧ b.law.map (targetField k m) = b'.law ∧ (∀ n, (up (v n) θ s).valid ∧ b'.permits k (up (v n) θ s)) ∧
      ∀ᵐ h ∂b.law, ∀ c q : ℝ, Arrives k b u θ s h m c q → ∃ n T y,
        (up (v n) θ s)[(Outward.atStage k b' (up (v n) θ s) (targetField k m h) n).index]? = some (foreverTurn θ s) ∧
        Come k θ m .left (Outward.atStage k b' (up (v n) θ s) (targetField k m h) n) T y q ((cu k b (up u θ s) h).part 0 c) := by
  have hl0 := N7_3Fin.lam_pos hk.1
  have hc0 : 0 < chi k := by
    have h1 := N72_7Fin.Fpl.lam_chi hk.1
    have h2 : 0 < 2 * π * chi k := by rw [← h1]; exact mul_pos hl0 (by linarith [hk.2])
    exact pos_of_mul_pos_right h2 (by positivity)
  let φ := θ + lam k * (k - 2) / chi k
  have hφ : (φ - θ) * chi k = lam k * (k - 2) := by
    show (θ + lam k * (k - 2) / chi k - θ) * chi k = _
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hc0.ne']
  have hφθ : θ < φ := lt_add_of_pos_right _ (div_pos (mul_pos hl0 (by linarith)) hc0)
  have hF' : Far k φ m b := fun y hy => ⟨(hF y hy).1, by
    have h1 := (hF y hy).2
    unfold Steps.reading at h1 ⊢
    simp only [Side.sign, one_mul] at h1 ⊢
    have h2 : b.value y + φ * chi k = (b.value y + θ * chi k) + lam k * (k - 2) := by linear_combination hφ
    rw [h2, add_div, mul_div_cancel_left₀ _ hl0.ne']; linarith⟩
  obtain ⟨b', hb', hlaw, hp, h0⟩ := Fde.initStep k φ m b hk hb hm hF'
  have key := fun n => sim_two (s := s) (u := u) N72_7Fin.Fot.Fck.testStep N72_7Fin.Fot.Fck.readStep flowStep Fde.walkStep hk hb hb' hm hlaw hU ha hθ
    (fun ψ hψ => hp ψ (by linarith)) h0 n
  choose v L p W K using key
  have hV := fun n => (K n).cv.valid hU
  have hper := fun n => (K n).cv.permits (s := s) ha hθ (fun ψ hψ => hp ψ (by linarith))
  refine ⟨b', v, hb', hlaw, fun n => ⟨hV n, hper n⟩, ?_⟩
  have hmt : AEMeasurable (targetField k m) b.law := (N33_1FinBd.measurable_targetField hm.ne').aemeasurable
  have a1 : ∀ᵐ h ∂b.law, ∀ n, Path k b' (up (v n) θ s) (targetField k m h) :=
    ae_all_iff.2 fun n => ae_of_ae_map hmt (by rw [hlaw]; exact ae_path hk hb' (hV n) (hper n))
  have a2 := ae_all_iff.2 fun n => fl_any hk hb hb' hm hlaw hU ha (hV n) (hper n) (K n).mp (K n).sim
  filter_upwards [ae_path hk hb hU ha, a1, a2, ae_all_iff.2 fun n => (K n).sim] with h e1 e2 e3 e4 c q hA
  obtain ⟨N, M, -, -, -, hs, hidx, hrun, T, y, f3, f4, f5, f6, f7⟩ := find_any hk hU hm e1 hA
  have hS := e4 M hs
  have hi : (up u θ s)[(Outward.atStage k b (up u θ s) h M).index]? = some (foreverTurn θ s) := by rw [hidx]; exact up_last
  have hend := hS.lnk.end_eq (((e2 M).st M).live hS.lnk.live').1.geo.inf
  obtain ⟨g1, g2⟩ := f6 _ hS.lnk.pe hend
  obtain ⟨T', y', h1⟩ := come_of hk hk2 hm hφ (e1.st M) ((e2 M).st M) hs hS.lnk hrun (e3 M hs _ hi hrun) hA.2.1 f3 g1 f4 f5 g2
  exact ⟨M, T', y', by rw [hS.idx, hidx, ← (K M).cv.len]; exact up_last, by rw [f7]; exact h1⟩

end IGBlueprint.Lib.N72_8Fin.Bkt
