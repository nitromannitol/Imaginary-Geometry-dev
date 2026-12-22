import IGBlueprint.Lib.N9_4FinRlim
import IGBlueprint.Lib.N9_4FinPair
import IGBlueprint.Lib.N9_4FinWk

/-!
# Node 9.4: the pocket of a middle path depends continuously on the path

`pocket_lim`: when middle paths converge, the normalized charts of their side pockets converge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N8_1Fin (CC cc_aff CC.inv)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem ray_chord (s : Side) : halfChord (alongRay s) := by
  have h := last_alongRay s
  refine ⟨h.walk.start, h.fin, h.walk.sub⟩

theorem ray_open_trace (s : Side) : (alongRay s).openTrace = s.physicalRay := by
  rw [openTrace_simple (alongRay_simple s), alongRay_trace, (ray_chord s).1, (ray_chord s).2.1]
  ext p
  constructor
  · rintro ⟨rfl | ⟨x, hx, rfl⟩, h⟩
    · exact (h (Or.inr rfl)).elim
    · refine ⟨x, show 0 < s.sign * x from lt_of_le_of_ne hx fun e => h (Or.inl ?_), rfl⟩
      have : x = 0 := by
        rcases mul_eq_zero.1 e.symm with h1 | h1
        · exact absurd h1 (by cases s <;> norm_num [Side.sign])
        · exact h1
      rw [this, realPt_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Or.inr ⟨x, show 0 ≤ s.sign * x from le_of_lt hx, rfl⟩, ?_⟩
    rintro (h | h)
    · rw [← realPt_zero] at h
      rw [realPt_inj h] at hx
      simp [Side.ray] at hx
    · exact OnePoint.coe_ne_infty _ h

/-- The two boundary chords of the pocket on the side `s`. -/
def sidePair (s : Side) (M : Curve) : Curve × Curve := s.select (alongRay s, M) (M, alongRay s)

theorem middle_ray_meet {M : Curve} (hM : Middle M) (s : Side) {p : Sph} (h1 : p ∈ (alongRay s).trace)
    (h2 : p ∈ M.trace) : p = pt 0 ∨ p = pole := by
  rcases trace_split _ h1 with h | h | h
  · rw [ray_open_trace] at h
    exact (ray_not_middle hM s h h2).elim
  · exact Or.inl (h.trans (ray_chord s).1)
  · exact Or.inr (h.trans (ray_chord s).2.1)

theorem side_pr {M : Curve} (hM : Middle M) (s : Side) : Pr (sidePair s M).1 (sidePair s M).2 := by
  cases s
  · exact ⟨ray_chord _, alongRay_simple _, hM.1, hM.2.1, fun p h1 h2 => middle_ray_meet hM _ h1 h2⟩
  · exact ⟨hM.1, hM.2.1, ray_chord _, alongRay_simple _, fun p h1 h2 => middle_ray_meet hM _ h2 h1⟩

theorem side_btw {M : Curve} (hM : Middle M) (s : Side) :
    Btw (sidePair s M).1 (sidePair s M).2 (incident M s.sign).chart := by
  have h := middle_opp hM s
  have h1 : bank (incident M s.sign).chart s = s.physicalRay := by
    have := h.base
    rwa [Pocket.base, h.side, opp_opp'] at this
  have h2 := S1.bank_opp h
  cases s
  · exact ⟨h.emb, h.ends.1, by rw [h1]; exact (ray_open_trace _).symm, h2⟩
  · exact ⟨h.emb, h.ends.1, h2, by rw [h1]; exact (ray_open_trace _).symm⟩

theorem side_norm {M : Curve} (hM : Middle M) (s : Side) :
    (incident M s.sign).chart (realPt s.sign) = realPt s.sign := by
  have h := middle_opp hM s
  have h1 : N9_8.ispec M s.sign (incident M s.sign) := N9_8.incident_spec
    (N6_6Pocket.exists_ispec hM.2.1 hM.1.1 hM.1.2.1 hM.1.2.2
      (ray_not_middle hM s ⟨s.sign, by show 0 < s.sign * s.sign; rw [sign_sq]; exact one_pos, rfl⟩))
  have h2 := h1.2.2.1
  rwa [h.side, opp_opp'] at h2

/-- Half balls at the avoided ray lie in the pocket. -/
theorem near_ball {s : Side} {A : Curve} {r : Pocket} (h : Side1 s A r) {v : ℝ} (hv : s.sign * v < 0)
    {ε : ℝ} (hε : 0 < ε) (hεA : ball (v : ℂ) ε ⊆ A.finiteTraceᶜ) :
    ball (v : ℂ) ε ∩ H ⊆ points r.dom := by
  have hvb : realPt v ∈ r.base := by rw [h.base]; exact mem_opp.2 hv
  obtain ⟨z₀, hz₀, hz₀i, hz₀d⟩ := N14_1.pocket_near_base h.chord hvb ε hε
  obtain ⟨z, -, e⟩ := h.chord.2.2.2.1
  have h6 : IsPreconnected (ball (v : ℂ) ε ∩ H) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have h7 := h6.subset_connectedComponentIn (F := H \ A.finiteTrace) ⟨hz₀, hz₀i⟩
    fun w hw => ⟨hw.2, hεA hw.1⟩
  rw [e] at hz₀d ⊢
  rwa [← connectedComponentIn_eq hz₀d] at h7

/-- Curves near `a` avoid a compact set that `a` avoids. -/
theorem miss_compact {c : ℕ → Curve} {a : Curve} (h : Tendsto c atTop (𝓝 a)) {K : Set Sph}
    (hK : IsCompact K) (hd : Disjoint a.trace K) : ∀ᶠ n in atTop, Disjoint (c n).trace K := by
  obtain ⟨e, he⟩ := rep_close h
  have hc : IsCompact a.trace := by rw [← range_rep]; exact isCompact_range a.rep.continuous
  obtain ⟨δ, hδ, h1⟩ := Metric.exists_pos_forall_lt_edist hc hK.isClosed hd
  filter_upwards [he δ hδ] with n hn
  refine disjoint_left.2 fun p hp hpK => ?_
  rw [← range_rpar (c n) (e n)] at hp
  obtain ⟨t, rfl⟩ := hp
  have h2 := h1 _ (N17_2Chart.rep_mem_trace a t) _ hpK
  rw [edist_nndist, ENNReal.coe_lt_coe] at h2
  have h3 : (δ : ℝ) < dist (a.rep t) (rpar (c n) (e n) t) := by exact_mod_cast h2
  have h4 := hn t
  rw [dist_comm] at h3
  exact absurd h4 (not_lt.2 h3.le)

/-- **The normalized pocket charts converge.** -/
theorem pocket_lim {M : ℕ → Curve} {M' : Curve} (tM : Tendsto M atTop (𝓝 M')) (hM : ∀ n, Middle (M n))
    (hM' : Middle M') (s : Side) :
    CC (fun n => (incident (M n) s.sign).chart) (incident M' s.sign).chart := by
  set f := fun n => (incident (M n) s.sign).chart with hf
  set f' := (incident M' s.sign).chart with hf'
  have hB := fun n => side_btw (hM n) s
  have hB' := side_btw hM' s
  have hss : s.sign * s.sign = 1 := sign_sq s
  have hvM : realPt s.sign ∉ M'.trace :=
    ray_not_middle hM' s ⟨s.sign, by show 0 < s.sign * s.sign; rw [hss]; exact one_pos, rfl⟩
  have hvo : s.opp.sign * s.sign < 0 := by rw [sign_opp]; linarith
  -- a common base point
  obtain ⟨ε, hε, hεA⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((N9_8.isClosed_finiteTrace M').isOpen_compl.mem_nhds (show (s.sign : ℂ) ∈ (M'.finiteTrace)ᶜ from hvM))
  set w' : ℂ := (s.sign : ℂ) + (ε / 2 : ℝ) * Complex.I with hw'
  have hw0 : 0 < w'.im := by simp [hw', hε]
  have hwb : w' ∈ ball (s.sign : ℂ) ε := by
    rw [mem_ball, dist_eq_norm, hw', add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hin : ∀ {N : Curve} (hN : Middle N), ball (s.sign : ℂ) ε ⊆ N.finiteTraceᶜ →
      pt w' ∈ (incident N s.sign).chart '' half := fun {N} hN hb => by
    rw [(middle_opp hN s).image]
    exact ⟨w', near_ball (middle_opp hN s) hvo hε hb ⟨hwb, hw0⟩, rfl⟩
  have hmem' : pt w' ∈ f' '' half := hin hM' (ball_subset_closedBall.trans hεA)
  have hev : ∀ᶠ n in atTop, pt w' ∈ f n '' half := by
    have h1 : Disjoint M'.trace (pt '' closedBall (s.sign : ℂ) ε) := by
      refine disjoint_left.2 ?_
      rintro _ hp ⟨z, hz, rfl⟩
      exact hεA hz hp
    filter_upwards [miss_compact tM ((isCompact_closedBall _ _).image OnePoint.continuous_coe) h1] with n hn
    exact hin (hM n) fun z hz hzM => disjoint_left.1 hn hzM ⟨z, ball_subset_closedBall hz, rfl⟩
  have hex : ∀ n, ∃ w : ℂ, 0 < w.im ∧ pt w ∈ f n '' half := fun n => by
    have hi : pt Complex.I ∈ half := ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
    obtain ⟨w, h1, h2⟩ := (hB n).emb.up hi
    exact ⟨w, h1, by rw [h2]; exact ⟨_, hi, rfl⟩⟩
  choose v hv hv' using hex
  classical
  set w : ℕ → ℂ := fun n => if pt w' ∈ f n '' half then w' else v n with hwd
  have hwl : Tendsto w atTop (𝓝 w') := tendsto_const_nhds.congr' (hev.mono fun n hn => by
    show w' = if pt w' ∈ f n '' half then w' else v n
    rw [ite_eq_left hn])
  have hwi : ∀ n, 0 < (w n).im ∧ pt (w n) ∈ f n '' half := fun n => by
    show 0 < (if pt w' ∈ f n '' half then w' else v n).im ∧ pt (if _ then w' else v n) ∈ _
    split_ifs with h
    · exact ⟨hw0, h⟩
    · exact ⟨hv n, hv' n⟩
  have hc1 : Tendsto (fun n => (sidePair s (M n)).1) atTop (𝓝 (sidePair s M').1) := by
    cases s
    · exact tendsto_const_nhds
    · exact tM
  have hc2 : Tendsto (fun n => (sidePair s (M n)).2) atTop (𝓝 (sidePair s M').2) := by
    cases s
    · exact tM
    · exact tendsto_const_nhds
  obtain ⟨a, ha, b, hb, hcc⟩ := pair_lim hc1 hc2 (fun n => side_pr (hM n) s) (side_pr hM' s) hB hB'
    (fun n => (hwi n).1) hw0 hwl (fun n => (hwi n).2) hmem'
  -- the scales converge
  have haff : ∀ (c x : ℝ), N17_2Chart.aff c 0 (realPt x) = realPt (c * x) := fun c x => by
    show N17_2Chart.aff c 0 (pt (x : ℂ)) = pt ((c * x : ℝ) : ℂ)
    rw [N17_2Chart.aff_pt]; push_cast; simp
  have q1 : Tendsto (fun n => realPt ((a n)⁻¹ * s.sign)) atTop (𝓝 (realPt (b⁻¹ * s.sign))) := by
    refine hcc.inv (hB'.emb.comp (Emb.aff hb 0)).inj (fun n => realPt_mem _) (realPt_mem _) ?_
    have e1 : ∀ n, (f n ∘ N17_2Chart.aff (a n) 0) (realPt ((a n)⁻¹ * s.sign)) = realPt s.sign := fun n => by
      rw [Function.comp_apply, haff, mul_inv_cancel_left₀ (ha n).ne']
      exact side_norm (hM n) s
    have e2 : (f' ∘ N17_2Chart.aff b 0) (realPt (b⁻¹ * s.sign)) = realPt s.sign := by
      rw [Function.comp_apply, haff, mul_inv_cancel_left₀ hb.ne']
      exact side_norm hM' s
    show Tendsto (fun n => (f n ∘ N17_2Chart.aff (a n) 0) (realPt ((a n)⁻¹ * s.sign))) atTop
      (𝓝 ((f' ∘ N17_2Chart.aff b 0) (realPt (b⁻¹ * s.sign))))
    rw [e2, funext e1]
    exact tendsto_const_nhds
  have q2 : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 b⁻¹) := by
    have h3 := (N8_1Fin.tendsto_realPt q1).mul_const s.sign
    simp only [mul_assoc, hss, mul_one] at h3
    exact h3
  have hcc2 := hcc.comp (cc_aff q2 (tendsto_const_nhds (x := (0 : ℝ))) (inv_pos.2 hb))
    (fun n => N17_2Chart.mapsTo_aff (inv_pos.2 (ha n)) 0) (N17_2Chart.mapsTo_aff (inv_pos.2 hb) 0)
  have hid : ∀ {g : SphereMap} {c : ℝ}, 0 < c →
      (g ∘ N17_2Chart.aff c 0) ∘ N17_2Chart.aff c⁻¹ 0 = g := by
    intro g c hc
    funext p
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show g (N17_2Chart.aff c 0 (N17_2Chart.aff c⁻¹ 0 (pt z))) = g (pt z)
      rw [N17_2Chart.aff_pt, N17_2Chart.aff_pt]
      congr 2
      push_cast
      field_simp
      ring
  rw [hid hb] at hcc2
  exact hcc2.congr (.of_forall fun n => by rw [hid (ha n)]; exact fun _ _ => rfl) fun _ _ => rfl

end IGBlueprint.Lib.N9_4Fin
