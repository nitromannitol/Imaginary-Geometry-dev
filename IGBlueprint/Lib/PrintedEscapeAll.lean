import IGBlueprint.Lib.PrintedEscapeA
import IGBlueprint.Lib.PrintedEscapeTheorem
import IGBlueprint.Lib.PrintedEscapeEndAll

/-!
# A line of the plane field with a singularity leaves every bounded strip, for `κ < 4` and `α > -χ`

`planeLineEscapeAll`: a line started away from the singularity finally leaves every compact set which
does not contain the singularity. `PrintedEscapeTheorem` has the case `2 < κ`, `0 ≤ α`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N46_1
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N37_1Fin (angUp)

/-- **A followed path has bounded imaginary part where its real part is bounded.** -/
theorem ae_range_strip (p : Seed) (hp : p.good) (hk : flowing p.q)
    (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F)
    (φ : ℝ) (w : ℂ) :
    ∀ᵐ h ∂plaw p, ∀ b : ℝ → ℂ, Continuous b → (∀ t, Fl hk hG F φ w p h b t) →
      ∀ M : ℝ, ∃ K : ℝ, ∀ z ∈ closure (range b), |z.re| ≤ M → |z.im| ≤ K := by
  have hk4 := hk.2
  have h28 : N28_4Fin.Frozen28_2 := IGBlueprint.Lib.N28_2Proof.n28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  set v : ℝ := φ * p.σ with hv
  set T : Set ℝ := range (fun x : ℤ × ℤ => v + x.1 * period p.q + x.2 * p.r) with hT
  have hTc : T.Countable := countable_range _
  have hTr : ∀ t ∈ T, ∀ n : ℤ, t + n * p.r ∈ T := by
    rintro t ⟨x, rfl⟩ n
    exact ⟨(x.1, x.2 + n), by push_cast; ring⟩
  have hvT : ∀ n : ℤ, v + n * period p.q ∈ T := fun n => ⟨(n, 0), by simp⟩
  obtain ⟨Φ, hΦ⟩ := IGBlueprint.Lib.N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk4
  choose S hS using fun α => exists_smp hp hk4 hΦ α
  have h29 : Frozen29_2 := IGBlueprint.Lib.N29_2Closed.n29_2_of @h27 h28
  have hgrid := ae_grid h29 hp hk4 hΦ hS hTc hTr
  have hrule : ∀ᵐ h ∂plaw p, ∀ t ∈ T, Rule hk hG F φ w S h (ang p t) (idx p t) :=
    (ae_ball_iff hTc).2 fun t _ => ae_rule frozen27_3 h27 h28 hp hk hG hF hΦ hS φ w _ _
  filter_upwards [hgrid, hrule] with h G hR1
  intro b hb hfl M
  have hloc : ∀ t, LocArc (ex b) t := fun t => (hfl t).locArc
  have hR : ∀ t ∈ T, ∀ s u, pl p S h t s = b u → Con p.q (t - v) (ex (pl p S h t)) (ex b) s u := by
    intro t ht s u hst
    have h1 := hR1 t ht b u (hfl u) s hst
    rw [ang_idx hp hk4 t] at h1
    exact h1
  -- the path lies between two lines of merging heights
  obtain ⟨n, hn⟩ := strip (k := p.q) G (period_pos' hk) hvT hb hloc hR
  obtain ⟨K, hK⟩ := strip_bounded (G.line _ (hvT n)) (G.line _ (hvT (n + 1))) M
  exact ⟨K, fun z hz => hK z (closure_minimal hn (isClosed_closure.inter isClosed_closure) hz)⟩

/-- For `κ < 4` and `α > -χ`, almost surely the line from `exp u ≠ 0` has no limit point in the plane
other than `0`: in the logarithmic plane, the absolute value of its real part tends to infinity. -/
theorem planeLineEscapeAll (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk4 : p.q < 4) :
    ∀ᵐ h ∂(Background.plane p.r).law,
      Tendsto (fun t => |((offGraph (.plane p.r) p u v h).u t).re|) atTop atTop := by
  have hk : flowing p.q := ⟨hp.1, hk4⟩
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have h28 : N28_4Fin.Frozen28_2 := IGBlueprint.Lib.N28_2Proof.n28_2
  have h29 : N29_11Fin.Frozen29_2 := IGBlueprint.Lib.N29_2Closed.n29_2_of @h27 h28
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 h28 hk
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hk) hk.2
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ * (sd p.q).σ = v := ⟨v / (sd p.q).σ, div_mul_cancel₀ v hσ⟩
  have hb : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, N21_2.seed_r_pos hp⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  obtain ⟨Φ, hΦ⟩ := IGBlueprint.Lib.N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk4
  choose S hS using fun α => exists_smp hp hk4 hΦ α
  set w := Complex.exp u with hw
  set D : Set ℂ := dyadicSeeds ⊤ ∪ range (sk w) with hD
  have hDc : D.Countable := N31_2Fin.dy_countable.union (countable_range _)
  set Q' : PlaneField → Prop := fun g =>
    World p.q (rays F (π / 2) g) (rays F (-π / 2) g) D ∧
    ∃ c T, Full (rays F (π / 2) g) (rays F (-π / 2) g) D c T with hQ'def
  have hQ' : ∀ᵐ g ∂plaw (sd p.q), Q' g := by
    filter_upwards [N32_2Fin.good_ae N32_2Fin.gapStep N32_2Fin.lineStep N32_2Fin.fillStep
      N32_2Fin.clockStep N32_2Fin.nullStep N32_2Fin.areaStep hk hF (S := D) subset_union_left hDc]
      with g hg
    exact ⟨hg.1, hg.2⟩
  set c : ℝ := (π / 2 - φ) * (sd p.q).σ with hc
  set Q : PlaneField → Prop := fun g => Q' (shift g (-c)) with hQdef
  have hQ : ∀ᵐ g ∂plaw (sd p.q), (Gd hk hG F φ w g ∧ ∀ i s, ln F φ (sk w i) g s ≠ 0) ∧ Q g := by
    have hcongr : ∀ g g', fieldCongr (sd p.q).r g g' → Q' g → Q' g' := by
      rintro g _ ⟨m, rfl⟩ hg
      simp only [hQ'def] at hg ⊢
      rw [N32_3Fin.rays_shift hk, N32_3Fin.rays_shift hk]
      exact hg
    have h3 := N53_1Fin.plaw_raise (good hk) hcongr hQ' (-c)
    have h4 : ∀ᵐ g ∂plaw (sd p.q), Gd hk hG F φ w g ∧ ∀ i s, ln F φ (sk w i) g s ≠ 0 :=
      (ae_gd frozen27_3 frozen27_5 h28 hk hG hF φ w).and
        (ae_all_iff.2 fun i => ae_ray_ne hk hF φ (sk w i) 0)
    exact h4.and h3
  have htwo : ∀ᵐ H ∂plaw p, ∀ i : ℤ, ∀ L : Lab, L.ok ⊤ → ∃ g,
      Two hk hG F (angUp p φ i) φ w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun i => ae_lift hk hp (fits_conic hp)
      (ae_two frozen27_3 frozen27_5 h28 hk hG hF (angUp p φ i) φ w)
  -- turns of a height which does not merge with the lines of the path
  have hσp : 0 < p.σ := σ_pos hp hk4
  set B : Set ℝ := range fun x : ℤ × ℤ => (x.1 * period p.q + φ * p.σ - x.2 * p.r) / p.σ with hB
  obtain ⟨θ, hθB⟩ := ((countable_range _ : B.Countable).dense_compl ℝ).nonempty
  have hgen : ∀ n m : ℤ, θ * p.σ + m * p.r - φ * p.σ ≠ n * period p.q := by
    intro n m h
    refine hθB ⟨(n, m), ?_⟩
    rw [div_eq_iff hσp.ne']
    linarith
  have hpln := ae_pln frozen27_3 frozen27_5 h28 h29 hp hk hG hF hΦ hS φ θ w
  have h1 := part_one frozen27_3 frozen27_5 h28 hp hk.2 hb (u := u) v trivial
  filter_upwards [h1.2, ae_gh frozen27_3 frozen27_5 h28 hp hk hb hG hF φ w,
    ae_range_strip p hp hk hG hF φ w, ae_crossing_arcs p hp hk hG φ w Q hQ, htwo, hpln,
    ae_no_tail_loopAll hp hk4 hk hb hG hF u v φ hφ] with h h2 h3 h4 h5 h6 h7 h8
  set a := offGraph (.plane p.r) p u v h with ha
  set z := a.u with hz
  have hzc : Continuous z := h2.1.1.1
  have hfl : ∀ t > 0, Fl hk hG F φ w p h z t := fun t ht => fl_of_cont hφ h3 h2.1 ht
  have nl : ∀ q : ℂ, q ≠ 0 → ¬Tendsto (fun r => Complex.exp (z r)) atTop (𝓝 q) := fun q hq =>
    h2.1.1.2.2.2.2 q ⟨trivial, hq⟩
  by_contra hcon
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ N : ℝ, ∃ t ≥ N, |(z t).re| < M := by
    rw [tendsto_atTop_atTop] at hcon
    push Not at hcon
    exact hcon
  -- bounded strips
  have hexp : StrictMono fun x : ℝ => 1 + Real.exp x := fun a b hab => by simpa using hab
  have hbf : ∀ x, Fl hk hG F φ w p h (fun x => z (1 + Real.exp x)) x := fun x =>
    fl_comp (c := fun x => 1 + Real.exp x) (continuous_const.add Real.continuous_exp) hexp
      (hfl _ (add_pos one_pos (Real.exp_pos _)))
  have hT1 := h4 _ (hzc.comp (continuous_const.add Real.continuous_exp)) hbf
  set T : ℝ := 2 with hTdef
  have hTb : ∀ M : ℝ, ∃ K : ℝ, ∀ t ≥ T, |(z t).re| ≤ M → |(z t).im| ≤ K := by
    intro M
    obtain ⟨K, hK⟩ := hT1 M
    refine ⟨K, fun t ht => hK (z t) (subset_closure ?_)⟩
    have h9 : 0 < t - 1 := by
      have : (2 : ℝ) ≤ t := ht
      linarith
    refine ⟨Real.log (t - 1), ?_⟩
    show z (1 + Real.exp (Real.log (t - 1))) = z t
    rw [Real.exp_log h9, add_sub_cancel]
  obtain ⟨K1, hK1⟩ := hTb M
  -- a limit point
  have hsel : ∀ n : ℕ, ∃ t ≥ max T n, |(z t).re| < M := fun n => hM _
  choose tn htn hre using hsel
  have hbd : ∀ n, z (tn n) ∈ Metric.closedBall (0 : ℂ) (M + K1) := by
    intro n
    have h9 := hK1 (tn n) ((le_max_left _ _).trans (htn n)) (hre n).le
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hre n).le h9)
  obtain ⟨z0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  have htni : Tendsto (fun n => tn (ψ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.cast_le.2 (hψ.id_le n) |>.trans (le_max_right T _)).trans
      (htn (ψ n))) tendsto_natCast_atTop_atTop
  have hnl : ¬Tendsto z atTop (𝓝 z0) := fun h9 =>
    nl (Complex.exp z0) (Complex.exp_ne_zero _) ((Complex.continuous_exp.tendsto _).comp h9)
  obtain ⟨ρ0, hρ0, hfar⟩ : ∃ ρ0 > 0, ∀ N : ℝ, ∃ t ≥ N, ρ0 ≤ ‖z t - z0‖ := by
    rw [Metric.tendsto_atTop] at hnl
    push Not at hnl
    obtain ⟨e, he, h9⟩ := hnl
    refine ⟨e, he, fun N => ?_⟩
    obtain ⟨t, ht, h10⟩ := h9 N
    exact ⟨t, ht, by rwa [dist_eq_norm] at h10⟩
  set ρ := min (ρ0 / 2) (1 / 16) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ1 : ρ ≤ 1 / 16 := min_le_right _ _
  have hρ2 : 2 * ρ ≤ ρ0 := by linarith [min_le_left (ρ0 / 2) (1 / 16 : ℝ)]
  have hin : ∀ N : ℝ, ∃ t > N, ‖z t - z0‖ ≤ ρ := by
    intro N
    obtain ⟨n, h9, h10⟩ := ((htni.eventually_gt_atTop N).and
      ((Metric.tendsto_nhds.1 hlim) ρ hρ)).exists
    exact ⟨_, h9, by rw [← dist_eq_norm]; exact h10.le⟩
  have hout : ∀ N : ℝ, ∃ t > N, 2 * ρ ≤ ‖z t - z0‖ := by
    intro N
    obtain ⟨t, ht, h9⟩ := hfar (N + 1)
    exact ⟨t, by linarith, hρ2.trans h9⟩
  -- the arcs and the loop
  obtain ⟨g, -, hq, j, α, β, an, bn, hab, hsep, hαβ, hends, hdist, harc, htime⟩ :=
    h5 z hzc hfl z0 ρ 0 hρ hρ1 le_rfl hin hout
  obtain ⟨W, cr, Tm, hFull⟩ := hq
  have hcφ : φ + c / (sd p.q).σ = π / 2 := by
    rw [hc, mul_div_cancel_right₀ _ hσ]; ring
  obtain ⟨l, τ, τpos, s, -, χ, lc, lper, χc, χm, lz, lfl, lco⟩ :=
    loop_of_arcs (z := z) hzc hfl (fun r _ => nl _ (Complex.exp_ne_zero _)) (g := g) (c := c) hcφ
      (S := D) (dense_dy.mono subset_union_left) (cr := cr) (Tm := Tm) W hFull
      (fun n => rs (j n)) (fun n => Or.inr ⟨j n + 1, rfl⟩) hρ hρ1 le_rfl α β an bn hab hsep hαβ
      hends hdist harc htime
  have O : LoopAll hk hG F φ w h Φ S l τ :=
    { good := hp, cont := lc, per := lper, pos := τpos, fl := lfl, co := lco,
      two := h6, pln := ⟨θ, hgen, h7⟩ }
  exact h8 Φ S l τ O s χ χc χm lz

/-- The statement `PlaneLineEscapeStmt` of `PrintedEscapeA`, the case `κ ≤ 2`, `0 ≤ α`. -/
theorem planeLineEscapeLow : IGBlueprint.PrintedIV.PlaneLineEscapeStmt :=
  fun p u v hp hk _ => planeLineEscapeAll p u v hp (hk.trans_lt (by norm_num))

end IGBlueprint.Lib.PrintedEscape

#print axioms IGBlueprint.Lib.PrintedEscape.planeLineEscapeAll
#print axioms IGBlueprint.Lib.PrintedEscape.planeLineEscapeLow
