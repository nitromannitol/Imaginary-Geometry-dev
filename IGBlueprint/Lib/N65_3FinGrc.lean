import IGBlueprint.Lib.N65_3FinGch
import IGBlueprint.Lib.N65_3FinGft
import IGBlueprint.Lib.N65_3FinMet

/-!
# Node 65.3: the receiver at the far contact of the last chord

`big_rdg`: the field of the last chord is the original field in the chart `big`. `word_read`: the weight beyond the far corner is `k - 4`.
`far_backed`: at a point beyond the far corner the last chord comes, along the listed ray `Q`, to the old bank `P` which runs towards the root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_8Fin (Carried mem_rim real_mem_rim)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd nlyr Rdg)
open IGBlueprint.Lib.N64_3Fin (outChart outLift chartStep)

/-- **The field of a copy** is the original field in the chart `big`. -/
theorem big_rdg {d : Fusion} (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam)
    (hk : a.k = dual d.K) (hh : a.h = shift (Fusion.unsigned d) (-(π * chi (dual d.K)))) (j : ℕ) :
    Rdg (chi (dual d.K)) a.θ (localCoord (big d a j)) (nlyr a j) (originalField d) := by
  obtain ⟨-, -, -, -, c5, c6, c7, -, c9⟩ := chartStep d hC
  set F := localCoord (outChart d) with hF
  have hFpt : ∀ z ∈ H, outChart d (pt z) = pt (F z) := fun z hz => (N59_1Fin.half_val (c6 ⟨_, ⟨z, hz, rfl⟩, rfl⟩)).symm
  have F1 : DifferentiableOn ℂ F H := fun z hz => (c5.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hFpt z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have F2 : InjOn F H := fun z hz w hw e => N65_3Fin_pt (c5.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by rw [hFpt z hz, hFpt w hw, e]))
  have F3 : MapsTo F H H := fun z hz => by
    obtain ⟨w, hw, e⟩ := c6 ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hFpt z hz] at e
    exact N65_3Fin_pt e ▸ hw
  have r1 := N63_3Fin.nlyr_rdg S j
  rw [hk] at r1
  have r2 : Rdg (chi (dual d.K)) 0 F a.h (originalField d) :=
    ⟨F1, F2, F3, _, c7, by rw [zero_mul, N25_2Pin.shift_zero, hh, c9]; rfl⟩
  have r3 := r1.comp r2
  rw [add_zero] at r3
  refine r3.congr fun z hz => ?_
  show value (outChart d (nmap a j (pt z))) = value (outChart d (pt (localCoord (nmap a j) z)))
  rw [← (N63_3Fin.nmap_pt S j hz).1]

/-- **The weight beyond the far corner.** -/
theorem word_read {a : Arrival} (hw : 0 < a.width) {σ : Side} (hc : a.chosen = σ.opp) {q : ℝ} (hq : ∀ v > a.width, (a.word a.turns).cum .left v = q)
    {x₀ r : ℝ} (hr : 0 < r) (hx : ∀ x ∈ Icc (x₀ - r) (x₀ + r), a.chosen.sign * x < -a.width) :
    OpenReading (nwrd a a.turns) σ (Ioo (x₀ - r) (x₀ + r)) q := by
  have h1 : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), a.width < σ.sign * x := fun x h => by
    have := hx x (Ioo_subset_Icc_self h)
    rw [hc, N64_4Fin.opp_sign] at this; linarith
  refine ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun x h => hw.trans (h1 x h), fun x h => ?_⟩
  have h2 := h1 x h
  have h3 : |x| = σ.sign * x := by
    have h0 : 0 < σ.sign * x := hw.trans h2
    cases σ
    · simp only [Side.sign] at h0 ⊢; rw [abs_of_neg (by linarith)]; ring
    · simp only [Side.sign, one_mul] at h0 ⊢; exact abs_of_pos h0
  rw [h3]
  unfold nwrd
  rw [hc]
  cases σ with
  | left => exact hq _ h2
  | right => exact (N5_4.cum_swap _ _ _).trans (hq _ h2)

/-- **The backward wall at a point beyond the far corner.** -/
theorem far_backed {d : Fusion} (hC : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam)
    (hk : a.k = dual d.K) (hh : a.h = shift (Fusion.unsigned d) (-(π * chi (dual d.K)))) {σ : Side} (hθ : a.θ = σ.θ) (hc : a.chosen = σ.opp)
    (hq : ∀ v > a.width, (a.word a.turns).cum .left v = dual d.K - 4) {X : Stage} (hX : X.path = nrun a a.turns) {P Q : Passage} {x₀ δ : ℝ} {b : ℝ → ℝ}
    (hx₀ : a.chosen.sign * x₀ < -a.width) (hL : Land hWin (localCoord (outChart d)) (outLift d) (outv a x₀) δ)
    (hW : Wall (localCoord (outChart d)) P σ (outv a x₀) δ b) (hin : outChart d (realPt (outv a x₀)) ∈ half)
    {p T : ℝ} (hp : 0 ≤ p) (hpT : p < T) (hT : T < 1) (hrun : (nrun a a.turns).run T = realPt x₀) (hhalf : ∀ r ∈ Ico p T, (nrun a a.turns).run r ∈ half)
    {ω : ℝ → ℝ} (o1 : ContinuousOn ω (Icc p T)) (o2 : StrictMonoOn ω (Icc p T))
    (o3 : ∀ r ∈ Icc p T, ω r ∈ Q.I ∧ pt (Q.pos (ω r)) = big d a a.turns ((nrun a a.turns).run r)) :
    ∃ R : Receiver, R.s = σ ∧ Backed (dual d.K) σ.θ (originalField d) ⟨nwrd a a.turns, fun _ => 0, nlyr a a.turns, X⟩ P Q R (b (outv a x₀)) (ω T) := by
  set N := a.turns with hN
  have hw := N62_7Fin.width_pos S
  have B := big_ok hC S N
  have Rd := big_rdg hC S hk hh N
  obtain ⟨A, hA, eA⟩ := Rd.ex
  obtain ⟨-, -, -, c4, c5, c6, -⟩ := chartStep d hC
  have hoc := outv_cont S
  -- the radius
  have e1 : ∀ᶠ x in 𝓝 x₀, a.chosen.sign * x < -a.width := (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds hx₀)
  have e2 : ∀ᶠ x in 𝓝 x₀, outv a x ∈ Ioo (outv a x₀ - δ) (outv a x₀ + δ) :=
    hoc.continuousAt.eventually (Ioo_mem_nhds (by linarith [hL.pos]) (by linarith [hL.pos]))
  have e3 : ∀ᶠ x in 𝓝 x₀, outChart d (realPt (outv a x)) ∈ half := by
    have h1 : Continuous fun x : ℝ => outChart d (realPt (outv a x)) :=
      c4.comp_continuous (N64_4Fin.realPt_cont.comp hoc) fun x => Slit.realPt_closure _
    exact h1.continuousAt.eventually (N17_2Far.isOpen_half.mem_nhds hin)
  obtain ⟨r₁, hr₁, h4⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  set r := r₁ / 2 with hrd
  have hr : 0 < r := by linarith
  have h5 : ∀ x ∈ Icc (x₀ - r) (x₀ + r), a.chosen.sign * x < -a.width ∧ outv a x ∈ Ioo (outv a x₀ - δ) (outv a x₀ + δ) ∧ outChart d (realPt (outv a x)) ∈ half :=
    fun x hx => h4 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hbase : Ioo (x₀ - r) (x₀ + r) ⊆ Icc (x₀ - r) (x₀ + r) := Ioo_subset_Icc_self
  let R : Receiver := ⟨x₀, r, σ, big d a N, A⟩
  have hreal : ∀ x ∈ Icc (x₀ - r) (x₀ + r), big d a N (realPt x) = outChart d (realPt (outv a x)) := fun x hx =>
    congrArg (outChart d) (outv_eq S (h5 x hx).1)
  have hmap : MapsTo R.F R.rim half := fun q hq => by
    rcases rim_cases hq with h | ⟨x, hx, rfl⟩
    · exact B.maps h
    · show big d a N (realPt x) ∈ half
      rw [hreal x hx]; exact (h5 x hx).2.2
  have hval : ∀ q ∈ R.rim, ∃ z ∈ near (outv a x₀) δ, nmap a N q = pt z := fun q hq => by
    rcases rim_cases hq with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨_, .inl (N63_3Fin.nmap_pt S N hz).2, (N63_3Fin.nmap_pt S N hz).1⟩
    · exact ⟨_, .inr ⟨outv a x, (h5 x hx).2.1, rfl⟩, outv_eq S (h5 x hx).1⟩
  have hinj : InjOn R.F R.rim := fun q hq q' hq' e => by
    refine far_inj S (d := R) (fun x hx => (h5 x hx).1) hq hq' ?_
    obtain ⟨z, hz, ez⟩ := hval q hq
    obtain ⟨z', hz', ez'⟩ := hval q' hq'
    have e' : outChart d (nmap a N q) = outChart d (nmap a N q') := e
    rw [ez, ez'] at e' ⊢
    exact congrArg pt (hL.inj hz hz' (congrArg value e'))
  have hcapH : points R.cap ⊆ H := fun z hz => by rw [N62_8Fin.cap_points] at hz; exact hz.1
  refine ⟨R, rfl, hr, word_read hw hc hq hr fun x hx => (h5 x hx).1, B.cont.mono rim_cl, hinj, Rd.hol.mono hcapH, ?_, ⟨?_, ?_⟩, x₀, ?_, b ∘ outv a, rfl, ?_, ?_, ?_,
    T, ⟨hp.trans_lt hpT, hT⟩, by rw [show (HeldStage.X _).path = _ from hX]; exact hrun, ?_⟩
  · exact ⟨hA.1.mono hcapH, fun z hz => hA.2 z (hcapH hz)⟩
  · intro q hq
    obtain ⟨z, hz, e⟩ := hmap hq
    exact ⟨z, N7_3Fin.points_hWin ▸ hz, e⟩
  · show restrictField R.cap (nlyr a N) = _
    rw [eA, hθ]
    exact N27_5FinHR.restrict_pull (B := hWin) (fun z hz => by show z ∈ points hWin; rw [N7_3Fin.points_hWin]; exact hcapH hz) (N7_3Fin.points_hWin ▸ Rd.hol) (N7_3Fin.points_hWin ▸ Rd.inj) (N7_3Fin.points_hWin ▸ Rd.maps)
      (N7_3Fin.points_hWin ▸ continuousOn_const.mul hA.1) _
  · exact ⟨by show x₀ - r < x₀; linarith, by show x₀ < x₀ + r; linarith⟩
  · exact hW.cont.comp hoc.continuousOn fun x hx => (h5 x (hbase hx)).2.1
  · intro x hx y hy hxy
    exact hW.mono (h5 x (hbase hx)).2.1 (h5 y (hbase hy)).2.1 (outv_mono S (h5 x (hbase hx)).1 (h5 y (hbase hy)).1 hxy)
  · intro x hx
    obtain ⟨h6, h7⟩ := hW.mem _ (h5 x (hbase hx)).2.1
    refine ⟨h6, ?_⟩
    show big d a N (realPt x) = pt (P.pos (b (outv a x)))
    rw [← h7, hreal x (hbase hx)]
    exact (N59_1Fin.half_val (h5 x (hbase hx)).2.2).symm
  -- the arc
  · have hv : ContinuousAt (fun t => value ((nrun a N).run t)) T := by
      have c1 : ContinuousAt value ((nrun a N).run T) := N4_5.continuousAt_value (by rw [hrun]; exact N64_4Fin.realPt_ne_pole _)
      exact c1.comp (f := (nrun a N).run) (N17_2Window.continuous_run _).continuousAt
    obtain ⟨ε, hε, h6⟩ := Metric.continuousAt_iff.1 hv r hr
    have hs : max p (T - ε / 2) ∈ Ico p T := ⟨le_max_left _ _, max_lt hpT (by linarith)⟩
    have hsub : Icc (max p (T - ε / 2)) T ⊆ Icc p T := Icc_subset_Icc_left (le_max_left _ _)
    refine ⟨max p (T - ε / 2), ⟨hp.trans hs.1, hs.2⟩, ω, rfl, o1.mono hsub, o2.mono hsub, fun q hq => ?_⟩
    obtain ⟨h7, h8⟩ := o3 q (hsub hq)
    show X.path.run q ∈ R.rim ∧ _ ∧ R.F (X.path.run q) = _
    rw [hX]
    refine ⟨?_, h7, h8.symm⟩
    rcases hq.2.lt_or_eq with h | h
    · obtain ⟨z, hz, e⟩ := hhalf q ⟨(hsub hq).1, h⟩
      have h9 := h6 (x := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right p (T - ε / 2)).trans hq.1])
      rw [hrun, ← e, dist_eq_norm] at h9
      rw [← e]
      exact mem_rim (d := R) hr (le_of_lt hz) h9.le
    · rw [h, hrun]; exact real_mem_rim (d := R) ⟨by show x₀ - r ≤ x₀; linarith, by show x₀ ≤ x₀ + r; linarith⟩ hr

end IGBlueprint.Lib.N65_3Fin
