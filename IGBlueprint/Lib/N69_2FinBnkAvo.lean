import IGBlueprint.Lib.N69_2FinBnkSkp
import IGBlueprint.Lib.N69_2FinBnkTrk

/-!
# Node 69.2, `BankStep`: a walk avoids a real point

**`walk_avoid`**: a walk does not visit a real point `y` if the reading just before `y` is above `-2`, and, when the data have no jump at `y`, its flow stages do not visit `y`.
**`Rdm.avoid`**: the same for the walks of random data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (runOf side_valid)
open IGBlueprint.Lib.N42_1Fin (Path Fit fit_initial translate_zero atStage_succ step_flow)
open IGBlueprint.Lib.N47_2Fin (tipSteps_valid)
open IGBlueprint.Lib.N59_1Fin (ev flow_past Wlk Stg At clean clean_valid clean_jump Tested LaunchE view_first word_agree clean_value exists_tested ae_launchE null_launchE)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {k : ℝ} {b : Steps} {s σ : Side} {y : ℝ} {C : Set Sample} {c : Outward} {g ω : HField} {S A : Curve} {N n : ℕ}

/-- The reading of `b` just before `y`, on the side `σ` of the root, is above `-2`. -/
def Pre (k : ℝ) (s σ : Side) (b : Steps) (y : ℝ) : Prop := ∃ δ > 0, ∀ z, σ.sign * z ∈ Ioo (σ.sign * y - δ) (σ.sign * y) → -2 < b.reading k s.θ σ z

/-- **A walk avoids a real point.** -/
theorem walk_avoid (hb : b.valid) (h : Wlk k C b s 0 c g ω S A N) (hid : ∀ p, c.state.chart p = p) (hj : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes)
    (hσ : 0 < σ.sign * y) (hin : Pre k s σ b y) (hsk : y ∉ b.changes → ∀ n, Skip k s y (runOf k [ev s] c n) (runOf k [ev s] c (n + 1))) :
    ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ realPt y := by
  intro t ht hy
  have hσ' : 0 < σ.sign * (y - 0) := by rwa [sub_zero]
  have hid' : ∀ p, translate ((0 : ℝ) : ℂ) p = p := fun p => by rw [N42_1Fin.translate_zero]; rfl
  obtain ⟨n, hn, T, T', h0, h1, htI, hAt, hd, hS⟩ := h.ioc N le_rfl 1 zero_le_one le_rfl h.at_end t ⟨ht.1, ht.2.le⟩
  rcases hS with ⟨hr, f, θ, q, κ, hq, hF, hm⟩ | ⟨-, f, θ, q, ξ, -, hL⟩
  · have hnc := hF.no_change hj htI ht.2 hy hσ'
    obtain ⟨he, hi⟩ := Wlk.step n hd
    have hok := (h.path.launch n (ev s) hi hr).ok
    change N42_1Fin.StrandOK k ((runOf k [ev s] c n).state.turn k s.θ) ((runOf k [ev s] c n).state.strand k s.θ) at hok
    have hP : (runOf k [ev s] c (n + 1)).state.past = (runOf k [ev s] c n).state.past.join
        (((runOf k [ev s] c n).state.strand k s.θ).path.map (runOf k [ev s] c n).state.chart) := by
      rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n, step_flow he hi hr]; exact flow_past hok
    have hg := (((h.path.st n).live hd).1).geo
    change N42_1Fin.Geo (runOf k [ev s] c n).state.chart (runOf k [ev s] c n).state.past at hg
    have hsub := N4_1.trace_path_subset hok.reg.gen
    obtain ⟨j1, -, j3⟩ := N7_3Fin.map_facts hsub hg.cont
    have hTT : T' ∈ Icc (0 : ℝ) 1 := ⟨h0.trans (htI.1.le.trans htI.2), h1⟩
    have hr0 : (realPt 0 : Sph) = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
    -- the point is on the strand
    have h3 : realPt y ∈ (A.part T T').trace := by
      rw [N15_1.trace_part A h0 (htI.1.le.trans htI.2) h1]; exact ⟨t, ⟨htI.1.le, htI.2⟩, hy⟩
    rw [← hm] at h3
    obtain ⟨-, -, l3⟩ := N7_3Fin.map_facts hsub ((N5_2.continuous_translate ((0 : ℝ) : ℂ)).comp_continuousOn hF.pos.fit.geo.cont)
    rw [l3] at h3
    obtain ⟨p, hp, e⟩ := h3
    have e' : (runOf k [ev s] c n).state.chart p = realPt y := by
      rw [← e]; show _ = translate _ (c.state.chart _); rw [hid', hid]
    have h4 : realPt y ∈ (runOf k [ev s] c (n + 1)).state.past.trace := by
      rw [hP, N7_3Fin.trace_join (by rw [j1, N4_3Start.path_start hok.reg.gen, hr0, hg.tip]), j3]; exact Or.inr ⟨p, hp, e'⟩
    have h5 := hsk hnc n hi hr h4
    -- it is not on the past
    have h6 : realPt y ∈ (A.part 0 T).trace := by
      have h7 : (runOf k [ev s] c n).state.past.map (translate ((0 : ℝ) : ℂ) ∘ c.state.chart) = A.part 0 T := hAt
      rw [← h7, (N7_3Fin.map_facts (h.past_sub n) h.geo_cont).2.2]
      exact ⟨realPt y, h5, by show translate _ (c.state.chart _) = _; rw [hid', hid]⟩
    rw [N15_1.trace_part A le_rfl h0 (htI.1.le.trans ht.2.le)] at h6
    obtain ⟨t', ht', e2⟩ := h6
    have h7 := h.simple ⟨ht'.1, ht'.2.trans (htI.1.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ (e2.trans hy.symm)
    linarith [ht'.2, htI.1]
  · obtain ⟨a, ha, h2⟩ := hL.lineAt htI ht.2 hy
    obtain ⟨δ, hδ, h3⟩ := hin
    have h4 := N59_1Fin.re_cont A hy
    have h5 : ∀ᶠ u in 𝓝 t, σ.sign * (value (A.run u)).re ∈ Ioi (max 0 (σ.sign * y - δ)) :=
      (tendsto_const_nhds.mul h4).eventually (Ioi_mem_nhds (max_lt hσ (by linarith)))
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (max_lt ha.2 htI.1) (show t - ε < t by linarith))
    have hu3 := (le_max_left (max a T) (t - ε)).trans_lt hu1
    obtain ⟨x, hx, hx2⟩ := h2 u ⟨(le_max_left _ _).trans_lt hu3, hu2⟩
    have hx2 := hx2 σ hσ'
    have hx3 := h6 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right (max a T) (t - ε)).trans_lt hu1])
    rw [hx] at hx3
    have hx3 : max 0 (σ.sign * y - δ) < σ.sign * x := hx3
    have hx0 : 0 < σ.sign * (x - 0) := by rw [sub_zero]; exact (le_max_left _ _).trans_lt hx3
    obtain ⟨h7, -⟩ := hL.go ⟨((le_max_right _ _).trans_lt hu3).le, hu2.trans_le htI.2⟩ hx hx0
    have h8 : ∀ᶠ z in 𝓝[{z : ℝ | 0 < σ.sign * (z - x)}] x, σ.sign * z < σ.sign * y := by
      have : ContinuousAt (fun z => σ.sign * z) x := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by linarith [mul_sub σ.sign y x])))
    have hne := N67_1Fin.side_bot σ x
    obtain ⟨z, ⟨h9, h10⟩, h11⟩ := ((h7.and h8).and self_mem_nhdsWithin).exists
    have h11 : 0 < σ.sign * (z - x) := h11
    exact absurd h9 (not_le.2 (h3 z ⟨by linarith [(le_max_right 0 (σ.sign * y - δ)).trans_lt hx3, mul_sub σ.sign z x], h10⟩))

/-- **The walk of fixed data**, from the initial state. -/
theorem own_wlk0 (hk : flowing k) (hb : b.valid) {E : Set (Word × (Stage × HField))} (hT : ∀ v X g, (v, (X, g)) ∈ E → Tested k C v X g)
    (hP : Path k b [ev s] ω) (hL : ∀ n, LaunchE k E [ev s] (Outward.atStage k b [ev s] ω n)) :
    ∃ N, Wlk k C (clean b) s 0 (Outward.initial k b ω) (shift ω (s.θ * chi k)) ω (Curve.const (realPt 0)) (N47_2Fin.Wal.wk k b s ω) N := by
  set c := Outward.initial k b ω with hc
  set N := Outward.count k b [ev s] ω with hN
  have hR : ∀ n, runOf k [ev s] c n = Outward.atStage k b [ev s] ω n := fun n => ini_run hk hb _ n
  have hwalk : N47_2Fin.Wal.wk k b s ω = (runOf k [ev s] c N).state.past := by rw [hR]; rfl
  have hP' : Path k (c.stepMean k) [ev s] c.state.h :=
    path_of hk (tipSteps_valid (b.word k 0 0) 0) (side_valid s) fun n => by
      have h := hP.launch n
      rw [← hR n] at h; exact h
  have hid : translate ((0 : ℝ) : ℂ) ∘ c.state.chart = id := by
    show translate ((0 : ℝ) : ℂ) ∘ translate ((0 : ℝ) : ℂ) = id
    rw [translate_zero]; rfl
  have hfit : Fit k ((clean b).moved 0) [ev s] c.state.chart c.state.past c.state.w c.state.last := by
    rw [moved_zero]
    have h := fit_initial (u := [ev s]) hk (clean_valid hb)
    rw [word_agree (S := b.changes) hb (clean_valid hb) fun y hy => clean_value hb hy] at h
    exact h
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  have hsf : ∀ n, (runOf k [ev s] c n).state.done = false → (runOf k [ev s] c n).state.runs k s.θ →
      ((runOf k [ev s] c n).state.turn k s.θ, ((runOf k [ev s] c n).state.strand k s.θ, shift (runOf k [ev s] c n).state.h (s.θ * chi k))) ∈ E := fun n hn hr => by
    have h := hL n
    rw [← hR n] at h
    exact h (ev s) (Wlk.step n hn).2 hr
  refine ⟨N, ?_⟩
  exact
    { hk := hk
      fit := hfit
      path := hP'
      view := ⟨_, _, by
        have h := view_first (k := k) (b := b) (u := [ev s]) 0 ω
        rw [show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) ω = ω from N42_1Fin.pullAdd_zero ω] at h
        exact h⟩
      test := fun n hn hr => hT _ _ _ (hsf n hn hr)
      shft := rfl
      stem := by
        show _ = (Curve.const (realPt 0)).map (translate ((0 : ℝ) : ℂ))
        rw [translate_zero]; exact (map_ident _).symm
      simple := a4
      finish := a2
      last := by rw [hid, map_ident, hwalk]
      live := fun n hn => by
        have h5 : ¬ (Outward.atStage k b [ev s] ω n).ended [ev s] := Nat.notMem_of_lt_sInf hn
        rw [hR]
        by_contra h6
        exact h5 (Or.inl (by simpa using h6)) }


/-- Without a jump the data are calm at the point. -/
theorem calm_of (hb : b.valid) (hn : y ∉ (clean b).changes) (hσ : 0 < σ.sign * y) (hin : Pre k s σ (clean b) y) : Calm k s b y := by
  have h1 := (clean_valid hb) _ hn
  have h2 : ∀ᶠ z in 𝓝 y, (clean b).value z = (clean b).value y := h1
  refine ⟨(clean b).value y, ?_, fun σ' hσ' => ?_⟩
  · have h3 : ((b.changes : Set ℝ) \ {y})ᶜ ∈ 𝓝 y := ((b.changes.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with z a1 a2 a3
    rw [← a1, N59_1Fin.clean_value hb fun h => a2 ⟨h, a3⟩]
  · obtain rfl := N59_1Fin.side_unique hσ' hσ
    obtain ⟨δ, hδ, h3⟩ := hin
    have h4 : ∀ᶠ z in 𝓝[{z : ℝ | 0 < σ'.opp.sign * (z - y)}] y, σ'.sign * y - δ < σ'.sign * z := by
      have : ContinuousAt (fun z => σ'.sign * z) y := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds (by linarith)))
    have hne := N67_1Fin.side_bot σ'.opp y
    obtain ⟨z, ⟨h5, h6⟩, h7⟩ := ((h4.and (nhdsWithin_le_nhds h2)).and self_mem_nhdsWithin).exists
    have h7 : 0 < σ'.opp.sign * (z - y) := h7
    have h8 : σ'.sign * z < σ'.sign * y := by cases σ' <;> simp only [Side.opp, Side.sign] at h7 ⊢ <;> linarith
    have h9 := h3 z ⟨h5, h8⟩
    unfold Steps.reading at h9
    rwa [h6] at h9

variable {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {old : HField → X} {κ : X → Measure HField}
  {B : HField → Steps} {f : HField → HField} {Y : HField → ℝ}

/-- **The walks of random data avoid a random point** at which the reading, just before the point, is above `-2`. -/
theorem Rdm.avoid (h : Rdm P k old κ B f) (hk : flowing k) (s : Side) (hG : ∀ᵐ g ∂P, (B g).permits k [ev s]) (hY : AEMeasurable Y P)
    (hc : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (old g), Y g' = Y g) : ∀ᵐ g ∂P, ∀ σ : Side, 0 < σ.sign * Y g → Pre k s σ (clean (B g)) (Y g) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (N47_2Fin.Wal.wk k (B g) s (f g)).run t ≠ realPt (Y g) := by
  obtain ⟨C, hC, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  have h1 : ∀ᵐ g ∂P, ∀ n, LaunchE k E [ev s] (Outward.atStage k (B g) [ev s] (f g) n) := ae_all_iff.2 fun n =>
    h.transfer (G := fun b => b.permits k [ev s]) (q := fun b ω => LaunchE k E [ev s] (Outward.atStage k b [ev s] ω n)) hG
      (fun b hb hp => (ae_launchE hk hb (side_valid s) hp hE hf).mono fun g a => a n) (null_launchE hE (h.run hk (side_valid s) hG n).1)
  filter_upwards [h1, h.path hk (side_valid s) hG, h.valid, h.skip hk hG hY hc] with g a1 a2 a3 a4 σ hσ hin
  obtain ⟨N, hW⟩ := own_wlk0 hk a3 hT a2 a1
  refine walk_avoid (clean_valid a3) hW (fun p => ?_) (fun y c h5 h6 => clean_jump a3 h6 h5) hσ hin fun hn n => ?_
  · show translate ((0 : ℝ) : ℂ) p = p
    rw [N42_1Fin.translate_zero]; rfl
  · rw [ini_run hk a3, ini_run hk a3]
    exact a4 (calm_of a3 hn hσ hin) n

end IGBlueprint.Lib.N69_2Fin
