import IGBlueprint.Lib.N11_2FinDefs
import IGBlueprint.Lib.N13_2FinSI

/-!
# Node 11.2, the step `Start`: a tube, a circle and nearby curves

`circ_level`: the circle of radius `L` is the level `log L`. `follows_open`: a tube is followed by all curves close to a
curve that follows it. `follows_through`: if all patches but the last lie inside the circle, the part of a curve up to
the circle follows the tube.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_2FinSta

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_2FinDefs

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem circ_level {L : ℝ} (hL : 0 < L) : atLevel (Real.log L) = circ L := by
  ext p
  constructor
  · intro hp
    obtain ⟨h0, h1⟩ := N13_1Fin.level_ne hp
    have h2 := N13_2Fin.level_eq hp
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
    have hz : z ≠ 0 := fun e => h0 (by rw [e]; rfl)
    exact ⟨z, mem_sphere_zero_iff_norm.2 (Real.log_injOn_pos (norm_pos_iff.2 hz) hL h2), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have h1 : ‖z‖ = L := mem_sphere_zero_iff_norm.1 hz
    have h2 : level (pt z) = Real.log L := by rw [N13_2Fin.level_pt, h1]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact OnePoint.coe_ne_infty z h
      · exact h.ne' h2
    · rintro (h | ⟨-, h⟩)
      · rw [N13_1Fin.pt_injective h, norm_zero] at h1; exact hL.ne h1
      · exact h.ne h2

theorem circ_closed (L : ℝ) : IsClosed (circ L) :=
  ((isCompact_sphere _ _).image OnePoint.continuous_coe).isClosed

variable {T : Tube} {a : Curve}

theorem div_mono {d : ℕ → ℝ} (hd : T.division d) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T.n) : d i ≤ d j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (hd.2.2 m (by omega))

theorem div_mem {d : ℕ → ℝ} (hd : T.division d) {i : ℕ} (hi : i ≤ T.n) : d i ∈ Icc (0 : ℝ) 1 :=
  ⟨hd.1 ▸ div_mono hd (Nat.zero_le i) hi, hd.2.1 ▸ div_mono hd hi le_rfl⟩

theorem div_trace {d : ℕ → ℝ} (hd : T.division d) (c : Curve) {i : ℕ} (hi : i < T.n) :
    (c.part (d i) (d (i + 1))).trace = c.run '' Icc (d i) (d (i + 1)) :=
  N15_1.trace_part c (div_mem hd hi.le).1 (hd.2.2 i hi) (div_mem hd hi).2

/-- **All curves close to a curve in the tube follow the tube.** -/
theorem follows_open (hT : T.valid) (h : T.follows a) : ∃ ε > 0, ∀ c : Curve, a.fd c < ε → T.follows c := by
  obtain ⟨d, hd, h1⟩ := h
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range T.n,
      thickening ε (a.run '' Icc (d i) (d (i + 1))) ⊆ T.patch i := by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h2 := h1 i hi'
    rw [div_trace hd a hi'] at h2
    obtain ⟨δ, hδ, h3⟩ := (isCompact_Icc.image (N17_2Window.continuous_run a)).exists_thickening_subset_open (hT.2 i hi') h2
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε' using (thickening_mono hε'.2.le _).trans h3
  obtain ⟨ε, hε, hε0⟩ := (hε.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε0, fun c hc => ?_⟩
  have ea := N17_2Chart.ofRaw_rep a
  have ec := N17_2Chart.ofRaw_rep c
  rw [← ea, ← ec, CurveBorel.fd_ofRaw] at hc
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt hc
  set p : ℕ → unitInterval := fun i => projIcc 0 1 zero_le_one (d i) with hp
  have hpd : ∀ i ≤ T.n, (p i : ℝ) = d i := fun i hi => by
    rw [hp]; show ((projIcc (0 : ℝ) 1 zero_le_one (d i) : _) : ℝ) = _
    rw [projIcc_of_mem _ (div_mem hd hi)]
  have hd' : T.division fun i => (e (p i) : ℝ) := by
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have : p 0 = ⊥ := Subtype.ext (by rw [hpd 0 (Nat.zero_le _), hd.1]; rfl)
      show ((e (p 0) : unitInterval) : ℝ) = 0
      rw [this, e.map_bot]; rfl
    · have : p T.n = ⊤ := Subtype.ext (by rw [hpd _ le_rfl, hd.2.1]; rfl)
      show ((e (p T.n) : unitInterval) : ℝ) = 1
      rw [this, e.map_top]; rfl
    · exact e.monotone (monotone_projIcc _ (hd.2.2 i hi))
  refine ⟨_, hd', fun i hi => ?_⟩
  rw [div_trace hd' c hi]
  rintro _ ⟨v, hv, rfl⟩
  have hvI : v ∈ unitInterval := ⟨(e (p i)).2.1.trans hv.1, hv.2.trans (e (p (i + 1))).2.2⟩
  set u := e.symm ⟨v, hvI⟩ with hu
  have hu1 : p i ≤ u := (e.le_symm_apply).2 hv.1
  have hu2 : u ≤ p (i + 1) := (e.symm_apply_le).2 hv.2
  refine hε i (Finset.mem_range.2 hi) (mem_thickening_iff.2 ⟨a.run u, ⟨u, ⟨?_, ?_⟩, rfl⟩, ?_⟩)
  · rw [← hpd i hi.le]; exact hu1
  · rw [← hpd (i + 1) hi]; exact hu2
  · have h2 := (CurveBorel.le_mc a.rep c.rep e u).trans_lt he
    rw [hu, e.apply_symm_apply, ← hu] at h2
    have h3 : a.run u = a.rep u := N17_2Chart.run_coe a u
    have h4 : c.run v = c.rep ⟨v, hvI⟩ := N17_2Chart.run_coe c ⟨v, hvI⟩
    rw [h3, h4, dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt h2

/-- The clock of an initial part. -/
theorem run_part {τ s : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) : (a.part 0 τ).run s = a.run (τ * s) := by
  have h1 : (a.part 0 τ).run s = (a.part 0 τ).rep ⟨s, hs⟩ := N17_2Chart.run_coe _ ⟨s, hs⟩
  rw [h1, N1_1.rep_part a hτ]
  exact (N17_2Chart.run_coe a (N1_1.scaleI ⟨τ, hτ⟩ ⟨s, hs⟩)).symm

/-- **The part up to a circle follows the tube.** -/
theorem follows_through {L : ℝ} (hT : T.valid) (hp : ∀ i, i + 1 < T.n → T.patch i ⊆ pt '' ball (0 : ℂ) L)
    (h : T.follows a) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) (hL : a.run τ ∈ circ L) : T.follows (a.part 0 τ) := by
  obtain ⟨d, hd, h1⟩ := h
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hn := hT.1
  have hlast : ∀ i < T.n, d i ≤ τ := by
    intro i hi
    induction i with
    | zero => rw [hd.1]; exact hτ.1.le
    | succ i ih =>
      by_contra hlt
      have h2 : a.run τ ∈ T.patch i := h1 i (by omega) (by
        rw [div_trace hd a (by omega)]
        exact ⟨τ, ⟨ih (by omega), (not_le.1 hlt).le⟩, rfl⟩)
      obtain ⟨z, hz, ez⟩ := hp i hi h2
      obtain ⟨w, hw, ew⟩ := hL
      rw [← ez] at ew
      rw [N13_1Fin.pt_injective ew] at hw
      exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
  have hd' : T.division fun i => if i < T.n then d i / τ else 1 := by
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · show (if 0 < T.n then d 0 / τ else 1) = 0
      rw [ite_eq_left hn, hd.1, zero_div]
    · exact ite_eq_right (lt_irrefl _)
    · show (if i < T.n then d i / τ else 1) ≤ if i + 1 < T.n then d (i + 1) / τ else 1
      rw [ite_eq_left hi]
      split_ifs with h3
      · exact div_le_div_of_nonneg_right (hd.2.2 i hi) hτ.1.le
      · exact (div_le_one hτ.1).2 (hlast i hi)
  refine ⟨_, hd', fun i hi => ?_⟩
  have h2 := h1 i hi
  rw [div_trace hd a hi] at h2
  rw [div_trace hd' _ hi]
  rintro _ ⟨s, hs, rfl⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(div_mem hd' hi.le).1.trans hs.1, hs.2.trans (div_mem hd' hi).2⟩
  rw [run_part hτI hsI]
  refine h2 ⟨τ * s, ⟨?_, ?_⟩, rfl⟩
  · have h3 := hs.1
    simp only [ite_eq_left hi] at h3
    rw [div_le_iff₀ hτ.1] at h3
    linarith
  · have h3 := hs.2
    by_cases h4 : i + 1 < T.n
    · simp only [ite_eq_left h4] at h3
      rw [le_div_iff₀ hτ.1] at h3
      linarith
    · have h5 : i + 1 = T.n := by omega
      rw [h5, hd.2.1]
      nlinarith [hτ.1, hτ.2, hsI.1, hsI.2]

end IGBlueprint.Lib.N11_2FinSta
