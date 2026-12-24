import IGBlueprint.Lib.N11_4LrwWal

/-!
# Node 11.4, the short curve at a label: the ring from the gates

`across_of_gates`: the model chord of a label, with the gates `-4L` and `7L`, crosses the ring between the levels `-4.2 L` and `7.2 L`, with its box between
`-3.9 L` and `6.9 L`.  `chord_ways`: so its box has the ways of `Across.exits` to both walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib
open N11_4Md
open IGBlueprint.Lib.N11_4Lrs (door)

local notation "I" => unitInterval

theorem high_pt {c : ℝ} {z : ℂ} : high c (pt z) ↔ Real.exp c < ‖z‖ := by
  constructor
  · rintro (h | ⟨h0, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty z)
    · have z0 : z ≠ 0 := fun e => h0 (by rw [e])
      change c < Real.log ‖z‖ at h
      exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 z0)).1 h
  · intro h
    have h1 := (Real.exp_pos c).trans h
    refine Or.inr ⟨fun e => ?_, (Real.lt_log_iff_exp_lt h1).2 h⟩
    rw [OnePoint.coe_injective e, norm_zero] at h1
    exact lt_irrefl _ h1

theorem low_pt {c : ℝ} {z : ℂ} : low c (pt z) ↔ ‖z‖ < Real.exp c := by
  constructor
  · rintro (h | ⟨h0, h⟩)
    · rw [OnePoint.coe_injective h, norm_zero]; exact Real.exp_pos c
    · by_cases z0 : z = 0
      · rw [z0, norm_zero]; exact Real.exp_pos c
      change Real.log ‖z‖ < c at h
      exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 z0)).1 h
  · intro h
    by_cases z0 : z = 0
    · rw [z0]; exact Or.inl rfl
    · exact Or.inr ⟨OnePoint.coe_ne_infty z, (Real.log_lt_iff_lt_exp (norm_pos_iff.2 z0)).2 h⟩

theorem high_pole (c : ℝ) : high c pole := Or.inl rfl

theorem not_low_pole (c : ℝ) : ¬ low c pole := by
  rintro (h | ⟨h, -⟩)
  · exact OnePoint.coe_ne_infty (0 : ℂ) h.symm
  · exact h rfl

/-- A point of the sphere which is not high is a point of the plane. -/
theorem pt_of_not_high {c : ℝ} {p : Sph} (h : ¬ high c p) : ∃ z, p = pt z ∧ ‖z‖ ≤ Real.exp c := by
  induction p using OnePoint.rec with
  | infty => exact absurd (high_pole c) h
  | coe z => exact ⟨z, rfl, not_lt.1 fun h1 => h (high_pt.2 h1)⟩

theorem pt_of_low {c : ℝ} {p : Sph} (h : low c p) : ∃ z, p = pt z ∧ ‖z‖ < Real.exp c := by
  induction p using OnePoint.rec with
  | infty => exact absurd h (not_low_pole c)
  | coe z => exact ⟨z, rfl, low_pt.1 h⟩

theorem exp_level {z : ℂ} (h : pt z ≠ pt 0) : ‖z‖ = Real.exp (level (pt z)) :=
  (Real.exp_log (norm_pos_iff.2 fun e => h (by rw [e]))).symm

/-- **The crossing of a model chord.** -/
theorem across_of_gates {μ : Curve} (hμ : μ.Simple) (hh : μ.trace ⊆ closure half) {H : ℂ ≃ₜ ℂ} {θ : ℝ → ℝ} (hC : Charted μ H θ) {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0) (h0 : low (-(30 * L)) (μ.run 0))
    (h1 : high (30 * L) (μ.run 1)) (hret : noReturn (-(4 * L)) (L / 10) μ) (hret7 : noReturn (7 * L) (L / 10) μ) :
    ∃ a b, Across μ H θ (Real.exp (-(21 / 5 * L))) (Real.exp (-(39 / 10 * L))) (Real.exp (69 / 10 * L)) (Real.exp (36 / 5 * L)) a b := by
  have crun := N11_3Fin.run_cont μ
  have box : ∀ z ∈ closedBall (0 : ℂ) 10, Real.exp (-(39 / 10 * L)) < ‖H z‖ ∧ ‖H z‖ < Real.exp (69 / 10 * L) := fun z hz => by
    obtain ⟨h2, h3⟩ := hlev z hz
    obtain ⟨h4, h5⟩ := abs_lt.1 h2
    rw [exp_level h3]
    exact ⟨Real.exp_lt_exp.2 (by linarith), Real.exp_lt_exp.2 (by linarith)⟩
  have ball : ∀ x ∈ Icc (-10 : ℝ) 10, (x : ℂ) ∈ closedBall (0 : ℂ) 10 := fun x hx => by
    rw [mem_closedBall_zero_iff, Complex.norm_real]; exact abs_le.2 hx
  have m1 : (-10 : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨le_rfl, by norm_num⟩
  have m2 : (10 : ℝ) ∈ Icc (-10 : ℝ) 10 := ⟨by norm_num, le_rfl⟩
  have t1 := hC.maps m1
  have t2 := hC.maps m2
  have t12 : θ (-10) < θ 10 := hC.mono m1 m2 (by norm_num)
  have mhigh : ∀ {c d : ℝ} {p : Sph}, c ≤ d → high d p → high c p := fun h => N11_4Fam.high_mono h
  have boxrun : ∀ s ∈ Icc (θ (-10)) (θ 10), high (-(39 / 10 * L)) (μ.run s) ∧ low (69 / 10 * L) (μ.run s) := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by norm_num : (-10 : ℝ) ≤ 10) hC.cont hs
    rw [hC.on x hx]
    exact ⟨high_pt.2 (box _ (ball x hx)).1, low_pt.2 (box _ (ball x hx)).2⟩
  have notboth : ∀ {c d : ℝ} {p : Sph}, c ≤ d → high d p → ¬ low c p := fun {c d p} h h1 h2 => by
    obtain ⟨z, rfl, hz⟩ := pt_of_low h2
    exact absurd ((high_pt.1 h1).trans hz) (not_lt.2 (Real.exp_le_exp.2 h))
  -- the two gates in the form in which they are used
  have g4 : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → high (-(39 / 10 * L)) (μ.run u) → ¬ low (-(41 / 10 * L)) (μ.run v) := fun u v hu huv hv h => by
    have := hret u v hu huv hv (by rwa [show -(4 * L) + L / 10 = -(39 / 10 * L) by ring])
    rwa [show -(4 * L) - L / 10 = -(41 / 10 * L) by ring] at this
  have g7 : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → high (71 / 10 * L) (μ.run u) → ¬ low (69 / 10 * L) (μ.run v) := fun u v hu huv hv h => by
    have := hret7 u v hu huv hv (by rwa [show 7 * L + L / 10 = 71 / 10 * L by ring])
    rwa [show 7 * L - L / 10 = 69 / 10 * L by ring] at this
  -- the last time before the box at the lower level
  set A : Set ℝ := Icc 0 (θ (-10)) ∩ μ.run ⁻¹' {q | high (-(21 / 5 * L)) q}ᶜ with hA
  have cA : IsClosed A := (crun.mono (Icc_subset_Icc le_rfl t1.2.le)).preimage_isClosed_of_isClosed isClosed_Icc (N14_1.isOpen_high _).isClosed_compl
  have nA : (0 : ℝ) ∈ A := ⟨⟨le_rfl, t1.1.le⟩, fun h => notboth (by linarith) h h0⟩
  have bA : BddAbove A := ⟨θ (-10), fun s hs => hs.1.2⟩
  set a := sSup A with ha
  have aA : a ∈ A := cA.csSup_mem ⟨0, nA⟩ bA
  have aft : ∀ s ∈ Ioc a (θ (-10)), high (-(21 / 5 * L)) (μ.run s) := fun s hs => by
    by_contra hn
    exact absurd (le_csSup bA (show s ∈ A from ⟨⟨aA.1.1.trans hs.1.le, hs.2⟩, hn⟩)) (not_le.2 hs.1)
  have aθ : a < θ (-10) := lt_of_le_of_ne aA.1.2 fun h => aA.2 (by
    rw [h]; exact mhigh (by linarith) (boxrun _ ⟨le_rfl, t12.le⟩).1)
  -- the first time after the box at the upper level
  set B : Set ℝ := Icc (θ 10) 1 ∩ μ.run ⁻¹' {q | low (36 / 5 * L) q}ᶜ with hB
  have cB : IsClosed B := (crun.mono (Icc_subset_Icc t2.1.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc (N14_1.isOpen_low _).isClosed_compl
  have nB : (1 : ℝ) ∈ B := ⟨⟨t2.2.le, le_rfl⟩, notboth (by linarith) h1⟩
  have bB : BddBelow B := ⟨θ 10, fun s hs => hs.1.1⟩
  set b := sInf B with hb
  have bB' : b ∈ B := cB.csInf_mem ⟨1, nB⟩ bB
  have bef : ∀ s ∈ Ico (θ 10) b, low (36 / 5 * L) (μ.run s) := fun s hs => by
    by_contra hn
    exact absurd (csInf_le bB (show s ∈ B from ⟨⟨hs.1, hs.2.le.trans bB'.1.2⟩, hn⟩)) (not_le.2 hs.2)
  have θb : θ 10 < b := lt_of_le_of_ne bB'.1.1 fun h => bB'.2 (by
    rw [← h]; exact low_mono (by linarith) (boxrun _ ⟨t12.le, le_rfl⟩).2)
  have cpt : Continuous pt := OnePoint.continuous_coe
  have aI : a ∈ I := ⟨aA.1.1, aA.1.2.trans t1.2.le⟩
  have bI : b ∈ I := ⟨t2.1.le.trans bB'.1.1, bB'.1.2⟩
  obtain ⟨za, hza, hza1⟩ := pt_of_not_high aA.2
  have lowa : low (-(41 / 10 * L)) (μ.run a) := by
    rw [hza]; exact low_pt.2 (hza1.trans_lt (Real.exp_lt_exp.2 (by linarith)))
  have highb : high (71 / 10 * L) (μ.run b) := N11_4Fam.high_of_not_low (by linarith) bB'.2
  have cont : ∀ {s : ℝ}, s ∈ I → Tendsto μ.run (𝓝[I] s) (𝓝 (μ.run s)) := fun hs => crun _ hs
  -- the levels there
  have ea : ‖za‖ = Real.exp (-(21 / 5 * L)) := by
    refine le_antisymm hza1 (not_lt.1 fun hn => ?_)
    have h2 : μ.run a ∈ {q | low (-(21 / 5 * L)) q} := by rw [hza]; exact low_pt.2 hn
    have h3 := (cont aI).eventually ((N14_1.isOpen_low (-(21 / 5 * L))).mem_nhds h2)
    have h4 : ∀ᶠ s in 𝓝[>] a, low (-(21 / 5 * L)) (μ.run s) := by
      have sub : Ioo a (θ (-10)) ⊆ I := fun s hs => ⟨aI.1.trans hs.1.le, hs.2.le.trans t1.2.le⟩
      rw [← nhdsWithin_Ioo_eq_nhdsGT aθ]
      exact h3.filter_mono (nhdsWithin_mono _ sub)
    obtain ⟨s, hs1, hs2⟩ := (h4.and (Ioo_mem_nhdsGT aθ)).exists
    exact notboth le_rfl (aft s ⟨hs2.1, hs2.2.le⟩) hs1
  have eb : ∃ z, μ.run b = pt z ∧ ‖z‖ = Real.exp (36 / 5 * L) := by
    have h2 : ¬ high (36 / 5 * L) (μ.run b) := fun h2 => by
      have h3 := (cont bI).eventually ((N14_1.isOpen_high (36 / 5 * L)).mem_nhds h2)
      have h4 : ∀ᶠ s in 𝓝[<] b, high (36 / 5 * L) (μ.run s) := by
        have sub : Ioo (θ 10) b ⊆ I := fun s hs => ⟨t2.1.le.trans hs.1.le, hs.2.le.trans bI.2⟩
        rw [← nhdsWithin_Ioo_eq_nhdsLT θb]
        exact h3.filter_mono (nhdsWithin_mono _ sub)
      obtain ⟨s, hs1, hs2⟩ := (h4.and (Ioo_mem_nhdsLT θb)).exists
      exact notboth le_rfl hs1 (bef s ⟨hs2.1.le, hs2.2⟩)
    obtain ⟨z, hz, hz1⟩ := pt_of_not_high h2
    exact ⟨z, hz, le_antisymm hz1 (not_lt.1 fun hn => bB'.2 (by rw [hz]; exact low_pt.2 hn))⟩
  refine ⟨a, b, hμ, hh, hC, Real.exp_pos _, Real.exp_lt_exp.2 (by linarith), Real.exp_lt_exp.2 (by linarith), Real.exp_lt_exp.2 (by linarith), aI.1, aθ, θb, bI.2,
    ⟨za, hza, ea⟩, eb, fun s hs => ?_, fun s hs => ?_, fun s hs z hz => ?_, box⟩
  · have sI : s ∈ I := ⟨aI.1.trans hs.1.le, hs.2.le.trans bI.2⟩
    have hi : high (-(21 / 5 * L)) (μ.run s) := by
      rcases le_total s (θ (-10)) with h | h
      · exact aft s ⟨hs.1, h⟩
      rcases le_or_gt s (θ 10) with h' | h'
      · exact mhigh (by linarith) (boxrun s ⟨h, h'⟩).1
      · exact N11_4Fam.high_of_not_low (by linarith) (g4 _ s t2.1.le h' sI.2 (boxrun _ ⟨t12.le, le_rfl⟩).1)
    have lo : low (36 / 5 * L) (μ.run s) := by
      rcases le_total (θ 10) s with h | h
      · exact bef s ⟨h, hs.2⟩
      rcases le_or_gt (θ (-10)) s with h' | h'
      · exact low_mono (by linarith) (boxrun s ⟨h', h⟩).2
      · refine N11_4Fam.low_of_not_high (h := 71 / 10 * L) (by linarith) fun hn => ?_
        exact g7 s _ sI.1 h' t1.2.le hn (boxrun _ ⟨le_rfl, t12.le⟩).2
    obtain ⟨z, hz, hz1⟩ := pt_of_low lo
    exact ⟨z, hz, high_pt.1 (hz ▸ hi), hz1⟩
  · refine pt_of_not_high fun hn => ?_
    rcases hs.2.eq_or_lt with rfl | h
    · exact notboth (by linarith) hn lowa
    · exact g4 s a hs.1 h aI.2 hn lowa
  · refine not_lt.1 fun hn => ?_
    have h2 : low (69 / 10 * L) (μ.run s) := by rw [hz]; exact low_pt.2 hn
    rcases hs.1.eq_or_lt with rfl | h
    · exact notboth (by linarith) highb h2
    · exact g7 b s bI.1 h hs.2 highb h2

/-- **Step 1 of the notes on `LabelRoom`, for a model chord with the gates.** -/
def ChordWays : Prop :=
  ∀ (μ : Curve), μ.Simple → μ.trace ⊆ closure half → ∀ (H : ℂ ≃ₜ ℂ) (θ : ℝ → ℝ), Charted μ H θ → ∀ L : ℝ, 0 < L →
    (∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0) → low (-(30 * L)) (μ.run 0) → high (30 * L) (μ.run 1) →
    noReturn (-(4 * L)) (L / 10) μ → noReturn (7 * L) (L / 10) μ →
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side,
      (∃ x ∈ Ioo (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)), ∃ p,
        ToWall μ H (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) (τ * s.sign) s x p) ∧
      (Disjoint μ.trace s.physicalRay → ∀ y ∈ Ioo (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)), ∃ p,
        ToWall μ H (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) (τ * s.sign) s y p)

theorem chordWays : ChordWays := fun _ h1 h2 _ _ h3 _ h4 h5 h6 h7 h8 h9 =>
  let ⟨_, _, A⟩ := across_of_gates h1 h2 h3 h4 h5 h6 h7 h8 h9
  A.exits

end IGBlueprint.Lib.N11_4Lrw
