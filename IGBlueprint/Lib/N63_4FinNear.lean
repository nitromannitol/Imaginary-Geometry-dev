import IGBlueprint.Lib.N63_4FinPos
import IGBlueprint.Lib.N57_1Fin
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.ExtMillerWuBd
import IGBlueprint.Lib.N36_2FinAsm

/-!
# Node 63.4: the interior target near zero

`near_sub`: near zero the radial path which agrees with a chord until the split is a part of the chord. `bare_dim`: the chord without
force meets the positive ray in dimension `2/5` (Miller–Wu). `nearStep_of`: `NearStep` from 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_1Fin (split_pos tail cmp isOpen_sBall)

local notation "I" => unitInterval

/-- **Near zero the radial path is a part of the chord.** -/
theorem near_sub {c : Curve} {r : Radial} {v : ℂ} (hv : v ∈ H) (hc0 : c.run 0 = pt 0) (hE : EndScreen c) (hr : Whole r)
    (hag : agreeToSplit half pole (pt v) c (r.path.map (diskToHalf v))) :
    ∃ ε > 0, (r.path.map (diskToHalf v)).trace ∩ sBall (pt 0) ε ⊆ c.trace := by
  obtain ⟨hX0, σ, hσ, τ, hτ, he, t, ht, ha, hp⟩ := split_pos hv hc0 hag
  set X := r.path.map (diskToHalf v) with hX
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hσ.2⟩
  have hts : t / σ ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht.1 hσ.1).le, (div_le_one hσ.1).2 ht.2⟩
  have hb : τ * (t / σ) ∈ I := unitInterval.mul_mem ⟨hτ.1.le, hτ.2⟩ hts
  have hrun : ∀ s ∈ Icc 0 (τ * (t / σ)), s / τ ∈ I ∧ σ * (s / τ) ≤ t ∧ X.run s = c.run (σ * (s / τ)) := fun s hs => by
    have h5 : s / τ ≤ t / σ := (div_le_iff₀' hτ.1).2 hs.2
    have hs1 : s / τ ∈ I := ⟨div_nonneg hs.1 hτ.1.le, h5.trans hts.2⟩
    exact ⟨hs1, (le_div_iff₀' hσ.1).1 h5, by rw [he _ hs1, mul_div_cancel₀ _ hτ.1.ne']⟩
  have hB : (c.part 0 t).trace = (X.part 0 (τ * (t / σ))).trace := by
    rw [N15_1.trace_part c le_rfl ht.1.le ht1.2, N15_1.trace_part X le_rfl hb.1 hb.2]
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have hs1 : s / σ ∈ I := ⟨div_nonneg hs.1 hσ.1.le, (div_le_one hσ.1).2 (hs.2.trans ht.2)⟩
      refine ⟨τ * (s / σ), ⟨mul_nonneg hτ.1.le hs1.1, mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs.2 hσ.1.le) hτ.1.le⟩, ?_⟩
      rw [← he _ hs1, mul_div_cancel₀ _ hσ.1.ne']
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hrun s hs
      exact ⟨σ * (s / τ), ⟨mul_nonneg hσ.1.le h1.1, h2⟩, h3.symm⟩
  obtain ⟨ε, hε, -, h6⟩ := hE t ht1
  have h7 := (h6 _ ⟨_, ha, rfl⟩ hp).closure_left (isOpen_sBall ε)
  refine ⟨ε, hε, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hin⟩
  rcases le_total s (τ * (t / σ)) with h | h
  · obtain ⟨h1, -, h3⟩ := hrun s ⟨hs.1, h⟩
    rw [h3]
    exact ⟨_, unitInterval.mul_mem ⟨hσ.1.le, hσ.2⟩ h1, rfl⟩
  · have h8 := tail hr hv hX hX0 hb (by rw [← hB]; exact ha.2) s ⟨h, hs.2⟩
    rw [← hB] at h8
    exact absurd hin (disjoint_left.1 h7 h8)

/-- **The real contacts of the chord without force.** -/
theorem bare_dim : ∀ᵐ c ∂chordal 5 .bare, dimH (c.realTrace ∩ Ioi 0) = ENNReal.ofReal (2/5) := by
  have h := ExtMillerWu.boundary_intersection_dimH 5 (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
  have e : chordal 5 (⟨[], [(0, 0)]⟩ : Word) = chordal 5 .bare :=
    (N14_2.one_pair (k := 5) (by norm_num) .right 0).symm.trans (N14_2.zero_pair (by norm_num))
  rw [e] at h
  filter_upwards [h] with c hc
  rw [hc]; norm_num

/-- **The interior target near zero**, from 35.3. -/
theorem nearStep_of (h35 : Open35_3) : NearStep := by
  have hK0 : (0:ℝ) < 5 := by norm_num
  have hv : Complex.I ∈ H := (by simp : 0 < Complex.I.im)
  have hvh : pt Complex.I ∈ half := ⟨_, hv, rfl⟩
  obtain ⟨g1, g2, -, g4⟩ := h35 5 .bare (by norm_num) (N36_2Fin.bare_branching (by norm_num)) half (pt 0) pole id
    N17_2Close.stripChart_id
  have hi := (g2 _ hv).1
  have hpc : pole ∈ closure half := N1_1.pole_mem_closure_half
  have h1 := N57_1Fin.of_graph hK0 N1_3.ordered_bare g1 bare_dim
  have h3 := N47_2Fin.of_radial hK0 hi (N35_4FinRad.ae_fine hK0 hi.1 (by rw [hi.2.1]; norm_num))
  have h4 := g4 pole hpc (pt Complex.I) (subset_closure hvh) (OnePoint.coe_ne_infty _)
  have hv0 : pt Complex.I ≠ pt 0 := fun h => N57_1Fin.ne_zero_of_H hv (OnePoint.coe_injective h)
  filter_upwards [h1, N48_3Fin.bare_chord narrow5, h3, h4] with g a1 ⟨a2, a2'⟩ a3 a4
  have e1 : N36_2Fin.targetBranch 5 .bare pole g = graphPath 5 .bare g := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty (0 : ℂ)).symm), ite_eq_left rfl]
  have e2 : N36_2Fin.targetBranch 5 .bare (pt Complex.I) g = N33_1Rep.interiorTarget 5 .bare Complex.I g := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right hv0, ite_eq_right (show pt Complex.I ≠ pole from OnePoint.coe_ne_infty _), ite_eq_left hvh]; rfl
  rw [N1_1.map_id, N1_1.map_id, e1, e2] at a4
  obtain ⟨ε, hε, hsub⟩ := near_sub hv a2' a2 ⟨a3.life, a3.valid, a3.lim, a3.cont⟩ a4
  have hop : ∀ᶠ y in 𝓝 (0:ℝ), realPt y ∈ sBall (pt 0) ε := by
    have h5 : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    refine h5.continuousAt.eventually ((isOpen_sBall ε).mem_nhds ?_)
    rw [show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero]; exact N57_1Fin.zero_sBall hε
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 hop
  refine ⟨δ, hδ, (dimH_mono ?_).trans a1.le⟩
  rintro y ⟨hy, hyX⟩
  refine ⟨hsub ⟨hyX, h6 ?_⟩, hy.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2

end IGBlueprint.Lib.N63_4Fin
