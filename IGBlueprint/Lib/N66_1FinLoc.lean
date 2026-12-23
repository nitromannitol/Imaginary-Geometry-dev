import IGBlueprint.Lib.N66_1FinKno
import IGBlueprint.Lib.N66_1FinUnq
import IGBlueprint.Lib.N29_8FinGro
import IGBlueprint.Lib.N43_5FinGro
import IGBlueprint.Lib.N43_3FinRsmLin
import IGBlueprint.Lib.N27_3K1Ker
import IGBlueprint.Lib.N47_2FinSliLaw

/-!
# Node 66.1: the outward field given the banks (`LocalStep`)

`known_banks`: the banks in a window with a strip at the real line are read from the field in the window (65.4). With `star_of_strip` and the germ theorem
of 25.1 the outward field given the banks and its mean is a free field around the mean on what the banks leave open. `grow_of`: the mean grows at most like a
power of the logarithm of the distance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (Srv Reg sees fdProper)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **The banks in a window are read from the field in the window.** -/
theorem known_banks (hi : Inputs) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {Z : HField → BankPair}
    (hZ : ∀ᵐ g ∂w.field K, Z g = joined (fusedAt K w g u)) (m : ℕ) {O : Window} (hO : O ≤ hWin)
    (hs : ∀ z : ℂ, 0 < z.im → z.im < 1 / ((m : ℝ) + 1) → z ∈ points O) {B : Set BankPair} (hB : MeasurableSet B) :
    Known (w.field K) (observed fun g => restrictField O (centeredOut (dual K) g)) {g | H ∩ trc u (Z g) ⊆ points O ∧ Z g ∈ B} := by
  have hε : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  let U : Window := ⟨points O ∪ {z | z.im < 1 / ((m : ℝ) + 1)}, O.isOpen.union (isOpen_lt Complex.continuous_im continuous_const)⟩
  have hU : points U = points O ∪ {z | z.im < 1 / ((m : ℝ) + 1)} := rfl
  have hwin : win (H ∩ points U) = O := by
    apply TopologicalSpace.Opens.ext
    show interior (H ∩ points U) = points O
    have e : H ∩ points U = points O := by
      ext z; constructor
      · rintro ⟨h1, h2 | h2⟩
        exacts [h2, hs z h1 h2]
      · exact fun h1 => ⟨hO h1, Or.inl h1⟩
    rw [e]; exact O.isOpen.interior_eq
  by_cases hp : pt (-u⁻¹) ∈ onSphere U
  · have h1 : ∀ s, ∃ f : Fld O → Curve, Measurable f ∧ ∀ᵐ g ∂w.field K,
        f (restrictField O (centeredOut (dual K) g)) = N65_4Fin.parentExitCode K w u s U g := fun s => by
      obtain ⟨-, f, hf, h2⟩ := (hi.h654 K w u hK hw hu).2 U s hp
      revert f
      rw [hwin]
      exact fun f hf h2 => ⟨f, hf, h2⟩
    choose f hf h2 using h1
    obtain ⟨p, hpm, hp'⟩ := exists_inv hu
    let E : Set (Fld O) := {k | (∀ s, (f s k).run 1 ∈ ({pole} : Set Sph)) ∧ (fun s => p (f s k)) ∈ B}
    have hE : MeasurableSet E := by
      have e1 : MeasurableSet {k : Fld O | ∀ s, (f s k).run 1 ∈ ({pole} : Set Sph)} := by
        rw [setOf_forall]
        exact MeasurableSet.iInter fun s => ((N1_1.measurable_run 1).comp (hf s)) (measurableSet_singleton _)
      have e2 : Measurable fun (k : Fld O) (s : Side) => p (f s k) := Measurable.of_eval fun s => hpm.comp (hf s)
      exact e1.inter (e2 hB)
    refine ⟨_, ⟨E, hE, rfl⟩, ?_⟩
    filter_upwards [hZ, tame_ae hi hK hw hu, ae_all_iff.2 h2] with g g1 g2 g3
    rw [← g1] at g2
    have h3 := codes_iff hu g2 hO hε hs hU
    have e : ∀ s, f s (restrictField O (centeredOut (dual K) g)) = ((Z g s).map (coverOut u)).through (onSphere U)ᶜ := fun s => by
      rw [g3 s, g1]; rfl
    have h4 : (∀ s, (((Z g s).map (coverOut u)).through (onSphere U)ᶜ).finish = pole) →
        (fun s => p (f s (restrictField O (centeredOut (dual K) g)))) = Z g := fun h => by
      funext s
      rw [e s, (code_iff (g2.proj hu s).1 (g2.proj hu s).2 U).2 (h s), hp' _ (g2.arm s)]
    show (_ ∧ _) ↔ (∀ s, (f s (restrictField O (centeredOut (dual K) g))).run 1 = pole) ∧ _ ∈ B
    simp only [e] at h4 ⊢
    constructor
    · rintro ⟨h5, h6⟩
      have h7 := h3.1 h5
      exact ⟨h7, by rw [h4 h7]; exact h6⟩
    · rintro ⟨h5, h6⟩
      exact ⟨h3.2 h5, by rw [h4 h5] at h6; exact h6⟩
  · refine ⟨∅, @MeasurableSet.empty _ (_), ?_⟩
    filter_upwards [hZ, tame_ae hi hK hw hu] with g g1 g2
    rw [← g1] at g2
    refine ⟨fun h => hp ⟨_, Or.inl (h.1 ⟨N57_2Fin.neg_inv_mem hu, ?_⟩), rfl⟩, fun h => absurd h (notMem_empty _)⟩
    show pt (-u⁻¹) ∈ coverOut u '' (Z g).rim
    exact ⟨pt 0, side_rim _ .left ⟨0, ⟨le_rfl, zero_le_one⟩, (g2.arm .left).start⟩, N65_4Fin.out_seed hu⟩

/-- **Growth from the logarithmic bound** (the geometry in `N43_5Fin.growStep`). -/
theorem grow_of {S : Set ℂ} {M : HField}
    (hb : logBound (hvalue M ∘ N26_2.invCayley) D (N26_2.invCayley ⁻¹' ((H \ S)ᶜ ∩ H) ∪ circle)) : N43_5Fin.Grows S M := by
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨C, hC, fun z hz => ?_⟩
  set K₁ : Set ℂ := N26_2.invCayley ⁻¹' ((H \ S)ᶜ ∩ H) ∪ circle with hK₁
  set K₂ : Set ℂ := invCayley ⁻¹' S ∪ circle with hK₂
  have hzD : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  have hc : circle.Nonempty := ⟨1, by simp [circle]⟩
  have h12 : K₁ ⊆ K₂ := by
    rintro w (hw | hw)
    · left
      have hw : invCayley w ∈ (H \ S)ᶜ ∩ H := hw
      by_contra hcon
      exact hw.1 ⟨hw.2, hcon⟩
    · exact Or.inr hw
  have he : Metric.infDist z K₁ = Metric.infDist z K₂ := by
    refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset h12 (hc.mono subset_union_right))
    refine (Metric.le_infDist (hc.mono subset_union_right)).2 fun y hy => ?_
    by_cases hyD : ‖y‖ < 1
    · refine Metric.infDist_le_dist_of_mem ?_
      rcases hy with hy | hy
      · exact Or.inl ⟨fun h => h.2 hy, N43_5Fin.im_pos_invCayley hyD⟩
      · exact Or.inr hy
    · have hcont : ContinuousOn (fun t : ℝ => ‖z + t * (y - z)‖) (Icc 0 1) := by fun_prop
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc zero_le_one hcont (show (1 : ℝ) ∈ Icc _ _ from
        ⟨by simpa using hzD.le, by simpa using not_lt.1 hyD⟩)
      have hm : z + t * (y - z) ∈ K₁ := Or.inr (mem_sphere_zero_iff_norm.2 ht1)
      refine (Metric.infDist_le_dist_of_mem hm).trans ?_
      rw [dist_eq_norm, dist_eq_norm, show z - (z + t * (y - z)) = -(t * (y - z)) by ring, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev z y]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have := hb z ⟨hz.1, fun h => hz.2 (h12 h)⟩
  rw [he] at this
  exact this

/-- The outward field is a free field around the mean of the outer steps. -/
theorem out_field (K : ℝ) (w : Word) : GFF (w.field K) (centeredOut (dual K)) (w.outerSteps K).mean := by
  have hb := N47_2Fin.outerSteps_valid K w
  have h1 := N43_3Fin.Rsm.gff hb
  have h2 := N56_9Fin.out_law K w
  have hm : Measurable (centeredOut (dual K)) := (N47_2Fin.out_gff K w).1
  have hP : IsProbabilityMeasure (w.field K) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).1 (by rw [h2]; exact h1.1)
  exact N22_1Fin.gff_map (N43_3Fin.mean_loc hb) h1 hP hm (by rw [h2]; exact Measure.map_id.symm)

/-- **`LocalStep`.** -/
theorem localStep : LocalStep := by
  intro hi K w u hK hw hu hZm hZs
  set P := w.field K with hP
  set Z := geometricBanks K w u with hZd
  set h : HField → HField := centeredOut (dual K) with hh
  have hG := out_field K w
  have hPp : IsProbabilityMeasure P := hG.1
  have hsp := N25_6Fin.mean_spec (N47_2Fin.outerSteps_valid K w)
  set μ := (w.outerSteps K).mean with hμ
  have hZ : ∀ᵐ g ∂P, Z g = joined (fusedAt K w g u) := by
    filter_upwards [hZs, shapeStep hi K w u hK hw hu] with g g1 g2 using uniqueStep K w u g _ _ hu g1 g2
  have hT : ∀ᵐ g ∂P, Tame u (Z g) := by
    filter_upwards [hZ, tame_ae hi hK hw hu] with g g1 g2 using g1 ▸ g2
  obtain ⟨q, hq, hq'⟩ := exists_pr hu
  let A : HField → Window := fun g => shW fun s => q (Z g s)
  have hA : ∀ᵐ g ∂P, points (A g) = H \ trc u (Z g) := by
    filter_upwards [hT] with g g1
    show H \ sh (fun s => q (Z g s)) = _
    rw [trc_sh g1]; congr 2; funext s; exact hq' _ (g1.arm s)
  have rd : Recovers P Z A := by
    refine ⟨hZm, fun Y => shW fun s => q (Y s), meas_shW.comp ?_, ae_of_all _ fun _ => rfl⟩
    exact Measurable.of_eval fun s => hq.comp (measurable_pi_apply s)
  let F := fdProper (P := P) (h := h) N6_4Fin.greenian_hWin hsp.1 hG
  have hst : Star F Z A := by
    refine star_of_strip F rd fun m O hO hs B hB => ?_
    refine N25_1Fin.known_congr ?_ (known_banks hi hK hw hu hZ m hO hs hB)
    filter_upwards [hA] with g g1
    show (H \ points (A g) ⊆ points O ∧ _) ↔ _
    rw [g1, Set.sdiff_sdiff_right_self]
  have hr : Reg (.proper hWin μ) P A := ⟨ae_of_all _ fun g z hz => hz.1, ae_of_all _ fun g =>
    LQGMetric.zbAdmissible_of_subset_H fun z hz => hz.1⟩
  obtain ⟨M, hM⟩ := exists_germMean' F (Or.inl ⟨rfl, rfl⟩) rd hst hr
  have hS : SplitMean (.proper hWin μ) P (readSigma P fun g => (Z g, M g)) h A M := hM.2
  have hle := N30_2Ker.readSigma_le (P := P) (fun g => (Z g, M g))
  obtain ⟨-, -, -, hg⟩ := N27_3K1.green_of_split hle hG.2.1.aemeasurable hS
  have hg' : GreenGiven P (readSigma P fun g => (Z g, M g)) h M fun g => H \ trc u (Z g) := by
    refine ⟨hg.1, hg.2.1, fun φ => (hg.2.2 φ).trans ?_⟩
    filter_upwards [hA] with g g1
    show charGaussian _ (greenCov (points (A g)) φ φ) = _
    rw [g1]
  have hharm : ∀ᵐ g ∂P, HarmonicDist (M g) (H \ trc u (Z g)) := by
    filter_upwards [hA, hS.2.2.2.1] with g g1 g2; rw [← g1]; exact g2
  refine ⟨M, hg', hharm, ?_⟩
  have hopen : ∀ᵐ g ∂P, IsOpen (H \ trc u (Z g)) := by
    filter_upwards [hA] with g g1; rw [← g1]; exact (A g).isOpen
  have hC : N26_2.ConditionalField (readSigma P fun g => (Z g, M g)) P h M := ⟨hle, ⟨hg'.1, hg'.2.1⟩, fun φ =>
    N4_5M.condExp_of_greenGiven hg' (hopen.mono fun g hg => ⟨hg, sdiff_subset⟩) φ (N26_1Fin.gff_integrable hG φ)⟩
  have h1 := N29_8Fin.disk_log (readSigma P fun g => (Z g, M g)) (K := fun g => (H \ trc u (Z g))ᶜ) N6_4Fin.greenian_hWin hsp.1 hG hC (by
    filter_upwards [hopen, hharm] with g h1 h2
    refine ⟨h1.isClosed_compl, ?_⟩
    have e : points hWin \ (H \ trc u (Z g))ᶜ = H \ trc u (Z g) := by
      rw [Set.sdiff_compl]; exact inter_eq_self_of_subset_right sdiff_subset
    rw [e]; exact h2)
  filter_upwards [h1] with g hg1
  exact grow_of (hg1 rfl hsp.2.1)

end IGBlueprint.Lib.N66_1Fin
