import IGBlueprint.Lib.PrintedP1TailApprox
import IGBlueprint.Lib.PrintedP1TailBound
import IGBlueprint.Lib.PrintedP1TailTrunc
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N26_1FinRecover

/-!
# The difference of two grounded means belongs to the zero boundary space off the later path

For a path stopped at two times, the difference of the harmonic representatives of the two grounded
means, cut off by a smooth function whose support misses the part of the path between the two times, is a
member of the zero boundary space of the complement of the earlier trace and that part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ContDiff ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N21_3

variable {U : Window}

/-- Off the earlier trace the stopped path has at the earlier time the mean of the whole path. -/
lemma mean_absolute_eq {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed)
    (h0 : Tendsto e.η atBot (𝓝 0)) :
    EqOn ((e.absolute T).mean p s) (e.mean p s) (e.outside s) := by
  have hext : (e.absolute T).exterior s = e.exterior s := by rw [exterior_absolute, min_eq_right hs]
  intro z hz
  by_cases hn : z ∈ e.exterior s
  · unfold PlaneRay.mean
    rw [hext, ite_eq_left hn, ite_eq_left hn, extMean_absolute hs p]
  have hz0 : z ≠ 0 := fun h => hz (h.symm ▸ mem_insert 0 _)
  have hne := starts_exterior_of_tendsto h0 hz0
  have hle : e.loss z ≤ s := csSup_le hne fun t ht => le_of_not_gt fun h =>
    hn (unboundedComp_anti (trace_mono e h.le) ht)
  have hloss : (e.absolute T).loss z = e.loss z := by
    unfold PlaneRay.loss
    rw [exterior_times_absolute hs hn]
  have h : (fun t => (e.absolute T).extMean p t z) =ᶠ[𝓝[<] (e.loss z)] fun t => e.extMean p t z := by
    filter_upwards [self_mem_nhdsWithin (s := Iio (e.loss z))] with t ht
    exact congrFun (extMean_absolute ((mem_Iio.1 ht).le.trans (hle.trans hs)) p) z
  have hn' : z ∉ (e.absolute T).exterior s := by rwa [hext]
  unfold PlaneRay.mean
  rw [ite_eq_right hn', ite_eq_right hn, hloss]
  unfold limUnder
  rw [Filter.map_congr h]

/-- What is left of a representative of a grounded mean after the cut-off mean of the path is taken
away belongs to the zero boundary space of the complement of the trace. -/
lemma dirichletMember_ground {p : Seed} {m : ℂ → ℝ} (hm : IGBlueprint.Harmonic (points U) m)
    {e : PlaneRay} {s : ℝ} (hK : IsClosed (e.trace s)) (hKU : e.trace s ⊆ points U) {M : Fld U}
    (hM : e.grounded p m s M) (B : Window) (hB : points B = points U \ e.trace s)
    (hZB : ZBAdmissible B) {g : ℂ → ℝ} (hg : IGBlueprint.Harmonic (points B) g)
    (hr : Represents M (points B) g) {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1) :
    ContinuousOn (fun z => g z - (m z + ψ z * (e.mean p s z - m z))) (points B) ∧
      dirichletMember B (fun z => g z - (m z + ψ z * (e.mean p s z - m z))) := by
  have hBU : points B ⊆ points U := hB ▸ sdiff_subset
  have hgc : ContinuousOn g (points B) := fun z hz => (hg z hz).1.continuousAt.continuousWithinAt
  have hbc : ContinuousOn (fun z => m z + ψ z * (e.mean p s z - m z)) (points B) := by
    intro z hz
    have hzo : z ∈ e.outside s := (hB ▸ hz : z ∈ points U \ e.trace s).2
    have hmc := (hm z (hBU hz)).1.continuousAt
    exact (hmc.add (hψ.1.continuous.continuousAt.mul
      ((hM.1.1 z hzo).1.continuousAt.sub hmc))).continuousWithinAt
  refine ⟨hgc.sub hbc, ?_⟩
  obtain ⟨S, hS, hSs⟩ := sourceTerm_test p s hm hM.1 hK hKU hψ
  let S' : Test B := ⟨S, S.contDiff, S.hasCompactSupport, by
    show tsupport S ⊆ points B
    rw [hB]
    exact hSs⟩
  refine ⟨‖zbRiesz B S'‖ ^ 2, sq_nonneg _, fun φ => ?_⟩
  let φ' : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hBU⟩
  have hφ' : tsupport φ' ⊆ points U \ e.trace s := by
    rw [← hB]
    exact φ.tsupport_subset
  have h1 := hM.2 ψ hψ φ' hφ'
  have h2 := hr φ' (show tsupport φ' ⊆ points B from φ.tsupport_subset)
  have hpair : ∫ z, (g z - (m z + ψ z * (e.mean p s z - m z))) * φ z
      = ⟪zbRiesz B S', zbRiesz B φ⟫ := by
    have i1 := integrable_mul_test hgc φ
    have i2 := integrable_mul_test hbc φ
    have e1 : ∫ z, (g z - (m z + ψ z * (e.mean p s z - m z))) * φ z
        = (∫ z, g z * φ z) - ∫ z, (m z + ψ z * (e.mean p s z - m z)) * φ z := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun z => sub_mul _ _ _)
    have e2 : greenCov (points B) S' φ = greenCov (points U \ e.trace s)
        (e.sourceTerm p s m ψ) φ' := by
      rw [hB, ← hS]
      rfl
    rw [e1, show ∫ z, g z * φ z = M φ' from h2.symm, h1]
    rw [show against (m + ψ * (e.mean p s - m)) φ'
      = ∫ z, (m z + ψ z * (e.mean p s z - m z)) * φ z from rfl, add_sub_cancel_left, ← e2]
    exact zeroGFFTestCov_eq_inner hZB S' φ
  have e4 : greenCov (points B) φ φ = ‖zbRiesz B φ‖ ^ 2 := by
    show zeroGFFTestCov (B : Set ℂ) φ φ = _
    rw [zeroGFFTestCov_eq_inner hZB, real_inner_self_eq_norm_sq]
  rw [hpair, e4, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- Membership is closed under sums of continuous functions. -/
lemma dirichletMember_add' {A : Window} {f g : ℂ → ℝ} (hf : ContinuousOn f (points A))
    (hg : ContinuousOn g (points A)) (mf : dirichletMember A f) (mg : dirichletMember A g) :
    dirichletMember A (fun z => f z + g z) := by
  obtain ⟨C, hC, hf'⟩ := mf
  obtain ⟨D, hD, hg'⟩ := mg
  refine ⟨2 * (C + D), by positivity, fun φ => ?_⟩
  have e : ∫ z, (f z + g z) * φ z = (∫ z, f z * φ z) + ∫ z, g z * φ z := by
    rw [← integral_add (integrable_mul_test hf φ) (integrable_mul_test hg φ)]
    exact integral_congr_ae (Eventually.of_forall fun z => add_mul _ _ _)
  rw [e]
  nlinarith [hf' φ, hg' φ, sq_nonneg ((∫ z, f z * φ z) - ∫ z, g z * φ z)]

/-- A function which is bounded near every point of a compact set, inside a set, is bounded on the
intersection. -/
private lemma bounded_of_local {A K : Set ℂ} (hK : IsCompact K) {u : ℂ → ℝ}
    (h : ∀ w ∈ K, ∃ M : ℝ, ∀ᶠ z in 𝓝 w, z ∈ A → |u z| ≤ M) :
    ∃ M : ℝ, ∀ z ∈ A, z ∈ K → |u z| ≤ M := by
  have key : ∃ M : ℝ, ∀ z ∈ K, z ∈ A → |u z| ≤ M := by
    refine hK.induction_on (p := fun S => ∃ M : ℝ, ∀ z ∈ S, z ∈ A → |u z| ≤ M)
      ⟨0, fun z hz => hz.elim⟩ (fun s t hst ⟨M, hM⟩ => ⟨M, fun z hz => hM z (hst hz)⟩)
      (fun s t ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun z hz hzA => ?_⟩) fun w hw => ?_
    · rcases hz with hz | hz
      · exact (hM z hz hzA).trans (le_max_left _ _)
      · exact (hN z hz hzA).trans (le_max_right _ _)
    · obtain ⟨M, hM⟩ := h w hw
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hM, M, fun z hz => hz⟩
  obtain ⟨M, hM⟩ := key
  exact ⟨M, fun z hzA hzK => hM z hzK hzA⟩

/-- **The cut-off difference of the two grounded means is a member of the zero boundary space.** -/
theorem dirichletMember_diff {m : ℂ → ℝ} (hU : properData U m) {p : Seed} (hp : p.good)
    {e : PlaneRay} {t1 t2 : ℝ} (h12 : t1 ≤ t2) (hg : e.geometricTo t2) (hco : e.coherentTo t2)
    (hc : Continuous e.η) (hKU : e.trace t2 ⊆ points U) {Mi Mj : Fld U}
    (hMi : (e.absolute t1).grounded p m t1 Mi) (hMj : e.grounded p m t2 Mj) {gi gj : ℂ → ℝ}
    (hgi : IGBlueprint.Harmonic (points U \ e.trace t1) gi)
    (hri : Represents Mi (points U \ e.trace t1) gi)
    (hgj : IGBlueprint.Harmonic (points U \ e.trace t2) gj)
    (hrj : Represents Mj (points U \ e.trace t2) gj) {L : Set ℂ} (hL : IsClosed L)
    (hLs : e.η '' Icc t1 t2 ⊆ L) (A : Window) (hA : points A = points U \ (e.trace t1 ∪ L))
    (hP : ∀ t, t = t1 ∨ t = t2 → ∀ (c : ℂ) (R : ℝ), ∃ Cp : ℝ,
      ∀ f ∈ zeroSpace (points U \ e.trace t),
        ∫ x in ball c R, f x ^ 2 ≤ Cp * ∫ x, ‖fderiv ℝ f x‖ ^ 2)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχL : Disjoint (tsupport χ) L) :
    dirichletMember A (fun z => χ z * (gj z - gi z)) := by
  have h0 : Tendsto e.η atBot (𝓝 0) := hg.1
  have hclosed : ∀ t, IsClosed (e.trace t) := fun t =>
    (IGBlueprint.PrintedIV.Same.isCompact_trace_cont hc h0 t).isClosed
  have h12s : e.trace t1 ⊆ e.trace t2 := trace_mono e h12
  have h2sub : e.trace t2 ⊆ e.trace t1 ∪ L := by
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl (mem_insert _ _)
    rcases le_or_gt u t1 with h | h
    · exact Or.inl (mem_insert_of_mem _ (mem_image_of_mem _ h))
    · exact Or.inr (hLs (mem_image_of_mem _ ⟨h.le, hu⟩))
  have hAU : points A ⊆ points U := hA ▸ sdiff_subset
  let A1 : Window := ⟨points U \ e.trace t1, U.isOpen.sdiff (hclosed _)⟩
  let A2 : Window := ⟨points U \ e.trace t2, U.isOpen.sdiff (hclosed _)⟩
  have hAA2 : points A ⊆ points A2 := by
    rw [hA]
    exact sdiff_subset_sdiff_right h2sub
  have hAA1 : points A ⊆ points A1 := by
    rw [hA]
    exact sdiff_subset_sdiff_right subset_union_left
  have hZ : ∀ B : Window, points B ⊆ points U → ZBAdmissible B := fun B hB =>
    InteractingSLE.GFF.zbAdmissible_mono (show B ≤ U from hB) hU.1.2
  have hm : IGBlueprint.Harmonic (points U) m := hU.2.2.2.2
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N26_1Fin.exists_plateau
    (IGBlueprint.PrintedIV.Same.isCompact_trace_cont hc h0 t2) hKU
  have htr1 : (e.absolute t1).trace t1 = e.trace t1 := by rw [trace_absolute, min_self]
  have hψ1 : plateau ((e.absolute t1).trace t1) U ψ 1 := by
    obtain ⟨hs, hsc, hsU, V, hV, hKV, hone⟩ := hψ
    exact ⟨hs, hsc, hsU, V, hV, htr1.symm ▸ h12s.trans hKV, hone⟩
  have v2 := dirichletMember_ground hm (hclosed t2) hKU hMj A2 rfl (hZ A2 sdiff_subset) hgj hrj hψ
  have v1 := dirichletMember_ground hm (htr1.symm ▸ hclosed t1) (htr1.symm ▸ h12s.trans hKU) hMi A1
    (by rw [htr1]; rfl) (hZ A1 sdiff_subset) hgi hri hψ1
  set v2f : ℂ → ℝ := fun z => gj z - (m z + ψ z * (e.mean p t2 z - m z)) with hv2f
  set h1f : ℂ → ℝ := (e.absolute t1).mean p t1 with hh1f
  set v1f : ℂ → ℝ := fun z => gi z - (m z + ψ z * (h1f z - m z)) with hv1f
  set u : ℂ → ℝ := fun z => e.mean p t2 z - h1f z with hu
  set ζ : ℂ → ℝ := fun z => χ z * ψ z with hζ
  have hA0 : ZBAdmissible A := hZ A hAU
  obtain ⟨R, hR⟩ := hχc.isBounded.subset_ball 0
  have hmul : ∀ (t : ℝ), t = t1 ∨ t = t2 → ∀ B : Window, points B = points U \ e.trace t →
      points A ⊆ points B → tsupport χ ∩ points B ⊆ points A → ∀ v : ℂ → ℝ,
      ContinuousOn v (points B) → dirichletMember B v → dirichletMember A (fun z => χ z * v z) := by
    intro t ht B hB hAB hs v hvc hv
    obtain ⟨Cp, hCp⟩ := hP t ht 0 R
    exact dirichletMember_mul hA0 (hZ B (hB ▸ sdiff_subset)) hAB hvc hv hχ hχc hs hR (hB.symm ▸ hCp)
  have m2 := hmul t2 (Or.inr rfl) A2 rfl hAA2 (fun z hz => hA.symm ▸ ⟨hz.2.1, fun h => h.elim
    (fun h => hz.2.2 (h12s h)) (fun h => disjoint_left.1 hχL hz.1 h)⟩) v2f v2.1 v2.2
  have m1 := hmul t1 (Or.inl rfl) A1 rfl hAA1 (fun z hz => hA.symm ▸ ⟨hz.2.1, fun h => h.elim
    (fun h => hz.2.2 h) (fun h => disjoint_left.1 hχL hz.1 h)⟩) (fun z => -v1f z) v1.1.neg
    (by
      obtain ⟨C, hC, h⟩ := v1.2
      refine ⟨C, hC, fun φ => ?_⟩
      simp only [neg_mul, integral_neg, neg_sq]
      exact h φ)
  have huA : IGBlueprint.Harmonic (points A) u := by
    intro z hz
    have hz2 : z ∈ e.outside t2 := (hAA2 hz).2
    have hz1 : z ∈ (e.absolute t1).outside t1 := by
      show z ∈ ((e.absolute t1).trace t1)ᶜ
      rw [htr1]
      exact (hAA1 hz).2
    exact (hMj.1.1 z hz2).sub (hMi.1.1 z hz1)
  have mu : dirichletMember A (fun z => ζ z * u z) := by
    rcases (points A).eq_empty_or_nonempty with hne | hne
    · refine ⟨0, le_rfl, fun φ => ?_⟩
      have h : ∀ z, φ z = 0 := fun z => image_eq_zero_of_notMem_tsupport fun h => by
        have := φ.tsupport_subset h
        rw [show (A : Set ℂ) = ∅ from hne] at this
        exact this
      simp [h]
    have hζs : ContDiff ℝ ∞ ζ := hχ.mul hψ.1
    have hζc : HasCompactSupport ζ := hχc.mul_right
    have hsupp : ∀ z ∈ tsupport ζ, z ∈ tsupport χ ∧ z ∈ points U := fun z hz =>
      ⟨tsupport_mul_subset_left hz, hψ.2.2.1 (tsupport_mul_subset_right hz)⟩
    have hlim : ∀ w ∈ tsupport ζ, w ∉ points A → Tendsto u (𝓝[points A] w) (𝓝 0) := by
      intro w hw hwA
      obtain ⟨hwχ, hwU⟩ := hsupp w hw
      have hwL : w ∉ L := disjoint_left.1 hχL hwχ
      have hw1 : w ∈ e.trace t1 := by
        by_contra h
        exact hwA (hA.symm ▸ ⟨hwU, fun h' => h'.elim h hwL⟩)
      have hout : points A ⊆ (e.trace t1)ᶜ := fun z hz => (hAA1 hz).2
      have heq : ∀ z ∈ points A, e.mean p t1 z = h1f z := fun z hz =>
        (mean_absolute_eq le_rfl p h0 (hout hz)).symm
      rcases h12.eq_or_lt with h | h
      · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
        show (0 : ℝ) = e.mean p t2 z - h1f z
        rw [← h, heq z hz, sub_self]
      obtain ⟨r, hr, hrL⟩ := nhds_basis_closedBall.mem_iff.1 (hL.isOpen_compl.mem_nhds hwL)
      have hfar : Disjoint (e.η '' Icc t1 t2) (closedBall w r) :=
        disjoint_left.2 fun z hz hzb => hrL hzb (hLs hz)
      have key := tail_bank_values hp hg hco h le_rfl hMj.1 w hfar w ⟨hw1, mem_ball_self hr⟩
      refine (key.mono_left (nhdsWithin_mono _ hout)).congr'
        (eventually_nhdsWithin_of_forall fun z hz => ?_)
      show e.mean p t2 z - e.mean p t1 z = e.mean p t2 z - h1f z
      rw [heq z hz]
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ points A, z ∈ tsupport ζ → |u z| ≤ M := by
      refine bounded_of_local hζc.isCompact fun w hw => ?_
      by_cases hwA : w ∈ points A
      · refine ⟨|u w| + 1, ?_⟩
        have h := (huA w hwA).1.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one |u w|))
        exact h.mono fun z hz _ => hz.le
      refine ⟨1, ?_⟩
      have h := (hlim w hw hwA).abs
      rw [abs_zero] at h
      exact (eventually_nhdsWithin_iff.1 (h.eventually (gt_mem_nhds one_pos))).mono
        fun z hz hzA => (hz hzA).le
    exact dirichletMember_trunc hA0 hne huA hζs hζc hM ∅ fun w hw _ hwA _ => hlim w hw hwA
  have c2 : ContinuousOn (fun z => χ z * v2f z) (points A) :=
    hχ.continuous.continuousOn.mul (v2.1.mono hAA2)
  have c1 : ContinuousOn (fun z => χ z * -v1f z) (points A) :=
    hχ.continuous.continuousOn.mul (v1.1.neg.mono hAA1)
  have cu : ContinuousOn (fun z => ζ z * u z) (points A) :=
    (hχ.continuous.mul hψ.1.continuous).continuousOn.mul fun z hz =>
      (huA z hz).1.continuousAt.continuousWithinAt
  have e : (fun z => χ z * (gj z - gi z))
      = fun z => (ζ z * u z + χ z * v2f z) + χ z * -v1f z := by
    funext z
    simp only [hζ, hu, hv2f, hv1f]
    ring
  rw [e]
  exact dirichletMember_add' (cu.add c2) c1 (dirichletMember_add' cu c2 mu m2) m1

end IGBlueprint.PrintedIV.Tail
