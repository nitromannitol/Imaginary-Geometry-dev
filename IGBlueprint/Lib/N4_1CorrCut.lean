import IGBlueprint.Lib.N4_1Corr
import QuantumZipper.Proofs.Thm18.LWExc2Refl
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Node 4.1, the corridor clause: cutting a harmonic function off near the flat base

IG.tex 1466-1470: "Cut the correction and mean difference off between the middle cap and
artificial boundary. They now belong to `H¹₀(C)` since they vanish linearly at the base."
A harmonic function on the corridor tending to `0` at the contact segments extends across them
by odd reflection (`QuantumZipper.Thm18Asm.LWFar.harmReflectStmt_holds`, Ahlfors' reflection
principle), so it is `O(Im z)` with bounded gradient near the base; cut off by a smooth function
equal to `1` on the closed observation window it is a `HalfCut` shift.

* `exists_local_reflection`, `exists_local_bound`: the reflection and the local bounds;
* **`exists_halfCut`**: the cut shift, equal to the harmonic function on the observation window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

/-- **Odd reflection across a segment where a harmonic function tends to zero.** -/
theorem exists_local_reflection {g : ℂ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hgh : InnerProductSpace.HarmonicOnNhd g (QuantumZipper.H ∩ ball (x : ℂ) r))
    (hg0 : ∀ t ∈ Ioo (x - r) (x + r), Tendsto g (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∃ V : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd V (ball (x : ℂ) ρ) ∧
      (∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) ρ, V z = g z) ∧
      ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → V z = 0 := by
  classical
  set v : ℂ → ℝ := fun z => if 0 < z.im then g z else 0 with hv
  have hvg : ∀ z ∈ QuantumZipper.H, v z = g z := fun z hz => if_pos hz
  have hHo : IsOpen (QuantumZipper.H ∩ ball (x : ℂ) r) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hvh : InnerProductSpace.HarmonicOnNhd v (QuantumZipper.H ∩ ball (x : ℂ) r) := by
    intro z hz
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hgh z hz)
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz.1] with w hw
    exact hvg w hw
  have hv0 : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → v z = 0 := fun z _ hz => by
    simp [hv, hz]
  have hvc : ContinuousOn v (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
    intro z ⟨hz, hzB⟩
    rcases (show (0 : ℝ) ≤ z.im from hz).lt_or_eq with hpos | h0
    · have hc : ContinuousAt v z :=
        ((hvh z ⟨hpos, hzB⟩).1.continuousAt)
      exact hc.continuousWithinAt
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
      have hre : z.re ∈ Ioo (x - r) (x + r) := by
        have h1 : dist (z.re : ℂ) (x : ℂ) < r := by rw [← hzr]; exact hzB
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
        constructor <;> linarith [abs_lt.1 h1]
      have hvz : v z = 0 := hv0 z hzB h0.symm
      rw [ContinuousWithinAt, hvz]
      have hsub : QuantumZipper.Hbar ∩ ball (x : ℂ) r ⊆
          QuantumZipper.H ∪ {w : ℂ | w.im = 0} := fun w ⟨hw, _⟩ =>
        (show (0 : ℝ) ≤ w.im from hw).lt_or_eq.elim Or.inl (fun h => Or.inr h.symm)
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ hsub)
      rw [nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · have h1 := hg0 z.re hre
        rw [← hzr] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hvg w hw).symm
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (show v w = 0 by simp [hv, show w.im = 0 from hw]).symm
  obtain ⟨ρ, hρ, hρr, V, hVh, hVv⟩ :=
    QuantumZipper.Thm18Asm.LWFar.harmReflectStmt_holds v x r hr hvh hvc hv0
  refine ⟨ρ, hρ, hρr, V, hVh, fun z hz => ?_, fun z hz h0 => ?_⟩
  · rw [hVv ⟨show (0 : ℝ) ≤ z.im from le_of_lt hz.1, hz.2⟩, hvg z hz.1]
  · rw [hVv ⟨show (0 : ℝ) ≤ z.im by rw [h0], hz⟩]
    exact hv0 z (ball_subset_ball hρr hz) h0

theorem contDiffOn_of_harmonic {V : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hV : InnerProductSpace.HarmonicOnNhd V U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V U := fun z hz =>
  ((HarmonicAt.analyticAt (hV z hz)).contDiffAt).contDiffWithinAt

/-- **Linear vanishing at the base** of a harmonic function vanishing on a real diameter. -/
theorem exists_local_bound {V : ℂ → ℝ} {x ρ : ℝ} (hρ : 0 < ρ)
    (hV : InnerProductSpace.HarmonicOnNhd V (ball (x : ℂ) ρ))
    (hV0 : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → V z = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ ball (x : ℂ) (ρ / 2), |V z| ≤ L * |z.im| ∧ ‖fderiv ℝ V z‖ ≤ L := by
  have hc := contDiffOn_of_harmonic isOpen_ball hV
  have hsub : closedBall (x : ℂ) (ρ / 2) ⊆ ball (x : ℂ) ρ := closedBall_subset_ball (by linarith)
  have hfc : ContinuousOn (fderiv ℝ V) (closedBall (x : ℂ) (ρ / 2)) :=
    (hc.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsub
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (x : ℂ) (ρ / 2)).exists_bound_of_continuousOn hfc
  refine ⟨max L₀ 0, le_max_right _ _, fun z hz => ?_⟩
  have hdiff : ∀ w ∈ ball (x : ℂ) (ρ / 2), DifferentiableAt ℝ V w := fun w hw =>
    (hc.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hw))).differentiableAt
      (by simp)
  have hbd : ∀ w ∈ ball (x : ℂ) (ρ / 2), ‖fderiv ℝ V w‖ ≤ max L₀ 0 := fun w hw =>
    (hL₀ w (ball_subset_closedBall hw)).trans (le_max_left _ _)
  refine ⟨?_, hbd z hz⟩
  have hre : ((z.re : ℝ) : ℂ) ∈ ball (x : ℂ) (ρ / 2) := by
    have h1 : dist ((z.re : ℝ) : ℂ) (x : ℂ) ≤ dist z (x : ℂ) := by
      rw [Complex.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : z.re - x = (z - x).re := by simp
      rw [this]
      exact Complex.abs_re_le_norm _
    exact lt_of_le_of_lt h1 hz
  have hmv := (convex_ball (x : ℂ) (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => hdiff w hw) hbd hre hz
  have hV0' : V ((z.re : ℝ) : ℂ) = 0 :=
    hV0 _ (ball_subset_ball (by linarith) hre) (by simp)
  rw [hV0', sub_zero, Real.norm_eq_abs] at hmv
  have e : ‖z - ((z.re : ℝ) : ℂ)‖ = |z.im| := by
    have : z - ((z.re : ℝ) : ℂ) = ((z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rwa [e] at hmv

end IGBlueprint.Lib.N4_1

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

/-- **The cut shift** of a harmonic function on the corridor tending to zero at the contacts:
smooth on `ℍ`, linear at the base, carried by a compact set whose part in `ℍ` lies in the
corridor, and equal to the function on the observation window. -/
theorem exists_halfCut {O Ob : Window} (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (points O))
    (hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℝ, HalfCut O G ∧ ∀ z ∈ points Ob, G z = g z := by
  classical
  set L := closure (points Ob) with hL
  have hLim : ∀ z ∈ L, 0 ≤ z.im := by
    have : L ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z hz => show (0 : ℝ) ≤ z.im from
        le_of_lt (show 0 < z.im from hOH (hObO hz)))
        (isClosed_le continuous_const Complex.continuous_im)
    exact fun z hz => this hz
  -- the local data at each base point
  have hstep : ∀ x : {x : ℝ // (x : ℂ) ∈ L}, ∃ ρ : ℝ, 0 < ρ ∧
      ball ((x : ℝ) : ℂ) ρ ∩ H ⊆ points O ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ ball ((x : ℝ) : ℂ) ρ, 0 < z.im → |g z| ≤ M * z.im ∧ ‖fderiv ℝ g z‖ ≤ M := by
    rintro ⟨x, hx⟩
    obtain ⟨r, hr, hrO, hr0⟩ := hloc x hx
    have hgh : InnerProductSpace.HarmonicOnNhd g (QuantumZipper.H ∩ ball (x : ℂ) r) :=
      hg.mono fun z hz => hrO ⟨hz.2, hz.1⟩
    obtain ⟨ρ, hρ, hρr, V, hVh, hVg, hV0⟩ := exists_local_reflection hr hgh hr0
    obtain ⟨M, hM0, hM⟩ := exists_local_bound hρ hVh hV0
    refine ⟨ρ / 2, by linarith, fun z hz => hrO ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩,
      M, hM0, fun z hz hzi => ?_⟩
    have hzB : z ∈ QuantumZipper.H ∩ ball (x : ℂ) ρ := ⟨hzi, ball_subset_ball (by linarith) hz⟩
    have hev : V =ᶠ[𝓝 z] g := by
      filter_upwards [(QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hzB] with w hw
      exact hVg w hw
    obtain ⟨h1, h2⟩ := hM z hz
    rw [← hVg z hzB, ← hev.fderiv_eq]
    exact ⟨by rwa [abs_of_pos hzi] at h1, h2⟩
  choose ρ hρ hρO M hM0 hM using hstep
  -- a finite cover of the base points
  set A := L ∩ {z : ℂ | z.im = 0} with hAdef
  have hA : IsCompact A := hObc.inter_right (isClosed_eq Complex.continuous_im continuous_const)
  have hcov : A ⊆ ⋃ i : {x : ℝ // (x : ℂ) ∈ L}, ball ((i : ℝ) : ℂ) (ρ i) := by
    intro z hz
    have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [show z.im = 0 from hz.2])
    have hmem : ((z.re : ℝ) : ℂ) ∈ L := hzr.symm ▸ hz.1
    refine mem_iUnion.2 ⟨⟨z.re, hmem⟩, ?_⟩
    show dist z ((z.re : ℝ) : ℂ) < ρ ⟨z.re, hmem⟩
    rw [dist_eq_zero.2 hzr.symm]
    exact hρ _
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover _ (fun i => isOpen_ball) hcov
  set N := ⋃ i ∈ t, ball ((i : ℝ) : ℂ) (ρ i) with hN
  have hNo : IsOpen N := isOpen_biUnion fun i _ => isOpen_ball
  have hNO : N ∩ H ⊆ points O := by
    intro z ⟨hz, hzH⟩
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hz
    exact hρO i ⟨hi, hzH⟩
  have hLU : L ⊆ N ∪ points O := by
    intro z hz
    rcases (hLim z hz).lt_or_eq with hpos | h0
    · exact Or.inr (hclO ⟨hz, hpos⟩)
    · exact Or.inl (ht ⟨hz, h0.symm⟩)
  obtain ⟨K, hK, hLK, hKU⟩ := exists_compact_between hObc (hNo.union O.isOpen) hLU
  obtain ⟨ψ, hψs, hψr, hψsupp, hψ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior isClosed_closure hLK
  have hKH : K ∩ H ⊆ points O := fun z ⟨hzK, hzH⟩ =>
    (hKU hzK).elim (fun h => hNO ⟨h, hzH⟩) id
  have hψK : ∀ z, z ∉ K → ψ z = 0 := fun z hz => by
    by_contra h
    have : z ∈ Function.support ψ := h
    rw [hψsupp] at this
    exact hz (interior_subset this)
  have hψev : ∀ z, z ∉ K → ψ =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    have hts : tsupport ψ ⊆ K := closure_minimal
      (fun w hw => by rw [hψsupp] at hw; exact interior_subset hw) hK.isClosed
    exact notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hts h)
  have hψle : ∀ z, |ψ z| ≤ 1 := fun z => by
    obtain ⟨h0, h1⟩ := hψr (mem_range_self z)
    rw [abs_of_nonneg h0]; exact h1
  -- the bounds away from the base
  set E := K \ N with hEdef
  have hE : IsCompact E := hK.diff hNo
  have hEO : E ⊆ points O := fun z hz => (hKU hz.1).resolve_left hz.2
  have hgc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (points O) :=
    contDiffOn_of_harmonic O.isOpen hg
  obtain ⟨A₁, hA₁⟩ := hE.exists_bound_of_continuousOn (hgc.continuousOn.mono hEO)
  obtain ⟨A₂, hA₂⟩ := hE.exists_bound_of_continuousOn
    ((hgc.continuousOn_fderiv_of_isOpen O.isOpen (by simp)).mono hEO)
  obtain ⟨δ, hδ, hδE⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ E, δ ≤ z.im := by
    rcases E.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact absurd hz (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hE.exists_isMinOn hne Complex.continuous_im.continuousOn
      exact ⟨z₀.im, hOH (hEO hz₀), fun z hz => hmin hz⟩
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro hK hψK
  obtain ⟨Bψ, hBψ⟩ := (hψs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv (𝕜 := ℝ))
  set Mg : ℝ := (∑ i ∈ t, M i) + max A₁ 0 / δ + max A₂ 0 with hMg
  have hsum0 : 0 ≤ ∑ i ∈ t, M i := Finset.sum_nonneg fun i _ => hM0 i
  have hMg0 : 0 ≤ Mg := by positivity
  have key : ∀ z ∈ K, 0 < z.im → |g z| ≤ Mg * z.im ∧ ‖fderiv ℝ g z‖ ≤ Mg := by
    intro z hzK hzi
    by_cases hzN : z ∈ N
    · obtain ⟨i, hit, hi⟩ := mem_iUnion₂.1 hzN
      obtain ⟨h1, h2⟩ := hM i z hi hzi
      have hle : M i ≤ Mg := by
        have := Finset.single_le_sum (fun j _ => hM0 j) hit
        have : 0 ≤ max A₁ 0 / δ + max A₂ 0 := by positivity
        linarith
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle hzi.le), h2.trans hle⟩
    · have hzE : z ∈ E := ⟨hzK, hzN⟩
      have h1 : |g z| ≤ max A₁ 0 := (hA₁ z hzE).trans (le_max_left _ _)
      have h2 : ‖fderiv ℝ g z‖ ≤ max A₂ 0 := (hA₂ z hzE).trans (le_max_left _ _)
      have h3 : max A₁ 0 ≤ max A₁ 0 / δ * z.im := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (hδE z hzE) (le_max_right _ _)
      refine ⟨h1.trans (h3.trans (mul_le_mul_of_nonneg_right ?_ hzi.le)), h2.trans ?_⟩
      · have : 0 ≤ max A₂ 0 := le_max_right _ _
        linarith
      · have : 0 ≤ max A₁ 0 / δ := by positivity
        linarith
  set G : ℂ → ℝ := fun z => ψ z * g z with hG
  have hGev : ∀ z, z ∉ K → G =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hψev z hz] with w hw
    simp only [hG, hw, zero_mul]
  refine ⟨G, ⟨fun z hz => ?_, ⟨Mg + Mg * max R 0 * max Bψ 0, by positivity, fun z hz => ?_⟩,
    ⟨K, hK, hKH, fun z _ hGz => ?_⟩⟩, fun z hz => ?_⟩
  · by_cases hzK : z ∈ K
    · have hzO := hKH ⟨hzK, hz⟩
      exact (hψs.contDiffAt.mul (hgc.contDiffAt (O.isOpen.mem_nhds hzO))).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hGev z hzK)).contDiffWithinAt
  · have hzi : 0 < z.im := hz
    by_cases hzK : z ∈ K
    · obtain ⟨h1, h2⟩ := key z hzK hzi
      have hzO := hKH ⟨hzK, hz⟩
      have hR' : z.im ≤ max R 0 := by
        have := hR z hzK
        rw [Real.norm_eq_abs] at this
        exact (le_abs_self _).trans (this.trans (le_max_left _ _))
      have hextra : 0 ≤ Mg * max R 0 * max Bψ 0 := by positivity
      refine ⟨?_, ?_⟩
      · show |ψ z * g z| ≤ _
        rw [abs_mul]
        calc |ψ z| * |g z| ≤ 1 * (Mg * z.im) :=
              mul_le_mul (hψle z) h1 (abs_nonneg _) zero_le_one
          _ ≤ (Mg + Mg * max R 0 * max Bψ 0) * z.im := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hzi.le
      · have hdψ : DifferentiableAt ℝ ψ z := hψs.differentiable (by simp) z
        have hdg : DifferentiableAt ℝ g z :=
          (hgc.contDiffAt (O.isOpen.mem_nhds hzO)).differentiableAt (by simp)
        have e : fderiv ℝ G z = ψ z • fderiv ℝ g z + g z • fderiv ℝ ψ z := fderiv_mul hdψ hdg
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hψle z)).trans h2
        · rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul (h1.trans ?_) ((hBψ z).trans (le_max_left _ _)) (norm_nonneg _)
            (by positivity)
          exact mul_le_mul_of_nonneg_left hR' hMg0
    · have h0 : G z = 0 := by simp [hG, hψK z hzK]
      rw [h0, (hGev z hzK).fderiv_eq, fderiv_const_apply, norm_zero, abs_zero]
      exact ⟨by positivity, by positivity⟩
  · by_contra hzK
    exact hGz (by simp [hG, hψK z hzK])
  · have h1 : ψ z = 1 := (hψ1 z).1 (subset_closure hz)
    simp [hG, h1]

end IGBlueprint.Lib.N4_1
