import IGBlueprint.Lib.N22_1FinDict

/-!
# Node 22.1: a countable dictionary of splittings of a test (second part)

`exists_dict`: see the header of `N22_1FinDict`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal RealInnerProductSpace ContDiff

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB LQGMetric.MarkovNorm

variable {U : Opens ℂ}

/-- One splitting: `g` approximates the potential, `ψ` is the cutoff, `g'` corrects far away. -/
def farTest (ψ : ℂ → ℝ) (hψ : Mult ψ) (φ : TestC) (g : zsSub (U : Set ℂ)) : TestC :=
  mulT _ hψ.one_sub.smooth (φ - lapT g)

theorem ne_diff (hUne : (U : Set ℂ).Nonempty) {F : Set ℂ} (hF : IsCompact F) (hFU : F ⊆ U) :
    ((U : Set ℂ) ∩ Fᶜ).Nonempty := by
  by_contra h
  have hUF : (U : Set ℂ) ⊆ F := fun z hz => by
    by_contra hzF; exact h ⟨z, hz, hzF⟩
  have e : (U : Set ℂ) = F := Subset.antisymm hUF hFU
  have hcl : IsClopen (U : Set ℂ) := ⟨e ▸ hF.isClosed, U.isOpen⟩
  have h1 : (U : Set ℂ) = univ := hcl.eq_univ hUne
  exact noncompact_univ ℂ (h1 ▸ (e.symm ▸ hF : IsCompact (U : Set ℂ)))

theorem norm_grad_sq_le {A : Opens ℂ} (v : HE A) (g : zsSub (A : Set ℂ)) :
    En A g.1 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖v - gradLin A g‖ ^ 2 := by
  rw [← ngl]
  have h := norm_sub_le v (v - gradLin A g)
  rw [sub_sub_cancel] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖v‖ - ‖v - gradLin A g‖)]

theorem exists_far (hU : Anch U) {D : Opens ℂ} (hDne : (D : Set ℂ).Nonempty)
    (hDU : D ≤ U) {ψ : ℂ → ℝ} (hψ : Mult ψ)
    (hψD : ∀ f ∈ zeroSpace (U : Set ℂ), (fun z => (1 - ψ z) * f z) ∈ zeroSpace (D : Set ℂ))
    (φ : TestC) (g : zsSub (U : Set ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g' : zsSub (D : Set ℂ),
      ‖rz D (farTest ψ hψ φ g) - gradLin D g'‖ ^ 2 ≤ δ ∧
      greenCov U (mulT _ hψ.one_sub.smooth (farTest ψ hψ φ g - lapT g'))
        (mulT _ hψ.one_sub.smooth (farTest ψ hψ φ g - lapT g')) ≤ δ := by
  have hD : Anch D := hU.mono hDU
  obtain ⟨C, hC, h⟩ := gc_mul hD hDne hU (hDne.mono hDU) hψ.one_sub hψD
  have hε : 0 < √(δ / (C + 1)) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨g', hg'⟩ := exists_grad_approx hD (rz D (farTest ψ hψ φ g)) hε
  have h1 : ‖rz D (farTest ψ hψ φ g) - gradLin D g'‖ ^ 2 ≤ δ / (C + 1) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hg'.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h2 : δ / (C + 1) ≤ δ := div_le_self hδ.le (by linarith)
  refine ⟨g', h1.trans h2, (h _).trans ?_⟩
  rw [gc_sub_lap hD hDne]
  calc C * _ ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ (C + 1) * (δ / (C + 1)) := by gcongr; linarith
    _ = δ := by field_simp

/-- **The dictionary.** -/
theorem exists_dict (hU : Anch U) (hUne : (U : Set ℂ).Nonempty) {F : Set ℂ} (hF : IsCompact F)
    {O : Set ℂ} (hO : IsOpen O) (hFO : F ⊆ O) (hOU : O ⊆ U) (φ : TestC) (hφ : tsupport φ ⊆ U) :
    ∃ (θ : ℕ → ℕ → zsSub (U : Set ℂ)) (χ ξ : ℕ → ℕ → TestC) (W : Set ℂ), IsOpen W ∧ F ⊆ W ∧
      (∀ n j, φ = χ n j + ξ n j + lapT (θ n j)) ∧ (∀ n j, tsupport (χ n j) ⊆ O) ∧
      (∀ n j, tsupport (ξ n j) ⊆ U) ∧ (∀ n j, ∀ z ∈ W, ξ n j z = 0) ∧
      (∀ n j, greenCov U (ξ n j) (ξ n j) ≤ (1 / 8) ^ (n + j)) ∧
      ∀ K : Set ℂ, IsClosed K → IsConnected K → (0 : ℂ) ∈ K → (∃ z ∈ K, z ≠ 0) → K ⊆ F →
        ∀ n, ∃ j, tsupport (θ n j).1 ⊆ Kᶜ ∧ greenCov Kᶜ (χ n j) (χ n j) ≤ (1 / 4) ^ n ∧
          greenCov ((U : Set ℂ) ∩ Kᶜ) (χ n j + ξ n j : TestC) (χ n j + ξ n j : TestC) ≤
            (1 / 4) ^ n := by
  obtain ⟨ψ, hψ, hψc, hψO, W, hW, hFW, hψ1⟩ := exists_mult hF hO hFO
  let D : Opens ℂ := U ⊓ ⟨Fᶜ, hF.isClosed.isOpen_compl⟩
  have hDU : D ≤ U := inf_le_left
  have hDne : (D : Set ℂ).Nonempty := ne_diff hUne hF (hFO.trans hOU)
  have hD : Anch D := hU.mono hDU
  have hoff : tsupport (fun z => 1 - ψ z) ⊆ Fᶜ := fun z hz hzF => by
    have h1 : (Function.support fun z => 1 - ψ z) ⊆ Wᶜ := fun w hw hwW => hw (by
      show 1 - ψ w = 0; rw [hψ1 w hwW, sub_self])
    exact closure_minimal h1 hW.isClosed_compl hz (hFW hzF)
  have hψD : ∀ f ∈ zeroSpace (U : Set ℂ), (fun z => (1 - ψ z) * f z) ∈ zeroSpace (D : Set ℂ) :=
    fun f hf => mul_mem_zs hψ.one_sub.smooth hf fun z hz => ⟨hf.2.2 hz.2, hoff hz.1⟩
  obtain ⟨g, hg⟩ := exists_dense_family U
  choose g' hg1 hg2 using fun n j => exists_far hU hDne hDU hψ hψD φ (g j)
    (show (0 : ℝ) < (1 / 8) ^ (n + j) by positivity)
  let ξ₂ : ℕ → ℕ → TestC := fun n j => farTest ψ hψ φ (g j) - lapT (g' n j)
  let ζ : ℕ → TestC := fun j => φ - lapT (g j)
  let θ : ℕ → ℕ → zsSub (U : Set ℂ) := fun n j => g j + up hDU (g' n j)
  let χ : ℕ → ℕ → TestC := fun n j => mulT ψ hψ.smooth (ζ j + ξ₂ n j)
  let ξ : ℕ → ℕ → TestC := fun n j => mulT _ hψ.one_sub.smooth (ξ₂ n j)
  have hθ : ∀ n j, lapT (θ n j) = lapT (g j) + lapT (g' n j) := fun n j => by
    have : lapT (θ n j) = lapT (g j) + lapT (up hDU (g' n j)) :=
      cmTest_add (g j).2 (up hDU (g' n j)).2 (θ n j).2
    exact this
  have hsum : ∀ n j, φ = χ n j + ξ n j + lapT (θ n j) := fun n j => by
    rw [hθ]
    ext z
    show φ z = ψ z * ((φ z - lapT (g j) z) + ((1 - ψ z) * (φ z - lapT (g j) z) - lapT (g' n j) z)) +
      (1 - ψ z) * ((1 - ψ z) * (φ z - lapT (g j) z) - lapT (g' n j) z) +
      (lapT (g j) z + lapT (g' n j) z)
    ring
  have hlap : ∀ (f : zsSub (U : Set ℂ)), tsupport (lapT f) ⊆ U := fun f => by
    exact (LQGMetric.MarkovHarm.tsupport_cmTest_subset f.2).trans f.2.2.2
  refine ⟨θ, χ, ξ, W, hW, hFW, hsum, fun n j => (tsupport_mulT_left _ _ _).trans hψO,
    fun n j => ?_, fun n j z hz => ?_, hg2, ?_⟩
  · refine (tsupport_mulT_right _ _ _).trans ?_
    have h1 : tsupport (ζ j) ⊆ U := by
      have e : ζ j = φ + lapT (-(g j)) := by rw [lapT_neg]; rfl
      rw [e]
      exact (tsupport_add _ _).trans (union_subset hφ (hlap _))
    have h2 : tsupport (farTest ψ hψ φ (g j)) ⊆ U := (tsupport_mulT_right _ _ _).trans h1
    have e : ξ₂ n j = farTest ψ hψ φ (g j) + lapT (-(up hDU (g' n j))) := by rw [lapT_neg]; rfl
    rw [e]
    exact (tsupport_add _ _).trans (union_subset h2 (hlap _))
  · show (1 - ψ z) * _ = 0
    rw [hψ1 z hz, sub_self, zero_mul]
  intro K hKc hKconn h0 hpt hKF n
  let A : Opens ℂ := U ⊓ ⟨Kᶜ, hKc.isOpen_compl⟩
  let B : Opens ℂ := ⟨Kᶜ, hKc.isOpen_compl⟩
  have hAU : A ≤ U := inf_le_left
  have hDA : D ≤ A := inf_le_inf_left _ (show Fᶜ ⊆ Kᶜ from compl_subset_compl.2 hKF)
  have hA : Anch A := hU.mono hAU
  have hAne : (A : Set ℂ).Nonempty := hDne.mono hDA
  have hB : Anch B := anch_compl hKc hKconn h0 hpt
  have hBne : (B : Set ℂ).Nonempty := hAne.mono fun z hz => hz.2
  obtain ⟨C1, hC1, b1⟩ := gc_mul hA hAne hD hDne hψ.one_sub fun f hf =>
    mul_mem_zs hψ.one_sub.smooth hf fun z hz => hDA (hf.2.2 hz.2)
  obtain ⟨C2, hC2, b2⟩ := gc_mul hA hAne hB hBne hψ fun f hf =>
    mul_mem_zs hψ.smooth hf fun z hz => ⟨hOU (hψO hz.1), hf.2.2 hz.2⟩
  obtain ⟨C3, hC3, b3⟩ := gc_mul hA hAne hA hAne hψ.one_sub fun f hf =>
    mul_mem_zs hψ.one_sub.smooth hf fun z hz => hf.2.2 hz.2
  -- the energy of the corrector
  have e1 : ∀ j, En A (up hDA (g' n j)).1 ≤ 2 * C1 * greenCov A (ζ j) (ζ j) + 2 * (1 / 8) ^ (n + j) :=
    fun j => by
      rw [en_up]
      refine (norm_grad_sq_le (rz D (farTest ψ hψ φ (g j))) (g' n j)).trans ?_
      rw [← gc_self hD]
      have h1 := b1 (ζ j)
      have h2 := hg1 n j
      have h3 : greenCov D (farTest ψ hψ φ (g j)) (farTest ψ hψ φ (g j)) ≤
        C1 * greenCov A (ζ j) (ζ j) := h1
      linarith
  have e2 : ∀ j, greenCov A (lapT (g' n j)) (lapT (g' n j)) = En A (up hDA (g' n j)).1 := fun j => by
    rw [← lapT_up hDA, gc_self hA, rz_lap hA hAne, ngl]
  have e2n : ∀ j, greenCov A (-lapT (g' n j) : TestC) (-lapT (g' n j) : TestC) =
      En A (up hDA (g' n j)).1 := fun j => by rw [gc_neg hA hAne, e2]
  have e3 : ∀ j, greenCov A (χ n j + ξ n j : TestC) (χ n j + ξ n j : TestC) ≤
      (2 + 4 * C1) * greenCov A (ζ j) (ζ j) + 4 * (1 / 8) ^ (n + j) := fun j => by
    have e : χ n j + ξ n j = ζ j + -lapT (g' n j) := by
      ext z
      show ψ z * ((φ z - lapT (g j) z) + ((1 - ψ z) * (φ z - lapT (g j) z) - lapT (g' n j) z)) +
        (1 - ψ z) * ((1 - ψ z) * (φ z - lapT (g j) z) - lapT (g' n j) z) =
        (φ z - lapT (g j) z) + -lapT (g' n j) z
      ring
    rw [e]
    have := gc_add_le hA hAne (ζ j) (-lapT (g' n j))
    rw [e2n] at this
    linarith [e1 j]
  have e4 : ∀ j, greenCov A (ξ₂ n j) (ξ₂ n j) ≤
      (2 * C3 + 4 * C1) * greenCov A (ζ j) (ζ j) + 4 * (1 / 8) ^ (n + j) := fun j => by
    have e : ξ₂ n j = farTest ψ hψ φ (g j) + -lapT (g' n j) := sub_eq_add_neg _ _
    rw [e]
    have := gc_add_le hA hAne (farTest ψ hψ φ (g j)) (-lapT (g' n j))
    rw [e2n] at this
    have h1 : greenCov A (farTest ψ hψ φ (g j)) (farTest ψ hψ φ (g j)) ≤
      C3 * greenCov A (ζ j) (ζ j) := b3 (ζ j)
    linarith [e1 j]
  have e5 : ∀ j, greenCov B (χ n j) (χ n j) ≤
      C2 * ((2 + 4 * C3 + 8 * C1) * greenCov A (ζ j) (ζ j) + 8 * (1 / 8) ^ (n + j)) := fun j => by
    refine (b2 _).trans (mul_le_mul_of_nonneg_left ?_ hC2)
    linarith [gc_add_le hA hAne (ζ j) (ξ₂ n j), e4 j]
  -- a good index
  set Q := (C2 + 1) * (10 + 4 * C3 + 8 * C1) with hQ
  have hQ0 : 0 < Q := by positivity
  set η : ℝ := (1 / 4) ^ n / (2 * Q) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨f, hf⟩ := exists_grad_approx hA (rz A φ) (half_pos (Real.sqrt_pos.2 hη0))
  have hsmall : ∀ᶠ j : ℕ in atTop, ((1 : ℝ) / 8) ^ (n + j) < η := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat n)
    filter_upwards [h1.eventually (gt_mem_nhds hη0)] with j hj
    rw [add_comm]; exact hj
  obtain ⟨j, ⟨hjA, hjd⟩, hj⟩ :=
    ((hg A hAU f _ (half_pos (Real.sqrt_pos.2 hη0))).and_eventually hsmall).exists
  have hζ : greenCov A (ζ j) (ζ j) ≤ η := by
    have h1 : ζ j = φ - lapT (⟨(g j).1, hjA⟩ : zsSub (A : Set ℂ)) := by
      show φ - lapT (g j) = _
      rw [lapT_congr (f := g j) (g := (⟨(g j).1, hjA⟩ : zsSub (A : Set ℂ))) rfl]
    rw [h1, gc_sub_lap hA hAne]
    have h2 : ‖rz A φ - gradLin A ⟨(g j).1, hjA⟩‖ ≤ √η := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (rz A φ) (gradLin A f) (gradLin A ⟨(g j).1, hjA⟩)
      linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [Real.sq_sqrt hη0.le] at h4
  have hz0 := gc_nonneg hA hAne (ζ j)
  have hηQ : Q * η = (1 / 4) ^ n / 2 := by rw [hη]; field_simp
  refine ⟨j, ?_, ?_, ?_⟩
  · refine (tsupport_add _ _).trans (union_subset (fun z hz => (hjA.2.2 hz).2) fun z hz => ?_)
    exact (hDA ((g' n j).2.2.2 hz)).2
  · refine (e5 j).trans ?_
    have h1 : (2 + 4 * C3 + 8 * C1) * greenCov A (ζ j) (ζ j) + 8 * (1 / 8) ^ (n + j) ≤
        (10 + 4 * C3 + 8 * C1) * η := by
      have := mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2 + 4 * C3 + 8 * C1 by positivity)
      linarith
    have h2 : C2 * ((2 + 4 * C3 + 8 * C1) * greenCov A (ζ j) (ζ j) + 8 * (1 / 8) ^ (n + j)) ≤
        (C2 + 1) * ((10 + 4 * C3 + 8 * C1) * η) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h3 : (C2 + 1) * ((10 + 4 * C3 + 8 * C1) * η) = Q * η := by rw [hQ]; ring
    have : (0 : ℝ) < (1 / 4) ^ n := by positivity
    linarith
  · refine (e3 j).trans ?_
    have h1 : (2 + 4 * C1) * greenCov A (ζ j) (ζ j) + 4 * (1 / 8) ^ (n + j) ≤
        (6 + 4 * C1) * η := by
      have := mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2 + 4 * C1 by positivity)
      linarith
    have h2 : (6 + 4 * C1) * η ≤ Q * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη0.le
      rw [hQ]; nlinarith [mul_nonneg hC2 hC3, mul_nonneg hC2 hC1]
    have : (0 : ℝ) < (1 / 4) ^ n := by positivity
    linarith

end IGBlueprint.Lib.N22_1Fin
