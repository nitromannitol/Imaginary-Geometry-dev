import IGBlueprint.Lib.N22_1PDict

/-!
# Node 22.1: a countable dictionary of splittings of a test of the plane

`plane_dict` is the whole-plane version of `N22_1Fin.exists_dict`. The compact set `F` contains a
pit, so its complement `D` is anchored. Every splitting is `φ = χ + ξ + Lθ` with `χ` supported in
`O` and `ξ` vanishing near `F`; the corrector in `D` is chosen so close to the potential that also
the mass of `ξ` and the whole-plane variance of `ξ - mass ξ • ϖ` are summable (`far_bounds`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1PDict

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-- The corrector far away. -/
theorem exists_corr {D : Opens ℂ} (hD : Anch D) (hDne : (D : Set ℂ).Nonempty) {ψ : ℂ → ℝ}
    (hψ : Mult ψ) (ζ : TestC) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : zsSub (D : Set ℂ),
      ‖rz D (mulT _ hψ.one_sub.smooth ζ) - gradLin D g‖ ^ 2 ≤ δ ∧
      greenCov D (mulT _ hψ.one_sub.smooth (mulT _ hψ.one_sub.smooth ζ - lapT g))
        (mulT _ hψ.one_sub.smooth (mulT _ hψ.one_sub.smooth ζ - lapT g)) ≤ δ := by
  obtain ⟨C, hC, h⟩ := gc_mul hD hDne hD hDne hψ.one_sub fun f hf =>
    mul_mem_zs hψ.one_sub.smooth hf fun z hz => hf.2.2 hz.2
  have hε : 0 < √(δ / (C + 1)) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨g, hg⟩ := exists_grad_approx hD (rz D (mulT _ hψ.one_sub.smooth ζ)) hε
  have h1 : ‖rz D (mulT _ hψ.one_sub.smooth ζ) - gradLin D g‖ ^ 2 ≤ δ / (C + 1) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hg.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h2 : δ / (C + 1) ≤ δ := div_le_self hδ.le (by linarith)
  refine ⟨g, h1.trans h2, (h _).trans ?_⟩
  rw [gc_sub_lap hD hDne]
  calc C * _ ≤ C * (δ / (C + 1)) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ (C + 1) * (δ / (C + 1)) := by gcongr; linarith
    _ = δ := by field_simp

/-- **The dictionary of the plane.** -/
theorem plane_dict {F : Set ℂ} (hF : IsCompact F) (hF0 : ∃ K₀ ⊆ F, Pit K₀ᶜ) {O : Set ℂ}
    (hO : IsOpen O) (hFO : F ⊆ O) (ϖ : TestC) (hϖ : mass ϖ = 1) (φ : TestC) :
    ∃ (θ : ℕ → ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ)) (χ ξ : ℕ → ℕ → TestC) (W : Set ℂ),
      IsOpen W ∧ F ⊆ W ∧ (∀ n j, φ = χ n j + ξ n j + lapT (θ n j)) ∧
      (∀ n j, tsupport (χ n j) ⊆ O) ∧ (∀ n j, ∀ z ∈ W, ξ n j z = 0) ∧
      (∀ n j, greenCov Fᶜ (ξ n j) (ξ n j) ≤ (1 / 8) ^ (n + j)) ∧
      (∀ n j, mass (ξ n j) ^ 2 ≤ (1 / 8) ^ (n + j)) ∧
      (∀ n j, planeCov (ξ n j - mass (ξ n j) • ϖ) (ξ n j - mass (ξ n j) • ϖ) ≤
        (1 / 8) ^ (n + j)) ∧
      ∀ K : Set ℂ, Pit Kᶜ → K ⊆ F → ∀ n, ∃ j, tsupport (θ n j).1 ⊆ Kᶜ ∧
        greenCov Kᶜ (χ n j) (χ n j) ≤ (1 / 4) ^ n ∧
        greenCov Kᶜ (χ n j + ξ n j : TestC) (χ n j + ξ n j : TestC) ≤ (1 / 4) ^ n := by
  obtain ⟨ψ, hψ, hψc, hψO, W, hW, hFW, hψ1⟩ := exists_mult hF hO hFO
  obtain ⟨ψ₂, hψ₂, -, hψ₂W, W₂, hW₂, hFW₂, hψ₂1⟩ := exists_mult hF hW hFW
  let D : Opens ℂ := ⟨Fᶜ, hF.isClosed.isOpen_compl⟩
  have hDne : (D : Set ℂ).Nonempty := by
    by_contra h
    have h1 : Fᶜ = ∅ := not_nonempty_iff_eq_empty.1 h
    exact noncompact_univ ℂ (compl_empty_iff.1 h1 ▸ hF)
  have hD : Anch D := by
    obtain ⟨K₀, hK₀, hp⟩ := hF0
    exact hp.anch.mono (show Fᶜ ⊆ K₀ᶜ from compl_subset_compl.2 hK₀)
  have hoff : tsupport (fun z => 1 - ψ₂ z) ⊆ D := fun z hz hzF => by
    have h1 : (Function.support fun z => 1 - ψ₂ z) ⊆ W₂ᶜ := fun w hw hwW => hw (by
      show 1 - ψ₂ w = 0; rw [hψ₂1 w hwW, sub_self])
    exact closure_minimal h1 hW₂.isClosed_compl hz (hFW₂ hzF)
  obtain ⟨C, hC, hfar⟩ := far_bounds hD hDne hψ₂ hoff ϖ hϖ
  obtain ⟨g, hg⟩ := exists_dense_family (⊤ : Opens ℂ)
  let ζ : ℕ → TestC := fun j => φ - lapT (g j)
  have hδ : ∀ n j : ℕ, (0 : ℝ) < (1 / 8) ^ (n + j) / (C + 1) := fun n j => by positivity
  have hδ1 : ∀ n j : ℕ, ((1 : ℝ) / 8) ^ (n + j) / (C + 1) ≤ (1 / 8) ^ (n + j) := fun n j =>
    div_le_self (by positivity) (by linarith)
  choose g' hg1 hg2 using fun n j => exists_corr hD hDne hψ (ζ j) (hδ n j)
  let far : ℕ → TestC := fun j => mulT _ hψ.one_sub.smooth (ζ j)
  let ξ₂ : ℕ → ℕ → TestC := fun n j => far j - lapT (g' n j)
  let θ : ℕ → ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ) := fun n j => g j + up le_top (g' n j)
  let χ : ℕ → ℕ → TestC := fun n j => mulT ψ hψ.smooth (ζ j + ξ₂ n j)
  let ξ : ℕ → ℕ → TestC := fun n j => mulT _ hψ.one_sub.smooth (ξ₂ n j)
  have hθ : ∀ n j, lapT (θ n j) = lapT (g j) + lapT (g' n j) := fun n j => by
    have : lapT (θ n j) = lapT (g j) + lapT (up (le_top : D ≤ ⊤) (g' n j)) :=
      cmTest_add (g j).2 (up le_top (g' n j)).2 (θ n j).2
    exact this
  have hsum : ∀ n j, φ = χ n j + ξ n j + lapT (θ n j) := fun n j => by
    rw [hθ]
    ext z
    show φ z = ψ z * ((φ z - lapT (g j) z) + ((1 - ψ z) * (φ z - lapT (g j) z) - lapT (g' n j) z)) +
      (1 - ψ z) * ((1 - ψ z) * (φ z - lapT (g j) z) - lapT (g' n j) z) +
      (lapT (g j) z + lapT (g' n j) z)
    ring
  have hξW : ∀ n j, ∀ z ∈ W, ξ n j z = 0 := fun n j z hz => by
    show (1 - ψ z) * _ = 0
    rw [hψ1 z hz, sub_self, zero_mul]
  have hξG : ∀ n j, greenCov D (ξ n j) (ξ n j) ≤ (1 / 8) ^ (n + j) / (C + 1) := hg2
  have hfar' : ∀ n j, C * greenCov D (ξ n j) (ξ n j) ≤ (1 / 8) ^ (n + j) := fun n j => by
    calc _ ≤ C * ((1 / 8) ^ (n + j) / (C + 1)) := mul_le_mul_of_nonneg_left (hξG n j) hC
      _ ≤ (C + 1) * ((1 / 8) ^ (n + j) / (C + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (hδ n j).le
      _ = _ := by field_simp
  have hfar2 : ∀ n j, _ := fun n j => hfar (ξ n j) fun z hz =>
    hξW n j z (hψ₂W (subset_tsupport _ hz))
  refine ⟨θ, χ, ξ, W, hW, hFW, hsum, fun n j => (tsupport_mulT_left _ _ _).trans hψO, hξW,
    fun n j => (hξG n j).trans (hδ1 n j), fun n j => (hfar2 n j).1.trans (hfar' n j),
    fun n j => (hfar2 n j).2.trans (hfar' n j), ?_⟩
  intro K hK hKF n
  let A : Opens ℂ := ⟨Kᶜ, isClosed_compl_iff.1 hK.closed⟩
  have hDA : D ≤ A := show Fᶜ ⊆ Kᶜ from compl_subset_compl.2 hKF
  have hA : Anch A := hK.anch
  have hAne : (A : Set ℂ).Nonempty := hK.ne
  obtain ⟨C1, hC1, b1⟩ := gc_mul hA hAne hD hDne hψ.one_sub fun f hf =>
    mul_mem_zs hψ.one_sub.smooth hf fun z hz => hDA (hf.2.2 hz.2)
  obtain ⟨C2, hC2, b2⟩ := gc_mul hA hAne hA hAne hψ fun f hf =>
    mul_mem_zs hψ.smooth hf fun z hz => hf.2.2 hz.2
  obtain ⟨C3, hC3, b3⟩ := gc_mul hA hAne hA hAne hψ.one_sub fun f hf =>
    mul_mem_zs hψ.one_sub.smooth hf fun z hz => hf.2.2 hz.2
  -- the energy of the corrector
  have e1 : ∀ j, En A (up hDA (g' n j)).1 ≤ 2 * C1 * greenCov A (ζ j) (ζ j) + 2 * (1 / 8) ^ (n + j) :=
    fun j => by
      rw [en_up]
      refine (norm_grad_sq_le (rz D (far j)) (g' n j)).trans ?_
      rw [← gc_self hD]
      have h2 := (hg1 n j).trans (hδ1 n j)
      have h3 : greenCov D (far j) (far j) ≤ C1 * greenCov A (ζ j) (ζ j) := b1 (ζ j)
      linarith
  have e2 : ∀ j, greenCov A (-lapT (g' n j) : TestC) (-lapT (g' n j) : TestC) =
      En A (up hDA (g' n j)).1 := fun j => by
    rw [gc_neg hA hAne, ← lapT_up hDA, gc_self hA, rz_lap hA hAne, ngl]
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
    rw [e2] at this
    linarith [e1 j]
  have e4 : ∀ j, greenCov A (ξ₂ n j) (ξ₂ n j) ≤
      (2 * C3 + 4 * C1) * greenCov A (ζ j) (ζ j) + 4 * (1 / 8) ^ (n + j) := fun j => by
    have e : ξ₂ n j = far j + -lapT (g' n j) := sub_eq_add_neg _ _
    rw [e]
    have := gc_add_le hA hAne (far j) (-lapT (g' n j))
    rw [e2] at this
    have h1 : greenCov A (far j) (far j) ≤ C3 * greenCov A (ζ j) (ζ j) := b3 (ζ j)
    linarith [e1 j]
  have e5 : ∀ j, greenCov A (χ n j) (χ n j) ≤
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
    ((hg A le_top f _ (half_pos (Real.sqrt_pos.2 hη0))).and_eventually hsmall).exists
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
  have hp4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
  refine ⟨j, ?_, ?_, ?_⟩
  · refine (tsupport_add _ _).trans (union_subset (fun z hz => hjA.2.2 hz) fun z hz => ?_)
    exact hDA ((g' n j).2.2.2 hz)
  · refine (e5 j).trans ?_
    have h1 : (2 + 4 * C3 + 8 * C1) * greenCov A (ζ j) (ζ j) + 8 * (1 / 8) ^ (n + j) ≤
        (10 + 4 * C3 + 8 * C1) * η := by
      have := mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2 + 4 * C3 + 8 * C1 by positivity)
      linarith
    have h2 : C2 * ((2 + 4 * C3 + 8 * C1) * greenCov A (ζ j) (ζ j) + 8 * (1 / 8) ^ (n + j)) ≤
        (C2 + 1) * ((10 + 4 * C3 + 8 * C1) * η) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h3 : (C2 + 1) * ((10 + 4 * C3 + 8 * C1) * η) = Q * η := by rw [hQ]; ring
    linarith
  · refine (e3 j).trans ?_
    have h1 : (2 + 4 * C1) * greenCov A (ζ j) (ζ j) + 4 * (1 / 8) ^ (n + j) ≤
        (6 + 4 * C1) * η := by
      have := mul_le_mul_of_nonneg_left hζ (show 0 ≤ 2 + 4 * C1 by positivity)
      linarith
    have h2 : (6 + 4 * C1) * η ≤ Q * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη0.le
      rw [hQ]; nlinarith [mul_nonneg hC2 hC3, mul_nonneg hC2 hC1]
    linarith

end IGBlueprint.Lib.N22_1PDict
