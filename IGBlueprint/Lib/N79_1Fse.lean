import IGBlueprint.Lib.N79_1FseCrv
import IGBlueprint.Lib.N79_1FseDsk
import IGBlueprint.Lib.N79_1FchTxt
import IGBlueprint.Lib.N80_3FinFolTip
import IGBlueprint.S28Graph

/-!
# Node 79.1, second line: the change of the dense seeds

`seedSwapStep : N79_1Fch.SeedSwapStep`. For almost every field of the disc a path which follows the rays from the fixed points `Z₁` follows the rays from every fixed dense
family. It holds for each number `s` in front of the argument, so it also gives the change of the seeds for the first line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fse

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FollowedTransfer
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N79_1RadialRay (ray)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- A family dense in an open set, completed to a dense family of the plane without new points in the set. -/
theorem exists_dense {Ω : Set ℂ} {Z : ℕ → ℂ} (hZ : Ω ⊆ closure (range Z ∩ Ω)) : ∃ Z' : ℕ → ℂ, DenseRange Z' ∧ ∀ i, Z' i ∈ Ω → ∃ m, Z m = Z' i := by
  let g : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  have hg : DenseRange g := TopologicalSpace.denseRange_denseSeq ℂ
  let Y : ℕ ⊕ ℕ → ℂ := Sum.elim Z fun n => if g n ∈ Ω then Z 0 else g n
  refine ⟨Y ∘ Equiv.natSumNatEquivNat.symm, ?_, fun i hi => ?_⟩
  · have hr : range (Y ∘ Equiv.natSumNatEquivNat.symm) = range Y := Equiv.natSumNatEquivNat.symm.surjective.range_comp Y
    show Dense (range _)
    rw [hr]
    intro x
    by_cases hx : x ∈ closure Ω
    · refine closure_minimal (hZ.trans (closure_mono ?_)) isClosed_closure hx
      rintro _ ⟨⟨n, rfl⟩, -⟩
      exact ⟨Sum.inl n, rfl⟩
    · have h1 := hg.open_subset_closure_inter (isClosed_closure (s := Ω)).isOpen_compl hx
      refine closure_mono ?_ h1
      rintro _ ⟨hy, n, rfl⟩
      exact ⟨Sum.inr n, ite_eq_right fun h => hy (subset_closure h)⟩
  · show ∃ m, Z m = Y _
    change Y (Equiv.natSumNatEquivNat.symm i) ∈ Ω at hi
    generalize Equiv.natSumNatEquivNat.symm i = j at hi ⊢
    rcases j with n | n
    · exact ⟨n, rfl⟩
    · change (if g n ∈ Ω then Z 0 else g n) ∈ Ω at hi
      change ∃ m, Z m = if g n ∈ Ω then Z 0 else g n
      by_cases h : g n ∈ Ω
      · rw [ite_eq_left h]; exact ⟨0, rfl⟩
      · rw [ite_eq_right h] at hi; exact absurd hi h

/-- The change of the seeds for one field: the ray of the clause runs along short rays from the other family. -/
theorem clause_swap {q s : ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) {Z₁ Z Z' : ℕ → ℂ} (hZ' : ∀ i, Z' i ∈ Ω → ∃ m, Z m = Z' i) {φ : Fld dWin}
    (H : ∀ (n : ℕ) (k : ℚ × ℚ) (δ η ε β : ℚ), Z₁ n ∈ ball (ratC k) (δ : ℝ) → (δ : ℝ) < η → (η : ℝ) < ε → ball (ratC k) (ε : ℝ) ⊆ D →
      (∀ ζ ∈ ball (ratC k) (ε : ℝ), 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) →
      Along (ray q s β (win (ball (ratC k) (δ : ℝ))) (win (ball (ratC k) (η : ℝ))) (win (ball (ratC k) (ε : ℝ))) (Z₁ n) φ) (ratC k) δ η Z'
        fun i c δ' η' ε' => ray q s β (win (ball c (δ' : ℝ))) (win (ball c (η' : ℝ))) (win (ball c (ε' : ℝ))) (Z' i) φ)
    {W : Angle} (hA : AllGen W) {t : ℝ≥0} (htΩ : radialTip W t ∈ Ω) (hc : Clause q s (D \ {0}) Z₁ W φ t) : Clause q s Ω Z W φ t := by
  have htip : Continuous (radialTip W) := hA.tip0
  have hcov : Continuous fun r : ℝ≥0 => (radialCoverTip W r).re := Complex.continuous_re.comp (N23_1Fin.continuous_coverTip hA)
  intro N hN e he
  obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1 hcov.continuousAt (e / 4) (by linarith)
  obtain ⟨n, c, δ, η, ε, β, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hc univ univ_mem (min (e / 2) ν) (lt_min (by linarith) hν)
  have hab : 0 < b - a := by linarith
  obtain ⟨k, rfl⟩ := ratPoint_ratC h1
  have hAl := H n k δ η ε β h5 (by exact_mod_cast h2) (by exact_mod_cast h3) (fun y hy => (h4 hy).2.1) h12
  -- the window of the path
  have hG : Continuous fun u : ℝ => pt (radialTip W (a + (b - a) * u).toNNReal) :=
    OnePoint.continuous_coe.comp (htip.comp (continuous_real_toNNReal.comp (by fun_prop)))
  have hmov : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ u ∈ Icc x y, pt (radialTip W (a + (b - a) * u).toNNReal) ≠ pt (radialTip W (a + (b - a) * x).toNNReal) := by
    intro x y hx hxy _
    have p1 : 0 < a + (b - a) * x := by positivity
    have p2 : a + (b - a) * x < a + (b - a) * y := by nlinarith
    obtain ⟨u, hu, hu'⟩ := N80_3Fin.Fol.tip_moves hA ((Real.toNNReal_lt_toNNReal_iff (p1.trans p2)).2 p2)
    have u1 : a + (b - a) * x ≤ u := by have := NNReal.coe_le_coe.2 hu.1; rwa [Real.coe_toNNReal _ p1.le] at this
    have u2 : (u : ℝ) ≤ a + (b - a) * y := by have := NNReal.coe_le_coe.2 hu.2; rwa [Real.coe_toNNReal _ (p1.trans p2).le] at this
    refine ⟨(u - a) / (b - a), ⟨(le_div_iff₀ hab).2 (by linarith), (div_le_iff₀ hab).2 (by linarith)⟩, fun h => hu' ?_⟩
    rw [mul_div_cancel₀ _ hab.ne', add_sub_cancel, Real.toNNReal_coe] at h
    exact OnePoint.coe_injective h
  have ht0 : ((t : ℝ) - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) hab, (div_lt_one hab).2 (by linarith)⟩
  obtain ⟨p, hp, hpt, hstep⟩ := window_step hG.continuousOn hmov h13 ht0
  have ht1 : a + (b - a) * (((t : ℝ) - a) / (b - a)) = t := by rw [mul_div_cancel₀ _ hab.ne', add_sub_cancel]
  rw [ht1, Real.toNNReal_coe] at hpt
  obtain ⟨x, -, hx, hx'⟩ := hAl p hp
  have hxt : x = radialTip W t := OnePoint.coe_injective (hx.symm.trans hpt)
  rw [hxt] at hx'
  obtain ⟨i, c', δ', η', ε', u, v, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hx' (N ∩ Ω) (inter_mem hN (hΩ.mem_nhds htΩ))
  have hδε : (δ' : ℝ) ≤ ε' := by exact_mod_cast (k2.trans k3).le
  obtain ⟨m, hm⟩ := hZ' i (k4 (ball_subset_ball hδε k5)).1.2
  obtain ⟨a', b', j1, -, j3, j4, -, j6, j7⟩ := hstep u v k6 k7 k8 k9 1 one_pos
  have l1 : a + (b - a) * a' < t := by have := (lt_div_iff₀ hab).1 j3; linarith
  have l2 : (t : ℝ) < a + (b - a) * b' := by have := (div_lt_iff₀ hab).1 j4; linarith
  have l3 : a ≤ a + (b - a) * a' := by nlinarith
  have l4 : a + (b - a) * b' ≤ b := by nlinarith
  have m1 := min_le_left (e / 2) ν
  have m2 := min_le_right (e / 2) ν
  have hnear : ∀ y : ℝ, 0 < y → a ≤ y → y < t → |(radialCoverTip W y.toNNReal).re - (radialCoverTip W t).re| < e / 4 := fun y y0 y1 y2 => by
    have := hν' (x := y.toNNReal) (by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ y0.le, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
    rwa [Real.dist_eq] at this
  refine ⟨m, c', δ', η', ε', β, a + (b - a) * a', a + (b - a) * b', k1, k2, k3, fun y hy => (k4 hy).1, by rw [hm]; exact k5, by linarith, l1, l2, by linarith, by linarith,
    ?_, fun ζ hζ => h12 ζ (ball_subset_ball (by exact_mod_cast h3.le) (k4 hζ).2), ?_⟩
  · have n1 := hnear a h6 le_rfl h7
    have n2 := hnear _ (h6.trans_le l3) l3 l1
    have n3 := h11.trans_le m1
    rw [abs_lt] at n1 n2 n3 ⊢
    constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, n3.1, n3.2]
  · have e1 : (Curve.ofFun fun u => pt (radialTip W (a + (b - a) * a' + (a + (b - a) * b' - (a + (b - a) * a')) * u).toNNReal)) =
        Curve.ofFun fun s => pt (radialTip W (a + (b - a) * (a' + (b' - a') * s)).toNNReal) := by
      congr 1; funext u; congr 3; ring
    rw [e1, hm]
    exact N63_1Fin.subarc_trans j7 k10

/-- **The change of the dense seeds.** -/
theorem seedSwapStep : N79_1Fch.SeedSwapStep := by
  intro q hq s M hM Z₁ Z Ω hΩ hΩD hZ
  have hG : PlaneGraph (N28_4Fin.sd q) := (IGBlueprint.n28_3 q 0 0 hq (N79_1.flow_zero hq)).2.2.1
  obtain ⟨Z', hZ'd, hZ'⟩ := exists_dense hZ
  have key : ∀ᵐ φ ∂gffLaw dWin M, ∀ (n : ℕ) (k : ℚ × ℚ) (δ η ε β : ℚ), Z₁ n ∈ ball (ratC k) (δ : ℝ) → (δ : ℝ) < η → (η : ℝ) < ε → ball (ratC k) (ε : ℝ) ⊆ D →
      (∀ ζ ∈ ball (ratC k) (ε : ℝ), 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) →
      Along (ray q s β (win (ball (ratC k) (δ : ℝ))) (win (ball (ratC k) (η : ℝ))) (win (ball (ratC k) (ε : ℝ))) (Z₁ n) φ) (ratC k) δ η Z'
        fun i c δ' η' ε' => ray q s β (win (ball c (δ' : ℝ))) (win (ball c (η' : ℝ))) (win (ball c (ε' : ℝ))) (Z' i) φ := by
    simp only [ae_all_iff]
    intro n k δ η ε β h1 h2 h3 h4 h5
    exact ae_disc hq hG hZ'd s β hM h1 h2 h3 h4 h5
  filter_upwards [key] with φ hφ W hA t _ htΩ hc
  exact clause_swap hΩ hZ' hφ hA htΩ hc

end IGBlueprint.Lib.N79_1Fse
