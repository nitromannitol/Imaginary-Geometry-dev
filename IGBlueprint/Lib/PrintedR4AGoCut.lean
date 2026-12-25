import IGBlueprint.Lib.PrintedR4ACover
import IGBlueprint.Lib.PrintedR4AIdent
import InteractingSLE.Spec.Ito.Loewner
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-!
# A cut from `z` which misses the line, and the cutoff potential near the line

For going on past the cut-off time: at every time before the lifetime one of countably many
polylines from `z` misses the line run so far, and there is an odd compactly supported smooth
function which equals `mirrorPart - α arg - β log`, with its argument cut along that polyline, near
the line.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate ContDiff
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE

namespace IGBlueprint.PrintedIV.R4A

variable {w : ℝ → ℝ} {r : ℝ} {z : ℂ} {A : Set ℂ}

theorem subset_of_isFilling {K : Set ℂ} (h : IsFilling K A) : A ∩ QuantumZipper.H ⊆ K := by
  rintro y ⟨hyA, hyH⟩
  by_contra hyK
  obtain ⟨⟨z₀, -, hcomp⟩, -⟩ := h
  have hy : y ∈ connectedComponentIn (QuantumZipper.H \ A) z₀ := by
    rw [hcomp]
    exact ⟨hyH, hyK⟩
  exact (connectedComponentIn_subset _ _ hy).2 hyA

/-- A polyline from `z`, out of a countable family, which misses the line. -/
theorem exists_winCut_disjoint (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r)
    (hz : z ∈ QuantumZipper.H \ fwdHull w r) (hA : IsCompact A) (hfill : IsFilling (fwdHull w r) A) :
    ∃ l : List (ℚ × ℚ), (∀ k ≤ l.length, 0 < (polyV z l k).im) ∧ Disjoint A (winCut z l) ∧
      ∀ᶠ m : ℕ in atTop, WinOK z l m ∧ Clear w (winS z l m) (winc m) r := by
  obtain ⟨l, hl⟩ := exists_window hw hw0 hr hz
  obtain ⟨M, hM⟩ := hA.isBounded.exists_norm_le
  have hbig : ∀ᶠ m : ℕ in atTop, M ≤ winR m := by
    obtain ⟨n, hn⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop n] with m hm
    have h1 : (n : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    unfold winR
    linarith
  obtain ⟨m, ⟨hok, hclear⟩, hMm⟩ := (hl.and hbig).exists
  have hp : ∀ k ≤ l.length, 0 < (polyV z l k).im := fun k hk => by
    have hm : (0 : ℝ) < m := by exact_mod_cast hok.one
    exact lt_of_lt_of_le (by positivity) (hok.height k hk)
  refine ⟨l, hp, disjoint_left.2 fun y hyA hycut => ?_, hl⟩
  have hyH : y ∈ QuantumZipper.H := cutSet_subset_H hp y hycut
  have hyS : y ∈ winS z l m := by
    refine ⟨hyH, (hM y hyA).trans hMm, ?_⟩
    rw [Metric.infDist_zero_of_mem hycut]
    positivity
  have hyK := subset_of_isFilling hfill ⟨hyA, hyH⟩
  obtain ⟨u, hu⟩ := (hclear y hyS).1
  exact InteractingSLE.Ito.notMem_fwdHull_of_isForwardSol hw hyH hr hu hyK

/-- The polyline together with the potential which is smooth and compactly supported. -/
theorem exists_cut_and_K (α β : ℝ) (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r)
    (hz : z ∈ QuantumZipper.H \ fwdHull w r) (hA : IsCompact A) (hAH : ∀ y ∈ A, 0 ≤ y.im)
    (hfill : IsFilling (fwdHull w r) A) :
    ∃ l : List (ℚ × ℚ), (∀ k ≤ l.length, 0 < (polyV z l k).im) ∧ Disjoint A (winCut z l) ∧
      ∃ K : ℂ → ℝ, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧ (∀ v, K (conj v) = -K v) ∧
        ∀ y ∈ A, ∀ᶠ v in 𝓝 y, 0 ≤ v.im → K v = lineK α β (polyV z l) l.length v := by
  obtain ⟨l, hp, hd, -⟩ := exists_winCut_disjoint hw hw0 hr hz hA hfill
  exact ⟨l, hp, hd, exists_cutK α β hp hA hAH hd⟩

/-- Countably many pairs of a polyline and a level: the line up to any time before which `z` is
not cut off, and the hull, lie in one of the compact sets cut away from a polyline. -/
theorem exists_winC_line {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {x : ℂ} {t t' : ℝ≥0} (htt' : t < t')
    (hW : ContinuousOn W (Iic t')) (hW0 : W 0 = 0) (hz : 0 < z.im)
    (hzK : z ∉ fwdHull (fun s : ℝ => W s.toNNReal) t)
    (hη : ContinuousOn η (Iic t)) (him : ∀ s ≤ t, 0 ≤ (η s - x).im)
    (hfill : IsFilling (fwdHull (fun s : ℝ => W s.toNNReal) t) ((fun s => η s - x) '' Icc 0 t)) :
    ∃ (l : List (ℚ × ℚ)) (m : ℕ), WinOK z l m ∧ (∀ s ≤ t, η s - x ∈ winC z l m) ∧
      fwdHull (fun s : ℝ => W s.toNNReal) t ⊆ winC z l m := by
  set w : ℝ → ℝ := fun s => W (min s.toNNReal t') with hwdef
  have hw : Continuous w :=
    hW.comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun s => mem_Iic.2 (min_le_right _ _)
  have hw0 : w 0 = 0 := by simp [hwdef, hW0]
  have hle : ∀ u ∈ Icc (0 : ℝ) t', u.toNNReal ≤ t' := fun u hu =>
    Real.toNNReal_le_iff_le_coe.2 hu.2
  have heq : fwdHull (fun s : ℝ => W s.toNNReal) t = fwdHull w t :=
    InteractingSLE.LocalExt.fwdHull_congr_of_continuousOn (t' := (t' : ℝ))
      (hW.comp continuous_real_toNNReal.continuousOn hle) hw.continuousOn t.2
      (by exact_mod_cast htt') fun u hu => by
        have : u.toNNReal ≤ t' := hle u ⟨hu.1, hu.2.trans (by exact_mod_cast htt'.le)⟩
        simp [hwdef, min_eq_left this]
  have hzH : z ∈ QuantumZipper.H \ fwdHull w t := ⟨hz, heq ▸ hzK⟩
  set A := (fun s => η s - x) '' Icc 0 t with hAdef
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn
    ((hη.sub continuousOn_const).mono Icc_subset_Iic_self)
  obtain ⟨l, hp, hd, hcl⟩ := exists_winCut_disjoint hw hw0 t.2 hzH hA (heq ▸ hfill)
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, δ ≤ Metric.infDist a (winCut z l) := by
    have hne : A.Nonempty := ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (show (0 : ℝ≥0) ≤ t from t.2))⟩
    obtain ⟨a₀, ha₀, hmin⟩ := hA.exists_isMinOn hne (Metric.continuous_infDist_pt
      (winCut z l)).continuousOn
    exact ⟨_, ((show IsClosed (winCut z l) from isClosed_cutSet).notMem_iff_infDist_pos winCut_nonempty).1
      (disjoint_left.1 hd ha₀), fun a ha => hmin ha⟩
  obtain ⟨M, hM⟩ := hA.isBounded.exists_norm_le
  have hev : ∀ᶠ m : ℕ in atTop, WinOK z l m ∧ M ≤ winR m ∧ 1 / (m : ℝ) ≤ δ := by
    have hok : ∀ᶠ m : ℕ in atTop, WinOK z l m := by
      have h1 : ∀ᶠ m : ℕ in atTop, ∀ k ∈ Finset.range (l.length + 1),
          2 / (m : ℝ) ≤ (polyV z l k).im :=
        (Finset.eventually_all _).2 fun k hk =>
          (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually
            (eventually_le_nhds (hp k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))
      filter_upwards [h1, eventually_ge_atTop 1] with m hm hm1
      exact ⟨hm1, fun k hk => hm k (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))⟩
    have hbig : ∀ᶠ m : ℕ in atTop, M ≤ winR m ∧ 1 / (m : ℝ) ≤ δ := by
      obtain ⟨n, hn⟩ := exists_nat_ge (max M (1 / δ))
      filter_upwards [eventually_ge_atTop (n + 1)] with m hm
      have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hm
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : M ≤ n := (le_max_left _ _).trans hn
      have h4 : 1 / δ ≤ n := (le_max_right _ _).trans hn
      refine ⟨by unfold winR; linarith, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hδ] at h4
      nlinarith
    exact hok.and hbig
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) t)
    hw.continuousOn
  have hev2 : ∀ᶠ m : ℕ in atTop, max B t ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨m, ⟨hok, hMm, hmδ⟩, ⟨-, hclear⟩, hmB⟩ := (hev.and (hcl.and hev2)).exists
  have hhull : fwdHull w t ⊆ winC z l m :=
    hull_subset_winC hw hw0 t.2 ((le_max_right _ _).trans hmB) hok.one
      (fun s hs => (hB s hs).trans ((le_max_left _ _).trans hmB)) (Real.exp_pos _) hclear
  refine ⟨l, m, hok, fun s hs => ?_, heq ▸ hhull⟩
  have hsA : η s - x ∈ A := mem_image_of_mem _ ⟨show (0 : ℝ≥0) ≤ s from s.2, hs⟩
  exact ⟨him s hs, (hM _ hsA).trans hMm, hmδ.trans (hδA _ hsA)⟩

/-- **The mean after the shift.** Off the hull, the singular mean is the ordinary conditional mean
moved by the potential of `testOf K`, plus the mirror part, minus `K`. -/
theorem singularMean_eq_shifted (κ α β : ℝ) (hw : Continuous w) (hw0 : w 0 = 0) (hr : 0 ≤ r)
    {l : List (ℚ × ℚ)} {m : ℕ} (hok : WinOK z l m) {K : ℂ → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (hodd : ∀ v, K (conj v) = -K v)
    (hKC : ∀ y ∈ winC z l m, ∀ᶠ v in 𝓝 y, 0 ≤ v.im → K v = lineK α β (polyV z l) l.length v)
    (hull : fwdHull w r ⊆ winC z l m) (u : ℂ → ℝ) {v : ℂ} (hv : v ∈ QuantumZipper.H \ fwdHull w r) :
    singularMean κ α β w r u z v
      = couplingMean κ w r u v + flowPot w r (testOf K) v + mirrorPart α β z v - K v := by
  have hp : ∀ k ≤ l.length, 0 < (polyV z l k).im := fun k hk => by
    have hm : (0 : ℝ) < m := by exact_mod_cast hok.one
    exact lt_of_lt_of_le (by positivity) (hok.height k hk)
  have h := flowPot_testOf (p := polyV z l) (n := l.length) (C := winC z l m) α β hw hw0 hr hp
    (disjoint_winC hok) (fun y hy hn => hull (by_contra fun h => hn ⟨hy, h⟩)) hK hc hodd hKC hv
  rw [singularMean_eq_flowShift, h, show polyV z l 0 = z from rfl]
  ring

end IGBlueprint.PrintedIV.R4A
