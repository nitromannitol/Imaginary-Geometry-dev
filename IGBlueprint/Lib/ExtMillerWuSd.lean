import IGBlueprint.Lib.ExtMillerWuUg
import InteractingSLE.Spec.Supplement.RLCIOrderGlue
import InteractingSLE.Spec.Supplement.RLCCGlue
import InteractingSLE.Spec.Supplement.RLCFAvgSide
import InteractingSLE.Spec.ZhanGT4.CrosscutInterior

/-!
# Miller–Wu, intersection dimension: the right side of the tip belongs to the right side of the curve
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {D : Set ℂ} {τ : ℝ}

theorem Smp.proper (S : Smp W η) (hτ : 0 ≤ τ) : Supp9B.IsProperCurve (fun t : ℝ≥0 => tp W τ t) := by
  refine ⟨?_, fun s t h => NNReal.coe_injective (S.tp_inj hτ s.2 t.2 h), fun t => S.tp_bar hτ t.2,
    (S.tp_inf hτ).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)⟩
  exact ((S.tp_tr hτ).2.1.comp_continuous NNReal.continuous_coe fun t => t.2)

/-- **No component has the right of the tip and the left of the origin on its boundary.** -/
theorem Smp.not_both (S : Smp W η) (hτ : 0 ≤ τ) (hDc : IsPreconnected D) (hD : D ⊆ QuantumZipper.H \ η '' Ici 0)
    (hfree : ∀ z ∈ D, z ∉ fwdHull W τ) {x b δ ε : ℝ} (hx : 0 < x) (hxF : 0 < (Fb W τ x).im) (hδ : 0 < δ)
    (hxD : ∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) δ, fwdMapInv W τ z ∈ D) (hb : b < 0) (hε : 0 < ε)
    (hbη : (b : ℂ) ∉ η '' Ici 0) (hbD : QuantumZipper.H ∩ ball (b : ℂ) ε ⊆ D) : False := by
  have hdis : Disjoint (ball (b : ℂ) ε) (fwdHull W τ) := Set.disjoint_left.2 fun z hz hzK =>
    hfree z (hbD ⟨(QuantumZipper.fwdHull_mono).2 _ hzK, hz⟩) hzK
  obtain ⟨u, hu⟩ := ZhanGT4.exists_isForwardSol_of_disjoint_ball S.c S.z hb.ne hτ hε hdis
  have hneg := re_neg_of_isForwardSol S.c S.z hb hu τ ⟨hτ, le_rfl⟩
  have hlim := tendsto_fwdMap_of_isForwardSol_real S.c S.z hτ hu
  have hFb := Theorem14.WalkNorm.extendFrom_fwdMap_real S.tr S.c S.z hτ hu
  have hval : fwdMap W τ b = u τ := fwdMap_eq_of_isForwardSol S.c hu ⟨hτ, le_rfl⟩
  have hreal : fwdMap W τ b = ((fwdMap W τ b).re : ℂ) := fwdMap_eq_ofReal_re S.c hu ⟨hτ, le_rfl⟩
  set b' : ℝ := (fwdMap W τ b).re with hb'
  have hb0 : b' < 0 := by rw [hb', hval]; exact hneg
  rw [← hval, hreal] at hlim
  have hbt : ∀ s, 0 ≤ s → tp W τ s ≠ (b' : ℂ) := fun s hs h => by
    have h1 := S.tp_eq hτ hs
    rw [h] at h1
    exact hbη ⟨τ + s, by simp only [mem_Ici]; linarith, h1.symm.trans hFb⟩
  have hxt : ∀ s, 0 ≤ s → tp W τ s ≠ (x : ℂ) := fun s hs => S.tp_ne hτ hx.ne' hxF hs
  obtain ⟨δ₁, hδ₁, hB1⟩ := S.exists_ball hτ hxt
  obtain ⟨δ₂, hδ₂, hB2⟩ := S.exists_ball hτ hbt
  have hγ := S.proper hτ
  have hγ0 : (fun t : ℝ≥0 => tp W τ t) 0 = 0 := by simpa using (S.tp_tr hτ).1
  have h00 : ((fun t : ℝ≥0 => tp W τ t) 0).im = 0 := by rw [hγ0]; rfl
  have hmem : ∀ q ∈ D, q ∈ QuantumZipper.H \ fwdHull W τ := fun q hq => ⟨(hD hq).1, hfree _ hq⟩
  -- the two balls are off the closed curve
  have hball : ∀ (y : ℝ) (r : ℝ), (∀ s, 0 ≤ s → tp W τ s ∉ ball (y : ℂ) r) → r ≤ |y| →
      ball (y : ℂ) r ⊆ (seedRayClosure (fun t : ℝ≥0 => tp W τ t))ᶜ := by
    rintro y r h1 h2 z hz (⟨s, rfl⟩ | ⟨hre, -⟩)
    · exact h1 s s.2 hz
    · rw [hγ0, Complex.zero_re] at hre
      have h3 : |z.re - y| ≤ ‖z - y‖ := by simpa using Complex.abs_re_le_norm (z - y)
      rw [hre, zero_sub, abs_neg] at h3
      exact absurd (mem_ball_iff_norm.1 hz) (not_lt.2 (h2.trans h3))
  have hS1 := hball x (min δ₁ (|x|)) (fun s hs h => hB1 s hs (ball_subset_ball (min_le_left _ _) h)) (min_le_right _ _)
  have hS2 := hball b' (min δ₂ (|b'|)) (fun s hs h => hB2 s hs (ball_subset_ball (min_le_left _ _) h)) (min_le_right _ _)
  have hr1 : 0 < min δ₁ (|x|) := lt_min hδ₁ (abs_pos.2 hx.ne')
  have hr2 : 0 < min δ₂ (|b'|) := lt_min hδ₂ (abs_pos.2 hb0.ne)
  set D' := fwdMap W τ '' D with hD'
  have hD'c : IsPreconnected D' := hDc.image _
    ((QuantumZipper.FwdHolo.differentiableOn_fwdMap S.c hτ).continuousOn.mono hmem)
  have hS3 : D' ⊆ (seedRayClosure (fun t : ℝ≥0 => tp W τ t))ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ (⟨s, hs⟩ | ⟨-, him⟩)
    · have hH : fwdMap W τ q ∈ QuantumZipper.H := QuantumZipper.FwdHolo.mapsTo_fwdMap S.c hτ (hmem q hq)
      have h1 := S.tp_eq hτ (u := (s : ℝ)) s.2
      have hs' : tp W τ (s : ℝ) = fwdMap W τ q := hs
      simp only [hs'] at h1
      rw [Fb_H S.c S.z hτ hH, QuantumZipper.RS.fwdMapInv_fwdMap S.c S.z hτ (hmem q hq)] at h1
      exact (hD hq).2 ⟨τ + s, by simp only [mem_Ici]; have := s.2; linarith, h1.symm⟩
    · have hH : fwdMap W τ q ∈ QuantumZipper.H := QuantumZipper.FwdHolo.mapsTo_fwdMap S.c hτ (hmem q hq)
      rw [h00] at him
      exact absurd hH (not_lt.2 him)
  obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z ∈ D', z ∈ ball (x : ℂ) (min δ₁ (|x|)) := by
    have hne := FiniteEndpoint.neBot_nhdsWithin_H (z := (x : ℂ)) (by simp)
    obtain ⟨z, hz, h1, h2⟩ := hne.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (a := (x : ℂ)) (s := QuantumZipper.H))
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hδ))
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr1))))
    exact ⟨z, ⟨_, hxD z ⟨hz, h1⟩, QuantumZipper.RS.fwdMap_fwdMapInv S.c S.z hτ hz⟩, h2⟩
  obtain ⟨z₂, hz₂, hz₂'⟩ : ∃ z ∈ D', z ∈ ball (b' : ℂ) (min δ₂ (|b'|)) := by
    have hne := FiniteEndpoint.neBot_nhdsWithin_H (z := (b : ℂ)) (by simp)
    obtain ⟨z, hz, h1, h2⟩ := hne.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (a := (b : ℂ)) (s := QuantumZipper.H))
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (b : ℂ) hε))
        (hlim (ball_mem_nhds (b' : ℂ) hr2))))
    exact ⟨_, ⟨z, hbD ⟨hz, h1⟩, rfl⟩, h2⟩
  have hA1 : IsPreconnected (ball (x : ℂ) (min δ₁ (|x|)) ∪ D') :=
    IsPreconnected.union z₁ hz₁' hz₁ (convex_ball _ _).isPreconnected hD'c
  have hA2 := IsPreconnected.union z₂ (Or.inr hz₂) hz₂' hA1 (convex_ball _ _).isPreconnected
  have hsub := union_subset (union_subset hS1 hS3) hS2
  have hxR : (x : ℂ) ∈ Supp9B.rightSide (fun t : ℝ≥0 => tp W τ t) := by
    refine RLC.ofReal_mem_rightSide hγ.2.2.1 h00 (by show (tp W τ ((0 : ℝ≥0) : ℝ)).re < x; rw [NNReal.coe_zero, (S.tp_tr hτ).1]; simpa using hx) (hS1 (mem_ball_self hr1))
  have hbL : (b' : ℂ) ∈ Supp9B.leftSide (fun t : ℝ≥0 => tp W τ t) := by
    refine RLC.ofReal_mem_leftSide_of_lt_seed (w₁ := 0) hγ.2.2.1 (by rw [NNReal.coe_zero, (S.tp_tr hτ).1]; simp) hb0 ?_
    rintro ⟨s, hs⟩
    exact hbt s s.2 hs
  have hbR := RLC.subset_rightSide_of_mem' hA2 hsub (Or.inl (Or.inl (mem_ball_self hr1))) hxR (Or.inr (mem_ball_self hr2))
  exact Set.disjoint_left.1 (Supp9B.disjoint_leftSide_rightSide hγ h00) hbL hbR

end IGBlueprint.Lib.ExtMillerWu
