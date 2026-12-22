import IGBlueprint.Lib.ExtWangWuLevelKoe
import IGBlueprint.Lib.ExtWangWuLevelTurned
import IGBlueprint.Lib.N6_3Rest

/-! # The conjugated unzipping chart in a symmetric coordinate

In the chart `koeI α β` of the half plane with the interval `(α, β)`, the unzipping map conjugated
by `z ↦ -1/z` is the restriction of a symmetric univalent map of the unit disc, provided the
interval corresponds to surviving real points. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Rest
open QuantumZipper (fwdMapInv Hbar)
open InteractingSLE.WangWu (revChartInv negInv isConformalBijection_revChartInv negInv_mem_H)

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {T α β : ℝ}

theorem ofReal_mem_Hbar (x : ℝ) : (x : ℂ) ∈ Hbar := (Complex.ofReal_im x).ge

theorem psi_up (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    psi W T (pt z) = pt (revChartInv W T z) := by
  have h0 : z ≠ 0 := fun h => by
    rw [h] at hz
    exact lt_irrefl (0 : ℝ) hz
  have h1 : -z⁻¹ ∈ QuantumZipper.H := negInv_mem_H hz
  have h2 := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hT.le h1).1
  rw [psi_pt (H_sub_Hbar hz) h0, ext_of_mem hW hW0 hT h1, N6_3.exchange_pt]
  · rfl
  · intro h
    rw [h] at h2
    exact lt_irrefl (0 : ℝ) h2

theorem psi_real {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : ext W T ((-x⁻¹ : ℝ) : ℂ) = (y : ℂ)) :
    psi W T (pt (x : ℂ)) = pt ((-y⁻¹ : ℝ) : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  have e : -((x : ℂ))⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [psi_pt (ofReal_mem_Hbar x) hx', e, h, N6_3.exchange_pt hy']
  push_cast
  rfl

/-- **The conjugated unzipping chart in the symmetric coordinate.** -/
theorem rev_sym (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    (hT : 0 < T) (hα : α < 0) (hβ : 0 < β)
    (hreal : ∀ x : ℝ, x ≠ 0 → α < x → x < β → ∃ y : ℝ, y ≠ 0 ∧ ext W T ((-x⁻¹ : ℝ) : ℂ) = y) :
    ∃ F : ℂ → ℂ, Sym 1 F ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → psi W T (pt (koeI α β z)) = pt (F z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, 0 < z.im → F z = revChartInv W T (koeI α β z) := by
  set K := koeI α β with hK
  have hKs : Sym 1 K := sym_koeI hα hβ
  set χ : ℂ → ℂ := fun z => value (psi W T (pt (K z))) with hχ
  have hup : MapsTo K (QuantumZipper.H ∩ ball 0 1) QuantumZipper.H := fun z hz => hKs.up z hz.2 hz.1
  have hconf := isConformalBijection_revChartInv (s := T) hW hW0 hT.le
  have hχup : EqOn χ (fun z => revChartInv W T (K z)) (QuantumZipper.H ∩ ball 0 1) := by
    intro z hz
    show value (psi W T (pt (K z))) = _
    rw [psi_up hW hW0 hT (hup hz)]
    rfl
  have hre : ∀ x : ℝ, |x| < 1 → ∃ v : ℝ, psi W T (pt (K x)) = pt (v : ℂ) := by
    intro x hx
    obtain ⟨h1, h2⟩ := koeI_real hα hβ hx
    rw [hKs.real_eq hx]
    by_cases h0 : (K x).re = 0
    · refine ⟨0, ?_⟩
      rw [h0, Complex.ofReal_zero]
      exact psi_zero
    · obtain ⟨y, hy, hxy⟩ := hreal _ h0 h1 h2
      exact ⟨-y⁻¹, psi_real h0 hy hxy⟩
  have hfin : ∀ z ∈ Hbar ∩ ball (0 : ℂ) 1, psi W T (pt (K z)) = pt (χ z) := by
    rintro z ⟨hz0, hz⟩
    rcases (show (0 : ℝ) ≤ z.im from hz0).eq_or_lt with h | h
    · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      obtain ⟨v, hv⟩ := hre z.re (Sym.mem_ball_real.1 (e ▸ hz))
      rw [← e] at hv
      show psi W T (pt (K z)) = pt (value (psi W T (pt (K z))))
      rw [hv]
      rfl
    · show psi W T (pt (K z)) = pt (value (psi W T (pt (K z))))
      rw [psi_up hW hW0 hT (hup ⟨h, hz⟩)]
      rfl
  have hcont : ContinuousOn χ (Hbar ∩ ball 0 1) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z : ℂ => psi W T (pt (K z))) (Hbar ∩ ball 0 1) z :=
      (continuous_psi hη hW hW0 hT).continuousAt.comp_continuousWithinAt
        (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          ((hKs.diff.continuousOn z hz.2).mono inter_subset_right))
    have h2 : ContinuousWithinAt (fun z : ℂ => pt (χ z)) (Hbar ∩ ball 0 1) z :=
      h1.congr (fun z hz => (hfin z hz).symm) (hfin z hz).symm
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff (f := χ)).2 h2
  have hreal' : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 → (χ z).im = 0 := by
    intro z hz h
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    obtain ⟨v, hv⟩ := hre z.re (Sym.mem_ball_real.1 (e ▸ hz))
    rw [← e] at hv
    show (value (psi W T (pt (K z)))).im = 0
    rw [hv]
    exact Complex.ofReal_im v
  have hmap : ∀ z ∈ QuantumZipper.H ∩ ball (0 : ℂ) 1, 0 < (χ z).im := fun z hz => by
    rw [hχup hz]
    exact (hconf.2.mapsTo (hup hz)).1
  obtain ⟨G, hGd, hGi, hGe⟩ := N4_5U.exists_univalent_reflection (ψ := χ) (R := 1)
    ((hconf.1.comp (hKs.diff.mono inter_subset_right) hup).congr hχup)
    (fun z hz z' hz' he => by
      rw [hχup hz, hχup hz'] at he
      exact hKs.inj hz.2 hz'.2 (hconf.2.injOn (hup hz) (hup hz') he))
    hmap hcont hreal'
  refine ⟨G, ⟨one_pos, hGd, hGi, fun x hx => ?_, fun z hz hi => ?_, ?_⟩, fun z hz hi => ?_,
    fun z hz hi => ?_⟩
  · have hx' := Sym.mem_ball_real.2 hx
    rw [hGe ⟨ofReal_mem_Hbar x, hx'⟩]
    exact hreal' _ hx' (Complex.ofReal_im x)
  · rw [hGe ⟨H_sub_Hbar hi, hz⟩]
    exact hmap z ⟨hi, hz⟩
  · rw [hGe ⟨show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl, mem_ball_self one_pos⟩]
    show value (psi W T (pt (K 0))) = 0
    rw [hKs.zero, psi_zero]
    rfl
  · rw [hGe ⟨hi, hz⟩]
    exact hfin z ⟨hi, hz⟩
  · rw [hGe ⟨hi.le, hz⟩]
    exact hχup ⟨hi, hz⟩

end IGBlueprint.Lib.ExtWangWuLevel
