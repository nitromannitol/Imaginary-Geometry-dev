import IGBlueprint.Lib.N2_7Run
import InteractingSLE.Spec.Supplement.GW2BmTip
import InteractingSLE.Spec.Supplement.GB6LifeBase

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (H Hbar fwdMapInv)

/-- The exposed-ray limit of an actual right force coordinate reads
the larger of its initial site and the last swallowed right real point. -/
theorem chordal_right_force_impression {W : ℝ → ℝ} {η : ℝ → ℂ} {T t x a : ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTraceLT W T η)
    (ht : 0 ≤ t) (htT : t < T) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hmax : ∀ s ∈ Icc 0 t, ∀ b : ℝ, η s = b → b ≤ a)
    (hhit : ∃ s ∈ Icc 0 t, η s = a) :
    extendFrom H (fwdMapInv W t) ((rightImg W x t-W t : ℝ) : ℂ) = (max x a : ℝ) := by
  have hB := hη.hasBdryLimits hW hW0 ht htT
  have halive (y : ℝ) (hy : a < y) : Alive W y t := Theorem14.GW2Bh.alive_of_traceLT_off hW hW0 hη ht htT
    (ha.trans_lt hy) (fun s hs b hb he => (not_le_of_gt (hy.trans_le hb)) (hmax s hs b he))
  have hread (b : ℝ) (hb : Alive W b t) :
      extendFrom H (fwdMapInv W t) ((gImg W b t-W t : ℝ) : ℂ) = (b : ℂ) := by
    have h := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hW hW0 ht
      (show ((b : ℝ) : ℂ) ∈ Hbar from by show 0 ≤ ((b : ℝ) : ℂ).im; simp)
      (WangWu.isForwardSol_of_alive hW hb)
    have he : ((cflow W b t : ℝ) : ℂ) = ((gImg W b t-W t : ℝ) : ℂ) := by
      congr 1
      simp [gImg]
    rwa [he] at h
  rcases le_or_gt x a with hxa | hax
  · have habound (y : ℝ) (hy : x < y) (hyA : Alive W y t) : a ≤ y := by
      obtain ⟨s,hs,he⟩ := hhit
      have hsol := WangWu.isForwardSol_of_alive hW (hyA.mono hs.2)
      exact (IGBlueprint.Lib.N2_7Run.lt_of_exposed hW hW0 hη hs.1 (hs.2.trans_lt htT) he
        (hx.trans_lt hy) hsol).le
    let b : ℕ → ℝ := fun n => a+1/((n : ℝ)+1)
    have hba (n : ℕ) : a < b n := by dsimp [b]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
    have hblim : Tendsto b atTop (𝓝 a) := by
      simpa [b] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let c : ℕ → ℝ := fun n => gImg W (b n) t-W t
    have hbA (n : ℕ) := halive (b n) (hba n)
    have hclim : Tendsto c atTop (𝓝 (rightImg W x t-W t)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => rightImg W x t-W t)
        (h := fun n : ℕ => (rightImg W x t-W t)+1/((n : ℝ)+1)) tendsto_const_nhds ?_ ?_ ?_
      · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · intro n
        exact sub_le_sub_right (rightImg_le_gImg hW ht (hxa.trans_lt (hba n)) (hbA n)) _
      · intro n
        have h := gImg_sub_rightImg_le hW ht (hxa.trans_lt (hba n)) (hbA n) habound
        dsimp [c,b] at h ⊢
        linarith
    have htend := Supp8.GB6.tendsto_extendFrom_of_real hB hclim
    have heq (n : ℕ) : extendFrom H (fwdMapInv W t) (c n : ℂ) = (b n : ℂ) := hread (b n) (hbA n)
    change Tendsto (fun n : ℕ => extendFrom H (fwdMapInv W t) (c n : ℂ)) atTop
      (𝓝 (extendFrom H (fwdMapInv W t) ((rightImg W x t-W t : ℝ) : ℂ))) at htend
    have htend' := htend.congr heq
    rw [max_eq_right hxa]
    exact tendsto_nhds_unique htend' ((Complex.continuous_ofReal.tendsto a).comp hblim)
  · rw [max_eq_left hax.le,rightImg_eq_gImg hW ht (halive x hax)]
    exact hread x (halive x hax)

end IGBlueprint.Lib.N23_1
