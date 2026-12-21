import IGBlueprint.Lib.N21_1DiskSimultMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Once two mesh intervals have passed after an integrand becomes zero,
all further predictable sums coincide up to the end of that zero interval. -/
theorem predictableSum_eq_of_zero_after {Ω : Type} {p : Ω → ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (ω : Ω) {s u t : ℝ≥0} (n : ℕ) (hsu : (s:ℝ)+2*((n:ℝ)+1)⁻¹≤u) (hut : u≤t)
    (hp : ∀ v,s≤v → v≤t → p ω v=0) :
    predictableSum p B (fun _ => (t:ℝ≥0∞)) n ω = predictableSum p B (fun _ => (u:ℝ≥0∞)) n ω := by
  unfold predictableSum
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  let δ := ((n:ℝ)+1)⁻¹
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hgrid : (i:ℝ)*δ≤((i+1:ℕ):ℝ)*δ := by gcongr; exact Nat.le_succ i
  by_cases hbefore : ((i+1:ℕ):ℝ)*δ≤u
  · have h1 : (((i+1:ℕ):ℝ)*δ).toNNReal≤u := (Real.toNNReal_le_iff_le_coe).2 hbefore
    have h0 : ((i:ℝ)*δ).toNNReal≤u := (Real.toNNReal_le_iff_le_coe).2 (hgrid.trans hbefore)
    rw [min_eq_right (ENNReal.coe_le_coe.2 (h1.trans hut)),min_eq_right (ENNReal.coe_le_coe.2 (h0.trans hut)),
      min_eq_right (ENNReal.coe_le_coe.2 h1),min_eq_right (ENNReal.coe_le_coe.2 h0)]
  · by_cases hafter : (t:ℝ)≤(i:ℝ)*δ
    · have h0 : t≤((i:ℝ)*δ).toNNReal := by exact_mod_cast hafter.trans (Real.le_coe_toNNReal _)
      have h1 : t≤(((i+1:ℕ):ℝ)*δ).toNNReal := by exact_mod_cast (hafter.trans hgrid).trans (Real.le_coe_toNNReal _)
      rw [min_eq_left (ENNReal.coe_le_coe.2 h1),min_eq_left (ENNReal.coe_le_coe.2 h0),
        min_eq_left (ENNReal.coe_le_coe.2 (hut.trans h1)),min_eq_left (ENNReal.coe_le_coe.2 (hut.trans h0)),sub_self,sub_self]
    · have hi' : 1 ≤ i := by
        by_contra hh
        have he : i=0 := Nat.eq_zero_of_not_pos hh
        subst i
        simp only [Nat.zero_add,Nat.cast_one,one_mul] at hbefore
        have hs : 0≤(s:ℝ) := s.2
        exact hbefore (by linarith)
      have hstart : (s:ℝ)≤((i-1:ℕ):ℝ)*δ := by
        rw [Nat.cast_sub hi',Nat.cast_one]
        push_cast at hbefore
        linarith
      have hend : (i:ℝ)*δ≤t := le_of_not_ge hafter
      have hle : ((i-1:ℕ):ℝ)*δ≤(i:ℝ)*δ := by gcongr; exact Nat.sub_le i 1
      have he : (∫ v in ((i-1:ℕ):ℝ)*δ..(i:ℝ)*δ,p ω v.toNNReal)=0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hle] at hv
        have h1 : s≤v.toNNReal := by exact_mod_cast (hstart.trans hv.1).trans (Real.le_coe_toNNReal _)
        exact hp _ h1 ((Real.toNNReal_le_iff_le_coe).2 (hv.2.trans hend))
      rw [he,zero_div,zero_mul,zero_mul]

end IGBlueprint.Lib.N21_1Pair
