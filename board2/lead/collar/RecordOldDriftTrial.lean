import IGBlueprint.Lib.N4_1RecordClosedForces
import IGBlueprint.Lib.N4_1RecordDriftSplit

/-! The actual old Brownian innovation determines the full integrated
driver equation on the closed comparison horizon, with all original
force labels separated into retained and remote contributions. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE

theorem ClosedForce.weighted_primitive {W V : ℝ → ℝ} {T t : ℝ}
    (h : ClosedForce W V T) (ht : t∈Icc 0 T) (ρ : ℝ) :
    IntervalIntegrable (fun u => ρ/(W u-V u)) volume 0 t ∧
      (∫ u in (0:ℝ)..t,ρ/(W u-V u))=(-ρ/2)*(V t-V 0) := by
  have hI := h.integral.mono_set (by rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2)
  have he (u : ℝ) : (-ρ/2)*(2/(V u-W u))=ρ/(W u-V u) := by
    rw [←neg_sub (W u) (V u),div_neg,div_eq_mul_inv]
    ring
  have hi : IntervalIntegrable (fun u => ρ/(W u-V u)) volume 0 t :=
    (hI.const_mul (-ρ/2)).congr (fun u _ => he u)
  refine ⟨hi,?_⟩
  simp_rw [←he]
  rw [intervalIntegral.integral_const_mul,h.eq t ht,add_sub_cancel_left]

variable {nL nR mL mR : ℕ}

theorem record_old_drift {w β : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0=0)
    {T : ℝ≥0} {q : ℝ} (hq : 0<q) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (hL0 : ∀ i, xL i≤0) (hR0 : ∀ i, 0≤xR i)
    (hL : ∀ i, ClosedForce (fun u : ℝ => w u.toNNReal)
      (fun u : ℝ => recordLeft (xL i) w u.toNNReal) T)
    (hR : ∀ i, ClosedForce (fun u : ℝ => w u.toNNReal)
      (fun u : ℝ => recordRight (xR i) w u.toNNReal) T)
    (hβ : EqOn (recordInnovation q xL ρL xR ρR w) β (Icc 0 T)) :
    ∀ t≤T, w t/Real.sqrt q=β t+
      ∫ u in (0:ℝ)..t,((∑ i,(Sum.elim (ρL ∘ eL) (ρR ∘ eR)) i/
        (w u.toNNReal-retainedRecordForces xL xR eL eR w u.toNNReal i))+
        remoteRecordDrift xL ρL xR ρR eL eR w u.toNNReal)/Real.sqrt q := by
  intro t ht
  let ℓ := fun i (u : ℝ) => ρL i/(w u.toNNReal-recordLeft (xL i) w u.toNNReal)
  let r := fun i (u : ℝ) => ρR i/(w u.toNNReal-recordRight (xR i) w u.toNNReal)
  have hti : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hℓ (i : Fin nL) := (hL i).weighted_primitive hti (ρL i)
  have hr (i : Fin nR) := (hR i).weighted_primitive hti (ρR i)
  have hℓi (i : Fin nL) : IntervalIntegrable (ℓ i) volume 0 t := (hℓ i).1
  have hri (i : Fin nR) : IntervalIntegrable (r i) volume 0 t := (hr i).1
  have hℓe (i : Fin nL) : (∫ u in (0:ℝ)..t,ℓ i u)=
      (-ρL i/2)*(recordLeft (xL i) w t-xL i) := by
    simpa only [ℓ,Real.toNNReal_coe,Real.toNNReal_zero,recordLeft_zero hw hw0 (hL0 i)] using (hℓ i).2
  have hre (i : Fin nR) : (∫ u in (0:ℝ)..t,r i u)=
      (-ρR i/2)*(recordRight (xR i) w t-xR i) := by
    simpa only [r,Real.toNNReal_coe,Real.toNNReal_zero,recordRight_zero hw hw0 (hR0 i)] using (hr i).2
  have he : (∫ u in (0:ℝ)..t,((∑ i,(Sum.elim (ρL ∘ eL) (ρR ∘ eR)) i/
        (w u.toNNReal-retainedRecordForces xL xR eL eR w u.toNNReal i))+
        remoteRecordDrift xL ρL xR ρR eL eR w u.toNNReal)/Real.sqrt q)=
      (∫ u in (0:ℝ)..t,((∑ i,ℓ i u)+(∑ i,r i u))/Real.sqrt q) := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only [ℓ,r]
    rw [remoteRecordDrift_split]
  have hℓsum : IntervalIntegrable (fun u => ∑ i,ℓ i u) volume 0 t := by
    rw [show (fun u => ∑ i,ℓ i u)=(∑ i,ℓ i) by funext u; simp [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hℓi i)
  have hrsum : IntervalIntegrable (fun u => ∑ i,r i u) volume 0 t := by
    rw [show (fun u => ∑ i,r i u)=(∑ i,r i) by funext u; simp [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hri i)
  rw [he,intervalIntegral.integral_div,intervalIntegral.integral_add hℓsum hrsum,
    intervalIntegral.integral_finsetSum (fun i _ => hℓi i),
    intervalIntegral.integral_finsetSum (fun i _ => hri i)]
  simp_rw [hℓe,hre,←hβ ⟨bot_le,ht⟩]
  change _=(w t-(∑ i,(-ρL i/2)*(recordLeft (xL i) w t-xL i))-
    (∑ i,(-ρR i/2)*(recordRight (xR i) w t-xR i)))/Real.sqrt q+_
  field_simp <;> ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_old_drift
