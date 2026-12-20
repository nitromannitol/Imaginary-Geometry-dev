import IGBlueprint.Lib.N35_2NearGap
import IGBlueprint.Lib.GapPath

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint.Lib.GapPath

private theorem ordered_difference {T : ℝ} {D f : ℝ → ℝ}
    (hT : 0 ≤ T) (hD : ContinuousOn D (Icc 0 T)) (hD0 : 0 ≤ D 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt D (f t) (Icc 0 T) t)
    (hf : ∀ t ∈ Icc 0 T, D t*f t ≤ 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ D t := by
  have hm : AntitoneOn (fun t => D t^2) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hD.pow 2)
    · intro t ht
      have h := hd t (interior_subset ht)
      exact (h.pow 2).mono interior_subset
    · intro t ht
      simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
      nlinarith [hf t (interior_subset ht)]
  intro t ht
  by_contra hn
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 (hD.mono (Icc_subset_Icc le_rfl ht.2))
    ⟨(lt_of_not_ge hn).le,hD0⟩
  have hst : s∈Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
  have h := hm hst ht hs.2
  change D t^2 ≤ D s^2 at h
  rw [he,zero_pow (by norm_num : (2:ℕ)≠0)] at h
  exact (not_le_of_gt (sq_pos_of_ne_zero (ne_of_lt (lt_of_not_ge hn)))) h

/-- Passive angular marks near a noncolliding reference gap stay near
it for all times on which the collar bound holds. The clamped equation
can be used on each fixed horizon, with a cutoff smaller than half of
the reference clearance. -/
theorem passive_collar {T ε c : ℝ} (hT : 0 ≤ T) (hε : 0<ε) (hεπ : ε<π) (hc : 0<c)
    {S X A : ℝ → ℝ} (hSc : ContinuousOn S (Icc 0 T)) (hXc : ContinuousOn X (Icc 0 T))
    (hS : ∀ t∈Icc 0 T, S t∈Ioo 0 (2*π) ∧ S t∈Icc (2*ε) (2*π-2*ε))
    (hA0 : A 0=0) (hA : ∀ t∈Icc 0 T, HasDerivWithinAt A (1/(2*Real.sin (S t/2)^2)) (Icc 0 T) t)
    (hcol : ∀ t∈Icc 0 T, c≤Real.sin (S t/2)*Real.exp (A t/16))
    (hd0 : 0≤S 0-X 0) (hd1 : S 0-X 0<c)
    (hD : ∀ t∈Icc 0 T, HasDerivWithinAt (fun u => S u-X u)
       (gDrift 1 0 ε (S t)-gDrift 1 0 ε (X t)) (Icc 0 T) t) :
    ∀ t∈Icc 0 T, X t∈Icc ε (2*π-ε) ∧ X t∈Ioo 0 (2*π) ∧
      0≤S t-X t ∧ S t-X t≤(S 0-X 0)*Real.exp (-(A t/4)) ∧
      0≤Real.cot (X t/2)-Real.cot (S t/2) ∧
      Real.cot (X t/2)-Real.cot (S t/2) ≤ (S 0-X 0)/c^2*Real.exp (-(A t/8)) := by
  let D := fun t => S t-X t
  have hDc := hSc.sub hXc
  have hAc : ContinuousOn A (Icc 0 T) := fun t ht => (hA t ht).continuousWithinAt
  have hanti := antitone_gDrift (a := 1) (m := 0) (by norm_num) hε hεπ.le
  have hDpos : ∀ t∈Icc 0 T, 0≤D t := ordered_difference hT hDc hd0 hD (fun t _ => by
    rcases le_total (S t) (X t) with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 (hanti h))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 (hanti h)))
  have hAmono : MonotoneOn A (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hAc
      (fun t ht => (hA t (interior_subset ht)).mono interior_subset) (fun _ _ => by positivity)
  have hApos (t) (ht : t∈Icc 0 T) : 0 ≤ A t := hA0 ▸ hAmono ⟨le_rfl,hT⟩ ht ht.1
  have hband (t) (ht : t∈Icc 0 T) (hDt : D t≤Real.sin (S t/2)) :
      X t∈Icc ε (2*π-ε) := by
    have h := Real.sin_le (by linarith [(hS t ht).1.1] : 0 ≤ S t/2)
    have h' := (hS t ht).2
    have h0 := hDpos t ht
    dsimp [D] at hDt h0
    exact ⟨by linarith [h'.1],by linarith [h'.2]⟩
  have hcontract {t : ℝ} (ht : t∈Icc 0 T)
      (hinside : ∀ u∈Ioo 0 t, D u≤Real.sin (S u/2)) :
      D t≤D 0*Real.exp (-(A t/4)) := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    let H := fun u => D u*Real.exp (A u/4)
    have hantiH : AntitoneOn H (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        ((hDc.mul (hAc.div_const 4).rexp).mono hsub) (f' := fun u =>
          (gDrift 1 0 ε (S u)-gDrift 1 0 ε (X u))*Real.exp (A u/4)+
          D u*(Real.exp (A u/4)*(1/(2*Real.sin (S u/2)^2)/4))) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu ⊢
        have huT := hsub (Ioo_subset_Icc_self hu)
        exact (((hD u huT).mul (((hA u huT).div_const 4).exp))).mono (Ioo_subset_Icc_self.trans hsub)
      · intro u hu
        rw [interior_Icc] at hu
        have huT := hsub (Ioo_subset_Icc_self hu)
        have hXu := hband u huT (hinside u hu)
        have hSu := (hS u huT).2
        have hSu' : S u∈Icc ε (2*π-ε) := ⟨by linarith [hSu.1],by linarith [hSu.2]⟩
        have hco := (near_gap_cot_bounds (hS u huT).1 (sub_nonneg.1 (hDpos u huT)) (hinside u hu)).2.1
        unfold D at *
        rw [gDrift_of_mem hSu',gDrift_of_mem hXu]
        simp only [one_mul,sub_zero]
        have he : (S u-X u)/(8*Real.sin (S u/2)^2) = (S u-X u)*(1/(2*Real.sin (S u/2)^2)/4) := by ring
        rw [he] at hco
        nlinarith [mul_nonneg (sub_nonneg.2 hco) (Real.exp_pos (A u/4)).le]
    have h := hantiH ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1
    change D t*Real.exp (A t/4)≤D 0*Real.exp (A 0/4) at h
    rw [hA0,zero_div,Real.exp_zero,mul_one] at h
    rw [Real.exp_neg,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).2 h
  have hstay : ∀ t∈Icc 0 T, D t<Real.sin (S t/2) := by
    by_contra! hn
    obtain ⟨t0,ht0,hbad⟩ := hn
    let K := Icc 0 T ∩ (fun u => D u-Real.sin (S u/2)) ⁻¹' Ici 0
    have hcl : IsClosed K := (hDc.sub (Real.continuous_sin.comp_continuousOn (hSc.div_const 2))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hne : K.Nonempty := ⟨t0,ht0,sub_nonneg.2 hbad⟩
    have hb : BddBelow K := ⟨0,fun _ h => h.1.1⟩
    let t := sInf K
    have ht : t∈K := hcl.csInf_mem hne hb
    have hlower : ∀ u∈Ioo 0 t, D u≤Real.sin (S u/2) := by
      intro u hu
      have huT : u∈Icc 0 T := ⟨hu.1.le,hu.2.le.trans ht.1.2⟩
      by_contra hh
      have huK : u∈K := ⟨huT,sub_nonneg.2 (le_of_lt (lt_of_not_ge hh))⟩
      exact (not_le_of_gt hu.2) (csInf_le hb huK)
    have hcont := hcontract ht.1 hlower
    have hscale : Real.exp (-(A t/4)) ≤ Real.exp (-(A t/16)) :=
      Real.exp_le_exp.2 (by linarith [hApos t ht.1])
    have hc' := (div_le_iff₀ (Real.exp_pos (A t/16))).2 (hcol t ht.1)
    rw [div_eq_mul_inv,←Real.exp_neg] at hc'
    have hlt := mul_lt_mul_of_pos_right hd1 (Real.exp_pos (-(A t/4)))
    have hlt' := hlt.trans_le ((mul_le_mul_of_nonneg_left hscale hc.le).trans hc')
    exact (not_lt_of_ge (sub_nonneg.1 ht.2)) (hcont.trans_lt hlt')
  intro t ht
  have hXband := hband t ht (hstay t ht).le
  have hnear := near_gap_cot_bounds (hS t ht).1 (sub_nonneg.1 (hDpos t ht)) (hstay t ht).le
  have hcont := hcontract ht (fun u hu => (hstay u ⟨hu.1.le,hu.2.le.trans ht.2⟩).le)
  have hs : 0 < Real.sin (S t/2) := IGBlueprint.Lib.N20_2.sin_half_pos (hS t ht).1
  have hsin : (Real.sin (S t/2))⁻¹ ≤ c⁻¹*Real.exp (A t/16) := by
    rw [inv_eq_one_div,inv_eq_one_div,one_div_mul_eq_div,div_le_div_iff₀ hs hc]
    simpa [mul_comm] using hcol t ht
  refine ⟨hXband,hnear.1,hDpos t ht,hcont,(div_nonneg (hDpos t ht) (by positivity)).trans hnear.2.1,hnear.2.2.trans ?_⟩
  calc (S t-X t)/Real.sin (S t/2)^2 = D t*((Real.sin (S t/2))⁻¹)^2 := by dsimp [D]; rw [div_eq_mul_inv,inv_pow]
    _ ≤ (D 0*Real.exp (-(A t/4)))*(c⁻¹*Real.exp (A t/16))^2 := by gcongr
    _ = D 0/c^2*Real.exp (-(A t/8)) := by
      rw [mul_pow,←Real.exp_nat_mul,inv_pow,div_eq_mul_inv]
      have he : Real.exp (-(A t/4))*Real.exp ((2:ℝ)*(A t/16)) = Real.exp (-(A t/8)) := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [show -(A t * (4:ℝ)⁻¹) = -(A t/4) by ring]
      push_cast
      linear_combination (D 0*(c^2)⁻¹)*he

end IGBlueprint.Lib.N35_2
