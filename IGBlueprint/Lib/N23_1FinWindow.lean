import IGBlueprint.Lib.N23_1FinExclude
import IGBlueprint.Lib.N23_1LiftRecords
import IGBlueprint.Lib.N23_1CutGeometry
import IGBlueprint.Lib.N23_1FirstCircleHit

/-! The rational pole windows of the one-force radial law give the strict
one-sided contact rule at every capacity time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 SW RadSew WinDet

/-- A window whose driver moves little admits a rational pole avoiding the
force and staying in the middle third of the chart. -/
theorem exists_window_pole {W : Angle} (hW : Continuous W) {τ : ℝ} (hτ0 : 0 < τ) (hτπ : τ ≤ π/16)
    (hcl : ∀ v ∈ Icc (0 : ℝ) τ, |W v.toNNReal-W 0| < π/8) (V : ℝ) :
    ∃ (pole : ℚ) (k : ℤ) (n : ℕ), AvoidsMod pole V ∧ |(pole : ℝ)-(W 0-π)| < π/8 ∧
      ∀ a ∈ Icc 0 τ, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-W 0-2*π*k) (fun r => W r.toNNReal) a ∈
        Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1)) := by
  have hWc : Continuous (fun a : ℝ => W a.toNNReal) := hW.comp continuous_real_toNNReal
  obtain ⟨pole,hp1,hp2,hpv⟩ := exists_rat_avoids
    (show W 0-π-π/8 < W 0-π+π/8 by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) V
  have hpole : |(pole : ℝ)-(W 0-π)| < π/8 := abs_lt.2 ⟨by linarith,by linarith⟩
  obtain ⟨θ,hθ0,hθd⟩ := pole_exists hτ0.le hWc.continuousOn (show (0 : ℝ) < 1/2 by norm_num) (pole : ℝ)
  have hθb : ∀ a ∈ Icc (0 : ℝ) τ, |θ a-pole| ≤ π/8 := by
    intro a ha
    have hb : ∀ v ∈ Ico (0 : ℝ) τ, ‖clampF (fun a => W a.toNNReal) (1/2) v (θ v)‖ ≤ 2 := by
      intro v _
      rw [Real.norm_eq_abs]
      exact (clampF_abs_le _ (show (0 : ℝ) < 1/2 by norm_num) v (θ v)).trans
        (by norm_num : (1 : ℝ)/(1/2) ≤ 2)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd hb a ha
    rw [Real.norm_eq_abs,hθ0,sub_zero] at h
    linarith [ha.2]
  have hsepk : ∀ a ∈ Icc (0 : ℝ) τ, 1/2 ≤ Real.sin ((W a.toNNReal-θ a)/2) := by
    intro a ha
    apply sin_ge_half
    rw [show W a.toNNReal-θ a-π = (W a.toNNReal-W 0)+((W 0-π)-pole)+(pole-θ a) by ring]
    calc |(W a.toNNReal-W 0)+((W 0-π)-pole)+(pole-θ a)|
      ≤ |W a.toNNReal-W 0|+|(W 0-π)-pole|+|pole-θ a| := abs_add_three _ _ _
      _ < π/8+π/8+π/8 := by
        rw [abs_sub_comm (W 0-π) pole,abs_sub_comm (pole : ℝ) (θ a)]
        linarith [hcl a ha,hθb a ha]
      _ = 3*π/8 := by ring
  have hpole' := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ a ∈ Icc (0 : ℝ) τ, Real.sin ((θ a-W a.toNNReal)/2) ≠ 0 := by
    intro a ha
    rw [show (θ a-W a.toNNReal)/2 = -((W a.toNNReal-θ a)/2) by ring,Real.sin_neg]
    have h := hsepk a ha
    intro h0
    linarith
  obtain ⟨k,n,hkn⟩ := pole_canon (w := fun r => W r.toNNReal) hWc hτ0.le hθ0 hpole' hsep
  simp only [Real.toNNReal_zero] at hkn
  exact ⟨pole,k,n,hpv,hpole,fun a ha => (hkn a ha).2⟩

/-- The contact geometry in one well-placed pole window is the one-sided
contact rule. -/
theorem windowRule_of_geometry {W V : Angle} (hA : AllGen W) (hgap : ∀ t, V t-W t ∈ Icc 0 (2*π))
    {s δ : ℝ≥0} {pole : ℝ} {k : ℤ} {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (hκ80 : κ ≤ 1/80) (hδκ : (δ : ℝ) ≤ κ^2)
    (hosc : ∀ r ≤ δ, |W (s+r)-W s| ≤ κ) (hpole : |pole-(W s-π)| < π/8)
    (hin0 : pole-W s-2*π*k ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1)))
    (hgeom : RadialWindowGeometry (shiftW W s) pole (pole-W s-2*π*k) (V s-W s) δ) :
    WindowRule W (fun t => V t-W t) s δ := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  obtain ⟨hp1,hp2⟩ := abs_lt.1 hpole
  have hk : k = -1 := by
    have h1 : (k : ℝ) < 0 := by by_contra! h; nlinarith [hin0.1]
    have h2 : (-2 : ℝ) < k := by by_contra! h; nlinarith [hin0.2]
    have h1' : k < 0 := by exact_mod_cast h1
    have h2' : -2 < k := by exact_mod_cast h2
    omega
  have hs0 : shiftW W s 0 = W s := by simp only [shiftW,add_zero]
  have hsmall : ∀ t ≤ δ, |(radialCoverTip (shiftW W s) t).re-shiftW W s 0| < π/4 := by
    intro t ht
    have h := radialCoverTip_small (continuous_shiftW hA.cont s) (hA.gen s t) hκ hκ80
      ((NNReal.coe_le_coe.2 ht).trans hδκ) (fun r hr => by
        rw [hs0]
        exact hosc r (hr.trans ht))
    have h2 := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re,Complex.ofReal_re] at h2
    have h3 : 61*κ < π/4 := by
      have := Real.pi_gt_d2
      linarith
    exact h2.trans_lt h3
  obtain ⟨hinj,σ,hσ⟩ := radialCoverTip_contact_order (T := δ) (continuous_shiftW hA.cont s) hgeom
    (k := k) (by rw [hk]; push_cast; constructor <;> linarith)
    (by rw [hs0]; ring) (hgap s) hsmall
  refine ⟨hinj,fun u hu huδ c hc => ?_⟩
  have hre : (radialCoverTip (shiftW W s) u).re = c := by rw [hc,Complex.ofReal_re]
  have h1 := (hσ u hu huδ (by rw [hc,Complex.ofReal_im])).1
  have h2 := abs_lt.1 (hsmall u huδ)
  rw [hre,hs0] at h2
  rw [hre,hs0] at h1
  dsimp only
  cases σ with
  | right =>
    change 1*(W s+(V s-W s)) < 1*c at h1
    exact Or.inl ⟨by linarith,by linarith [h2.2]⟩
  | left =>
    change (-1)*(W s+(V s-W s)-2*π) < (-1)*c at h1
    exact Or.inr ⟨by linarith [h2.1],by linarith⟩

/-- Rational pole windows cover every capacity time. -/
theorem contactRule_of_geometry {W V : Angle} (hA : AllGen W) (hgap : ∀ t, V t-W t ∈ Icc 0 (2*π))
    (hgeo : ∀ (s pole : ℚ), 0 ≤ s → ∀ (k : ℤ) (n : ℕ),
      let s' := (s : ℝ).toNNReal
      AvoidsMod pole (V s') →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf W s' 0-2*π*k)
        (wOf W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW W s') pole ((pole : ℝ)-wOf W s' 0-2*π*k) (V s'-W s') T) :
    ContactRule W (fun t => V t-W t) := by
  intro t₀ ε hε
  have hpi := Real.pi_gt_three
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₀+1)).uniformContinuousOn_of_continuous hA.cont.continuousOn
  obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (1/80) (by norm_num)
  let τ : ℝ := min (δ/2) ((1/80)^2)
  have hτ0 : 0 < τ := lt_min (half_pos hδ) (by norm_num)
  have hτδ : τ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hτκ : τ ≤ (1/80 : ℝ)^2 := min_le_right _ _
  have hτ1 : τ < 1 := by norm_num at hτκ; linarith
  obtain ⟨s,hsq,hst,hsε,hsτ⟩ : ∃ s : ℚ, 0 ≤ s ∧ ((s = 0 ∧ t₀ = 0) ∨ (s : ℝ) < t₀) ∧ (t₀ : ℝ)-ε < s ∧
      (t₀ : ℝ) < s+τ := by
    by_cases ht : t₀ = 0
    · exact ⟨0,le_rfl,Or.inl ⟨rfl,ht⟩,by rw [ht]; simpa using hε,by rw [ht]; simpa using hτ0⟩
    · have ht' : (0 : ℝ) < t₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
      obtain ⟨s,hs1,hs2⟩ := exists_rat_btwn (show max 0 (max ((t₀ : ℝ)-ε) (t₀-τ)) < (t₀ : ℝ) from
        max_lt ht' (max_lt (by linarith) (by linarith)))
      have h0 := (le_max_left _ _).trans_lt hs1
      have h1 := ((le_max_left _ _).trans (le_max_right 0 _)).trans_lt hs1
      have h2 := ((le_max_right _ _).trans (le_max_right 0 _)).trans_lt hs1
      exact ⟨s,by exact_mod_cast h0.le,Or.inr hs2,h1,by linarith⟩
  have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast hsq
  let s' := (s : ℝ).toNNReal
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal _ hs0
  have hst' : s' ≤ t₀ := by
    rw [←NNReal.coe_le_coe,hs']
    rcases hst with h | h
    · rw [h.1,h.2]; simp
    · exact h.le
  let d : ℝ≥0 := ⟨τ,hτ0.le⟩
  have hosc : ∀ r ≤ d, |W (s'+r)-W s'| < 1/80 := by
    intro r hr
    have hr' : (r : ℝ) ≤ τ := hr
    have hr1 : r ≤ 1 := NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; linarith)
    have h := hδc (s'+r) ⟨bot_le,add_le_add hst' hr1⟩ s' ⟨bot_le,hst'.trans (by simp)⟩ (by
      rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg r.coe_nonneg]
      linarith)
    rwa [Real.dist_eq] at h
  have hw0 : shiftW W s' 0 = W s' := by simp only [shiftW,add_zero]
  obtain ⟨pole,k,n,hav,hpole,hin⟩ := exists_window_pole (continuous_shiftW hA.cont s') hτ0
    (by norm_num at hτκ; linarith) (fun v hv => by
      rw [hw0]
      refine (hosc v.toNNReal ?_).trans (by linarith)
      exact Real.toNNReal_le_iff_le_coe.2 hv.2) (V s')
  rw [hw0] at hpole hin
  have hw0' : wOf W s' 0 = W s' := by simp only [wOf,Real.toNNReal_zero,hw0]
  have hg := hgeo s pole hsq k n hav τ hτ0 hτ1 (by rw [hw0']; exact hin)
  rw [hw0'] at hg
  have hin0 := hin 0 ⟨le_rfl,hτ0.le⟩
  have hn1 : 1/((n : ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rw [Yp_zero (w := fun r => shiftW W s' r.toNNReal) ((continuous_shiftW hA.cont s').comp continuous_real_toNNReal)
    (by positivity) (by linarith)] at hin0
  refine ⟨s',d,?_,by rw [hs']; exact hsε,?_,windowRule_of_geometry hA hgap (κ := 1/80) (by norm_num) le_rfl hτκ
    (fun r hr => (hosc r hr).le) hpole hin0 hg⟩
  · rcases hst with h | h
    · left
      refine ⟨?_,h.2⟩
      change (s : ℝ).toNNReal = 0
      rw [h.1]
      simp
    · right
      rw [←NNReal.coe_lt_coe,hs']
      exact h
  · rw [←NNReal.coe_lt_coe,NNReal.coe_add,hs']
    exact hsτ

end IGBlueprint.Lib.N23_1Fin
