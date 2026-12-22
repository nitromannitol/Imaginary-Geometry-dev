import IGBlueprint.Lib.N27_3GeoLive
import InteractingSLE.Spec.Supplement.S7Filling
import InteractingSLE.Spec.Supplement.SB2LkDom
import InteractingSLE.Spec.Supplement.Aux10FullLocal
import InteractingSLE.Spec.Restart.ClockTrace

/-!
# Node 27.3, geometry G1: real points which a simple stage has not swallowed

A real point is alive as long as the trace has not reached the real line at or beyond it.
A connected set off the trace cannot join a swallowed neighbourhood of a real point to a
later point of the trace.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Bornology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- The point `X` is alive at time `q` if no real point of the trace up to time `q` lies at
or beyond it. -/
theorem alive_of_no_real_beyond {a : Stage} (hgen : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {q : ℝ≥0} (hq : (q : ℝ≥0∞) ≤ a.life) {X : ℝ} (hX : X ≠ 0)
    (hbeyond : ∀ u ≤ q, (a.η u).im = 0 → (a.η u).re / X < 1) :
    ∃ v, IsForwardSol a.toDrive.realDriver (X : ℂ) q v := by
  have hsub : ∀ t : ℝ≥0, t ≤ q → (t : ℝ≥0∞) ≤ a.life := fun t ht =>
    (ENNReal.coe_le_coe.2 ht).trans hq
  have hgq : IsGeneratingTrace a.W q a.η :=
    ⟨hgen.1.1, hgen.1.2.1.mono fun t ht => hsub t (ENNReal.coe_le_coe.1 ht),
      fun t ht => hgen.1.2.2 t (ht.trans_le hq)⟩
  have hhull : fwdHull (fun s : ℝ => a.W s.toNNReal) q = fillH (a.η '' Icc 0 q) :=
    Theorem14.SB.Lk.fwdHull_eq_fillH_horizon hW hW0 hgq
  set A := a.η '' Icc 0 q with hA
  have hAc : IsCompact A :=
    isCompact_Icc.image_of_continuousOn (hgq.2.1.mono fun t ht => ENNReal.coe_le_coe.2 ht.2)
  set R : Set ℂ := {w | w.im = 0 ∧ 1 ≤ w.re / X} with hR
  have hRc : IsClosed R :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.div_const X))
  have hRconv : Convex ℝ R := by
    have h1 : IsLinearMap ℝ fun w : ℂ => w.im := ⟨fun x y => by simp, fun c x => by simp⟩
    have h2 : IsLinearMap ℝ fun w : ℂ => w.re / X :=
      ⟨fun x y => by simp [add_div], fun c x => by simp [mul_div_assoc]⟩
    exact (convex_hyperplane h1 0).inter (convex_halfSpace_ge h2 1)
  have hdis : Disjoint A R := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨h1, h2⟩
    exact absurd h2 (not_le.2 (hbeyond u hu.2 h1))
  obtain ⟨δ, hδ, hsep⟩ := hdis.exists_thickenings hAc hRc
  set N := H ∩ thickening δ R with hN
  have hNc : IsPreconnected N := (convex_H.inter (hRconv.thickening δ)).isPreconnected
  have hNA : N ⊆ H \ A := fun w hw =>
    ⟨hw.1, fun h => Set.disjoint_left.1 hsep (self_subset_thickening hδ A h) hw.2⟩
  have hNub : ¬ IsBounded N := by
    intro hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖(X : ℂ)‖)
    have hXn : 0 < ‖(X : ℂ)‖ := norm_pos_iff.2 (Complex.ofReal_ne_zero.2 hX)
    set w : ℂ := ((((n : ℝ) + 1) * X : ℝ) : ℂ) + (δ / 2 : ℝ) * Complex.I with hw
    have hwre : w.re = ((n : ℝ) + 1) * X := by simp [hw]
    have hwim : w.im = δ / 2 := by simp [hw]
    have hwN : w ∈ N := by
      refine ⟨by show 0 < w.im; rw [hwim]; linarith, mem_thickening_iff.2 ?_⟩
      refine ⟨((((n : ℝ) + 1) * X : ℝ) : ℂ), ⟨Complex.ofReal_im _, ?_⟩, ?_⟩
      · rw [Complex.ofReal_re, mul_div_assoc, div_self hX, mul_one]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · rw [dist_eq_norm, hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
    have h1 : ((n : ℝ) + 1) * ‖(X : ℂ)‖ ≤ ‖w‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm w)
      rw [hwre, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
        Complex.norm_real, Real.norm_eq_abs]
    have h2 : C < (n : ℝ) * ‖(X : ℂ)‖ := (div_lt_iff₀ hXn).1 hn
    nlinarith [hC w hwN]
  have hball : ∀ w ∈ H, dist w (X : ℂ) < δ → w ∉ fillH A := by
    intro w hwH hwX hfill
    have hwN : w ∈ N := by
      refine ⟨hwH, mem_thickening_iff.2 ⟨(X : ℂ), ⟨Complex.ofReal_im _, ?_⟩, hwX⟩⟩
      rw [Complex.ofReal_re, div_self hX]
    have hcomp : N ⊆ connectedComponentIn (H \ A) w :=
      hNc.subset_connectedComponentIn hwN hNA
    rcases hfill.2 with h | h
    · rw [hAc.isClosed.closure_eq] at h
      exact (hNA hwN).2 h
    · rw [hAc.isClosed.closure_eq] at h
      exact hNub (h.subset hcomp)
  refine Aux10.exists_isForwardSol_of_notMem_closure (hW.comp continuous_real_toNNReal)
    (by simpa using hW0) q.coe_nonneg hX fun h => ?_
  change (X : ℂ) ∈ closure (fwdHull (fun s : ℝ => a.W s.toNNReal) q) at h
  rw [hhull] at h
  obtain ⟨w, hw, hwX⟩ := Metric.mem_closure_iff.1 h δ hδ
  exact hball w hw.1 (by rwa [dist_comm]) hw

/-- A connected set off the trace up to a real visit beyond `X`, adherent to `X`, does not
reach a later point of the trace. -/
theorem not_mem_after_real_beyond {a : Stage} (hgen : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hinj : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life}) {X : ℝ} (hX : X ≠ 0)
    {τ p : ℝ≥0} (hτp : τ < p) (hp : (p : ℝ≥0∞) ≤ a.life) (hτim : (a.η τ).im = 0)
    (hτre : 1 < (a.η τ).re / X) (hoff : ∀ u ≤ τ, a.η u ≠ (X : ℂ))
    {S : Set ℂ} (hS : IsPreconnected S) (hSH : S ⊆ H) (hSoff : Disjoint S (a.η '' Icc 0 τ))
    (hXS : (X : ℂ) ∈ closure S) (hpS : a.η p ∈ S) : False := by
  have hτlife : (τ : ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 hτp.le).trans hp
  have hη0 : a.η 0 = 0 := hgen.1.1
  set z := (a.η τ).re with hz
  have hηz : a.η τ = (z : ℂ) := Complex.ext (by simp [hz]) (by simp [hτim])
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have : z = 0 := by rw [hz, h, hη0, Complex.zero_re]
    rw [this, zero_div] at hτre
    linarith
  set A := a.η '' Icc 0 τ with hA
  have hcont : ContinuousOn a.η (Icc 0 τ) :=
    hgen.1.2.1.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans hτlife
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hcont
  have hmem : ∀ t : unitInterval, Real.toNNReal t.1 * τ ∈ Icc (0 : ℝ≥0) τ := fun t =>
    ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 t.2.2)⟩
  have hfc : Continuous fun t : unitInterval => a.η (Real.toNNReal t.1 * τ) :=
    hcont.comp_continuous ((continuous_real_toNNReal.comp continuous_subtype_val).mul
      continuous_const) hmem
  have hfi : Function.Injective fun t : unitInterval => a.η (Real.toNNReal t.1 * τ) := by
    intro s t h
    have h1 := hinj (show ((Real.toNNReal s.1 * τ : ℝ≥0) : ℝ≥0∞) ≤ a.life from
      (ENNReal.coe_le_coe.2 (hmem s).2).trans hτlife)
      (show ((Real.toNNReal t.1 * τ : ℝ≥0) : ℝ≥0∞) ≤ a.life from
      (ENNReal.coe_le_coe.2 (hmem t).2).trans hτlife) h
    have h2 := mul_right_cancel₀ hτ0.ne' h1
    exact Subtype.ext ((Real.toNNReal_eq_toNNReal_iff s.2.1 t.2.1).1 h2)
  have hfim : ∀ t : unitInterval, 0 ≤ (a.η (Real.toNNReal t.1 * τ)).im := fun t =>
    hgen.2.1 _ ((ENNReal.coe_le_coe.2 (hmem t).2).trans hτlife)
  have hfr : range (fun t : unitInterval => a.η (Real.toNNReal t.1 * τ)) = A := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem _ (hmem t)
    · rintro _ ⟨u, hu, rfl⟩
      have h1 : ((u / τ : ℝ≥0) : ℝ) ∈ unitInterval :=
        ⟨NNReal.coe_nonneg _, by exact_mod_cast div_le_one_of_le₀ hu.2 zero_le⟩
      refine ⟨⟨_, h1⟩, ?_⟩
      show a.η (Real.toNNReal ((u / τ : ℝ≥0) : ℝ) * τ) = a.η u
      rw [Real.toNNReal_coe, div_mul_cancel₀ u hτ0.ne']
  have hXA : (X : ℂ) ∉ A := by
    rintro ⟨u, hu, h⟩
    exact hoff u hu.2 h
  have key : ∃ r > 0, ∀ w ∈ H, dist w (X : ℂ) < r →
      IsBounded (connectedComponentIn (H \ A) w) := by
    have h0 : a.η (Real.toNNReal (0 : ℝ) * τ) = ((0 : ℝ) : ℂ) := by simp [hη0]
    have h1 : a.η (Real.toNNReal (1 : ℝ) * τ) = (z : ℂ) := by simp [hηz]
    let c : Path ((0 : ℝ) : ℂ) (z : ℂ) := ⟨⟨_, hfc⟩, h0, h1⟩
    have hcr : range c = A := hfr
    rcases lt_or_gt_of_ne hX with hXn | hXp
    · have hzX : z < X := by
        have := (lt_div_iff_of_neg hXn).1 hτre
        rwa [one_mul] at this
      have hr : range c.symm = A := by rw [Path.symm_range, hcr]
      have h2 := Supp7.filling_arc (x₂ := z) (x₁ := 0) (hzX.trans hXn) c.symm
        (fun s t h => unitInterval.symm_involutive.injective (hfi h))
        (fun t => hfim (unitInterval.symm t)) (x := X) ⟨hzX, hXn⟩ (by rwa [hr])
      rwa [hr] at h2
    · have hXz : X < z := by
        have := (lt_div_iff₀ hXp).1 hτre
        rwa [one_mul] at this
      have h2 := Supp7.filling_arc (x₂ := 0) (x₁ := z) (hXp.trans hXz) c hfi hfim
        (x := X) ⟨hXp, hXz⟩ (by rwa [hcr])
      rwa [hcr] at h2
  obtain ⟨r, hr, hb⟩ := key
  obtain ⟨b, hbS, hbX⟩ := Metric.mem_closure_iff.1 hXS r hr
  have hSA : S ⊆ H \ A := fun w hw => ⟨hSH hw, Set.disjoint_left.1 hSoff hw⟩
  have hSb : S ⊆ connectedComponentIn (H \ A) b := hS.subset_connectedComponentIn hbS hSA
  have hbd := hb b (hSH hbS) (by rwa [dist_comm])
  set C := connectedComponentIn (H \ A) b with hC
  have hCo : IsOpen C := (isOpen_H.sdiff hAc.isClosed).connectedComponentIn
  have hpC : a.η p ∈ C := hSb hpS
  have hcl : a.η p ∈ closure (H \ fillH A) :=
    InteractingSLE.Restart.IsGeneratingTrace.mem_closure_of_lt hgen.1 hW.continuousOn hW0 hτp hp
  obtain ⟨w, hwC, hwH, hwf⟩ := mem_closure_iff.1 hcl C hCo hpC
  refine hwf ⟨hwH, Or.inr ?_⟩
  rw [hAc.isClosed.closure_eq]
  change Bornology.IsBounded (connectedComponentIn (H \ A) w)
  rw [← connectedComponentIn_eq hwC]
  exact hbd

end IGBlueprint.Lib.N27_3
