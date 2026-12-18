import IGBlueprint.Lib.N21_1PairCriticalChain

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2

/-- Absolute cotangent velocity of each label is bounded by the two
outermost reciprocal terms and decreasing spread rates. -/
theorem cot_abs_outer_le {x y z : ℝ} (hx : x∈Ioo 0 (2*π)) (hy : y∈Ioo 0 (2*π))
    (hz : z∈Ioo 0 (2*π)) (hxy : x ≤ y) (hyz : y ≤ z) :
    |Real.cot (y/2)| ≤ 2*z⁻¹+2*(2*π-x)⁻¹+
      (Real.cot (y/2)-Real.cot (z/2))+(Real.cot (x/2)-Real.cot (y/2)) := by
  have h₁ := GapContraction.cot_le_inv (y := z/2) (by linarith [hz.1]) (by linarith [hz.2])
  have h₂ := GapContraction.neg_cot_le_inv (y := x/2) (by linarith [hx.1]) (by linarith [hx.2])
  rw [show 1/(z/2)=2*z⁻¹ by field_simp [hz.1.ne']] at h₁
  rw [show 1/(π-x/2)=2*(2*π-x)⁻¹ by
    have hh : 2*π-x≠0 := (sub_pos.2 hx.2).ne'
    field_simp [hh] <;> ring] at h₂
  have hd₁ := GapPath.antitoneOn_cot_half' hx hy hxy
  have hd₂ := GapPath.antitoneOn_cot_half' hy hz hyz
  have hn₁ : 0 ≤ 2*z⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 hz.1.le)
  have hn₂ : 0 ≤ 2*(2*π-x)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sub_nonneg.2 hx.2.le))
  rw [abs_le]
  exact ⟨by linarith,by linarith⟩

theorem rawThrough_abs_cot_bound_outer {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a) (hB : B 0=0)
    {l j : a.Idx} (hl : ∀ i : a.Idx,l ≤ i) (hj : ∀ i : a.Idx,i ≤ j) (i : a.Idx)
    {C D : ℝ}
    (hC : (∫ r in (0:ℝ)..T,(R.gap a j r.toNNReal)⁻¹) ≤ C)
    (hD : (∫ r in (0:ℝ)..T,(2*π-R.gap a l r.toNNReal)⁻¹) ≤ D) :
    (∫ r in (0:ℝ)..T,|Real.cot (R.gap a i r.toNNReal/2)|) ≤ 2*C+2*D+4*π := by
  have hn (k : a.Idx) := ((h T le_rfl).2.2.1 k).1
  have hI (k : a.Idx) := GapContraction.intervalIntegrable_cot
    (X := R.gap a k) (((hR.2.1 _).add continuous_const).sub hR.1) (hn k)
  have hI₁ := (hn j).2.1.const_mul 2
  have hI₂ := (hn l).2.2.const_mul 2
  have hI₃ := rawPrefix_spreadRate_integrable h hR (le_rfl : T ≤ T) i j
  have hI₄ := rawPrefix_spreadRate_integrable h hR (le_rfl : T ≤ T) l i
  have hmono := intervalIntegral.integral_mono_ae_restrict T.2 (hI i).abs
    (((hI₁.add hI₂).add hI₃).add hI₄) (by
      filter_upwards [(hn l).1,(hn i).1,(hn j).1,ae_restrict_mem measurableSet_Icc] with r hrl hri hrj hmem
      have ht := Real.toNNReal_le_iff_le_coe.2 hmem.2
      have ho := (ordered_cut_iff a R r.toNNReal).1 (h _ ht).1
      exact cot_abs_outer_le hrl hri hrj (ho.1 (hl i)) (ho.1 (hj i)))
  have he : (∫ r in (0:ℝ)..T,2*(R.gap a j r.toNNReal)⁻¹+2*(2*π-R.gap a l r.toNNReal)⁻¹+
      cutSpreadRate a R i j r.toNNReal+cutSpreadRate a R l i r.toNNReal)=
      2*(∫ r in (0:ℝ)..T,(R.gap a j r.toNNReal)⁻¹)+
      2*(∫ r in (0:ℝ)..T,(2*π-R.gap a l r.toNNReal)⁻¹)+
      (∫ r in (0:ℝ)..T,cutSpreadRate a R i j r.toNNReal)+
      ∫ r in (0:ℝ)..T,cutSpreadRate a R l i r.toNNReal := by
    rw [intervalIntegral.integral_add ((hI₁.add hI₂).add hI₃) hI₄,
      intervalIntegral.integral_add (hI₁.add hI₂) hI₃,
      intervalIntegral.integral_add hI₁ hI₂,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hmono' := hmono.trans_eq he
  have h₃ := rawPrefix_spreadRate_integral_le h hR hB le_rfl (hj i)
  have h₄ := rawPrefix_spreadRate_integral_le h hR hB le_rfl (hl i)
  refine hmono'.trans ?_
  calc
    _ ≤ 2*C+2*D+2*π+2*π :=
      add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num))
        (mul_le_mul_of_nonneg_left hD (by norm_num))) h₃) h₄
    _ = _ := by ring

namespace BoundedRadialSegment

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ} {z : Ω → RawState a} {H : ℝ≥0}

local notation "Seg" => BoundedRadialSegment P F q μ a B z H

def reflect (X : Seg) :
    BoundedRadialSegment P F q (-μ) (reflectedWord a) (fun t ω => -B t ω)
      (fun ω => reflectedRawState a (z ω)) H := by
  let Y (ω : Ω) := reflectedRadial a (X.X ω)
  have hYa := adapted_reflectedRadial a X.adapted_X
  have hYf (ω : Ω) : (Y ω).frozen (reflectedWord a) := reflectedRadial_frozen (X.frozen_X ω)
  have hW := (radial_adapted_coordinates hYa).1
  have hV := (radial_adapted_coordinates hYa).2
  have hYm : Measurable Y := measurable_radial_of_frozen_coordinates
    (fun t => (hW t).mono (F.le t) le_rfl) (fun i t => (hV i t).mono (F.le t) le_rfl)
    measurable_const (fun ω => ⟨(hYf ω).1,(hYf ω).2.1⟩)
  exact ⟨Y,X.τ,hYm,hYa,hYf,X.stop,X.cap,X.through.mono fun _ h => ⟨h.1,h.2.reflect⟩⟩

theorem reflect_mono : Monotone (reflect : Seg → _) := by
  intro X Y h
  filter_upwards [h] with ω hw
  refine ⟨?_,fun t ht => ⟨?_,fun i => ?_⟩⟩
  · change X.τ ω ≤ Y.τ ω
    exact hw.1
  · change t ≤ X.τ ω at ht
    exact congrArg Neg.neg (hw.2 t ht).1
  · change t ≤ X.τ ω at ht
    by_cases hi : i<(reflectedWord a).data.length
    · simp only [reflect,reflectedRadial,dif_pos hi]
      exact congrArg Neg.neg ((hw.2 t ht).2 ((reflectedLabel a).symm ⟨i,hi⟩).val)
    · simp only [reflect,reflectedRadial,dif_neg hi]

/-- A coherent critical chain has almost surely a uniform bound on the
absolute integrated velocity of every labelled force, on all its
bounded stopping prefixes. -/
theorem critical_chain_abs_cot_bound [IsProbabilityMeasure P] (hq : 0 < q) (hρ : a.total= -2)
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hB₀ : ∀ ω, B 0 ω=0)
    (f : ℕ → Seg) (hf : Monotone f) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ n i, (∫ r in (0:ℝ)..(f n).τ ω,
      |Real.cot (((f n).X ω).gap a i r.toNNReal/2)|) ≤ K := by
  have ha : 0 < a.data.length := by
    by_contra h
    have he : a.data.length=0 := Nat.eq_zero_of_not_pos h
    haveI : IsEmpty a.Idx := ⟨fun i => by have := i.isLt; omega⟩
    simp [CircleWord.total] at hρ
  let l : a.Idx := ⟨0,ha⟩
  let j : a.Idx := ⟨a.data.length-1,by omega⟩
  have hl (i : a.Idx) : l ≤ i := Nat.zero_le _
  have hj (i : a.Idx) : i ≤ j := by change i.val ≤ a.data.length-1; have := i.isLt; omega
  have h₁ := critical_chain_outer_bound hq hρ hB hBc hB₀ f hf hj
  let g (n : ℕ) := (f n).reflect
  have hg : Monotone g := reflect_mono.comp hf
  have hrev (i : (reflectedWord a).Idx) : i ≤ reflectedLabel a l := by
    obtain ⟨i,rfl⟩ := (reflectedLabel a).surjective i
    exact (reflectedLabel_order a).2 (hl i)
  have hB' := InteractingSLE.Theorem14.GW2Sdf.isFilteredBrownianReal_neg hB
  have h₂ := critical_chain_outer_bound (μ := -μ) hq (by rw [reflectedWord_total,hρ]) hB'
    (fun ω => (hBc ω).neg) (fun ω => by simp [hB₀ ω]) g hg hrev
  filter_upwards [h₁,h₂,ae_all_iff.2 (fun n => (f n).through)] with ω h₁ω h₂ω ht
  obtain ⟨C,hC⟩ := h₁ω
  obtain ⟨D,hD⟩ := h₂ω
  refine ⟨2*C+2*D+4*π,fun n i => ?_⟩
  have hD' : (∫ r in (0:ℝ)..(f n).τ ω,(2*π-((f n).X ω).gap a l r.toNNReal)⁻¹) ≤ D := by
    have hh := hD n
    change (∫ r in (0:ℝ)..(f n).τ ω,
      ((reflectedRadial a ((f n).X ω)).gap (reflectedWord a) (reflectedLabel a l) r.toNNReal)⁻¹) ≤ D at hh
    simpa only [reflectedRadial_gap] using hh
  exact rawThrough_abs_cot_bound_outer (ht n).2 ((f n).frozen_X ω) (hB₀ ω) hl hj i (hC n) hD'

end BoundedRadialSegment

end IGBlueprint.Lib.N21_1Pair
