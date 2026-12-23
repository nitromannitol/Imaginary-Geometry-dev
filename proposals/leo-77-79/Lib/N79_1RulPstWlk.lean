import IGBlueprint.Lib.N79_1RulPstWay

/-!
# `PastRun`: the walk of a tracked line

`exists_walk`: if the rest of the line is the image of the path up to the time `c`, or the path runs through completely, there is a `Walk`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr run_cont)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open N40_4Fin (hcf hcf_cont)

variable {L : Curve} {F : SphereMap} {X : HalfPath} {c : ℝ≥0∞}

theorem map_runTo (hF : ContinuousOn F (closure half)) (hX : X.valid) (s : ℝ≥0) :
    (runTo X s).map F = Curve.ofFun fun u => F (pt (X.η (s * u).toNNReal)) := by
  rw [runTo_coe]
  exact N47_2Fin.map_ofFun (runTo_cont hX s).continuousOn (hF.mono (by rintro _ ⟨u, -, rfl⟩; exact pt_half hX _))

theorem runTo_zero (hX : X.valid) : runTo X 0 = Curve.const (pt 0) := by
  have := runTo_coe X 0
  rw [ENNReal.coe_zero] at this
  rw [this]
  simp only [NNReal.coe_zero, zero_mul, Real.toNNReal_zero, hX.2.1]
  rfl

theorem walk_top (hL : L.Simple) {f r₀ : ℝ} (h0 : 0 ≤ f) (hf : f < r₀) (h1 : r₀ ≤ 1) (hF : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hX : X.valid) (hi : Function.Injective X.η) (e : L.part f r₀ = (runTo X ⊤).map F) : ∃ ρ, Walk L F X ⊤ f r₀ ρ := by
  have hsub : hcf X '' Icc 0 1 ⊆ closure half := by rintro _ ⟨u, -, rfl⟩; exact hcf_half hX u
  have hE : ContinuousOn (F ∘ hcf X) (Icc 0 1) := (hF.mono hsub).comp (hcf_cont hX) fun u hu => mem_image_of_mem _ hu
  have hEi : InjOn (F ∘ hcf X) (Icc 0 1) := fun a ha b hb h => hcf_inj hi ha hb (hFi (hcf_half hX _) (hcf_half hX _) h)
  have e2 : L.part f r₀ = Curve.ofFun (F ∘ hcf X) := by
    rw [e]
    have : runTo X ⊤ = Curve.ofFun (hcf X) := by unfold runTo; rw [ite_eq_left rfl]; rfl
    rw [this]; exact N47_2Fin.map_ofFun (hcf_cont hX) (hF.mono hsub)
  obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := match_times hL h0 hf h1 hE hEi e2
  have hU : ∀ s : ℝ≥0, (s : ℝ) / (1 + s) ∈ Ico (0 : ℝ) 1 := fun s => ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hT : ∀ s : ℝ≥0, (tm ((s : ℝ) / (1 + s))).toNNReal = s := fun s => by
    have : tm ((s : ℝ) / (1 + s)) = s := by
      have h3 : (1 + (s : ℝ)) ≠ 0 := by positivity
      unfold tm; field_simp; simp
    rw [this, Real.toNNReal_coe]
  refine ⟨fun s => ρ ((s : ℝ) / (1 + s)), h0, hf, h1, by simpa using r2, fun s t hst _ => ?_, fun s _ => ?_, fun r hr => ?_, fun s _ => ?_,
    fun s h => absurd h.symm ENNReal.coe_ne_top, fun _ => ?_⟩
  · refine r1 (Ico_subset_Icc_self (hU s)) (Ico_subset_Icc_self (hU t)) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (s : ℝ) < t := hst
    nlinarith
  · rw [← r3]; exact r1 (Ico_subset_Icc_self (hU s)) ⟨zero_le_one, le_rfl⟩ (hU s).2
  · obtain ⟨u, hu, rfl⟩ := r4 (Ico_subset_Icc_self hr)
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h => by rw [h, r3] at hr; exact lt_irrefl _ hr.2
    have h2 : 0 < 1 - u := by linarith
    refine ⟨(tm u).toNNReal, ENNReal.coe_lt_top, ?_⟩
    show ρ _ = ρ u
    have h3 : 0 ≤ tm u := div_nonneg hu.1 h2.le
    rw [Real.coe_toNNReal _ h3]
    congr 1
    unfold tm; field_simp; ring
  · show L.part f (ρ _) = _
    rw [r5 _ (Ico_subset_Icc_self (hU s))]
    conv_rhs => rw [← hT s, ← whole_part hX (hU s)]
    refine (N47_2Fin.map_ofFun ?_ ?_).symm
    · exact (hcf_cont hX).comp (by fun_prop) fun v hv => ⟨mul_nonneg (hU s).1 hv.1, by nlinarith [(hU s).1, (hU s).2, hv.1, hv.2]⟩
    · exact hF.mono (by rintro _ ⟨u, -, rfl⟩; exact hcf_half hX _)
  · have h2 := congrArg Curve.finish e
    rw [part_finish] at h2
    rw [h2]
    have hc : (runTo X ⊤) = hcurve X := by unfold runTo; exact ite_eq_left rfl
    have htr : (hcurve X).trace ⊆ closure half := by
      have := upTo_half hX (c := ⊤)
      unfold upTo ending at this; rwa [ite_eq_left rfl, part_all] at this
    rw [hc]
    refine (N7_4Fin.map_facts' (hF.mono htr)).2.1.trans ?_
    exact congrArg F (N40_4Fin.hc_finish hX)

theorem walk_coe (hL : L.Simple) {f r₀ : ℝ} (h0 : 0 ≤ f) (hf : f < r₀) (h1 : r₀ ≤ 1) (hF : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hX : X.valid) (hi : Function.Injective X.η) {b : ℝ≥0} (hb : 0 < b) (e : L.part f r₀ = (runTo X b).map F) : ∃ ρ, Walk L F X b f r₀ ρ := by
  have hb' : (0 : ℝ) < b := hb
  have hE : ContinuousOn (fun u : ℝ => F (pt (X.η (b * u).toNNReal))) (Icc 0 1) :=
    hF.comp (runTo_cont hX b).continuousOn fun u _ => pt_half hX _
  have hEi : InjOn (fun u : ℝ => F (pt (X.η (b * u).toNNReal))) (Icc 0 1) := fun x hx y hy h => by
    have h2 := hi (OnePoint.coe_injective (hFi (pt_half hX _) (pt_half hX _) h))
    exact mul_left_cancel₀ hb'.ne' ((Real.toNNReal_eq_toNNReal_iff (mul_nonneg hb'.le hx.1) (mul_nonneg hb'.le hy.1)).1 h2)
  rw [map_runTo hF hX] at e
  obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := match_times hL h0 hf h1 hE hEi e
  have hU : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ b → (s : ℝ) / b ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by positivity, (div_le_one hb').2 (ENNReal.coe_le_coe.1 hs)⟩
  refine ⟨fun s => ρ ((s : ℝ) / b), h0, hf, h1, by simpa using r2, fun s t hst ht => ?_, fun s hs => ?_, fun r hr => ?_, fun s hs => ?_,
    fun s h => ?_, fun h => absurd h ENNReal.coe_ne_top⟩
  · refine r1 (hU s ((ENNReal.coe_le_coe.2 hst.le).trans ht)) (hU t ht) ?_
    exact div_lt_div_of_pos_right hst hb'
  · rw [← r3]; exact r1 (hU s hs.le) ⟨zero_le_one, le_rfl⟩ ((div_lt_one hb').2 (ENNReal.coe_lt_coe.1 hs))
  · obtain ⟨u, hu, rfl⟩ := r4 (Ico_subset_Icc_self hr)
    have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h => by rw [h, r3] at hr; exact lt_irrefl _ hr.2
    refine ⟨b * u.toNNReal, ENNReal.coe_lt_coe.2 ?_, ?_⟩
    · show (b : ℝ) * (u.toNNReal : ℝ) < b
      rw [Real.coe_toNNReal _ hu.1]; nlinarith
    · show ρ (((b * u.toNNReal : ℝ≥0) : ℝ) / b) = ρ u
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hu.1, mul_div_cancel_left₀ _ hb'.ne']
  · show L.part f (ρ _) = _
    rw [r5 _ (hU s hs), map_runTo hF hX]
    refine congrArg Curve.ofFun (funext fun u => ?_)
    rw [show (b : ℝ) * ((s : ℝ) / b * u) = s * u by field_simp]
  · have : b = s := ENNReal.coe_injective h
    show ρ _ = r₀
    rw [← this, div_self hb'.ne', r3]

/-- **The walk of a tracked line.** -/
theorem exists_walk (hL : L.Simple) {f : ℝ} (h0 : 0 ≤ f) (hf : f < 1) (hF : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hX : X.valid) (hi : Function.Injective X.η) (hc : 0 < c) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (h1 : t = 1 ∨ c = ⊤)
    (e : (L.part f 1).part 0 t = (runTo X c).map F) : ∃ r₀ ρ, Walk L F X c f r₀ ρ ∧ (c ≠ ⊤ → r₀ = 1) := by
  obtain ⟨κ, k0, k1, ks, km, kmo, hk⟩ := N63_1Fin.sub_clock L f 1
  obtain ⟨b, hb, hbt, hb1⟩ : ∃ b ∈ Icc (0 : ℝ) 1, κ b = t ∧ (t = 1 → b = 1) := by
    by_cases h : t = 1
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [k1, h], fun _ => rfl⟩
    · obtain ⟨b, hb, h2⟩ := ks ⟨ht.1.le, ht.2⟩
      exact ⟨b, hb, h2, fun h3 => absurd h3 h⟩
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 fun h => by rw [← h, k0] at hbt; exact ht.1.ne hbt
  have h2 := hk 0 b le_rfl hb.1 hb.2
  rw [k0, hbt, e, mul_zero, add_zero] at h2
  have h3 : f < f + (1 - f) * b := by nlinarith
  have h4 : f + (1 - f) * b ≤ 1 := by nlinarith [hb.2]
  have h5 : c ≠ ⊤ → f + (1 - f) * b = 1 := fun h => by rw [hb1 (h1.resolve_right h)]; ring
  refine ⟨f + (1 - f) * b, ?_⟩
  induction c with
  | top => obtain ⟨ρ, h⟩ := walk_top hL h0 h3 h4 hF hFi hX hi h2.symm; exact ⟨ρ, h, h5⟩
  | coe a => obtain ⟨ρ, h⟩ := walk_coe hL h0 h3 h4 hF hFi hX hi (ENNReal.coe_pos.1 hc) h2.symm; exact ⟨ρ, h, h5⟩

end IGBlueprint.Lib.N79_1RulPst
