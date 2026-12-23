import IGBlueprint.Lib.N80_3FinGrwRay

/-!
# Node 80.3, `GrowStep`: the capacity clock along a piece of a line

`ray_clock`: when the stub of a ray joined with the image of a curve is a longer stub of the ray, the curve runs along the ray
with a nondecreasing continuous clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clk)
open IGBlueprint.Lib.N47_2Fin (part_of)

/-- Two functions with one curve: a change of clock, when the second one rests on no interval. -/
theorem clk_between {f g : ℝ → Sph} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h : Curve.ofFun f = Curve.ofFun g)
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, g c ≠ g a) : ∃ σ : ℝ → ℝ, Clk σ ∧ ∀ u ∈ Icc (0 : ℝ) 1, g (σ u) = f u := by
  obtain ⟨κ, hκ⟩ := exists_clocked hg
  obtain ⟨l, hl⟩ := exists_clocked hf
  have hs := hκ.strict hn
  set σ : ℝ → ℝ := fun u => Function.invFunOn κ (Icc 0 1) (l u)
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, σ u ∈ Icc (0 : ℝ) 1 := fun u hu => hκ.surj.mapsTo_invFunOn (hl.maps hu)
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, κ (σ u) = l u := fun u hu => hκ.surj.rightInvOn_invFunOn (hl.maps hu)
  refine ⟨σ, ⟨fun u hu v hv' huv => ?_, hm, fun t ht => ?_⟩, fun u hu => ?_⟩
  · by_contra hc
    have h1 := hs (hm v hv') (hm u hu) (not_le.1 hc)
    rw [hv u hu, hv v hv'] at h1
    exact absurd (hl.mono hu hv' huv) (not_le.2 h1)
  · obtain ⟨u, hu, e⟩ := hl.surj (hκ.maps ht)
    exact ⟨u, hu, hs.injOn (hm u hu) ht ((hv u hu).trans e)⟩
  · rw [← hκ.run _ (hm u hu), hv u hu, ← h]
    exact hl.run u hu

/-- **The clock.** -/
theorem ray_clock {e : PlaneRay} (hg : e.generated) {T₀ T₁ : ℝ} {C : Curve} {Φ : Sph → Sph} (hΦ : ContinuousOn Φ C.trace)
    (hS : (e.prefixTo T₀).finish = Φ C.start) (hj : (e.prefixTo T₀).join (C.map Φ) = e.prefixTo T₁) (h01 : T₀ < T₁) :
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Icc 0 1) ∧ ContinuousOn σ (Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = T₁ - T₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, pt (e.η (T₀ + σ s)) = Φ (C.run s) := by
  have hF : ContinuousOn (fun s => Φ (C.run s)) (Icc 0 1) :=
    hΦ.comp (N60_4Fin.run_cont C).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have hSM : (e.prefixTo T₀).finish = (C.map Φ).start := by
    rw [hS]; exact ((N7_4Fin.map_facts' hΦ).1).symm
  obtain ⟨θ, hθ, j1, j2⟩ := N60_4Fin.join_split hSM
  rw [hj] at j1 j2
  set P : ℝ → Sph := fun r => if r ≤ 0 then pt 0 else pt (e.η (T₁ + Real.log r)) with hP
  have hPc : ContinuousOn P (Icc 0 1) := N79_1Driven.continuousOn_prefix hg T₁
  obtain ⟨κ, hκ⟩ := exists_clocked hPc
  -- the time of the stub on the representative
  set w := Real.exp (T₀ - T₁) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hw0.le, hw1.le⟩
  obtain ⟨v, hv, hvθ⟩ := hκ.surj hθ
  have hpart : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → (e.prefixTo T₁).part (κ a) (κ b) = Curve.ofFun fun s => P (a + (b - a) * s) :=
    fun ha hab hb => part_of (d := e.prefixTo T₁) hab (hκ.cont.mono (Icc_subset_Icc ha hb)) (hκ.mono.mono (Icc_subset_Icc ha hb))
      fun s hs => hκ.run s (Icc_subset_Icc ha hb hs)
  have hv0 : 0 < v := by
    rcases hv.1.eq_or_lt with h | h
    · exfalso
      have h1 := hpart le_rfl hv.1 hv.2
      rw [hκ.zero, hvθ, j1] at h1
      refine prefix_ne_const hg T₀ (h1.trans (N1_2.ofFun_congr fun s _ => ?_))
      rw [← h]; simp [hP]
    · exact h
  have hvw : v = w := by
    have h1 := hpart le_rfl hv.1 hv.2
    rw [hκ.zero, hvθ, j1] at h1
    have h2 : e.prefixTo T₀ = e.prefixTo (T₁ + Real.log v) := by
      rw [h1]
      refine N1_2.ofFun_congr fun s hs => ?_
      have e1 : 0 + (v - 0) * s = v * s := by ring
      show (if _ then _ else _) = _
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [e1, ite_eq_right (not_le.2 (mul_pos hv0 h)), ite_eq_right (not_le.2 h), Real.log_mul hv0.ne' h.ne', add_assoc]
    have h3 := (ray_eq hg hg h2).1
    rw [hw, show T₀ - T₁ = Real.log v by linarith, Real.exp_log hv0]
  clear_value w
  subst hvw
  have hCg : C.map Φ = Curve.ofFun fun s => P (v + (1 - v) * s) := by
    have h1 := hpart hv.1 hv.2 le_rfl
    rw [hκ.one, hvθ, j2] at h1
    exact h1
  have hCf : C.map Φ = Curve.ofFun fun s => Φ (C.run s) := rfl
  have h1v : 0 < 1 - v := by linarith
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, v + (1 - v) * s ∈ Icc v 1 := fun s hs =>
    ⟨by nlinarith [mul_nonneg h1v.le hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 h1v.le]⟩
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, P (v + (1 - v) * s) = pt (e.η (T₁ + Real.log (v + (1 - v) * s))) := fun s hs =>
    ite_eq_right (not_le.2 (hv0.trans_le (hmem s hs).1))
  obtain ⟨σ₀, hσ, hσe⟩ := clk_between hF
    (hPc.comp (f := fun s => v + (1 - v) * s) (by fun_prop) fun s hs => ⟨hv0.le.trans (hmem s hs).1, (hmem s hs).2⟩)
    (hCf.symm.trans hCg) fun a b ha hab hb => by
      by_contra hc
      push Not at hc
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
      have hlog : Real.log (v + (1 - v) * a) < Real.log (v + (1 - v) * b) :=
        Real.log_lt_log (hv0.trans_le (hmem a haI).1) (by nlinarith)
      refine N74_1Ray.not_const_eta hg (add_lt_add_right hlog T₁) fun x hx => ?_
      set c := (Real.exp (x - T₁) - v) / (1 - v) with hcdef
      have hca : v + (1 - v) * c = Real.exp (x - T₁) := by rw [hcdef]; field_simp; ring
      have h2 : v + (1 - v) * a ≤ Real.exp (x - T₁) := by
        rw [← Real.log_le_iff_le_exp (hv0.trans_le (hmem a haI).1)]; linarith [hx.1]
      have h3 : Real.exp (x - T₁) ≤ v + (1 - v) * b := by
        rw [← Real.le_log_iff_exp_le (hv0.trans_le (hmem b ⟨ha.trans hab.le, hb⟩).1)]; linarith [hx.2]
      have hcI : c ∈ Icc a b := by
        rw [← hca] at h2 h3
        exact ⟨le_of_mul_le_mul_left (by linarith) h1v, le_of_mul_le_mul_left (by linarith) h1v⟩
      have h4 : P (v + (1 - v) * c) = P (v + (1 - v) * a) := hc c hcI
      rw [hval c ⟨ha.trans hcI.1, hcI.2.trans hb⟩, hval a haI, hca, Real.log_exp] at h4
      have h5 := OnePoint.coe_injective h4
      rwa [show T₁ + (x - T₁) = x by ring] at h5
  refine ⟨fun s => T₁ + Real.log (v + (1 - v) * σ₀ s) - T₀, fun a ha b hb hab => ?_, ?_, ?_, ?_, fun s hs => ?_⟩
  · have h1 := hσ.mono ha hb hab
    have h2 := Real.log_le_log (hv0.trans_le (hmem _ (hσ.maps ha)).1)
      (show v + (1 - v) * σ₀ a ≤ v + (1 - v) * σ₀ b by nlinarith)
    simp only
    linarith
  · refine (continuousOn_const.add (ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul hσ.cont)) fun s hs =>
      (hv0.trans_le (hmem _ (hσ.maps hs)).1).ne')).sub continuousOn_const
  · have h1 : Real.log v = T₀ - T₁ := by rw [hw, Real.log_exp]
    simp only [hσ.zero, mul_zero, add_zero, h1]; ring
  · simp only [hσ.one, mul_one, add_sub_cancel, Real.log_one, add_zero]
  · have h1 : P (v + (1 - v) * σ₀ s) = Φ (C.run s) := hσe s hs
    rw [hval _ (hσ.maps hs)] at h1
    rw [← h1]
    congr 2; ring

end IGBlueprint.Lib.N80_3Fin.Grw
