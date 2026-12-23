import IGBlueprint.Lib.N67_2FinSep
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 67.2: the end of a bank on a ray, and the clock of an image

`ray_tail`: if the rim contains the outer part of the ray of the side `s`, from a point of the bank `s`, then the bank ends along this part.
`map_clock`: the clock of the image of a curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

/-- **The end of a bank along a ray.** -/
theorem ray_tail {Z : BankPair} {X : Curve} {s : Side} (hZ : Z.ordered X) (hX₀ : X.start = pole) (hX₁ : X.finish = pt 0) (hr : Z.rim ⊆ closure half)
    (hU : ∀ C ∈ Z.disks, C.U ⊆ half) {x τ : ℝ} (hx : 0 < x) (h : ∀ y ≥ x, realPt (s.sign * y) ∈ Z.rim) (hτ : τ ∈ I)
    (e : (Z s).run τ = realPt (s.sign * x)) :
    (Z s).run '' Icc τ 1 = insert pole ((fun y : ℝ => realPt (s.sign * y)) '' Ici x) ∧ ∀ y > x, ∃ t ∈ Ioo τ 1, (Z s).run t = realPt (s.sign * y) := by
  obtain ⟨hb, b0, b1⟩ := hZ.1 s
  have b0 := b0.trans hX₁
  have b1 : (Z s).run 1 = pole := b1.trans hX₀
  have hsub : (Z s).trace ⊆ Z.rim := by cases s; exacts [subset_union_left, subset_union_right]
  have hrc : Continuous fun y : ℝ => realPt (s.sign * y) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)
  have hss : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have h1 : ∀ y > x, realPt (s.sign * y) ∈ (Z s).trace := fun y hy =>
    side_real hZ hX₀ hX₁ hr hU (hx.trans hy) (by filter_upwards [Ioi_mem_nhds hy] with y' hy'; exact h y' hy'.le)
  have h2 : ∀ y > x, ∃ t ∈ Ioo τ 1, (Z s).run t = realPt (s.sign * y) := fun y hy => by
    obtain ⟨t, ht, e'⟩ := h1 y hy
    refine ⟨t, ⟨dir (s := s) hb b0 b1 (hsub.trans hr) ?_ ?_ hτ ht e e', ht.2.lt_of_ne fun h3 => ?_⟩, e'⟩
    · rw [← mul_assoc, hss, one_mul]; exact hx
    · rw [← mul_assoc, ← mul_assoc, hss, one_mul, one_mul]; exact hy
    · rw [h3, b1] at e'; exact real_pole _ e'.symm
  refine ⟨Subset.antisymm ?_ ?_, h2⟩
  · set J : Set Sph := insert pole ((fun y : ℝ => realPt (s.sign * y)) '' Ici x) with hJ
    have hJt : J ⊆ (Z s).trace := by
      rintro _ (rfl | ⟨y, hy, rfl⟩)
      · rw [← b1]; exact run_mem _ mem1
      · rcases eq_or_lt_of_le (mem_Ici.1 hy) with h3 | h3
        · subst h3; exact ⟨τ, hτ, e⟩
        · exact h1 y h3
    have hJc : IsPreconnected J := (isPreconnected_Ici.image _ hrc.continuousOn).subset_closure (subset_insert _ _) (insert_subset (by
      have h3 := N51_3Fin.pole_ray (J := (fun y : ℝ => s.sign * y) '' Ici x) fun R => ⟨_, ⟨max x (|R| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩, by
        rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
        exact (lt_of_le_of_lt (le_abs_self R) (by linarith [le_max_right x (|R| + 1)])).trans_le (le_abs_self _)⟩
      rwa [image_image] at h3) subset_closure)
    have hT := (hJc.image _ ((time_cont hb).mono hJt)).ordConnected
    rintro _ ⟨t, ht, rfl⟩
    have h4 : t ∈ (fun x => (Z s).firstTime {x}) '' J := hT.out
      ⟨(Z s).run τ, Or.inr ⟨x, self_mem_Ici, e.symm⟩, N15_1.firstTime_run hb hτ⟩ ⟨(Z s).run 1, Or.inl b1, N15_1.firstTime_run hb mem1⟩ ht
    obtain ⟨p, hp, e'⟩ := h4
    obtain ⟨t', ht', rfl⟩ := hJt hp
    have e'' : t' = t := (N15_1.firstTime_run hb ht').symm.trans e'
    rwa [← e'']
  · rintro _ (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨1, ⟨hτ.2, le_rfl⟩, b1⟩
    · rcases eq_or_lt_of_le (mem_Ici.1 hy) with h3 | h3
      · subst h3; exact ⟨τ, ⟨le_rfl, hτ.2⟩, e⟩
      · obtain ⟨t, ht, e'⟩ := h2 y h3
        exact ⟨t, Ioo_subset_Icc_self ht, e'⟩

/-- **The clock of the image of a curve.** -/
theorem map_clock {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) (hne : F c.start ≠ F c.finish) :
    0 < N1_1.Lc (c.map F) ∧ ∃ φ : ℝ → ℝ, MonotoneOn φ I ∧ (∀ t ∈ I, φ t ∈ I) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ I, (c.map F).run (φ t) = F (c.run t)) ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → (c.map F).part (φ a) (φ b) = (c.part a b).map F := by
  have hrc : ContinuousOn c.run I := (N17_2Window.continuous_run c).continuousOn
  have hG : ContinuousOn (fun t => F (c.run t)) I := hF.comp hrc fun t ht => ⟨t, ht, rfl⟩
  have e : c.map F = Curve.ofFun fun t => F (c.run t) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run c]
    exact N62_7Fin.map_ofFun hrc hG
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hG
  have hrun : ∀ t ∈ I, (c.map F).run (φ t) = F (c.run t) := fun t ht => by rw [e]; exact hφ.run t ht
  refine ⟨lt_of_le_of_ne (N1_1.Lc_nonneg _) fun h0 => hne ?_, φ, hφ.mono, fun t ht => hφ.maps ht, hφ.zero, hφ.one, hrun, fun a b ha hab hb => ?_⟩
  · have h1 := N10_9Fin.run_const h0.symm (φ 0) (φ 1)
    rwa [hrun 0 mem0, hrun 1 mem1] at h1
  · have hsub : Icc a b ⊆ I := Icc_subset_Icc ha hb
    have hmap : MapsTo (fun v : ℝ => a + (b - a) * v) I I := fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2, hv.1]⟩
    rw [N47_2Fin.part_of hab (hφ.cont.mono hsub) (hφ.mono.mono hsub) (G := fun t => F (c.run t)) fun t ht => hrun t (hsub ht)]
    have h2 : ContinuousOn (fun v : ℝ => c.run (a + (b - a) * v)) I := hrc.comp (by fun_prop) hmap
    exact (N62_7Fin.map_ofFun (F := fun v : ℝ => c.run (a + (b - a) * v)) h2 (hG.comp (by fun_prop) hmap)).symm

end IGBlueprint.Lib.N67_2Fin
