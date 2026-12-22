import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra

set_option autoImplicit false

/-! 9.3/37. Appending one piece adds at most one cell. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib

theorem AppendPiece {s : Side} {u : Wall} {A B : Curve} {n : ℕ}
    (ha : A = Curve.const (pt 0) ∨ A.Simple) (hb : B.Simple)
    (hj : A.finish = B.start) (hd : A.trace ∩ B.trace = {A.finish})
    (hA : A ≠ Curve.const (pt 0) → ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), m ≤ n ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m, ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, A.run r ∈ s.physicalRay) ∨
       (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), A.run t ∈ s.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value (A.run t')).re| = v)))
    (hB : ((∀ t ∈ Ioo (0:ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, B.run r ∈ s.physicalRay) ∨
       (∀ t ∈ Ioo (0:ℝ) 1, B.run t ∈ s.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (0:ℝ) 1, u.val |(value (B.run t')).re| = v))) :
    ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), m ≤ n+1 ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m, ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, (A.join B).run r ∈ s.physicalRay) ∨
       (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), (A.join B).run t ∈ s.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value ((A.join B).run t')).re| = v)) := by
  by_cases h0 : A = Curve.const (pt 0)
  · subst h0
    have hB0 : B.start = pt 0 := hj.symm.trans (by simp [Curve.finish, N7_3Base.curve_const_run])
    rw [N7_3Geometry.const_join_eq hB0]
    refine ⟨1, ![0, 1], by omega, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all,
      rfl, rfl, fun i => ?_⟩
    fin_cases i
    exact hB
  have hAs : A.Simple := ha.resolve_left h0
  obtain ⟨-, -, -, -, θ, φ, ψ, hθ, hφsm, hφc, hφ0, hφθ, hφ1,
    hψsm, hψc, hψ0, hψhalf, hψ1, hψφ, hφψ, hrunL, hrunR⟩ := N7_3Geometry.join_reparam hAs hb hj hd
  obtain ⟨m, τ, hmn, hτm, hτ0, hτ1, hpieces⟩ := hA h0
  let τ' : Fin (m + 2) → ℝ := fun i => if h : i.1 ≤ m then ψ (τ ⟨i.1, by omega⟩ / 2) else 1
  have hτ_mem : ∀ i : Fin (m + 1), τ i / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun i =>
    ⟨by linarith [hτ0 ▸ hτm.monotone (Fin.zero_le i)], by linarith [hτ1 ▸ hτm.monotone (Fin.le_last i)]⟩
  refine ⟨m + 1, τ', by omega, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [τ']; split_ifs with hi hj
    · exact hψsm ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩
        ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (div_lt_div_of_pos_right (hτm hij) two_pos)
    · have hle : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ θ := by
        rw [← hψhalf]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
      exact hle.trans_lt hθ.2
    · omega
    · omega
  · simp [τ', hτ0, hψ0]
  · simp [τ']
  · intro i
    by_cases hi : i.1 < m
    · have hτl : τ' i.castSucc = ψ (τ ⟨i.1, by omega⟩ / 2) := by simp [τ', hi.le]
      have hτr : τ' i.succ = ψ (τ ⟨i.1 + 1, by omega⟩ / 2) := by simp [τ', Nat.succ_le_of_lt hi]
      rw [hτl, hτr]
      have hmap_Ioo : ∀ t ∈ Ioo (ψ (τ ⟨i.1, by omega⟩ / 2)) (ψ (τ ⟨i.1 + 1, by omega⟩ / 2)),
          t ∈ Ioo (0 : ℝ) θ ∧ 2 * φ t ∈ Ioo (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩) := fun t ht => by
        have h0le : 0 ≤ ψ (τ ⟨i.1, by omega⟩ / 2) := by
          rw [← hψ0]; exact hψsm.monotoneOn unitInterval.zero_mem ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (hτ_mem _).1
        have hleθ : ψ (τ ⟨i.1 + 1, by omega⟩ / 2) ≤ θ := by
          rw [← hψhalf]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
        have htI : t ∈ Ioo (0 : ℝ) θ := ⟨h0le.trans_lt ht.1, ht.2.trans_le hleθ⟩
        have h0le1 : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ 1 := (ht.1.le.trans ht.2.le).trans (hleθ.trans hθ.2.le)
        have hlt1 : τ ⟨i.1, by omega⟩ / 2 < φ t := by
          rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
          exact hφsm ⟨h0le, h0le1⟩ ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ht.1
        have hlt2 : φ t < τ ⟨i.1 + 1, by omega⟩ / 2 := by
          rw [← hφψ _ ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩]
          exact hφsm ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩ ⟨h0le.trans (ht.1.le.trans ht.2.le), hleθ.trans hθ.2.le⟩ ht.2
        exact ⟨htI, by linarith, by linarith⟩
      rcases hpieces ⟨i.1, hi⟩ with hact | hconn
      · left; intro t ht hev
        obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
        have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = A.run (2 * φ r) := by
          filter_upwards [isOpen_Ioo.mem_nhds htI] with r hr; exact hrunL r ⟨hr.1.le, hr.2.le⟩
        have h2φ01 : 2 * φ t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_lt (hτ0 ▸ hτm.monotone (Fin.zero_le _)) h2φ.1, h2φ.2.trans_le (hτ1 ▸ hτm.monotone (Fin.le_last _))⟩
        have hψ_at : ContinuousAt (fun x : ℝ => ψ (x / 2)) (2 * φ t) :=
          (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ01.1], by linarith [h2φ01.2]⟩)
            Ioo_subset_Icc_self)).comp (continuous_id.div_const 2).continuousAt
        have hpre := hψ_at.preimage_mem_nhds (by
          have : ψ (2 * φ t / 2) = t := by rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hψφ t ⟨htI.1.le, htI.2.le.trans hθ.2.le⟩
          rw [this]; exact hev.and hrun_ev)
        have hevA : ∀ᶠ x in 𝓝 (2 * φ t), A.run x ∈ s.physicalRay := by
          filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ01] with x ⟨hx1, hx2⟩ hxI
          have hφψx : φ (ψ (x / 2)) = x / 2 := hφψ (x / 2) ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
          rwa [hx2, hφψx, mul_div_cancel₀ _ two_ne_zero] at hx1
        exact hact (2 * φ t) h2φ hevA
      · right; intro t ht
        obtain ⟨htI, h2φ⟩ := hmap_Ioo t ht
        rw [hrunL t ⟨htI.1.le, htI.2.le⟩]
        obtain ⟨hray, v, hv, hval⟩ := hconn (2 * φ t) h2φ
        refine ⟨hray, v, hv, fun t' ht' => ?_⟩
        obtain ⟨ht'I, h2φ'⟩ := hmap_Ioo t' ht'
        rw [hrunL t' ⟨ht'I.1.le, ht'I.2.le⟩]
        exact hval (2 * φ t') h2φ'
    · have him : i.1 = m := by omega
      have hτl : τ' i.castSucc = θ := by
        simp [τ', him, show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, hτ1, ← one_div, hψhalf]
      have hτr : τ' i.succ = 1 := by simp [τ', him]
      rw [hτl, hτr]
      have h2φ : ∀ t ∈ Ioo θ 1, 2 * φ t - 1 ∈ Ioo (0 : ℝ) 1 := fun t ht => by
        have h1 : 1 / 2 < φ t := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ ht.1
        have h2 : φ t < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ unitInterval.one_mem ht.2
        exact ⟨by linarith, by linarith⟩
      rcases hB with hact | hconn
      · left
        intro t ht hev
        have hI : t ∈ Ioo (0:ℝ) 1 := ⟨hθ.1.trans ht.1, ht.2⟩
        have hrun_ev : ∀ᶠ r in 𝓝 t, (A.join B).run r = B.run (2 * φ r - 1) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
          exact hrunR r ⟨hr.1.le, hr.2.le⟩
        have h01 := h2φ t ht
        have hψ_at : ContinuousAt (fun x : ℝ => ψ ((x + 1) / 2)) (2 * φ t - 1) :=
          (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds
            ⟨by linarith [h01.1], by linarith [h01.2]⟩) Ioo_subset_Icc_self)).comp
            ((continuous_id.add continuous_const).div_const 2).continuousAt
        have hpre := hψ_at.preimage_mem_nhds (by
          have : ψ (((2 * φ t - 1) + 1) / 2) = t := by
            rw [show ((2 * φ t - 1) + 1) / 2 = φ t by ring]
            exact hψφ t ⟨hI.1.le, hI.2.le⟩
          rw [this]; exact hev.and hrun_ev)
        have hevB : ∀ᶠ x in 𝓝 (2 * φ t - 1), B.run x ∈ s.physicalRay := by
          filter_upwards [hpre, isOpen_Ioo.mem_nhds h01] with x ⟨hx1, hx2⟩ hxI
          have hφψx : φ (ψ ((x + 1) / 2)) = (x + 1) / 2 :=
            hφψ _ ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
          rwa [hx2, hφψx, show 2 * ((x + 1) / 2) - 1 = x by ring] at hx1
        exact hact _ h01 hevB
      · right
        intro t ht
        rw [hrunR t ⟨ht.1.le, ht.2.le⟩]
        obtain ⟨hray, v, hv, hval⟩ := hconn _ (h2φ t ht)
        refine ⟨hray, v, hv, fun t' ht' => ?_⟩
        rw [hrunR t' ⟨ht'.1.le, ht'.2.le⟩]
        exact hval _ (h2φ t' ht')

end IGBlueprint.Lib.N9_3
