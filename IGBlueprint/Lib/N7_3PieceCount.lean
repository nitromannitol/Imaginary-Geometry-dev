import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomConnect

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! Counted versions of the piece decomposition of a pass curve. -/

namespace IGBlueprint.Lib.N7_3PieceCount

open IGBlueprint InteractingSLE LQGMetric
open IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
open IGBlueprint.Lib.N7_2Algebra

local notation "QH" => QuantumZipper.H

/-- `PieceSpec.finite_pieces` with at most `N` pieces. -/
def Pieces (s : Side) (u : Wall) (c : Curve) (N : ℕ) : Prop :=
  ∃ m ≤ N, ∃ τ : Fin (m + 1) → ℝ,
    StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
    ∀ i : Fin m,
      ((∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), ¬ ∀ᶠ r in 𝓝 t, c.run r ∈ s.physicalRay) ∨
       (∀ t ∈ Ioo (τ i.castSucc) (τ i.succ), c.run t ∈ s.physicalRay ∧
         ∃ v ≤ 0, ∀ t' ∈ Ioo (τ i.castSucc) (τ i.succ), u.val |(value (c.run t')).re| = v))

theorem Pieces.mono {s : Side} {u : Wall} {c : Curve} {M N : ℕ} (h : Pieces s u c M)
    (hMN : M ≤ N) : Pieces s u c N := by
  obtain ⟨m, hm, rest⟩ := h
  exact ⟨m, hm.trans hMN, rest⟩

/-- Appending a connector piece adds at most one piece. -/
theorem pieces_join_connector {s : Side} {u : Wall} {A B : Curve} {N : ℕ}
    (hA : PieceSpec s u A) (hAc : Pieces s u A N) (hBsimp : B.Simple)
    (hjoin : A.finish = B.start) (hdis : A.trace ∩ B.trace = {A.finish})
    {v₀ : ℝ} (hv₀ : v₀ ≤ 0)
    (hBray : ∀ t ∈ Ioo (0 : ℝ) 1, B.run t ∈ s.physicalRay ∧ u.val |(value (B.run t)).re| = v₀) :
    Pieces s u (A.join B) (N + 1) := by
  rcases hA.simple with rfl | hAsimp
  · have hB0 : B.start = pt 0 := hjoin.symm.trans (by simp [Curve.finish, N7_3Base.curve_const_run])
    rw [const_join_eq hB0]
    exact ⟨1, by omega, ![0, 1], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl,
      rfl, fun i => by
        fin_cases i; right; intro t ht; exact ⟨(hBray t ht).1, v₀, hv₀, fun t' ht' => (hBray t' ht').2⟩⟩
  · obtain ⟨hJsimp, hJstart, _, hJtrace, θ, φ, ψ, hθ, hφsm, hφc, hφ0, hφθ, hφ1,
      hψsm, hψc, hψ0, hψhalf, hψ1, hψφ, hφψ, hrunL, hrunR⟩ := join_reparam hAsimp hBsimp hjoin hdis
    obtain ⟨m, hmN, τ, hτm, hτ0, hτ1, hpieces⟩ := hAc
    let τ' : Fin (m + 2) → ℝ := fun i => if h : i.1 ≤ m then ψ (τ ⟨i.1, by omega⟩ / 2) else 1
    have hτ_mem : ∀ i : Fin (m + 1), τ i / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun i =>
      ⟨by linarith [hτ0 ▸ hτm.monotone (Fin.zero_le i)], by linarith [hτ1 ▸ hτm.monotone (Fin.le_last i)]⟩
    refine ⟨m + 1, by omega, τ', ?_, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [τ']; split_ifs with hi hj
      · exact hψsm ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩
          ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (div_lt_div_of_pos_right (hτm hij) two_pos)
      · have hle : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ θ := by
          rw [← hψhalf]
          exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ (by norm_num) (hτ_mem _).2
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
          have h0le1 : ψ (τ ⟨i.1, by omega⟩ / 2) ≤ 1 := by
            rw [← hψ1]; exact hψsm.monotoneOn ⟨(hτ_mem _).1, (hτ_mem _).2.trans (by norm_num)⟩ unitInterval.one_mem ((hτ_mem _).2.trans (by norm_num))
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
        right; intro t ht
        have h2φ : 2 * φ t - 1 ∈ Ioo (0 : ℝ) 1 := by
          have h1 : 1 / 2 < φ t := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ ht.1
          have h2 : φ t < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht.1.le, ht.2.le⟩ unitInterval.one_mem ht.2
          exact ⟨by linarith, by linarith⟩
        rw [hrunR t ⟨ht.1.le, ht.2.le⟩]
        refine ⟨(hBray _ h2φ).1, v₀, hv₀, fun t' ht' => ?_⟩
        have h2φ' : 2 * φ t' - 1 ∈ Ioo (0 : ℝ) 1 := by
          have h1 : 1 / 2 < φ t' := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht'.1.le, ht'.2.le⟩ ht'.1
          have h2 : φ t' < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht'.1.le, ht'.2.le⟩ unitInterval.one_mem ht'.2
          exact ⟨by linarith, by linarith⟩
        rw [hrunR t' ⟨ht'.1.le, ht'.2.le⟩]
        exact (hBray _ h2φ').2

/-- Appending an active piece adds at most one piece. -/
theorem pieces_join_active {s : Side} {u : Wall} {A B : Curve} {N : ℕ}
    (hA : PieceSpec s u A) (hAc : Pieces s u A N) (hBsimp : B.Simple)
    (hjoin : A.finish = B.start) (hdis : A.trace ∩ B.trace = {A.finish})
    (hBno : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, B.run r ∈ s.physicalRay) :
    Pieces s u (A.join B) (N + 1) := by
  rcases hA.simple with rfl | hAsimp
  · have hB0 : B.start = pt 0 := hjoin.symm.trans (by simp [Curve.finish, N7_3Base.curve_const_run])
    rw [const_join_eq hB0]
    exact ⟨1, by omega, ![0, 1], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl,
      rfl, fun i => by fin_cases i; left; exact hBno⟩
  · obtain ⟨hJsimp, hJstart, _, hJtrace, θ, φ, ψ, hθ, hφsm, hφc, hφ0, hφθ, hφ1,
      hψsm, hψc, hψ0, hψhalf, hψ1, hψφ, hφψ, hrunL, hrunR⟩ := join_reparam hAsimp hBsimp hjoin hdis
    have hno_ge : ∀ t ∈ Ico θ 1, ¬ ∀ᶠ r in 𝓝 t, (A.join B).run r ∈ s.physicalRay := by
      intro t ht hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (isOpen_Iio.mem_nhds ht.2))
      let t₀ := t + min (δ / 2) ((1 - t) / 2)
      have ht₀_gt : θ < t₀ := lt_of_le_of_lt ht.1 (by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.2 ht.2))])
      have ht₀_lt : t₀ < 1 := by linarith [min_le_right (δ / 2) ((1 - t) / 2), sub_pos.2 ht.2]
      have h2φ : 2 * φ t₀ - 1 ∈ Ioo (0 : ℝ) 1 := by
        have h1 : 1 / 2 < φ t₀ := hφθ ▸ hφsm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans ht₀_gt.le, ht₀_lt.le⟩ ht₀_gt
        have h2 : φ t₀ < 1 := hφ1 ▸ hφsm ⟨hθ.1.le.trans ht₀_gt.le, ht₀_lt.le⟩ unitInterval.one_mem ht₀_lt
        exact ⟨by linarith, by linarith⟩
      have hψ_at : ContinuousAt (fun x : ℝ => ψ ((x + 1) / 2)) (2 * φ t₀ - 1) :=
        (hψc.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith [h2φ.1], by linarith [h2φ.2]⟩)
          Ioo_subset_Icc_self)).comp ((continuous_id.add continuous_const).div_const 2).continuousAt
      have ht₀_ball : t₀ ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.2 ht.2))])]
        linarith [min_le_left (δ / 2) ((1 - t) / 2)]
      have hpre := hψ_at.preimage_mem_nhds (by
        have : ψ (((2 * φ t₀ - 1) + 1) / 2) = t₀ := by
          rw [show ((2 * φ t₀ - 1) + 1) / 2 = φ t₀ by ring]; exact hψφ t₀ ⟨hθ.1.le.trans ht₀_gt.le, ht₀_lt.le⟩
        rw [this]; exact (Metric.isOpen_ball.inter (isOpen_Ioo (a := θ) (b := 1))).mem_nhds ⟨ht₀_ball, ht₀_gt, ht₀_lt⟩)
      have hevB : ∀ᶠ x in 𝓝 (2 * φ t₀ - 1), B.run x ∈ s.physicalRay := by
        filter_upwards [hpre, isOpen_Ioo.mem_nhds h2φ] with x ⟨hxB, hxI⟩ hx01
        have h1 := (hball hxB).1
        have hφψx : φ (ψ ((x + 1) / 2)) = (x + 1) / 2 := hφψ _ ⟨by linarith [hx01.1], by linarith [hx01.2]⟩
        rwa [hrunR _ ⟨hxI.1.le, hxI.2.le⟩, hφψx, show 2 * ((x + 1) / 2) - 1 = x by ring] at h1
      exact hBno _ h2φ hevB
    obtain ⟨m, hmN, τ, hτm, hτ0, hτ1, hpieces⟩ := hAc
    let τ' : Fin (m + 2) → ℝ := fun i => if h : i.1 ≤ m then ψ (τ ⟨i.1, by omega⟩ / 2) else 1
    have hτ_mem : ∀ i : Fin (m + 1), τ i / 2 ∈ Icc (0 : ℝ) (1 / 2) := fun i =>
      ⟨by linarith [hτ0 ▸ hτm.monotone (Fin.zero_le i)], by linarith [hτ1 ▸ hτm.monotone (Fin.le_last i)]⟩
    refine ⟨m + 1, by omega, τ', ?_, ?_, ?_, ?_⟩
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
        left; intro t ht hev
        exact hno_ge t ⟨ht.1.le, ht.2⟩ hev

set_option maxHeartbeats 3200000 in
/-- One active step adds at most one piece. -/
theorem pieces_activeStep {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h0 : HField}
    {c : Cursor} (hgeom : CursorGeom k s u h0 c) (hnd : c.done = false) (hrdy : c.w.ready)
    (hreg : let a := sampleStage (k, c.w, c.h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
      Disjoint a.path.trace s.opp.physicalRay ∧
      (a.life = ⊤ → a.path.finish = pole) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) = a.life →
        PassWordOK k s (a.reword c.w t) ∧ sepSiteCount s (a.reword c.w t) < sepSiteCount s c.w ∧
        ¬ (a.reword c.w t).ready ∧
        (∀ i : Fin c.w.left.length, a.toDrive.left c.w i t =
          -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-c.w.xL i) t) ∧
        (∀ j : Fin c.w.right.length, a.toDrive.right c.w j t =
          InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (c.w.xR j) t)))
    {N : ℕ} (hN : Pieces s u c.past N) :
    Pieces s u (c.activeStep k).past (N + 1) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeom.chart_spec hnd
  have hwok := hgeom.word_ok
  have hpc := hgeom.piece
  have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hnd] using hgeom.finish_eq
  set a := sampleStage (k, c.w, c.h)
  obtain ⟨hgen, hW, hW0, hasimp, hadisj, hlife_top, hlife_fin⟩ := hreg
  let d := a.path.map c.chart
  have ha_cl : a.path.trace ⊆ closure half := path_in_closure_half hgen
  let pAct : RawCurve := ⟨fun r : unitInterval => c.chart (a.path.run r),
    hcont.comp_continuous ((N17_2Window.continuous_run a.path).comp continuous_subtype_val)
      fun r => ha_cl ⟨r, r.2, rfl⟩⟩
  have hd_raw : d = Curve.ofRaw pAct := by
    dsimp only [d]; unfold Curve.map; exact N1_2.ofFun_eq_ofRaw (fun _ => rfl)
  have hd_start : d.start = c.chart (pt 0) := by
    rw [hd_raw, N4_3Rep.start_ofRaw]; change c.chart (a.path.start) = _; rw [N4_3Start.path_start hgen]; rfl
  have hd_in_cl : d.trace ⊆ closure half := by
    rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨r, rfl⟩; exact hmaps (ha_cl ⟨r, r.2, rfl⟩)
  -- Classify points of `a.path.trace`: interior `half`, `pt 0` (at `r = 0`), `s.physicalRay`, or `pole` (at `r = 1` when `a.life = ⊤`)!
  have ha_cases : ∀ r ∈ Icc (0 : ℝ) 1,
      a.path.run r = pt 0 ∨ a.path.run r = pole ∨ a.path.run r ∈ half ∨ a.path.run r ∈ s.physicalRay := fun r hr => by
    have hcl := ha_cl ⟨r, hr, rfl⟩
    by_cases hp : a.path.run r = pole
    · exact Or.inr (Or.inl hp)
    · have hv : a.path.run r = pt (value (a.path.run r)) := (N17_2Chart.pt_value hp).symm
      have him : 0 ≤ (value (a.path.run r)).im := by
        by_contra hneg; push_neg at hneg
        have hmem_cl := mem_closure_iff.1 hcl _
          (isOpen_iff_mem_nhds.2 fun z (hz : z ≠ pole ∧ (value z).im < 0) =>
            Filter.inter_mem (isOpen_ne.mem_nhds hz.1) ((Complex.continuous_im.continuousAt.comp
              (N4_5.continuousAt_value hz.1)).preimage_mem_nhds (isOpen_Iio.mem_nhds hz.2)))
          ⟨hp, hneg⟩
        obtain ⟨w, ⟨hwne, hwim⟩, ⟨z, hzH, rfl⟩⟩ := hmem_cl
        simp [value, pt] at hwim; linarith [show (0 : ℝ) < z.im from hzH]
      rcases eq_or_lt_of_le him with him0 | himpos
      · have hre : a.path.run r = realPt (value (a.path.run r)).re := by
          rw [hv]; congr 1; exact Complex.ext rfl (by simp [him0])
        rcases lt_trichotomy (s.sign * (value (a.path.run r)).re) 0 with hneg | hzero | hpos
        · exfalso
          have hopp : (value (a.path.run r)).re ∈ s.opp.ray := by
            show 0 < s.opp.sign * (value (a.path.run r)).re; rw [Side.opp_sign, neg_mul]; linarith
          exact Set.disjoint_left.1 hadisj ⟨r, hr, rfl⟩ ⟨_, hopp, hre.symm⟩
        · left
          have hre0 : (value (a.path.run r)).re = 0 := by
            cases s <;> simp only [Side.sign] at hzero <;> linarith
          rw [hre, hre0]; rfl
        · exact Or.inr (Or.inr (Or.inr ⟨_, hpos, hre.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨_, himpos, hv.symm⟩))
  -- `c.chart` is injective on `a.path.trace`, so `d = a.path.map c.chart` is `Simple`!
  have hpAct_inj : Function.Injective pAct := fun r₁ r₂ heq => by
    apply Subtype.ext
    apply hasimp r₁.2 r₂.2
    have hpt_H : ∀ z ∈ QH, c.chart (pt z) = pt (localCoord c.chart z) ∧ localCoord c.chart z ∈ QH := fun z hz =>
      ⟨(N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm, (hdom ▸ mem_image_of_mem _ hz).1⟩
    have hc_not_H : ∀ z ∈ QH, c.chart (pt z) ∉ s.physicalRay ∧ c.chart (pt z) ≠ pole := fun z hz => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      exact ⟨fun ⟨x, _, hx⟩ => by
        have := OnePoint.coe_injective (hpt.symm.trans hx.symm)
        rw [this] at hmem; simp [QuantumZipper.H] at hmem, hgeom.finite_on_cl hnd z (le_of_lt hz)⟩
    have hc_ray_ne_0 : ∀ x ∈ s.ray, c.chart (realPt x) ≠ c.chart (pt 0) := fun x hxr he =>
      Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩
        (he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have hc_H_ne_0 : ∀ z ∈ QH, c.chart (pt z) ≠ c.chart (pt 0) := fun z hz he => by
      obtain ⟨hpt, hmem⟩ := hpt_H z hz
      have hmem_tr : pt (localCoord c.chart z) ∈ c.past.trace := hpt ▸ he ▸ hfin_c ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      exact (hdom ▸ mem_image_of_mem _ hz).2 (N7_3Base.mem_fillH_of_mem ⟨hmem, hmem_tr⟩)
    dsimp only [pAct, ContinuousMap.coe_mk] at heq
    rcases ha_cases r₁ r₁.2 with h10 | h1p | ⟨z₁, hz₁, h1H⟩ | ⟨x₁, hx₁, h1R⟩ <;>
    rcases ha_cases r₂ r₂.2 with h20 | h2p | ⟨z₂, hz₂, h2H⟩ | ⟨x₂, hx₂, h2R⟩
    · exact h10.trans h20.symm
    · exfalso; rw [h10, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq
    · exfalso; rw [h10, ← h2H] at heq; exact hc_H_ne_0 z₂ hz₂ heq.symm
    · exfalso; rw [h10, ← h2R] at heq; exact hc_ray_ne_0 x₂ hx₂ heq.symm
    · exfalso; rw [h1p, h20, hpole] at heq; exact hgeom.finite_on_cl hnd 0 (by simp) heq.symm
    · exact h1p.trans h2p.symm
    · exfalso; rw [h1p, ← h2H, hpole] at heq; exact (hc_not_H z₂ hz₂).2 heq.symm
    · exfalso; rw [h1p, ← h2R, hpole] at heq; exact hgeom.finite_on_cl hnd (x₂ : ℂ) (by simp) heq.symm
    · exfalso; rw [← h1H, h20] at heq; exact hc_H_ne_0 z₁ hz₁ heq
    · exfalso; rw [← h1H, h2p, hpole] at heq; exact (hc_not_H z₁ hz₁).2 heq
    · rw [← h1H, ← h2H]; congr 1
      rw [← h1H, ← h2H, (hpt_H z₁ hz₁).1, (hpt_H z₂ hz₂).1] at heq
      exact hinj hz₁ hz₂ (OnePoint.coe_injective heq)
    · exfalso; rw [← h1H, ← h2R] at heq; exact (hc_not_H z₁ hz₁).1 (heq ▸ hs_ray x₂ hx₂)
    · exfalso; rw [← h1R, h20] at heq; exact hc_ray_ne_0 x₁ hx₁ heq
    · exfalso; rw [← h1R, h2p, hpole] at heq; exact hgeom.finite_on_cl hnd (x₁ : ℂ) (by simp) heq
    · exfalso; rw [← h1R, ← h2H] at heq; exact (hc_not_H z₂ hz₂).1 (heq.symm ▸ hs_ray x₁ hx₁)
    · rw [← h1R, ← h2R]; congr 1
      have h1' : x₁ = s.sign * (s.sign * x₁) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      have h2' : x₂ = s.sign * (s.sign * x₂) := by rw [← mul_assoc, Side.sign_sq, one_mul]
      by_contra hne
      have hne' : s.sign * x₁ ≠ s.sign * x₂ := fun h => hne (by rw [h1', h2', h])
      rw [← h1R, ← h2R] at heq
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (hs_mono hx₁ hx₂ hlt).ne (by dsimp only; rw [← h1', ← h2', heq])
      · exact (hs_mono hx₂ hx₁ hgt).ne' (by dsimp only; rw [← h1', ← h2', heq])
  have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpAct_inj
  -- `a.path` contains NO nondegenerate real interval (`not_real_interval_of_generated`)!
  have hd_no_real : ∀ t ∈ Ioo (0 : ℝ) 1, ¬ ∀ᶠ r in 𝓝 t, d.run r ∈ s.physicalRay := fun t ht hev => by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.inter_mem hev (isOpen_Ioo.mem_nhds ht))
    have hLd : 0 < Curve.clock pAct 1 := N4_5B.clock_pos hpAct_inj
    let r₁ := t - δ / 2; let r₂ := t + δ / 2
    have hr1 : r₁ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₁ t < δ by rw [Real.dist_eq]; dsimp only [r₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)).2
    have hr2 : r₂ ∈ Ioo (0 : ℝ) 1 := (hball (show dist r₂ t < δ by rw [Real.dist_eq]; dsimp only [r₂]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)).2
    obtain ⟨u₁, hu₁⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₁, hr1.1.le, hr1.2.le⟩
    obtain ⟨u₂, hu₂⟩ := N4_3Rep.Phi_surj pAct hLd ⟨r₂, hr2.1.le, hr2.2.le⟩
    have hu12 : u₁ < u₂ := by
      by_contra hle; push_neg at hle
      have := N4_3Rep.Phi_mono pAct hle; rw [hu₁, hu₂] at this
      exact (not_le.2 (show r₁ < r₂ by dsimp only [r₁, r₂]; linarith)) this
    have hu1_pos : 0 < (u₁ : ℝ) := lt_of_le_of_ne u₁.2.1 fun h0 => by
      rw [show u₁ = 0 from Subtype.ext h0.symm, N4_3Rep.Phi_zero _ hLd] at hu₁
      exact hr1.1.ne' (congrArg Subtype.val hu₁).symm
    have hu2_lt1 : (u₂ : ℝ) < 1 := lt_of_le_of_ne u₂.2.2 fun h1 => by
      rw [show u₂ = 1 from Subtype.ext h1, N4_3Rep.Phi_one _ hLd] at hu₂
      exact hr2.2.ne (congrArg Subtype.val hu₂).symm
    have hnot_half : ∀ r ∈ Icc (u₁ : ℝ) (u₂ : ℝ), a.path.run r ∉ half := fun r hr hhalf => by
      let ur : unitInterval := ⟨r, hu1_pos.le.trans hr.1, hr.2.trans hu2_lt1.le⟩
      have hPhi_r : (N4_3Rep.Phi pAct ur : ℝ) ∈ Icc r₁ r₂ :=
        ⟨(congrArg Subtype.val hu₁).symm.trans_le (show (N4_3Rep.Phi pAct u₁ : ℝ) ≤ (N4_3Rep.Phi pAct ur : ℝ) from N4_3Rep.Phi_mono pAct hr.1),
         (show (N4_3Rep.Phi pAct ur : ℝ) ≤ (N4_3Rep.Phi pAct u₂ : ℝ) from N4_3Rep.Phi_mono pAct hr.2).trans_eq (congrArg Subtype.val hu₂)⟩
      have hmem := (hball (show dist (N4_3Rep.Phi pAct ur : ℝ) t < δ by
        rw [Real.dist_eq, abs_lt]; dsimp only [r₁, r₂] at hPhi_r; constructor <;> linarith [hPhi_r.1, hPhi_r.2])).1
      have hrun_d : d.run (N4_3Rep.Phi pAct ur : ℝ) = c.chart (a.path.run r) := by
        rw [hd_raw, N61_1.run_of_mem (N4_3Rep.Phi pAct ur).2,
          N1_1.rep_ofRaw_Phi hLd ur]; rfl
      obtain ⟨z, hz, hzr⟩ := hhalf
      have hmem_dom : localCoord c.chart z ∈ QH := (hdom ▸ mem_image_of_mem _ hz).1
      have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd z (le_of_lt hz))).symm
      change d.run (N4_3Rep.Phi pAct ur : ℝ) ∈ s.physicalRay at hmem
      rw [hrun_d, ← hzr, hpt] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      have : localCoord c.chart z = (x : ℂ) := OnePoint.coe_injective hx.symm
      rw [this] at hmem_dom; simp [QuantumZipper.H] at hmem_dom
    have hgood := PathMeasurable.good_of_generated hgen
    have hpath_raw : a.path = Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.path_eq_raw hgood
    have hLpos : 0 < Curve.clock (PathMeasurable.raw a) 1 := by
      refine N5_2.clock_pos_of_ne (PathMeasurable.raw a) (a := (0 : unitInterval)) (b := (1 : unitInterval)) fun h01 => (zero_ne_one (α := ℝ)) ?_
      refine hasimp unitInterval.zero_mem unitInterval.one_mem ?_
      have hst : a.path.start = PathMeasurable.raw a 0 := hpath_raw ▸ N4_3Rep.start_ofRaw _
      have hfn : a.path.finish = PathMeasurable.raw a 1 := hpath_raw ▸ N4_3Rep.finish_ofRaw _
      exact hst.trans (h01.trans hfn.symm)
    obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos u₁
    obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hLpos u₂
    have hv12 : v₁ < v₂ := by
      by_contra hle; push_neg at hle
      have hmono := N4_3Rep.Phi_mono (PathMeasurable.raw a) hle
      rw [hv₁, hv₂] at hmono
      exact (not_le.2 hu12) hmono
    have hv2_lt1 : (v₂ : ℝ) < 1 := lt_of_le_of_ne v₂.2.2 fun h1 => by
      have hv2eq : v₂ = 1 := Subtype.ext h1
      rw [hv2eq, N4_3Rep.Phi_one _ hLpos] at hv₂
      exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
    let t₁ : ℝ≥0 := ((v₁ : ℝ) / (1 - (v₁ : ℝ))).toNNReal
    let t₂ : ℝ≥0 := ((v₂ : ℝ) / (1 - (v₂ : ℝ))).toNNReal
    have hv1_lt1 : (v₁ : ℝ) < 1 := lt_trans (show (v₁ : ℝ) < v₂ from hv12) hv2_lt1
    have ht12 : t₁ < t₂ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le),
          Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le),
          div_lt_div_iff₀ (sub_pos.2 hv1_lt1) (sub_pos.2 hv2_lt1)]
      nlinarith [show (v₁ : ℝ) < v₂ from hv12]
    have ht2l : (t₂ : ℝ≥0∞) < a.life := by
      by_contra hge
      have hconst_tail : ∀ v : unitInterval, v₂ ≤ v → PathMeasurable.raw a v = a.endPoint := fun v hv => by
        rw [PathMeasurable.raw_apply, if_pos hgood]
        by_cases hv1' : (v : ℝ) = 1
        · exact (Subtype.ext hv1' : v = 1) ▸ N6_2.fromTime_one a
        · have hvlt : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 hv1'
          have hmono : (v₂ : ℝ) / (1 - (v₂ : ℝ)) ≤ (v : ℝ) / (1 - (v : ℝ)) := by
            rw [div_le_div_iff₀ (sub_pos.2 hv2_lt1) (sub_pos.2 hvlt)]; nlinarith [show (v₂ : ℝ) ≤ v from hv]
          have hle_t : a.life ≤ (((v : ℝ) / (1 - (v : ℝ))).toNNReal : ℝ≥0∞) :=
            (not_lt.1 hge).trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hmono))
          unfold Stage.fromTime; rw [if_pos hvlt, hgen.2.2.1 _ hle_t]
          unfold Stage.endPoint
          by_cases htop' : a.life = ⊤
          · exfalso; rw [htop'] at hle_t; exact ENNReal.coe_ne_top (top_le_iff.1 hle_t)
          · rw [if_neg htop']
      have hck := N1_1.clock_eq_of_const (PathMeasurable.raw a) (show v₂ ≤ 1 from v₂.2.2)
        (fun v hv _ => (hconst_tail v hv).trans (hconst_tail v₂ le_rfl).symm)
      have hPhi1 : N4_3Rep.Phi (PathMeasurable.raw a) v₂ = 1 := Subtype.ext (by
        rw [N4_3Rep.Phi_coe _ hLpos, hck, div_self hLpos.ne']; rfl)
      rw [hPhi1] at hv₂; exact hu2_lt1.ne (congrArg Subtype.val hv₂).symm
    obtain ⟨u', hu', hu'_pos⟩ := not_real_interval_of_generated hgen hW hW0 ht12 ht2l
    let vu : unitInterval := ⟨(u' : ℝ) / (1 + (u' : ℝ)), div_nonneg u'.coe_nonneg (by positivity),
      (div_le_one (by positivity)).2 (by linarith)⟩
    have hvu_eq : ((vu : ℝ) / (1 - (vu : ℝ))).toNNReal = u' := by
      have h1 : 1 - (vu : ℝ) = 1 / (1 + (u' : ℝ)) := by
        dsimp only [vu]; field_simp [show (1 : ℝ) + u' ≠ 0 by positivity]; ring
      rw [h1]; dsimp only [vu]; rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
    have hvu1 : v₁ ≤ vu := by
      show (v₁ : ℝ) ≤ (u' : ℝ) / (1 + (u' : ℝ)); rw [le_div_iff₀ (by positivity)]
      have : (v₁ : ℝ) / (1 - (v₁ : ℝ)) ≤ (u' : ℝ) := by
        rw [← Real.coe_toNNReal _ (div_nonneg v₁.2.1 (sub_pos.2 hv1_lt1).le)]
        exact NNReal.coe_le_coe.2 hu'.1.le
      rw [div_le_iff₀ (sub_pos.2 hv1_lt1)] at this; nlinarith
    have hvu2 : vu ≤ v₂ := by
      show (u' : ℝ) / (1 + (u' : ℝ)) ≤ (v₂ : ℝ); rw [div_le_iff₀ (by positivity)]
      have : (u' : ℝ) ≤ (v₂ : ℝ) / (1 - (v₂ : ℝ)) := by
        rw [← Real.coe_toNNReal _ (div_nonneg v₂.2.1 (sub_pos.2 hv2_lt1).le)]
        exact NNReal.coe_le_coe.2 hu'.2.le
      rw [le_div_iff₀ (sub_pos.2 hv2_lt1)] at this; nlinarith
    have hrun_eq : a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) vu) = pt (a.η u') := by
      rw [hpath_raw, N61_1.run_of_mem (N4_3Rep.Phi (PathMeasurable.raw a) vu).2,
        N1_1.rep_ofRaw_Phi hLpos vu,
        PathMeasurable.raw_apply, if_pos hgood]
      have hvu_lt1 : (vu : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      unfold Stage.fromTime; rw [if_pos hvu_lt1, hvu_eq]
    exact hnot_half _ ⟨(congrArg Subtype.val hv₁).symm.trans_le (show (N4_3Rep.Phi (PathMeasurable.raw a) v₁ : ℝ) ≤ (N4_3Rep.Phi (PathMeasurable.raw a) vu : ℝ) from N4_3Rep.Phi_mono _ hvu1),
      (show (N4_3Rep.Phi (PathMeasurable.raw a) vu : ℝ) ≤ (N4_3Rep.Phi (PathMeasurable.raw a) v₂ : ℝ) from N4_3Rep.Phi_mono _ hvu2).trans_eq (congrArg Subtype.val hv₂)⟩ (hrun_eq.symm ▸ ⟨a.η u', hu'_pos, rfl⟩)
  have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      rw [hd_raw, N4_1.trace_ofRaw] at hz2; obtain ⟨r, rfl⟩ := hz2
      dsimp only [pAct, ContinuousMap.coe_mk] at hz1 ⊢
      rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
      · exact mem_singleton_iff.2 (by rw [hr0, hfin_c])
      · exact (hgeom.pole_not_mem hnd (by rwa [hrp, hpole] at hz1)).elim
      · exfalso
        have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hw))).symm
        have hmem := hdom ▸ mem_image_of_mem (localCoord c.chart) hw
        rw [← hrH, hpt] at hz1
        exact hmem.2 (N7_3Base.mem_fillH_of_mem ⟨hmem.1, hz1⟩)
      · exfalso
        rw [← hrR] at hz1
        exact Set.disjoint_left.1 hs_disj ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩ hz1
    · rintro rfl
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
  have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
    rw [hd_raw, N4_1.trace_ofRaw] at hz1; obtain ⟨r, rfl⟩ := hz1
    dsimp only [pAct, ContinuousMap.coe_mk] at hz2
    rcases ha_cases r r.2 with hr0 | hrp | ⟨w, hw, hrH⟩ | ⟨x, hx, hrR⟩
    · exact Set.disjoint_left.1 hpc.disj_opp
        (by rw [hr0, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
    · obtain ⟨y, _, hy⟩ := hz2
      rw [hrp, hpole] at hy
      exact OnePoint.coe_ne_infty (y : ℂ) hy
    · have hpt := (N17_2Chart.pt_value (hgeom.finite_on_cl hnd w (le_of_lt hw))).symm
      have hmem := (hdom ▸ mem_image_of_mem (localCoord c.chart) hw).1
      obtain ⟨y, _, hy⟩ := hz2
      rw [← hrH, hpt] at hy
      have heq_y : value (c.chart (pt w)) = (y : ℂ) := OnePoint.coe_injective hy.symm
      change value (c.chart (pt w)) ∈ QH at hmem
      rw [heq_y] at hmem; simp [QuantumZipper.H] at hmem
    · have h1 := hs_ray x hx
      rw [← hrR] at hz2
      obtain ⟨a1, ha1, h1'⟩ := h1; obtain ⟨a2, ha2, h2'⟩ := hz2
      have heq := Complex.ofReal_injective (OnePoint.coe_injective (h1'.trans h2'.symm))
      subst heq; have : 0 < s.sign * a1 := ha1; have : 0 < -s.sign * a1 := by simpa [Side.ray, Side.opp_sign] using ha2
      linarith
  unfold Cursor.activeStep
  dsimp only
  split_ifs with htop
  · exact pieces_join_active hpc hN hd_simp (hfin_c.trans hd_start.symm) hdis_tr hd_no_real
  · set t := a.life.toNNReal
    exact pieces_join_active hpc hN hd_simp (hfin_c.trans hd_start.symm) hdis_tr hd_no_real

set_option maxHeartbeats 3200000 in
/-- One connector step adds at most one piece. -/
theorem pieces_connect {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {h0 : HField}
    {c : Cursor} (hgeom : CursorGeom k s u h0 c) (hnd : c.done = false) (hnr : ¬ c.w.ready)
    {N : ℕ} (hN : Pieces s u c.past N) :
    Pieces s u (c.connect k s).past (N + 1) := by
  obtain ⟨y_star, α, hy_star, hcont, hmaps, hdiff, hinj, hdom, hpole, h0_eq,
    hopp_ray, hopp_cum, hs_ray, hs_disj, hs_mono, hs_cum, hside_past, hlift, hα0, hh_eq⟩ :=
    hgeom.chart_spec hnd
  have hwok := hgeom.word_ok
  have hpc := hgeom.piece
  have hfin_c : c.past.finish = c.chart (pt 0) := by simpa [hnd] using hgeom.finish_eq
  -- Since `¬ c.w.ready`, the force weight at `0` on side `s` is `≤ -2`!
  have hcum0_le : c.w.cum s 0 ≤ -2 := by
    by_contra hgt; push_neg at hgt
    have hopp0 : -2 < c.w.cum s.opp 0 := by
      have hmin := hwok.2 0 le_rfl
      -- `avoid k = k/2 - 2 > -2` since `0 < k`!
      have : -2 < avoid k := by unfold avoid; linarith [hk.1]
      linarith [hwok.2 0 le_rfl]
    have hsum0 : ∀ sd : Side, c.w.cum sd 0 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (c.w.atSide sd).length => ((c.w.atSide sd).get i).1 = 0),
          ((c.w.atSide sd).get i).2 := fun sd => by
      unfold Word.cum; rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_nonpos_iff, List.get_eq_getElem]) fun _ _ => rfl
    exact hnr ⟨hwok.1, fun hthr => by
      rcases hthr with hL | hR
      · have hL' : c.w.cum .left 0 ≤ -2 := by rw [hsum0 .left]; exact hL
        cases s
        · exact not_lt.2 hL' hgt
        · exact not_lt.2 hL' hopp0
      · have hR' : c.w.cum .right 0 ≤ -2 := by rw [hsum0 .right]; exact hR
        cases s
        · exact not_lt.2 hR' hopp0
        · exact not_lt.2 hR' hgt⟩
  unfold Cursor.connect
  dsimp only
  split_ifs with hE
  · -- Branch 1: `E = c.w.sites s ∩ s.ray = ∅` → terminal ray `alongRay s`!
    -- On all of `s.ray`, `c.w.cum s |r| = c.w.cum s 0 ≤ -2`, so `u.val |(value (c.chart (realPt r))).re| = c.w.cum s 0 + 2 ≤ 0`!
    have hcum_const : ∀ r ∈ s.ray, c.w.cum s |r| = c.w.cum s 0 := fun r hr => by
      unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : ((c.w.atSide s).get i).1 = 0 := by
        by_contra hne
        have hray : ((c.w.atSide s).get i).1 ∈ s.ray := by
          cases s
          · show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hne]
          · show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) (Ne.symm hne)]
        have hmem : ((c.w.atSide s).get i).1 ∈ c.w.sites s ∩ s.ray :=
          ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩
        rw [hE] at hmem; exact hmem
      rw [List.get_eq_getElem] at h0; simp [h0, abs_nonneg r]
    let d := (alongRay s).map c.chart
    have hraw_cl : ∀ u : unitInterval, N7_3Base.rawAlongRay s u ∈ closure half := fun u => by
      dsimp only [N7_3Base.rawAlongRay, ContinuousMap.coe_mk]
      change (if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) ∈ closure half
      by_cases hu : (u : ℝ) < 1
      · rw [if_pos hu]; exact N4_5J.realPt_mem_closure _
      · rw [if_neg hu]; exact N1_1.pole_mem_closure_half
    let pRay : RawCurve := N17_2Chart.comp c.chart (N7_3Base.rawAlongRay s) hcont hraw_cl
    have hd_raw : d = Curve.ofRaw pRay := by
      dsimp only [d]; rw [N7_3Base.alongRay_eq_ofRaw]
      exact N17_2Chart.map_ofRaw isClosed_closure.isCompact hraw_cl hcont
    have hd_start : d.start = c.chart (pt 0) := by
      rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
    have hd_fin : d.finish = pole := by
      rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
    have hd_in_cl : d.trace ⊆ closure half := by
      rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨u, rfl⟩; exact hmaps (hraw_cl u)
    have h0_ne_pole : c.chart (pt 0) ≠ pole := hgeom.finite_on_cl hnd 0 (by simp)
    have hpRay_open : ∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 →
        pRay u = c.chart (realPt (s.sign * (u : ℝ) / (1 - (u : ℝ)))) ∧ s.sign * (u : ℝ) / (1 - (u : ℝ)) ∈ s.ray :=
      fun u hu0 hu1 => ⟨by change c.chart (if (u : ℝ) < 1 then realPt _ else pole) = _; rw [if_pos hu1], by
        show 0 < s.sign * (s.sign * (u : ℝ) / (1 - (u : ℝ)))
        rw [mul_div_assoc', ← mul_assoc, Side.sign_sq, one_mul]; exact div_pos hu0 (sub_pos.2 hu1)⟩
    have hpRay_inj : Function.Injective pRay := fun u₁ u₂ heq => by
      by_contra hne
      have hlt_case : ∀ {a b : unitInterval}, a < b → pRay a ≠ pRay b := fun {a b} hlt heq' => by
        rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
        · have ha_eq : a = 0 := Subtype.ext ha0.symm; subst ha_eq
          rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
          · have hb_eq : b = 1 := Subtype.ext hb1; subst hb_eq
            have h0 : pRay 0 = c.chart (pt 0) := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            exact h0_ne_pole (h0.symm.trans (heq'.trans h1))
          · have ⟨hb_eq, hb_sr⟩ := hpRay_open b hlt hblt
            have hmem_s : pRay b ∈ c.chart '' (realPt '' s.ray) :=
              ⟨realPt (s.sign * (b : ℝ) / (1 - (b : ℝ))), ⟨_, hb_sr, rfl⟩, hb_eq.symm⟩
            have h0 : pRay 0 = c.past.finish := by
              rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
            exact Set.disjoint_left.1 hs_disj hmem_s (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
        · rcases eq_or_lt_of_le b.2.2 with hb1 | hblt
          · have hb_eq : b = 1 := Subtype.ext hb1; subst hb_eq
            have ⟨ha_eq, ha_sr⟩ := hpRay_open a hapos hlt
            have hray := hs_ray _ ha_sr
            rw [← ha_eq, heq'] at hray
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            rw [h1] at hray
            obtain ⟨x, _, hx⟩ := hray; exact OnePoint.coe_ne_infty (x : ℂ) hx
          · have ⟨ha_eq, _⟩ := hpRay_open a hapos (lt_trans hlt hblt)
            have ⟨hb_eq, _⟩ := hpRay_open b (hapos.trans hlt) hblt
            have hlt_x : (a : ℝ) / (1 - (a : ℝ)) < (b : ℝ) / (1 - (b : ℝ)) := by
              rw [div_lt_div_iff₀ (sub_pos.2 (show (a : ℝ) < 1 from lt_trans hlt hblt)) (sub_pos.2 hblt)]; nlinarith [show (a : ℝ) < b from hlt]
            have hne_re : s.sign * (value (pRay a)).re ≠ s.sign * (value (pRay b)).re := by
              rw [ha_eq, hb_eq, mul_div_assoc, mul_div_assoc]
              exact (hs_mono (div_pos hapos (sub_pos.2 (lt_trans hlt hblt)))
                (div_pos (hapos.trans hlt) (sub_pos.2 hblt)) hlt_x).ne
            exact hne_re (by rw [heq'])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case hlt heq
      · exact hlt_case hgt heq.symm
    have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpRay_inj
    have hd_open_ray : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u : unitInterval, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
        d.run t ∈ s.physicalRay ∧ c.chart (realPt (s.sign * (u : ℝ) / (1 - (u : ℝ)))) = d.run t := fun t ht => by
      have hmem_tr : d.run t ∈ range pRay := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      obtain ⟨u, hu⟩ := hmem_tr
      have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h0 => by
        have hueq : u = 0 := Subtype.ext h0.symm; subst hueq
        have hrun0 : d.run 0 = pRay 0 := by change d.start = pRay 0; rw [hd_start]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt]
        exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hu.symm.trans hrun0.symm))
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h1 => by
        have hueq : u = 1 := Subtype.ext h1; subst hueq
        have hrun1 : d.run 1 = pRay 1 := by change d.finish = pRay 1; rw [hd_fin]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
        exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hu.symm.trans hrun1.symm))
      have ⟨hpeq, hsr⟩ := hpRay_open u hu0 hu1
      exact ⟨u, hu0, hu1, (hu.symm.trans hpeq) ▸ hs_ray _ hsr, hpeq.symm.trans hu⟩
    have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        rw [hd_raw, N4_1.trace_ofRaw] at hz2
        obtain ⟨u, rfl⟩ := hz2
        rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
        · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
          exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, realPt])
        · rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
          · have hueq : u = 1 := Subtype.ext hu1; subst hueq
            have h1 : pRay 1 = pole := by simp [pRay, N17_2Chart.comp, N7_3Base.rawAlongRay, hpole]
            exact (hgeom.pole_not_mem hnd (h1 ▸ hz1)).elim
          · have ⟨hr, hsr⟩ := hpRay_open u hu0 hu1
            have hmem_s : pRay u ∈ c.chart '' (realPt '' s.ray) :=
              ⟨realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))), ⟨_, hsr, rfl⟩, hr.symm⟩
            exact (Set.disjoint_left.1 hs_disj hmem_s hz1).elim
      · rintro rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
    have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
      obtain ⟨v, hv0, hv1, hray, hr⟩ := hd_open_ray t ht
      have htpos : 0 < (v : ℝ) / (1 - (v : ℝ)) := div_pos hv0 (sub_pos.2 hv1)
      have hsr : s.sign * ((v : ℝ) / (1 - (v : ℝ))) ∈ s.ray := by
        show 0 < s.sign * (s.sign * ((v : ℝ) / (1 - (v : ℝ)))); rw [← mul_assoc, Side.sign_sq, one_mul]; exact htpos
      rw [← hr, mul_div_assoc]
      refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum htpos.le (lt_add_one _)
        (by obtain ⟨y, _, hy⟩ := hray; rw [← mul_div_assoc, hr, ← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray
          have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) / (1 - (v : ℝ))))))).re = y := by
            rw [← mul_div_assoc, hr, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have hrpos : 0 < r := htpos.trans hr.1
          have hsr' : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hrpos
          have := hcum_const (s.sign * r) hsr'
          rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hrpos] at this
          linarith)
    have hB0_le : d.run 0 ∈ s.physicalRay → u.val |(value (d.run 0)).re| ≤ 0 := fun hray0 => by
      have h0eq : d.run 0 = c.chart (realPt (s.sign * 0)) := by change d.start = _; simp [hd_start, realPt]
      rw [h0eq]
      have heq := wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl zero_lt_one
        (by rw [← h0eq]; obtain ⟨y, _, hy⟩ := hray0; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray0
          have hv : (value (c.chart (realPt (s.sign * 0)))).re = y := by rw [← h0eq, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have hsr' : s.sign * r ∈ s.ray := by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hr.1
          have hc := hcum_const (s.sign * r) hsr'
          rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos hr.1] at hc
          change c.w.cum s r = c.w.cum s 0 + 2 - 2; linarith)
      linarith
    have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
      obtain ⟨t, ht, rfl⟩ := hz1
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Set.disjoint_left.1 hpc.disj_opp (by change d.start ∈ _; rw [hd_start, ← hfin_c]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · obtain ⟨x, _, hx⟩ := hz2; exact OnePoint.coe_ne_infty (x : ℂ) (hx.trans (show d.run 1 = pole from hd_fin))
        · obtain ⟨_, _, _, h1, _⟩ := hd_open_ray t ⟨ht0, ht1⟩
          obtain ⟨a, ha, hae⟩ := h1
          obtain ⟨b, hb, hbe⟩ := hz2
          have hEq : a = b := Complex.ofReal_injective (OnePoint.coe_injective (hae.trans hbe.symm))
          subst hEq; have : 0 < s.sign * a := ha; have : 0 < -s.sign * a := by simpa [Side.ray, Side.opp_sign] using hb
          linarith
    exact pieces_join_connector hpc hN hd_simp (hfin_c.trans hd_start.symm) hdis_tr
      (by linarith) (fun t ht => ⟨(hd_open_ray t ht).choose_spec.2.2.1, hval_const t ht⟩)
  · -- Branch 2: `E = c.w.sites s ∩ s.ray ≠ ∅` → finite connector `linePiece 0 x`!
    have hEne : (c.w.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
    obtain ⟨hwok', _⟩ := connect_ok hk hwok hnr hEne
    set x := s.sign * sInf (abs '' (c.w.sites s ∩ s.ray))
    have hx_ray : x ∈ s.ray := by
      have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite :=
        ((N7_3Base.finite_sites s c.w).inter_of_left _).image _
      have hmem := hfin.isClosed.csInf_mem (hEne.image _) hfin.bddBelow
      obtain ⟨y, ⟨_, hyr⟩, hy_eq⟩ := hmem
      have hpos : 0 < sInf (abs '' (c.w.sites s ∩ s.ray)) := by
        rw [← hy_eq]; exact abs_pos.2 fun h0 => by rw [h0] at hyr; simp [Side.ray] at hyr
      show 0 < s.sign * (s.sign * sInf (abs '' (c.w.sites s ∩ s.ray)))
      rw [← mul_assoc, Side.sign_sq, one_mul]; exact hpos
    -- `c.chart ∘ translate x` shifts `y_*` to `y_* - x ∈ s.opp.ray`, `α` to `z ↦ α (z + x)`,
    -- and appends the monotone connector piece `(linePiece 0 x).map c.chart ⊆ s.physicalRay`!
    let d := (linePiece 0 x).map c.chart
    let pLine : RawCurve := N17_2Chart.comp c.chart (N42_1RecordOperations.rawLine x) hcont (fun _ => N4_5J.realPt_mem_closure _)
    have hd_raw : d = Curve.ofRaw pLine := by
      dsimp only [d]; rw [← N42_1RecordOperations.linePiece_eq x]
      exact N17_2Chart.map_ofRaw isClosed_closure.isCompact (fun _ => N4_5J.realPt_mem_closure _) hcont
    have hd_start : d.start = c.chart (pt 0) := by
      rw [hd_raw, N4_3Rep.start_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
    have hd_fin : d.finish = c.chart (realPt x) := by
      rw [hd_raw, N4_3Rep.finish_ofRaw]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
    have hy'_opp : y_star - x ∈ s.opp.ray := by
      show 0 < s.opp.sign * (y_star - x)
      rw [mul_sub, Side.opp_sign, neg_mul]
      have hxpos : 0 < s.sign * x := hx_ray
      rcases hy_star.1 with rfl | hyo
      · simp; linarith
      · have hypos : 0 < -(s.sign * y_star) := by
          have : 0 < s.opp.sign * y_star := hyo
          rwa [Side.opp_sign, neg_mul] at this
        linarith
    -- Assemble `CursorGeom` for the translated cursor!
    have hx_abs_pos : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx_ray; simp [Side.ray] at hx_ray
    have hx_sign : s.sign * |x| = x := by
      cases s
      · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx_ray; linarith
        rw [abs_of_neg hxn]; simp [Side.sign]
      · have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx_ray
        rw [abs_of_pos hxp]; simp [Side.sign]
    have hd_in_cl : d.trace ⊆ closure half := by
      rw [hd_raw, N4_1.trace_ofRaw]; rintro _ ⟨u, rfl⟩; exact hmaps (N4_5J.realPt_mem_closure _)
    have hpLine_inj : Function.Injective pLine := fun u₁ u₂ heq => by
      by_contra hne
      have hlt_case : ∀ {a b : unitInterval}, a < b → pLine a ≠ pLine b := fun {a b} hlt heq' => by
        rcases eq_or_lt_of_le a.2.1 with ha0 | hapos
        · have ha_eq : a = 0 := Subtype.ext ha0.symm; subst ha_eq
          have hmem_s : pLine b ∈ c.chart '' (realPt '' s.ray) :=
            ⟨realPt ((b : ℝ) * x), ⟨(b : ℝ) * x, by show 0 < s.sign * ((b : ℝ) * x); rw [mul_left_comm]; exact mul_pos hlt hx_ray, rfl⟩, rfl⟩
          have h0 : pLine 0 = c.past.finish := by
            rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
          exact Set.disjoint_left.1 hs_disj hmem_s (heq' ▸ h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
        · have hne_re : s.sign * (value (pLine a)).re ≠ s.sign * (value (pLine b)).re := by
            dsimp only [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, ContinuousMap.coe_mk]
            have h1' : (a : ℝ) * x = s.sign * ((a : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
            have h2' : (b : ℝ) * x = s.sign * ((b : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
            change s.sign * (value (c.chart (realPt ((a : ℝ) * x)))).re ≠ s.sign * (value (c.chart (realPt ((b : ℝ) * x)))).re
            rw [h1', h2']
            exact (hs_mono (mul_pos hapos hx_abs_pos) (mul_pos (hapos.trans hlt) hx_abs_pos)
              (mul_lt_mul_of_pos_right (show (a : ℝ) < b from hlt) hx_abs_pos)).ne
          exact hne_re (by rw [heq'])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_case hlt heq
      · exact hlt_case hgt heq.symm
    have hd_simp : d.Simple := hd_raw ▸ N4_5B.simple_ofRaw hpLine_inj
    have hd_open : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u : unitInterval, 0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧
        d.run t = c.chart (realPt ((u : ℝ) * x)) ∧ (u : ℝ) * x ∈ s.ray := fun t ht => by
      have hmem_tr : d.run t ∈ range pLine := by rw [← N4_1.trace_ofRaw, ← hd_raw]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      obtain ⟨u, hu⟩ := hmem_tr
      have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h0 => by
        have hueq : u = 0 := Subtype.ext h0.symm; subst hueq
        have hrun0 : d.run 0 = pLine 0 := by change d.start = pLine 0; rw [hd_start]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact ht.1.ne' (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.zero_mem (hu.symm.trans hrun0.symm))
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h1 => by
        have hueq : u = 1 := Subtype.ext h1; subst hueq
        have hrun1 : d.run 1 = pLine 1 := by change d.finish = pLine 1; rw [hd_fin]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact ht.2.ne (hd_simp ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem (hu.symm.trans hrun1.symm))
      exact ⟨u, hu0, hu1, hu.symm, by show 0 < s.sign * ((u : ℝ) * x); rw [mul_left_comm]; exact mul_pos hu0 hx_ray⟩
    have hdis_tr : c.past.trace ∩ d.trace = {c.past.finish} := by
      ext z; constructor
      · rintro ⟨hz1, hz2⟩
        rw [hd_raw, N4_1.trace_ofRaw] at hz2
        obtain ⟨u, rfl⟩ := hz2
        rcases eq_or_lt_of_le u.2.1 with hu0 | hu0
        · have hueq : u = 0 := Subtype.ext hu0.symm; subst hueq
          exact mem_singleton_iff.2 (by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt])
        · have hmem_s : pLine u ∈ c.chart '' (realPt '' s.ray) :=
            ⟨realPt ((u : ℝ) * x), ⟨(u : ℝ) * x, by show 0 < s.sign * ((u : ℝ) * x); rw [mul_left_comm]; exact mul_pos hu0 hx_ray, rfl⟩, rfl⟩
          exact (Set.disjoint_left.1 hs_disj hmem_s hz1).elim
      · rintro rfl
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hd_start.trans hfin_c.symm⟩⟩
    have hcum_below : ∀ r ∈ Ioo (0 : ℝ) |x|, c.w.cum s r = c.w.cum s 0 := fun r hr => by
      unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp0 : ((c.w.atSide s).get i).1 = 0
      · rw [List.get_eq_getElem] at hp0; simp [hp0, hr.1.le]
      · have hray : ((c.w.atSide s).get i).1 ∈ s.ray := by
          cases s
          · show 0 < (-1 : ℝ) * c.w.xL i; linarith [lt_of_le_of_ne (hwok.1.2.1 i) hp0]
          · show 0 < (1 : ℝ) * c.w.xR i; linarith [lt_of_le_of_ne (hwok.1.2.2.2 i) (Ne.symm hp0)]
        have hgt : 0 < |((c.w.atSide s).get i).1| := abs_pos.2 hp0
        have hmem : |((c.w.atSide s).get i).1| ∈ abs '' (c.w.sites s ∩ s.ray) :=
          ⟨((c.w.atSide s).get i).1, ⟨⟨((c.w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩, rfl⟩
        have hle_x : |x| ≤ |((c.w.atSide s).get i).1| := by
          have hfin : (abs '' (c.w.sites s ∩ s.ray)).Finite := ((N7_3Base.finite_sites _ _).inter_of_left _).image _
          have hx_abs : |x| = sInf (abs '' (c.w.sites s ∩ s.ray)) := by
            simp only [x, abs_mul, Side.abs_sign, one_mul]
            exact abs_of_nonneg (Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ abs_nonneg _)
          rw [hx_abs]; exact csInf_le hfin.bddBelow hmem
        have hnot1 : ¬ |((c.w.atSide s).get i).1| ≤ r := not_le.2 (hr.2.trans_le hle_x)
        have hnot2 : ¬ |((c.w.atSide s).get i).1| ≤ 0 := not_le.2 hgt
        rw [List.get_eq_getElem] at hnot1 hnot2
        simp [hnot1, hnot2]
    have hval_const : ∀ t ∈ Ioo (0 : ℝ) 1, u.val |(value (d.run t)).re| = c.w.cum s 0 + 2 := fun t ht => by
      obtain ⟨v, hv0, hv1, hveq, hvsr⟩ := hd_open t ht
      have htx : (v : ℝ) * x = s.sign * ((v : ℝ) * |x|) := by (conv_lhs => rw [← hx_sign]); ring
      rw [hveq, htx]
      have hray := hs_ray (s.sign * ((v : ℝ) * |x|)) (by rw [← htx]; exact hvsr)
      refine wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum (mul_pos hv0 hx_abs_pos).le
        (mul_lt_of_lt_one_left hx_abs_pos hv1)
        (by obtain ⟨y, _, hy⟩ := hray; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray
          have hv : (value (c.chart (realPt (s.sign * ((v : ℝ) * |x|))))).re = y := by rw [← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by
          have := hcum_below r ⟨(mul_pos hv0 hx_abs_pos).trans hr.1, hr.2⟩; linarith)
    have hB0_le : d.run 0 ∈ s.physicalRay → u.val |(value (d.run 0)).re| ≤ 0 := fun hray0 => by
      have h0eq : d.run 0 = c.chart (realPt (s.sign * 0)) := by change d.start = _; simp [hd_start, realPt]
      rw [h0eq]
      have heq := wall_val_eq_along_ray hcont hs_ray hs_mono hs_cum le_rfl hx_abs_pos
        (by rw [← h0eq]; obtain ⟨y, _, hy⟩ := hray0; rw [← hy]; exact OnePoint.coe_ne_infty (y : ℂ))
        (by
          obtain ⟨y, hyr, hy⟩ := hray0
          have hv : (value (c.chart (realPt (s.sign * 0)))).re = y := by rw [← h0eq, ← hy]; simp [realPt, value, pt]
          rw [hv]; cases s
          · have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hyr; linarith
            rw [abs_of_neg hyn]; simp [Side.sign]
          · have hyp : 0 < y := by simpa [Side.ray, Side.sign] using hyr
            rw [abs_of_pos hyp]; simp [Side.sign])
        (fun r hr => by have h1 := hcum_below r hr; change c.w.cum s r = c.w.cum s 0 + 2 - 2; linarith)
      linarith
    have hd_disj_opp : Disjoint d.trace s.opp.physicalRay := Set.disjoint_left.2 fun z hz1 hz2 => by
      rw [hd_raw, N4_1.trace_ofRaw] at hz1
      obtain ⟨v, rfl⟩ := hz1
      rcases eq_or_lt_of_le v.2.1 with hv0 | hv0
      · have hveq : v = 0 := Subtype.ext hv0.symm; subst hveq
        have h0 : pLine 0 = c.past.finish := by rw [hfin_c]; simp [pLine, N17_2Chart.comp, N42_1RecordOperations.rawLine, realPt]
        exact Set.disjoint_left.1 hpc.disj_opp (h0 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hz2
      · have hsr : (v : ℝ) * x ∈ s.ray := by show 0 < s.sign * ((v : ℝ) * x); rw [mul_left_comm]; exact mul_pos hv0 hx_ray
        obtain ⟨a, ha, hae⟩ := hs_ray _ hsr
        obtain ⟨b, hb, hbe⟩ := hz2
        have hEq : a = b := Complex.ofReal_injective (OnePoint.coe_injective (hae.trans hbe.symm))
        subst hEq; have : 0 < s.sign * a := ha; have : 0 < -s.sign * a := by simpa [Side.ray, Side.opp_sign] using hb
        linarith
    exact pieces_join_connector hpc hN hd_simp (hfin_c.trans hd_start.symm) hdis_tr
      (show c.w.cum s 0 + 2 ≤ 0 by linarith)
        (fun t ht => by obtain ⟨_, _, _, hveq, hvsr⟩ := hd_open t ht; exact ⟨hveq ▸ hs_ray _ hvsr, hval_const t ht⟩)

end IGBlueprint.Lib.N7_3PieceCount
