import IGBlueprint.Lib.N72_8FinTsnDefs
import IGBlueprint.Lib.N72_8FinRidMee

/-!
# Node 72.8, `Tsn.LocalGo`: one more step, on the clocks of the strands

`Go`: from the capacity times `s₁`, `s₂` on the two strands run for a while along each other through `Φ`. `glue`: then the relation `Fol` of the paths goes on.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (tr)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol)
open IGBlueprint.Lib.N72_8Fin.Rid (tr_cont tr_inj)

/-- Beyond `s₁` and `s₂` the two strands run for a while along each other. -/
def Go (Φ : ℂ → ℂ) (W : Set ℂ) (X Y : Stage) (s₁ s₂ : ℝ) : Prop :=
  ∃ b > 0, ∃ q q' : ℝ → ℝ, ContinuousOn q (Icc 0 b) ∧ StrictMonoOn q (Icc 0 b) ∧ q 0 = s₁ ∧ ContinuousOn q' (Icc 0 b) ∧ StrictMonoOn q' (Icc 0 b) ∧ q' 0 = s₂ ∧
    ∀ u ∈ Icc 0 b, tr X (q u) ∈ W ∧ tr Y (q' u) = Φ (tr X (q u))

/-- The clock of a path on an injective path, from a common start. -/
theorem clock_left {E : Type} [TopologicalSpace E] [T2Space E] {r γ : ℝ → E} {a b T T' : ℝ} (hab : a ≤ b) (hr : ContinuousOn r (Icc T T')) (hi : InjOn r (Icc T T'))
    (hγ : ContinuousOn γ (Icc a b)) (hγi : InjOn γ (Icc a b)) (hm : ∀ s ∈ Icc a b, γ s ∈ r '' Icc T T') (h1 : r T = γ a) :
    ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc a b) ∧ StrictMonoOn κ (Icc a b) ∧ κ a = T ∧ ∀ s ∈ Icc a b, κ s ∈ Icc T T' ∧ r (κ s) = γ s := by
  have hTT : T ≤ T' := by obtain ⟨t, ht, -⟩ := hm a ⟨le_rfl, hab⟩; exact ht.1.trans ht.2
  set κ : ℝ → ℝ := fun s => Function.invFunOn r (Icc T T') (γ s) with hκ
  have k1 : ∀ s ∈ Icc a b, κ s ∈ Icc T T' ∧ r (κ s) = γ s := fun s hs => ⟨Function.invFunOn_mem (hm s hs), Function.invFunOn_eq (hm s hs)⟩
  have k2 : ContinuousOn κ (Icc a b) := (N66_1Fin.cont_inv isCompact_Icc hr hi).comp hγ hm
  have k3 : κ a = T := hi (k1 a ⟨le_rfl, hab⟩).1 ⟨le_rfl, hTT⟩ ((k1 a ⟨le_rfl, hab⟩).2.trans h1.symm)
  have k4 : InjOn κ (Icc a b) := fun s hs s' hs' e => hγi hs hs' (by rw [← (k1 s hs).2, ← (k1 s' hs').2, e])
  refine ⟨κ, k2, ?_, k3, k1⟩
  rcases hab.eq_or_lt with rfl | hlt
  · intro s hs s' hs' hss
    exact absurd (hs'.2.trans hs.1) (not_le.2 hss)
  rcases k2.strictMonoOn_of_injOn_Icc' hab k4 with h2 | h2
  · exact h2
  · have := h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hlt
    rw [k3] at this
    exact absurd (k1 b ⟨hab, le_rfl⟩).1.1 (not_le.2 this)

variable {w v : Word} {X Y : Stage} {Φ : ℂ → ℂ} {W : Set ℂ} {s₁ s₂ : ℝ}

/-- The piece can be taken before given later times. -/
theorem Go.short (h : Go Φ W X Y s₁ s₂) {T₁ T₂ : ℝ} (h1 : s₁ < T₁) (h2 : s₂ < T₂) :
    ∃ b > 0, ∃ q q' : ℝ → ℝ, ContinuousOn q (Icc 0 b) ∧ StrictMonoOn q (Icc 0 b) ∧ q 0 = s₁ ∧ ContinuousOn q' (Icc 0 b) ∧ StrictMonoOn q' (Icc 0 b) ∧ q' 0 = s₂ ∧
      (∀ u ∈ Icc 0 b, tr X (q u) ∈ W ∧ tr Y (q' u) = Φ (tr X (q u))) ∧ q b < T₁ ∧ q' b < T₂ := by
  obtain ⟨b, hb, q, q', c1, m1, z1, c2, m2, z2, hr⟩ := h
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have e1 : ∀ᶠ u in 𝓝[Icc 0 b] (0 : ℝ), q u < T₁ := (c1 0 h0).eventually (gt_mem_nhds (by rw [z1]; exact h1))
  have e2 : ∀ᶠ u in 𝓝[Icc 0 b] (0 : ℝ), q' u < T₂ := (c2 0 h0).eventually (gt_mem_nhds (by rw [z2]; exact h2))
  obtain ⟨d, hd, e3⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and e2)
  have hc0 : 0 < min b (d / 2) := lt_min hb (by positivity)
  have hsub : Icc 0 (min b (d / 2)) ⊆ Icc 0 b := Icc_subset_Icc le_rfl (min_le_left _ _)
  obtain ⟨f1, f2⟩ := e3 ⟨by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hc0]; linarith [min_le_right b (d / 2)], hsub ⟨hc0.le, le_rfl⟩⟩
  exact ⟨_, hc0, q, q', c1.mono hsub, m1.mono hsub, z1, c2.mono hsub, m2.mono hsub, z2, fun u hu => hr u (hsub hu), f1, f2⟩

theorem exists_above {T : ℝ≥0} {L : ℝ≥0∞} (h : (T : ℝ≥0∞) < L) : ∃ T' : ℝ≥0, T < T' ∧ (T' : ℝ≥0∞) < L := by
  obtain ⟨x, h1, h2⟩ := exists_between h
  lift x to ℝ≥0 using (h2.trans_le le_top).ne
  exact ⟨x, ENNReal.coe_lt_coe.1 h1, h2⟩

/-- **The relation of the paths goes on.** -/
theorem glue (hX : Reg w X) (hY : Reg v Y) (hΦ : ContinuousOn Φ W) (hi : InjOn Φ W) {τ τ' : ℝ → ℝ≥0}
    (A : N27_4Fin.Rides (boundaryPassage 0 0 X.path) X.η X.life τ) (A' : N27_4Fin.Rides (boundaryPassage 0 0 Y.path) Y.η Y.life τ')
    (hr : ∀ r ∈ Ico (0 : ℝ) 1, X.path.run r = pt (X.η (τ r))) (hr' : ∀ r ∈ Ico (0 : ℝ) 1, Y.path.run r = pt (Y.η (τ' r)))
    {o₁ o : ℝ} (ho : o ∈ Ioo (0 : ℝ) 1) (ho₁ : o₁ ∈ Ioo (0 : ℝ) o) {σ : ℝ → ℝ} (hF : Fol Φ W X Y σ (Icc o₁ o)) (hG : Go Φ W X Y (τ o) (τ' (σ o))) :
    ∃ o₂ ∈ Ioo o 1, ∃ σ', EqOn σ' σ (Icc o₁ o) ∧ Fol Φ W X Y σ' (Icc o₁ o₂) := by
  obtain ⟨f1, f2, f3, f4⟩ := hF
  have mo : o ∈ Icc o₁ o := ⟨ho₁.2.le, le_rfl⟩
  have moI : o ∈ Ico (0 : ℝ) 1 := ⟨ho.1.le, ho.2⟩
  obtain ⟨T₁, a1, a2⟩ := exists_above (A.lt o moI)
  obtain ⟨T₂, b1, b2⟩ := exists_above (A'.lt _ (f3 mo))
  obtain ⟨b, hb, q, q', c1, m1, z1, c2, m2, z2, hrun, e1, e2⟩ := hG.short (T₁ := T₁) (T₂ := T₂) (by exact_mod_cast a1) (by exact_mod_cast b1)
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hbb : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
  have q0 : (0 : ℝ) < q b := (τ o).coe_nonneg.trans_lt (z1 ▸ m1 h0 hbb hb)
  have q0' : (0 : ℝ) < q' b := (τ' (σ o)).coe_nonneg.trans_lt (z2 ▸ m2 h0 hbb hb)
  -- the last times on the paths
  obtain ⟨o₂, ho₂, eo₂⟩ := A.surj (q b).toNNReal ((ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe q0.le).2 e1)).trans a2)
  obtain ⟨M, hM, eM⟩ := A'.surj (q' b).toNNReal ((ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe q0'.le).2 e2)).trans b2)
  have eo₂' : ((τ o₂ : ℝ≥0) : ℝ) = q b := by rw [eo₂, Real.coe_toNNReal _ q0.le]
  have eM' : ((τ' M : ℝ≥0) : ℝ) = q' b := by rw [eM, Real.coe_toNNReal _ q0'.le]
  have hoo : o < o₂ := (A.mono.lt_iff_lt moI ho₂).1 (by
    rw [← NNReal.coe_lt_coe, eo₂', ← z1]; exact m1 h0 hbb hb)
  have hI : Icc o o₂ ⊆ Ico (0 : ℝ) 1 := fun p hp => ⟨ho.1.le.trans hp.1, hp.2.trans_lt ho₂.2⟩
  have hJ : Icc (σ o) M ⊆ Ico (0 : ℝ) 1 := fun p hp => ⟨(f3 mo).1.trans hp.1, hp.2.trans_lt hM.2⟩
  have trX : ∀ s : ℝ≥0, tr X s = X.η s := fun s => by show X.η _ = _; rw [Real.toNNReal_coe]
  have trY : ∀ s : ℝ≥0, tr Y s = Y.η s := fun s => by show Y.η _ = _; rw [Real.toNNReal_coe]
  -- the points
  have key : ∀ p ∈ Icc o o₂, X.η (τ p) ∈ W ∧ ∃ p' ∈ Icc (σ o) M, Y.η (τ' p') = Φ (X.η (τ p)) := fun p hp => by
    have h1 : ((τ p : ℝ≥0) : ℝ) ∈ Icc (q 0) (q b) := by
      rw [z1, ← eo₂']
      exact ⟨NNReal.coe_le_coe.2 (A.mono.monotoneOn moI (hI hp) hp.1), NNReal.coe_le_coe.2 (A.mono.monotoneOn (hI hp) ho₂ hp.2)⟩
    obtain ⟨u, hu, h2⟩ := intermediate_value_Icc hb.le c1 h1
    obtain ⟨h3, h4⟩ := hrun u hu
    rw [h2, trX] at h3 h4
    have h5 : q' u ∈ Icc (q' 0) (q' b) := ⟨m2.monotoneOn h0 hu hu.1, m2.monotoneOn hu hbb hu.2⟩
    have h6 : 0 ≤ q' u := (by rw [z2]; exact (τ' (σ o)).coe_nonneg : 0 ≤ q' 0).trans h5.1
    obtain ⟨p', hp', h7⟩ := A'.surj (q' u).toNNReal ((ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe h6).2 (h5.2.trans_lt e2))).trans b2)
    refine ⟨h3, p', ⟨?_, ?_⟩, by rw [h7]; exact h4⟩
    · rw [← A'.mono.le_iff_le (f3 mo) hp', ← NNReal.coe_le_coe, h7, Real.coe_toNNReal _ h6, ← z2]; exact h5.1
    · rw [← A'.mono.le_iff_le hp' hM, ← NNReal.coe_le_coe, h7, Real.coe_toNNReal _ h6, eM']; exact h5.2
  have iX : InjOn (fun p => X.η (τ p)) (Icc o o₂) := fun p hp p' hp' e => A.mono.injOn (hI hp) (hI hp') (A.inj (A.lt p (hI hp)) (A.lt p' (hI hp')) e)
  obtain ⟨κ, k1, k2, k3, k4⟩ := clock_left (r := fun p => Y.η (τ' p)) (γ := fun p => Φ (X.η (τ p))) hoo.le (hY.cont.comp_continuousOn (A'.cont.mono hJ))
    (fun p hp p' hp' e => A'.mono.injOn (hJ hp) (hJ hp') (A'.inj (A'.lt p (hJ hp)) (A'.lt p' (hJ hp')) e))
    (hΦ.comp (hX.cont.comp_continuousOn (A.cont.mono hI)) fun p hp => (key p hp).1)
    (fun p hp p' hp' e => iX hp hp' (hi (key p hp).1 (key p' hp').1 e)) (fun p hp => (key p hp).2) (by
      obtain ⟨z, hz, g1, g2⟩ := f4 o mo
      rw [hr o moI] at g1
      rw [hr' _ (f3 mo)] at g2
      exact (OnePoint.coe_injective g2).trans (congrArg Φ (OnePoint.coe_injective g1)).symm)
  set σ' : ℝ → ℝ := fun p => if p ≤ o then σ p else κ p with hσ'
  have s1 : EqOn σ' σ (Icc o₁ o) := fun p hp => ite_eq_left hp.2
  have s2 : EqOn σ' κ (Icc o o₂) := fun p hp => by
    rcases hp.1.eq_or_lt with h1 | h1
    · rw [← h1, k3]; exact ite_eq_left le_rfl
    · exact ite_eq_right (not_le.2 h1)
  have hU : Icc o₁ o₂ = Icc o₁ o ∪ Icc o o₂ := (Icc_union_Icc_eq_Icc ho₁.2.le hoo.le).symm
  refine ⟨o₂, ⟨hoo, ho₂.2⟩, σ', s1, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    exact (f1.congr s1).union_of_isClosed (k1.congr s2) isClosed_Icc isClosed_Icc
  · rw [hU]
    exact (f2.congr s1.symm).union (k2.congr s2.symm) (isGreatest_Icc ho₁.2.le) (isLeast_Icc hoo.le)
  · rw [hU]
    rintro p (hp | hp)
    · rw [s1 hp]; exact f3 hp
    · rw [s2 hp]; exact hJ (k4 p hp).1
  · rw [hU]
    rintro p (hp | hp)
    · rw [s1 hp]; exact f4 p hp
    · rw [s2 hp]
      refine ⟨_, (key p hp).1, hr p (hI hp), ?_⟩
      rw [hr' _ (hJ (k4 p hp).1)]
      exact congrArg pt (k4 p hp).2

end IGBlueprint.Lib.N72_8Fin.Tlg
