import IGBlueprint.Lib.N68_4FinStp

/-!
# Node 68.4: the chain of the cuts of one branch

`Brn A u r i J`: at the times in the dense set `J` at which the mark is apart from the driver, the block of `A` in the domain of the branch has a lift.
`Brn.chain`: no winding near the two ends of one block gives the same at each later cut. `Brn.pair`: so a point which the branch to `u` separates while the mark is
apart from the driver, and which is visited before `u`, has no winding with `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N49_2Fin (Aft)

/-- The blocks of the curve `A` along the branch to `u`. -/
structure Brn (A : Curve) (u : ℂ) (r : Radial) (i : ℕ) (J : Set ℝ≥0) : Prop where
  hA : A.trace ⊆ closure half
  sA : unitInterval ⊆ closure (one A)
  hu : u ∈ H
  cW : Continuous r.W
  cV : Continuous (r.V i)
  gen : ∀ t, diskGenerated r.W t
  blk : ∀ T ∈ J, (⟨u, r, i, T⟩ : OneCut).separated → A.singleBlock (⟨u, r, i, T⟩ : OneCut).U ∧ (∃ Q, Lif A ⟨u, r, i, T⟩ Q) ∧ ∃ r', Aft i r r' T
  dns : ∀ a b : ℝ≥0, a < b → ∃ T ∈ J, a < T ∧ T < b ∧ (⟨u, r, i, T⟩ : OneCut).separated

/-- No winding near the ends of the block at the time `T`. -/
def Zat (A : Curve) (u : ℂ) (r : Radial) (i : ℕ) (T : ℝ≥0) : Prop :=
  Zer (crv A) (one A) (gD u r T) (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U)

namespace Brn

variable {A : Curve} {u : ℂ} {r : Radial} {i : ℕ} {J : Set ℝ≥0} (B : Brn A u r i J)
include B

/-- Two close cuts. -/
theorem two {T T' : ℝ≥0} {κ : ℝ} (h1 : T ∈ J) (s1 : (⟨u, r, i, T⟩ : OneCut).separated) (h2 : T' ∈ J) (s2 : (⟨u, r, i, T'⟩ : OneCut).separated) (hT : T ≤ T')
    (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 100) (ht : (T' : ℝ) - T ≤ κ ^ 2) (ho : ∀ s ∈ Icc T T', |r.W s - r.W T| ≤ κ) :
    ∃ (t : ℝ≥0) (r' : Radial) (Q₁ Q₂ : ℝ → ℂ), T + t = T' ∧ Two A u r r' i T t Q₁ Q₂ κ := by
  obtain ⟨b1, ⟨Q₁, L₁⟩, r', a⟩ := B.blk T h1 s1
  obtain ⟨b2, ⟨Q₂, L₂⟩, -⟩ := B.blk T' h2 s2
  obtain ⟨t, rfl⟩ := exists_add_of_le hT
  refine ⟨t, r', Q₁, Q₂, rfl, ⟨B.hA, B.sA, ⟨s1, B.hu, B.cW, B.gen _⟩, ⟨s2, B.hu, B.cW, B.gen _⟩, a, b1, b2, L₁, L₂, κ0, κ1, ?_, fun s hs => ?_⟩⟩
  · push_cast at ht; linarith
  · refine ho _ ⟨le_self_add, add_le_add le_rfl ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]; exact hs.2

/-- **Along the branch.** -/
theorem chain {T₀ T : ℝ≥0} (h0 : T₀ ∈ J) (s0 : (⟨u, r, i, T₀⟩ : OneCut).separated) (hZ : Zat A u r i T₀) (hT : T ∈ J) (sT : (⟨u, r, i, T⟩ : OneCut).separated)
    (hle : T₀ ≤ T) : Zat A u r i T := by
  set κ : ℝ := 1 / 1400 with hκ
  have κ0 : 0 < κ := by norm_num [hκ]
  have uc : ∀ F : ℝ≥0 → ℝ, Continuous F → ∃ δ > 0, ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y < δ → |F x - F y| ≤ κ := fun F hF => by
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (hF.continuousOn (s := Icc 0 T))) κ κ0
    exact ⟨δ, hδ, fun x hx y hy hxy => by have := (h1 x hx y hy hxy).le; rwa [Real.dist_eq] at this⟩
  obtain ⟨δ₁, d1, w1⟩ := uc _ B.cW
  obtain ⟨δ₂, d2, w2⟩ := uc _ B.cV
  set δ := min (min δ₁ δ₂) (κ ^ 2) with hδ
  have dp : 0 < δ := lt_min (lt_min d1 d2) (by positivity)
  have dd : ∀ x y : ℝ≥0, x ≤ y → (y : ℝ) - x < δ → dist y x < δ := fun x y h1 h2 => by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h1))]; exact h2
  have l1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  -- one step
  have one : ∀ S ∈ J, (⟨u, r, i, S⟩ : OneCut).separated → Zat A u r i S → ∀ S' ∈ J, (⟨u, r, i, S'⟩ : OneCut).separated → S ≤ S' → S' ≤ T → (S' : ℝ) - S < δ →
      Zat A u r i S' := fun S hS sS zS S' hS' sS' hSS hST hd => by
    have mS : S ∈ Icc 0 T := ⟨zero_le, hSS.trans hST⟩
    obtain ⟨t, r', Q₁, Q₂, rfl, W⟩ := B.two hS sS hS' sS' hSS κ0 (by norm_num [hκ]) (hd.le.trans (min_le_right _ _)) fun s hs =>
      w1 s ⟨zero_le, hs.2.trans hST⟩ S mS ((dd S s hs.1 (by have := NNReal.coe_le_coe.2 hs.2; linarith)).trans_le l1)
    exact W.step le_rfl (w2 _ ⟨zero_le, hST⟩ S mS ((dd S _ hSS hd).trans_le l2)) zS
  have ind : ∀ n : ℕ, ∀ S ∈ J, (⟨u, r, i, S⟩ : OneCut).separated → T₀ ≤ S → S ≤ T → (S : ℝ) - T₀ ≤ n * (δ / 2) → Zat A u r i S := by
    intro n
    induction n with
    | zero =>
      intro S _ _ h1 _ h3
      have h4 : S = T₀ := le_antisymm (NNReal.coe_le_coe.1 (by simp at h3; linarith)) h1
      rw [h4]; exact hZ
    | succ n ih =>
      intro S hS sS h1 h2 h3
      by_cases h4 : (S : ℝ) - T₀ < δ
      · exact one T₀ h0 s0 hZ S hS sS h1 h2 h4
      · push Not at h4
        have h5 : (0 : ℝ) ≤ S - δ := by have := T₀.2; linarith
        obtain ⟨S', hS', a1, a2, sS'⟩ := B.dns (⟨S - δ, h5⟩ : ℝ≥0) (⟨S - δ / 2, by linarith⟩ : ℝ≥0) (NNReal.coe_lt_coe.1 (by show (S : ℝ) - δ < S - δ / 2; linarith))
        have a1' : (S : ℝ) - δ < S' := NNReal.coe_lt_coe.2 a1
        have a2' : (S' : ℝ) < S - δ / 2 := NNReal.coe_lt_coe.2 a2
        have a3 : S' ≤ S := NNReal.coe_le_coe.1 (by linarith)
        refine one S' hS' sS' (ih S' hS' sS' (NNReal.coe_le_coe.1 (by linarith)) (a3.trans h2) ?_) S hS sS a3 h2 (by linarith)
        push_cast at h3; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((T : ℝ) - T₀) / (δ / 2))
  exact ind n T hT sT hle le_rfl ((div_lt_iff₀ (by linarith)).1 hn).le

/-- **A point which is separated from `u` while the mark is apart from the driver.** -/
theorem pair {T₀ σ : ℝ≥0} (h0 : T₀ ∈ J) (s0 : (⟨u, r, i, T₀⟩ : OneCut).separated) (hZ : Zat A u r i T₀) (hσ : T₀ < σ) (gσ : r.V i σ - r.W σ ∈ Ioo 0 fullTurn)
    {b c : ℝ} (bS : b ∈ one A) (cS : c ∈ one A) (hbc : b < c) (l1 : ∀ t < σ, A.run b ∈ (⟨u, r, i, t⟩ : OneCut).U)
    (l2 : ∀ t ∈ J, σ < t → (⟨u, r, i, t⟩ : OneCut).separated → A.run b ∉ closure (⟨u, r, i, t⟩ : OneCut).U) (hc : ∀ t, A.run c ∈ (⟨u, r, i, t⟩ : OneCut).U) :
    box (qx (crv A)) (-1) b (qx (crv A)) c 2 = 0 := by
  set η := ‖cis (r.V i σ) - cis (r.W σ)‖ with hη
  have η0 : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 (cis_ne' gσ).symm)
  set κ : ℝ := min (1 / 100) (η / 200) with hκ
  have κ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have κ2 : κ ≤ η / 200 := min_le_right _ _
  obtain ⟨δ₁, d1, w1⟩ := Metric.continuousAt_iff.1 (B.cW.continuousAt (x := σ)) (κ / 2) (by positivity)
  obtain ⟨δ₂, d2, w2⟩ := Metric.continuousAt_iff.1 (B.cV.continuousAt (x := σ)) (κ / 2) (by positivity)
  set δ := min (min δ₁ δ₂) (κ ^ 2 / 2) with hδ
  have dp : 0 < δ := lt_min (lt_min d1 d2) (by positivity)
  obtain ⟨T, hT, a1, a2, sT⟩ := B.dns (max T₀ (σ - δ.toNNReal)) σ (max_lt hσ (tsub_lt_self (zero_le.trans_lt hσ) (Real.toNNReal_pos.2 dp)))
  obtain ⟨T', hT', b1, b2, sT'⟩ := B.dns σ (σ + δ.toNNReal) (lt_add_of_pos_right _ (Real.toNNReal_pos.2 dp))
  have a3 : T₀ ≤ T := (le_max_left _ _).trans a1.le
  have a4 : (σ : ℝ) - δ < T := by
    have h1 := NNReal.coe_lt_coe.2 ((le_max_right _ _).trans_lt a1)
    rw [NNReal.coe_sub_def, Real.coe_toNNReal _ dp.le] at h1
    exact (le_max_left _ _).trans_lt h1
  have b3 : (T' : ℝ) < σ + δ := by
    have h1 := NNReal.coe_lt_coe.2 b2
    rwa [NNReal.coe_add, Real.coe_toNNReal _ dp.le] at h1
  have a5 := NNReal.coe_lt_coe.2 a2
  have b4 := NNReal.coe_lt_coe.2 b1
  have nr : ∀ s ∈ Icc T T', dist s σ < δ := fun s hs => by
    have h1 := NNReal.coe_le_coe.2 hs.1
    have h2 := NNReal.coe_le_coe.2 hs.2
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
  have mT : T ∈ Icc T T' := ⟨le_rfl, (a2.trans b1).le⟩
  have wW : ∀ s ∈ Icc T T', |r.W s - r.W σ| < κ / 2 := fun s hs => by
    have := w1 ((nr s hs).trans_le ((min_le_left _ _).trans (min_le_left _ _))); rwa [Real.dist_eq] at this
  have wV := w2 ((nr T mT).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq] at wV
  obtain ⟨t, r', Q₁, Q₂, e, W⟩ := B.two hT sT hT' sT' mT.2 κ0 (min_le_left _ _)
    (by have := min_le_right (min δ₁ δ₂) (κ ^ 2 / 2); linarith) fun s hs => by
      have h1 := abs_lt.1 (wW s hs)
      have h2 := abs_lt.1 (wW T mT)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  subst e
  have cu : ∀ {S : ℝ≥0}, (⟨u, r, i, S⟩ : OneCut).separated → ∀ {x : ℝ}, x ∈ unitInterval → A.run x ∈ (⟨u, r, i, S⟩ : OneCut).U → crv A x ∈ gD u r S '' ball 0 1 :=
    fun {S} hS {x} hx hm => (gD_img B.hu B.cW (B.gen S) (run_cl B.hA hx)).2 hm
  have bI := (one_mem bS).1
  have cI := (one_mem cS).1
  refine W.split ?_ (B.chain h0 s0 hZ hT sT a3) bS cS (cu sT bI (l1 T a2)) (cu sT' cI (hc _)) ?_
  · have k1 := (N20_1T.norm_cis_sub_le (r.V i σ) (r.V i T)).trans_lt (by rw [abs_sub_comm]; exact wV)
    have k2 := (N20_1T.norm_cis_sub_le (r.W T) (r.W σ)).trans_lt (wW T mT)
    have k3 : η ≤ ‖cis (r.V i σ) - cis (r.V i T)‖ + ‖cis (r.V i T) - cis (r.W T)‖ + ‖cis (r.W T) - cis (r.W σ)‖ := by
      rw [hη, show cis (r.V i σ) - cis (r.W σ) = (cis (r.V i σ) - cis (r.V i T)) + (cis (r.V i T) - cis (r.W T)) + (cis (r.W T) - cis (r.W σ)) by ring]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  · obtain ⟨c2, -⟩ := Two.mem_io W.L₂ cI (cu sT' cI (hc _))
    by_contra hn
    push Not at hn
    refine l2 _ hT' b1 sT' ?_
    -- the block is in the closure of the domain
    have hx : b ∈ closure (A.inRegion (⟨u, r, i, T + t⟩ : OneCut).U) := by rw [W.b₂.2.1]; exact ⟨hn, hbc.le.trans c2.2.le⟩
    exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) (image_closure_subset_closure_image (N59_2Fin.continuous_run A) ⟨b, hx, rfl⟩)

end Brn

end IGBlueprint.Lib.N68_4Fin
