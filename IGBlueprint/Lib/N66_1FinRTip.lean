import IGBlueprint.Lib.N62_8FinStBnk
import IGBlueprint.Lib.N59_2FinTip
import IGBlueprint.Lib.N62_8FinStHit

/-!
# Node 66.1, `ReadStep`: which side of a stage is left

At a time `q` at which the path of a stage is in the half-plane, a connected set off the path which comes near the tip is in the domain which is left
(`tip_grab`). `exists_open`: near a real point which is not a mark a word has one reading.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate zip_eq)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N62_8Fin (later zip_zero zip_off)
open IGBlueprint.Lib.N43_1Fin (Rst)

variable {X : Stage} {w : Word} {q : ℝ≥0}

/-- The chart of a stage maps onto a component of the complement of the past. -/
theorem zip_comp (hX : Reg w X) (R : Rst X (later X w q) q) :
    ∃ z₀, zipMap X q '' H = connectedComponentIn (H \ X.η '' Icc 0 q) z₀ := by
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := R.ga.1.2.2 q R.lt
  refine ⟨z₀, ?_⟩
  have h1 : zipMap X q '' H = X.unzip q '' H := image_congr fun z hz => zip_eq hX R.lt.le hz
  rw [h1, R.unzip_image]
  exact hcomp.symm

/-- **What comes near the tip is in the domain which is left.** -/
theorem tip_grab (hX : Reg w X) (R : Rst X (later X w q) q) (hq : X.η q ∈ H) {Q : Set ℂ} (hQ : IsPreconnected Q) (hH : Q ⊆ H)
    (hoff : ∀ z ∈ Q, z ∉ X.η '' Icc 0 q) (hcl : X.η q ∈ closure Q) : Q ⊆ zipMap X q '' H := by
  obtain ⟨z₀, hz₀⟩ := zip_comp hX R
  set S := X.η '' Icc 0 q with hS
  have hq0 : (0 : ℝ) < q := R.pos
  have hle : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((q : ℝ) * s).toNNReal ≤ q := fun hs =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right q.coe_nonneg hs.2)
  have hT : N59_2Fin.TipArc S (X.η q) (fun s : ℝ => X.η ((q : ℝ) * s).toNNReal) ∅ := by
    refine ⟨isCompact_empty, (hX.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).continuousOn, fun s hs t ht h => ?_, ?_, ?_,
      fun _ _ => notMem_empty _⟩
    · have h1 := hX.inj ((ENNReal.coe_le_coe.2 (hle hs)).trans R.lt.le) ((ENNReal.coe_le_coe.2 (hle ht)).trans R.lt.le) h
      rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg hq0.le hs.1) (mul_nonneg hq0.le ht.1)] at h1
      exact mul_left_cancel₀ hq0.ne' h1
    · simp
    · rw [empty_union]
      ext z; constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨(r : ℝ) / q, ⟨div_nonneg r.coe_nonneg hq0.le, (div_le_one hq0).2 (NNReal.coe_le_coe.2 hr.2)⟩, ?_⟩
        show X.η ((q : ℝ) * ((r : ℝ) / q)).toNNReal = _
        rw [mul_div_cancel₀ _ hq0.ne', Real.toNNReal_coe]
      · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨bot_le, hle hs⟩, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H _ hq
  obtain ⟨δ', hδ', -, hcon⟩ := hT.local_conn hδ
  obtain ⟨a, haQ, had⟩ := Metric.mem_closure_iff.1 hcl δ' hδ'
  -- a point of the domain near the tip
  have hP := zip_plate hX R.pos R.lt.le
  obtain ⟨b, hb, hbd⟩ : ∃ b ∈ zipMap X q '' H, b ∈ ball (X.η q) δ' := by
    have h0 : (0 : ℂ) ∈ closure QuantumZipper.H := by rw [N27_4Fin.closure_upper]; exact (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
    have h1 : ContinuousWithinAt (zipMap X q) QuantumZipper.H 0 :=
      (hP.cont 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)).mono fun z hz => (show (0 : ℝ) < z.im from hz).le
    have h2 : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), zipMap X q z ∈ ball (X.η q) δ' :=
      h1.eventually (by rw [zip_zero hX R.pos R.lt]; exact ball_mem_nhds _ hδ')
    have : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
    obtain ⟨z, hz, hzH⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨_, ⟨z, hzH, rfl⟩, hz⟩
  have hbS : b ∉ S := by
    obtain ⟨z, hz, rfl⟩ := hb
    rintro ⟨r, hr, h⟩
    exact zip_off R hX hz hr.2 h.symm
  have h1 : a ∈ connectedComponentIn (ball (X.η q) δ \ S) b := hcon b ⟨hbd, hbS⟩ a ⟨by rwa [mem_ball, dist_comm], hoff a haQ⟩
  have h2 : ball (X.η q) δ \ S ⊆ H \ S := fun z hz => ⟨hball hz.1, hz.2⟩
  have h3 : a ∈ connectedComponentIn (H \ S) b := connectedComponentIn_mono _ h2 h1
  rw [hz₀] at hb ⊢
  rw [← connectedComponentIn_eq hb] at h3
  rw [connectedComponentIn_eq h3]
  exact hQ.subset_connectedComponentIn haQ fun z hz => ⟨hH hz, hoff z hz⟩

/-- **Near a real point which is not a mark a word has one reading.** -/
theorem exists_open (hw : w.ordered) {x : ℝ} (h0 : x ≠ 0) (hm : x ∉ w.marks) : ∃ s J q, OpenReading w s J q ∧ x ∈ J := by
  obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or h0
  have hray : ∀ᶠ y in 𝓝 x, y ∈ s.ray := (isOpen_Ioi.preimage (continuous_const.mul continuous_id)).mem_nhds hs
  have habs : ∀ {y : ℝ}, y ∈ s.ray → |y| = s.sign * y := fun {y} hy => by
    have hy' : 0 < s.sign * y := hy
    cases s <;> simp only [Side.sign] at hy' ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  have hc : ∀ᶠ y in 𝓝 x, w.cum s |y| = w.cum s |x| := by
    have h1 : ∀ i : Fin (w.atSide s).length, ∀ᶠ y in 𝓝 x, (|((w.atSide s).get i).1| ≤ |y| ↔ |((w.atSide s).get i).1| ≤ |x|) := fun i => by
      set p := ((w.atSide s).get i).1 with hp
      have hne : |p| ≠ |x| := fun h => hm (by
        have h2 : p ∈ w.marks ∧ (p = 0 ∨ p ∈ s.ray) := by
          have hps : p ∈ w.sites s := ⟨((w.atSide s).get i).2, by rw [hp]; exact List.get_mem _ _⟩
          cases s with
          | left =>
            obtain ⟨j, hj⟩ := N62_8Fin.site_left.1 hps
            refine ⟨Or.inr (Or.inl ⟨j, hj⟩), ?_⟩
            have := hw.2.1 j
            rcases eq_or_ne p 0 with h | h
            · exact Or.inl h
            · right
              have h3 : p ≤ 0 := hj ▸ this
              show 0 < Side.left.sign * p
              have := lt_of_le_of_ne h3 h
              simp only [Side.sign]; linarith
          | right =>
            obtain ⟨j, hj⟩ := N62_8Fin.site_right.1 hps
            refine ⟨Or.inr (Or.inr ⟨j, hj⟩), ?_⟩
            have := hw.2.2.2 j
            rcases eq_or_ne p 0 with h | h
            · exact Or.inl h
            · right
              have h3 : 0 ≤ p := hj ▸ this
              show 0 < Side.right.sign * p
              have := lt_of_le_of_ne h3 h.symm
              simp only [Side.sign]; linarith
        rcases h2.2 with h3 | h3
        · rw [h3, abs_zero] at h; exact absurd (abs_eq_zero.1 h.symm) h0
        · rw [habs h3, habs hs] at h
          have : p = x := by cases s <;> simp only [Side.sign] at h <;> linarith
          rw [← this]; exact h2.1)
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [(continuous_abs.tendsto x).eventually (lt_mem_nhds h)] with y hy using ⟨fun _ => h.le, fun _ => hy.le⟩
      · filter_upwards [(continuous_abs.tendsto x).eventually (gt_mem_nhds h)] with y hy using ⟨fun h' => absurd h' (not_le.2 hy), fun h' => absurd h' (not_le.2 h)⟩
    filter_upwards [eventually_all.2 h1] with y hy
    unfold Word.cum
    exact Finset.sum_congr rfl fun i _ => if_congr (hy i) rfl rfl
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (hray.and hc)
  exact ⟨s, ball x ε, w.cum s |x|, ⟨isOpen_ball, ⟨⟨x, mem_ball_self hε⟩, (convex_ball x ε).isPreconnected⟩, fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩, mem_ball_self hε⟩

end IGBlueprint.Lib.N66_1Fin
