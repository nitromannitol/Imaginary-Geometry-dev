import IGBlueprint.Lib.N78_DecMid
import IGBlueprint.Lib.N23_1SphericalFiber
import IGBlueprint.Lib.N80_4MapAnalytic

/-! Node 78.1, the true marks: the boundary values of the disk chart, and the middle angle is unique (`mid_unique`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- The code of the chart on the closed disc. -/
theorem disk_code {m : Curve × Curve} {f : SphereMap} (hp : pole ∈ m.1.trace ∪ m.2.trace) (hf : Disk m f) :
    ∃ φ : Piece.GADisk.Maps, Piece.GADisk.DiskGood Prod.fst Prod.snd m φ ∧ ∀ w : Piece.GADisk.Ball, φ w = f (pt (w : ℂ)) :=
  Piece.GAMarked.exists_chart Prod.fst Prod.snd m f hp hf.zero hf.ext hf.re hf.im

section
variable {e : Exp} {m : Curve × Curve} {f : SphereMap} (h : Fine e m) (hf : Disk m f)

/-- The region of the two lines. -/
abbrev Reg (m : Curve × Curve) : Region := connectedComponentIn (m.1.trace ∪ m.2.trace)ᶜ (pt 0)

include h in
theorem pole_reg : pole ∉ Reg m := fun hp => connectedComponentIn_subset _ _ hp h.pole_mem

include h in
theorem run_reg (j : Bool) {t : ℝ} (ht : t ∈ unitInterval) : (lineOf m j).run t ∉ Reg m :=
  fun hp => connectedComponentIn_subset _ _ hp (h.run_mem j ht)

include h in
theorem zero_reg : pt 0 ∈ Reg m := mem_connectedComponentIn h.off

include hf in
theorem disc_reg {z : ℂ} (hz : ‖z‖ < 1) : f (pt z) ∈ Reg m := hf.ext.1.2.2.1.mapsTo (pt_mem_disc.2 hz)

include h hf in
theorem circle_reg {z : ℂ} (hz : ‖z‖ = 1) : f (pt z) ∉ Reg m := by
  obtain ⟨φ, hφ, he⟩ := disk_code h.pole_mem hf
  have := hφ.edge ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ hz
  rwa [he] at this

include h hf in
theorem disc_ne_pole {z : ℂ} (hz : ‖z‖ < 1) : f (pt z) ≠ pole := fun hp => pole_reg h (hp ▸ disc_reg hf hz)

include h hf in
theorem circle_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : f (pt z) ≠ pt 0 := fun hp => circle_reg h hf hz (hp ▸ zero_reg h)

theorem value_inj {a b : Sph} (ha : a ≠ pole) (hb : b ≠ pole) (h : value a = value b) : a = b := by
  rw [← pt_value ha, ← pt_value hb, h]

theorem value_cont {a : Sph} (ha : a ≠ pole) : ContinuousAt value a := by
  induction a using OnePoint.rec with
  | infty => exact absurd rfl ha
  | coe w =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

include hf in
theorem chart_cont : ContinuousOn (fun z : ℂ => f (pt z)) (closedBall 0 1) :=
  hf.ext.2.comp OnePoint.continuous_coe.continuousOn fun _ hz => pt_mem_cl.2 (mem_closedBall_zero_iff.1 hz)

include hf in
theorem coord_cont {z : ℂ} (hz : ‖z‖ ≤ 1) (hp : f (pt z) ≠ pole) : ContinuousWithinAt (localCoord f) (closedBall 0 1) z :=
  ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => f (pt z)) (value_cont hp) (chart_cont hf z (mem_closedBall_zero_iff.2 hz))

include hf in
theorem edge_cont : Continuous fun y : ℝ => f (pt (cis y)) :=
  (chart_cont hf).comp_continuous continuous_cis fun y => mem_closedBall_zero_iff.2 (norm_cis y).le

include h hf in
/-- The angles of the pole contain no interval. -/
theorem pole_dense {a b : ℝ} (hab : a < b) : ∃ y ∈ Ioo a b, f (pt (cis y)) ≠ pole := by
  by_contra hcon
  push Not at hcon
  have hs : (lineOf m false).run 0 ≠ pole := h.ne_pole false ⟨le_rfl, one_pos⟩
  have h0 := N23_1.volume_spherical_boundary_fiber hf.ext (pole_reg h) (run_reg h false ⟨le_rfl, zero_le_one⟩) hs.symm
  -- a small interval, moved into one turn
  set c := (a + b) / 2 with hc
  set k := toIcoDiv Real.two_pi_pos 0 c with hk
  set c' := toIcoMod Real.two_pi_pos 0 c with hc'
  have hm : c' ∈ Ico (0 : ℝ) (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hcc : c' = c - k • (2 * π) := rfl
  have hp := Real.pi_pos
  set d := min ((b - a) / 2) (2 * π - c') with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith [hm.2])
  have hsub : Ioo c' (c' + d) ⊆ {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) = pole} := by
    intro y hy
    refine ⟨⟨hm.1.trans hy.1.le, ?_⟩, ?_⟩
    · have := min_le_right ((b - a) / 2) (2 * π - c')
      unfold fullTurn
      linarith [hy.2]
    · have h1 : cis y = cis (y + k • (2 * π)) := by
        unfold cis
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-k, by simp only [zsmul_eq_mul]; push_cast; ring⟩
      show f (pt (cis y)) = pole
      rw [h1]
      refine hcon _ ⟨?_, ?_⟩
      · have := hy.1; rw [hcc] at this; simp only [hc] at *; linarith
      · have h2 := hy.2
        have h3 := min_le_left ((b - a) / 2) (2 * π - c')
        rw [← hd] at h3
        rw [hcc] at h2; simp only [hc] at *; linarith
  have h2 := measure_mono_null hsub h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-! ### The middle angle -/

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

include h in
theorem line_cont (j : Bool) : ContinuousOn (fun t => value ((lineOf m j).run t)) (Ico 0 1) := fun _ ht =>
  ((value_cont (h.ne_pole j ht)).comp (run_cont _).continuousAt).continuousWithinAt

include h hf in
/-- The middle of the arc is seen at one angle from the receiving side. -/
theorem mid_aux (j : Bool) {x₁ x₂ : ℝ} (h12 : x₁ < x₂) (h21 : x₂ < x₁ + 2 * π) {T : Set ℝ} (hT : T ⊆ Ico 0 1) (hTc : IsPreconnected T)
    (hTm : midTime e j ∉ T) (e1 : f (pt (cis x₁)) = (lineOf m j).run (midTime e j)) (e2 : f (pt (cis x₂)) = (lineOf m j).run (midTime e j))
    {y₁ y₂ : ℝ} (hy1 : y₁ ∈ Ioo x₁ x₂) (hy2 : y₂ ∈ Ioo x₂ (x₁ + 2 * π)) {t₁ t₂ : ℝ} (ht1 : t₁ ∈ T) (ht2 : t₂ ∈ T)
    (e3 : (lineOf m j).run t₁ = f (pt (cis y₁))) (e4 : (lineOf m j).run t₂ = f (pt (cis y₂))) : False := by
  have hu : ∀ {t}, t ∈ T → t ∈ unitInterval := fun ht => ⟨(hT ht).1, (hT ht).2.le⟩
  have hm := h.mid_mem j
  have hmu : midTime e j ∈ unitInterval := ⟨hm.1.le, hm.2.le⟩
  have hmp : (lineOf m j).run (midTime e j) ≠ pole := h.ne_pole j ⟨hm.1.le, hm.2⟩
  obtain ⟨hd, hi⟩ := holo hf.ext (pole_reg h)
  have hoff : ∀ {t}, t ∈ unitInterval → (lineOf m j).run t ≠ pole → value ((lineOf m j).run t) ∉ localCoord f '' ball 0 1 := by
    rintro t ht hp ⟨z, hz, he⟩
    have hz' := mem_ball_zero_iff.1 hz
    have := value_inj (disc_ne_pole h hf hz') hp he
    exact run_reg h j ht (this ▸ disc_reg hf hz')
  have hcc : ∀ x, f (pt (cis x)) ≠ pole → ContinuousWithinAt (localCoord f) (closedBall 0 1) (cis x) := fun x hx =>
    coord_cont hf (norm_cis x).le hx
  refine two_access (G := localCoord f) (P := value ((lineOf m j).run (midTime e j))) hd.continuousOn hi hd h12 h21
    (hcc _ (e1 ▸ hmp)) (hcc _ (e2 ▸ hmp)) (congrArg value e1) (congrArg value e2) (hoff hmu hmp)
    (K := (fun t => value ((lineOf m j).run t)) '' T) (hTc.image _ ((line_cont h j).mono hT)) ?_ ?_ hy1 hy2
    (hcc _ (e3 ▸ h.ne_pole j (hT ht1))) (hcc _ (e4 ▸ h.ne_pole j (hT ht2))) ⟨t₁, ht1, congrArg value e3⟩ ⟨t₂, ht2, congrArg value e4⟩
  · rintro ⟨t, ht, he⟩
    have h1 := value_inj (h.ne_pole j (hT ht)) hmp he
    have h2 : t ∈ (lineOf m j).times ((lineOf m j).run (midTime e j)) := ⟨hu ht, h1⟩
    rw [h.once j _ (h.mid j)] at h2
    exact hTm (h2 ▸ ht)
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hoff (hu ht) (h.ne_pole j (hT ht))

end

/-- **The middle angle is unique.** -/
theorem mid_unique {e : Exp} {m : Curve × Curve} (h : Fine e m) (j : Bool) {x₁ x₂ : ℝ} (hx1 : x₁ ∈ Ico (0 : ℝ) fullTurn)
    (hx2 : x₂ ∈ Ico (0 : ℝ) fullTurn) (hr1 : x₁ ∈ receiverSet e m j) (hr2 : x₂ ∈ receiverSet e m j)
    (e1 : (lineOf m j).run (midTime e j) = edge e m x₁) (e2 : (lineOf m j).run (midTime e j) = edge e m x₂) : x₁ = x₂ := by
  have hf := disk_spec h
  have hm := h.mid_mem j
  have at_mid : ∀ {x t : ℝ}, (lineOf m j).run (midTime e j) = edge e m x → t ∈ Ico (0 : ℝ) 1 → (lineOf m j).run t = edge e m x → t = midTime e j := by
    intro x t hx ht he
    have h2 : t ∈ (lineOf m j).times ((lineOf m j).run (midTime e j)) := ⟨⟨ht.1, ht.2.le⟩, he.trans hx.symm⟩
    rwa [h.once j _ (h.mid j)] at h2
  have key : ∀ {x₁ x₂ : ℝ}, x₁ ∈ Ico (0 : ℝ) fullTurn → x₂ ∈ Ico (0 : ℝ) fullTurn → x₁ ∈ receiverSet e m j → x₂ ∈ receiverSet e m j →
      (lineOf m j).run (midTime e j) = edge e m x₁ → (lineOf m j).run (midTime e j) = edge e m x₂ → ¬ x₁ < x₂ := by
    intro x₁ x₂ hx1 hx2 hr1 hr2 e1 e2 h12
    have h21 : x₂ < x₁ + 2 * π := by have := hx1.1; have := hx2.2; unfold fullTurn at this; linarith
    obtain ⟨-, r1⟩ := hr1
    obtain ⟨-, r2⟩ := hr2
    by_cases hs : e.side false = true
    · rw [ite_eq_left hs] at r1 r2
      obtain ⟨ε₁, he1, τ₁, hτ1, hq1⟩ := r1
      obtain ⟨ε₂, he2, τ₂, hτ2, hq2⟩ := r2
      obtain ⟨y₁, hy1⟩ := exists_between (lt_min h12 (lt_add_of_pos_right x₁ he1))
      obtain ⟨y₂, hy2⟩ := exists_between (lt_min h21 (lt_add_of_pos_right x₂ he2))
      have a1 : x₁ ∈ Ioo (x₁ - ε₁) (x₁ + ε₁) := ⟨by linarith, by linarith⟩
      have a2 : x₂ ∈ Ioo (x₂ - ε₂) (x₂ + ε₂) := ⟨by linarith, by linarith⟩
      have b1 : y₁ ∈ Ioo (x₁ - ε₁) (x₁ + ε₁) := ⟨by linarith [hy1.1], hy1.2.trans_le (min_le_right _ _)⟩
      have b2 : y₂ ∈ Ioo (x₂ - ε₂) (x₂ + ε₂) := ⟨by linarith [hy2.1], hy2.2.trans_le (min_le_right _ _)⟩
      have c1 := hτ1 a1 b1 hy1.1
      have c2 := hτ2 a2 b2 hy2.1
      rw [at_mid e1 (hq1 _ a1).1 (hq1 _ a1).2] at c1
      rw [at_mid e2 (hq2 _ a2).1 (hq2 _ a2).2] at c2
      exact mid_aux h hf j h12 h21 (T := Ico 0 (midTime e j)) (fun t ht => ⟨ht.1, ht.2.trans hm.2⟩) isPreconnected_Ico (fun ht => lt_irrefl _ ht.2)
        e1.symm e2.symm ⟨hy1.1, hy1.2.trans_le (min_le_left _ _)⟩ ⟨hy2.1, hy2.2.trans_le (min_le_left _ _)⟩ ⟨(hq1 _ b1).1.1, c1⟩ ⟨(hq2 _ b2).1.1, c2⟩
        (hq1 _ b1).2 (hq2 _ b2).2
    · rw [ite_eq_right hs] at r1 r2
      obtain ⟨ε₁, he1, τ₁, hτ1, hq1⟩ := r1
      obtain ⟨ε₂, he2, τ₂, hτ2, hq2⟩ := r2
      obtain ⟨y₁, hy1⟩ := exists_between (lt_min h12 (lt_add_of_pos_right x₁ he1))
      obtain ⟨y₂, hy2⟩ := exists_between (lt_min h21 (lt_add_of_pos_right x₂ he2))
      have a1 : x₁ ∈ Ioo (x₁ - ε₁) (x₁ + ε₁) := ⟨by linarith, by linarith⟩
      have a2 : x₂ ∈ Ioo (x₂ - ε₂) (x₂ + ε₂) := ⟨by linarith, by linarith⟩
      have b1 : y₁ ∈ Ioo (x₁ - ε₁) (x₁ + ε₁) := ⟨by linarith [hy1.1], hy1.2.trans_le (min_le_right _ _)⟩
      have b2 : y₂ ∈ Ioo (x₂ - ε₂) (x₂ + ε₂) := ⟨by linarith [hy2.1], hy2.2.trans_le (min_le_right _ _)⟩
      have c1 := hτ1 a1 b1 hy1.1
      have c2 := hτ2 a2 b2 hy2.1
      rw [at_mid e1 (hq1 _ a1).1 (hq1 _ a1).2] at c1
      rw [at_mid e2 (hq2 _ a2).1 (hq2 _ a2).2] at c2
      exact mid_aux h hf j h12 h21 (T := Ioo (midTime e j) 1) (fun t ht => ⟨hm.1.le.trans ht.1.le, ht.2⟩) isPreconnected_Ioo (fun ht => lt_irrefl _ ht.1)
        e1.symm e2.symm ⟨hy1.1, hy1.2.trans_le (min_le_left _ _)⟩ ⟨hy2.1, hy2.2.trans_le (min_le_left _ _)⟩ ⟨c1, (hq1 _ b1).1.2⟩ ⟨c2, (hq2 _ b2).1.2⟩
        (hq1 _ b1).2 (hq2 _ b2).2
  rcases lt_trichotomy x₁ x₂ with h1 | h1 | h1
  · exact absurd h1 (key hx1 hx2 hr1 hr2 e1 e2)
  · exact h1
  · exact absurd h1 (key hx2 hx1 hr2 hr1 e2 e1)

end IGBlueprint.Lib.N78_Dec
