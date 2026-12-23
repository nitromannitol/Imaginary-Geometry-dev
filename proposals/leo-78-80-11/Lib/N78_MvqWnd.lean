import IGBlueprint.Lib.N78_MvqOff
import IGBlueprint.Lib.N78_MvqRgt
import IGBlueprint.Lib.N78_MvqStp

/-!
# Node 78.1, `CornerStep`: the window and the two charts

`Wd`: the window `ε` at the right bank of `Y`. `in_comp`: real points off the line lie in the same component. `see_tip`, `see_win`: the cusp and the window, seen
in the chart at the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm

local notation "I" => unitInterval

variable {q : ℝ} {gY : ℂ → ℝ} {Y L : Curve} {u t σ : ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {yl yr : ℝ → ℝ}

structure Wd (L : Curve) (ψ : ℂ → ℂ) (yr : ℝ → ℝ) (σ u : ℝ) (ε : ℂ → ℂ) (m : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℂ ε H
  inj : InjOn ε H
  maps : MapsTo ε H H
  cont : ContinuousOn ε (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo 0 2)
  mono : StrictMonoOn m (Ioo 0 2)
  mcont : ContinuousOn m (Ioo 0 2)
  one : m 1 = yr u
  real : ∀ x ∈ Ioo (0 : ℝ) 2, ε x = ((m x : ℝ) : ℂ)
  bank : ∀ x ∈ Ioo (0 : ℝ) 2, ∃ v ∈ Ioo σ 1, m x = yr v ∧ (x < 1 → u < v) ∧ (1 < x → v < u)
  off : ∀ w ∈ H, pt (ψ (ε w)) ∉ L.trace

theorem exists_wd (hT : Tip q gY Y σ ψ b yl yr) (hu : u ∈ Ioo σ 1) (hoff : ∃ ρ > 0, ∀ w ∈ H, ‖w - yr u‖ < ρ → pt (ψ w) ∉ L.trace) :
    ∃ ε m, Wd L ψ yr σ u ε m := by
  obtain ⟨ρ, hρ, h1⟩ := hoff
  obtain ⟨ρ', B⟩ := bk_right hT hu
  obtain ⟨ε, d, i, mp, c, m, mm, mc, m1, mr⟩ := exists_window (yr u) (lt_min hρ B.pos)
  refine ⟨ε, m, d, i, fun w hw => (mp hw).1, c, mm, mc, m1, fun x hx => (mr x hx).1, fun x hx => ?_, fun w hw => h1 _ (mp hw).1 ?_⟩
  · have h2 := (mr x hx).2
    have h3 := min_le_right ρ ρ'
    obtain ⟨v, hv, e⟩ := B.near (m x) (abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    refine ⟨v, hv, e.symm, fun h => ?_, fun h => ?_⟩
    · have h4 := mm hx ⟨by norm_num, by norm_num⟩ h
      rw [m1, ← e] at h4
      exact (hT.anti.lt_iff_gt (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hu)).1 h4
    · have h4 := mm ⟨by norm_num, by norm_num⟩ hx h
      rw [m1, ← e] at h4
      exact (hT.anti.lt_iff_gt (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).1 h4
  · exact (mem_ball_iff_norm.1 (mp hw).2).trans_le (min_le_left _ _)

variable {ε : ℂ → ℂ} {m : ℝ → ℝ}

theorem Wd.mp (W : Wd L ψ yr σ u ε m) (hT : Tip q gY Y σ ψ b yl yr) (hF : Folded ψ (yl σ) (yr σ) σ yl yr) : Mp (fun w => ψ (ε w)) 0 2 := by
  refine ⟨hF.mp.diff.comp W.diff W.maps, hF.mp.inj.comp W.inj W.maps, hF.mp.cont.comp W.cont ?_⟩
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact .inl (W.maps hz)
  · obtain ⟨v, hv, e, -⟩ := W.bank x hx
    exact .inr ⟨yr v, hF.inR v ⟨hv.1, hv.2.le⟩, by rw [W.real x hx, e]⟩

theorem Wd.run (W : Wd L ψ yr σ u ε m) (hT : Tip q gY Y σ ψ b yl yr) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    ∃ v ∈ Ioo σ 1, m x = yr v ∧ (x < 1 → u < v) ∧ (1 < x → v < u) ∧ pt (ψ (ε x)) = Y.run v := by
  obtain ⟨v, hv, e, h1, h2⟩ := W.bank x hx
  exact ⟨v, hv, e, h1, h2, by rw [W.real x hx, e]; exact hT.right v (Ioo_subset_Icc_self hv)⟩

theorem Wd.maps' (W : Wd L ψ yr σ u ε m) (hT : Tip q gY Y σ ψ b yl yr) : MapsTo (fun w => ψ (ε w)) H (H \ (Y.finiteTrace ∪ L.finiteTrace)) := fun w hw => by
  have h := tip_off hT (W.maps hw)
  exact ⟨h.1, fun h' => h'.elim h.2 (W.off w hw)⟩

/-- The window seen in the chart at the tip, on both sides. -/
theorem Wd.see (W : Wd L ψ yr σ u ε m) (hT : Tip q gY Y σ ψ b yl yr) (hF : Folded ψ (yl σ) (yr σ) σ yl yr) (hu : u ∈ Ioo σ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    See (fun w => ψ (ε w)) ψ ε (1 - η) (1 + η) (yl σ) (yr σ) (fun x => ((m x : ℝ) : ℂ)) 1 (yr u) (1 - η) 1 := by
  have hs : Ioo (1 - η) (1 + η) ⊆ Ioo 0 2 := Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨(W.mp hT hF).sub (by linarith) (by linarith), hF.mp, W.diff, W.maps, fun y _ => rfl, fun x hx => ?_, ⟨by linarith, by linarith⟩,
    hF.inR u ⟨hu.1, hu.2.le⟩, by rw [W.one], by linarith, Ioo_subset_Ioo le_rfl (by linarith), .inr rfl, fun x _ => by simp⟩
  have := (W.cont x (.inr ⟨x, hs hx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
  rwa [W.real x (hs hx)] at this

/-- **A real point off the line lies in the component.** -/
theorem in_comp {A : Set ℂ} {z₀ : ℂ} {G : ℂ → ℂ} {s e x : ℝ} (hG : Mp G s e) (hx : x ∈ Ioo s e) (hGA : MapsTo G H A)
    {w : ℂ} (hw : w ∈ H) (h : G x ∈ A) : G x ∈ connectedComponentIn A z₀ ↔ G w ∈ connectedComponentIn A z₀ := by
  have hnb := bot_real' x
  have hpc : IsPreconnected (G '' H) := N29_7Fin.convex_H.isPreconnected.image G hG.diff.continuousOn
  have hcl : G x ∈ closure (G '' H) := mem_closure_of_tendsto (hG.lim hx) (by
    filter_upwards [self_mem_nhdsWithin] with v hv using mem_image_of_mem G hv)
  have h1 : IsPreconnected (insert (G x) (G '' H)) := hpc.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have h2 : insert (G x) (G '' H) ⊆ A := insert_subset h (image_subset_iff.2 hGA)
  have m1 : G x ∈ insert (G x) (G '' H) := mem_insert _ _
  have m2 : G w ∈ insert (G x) (G '' H) := mem_insert_of_mem _ (mem_image_of_mem G hw)
  constructor
  · intro h3; rw [connectedComponentIn_eq h3]; exact h1.subset_connectedComponentIn m1 h2 m2
  · intro h3; rw [connectedComponentIn_eq h3]; exact h1.subset_connectedComponentIn m2 h2 m1

/-- **The cusp seen in the chart at the tip.** -/
theorem see_tip (hs : Y.Simple) (h0 : 0 ≤ σ) (hT : Tip q gY Y σ ψ b yl yr) (hF : Folded ψ (yl σ) (yr σ) σ yl yr) (hu : u ∈ Ioo σ 1) {φ : ℂ → ℂ} {s e x₀ : ℝ}
    (hx : x₀ ∈ Ioo s e) (hφ : Mp φ s e) (hφV : MapsTo φ H (ψ '' H)) (hν : Tendsto (fun w => invFunOn ψ H (φ w)) (𝓝[H] (x₀ : ℂ)) (𝓝 (yl u : ℂ)))
    {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo s x₀, τ x ∈ I ∧ τ x < u ∧ pt (φ x) = Y.run (τ x)) :
    ∃ δ₀ > 0, ∃ T : ℝ → ℂ, (∀ x ∈ Ioo (x₀ - δ₀) x₀, τ x ∈ Ioo σ u ∧ T x = yl (τ x)) ∧ ∀ δ > 0, δ ≤ δ₀ → Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo s e ∧
      See φ ψ (fun w => invFunOn ψ H (φ w)) (x₀ - δ) (x₀ + δ) (yl σ) (yr σ) T x₀ (yl u) (x₀ - δ) x₀ := by
  obtain ⟨ρ, B⟩ := bk_left hT hu
  obtain ⟨δ, hδ, hsub, T, hT0, hTx⟩ := lift_near hs h0 (fun w hw => (tip_off hT hw).2) hF.mp.inj B (half_pos B.pos) (half_lt_self B.pos) hx hφ.cont hφV hν
  have hval : ∀ x ∈ Ioo (x₀ - δ) x₀, τ x ∈ Ioo σ u ∧ T x = yl (τ x) := fun x hxx => by
    have hx' : x ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨hxx.1, by linarith [hxx.2]⟩
    obtain ⟨b1, b2, b3⟩ := hτ x ⟨(hsub hx').1, hxx.2⟩
    obtain ⟨-, -, a3, a4⟩ := hTx x hx'
    rcases a4 with h' | ⟨v, hv, e1, e2⟩
    · exact absurd (b3 ▸ ⟨_, b1, rfl⟩ : pt (φ x) ∈ Y.trace) (a3 ▸ (tip_off hT h').2)
    · have : v = τ x := hs ⟨h0.trans hv.1.le, hv.2.le⟩ b1 (e2.symm.trans b3)
      exact ⟨⟨this ▸ hv.1, b2⟩, this ▸ e1⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H (⟨hF.mp.diff, hF.mp.inj.bijOn_image⟩ : IsConformalBijection ψ H (ψ '' H))
  refine ⟨δ, hδ, T, hval, fun δ' h1 h2 => ?_⟩
  have s1 : Ioo (x₀ - δ') (x₀ + δ') ⊆ Ioo (x₀ - δ) (x₀ + δ) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hVo : IsOpen (ψ '' H) := by
    obtain ⟨z₀, -, -, -, him, -⟩ := hT.chart
    rw [him]; exact (open_off Y).connectedComponentIn
  refine ⟨s1.trans hsub, ⟨hφ.diff, hφ.inj, hφ.cont.mono (union_subset_union_right _ (image_mono (s1.trans hsub)))⟩, hF.mp, ?_, fun w hw => hinv.2.mapsTo (hφV hw),
    fun w hw => (invFunOn_eq (hφV hw)).symm, fun x hxx => (hTx x (s1 hxx)).1, ⟨by linarith, by linarith⟩, hF.inL u ⟨hu.1, hu.2.le⟩, hT0, by linarith,
    Ioo_subset_Ioo le_rfl (by linarith), .inr rfl, fun x hxx => ?_⟩
  · exact hinv.1.comp hφ.diff hφV
  · rw [(hval x ⟨by linarith [hxx.1], hxx.2⟩).2]; simp

end IGBlueprint.Lib.N78_Mvq
