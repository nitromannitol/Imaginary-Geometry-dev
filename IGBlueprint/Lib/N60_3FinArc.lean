import IGBlueprint.Lib.N60_3FinArm
import IGBlueprint.Lib.N60_1FinRun

/-!
# Node 60.3: an interval of accesses lies on one arm (`ArcStep`)

The two colours are open and exclude each other, because the common points of the arms are visited in the same order and the two sides run
in opposite directions. On one colour the time on the arm is a function of the access; it is locally monotone, hence monotone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib

theorem Runs.mono {A : Curve} {s : Side} {Φ : SphereMap} {S S' : Set ℝ} (h : Runs A s Φ S) (hS : S' ⊆ S) : Runs A s Φ S' := by
  obtain ⟨τ, h1, h2⟩ := h
  exact ⟨τ, fun y hy => h1 y (hS hy), h2.mono hS⟩

theorem side_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]

/-- The boundary values are continuous. -/
theorem bdry_cont {d : Fusion} (hF : Fused d) : Continuous fun y : ℝ => Fusion.chart d (realPt y) := by
  have hext := hF.marked.2.1
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h1 : ContinuousOn (fun y : ℝ => Fusion.chart d (realPt y)) univ :=
    hext.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun y _ => N9_8.realPt_mem_closure_half y
  exact h1.continuousAt univ_mem

/-- Local runs on one simple curve give one run. -/
theorem runs_glue {A : Curve} (hA : A.Simple) {s : Side} {Φ : SphereMap} (hΦ : Continuous fun y : ℝ => Φ (realPt y)) {S : Set ℝ}
    (hS : S.OrdConnected) (h : ∀ x ∈ S, ∃ ε > 0, Runs A s Φ (Ioo (x - ε) (x + ε))) : Runs A s Φ S := by
  have h1 : ∀ x ∈ S, ∃ v ∈ Ioo (0 : ℝ) 1, A.run v = Φ (realPt x) := fun x hx => by
    obtain ⟨ε, hε, τ, hτ, -⟩ := h x hx
    exact ⟨τ x, hτ x ⟨by linarith, by linarith⟩⟩
  choose! τ hτ hτA using h1
  refine ⟨τ, fun y hy => ⟨hτ y hy, hτA y hy⟩, fun y hy y' hy' hyy => ?_⟩
  have hI : Icc y y' ⊆ S := hS.out hy hy'
  have hc : ContinuousOn (fun v => s.sign * τ v) (Icc y y') :=
    continuousOn_const.mul (N60_1Fin.time_cont hA (hΦ.continuousOn (s := Icc y y')) fun v hv =>
      ⟨Ioo_subset_Icc_self (hτ v (hI hv)), hτA v (hI hv)⟩)
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hyy.le) hc
  have key : ∀ m ∈ Icc y y', IsMaxOn (fun v => s.sign * τ v) (Icc y y') m → m = y := by
    intro m hm hmax
    by_contra hne
    have hlt : y < m := lt_of_le_of_ne hm.1 (Ne.symm hne)
    obtain ⟨ε, hε, σ, hσ, hσm⟩ := h m (hI hm)
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hlt (show m - ε < m by linarith))
    have hvI : v ∈ Icc y y' := ⟨(le_max_left _ _).trans hv1.le, hv2.le.trans hm.2⟩
    have hvE : v ∈ Ioo (m - ε) (m + ε) := ⟨(le_max_right _ _).trans_lt hv1, by linarith⟩
    have hmE : m ∈ Ioo (m - ε) (m + ε) := ⟨by linarith, by linarith⟩
    have h2 : ∀ w ∈ Icc y y', w ∈ Ioo (m - ε) (m + ε) → σ w = τ w := fun w hw hw' =>
      hA (Ioo_subset_Icc_self (hσ w hw').1) (Ioo_subset_Icc_self (hτ w (hI hw))) ((hσ w hw').2.trans (hτA w (hI hw)).symm)
    have h3 := hσm hvE hmE hv2
    simp only [h2 v hvI hvE, h2 m hm hmE] at h3
    exact absurd (hmax hvI) (not_le.2 h3)
  have e := key m hm hmax
  subst e
  refine lt_of_le_of_ne (hmax ⟨hyy.le, le_rfl⟩) fun he => ?_
  refine hyy.ne' (key y' ⟨hyy.le, le_rfl⟩ fun v hv => ?_)
  have := hmax hv
  simp only [mem_ofPred_eq] at this he ⊢
  rw [he]; exact this

/-- Two colours exclude each other. -/
theorem one_color {d : Fusion} {c : Candidate} {t : NNReal} (hL : Late d c t) {a b : ℝ} (hab : a < b)
    (h1 : Runs (arm d c .left) .left (Fusion.chart d) (Ioo a b)) (h2 : Runs (arm d c .right) .right (Fusion.chart d) (Ioo a b)) : False := by
  obtain ⟨τ, hτ, hτm⟩ := h1
  obtain ⟨σ, hσ, hσm⟩ := h2
  obtain ⟨y, hy1, hy2⟩ := exists_between hab
  obtain ⟨y', hy3, hy4⟩ := exists_between hy2
  have m1 : y ∈ Ioo a b := ⟨hy1, hy2⟩
  have m2 : y' ∈ Ioo a b := ⟨hy1.trans hy3, hy4⟩
  have k1 := hτm m1 m2 hy3
  have k2 := hσm m1 m2 hy3
  simp only [Side.sign] at k1 k2
  have k3 := (arms_order hL (Ioo_subset_Icc_self (hτ y m1).1) (Ioo_subset_Icc_self (hτ y' m2).1) (Ioo_subset_Icc_self (hσ y m1).1)
    (Ioo_subset_Icc_self (hσ y' m2).1) ((hτ y m1).2.trans (hσ y m1).2.symm) ((hτ y' m2).2.trans (hσ y' m2).2.symm)).1 (by linarith)
  linarith

theorem arcStep_of (hacc : AccessStep) : ArcStep := by
  intro d c t S hF hL hS hne hoff
  set W : Side → Set ℝ := fun s => {x | ∃ ε > 0, Runs (arm d c s) s (Fusion.chart d) (Ioo (x - ε) (x + ε))} with hW
  have hWo : ∀ s, IsOpen (W s) := fun s => Metric.isOpen_iff.2 fun x ⟨ε, hε, h⟩ => by
    refine ⟨ε/2, by linarith, fun y hy => ⟨ε/2, by linarith, h.mono (Ioo_subset_Ioo ?_ ?_)⟩⟩ <;>
      · rw [Real.ball_eq_Ioo] at hy; linarith [hy.1, hy.2]
  have hd : Disjoint (W .left) (W .right) := disjoint_left.2 fun x ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩ => by
    have h0 : 0 < min ε ε' := lt_min hε hε'
    refine one_color hL (a := x - min ε ε') (b := x + min ε ε') (by linarith) (h.mono (Ioo_subset_Ioo ?_ ?_)) (h'.mono (Ioo_subset_Ioo ?_ ?_)) <;>
      linarith [min_le_left ε ε', min_le_right ε ε']
  have hsub : S ⊆ W .left ∪ W .right := fun x hx => by
    obtain ⟨s, h⟩ := hacc d c t x hF hL (hoff x hx)
    cases s; exacts [Or.inl h, Or.inr h]
  have hs : ∃ s, S ⊆ W s := by
    rcases hS.isPreconnected.subset_or_subset (hWo .left) (hWo .right) hd hsub with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, runs_glue (arm_simple hL s) (bdry_cont hF) hS hs⟩

end IGBlueprint.Lib.N60_3Fin
