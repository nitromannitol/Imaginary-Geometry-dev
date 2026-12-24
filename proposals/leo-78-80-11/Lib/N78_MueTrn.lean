import IGBlueprint.Lib.N78_MueBar
import IGBlueprint.Lib.N79_1RulWalTop
import IGBlueprint.Lib.N78_MhdWal

/-!
# Node 78.1, `pair_agree_boundary`: the turn of a chamber fits its walls

`HeldTurn` gives the argument of the chart of a chamber by a normalisation (side chart, or `-π/2` on the bank). 79.1 has for every lift of the argument ONE
multiple of `2π` which fits the secants of the held line (`N79_1RulWal.wall_of_tame`). `ChartFitStep`: for a chart turn the multiple is 0 (open).
`turnFit_of`: the same for `HeldTurn`; for a turn read on the bank it is proved here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N79_1Rul

/-- The turn `τ` fits both walls of the chamber `D`. -/
def FitsWalls (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  ∃ T : ℂ → ℂ → ℝ, Fits I A second D T τ ∧ N79_1Rul.Walls I A second D τ

/-- **The turn read from a side chart fits.** -/
def ChartFitStep : Prop := ∀ I : AnnularCut, I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → NoBank A → ∀ D ∈ I.disks A second,
  ∀ τ : ℂ → ℝ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ → FitsWalls I A second D τ

/-- The turn of every chamber fits. -/
def TurnFit : Prop := ∀ I : AnnularCut, I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → NoBank A → ∀ D ∈ I.disks A second,
  ∀ τ : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ → FitsWalls I A second D τ

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- One multiple of `2π` fits. -/
theorem exists_turn (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) {τ : ℂ → ℝ} (h : Lift H (localCoord D.chart) τ) :
    ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => τ z + fullTurn * k) ∧ N79_1Rul.Walls I A second D (fun z => τ z + fullTurn * k) := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨hs, hT, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hI o
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq : A.start = I.start (!second) ∧ A.finish ∈ I.oneEdge ∧ A.firstTime I.oneEdge = 1 ∧ A.trace ⊆ closure I.strip := by
    cases second
    · exact ⟨(o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.2.1, (o.1 true).2.2.2.1⟩
    · exact ⟨(o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.2.1, (o.1 false).2.2.2.1⟩
  have h1 : A.Simple := by cases second; exacts [(o.1 true).1, (o.1 false).1]
  exact N79_1RulWal.wall_of_tame hI hs h1 hq.1 hq.2.1 hq.2.2.1 (trace_strip hm hq.2.2.2 P.pole) hT D hD τ h

theorem half_neBot (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
  simp

/-- A wall which runs along the bank near `x` is not a rail, if the held line has no segment of the bank. -/
theorem no_rail (hb : NoBank A) (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) {e : Side} {x : ℝ}
    (harc : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) (hr : RailAt I A second D e x) : False := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hI o
  obtain ⟨ε, hε, hε2⟩ := Metric.eventually_nhds_iff.1 (harc.and hr)
  have near : ∀ ξ ∈ Icc x (x + ε / 2), D.chart (realPt ξ) ∈ I.base ∧ ∃ s ∈ Ioo (0 : ℝ) 1, D.chart (realPt ξ) = pt (rail I A second e s) :=
    fun ξ hξ => by
      have := hε2 (show dist ξ x < ε by rw [Real.dist_eq, abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.2])
      exact ⟨this.1, this.2.2⟩
  have re : ∃ n : ℤ, ∀ s, rail I A second e s = deck n (N79_1Cross.ext A s) := by
    cases second <;> cases e
    · exact ⟨0, fun s => by simp [rail, deck, Side.select]; rfl⟩
    · exact ⟨-1, fun s => rfl⟩
    · exact ⟨1, fun s => rfl⟩
    · exact ⟨0, fun s => by simp [rail, deck, Side.select]; rfl⟩
  obtain ⟨n, hn⟩ := re
  set h : ℝ → ℝ := fun ξ => (value (D.chart (realPt ξ))).im with hh
  have hm := hD.2.1
  have rh : ∀ ξ : ℝ, realPt ξ ∈ closure half := fun ξ => N9_8.realPt_mem_closure_half ξ
  have pt_of : ∀ ξ ∈ Icc x (x + ε / 2), D.chart (realPt ξ) = pt ((h ξ : ℂ) * Complex.I) := fun ξ hξ => by
    obtain ⟨z, hz, e1⟩ := (near ξ hξ).1
    simp only [hh]
    rw [← e1]
    exact congrArg pt (Complex.ext (by simpa using hz) (by simp [value, pt]))
  have hc : ContinuousOn h (Icc x (x + ε / 2)) := by
    have c1 : ContinuousOn (fun ξ : ℝ => D.chart (realPt ξ)) (Icc x (x + ε / 2)) :=
      (N79_1Rul.chart_cont hm).comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun ξ _ => rh ξ
    refine Complex.continuous_im.comp_continuousOn (fun ξ hξ => ?_)
    refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (c1 ξ hξ)
    rw [pt_of ξ hξ]; exact N74_1Full.continuousAt_value' _
  have hlt : x < x + ε / 2 := by linarith
  have l1 := left_mem_Icc.2 hlt.le
  have l2 := right_mem_Icc.2 hlt.le
  have ne : h x ≠ h (x + ε / 2) := fun e1 => by
    have e2 := (pt_of _ l1).trans ((by rw [e1]) : pt ((h x : ℂ) * Complex.I) = pt ((h (x + ε / 2) : ℂ) * Complex.I))
    have e3 := N79_1Rul.chart_inj hm (rh _) (rh _) (e2.trans (pt_of _ l2).symm)
    have e4 := congrArg Complex.re (N79_1RulHld.pt_emb.injective e3)
    simp at e4; linarith
  have im : uIcc (h x) (h (x + ε / 2)) ⊆ h '' Icc x (x + ε / 2) := by
    have := intermediate_value_uIcc (f := h) (by rwa [uIcc_of_le hlt.le] : ContinuousOn h (uIcc x (x + ε / 2)))
    rwa [uIcc_of_le hlt.le] at this
  obtain ⟨η, hη, hη2⟩ := hb (min (h x) (h (x + ε / 2)) - fullTurn * n) (max (h x) (h (x + ε / 2)) - fullTurn * n)
    (by linarith [min_lt_max.2 ne])
  obtain ⟨ξ, hξ, e1⟩ := im (show η + fullTurn * n ∈ uIcc (h x) (h (x + ε / 2)) from ⟨by
    have := hη.1; show min _ _ ≤ _; linarith, by have := hη.2; show _ ≤ max _ _; linarith⟩)
  obtain ⟨s, hs, e2⟩ := (near ξ hξ).2
  rw [pt_of ξ hξ, hn, e1] at e2
  have e3 := N79_1RulHld.pt_emb.injective e2
  have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  refine hη2 ⟨s, hsI, ?_⟩
  rw [P.run_pt hsI, ← N79_1RulHld.Arm.ext_mid hsI]
  refine congrArg pt ?_
  simp only [deck] at e3
  push_cast at e3
  linear_combination -e3

/-- **A turn which is `-π/2` on the bank fits**, if the held line has no segment of the bank. -/
theorem fit_of_pocketTurn (hI : I.marked) (hA : HeldPath I A second) (hb : NoBank A) (hD : D ∈ I.disks A second) {τ : ℂ → ℝ}
    (h : PocketTurn I D τ) : FitsWalls I A second D τ := by
  obtain ⟨k, T, h1, h2⟩ := exists_turn hI hA hD h.1
  suffices hk : (k : ℝ) = 0 by
    have e : (fun z => τ z + fullTurn * k) = τ := by funext z; rw [hk]; ring
    rw [e] at h1 h2; exact ⟨T, h1, h2⟩
  obtain ⟨-, ⟨x, hx, harc⟩, hall⟩ := h
  obtain ⟨-, -, -, -, -, E, hE⟩ := h2
  -- a place of the arc off the finite set
  have h3 : ∀ᶠ ξ in 𝓝 x, ξ ≠ 0 ∧ ∀ᶠ η in 𝓝 ξ, D.chart (realPt η) ∈ I.base := (show ∀ᶠ ξ in 𝓝 x, ξ ≠ 0 from isOpen_ne.mem_nhds hx).and harc.eventually_nhds
  obtain ⟨ξ, ⟨hξ, hξ2⟩, hξE⟩ : ∃ ξ, (ξ ≠ 0 ∧ ∀ᶠ η in 𝓝 ξ, D.chart (realPt η) ∈ I.base) ∧ ξ ∉ E := by
    have h4 : ∃ᶠ ξ in 𝓝 x, ξ ∉ E := by
      refine mem_closure_iff_frequently.1 ?_
      have h5 : Dense ((E : Set ℝ)ᶜ) := E.finite_toSet.countable.dense_compl ℝ
      exact h5 x
    exact (h3.and_frequently h4).exists
  obtain ⟨e, he⟩ : ∃ e : Side, ξ ∈ e.ray := by
    rcases lt_or_gt_of_ne hξ with h | h
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using h⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using h⟩
  have : (𝓝[H] (ξ : ℂ)).NeBot := half_neBot ξ
  rcases hE e ξ he hξE with ⟨hr, -⟩ | ⟨y, -, -, ht, -⟩ | ⟨y, ⟨h5, -⟩, -⟩
  · exact (no_rail hb hI hA hD hξ2 hr).elim
  · have h6 := tendsto_nhds_unique ht ((hall ξ hξ hξ2).add_const (fullTurn * (k : ℝ)))
    have h7 : (0 : ℝ) < fullTurn := N78_Mhd.turn_pos
    have h8 : fullTurn * (k : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 h8).resolve_left h7.ne'
  · obtain ⟨z, hz, h6⟩ := hξ2.self_of_nhds
    rw [h5] at h6
    have h7 := congrArg Complex.re (N79_1RulHld.pt_emb.injective h6)
    have h8 : z.re = 0 := hz
    rw [h8] at h7
    have := hI.2.2.2.1
    simp at h7; linarith

/-- **`TurnFit`** from the side charts. -/
theorem turnFit_of (h : ChartFitStep) : TurnFit := fun I hI A second hA hb D hD τ hτ => by
  rcases hτ with hτ | ⟨-, hτ⟩
  · exact h I hI A second hA hb D hD τ hτ
  · exact fit_of_pocketTurn hI hA hb hD hτ

end IGBlueprint.Lib.N78_Mue
