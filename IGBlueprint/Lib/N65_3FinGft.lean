import IGBlueprint.Lib.N65_3FinCvm
import IGBlueprint.Lib.N65_3FinCvt
import IGBlueprint.Lib.N64_4FinLst

/-!
# Node 65.3: the first contact of the last chord beyond the far corner

`far_first`: a simple curve of the closed half-plane which meets the reals beyond `-r`, but not at `-r`, has a first contact there, and before
this contact it is in the open half-plane. `far_ex`: if the matching bank lands on the other side, then the last chord has such a contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_4Fin (Arm slitChord)

theorem far_first {c : Curve} (hA : Arm c) {r : ℝ} (hr : 0 < r) (hfar : realPt (-r) ∉ c.trace) (hex : ∃ y ≤ -r, realPt y ∈ c.trace) :
    ∃ y₀ < -r, ∃ s₀ t₀ : ℝ, 0 < s₀ ∧ s₀ < t₀ ∧ t₀ < 1 ∧ c.run t₀ = realPt y₀ ∧ (∀ t ∈ Ico s₀ t₀, c.run t ∈ half) ∧
      ∀ y ≤ -r, realPt y ∈ c.trace → y ≤ y₀ := by
  set S : Set ℝ := {y | y ≤ -r ∧ realPt y ∈ c.trace}
  have hS : IsClosed S := by
    have h7 : IsClosed c.trace := N9_8.isClosed_trace c
    exact isClosed_Iic.inter (h7.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal))
  have hSb : BddAbove S := ⟨-r, fun y hy => hy.1⟩
  obtain ⟨y', hy', hyc'⟩ := hex
  have hSn : S.Nonempty := ⟨y', hy', hyc'⟩
  obtain ⟨hy1, hy2⟩ := hS.csSup_mem hSn hSb
  set y := sSup S
  have hy3 : y < -r := lt_of_le_of_ne hy1 fun h => hfar (h ▸ hy2)
  have hmax : ∀ y' ≤ -r, realPt y' ∈ c.trace → y' ≤ y := fun y' a b => le_csSup hSb ⟨a, b⟩
  obtain ⟨t₀, ht₀, e⟩ := hy2
  have h0 : 0 < t₀ := hA.pos ht₀ e (by linarith)
  have h1 : t₀ < 1 := hA.lt_one ht₀ e
  have hv : ContinuousAt (fun t => (value (c.run t)).re) t₀ := by
    have c1 : ContinuousAt value (c.run t₀) := N4_5.continuousAt_value (by rw [e]; exact N64_4Fin.realPt_ne_pole y)
    exact Complex.continuous_re.continuousAt.comp (c1.comp (N17_2Window.continuous_run c).continuousAt)
  have hv0 : (value (c.run t₀)).re < -r := by rw [e]; exact hy3
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (hv.eventually (gt_mem_nhds hv0))
  refine ⟨y, hy3, max (t₀ / 2) (t₀ - ε / 2), t₀, lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith), h1, e, fun t ht => ?_, hmax⟩
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans ht.1)
  have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht.2.le.trans h1.le⟩
  have h3 := h2 (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2, (le_max_right (t₀ / 2) (t₀ - ε / 2)).trans ht.1])
  have h4 := hA.sub (N64_4Fin.mem_run hI)
  have h5 := hA.ne_pole ⟨hI.1, ht.2.trans h1⟩
  have h6 : ∀ x : ℝ, x < -r → c.run t ≠ realPt x := fun x hx ex => by
    have h7 := hmax x hx.le ⟨t, hI, ex⟩
    have h8 := hA.order (σ := -1) (.inr rfl) hI ht₀ ht.2 ex e (by linarith) (by linarith)
    linarith
  generalize c.run t = q at *
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h5
  | coe z =>
    have h7 : 0 ≤ z.im := N8_4Fin.half_pt.1 h4
    rcases h7.eq_or_lt with h | h
    · exact absurd (congrArg pt (im_real h.symm)) (h6 z.re h3)
    · exact ⟨z, h, rfl⟩

/-- **The last chord meets the reals beyond the far corner**, if the matching bank lands on the other side. -/
theorem far_ex {d : Fusion} (h : glue d) {a : Arrival} (hk : N64_4Fin.Known d.K (Fusion.side d) (Fusion.side d) a (intrinsic d (Fusion.side d)))
    (hc : a.chosen = (Fusion.side d).opp) : ∃ y ≤ -a.width, realPt y ∈ (slitChord a a.turns).trace := by
  set σ := Fusion.side d with hσ
  set Z := intrinsic d σ with hZ
  have h1 : lapOf (foot d) ∈ Ioo (-1 : ℝ) 0 := h.1.2.1
  have h2 := foot_lap h
  rw [lapAt_ne h1.2.ne] at h2
  set x := -(fullTurn * lapOf (foot d))⁻¹ with hx
  have hx0 : 0 < x := by
    have h3 : fullTurn * lapOf (foot d) < 0 := mul_neg_of_pos_of_neg Real.two_pi_pos h1.2
    rw [hx]; exact neg_pos.2 (inv_lt_zero.2 h3)
  have ear : rootedArm d .right = Z.map σ.toRight := by
    show (intrinsic d ((Fusion.side d).orient .right)).map _ = _
    rw [orient_right]
  have h3 : σ.toRight (Z.run (matchTime d)) = realPt x := by
    rw [← N64_4Fin.run_toRight, ← ear, h2]; rfl
  have h4 : Z.run (matchTime d) = realPt (σ.sign * x) := by
    rw [← N1_1.toRight_invol σ (Z.run (matchTime d)), h3, N64_4Fin.toRight_real]
  have h5 : matchTime d ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.1.1.1
  refine ((N64_4Fin.liftStep _ _ _ _ _ hk).far (σ.sign * x) ?_ ⟨_, h5, h4⟩).2
  rw [hc, N64_4Fin.opp_sign, neg_mul, N64_4Fin.sign_mul]; linarith

end IGBlueprint.Lib.N65_3Fin
