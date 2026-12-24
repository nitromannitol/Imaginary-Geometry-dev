import IGBlueprint.Lib.N78_MynCht

/-!
# Node 78.1, `HeadWordStep`: the last chamber on the real line

`last_real`: as `N78_Myn.first_real`, for every chamber which starts at the driver, also for the last one: on the side `σ` the chart goes along the inner edge up to the nearest
base point, and beyond it, as long as it is off the outer edge, along the held path or its copy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mzb

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N78_Myn (rail_in rep_range)

variable {I : AnnularCut} {A B : Curve} {D : Chamber}

theorem sign_abs {σ : Side} {x : ℝ} (hx : x ∈ σ.ray) : σ.sign * x = |x| := by
  have h7 : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
  rw [← (N79_1RulWal.ray_abs hx).1, ← mul_assoc, h7, one_mul, (N79_1RulWal.ray_abs hx).1]

/-- **The chart of a chamber which starts at the driver, on the real line.** -/
theorem last_real (hI : I.marked) (o : I.ordered (B, A)) (hD : D ∈ I.disks A false) (he : D.enter = I.start false) (σ : Side) :
    ∃ r ∈ σ.ray, D.chart (realPt r) = pt ((I.nearestBase A σ : ℂ) * Complex.I) ∧
      (∀ x ∈ σ.ray, σ.sign * x < σ.sign * r → ∃ y : ℝ, D.chart (realPt x) = pt ((y : ℂ) * Complex.I)) ∧
      ∀ x ∈ σ.ray, σ.sign * r < σ.sign * x → D.chart (realPt x) ∉ I.oneEdge → ∃ z : ℂ, D.chart (realPt x) = pt z ∧ ∃ k : ℤ, pt (deck k z) ∈ A.trace := by
  obtain ⟨l, l', φ, φ', e, e', s₀, s₀', H, Y, Y', X⟩ := N78_Mhg.exists_set (second := false) hI o
  obtain ⟨-, -, ⟨yA, PA⟩, -⟩ := N78_Mhd.exists_seat (second := false) hI o
  obtain ⟨T, P, -, h⟩ := N79_1RulWal.halves X hD
  obtain ⟨m, G, ψ, ρ, c, r₀, T₁, y, h', a, a', S⟩ := h σ
  obtain ⟨-, ha⟩ := S.first_iff.1 ⟨rfl, he⟩
  have h2 : 1 < a' := by
    rcases S.first rfl with h | h
    · exact h.2
    · linarith
  obtain ⟨r, hr, hr1⟩ := S.L.surj (t := 1) ⟨by rw [ha]; exact one_pos, h2⟩
  have val : ∀ x ∈ σ.ray, D.chart (realPt x) = pt (G (ρ |x|)) := fun x hx => by
    show D.chart (pt (x : ℂ)) = _
    rw [P.val _ (N79_1RulWal.real_cl x), ← S.L.eq hx]
  refine ⟨r, hr, ?_, fun x hx hlt => ?_, fun x hx hlt hne' => ?_⟩
  · rw [val r hr, hr1, S.B.mid zero_le_one le_rfl, S.near rfl]; congr 2; push_cast; ring
  · rw [sign_abs hx, sign_abs hr] at hlt
    have h3 := S.L.mono hlt
    have h4 := S.L.gt hx
    rw [ha] at h4
    rw [hr1] at h3
    exact ⟨_, by rw [val x hx, S.B.mid h4.le h3.le]⟩
  · rw [sign_abs hx, sign_abs hr] at hlt
    have h3 := S.L.mono hlt
    rw [hr1] at h3
    have hne : (G (ρ |x|)).re ≠ I.modulus := fun h => hne' (by rw [val x hx]; exact ⟨_, h, rfl⟩)
    have h5 : ρ |x| < 2 - r₀ := by
      by_contra hc
      have h6 := S.B.X.re _ ⟨le_of_not_gt hc, (S.L.lt x).le.trans S.a1⟩
      exact hne h6
    have h7 := S.B.right h3.le h5.le
    refine ⟨_, val x hx, rail_in PA (σ := σ) ?_ ?_ ?_⟩
    · rw [h7]; exact rep_range S.B.rep S.B.D.proper.cont ⟨_, rfl⟩
    · rw [h7]; exact S.B.D.pos _ (by linarith [S.B.D.s0])
    · have := S.B.S.re _ h5
      rwa [← S.B.early h5.le] at this

end IGBlueprint.Lib.N78_Mzb
