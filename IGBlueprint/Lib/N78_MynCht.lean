import IGBlueprint.Lib.N78_MhgGeo
import IGBlueprint.Lib.N78_MokTxt
import IGBlueprint.Lib.N78_FlfFinLog

/-!
# Node 78.1, `MarkStep`: the chart of the first chamber on the real line

`first_real`: on the side `σ` the chart of a complete chamber which starts at the driver goes along the inner edge up to the nearest base point, and beyond it
along the held path or its copy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Myn

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N79_1RulWal (Rep)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A B : Curve} {D : Chamber}

/-- A line and its new parameter have the same points. -/
theorem rep_range {f R : ℝ → ℂ} {φ : ℝ → ℝ} (h : Rep f R φ) (hf : Continuous f) : range f ⊆ range R := by
  have key : Function.Surjective φ := by
    refine h.cont.surjective (h.mono.monotone.tendsto_atTop_atTop fun b => ?_) (h.mono.monotone.tendsto_atBot_atBot fun b => ?_)
    · by_contra hn
      push Not at hn
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := φ 0) (b := b)).bddAbove_image (Complex.continuous_re.comp hf).continuousOn
      obtain ⟨t, h1, h2⟩ := ((h.proper.hi.eventually (eventually_gt_atTop C)).and (eventually_ge_atTop 0)).exists
      have h3 := hC ⟨φ t, ⟨h.mono.monotone h2, (hn t).le⟩, rfl⟩
      have h4 : C < (R t).re := h1
      rw [h.eq] at h4
      exact absurd h4 (not_lt.2 h3)
    · by_contra hn
      push Not at hn
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := b) (b := φ 0)).bddBelow_image (Complex.continuous_re.comp hf).continuousOn
      obtain ⟨t, h1, h2⟩ := ((h.proper.lo.eventually (eventually_lt_atBot C)).and (eventually_le_atBot 0)).exists
      have h3 := hC ⟨φ t, ⟨(hn t).le, h.mono.monotone h2⟩, rfl⟩
      have h4 : (R t).re < C := h1
      rw [h.eq] at h4
      exact absurd h4 (not_lt.2 h3)
  rintro _ ⟨u, rfl⟩
  obtain ⟨t, rfl⟩ := key u
  exact ⟨t, h.eq t⟩

/-- The points of a rail left of the outer edge are on the held path or its copy. -/
theorem rail_in {e Y : ℝ} (P : Arm A e I.modulus Y) {σ : Side} {z : ℂ} (h : z ∈ range (N79_1Rul.rail I A false σ)) (h0 : 0 ≤ z.re)
    (h1 : z.re < I.modulus) : ∃ k : ℤ, pt (deck k z) ∈ A.trace := by
  have key : ∀ w ∈ range (ext A), 0 ≤ w.re → w.re < I.modulus → pt w ∈ A.trace := fun w hw a0 a1 => by
    rcases P.range_iff.1 hw with ⟨a, b⟩ | a | ⟨a, -⟩
    · have : w = (e : ℂ) * Complex.I := by apply Complex.ext <;> simp [le_antisymm a a0, b]
      rw [this, ← P.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact a
    · linarith
  cases σ
  · have h' : z ∈ range (ext A) := h
    exact ⟨0, by rw [N78_FlfFin.deck_zero]; exact key z h' h0 h1⟩
  · obtain ⟨t, rfl⟩ : z ∈ range (deck (-1) ∘ ext A) := h
    refine ⟨1, ?_⟩
    rw [Function.comp_apply, N78_FlfFin.deck_re] at h0 h1
    rw [Function.comp_apply, N78_FlfFin.deck_deck, show (1 + -1 : ℤ) = 0 by norm_num, N78_FlfFin.deck_zero]
    exact key _ ⟨t, rfl⟩ h0 h1

/-- **The chart of the first chamber on the real line.** -/
theorem first_real (hI : I.marked) (o : I.ordered (B, A)) (hD : D ∈ full I A false) (he : D.enter = I.start false) (σ : Side) :
    ∃ r ∈ σ.ray, D.chart (realPt r) = pt ((I.nearestBase A σ : ℂ) * Complex.I) ∧
      (∀ x ∈ σ.ray, σ.sign * x < σ.sign * r → ∃ y : ℝ, D.chart (realPt x) = pt ((y : ℂ) * Complex.I)) ∧
      ∀ x ∈ σ.ray, σ.sign * r < σ.sign * x → ∃ z : ℂ, D.chart (realPt x) = pt z ∧ ∃ k : ℤ, pt (deck k z) ∈ A.trace := by
  obtain ⟨l, l', φ, φ', e, e', s₀, s₀', H, Y, Y', X⟩ := N78_Mhg.exists_set (second := false) hI o
  obtain ⟨-, -, ⟨yA, PA⟩, -⟩ := N78_Mhd.exists_seat (second := false) hI o
  obtain ⟨T, P, -, h⟩ := N79_1RulWal.halves X hD.1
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
  have ab : ∀ x ∈ σ.ray, σ.sign * x = |x| := fun x hx => by
    have h7 : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
    rw [← (N79_1RulWal.ray_abs hx).1, ← mul_assoc, h7, one_mul, (N79_1RulWal.ray_abs hx).1]
  refine ⟨r, hr, ?_, fun x hx hlt => ?_, fun x hx hlt => ?_⟩
  · rw [val r hr, hr1, S.B.mid zero_le_one le_rfl, S.near rfl]; congr 2; push_cast; ring
  · rw [ab x hx, ab r hr] at hlt
    have h3 := S.L.mono hlt
    have h4 := S.L.gt hx
    rw [ha] at h4
    rw [hr1] at h3
    exact ⟨_, by rw [val x hx, S.B.mid h4.le h3.le]⟩
  · rw [ab x hx, ab r hr] at hlt
    have h3 := S.L.mono hlt
    rw [hr1] at h3
    have hin : pt (G (ρ |x|)) ∈ closure D.U := by
      rw [← val x hx]; exact N79_1Rul.chart_image hD.1.2.1 ⟨_, N9_8.realPt_mem_closure_half x, rfl⟩
    have hne : (G (ρ |x|)).re ≠ I.modulus := fun h => disjoint_left.1 hD.2 hin ⟨_, h, rfl⟩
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

end IGBlueprint.Lib.N78_Myn
