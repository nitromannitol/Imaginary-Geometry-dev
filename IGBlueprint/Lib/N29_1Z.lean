import IGBlueprint.Lib.N29_1Y
import IGBlueprint.Lib.N29_1X
import IGBlueprint.Meetings

/-!
# Node 29.1, one-sidedness for passages

A straight flattening at a point of a passage is a straightening chart (`straightChart`), so a
contact with `onSide` is locally one-sided. Hence a continuous passage `b` all of whose contacts
with a proper passage `a` are `onSide`, and which never runs along `a` on an interval, lies in the
closure of one side of `a` (`passage_oneSided`).

In the rule of 27.5 a contact with `Δ > 0` is `onSide`; `Δ < 0` is a crossing and `Δ = 0` a
matched continuation. So one-sidedness reduces to: no crossings, and no matched continuation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

theorem straightChart {f : Flattening} {a : Passage} {s : ℝ} (h : f.straight a s) :
    StraightChart a.pos s f.F := by
  obtain ⟨-, h0, N, hN, hmono, hreal⟩ := h
  exact ⟨univ, isOpen_univ, mem_univ _, f.F.continuous.continuousOn, f.F.injective.injOn,
    fun W _ hW => f.F.isOpenMap W hW, h0, N, hN, hmono, hreal⟩

theorem locallyOneSided_of_onSide {a b : Passage} {s t : ℝ} {e : Side}
    (h : a.onSide b s t e) : LocallyOneSided a.pos b.pos s t := by
  obtain ⟨-, f, hf, hev⟩ := h
  refine ⟨f.F, straightChart hf, ?_⟩
  cases e with
  | left =>
    left
    filter_upwards [hev] with u hu
    have : Flattening.height f Side.left b u = (f.F (b.pos u)).im := by
      simp [Flattening.height, Side.sign]
    linarith
  | right =>
    right
    filter_upwards [hev] with u hu
    have : Flattening.height f Side.right b u = -(f.F (b.pos u)).im := by
      simp [Flattening.height, Side.sign]
    linarith

/-- `exp` is injective on balls of radius one. -/
theorem exp_injOn_ball (w : ℂ) : InjOn Complex.exp (Metric.ball w 1) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
  have hd : ‖x - y‖ < 2 := by
    calc ‖x - y‖ ≤ ‖x - w‖ + ‖w - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hx hy
        rw [norm_sub_rev] at hy
        linarith
      _ = 2 := by norm_num
  have hxy' : x - y = n * (2 * Real.pi * Complex.I) := by rw [hn]; ring
  rw [hxy'] at hd
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have h2 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [h2] at hd
    nlinarith [Real.pi_gt_three]
  rw [hn, hn0]
  simp

/-- Pull a straightening chart of the projected passage back through a local exponential chart. -/
theorem projectStraightChart {a : Passage} {z : ℂ} {s : ℝ} {f : Flattening}
    (h : f.straight (a.project z) s) :
    StraightChart a.pos s (fun w => f.F (Complex.exp w + z)) := by
  obtain ⟨-, h0, N, hN, hmono, hreal⟩ := h
  let φ : ℂ → ℂ := fun w => f.F (Complex.exp w + z)
  have hφc : Continuous φ := f.F.continuous.comp (Complex.continuous_exp.add continuous_const)
  refine ⟨Metric.ball (a.pos s) 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    hφc.continuousOn, ?_, ?_, h0, N, hN, hmono, hreal⟩
  · intro x hx y hy hxy
    have : Complex.exp x + z = Complex.exp y + z := f.F.injective hxy
    exact exp_injOn_ball _ hx hy (add_right_cancel this)
  · intro W _ hW
    have : φ '' W = f.F '' ((fun w => w + z) '' (Complex.exp '' W)) := by
      simp only [φ, image_image]
    rw [this]
    exact f.F.isOpenMap _ ((isOpenMap_add_right z) _ (Complex.isOpenMap_exp W hW))

/-- A projected `onSide` contact is locally one-sided for the log passages. -/
theorem locallyOneSided_of_project {a b : Passage} {z : ℂ} {s t : ℝ} {e : Side}
    (h : (a.project z).onSide (b.project z) s t e) : LocallyOneSided a.pos b.pos s t := by
  obtain ⟨-, f, hf, hev⟩ := h
  let φ : ℂ → ℂ := fun w => f.F (Complex.exp w + z)
  refine ⟨φ, projectStraightChart hf, ?_⟩
  cases e with
  | left =>
    left
    filter_upwards [hev] with u hu
    have : Flattening.height f Side.left (b.project z) u = (φ (b.pos u)).im := by
      simp [Flattening.height, Side.sign, φ, Passage.project]
    linarith
  | right =>
    right
    filter_upwards [hev] with u hu
    have : Flattening.height f Side.right (b.project z) u = -(φ (b.pos u)).im := by
      simp [Flattening.height, Side.sign, φ, Passage.project]
    linarith

/-- **One-sidedness for passages.** -/
theorem passage_oneSided {a b : Passage} (ha : ProperLine a.pos) (hb : Continuous b.pos)
    (hloc : ∀ s t, a.pos s = b.pos t → ∃ e, a.onSide b s t e)
    (harc : ∀ t₁ t₂, t₁ < t₂ → ¬ b.pos '' Icc t₁ t₂ ⊆ range a.pos) :
    range b.pos ⊆ closure (upSet a.pos) ∨ range b.pos ⊆ closure (downSet a.pos) :=
  oneSided ha hb (fun s t hst => let ⟨_, he⟩ := hloc s t hst; locallyOneSided_of_onSide he) harc

/-- **Betweenness from contact data.** Almost surely, if every contact of a log line of the
second ray with a log line of the first is a projected `onSide` contact, and no log line of the
second ray runs along one of the first on an interval, then each log line of the second ray lies
between two consecutive log lines of the first. -/
theorem ae_between_of_contacts {Ω : Type} [MeasurableSpace Ω] {p : Seed}
    {P : MeasureTheory.Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ}
    {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P z θ h γ)
    (hon : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ e, ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).onSide
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t e)
    (harc : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc t₁ t₂ ⊆
        range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) :
    ∀ᵐ x ∂P, ∀ j : ℤ, ∃ i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
        closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) (i + 1)).pos) := by
  refine ae_between_of_sides hp hq hg ?_
  filter_upwards [ae_isLine' hp hq hg, hon, harc] with x hL hx hy
  intro j i
  exact oneSided (properLine_of_isLine (hL 0 (θ 0) i)) (hL 1 (θ 1) j).2.1
    (fun s t hst => let ⟨_, he⟩ := hx i j s t hst; locallyOneSided_of_project he) (hy i j)

end IGBlueprint.Lib.N29_1
