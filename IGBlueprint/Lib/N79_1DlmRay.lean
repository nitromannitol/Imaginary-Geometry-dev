import IGBlueprint.Lib.N79_1DlmGo
import IGBlueprint.Lib.N79_1DlmShf
import IGBlueprint.Lib.N79_1DlmTim

/-!
# Node 79.1, a contact with line 1: the two rays at the contact

`raysAt_of`: where line 1 of `I`, moved by whole turns, and line 2 of `I` meet inside the strip there are two rays of the field as `go_on` needs them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N79_1RingEdge (τ)

/-- The interior clause of a line, with the disc as one index. -/
theorem disc_at {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve} (hF : I.follows p h s A) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hA : A.run t ∈ I.strip) : ∃ (i : DiscIx) (a b : ℝ), Root79Line2.DiscOk I {z | ratPoint z} i ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
      (A.part a b).subarc (Root79Line2.lineOf p I h s (.inl i)) := by
  obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hF.1 t ht hA
  exact ⟨(c, z, δ, η, ε), a, b, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, h10, h11, h12⟩

theorem mem_of_subarc {A L : Curve} {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ 1) (h : (A.part a b).subarc L) : A.run t ∈ L.trace := by
  obtain ⟨u, hu, v, hv, e⟩ := h
  have h1 : A.run t ∈ (A.part a b).trace := by
    rw [N15_1.trace_part A ha (hat.trans htb) hb]; exact ⟨t, ⟨hat, htb⟩, rfl⟩
  rw [← e, N15_1.trace_part L hu.1 hv.1 hv.2] at h1
  obtain ⟨x, hx, e'⟩ := h1
  exact ⟨x, ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩, e'⟩

theorem raysAt_of {p : PairParameters} {I : AnnularCut} (hI : I.marked) {h : Fld I.window} {Tt : GraphTest}
    (hr : ∀ (m : ℤ) (i j : DiscIx), Root79Line2.DiscOk I {z | ratPoint z} i → Root79Line2.DiscOk I {z | ratPoint z} j →
      (ball (i.1 + m * τ) (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty → TurnPair p I Tt h m i j)
    {A₁ A : Curve} (h1 : A₁.Simple) (h1F : I.follows p h false A₁) (h2 : A.Simple) (h2F : I.follows p h true A) {N : ℤ} {v₀ t₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {W : ℂ} (hW : W ∈ I.openStrip) (e2 : A.run t₀ = pt W) (e1 : A₁.run v₀ = pt (value (A₁.run v₀)))
    (e : W = value (A₁.run v₀) + N * τ) : RaysAt p I Tt h A₁ A N v₀ t₀ W := by
  have hw1 : value (A₁.run v₀) ∈ I.openStrip := (up_strip N _).1 (e ▸ hW)
  obtain ⟨i, a₁, b₁, ok1, ha1, hav1, hvb1, hb1, sub1⟩ := disc_at h1F hv₀ (by rw [e1]; exact ⟨_, hw1, rfl⟩)
  obtain ⟨j, a₂, b₂, ok2, ha2, hat2, htb2, hb2, sub2⟩ := disc_at h2F ht₀ (by rw [e2]; exact ⟨_, hW, rfl⟩)
  have pos : ∀ k : DiscIx, Root79Line2.DiscOk I {z | ratPoint z} k → 0 < (k.2.2.1 : ℝ) ∧ (k.2.2.1 : ℝ) < k.2.2.2.1 ∧ (k.2.2.2.1 : ℝ) < k.2.2.2.2 := by
    rintro ⟨c, z, δ, η, ε⟩ ⟨-, -, h3, h4, -, h5, -⟩
    rw [N79_1.points_disc] at h5
    exact ⟨pos_of_mem_ball h5, by exact_mod_cast h3, by exact_mod_cast h4⟩
  have self : ∀ k : DiscIx, Root79Line2.DiscOk I {z | ratPoint z} k → TurnPair p I Tt h 0 k k := fun k hk => by
    obtain ⟨p1, p2, p3⟩ := pos k hk
    refine hr 0 k k hk hk ⟨k.1, ?_, mem_ball_self (by linarith)⟩
    rw [Int.cast_zero, zero_mul, add_zero]; exact mem_ball_self (by linarith)
  have trc : Continuous (translate ((0 : ℤ) * τ)) := N5_2.continuous_translate _
  -- the two points are in the closed discs
  have m1 : value (A₁.run v₀) ∈ closedBall i.1 (i.2.2.1 : ℝ) := by
    obtain ⟨-, -, -, -, -, -, -, -, hC, -⟩ := self i ok1
    have h3 := mem_of_subarc ha1.le hav1.le hvb1.le hb1.le sub1
    have h4 : translate ((0 : ℤ) * τ) (A₁.run v₀) ∈ ((Root79Line2.lineOf p I h false (.inl i)).map (translate ((0 : ℤ) * τ))).trace := by
      rw [Root79Line2.map_trace_on _ trc.continuousOn]; exact mem_image_of_mem _ h3
    obtain ⟨u, hu, eu⟩ := h4
    obtain ⟨z, hz, ez⟩ := hC u hu
    rw [eu, e1] at ez
    have h5 : z = value (A₁.run v₀) + ((0 : ℤ) : ℂ) * τ := OnePoint.coe_injective ez
    rw [h5, Int.cast_zero, zero_mul, add_zero, add_zero] at hz
    exact hz
  have m2 : W ∈ closedBall j.1 (j.2.2.1 : ℝ) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hC⟩ := self j ok2
    obtain ⟨u, hu, eu⟩ := mem_of_subarc ha2.le hat2.le htb2.le hb2.le sub2
    obtain ⟨z, hz, ez⟩ := hC u hu
    rw [eu, e2] at ez
    exact (OnePoint.coe_injective ez : z = W) ▸ hz
  have m1' : W ∈ closedBall (i.1 + N * τ) (i.2.2.1 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm] at m1 ⊢
    rw [e, add_sub_add_right_eq_sub]; exact m1
  obtain ⟨p1, p2, p3⟩ := pos i ok1
  obtain ⟨q1, q2, q3⟩ := pos j ok2
  have hne : (ball (i.1 + N * τ) (i.2.2.2.2 : ℝ) ∩ ball j.1 (j.2.2.2.2 : ℝ)).Nonempty :=
    ⟨W, closedBall_subset_ball (p2.trans p3) m1', closedBall_subset_ball (q2.trans q3) m2⟩
  obtain ⟨n, P, Q, hP, -, hQ, al1, al2, -, -⟩ := hr N i j ok1 ok2 hne
  obtain ⟨c, z, δ, η, ε⟩ := i
  obtain ⟨c', z', δ', η', ε'⟩ := j
  obtain ⟨-, -, -, -, o1, -, o2⟩ := ok1
  obtain ⟨-, -, -, -, o1', -, o2'⟩ := ok2
  have hs := disc_strip I o2
  have hs' := disc_strip I o2'
  have hsm : ball (c + N * τ) (ε : ℝ) ⊆ I.openStrip := fun w hw => by
    have : w - N * τ ∈ ball c (ε : ℝ) := by
      rw [mem_ball_iff_norm] at hw ⊢; rwa [sub_sub, add_comm (N * τ : ℂ) c]
    have := (up_strip N (w - N * τ)).2 (hs this)
    rwa [sub_add_cancel] at this
  have hsub : ball (c + N * τ) (η : ℝ) ∪ ball c' (η' : ℝ) ⊆ ball (c + N * τ) (ε : ℝ) ∪ ball c' (ε' : ℝ) :=
    union_subset_union (ball_subset_ball p3.le) (ball_subset_ball q3.le)
  have hpt : points (win (ball (c + N * τ) (η : ℝ) ∪ ball c' (η' : ℝ))) = ball (c + N * τ) (η : ℝ) ∪ ball c' (η' : ℝ) :=
    (isOpen_ball.union isOpen_ball).interior_eq
  have inj := inj_two p I (Root79Line2.rayFacts_marked p I hI) o1 o1' hsm hs' hne
  refine ⟨win (ball (c + N * τ) (η : ℝ) ∪ ball c' (η' : ℝ)), n, P, Q, ?_, ?_, ?_, hP, hQ, ?_, ?_⟩
  · rw [hpt]; exact hsub.trans (union_subset hsm hs')
  · rw [hpt]; exact inj.mono hsub
  · rw [hpt]; exact Or.inl (closedBall_subset_ball p2 m1')
  · have hinj : Function.Injective (translate (N * τ)) := by
      intro u v huv
      induction u using OnePoint.rec with
      | infty => induction v using OnePoint.rec with
        | infty => rfl
        | coe w => exact absurd huv.symm (OnePoint.coe_ne_infty _)
      | coe z => induction v using OnePoint.rec with
        | infty => exact absurd huv (OnePoint.coe_ne_infty _)
        | coe w => exact congrArg pt (add_right_cancel (OnePoint.coe_injective huv : z + N * τ = w + N * τ))
    obtain ⟨σ, s1, s2, s3⟩ := line_time_map (N5_2.continuous_translate _) hinj h1 ha1.le (hav1.trans hvb1) hb1.le sub1 al1
    exact ⟨a₁, b₁, σ, hav1, hvb1, s1, s2, s3⟩
  · obtain ⟨σ, s1, s2, s3⟩ := line_time h2 ha2.le (hat2.trans htb2) hb2.le sub2 al2
    exact ⟨a₂, b₂, σ, hat2, htb2, s1, s2, s3⟩

end IGBlueprint.Lib.N79_1Dlm
