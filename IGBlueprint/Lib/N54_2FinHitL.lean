import IGBlueprint.Lib.N54_2FinHit
import IGBlueprint.Lib.N54_2FinLin

/-!
# Node 54.2: the chord of a lens hits the contacts of the wall

`hit_lens`: let the line `f` below the translate of the ray `a` by `m` turns touch this translate at a point of the right
wall of a lens, without contacts in some time before. If the conclusion of 54.1 holds for the two lines, then the chord of
the lens hits with positive probability the later contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo

/-- **The chord of the lens hits the later contacts of the line `f`.** -/
theorem hit_lens {p : Seed} (hp : p.good) (hk : p.q < 4) {d : ℝ} (h0 : 0 < d) (h1 : d < p.r) (h2 : d < 2 * lam p.q)
    {θ : ℝ} {a : PlaneRay} (ha : Fine a) {l : Lens} (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    {m : ℤ} {f : ℝ → ℂ} (hf : ProperLine f) (hfa : Below f (deck m ∘ a.tipLog)) (hR : Reach p.q d f (deck m ∘ a.tipLog))
    {y x₁ x₂ : ℝ} (hy : 0 < y) (hly : l.liftMap y = a.tipLog x₂) (hx : f x₁ = deck m (a.tipLog x₂)) {q : ℝ} (hq : q < x₁)
    (hqf : ∀ s ∈ Ico q x₁, f s ∉ range (deck m ∘ a.tipLog)) {δ : ℝ} (hδ : 0 < δ) :
    0 < chordal p.q (coneWord p d) {c | ∃ t ∈ unitInterval, ∃ x : ℝ, 0 < x ∧ c.run t = realPt x ∧
      ∃ u ∈ Ioo x₁ (x₁ + δ), f u = deck m (l.liftMap x)} := by
  obtain ⟨L, τ, σ, C⟩ := exists_cellmap ha p θ hl
  have hg : ProperLine (deck m ∘ a.tipLog) := N29_2.properLine_deck ha.line m
  set F : ℂ → ℂ := fun z => deck m (l.liftMap z) with hF
  have hdc : Continuous (deck m) := by unfold deck; fun_prop
  have hdd : Differentiable ℂ (deck m) := by unfold deck; fun_prop
  have hτy : τ y = x₂ := ha.line.inj ((C.wall.right y hy).symm.trans hly)
  -- a small half-disc at `y`
  obtain ⟨R₁, hR₁, hR1⟩ : ∃ R₁ > 0, ∀ x, |x - y| < R₁ → |τ x - x₂| < 1 := by
    have h3 : ContinuousAt τ y := C.wall.rc.continuousAt (Ioi_mem_nhds hy)
    obtain ⟨R₁, h4, h5⟩ := Metric.continuousAt_iff.1 h3 1 one_pos
    exact ⟨R₁, h4, fun x hx => by have := h5 (x := x) hx; rwa [hτy] at this⟩
  set R := min R₁ (y / 2) with hRd
  have hR0 : 0 < R := lt_min hR₁ (half_pos hy)
  have hRy : R < y := (min_le_right _ _).trans_lt (half_lt_self hy)
  have hcl : ∀ z ∈ closure (halfDisk R), (y : ℂ) + z ∈ closure H \ {0} := fun z hz => by
    have h3 : 0 ≤ z.im := mem_clH.1 (closure_mono inter_subset_left hz)
    have h4 := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 (N54_1Fin.halfDisk_closed R hz))
    refine ⟨mem_clH.2 (by simpa using h3), fun h => ?_⟩
    have h5 := congrArg Complex.re (show (y : ℂ) + z = 0 from h)
    simp at h5
    have := (abs_le.1 h4).1
    linarith
  have hFc : ContinuousOn (fun z => F (y + z)) (closure (halfDisk R)) :=
    hdc.comp_continuousOn (L.cont.comp (by fun_prop) hcl)
  have hFi : InjOn (fun z => F (y + z)) (closure (halfDisk R)) := fun z hz w hw h =>
    add_left_cancel (L.inj (hcl z hz) (hcl w hw) (deck_inj h))
  have hHm : ∀ z ∈ halfDisk R, (y : ℂ) + z ∈ H := fun z hz => by
    show 0 < ((y : ℂ) + z).im
    have : 0 < z.im := hz.1
    simpa using this
  have hre : ∀ x : ℝ, -R < x → x < R → F (y + (x : ℂ)) = deck m (a.tipLog (τ (y + x))) ∧ |τ (y + x) - x₂| < 1 := fun x a1 a2 => by
    refine ⟨?_, hR1 _ (by rw [add_sub_cancel_left, abs_lt]; exact ⟨by linarith [min_le_left R₁ (y / 2)], by linarith [min_le_left R₁ (y / 2)]⟩)⟩
    rw [← C.wall.right (y + x) (by linarith), hF]
    simp
  have hτm : ∀ x : ℝ, -R < x → (0 < x → x₂ < τ (y + x)) ∧ (x < 0 → τ (y + x) < x₂) := fun x a1 => by
    rw [← hτy]
    exact ⟨fun h => C.wall.rm hy (show 0 < y + x by linarith) (by linarith),
      fun h => C.wall.rm (show 0 < y + x by linarith) hy (by linarith)⟩
  -- the gate
  set j : PostGate := ⟨⟨univ, f, fun _ _ => 0, 0⟩, ⟨univ, deck m ∘ a.tipLog, fun _ _ => 0, 0⟩, (q, x₂ - 1), (x₁ + δ, x₂ + 1), (x₁, x₂)⟩ with hj
  have hv : j.valid := by
    refine ⟨subset_univ _, subset_univ _, hf.inj.injOn, hg.inj.injOn, ⟨hq, by show x₁ < x₁ + δ; linarith⟩,
      ⟨by show x₂ - 1 < x₂; linarith, by show x₂ < x₂ + 1; linarith⟩, ⟨⟨⟨hq.le, by show x₁ ≤ x₁ + δ; linarith⟩,
        ⟨by show x₂ - 1 ≤ x₂; linarith, by show x₂ ≤ x₂ + 1; linarith⟩⟩, hx⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨⟨hu, hv⟩, he⟩
    have he : f u = (deck m ∘ a.tipLog) v := he
    have h3 : x₁ ≤ u := by
      by_contra h
      exact hqf u ⟨hu.1, not_le.1 h⟩ ⟨v, he.symm⟩
    exact ⟨h3, (contact_real_le hf hg hfa hx he).1 h3⟩
  have ho : j.outer .left R (fun z => F (y + z)) := by
    refine ⟨hR0, ?_, hFc, hFi, ?_, ?_, fun x hx => ?_⟩
    · show deck m (l.liftMap (y + 0)) = deck m (a.tipLog x₂)
      rw [add_zero, hly]
    · refine hdd.comp_differentiableOn (L.diff.comp (by fun_prop) hHm)
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ h3
      have h4 := up_deck ha.line m (lens_side ha hl (hHm z hz)).1
      rcases h3 with ⟨u, -, h5⟩ | ⟨u, -, h5⟩
      · refine hfa.down hf u ?_
        rw [show f u = deck m (l.liftMap (y + z)) from h5]; exact h4
      · refine (range_notMem_sides hg u).1 ?_
        rw [show (deck m ∘ a.tipLog) u = deck m (l.liftMap (y + z)) from h5]; exact h4
    · constructor
      · have e : (Side.left.opp.sign * x : ℝ) = x := one_mul x
        obtain ⟨a1, a2⟩ := hre x (by linarith [hx.1]) hx.2
        refine ⟨τ (y + x), ⟨(hτm x (by linarith [hx.1])).1 hx.1, ?_⟩, ?_⟩
        · show τ (y + x) < x₂ + 1; linarith [(abs_lt.1 a2).2]
        · show _ = F (y + ((Side.left.opp.sign * x : ℝ) : ℂ))
          rw [e]; exact a1.symm
      · have e : (Side.left.sign * x : ℝ) = -x := neg_one_mul x
        obtain ⟨a1, a2⟩ := hre (-x) (by linarith [hx.2]) (by linarith [hx.1])
        refine ⟨τ (y + -x), ⟨?_, (hτm (-x) (by linarith [hx.2])).2 (by linarith [hx.1])⟩, ?_⟩
        · show x₂ - 1 < τ (y + -x); linarith [(abs_lt.1 a2).1]
        · show _ = F (y + ((Side.left.sign * x : ℝ) : ℂ))
          rw [e]; exact a1.symm
  obtain ⟨K, hK, hKc, -, hKp⟩ := (hR (q, x₂ - 1) (x₁ + δ, x₂ + 1) (x₁, x₂) hv).2 R _ ho (R / 2) ⟨half_pos hR0, half_lt_self hR0⟩
  have key := hit_core hp hk h0 h1 h2 (F := F) ⟨half_pos hR0, half_lt_self hR0⟩ hRy hFc hFi hKc (fun z hz => (hK hz).2)
    (fun z hz hzK => by
      obtain ⟨⟨-, v, hv1, hv2⟩, -⟩ := hK hzK
      have hv2 : deck m (a.tipLog v) = F (y + (z : ℂ)) := hv2
      have a1 := (hre z (by linarith [hz.1]) (by linarith [hz.2])).1
      have h3 : v = τ (y + z) := hg.inj (hv2.trans a1)
      have h4 : x₂ < v := hv1.1
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | h
      · linarith [(hτm z (by linarith [hz.1])).2 h]
      · rw [h, add_zero, hτy] at h3; linarith) hKp
  refine key.trans_le (measure_mono ?_)
  rintro c ⟨t, ht, x, hx0, hc, hxK⟩
  obtain ⟨⟨⟨u, hu, hu2⟩, -⟩, -⟩ := hK hxK
  exact ⟨t, ht, x, hx0, hc, u, hu, hu2⟩

end IGBlueprint.Lib.N54_2Fin
