import IGBlueprint.Lib.N46_1Turn
import IGBlueprint.Lib.N46_1Assembly
import IGBlueprint.Lib.N46_1CarriedArms
import IGBlueprint.Lib.N46_1WallForward
import IGBlueprint.Lib.N46_1Sticks
import IGBlueprint.Lib.N29_8Closed
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N46_1Between
import IGBlueprint.Lib.N46_1RayValue
import IGBlueprint.Lib.N21_1Pair

/-!
# Node 46.1: the arms join rays from the singularity

`ρ_k` is the ray from `0` of angle `π/2 + kπ`. The point lies between `ρ_k` and `ρ_{k+1}` for some
`k`; these are the walls of the field turned by `k` half turns, on which its arms run. Hence the
first arm of the field joins a ray of angle `π/2 + 2πm` and the second one a ray of angle
`3π/2 + 2πm`. So the second arm goes to infinity, and the late bank readings of the first one tell
whether it runs on the lower wall. With these two words, node 46.1 has only the order of the arms
left (`n46_1_of_order`).
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

local instance : MeasurableSpace RegularMark := inferInstance

theorem arms_join_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hchart : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).trace = closure half ∧
      ∀ z ∈ H, ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          (((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).through {pt z}).trace = closure A ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hwall : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r,
      (∃ m n : ℤ, Runs (regularArms p x.rep u).1 (rayLine p x.rep (π / 2 + 2 * π * m) n)) ∧
      (∃ m n : ℤ, Runs (regularArms p x.rep u).2 (rayLine p x.rep (3 * π / 2 + 2 * π * m) n)) := by
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hfar : ∀ᵐ x ∂wpField p.r, ∀ (k : ℤ) (n : ℤ),
      Tendsto (fun t => ((rayLine p x.rep (π / 2 + k * π) n).pos t).re) atTop atTop := by
    rw [ae_all_iff]
    exact fun k => ray_far p hp.2.2.1 hq (sector_avoid_join hK hp) _
  have hfar' : ∀ᵐ x ∂wpField p.r, ∀ (k : ℤ) (n : ℤ),
      Tendsto (fun t => ((rayLine p x.rep (π / 2 + (k + 1) * π) n).pos t).re) atTop atTop := by
    filter_upwards [hfar] with x h k n
    have := h (k + 1) n
    push_cast at this
    exact this
  filter_upwards [ae_between K p hp u, rotated_contact_of K p hK hp u hshape hchart hwall,
    rotated_arms_of K p hK hp u h29, hfar, hfar'] with x hc hr ha f1 f2
  obtain ⟨k, hk⟩ := hc
  obtain ⟨h1, h2⟩ := hr k hk
  have g1 := (ha k _ (f1 k 0)).1 h1
  have g2 := (ha k _ (f2 k 0)).2 h2
  rcases Int.even_or_odd k with he | ho
  · rw [if_pos he] at g1 g2
    obtain ⟨m, hm⟩ := he
    subst hm
    refine ⟨⟨m, 0, ?_⟩, ⟨m, 0, ?_⟩⟩
    · convert g1 using 2; push_cast; ring
    · convert g2 using 2; push_cast; ring
  · have hne : ¬ Even k := Int.not_even_iff_odd.2 ho
    rw [if_neg hne] at g1 g2
    obtain ⟨m, hm⟩ := ho
    subst hm
    refine ⟨⟨m + 1, 0, ?_⟩, ⟨m, 0, ?_⟩⟩
    · convert g2 using 2; push_cast; ring
    · convert g1 using 2; push_cast; ring

/-! ### The two words of MemberRoot2 -/

theorem arm_far_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hchart : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).trace = closure half ∧
      ∀ z ∈ H, ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          (((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).through {pt z}).trace = closure A ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hwall : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r, (regularArms p x.rep u).2.toInfinity := by
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hfar : ∀ᵐ x ∂wpField p.r, ∀ m n : ℤ,
      Tendsto (fun t => ((rayLine p x.rep (3 * π / 2 + 2 * π * m) n).pos t).re) atTop atTop := by
    rw [ae_all_iff]
    exact fun m => ray_far p hp.2.2.1 hq (sector_avoid_join hK hp) _
  filter_upwards [arms_join_of K p hK hp u h29 hshape hchart hwall, hfar] with x hj hf
  obtain ⟨-, m, n, T, σ, -, hσ, h⟩ := hj
  refine ((hf m n).comp hσ).congr' ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  show ((rayLine p x.rep (3 * π / 2 + 2 * π * m) n).pos (σ t)).re = ((regularArms p x.rep u).2.u t).re
  rw [(h t ht).2]

theorem arm_zero_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h298 : type_of% @IGBlueprint.n29_8) (h275 : type_of% @IGBlueprint.n27_5)
    (h29 : type_of% @IGBlueprint.n29_12)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hchart : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).trace = closure half ∧
      ∀ z ∈ H, ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          (((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).through {pt z}).trace = closure A ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hwall : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∃ Z : RegularMark → Bool, Measurable Z ∧ ∀ᵐ x ∂wpField p.r,
      Z (regularPair p x.rep u).1 =
        decide (RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 0) := by
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  obtain ⟨I, V, hI, hV, hval⟩ := ray_value K p hK hp u h298 h275 h29
  let G0 : RegularMark × (ℚ × ℚ × ℚ × ℚ) → ℝ := fun z =>
    (z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).getD 0
  let G1 : RegularMark × (ℚ × ℚ × ℚ × ℚ) → ℝ := fun z =>
    (z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).getD 1
  have hG : ∀ d : ℝ, Measurable fun z : RegularMark × (ℚ × ℚ × ℚ × ℚ) =>
      (z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).getD d := fun d =>
    measurable_from_prod_countable_left fun i =>
      (N21_1Pair.measurable_option_getD d).comp
        ((measurable_pi_apply i.2.2.2).comp ((measurable_pi_apply i.2.2.1).comp
          ((measurable_pi_apply i.2.1).comp ((measurable_pi_apply i.1).comp measurable_snd))))
  let A : ℕ → Set RegularMark := fun k =>
    {M | G0 (M, I k M.1) = V k M.1} ∩ {M | G1 (M, I k M.1) = V k M.1}
  have hA : ∀ k, MeasurableSet (A k) := fun k => by
    have e : Measurable fun M : RegularMark => (M, I k M.1) :=
      measurable_id.prodMk ((hI k).comp measurable_fst)
    exact (measurableSet_eq_fun ((hG 0).comp e) ((hV k).comp measurable_fst)).inter
      (measurableSet_eq_fun ((hG 1).comp e) ((hV k).comp measurable_fst))
  let B : Set RegularMark := {M | ∀ᶠ k in atTop, M ∈ A k}
  have hB : MeasurableSet B := by
    have e : B = ⋃ N : ℕ, ⋂ k : ℕ, ⋂ _ : N ≤ k, A k := by
      ext M
      simp [B, eventually_atTop]
    rw [e]
    exact .iUnion fun N => .iInter fun k => .iInter fun _ => hA k
  have hAiff : ∀ (M : RegularMark) (k : ℕ), M ∈ A k ↔
      M.2 (I k M.1).1 (I k M.1).2.1 (I k M.1).2.2.1 (I k M.1).2.2.2 = some (V k M.1) := by
    intro M k
    show (_ ∧ _) ↔ _
    simp only [mem_setOf_eq, G0, G1]
    cases M.2 (I k M.1).1 (I k M.1).2.1 (I k M.1).2.2.1 (I k M.1).2.2.2 with
    | none =>
      simp only [Option.getD_none, reduceCtorEq, iff_false, not_and]
      intro h0 h1
      linarith
    | some a => simp
  refine ⟨fun M => decide (M ∈ B), ?_, ?_⟩
  · refine measurable_to_countable' fun b => ?_
    cases b
    · have e : (fun M => decide (M ∈ B)) ⁻¹' {false} = Bᶜ := by
        ext M; simp
      rw [e]; exact hB.compl
    · have e : (fun M => decide (M ∈ B)) ⁻¹' {true} = B := by
        ext M; simp
      rw [e]; exact hB
  filter_upwards [arms_join_of K p hK hp u h29 hshape hchart hwall,
    ae_all_iff.2 hval, originRay_shift hp.2.2.1 hq (π / 2)] with x hj hv hs
  apply decide_eq_decide.2
  set M := (regularPair p x.rep u).1 with hM
  have h0 : rayLine p x.rep (π / 2 + 2 * π * ((0 : ℤ) : ℝ)) 0
      = sheets p (π / 2) (sectorWalls p x.rep).1 0 := by
    simp [rayLine, sectorWalls, lowerWall]
  constructor
  · intro hMB
    obtain ⟨⟨m, n, hrun⟩, -⟩ := hj
    have hread := hv m n hrun
    obtain ⟨k, hk1, hk2⟩ := (hread.and hMB).exists
    rw [hAiff] at hk2
    have hz : (n : ℝ) * p.r + 2 * π * p.σ * m = 0 := by
      have := hk1.symm.trans hk2
      have := Option.some.inj this
      linarith
    have hshift : shift x.rep ((π / 2 + 2 * π * m) * p.σ)
        = shift (shift x.rep (((-n : ℤ) : ℝ) * p.r)) (π / 2 * p.σ) := by
      rw [N21_2.shift_shift]
      congr 1
      push_cast
      linear_combination hz
    have hray : originRay p (π / 2 + 2 * π * m) x.rep
        = (originRay p (π / 2) x.rep).addIndex (-n) := by
      rw [← hs (-n)]
      unfold originRay
      rw [hshift]
    have hline := sheets_addIndex p (π / 2) (originRay p (π / 2) x.rep) (-n) n
    rw [← hray, add_neg_cancel] at hline
    obtain ⟨T, σ, hσm, hσt, h⟩ := hrun
    refine ⟨T, σ, hσm, hσt, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := h t ht
    refine ⟨?_, ?_⟩
    · show σ t ∈ (sheets p (π / 2) (originRay p (π / 2) x.rep).sequence 0).I
      rw [← hline.2]; exact h1
    · show _ = (sheets p (π / 2) (originRay p (π / 2) x.rep).sequence 0).pos (σ t)
      rw [← hline.1]; exact h2
  · intro hrun
    have hrun' : Runs (regularArms p x.rep u).1 (rayLine p x.rep (π / 2 + 2 * π * ((0 : ℤ) : ℝ)) 0) := by
      rw [h0]; exact hrun
    filter_upwards [hv 0 0 hrun'] with k hk
    rw [hAiff]
    simpa using hk

/-! ### The suppliers -/

private theorem join_supply (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4) :
    (∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep)) ∧
    (∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧
      ∀ z ∈ H, ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          ((chartChord K p x.rep).through {pt z}).trace = closure A ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂) ∧
    (∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) := by
  have htrace := grounded_trace K p hK hp h40 h19
  have h404 := h40 K p ∅ hp countable_empty (fun u hu => absurd hu (notMem_empty u))
  have hshape' : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p (sectorField p x)) :=
    h404.2.1.mono fun x hx => hx.1
  have hc2 := clause2 K p hK hp h19 hshape' h404.2.2
  refine ⟨htrace.mono fun _ h => h.1, fun u => ?_, fun u => ?_⟩
  · refine (chart_arms_carried K p hK hp u (htrace.mono fun _ h => h.1)
      h19 h29 h27 h275 h432 h434 h44 h40 hc2).mono fun x h hin => ⟨(h hin).1, fun z hz e => ?_⟩
    obtain ⟨L, R, A, T₁, T₂, a1, a2, a3, a4, a5, a6, a7, a8, a9, -, c1, c2⟩ := (h hin).2 z hz e
    exact ⟨L, R, A, T₁, T₂, a1, a2, a3, a4, a5, a6, a7, a8, a9, c1, c2⟩
  · exact (wall_forward_of_arm_sticks K p hK hp u h29 htrace (arm_sticks K p hK hp u)).mono
      fun _ h hin => h hin

/-! ### The words of node 46.1 -/

/-- The arms join rays from the singularity. -/
theorem arms_join (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4) :
    ∀ᵐ x ∂wpField p.r,
      (∃ m n : ℤ, Runs (regularArms p x.rep u).1 (rayLine p x.rep (π / 2 + 2 * π * m) n)) ∧
      (∃ m n : ℤ, Runs (regularArms p x.rep u).2 (rayLine p x.rep (3 * π / 2 + 2 * π * m) n)) := by
  obtain ⟨hs, hc, hw⟩ := join_supply K p hK hp h19 h29 h27 h275 h432 h434 h44 h40
  exact arms_join_of K p hK hp u h29 hs hc hw

/-- The second arm goes to infinity. -/
theorem arm_far (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4) :
    ∀ᵐ x ∂wpField p.r, (regularArms p x.rep u).2.toInfinity := by
  obtain ⟨hs, hc, hw⟩ := join_supply K p hK hp h19 h29 h27 h275 h432 h434 h44 h40
  exact arm_far_of K p hK hp u h29 hs hc hw

/-- Whether the first arm runs on the lower wall is a measurable reading of its late bank values. -/
theorem arm_zero (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h298 : type_of% @IGBlueprint.n29_8)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4) :
    ∃ Z : RegularMark → Bool, Measurable Z ∧ ∀ᵐ x ∂wpField p.r,
      Z (regularPair p x.rep u).1 =
        decide (RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 0) := by
  obtain ⟨hs, hc, hw⟩ := join_supply K p hK hp h19 h29 h27 h275 h432 h434 h44 h40
  exact arm_zero_of K p hK hp u h298 h275 h29 hs hc hw

/-- **Node 46.1**, from the cited nodes and the order of the two arms. -/
theorem n46_1_of_order (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4)
    (horder : ∀ u : ℂ, ∃ O : RegularPair → Bool, Measurable O ∧ ∀ᵐ x ∂wpField p.r,
      O (regularPair p x.rep u) = decide (ArmsUp (regularArms p x.rep u).1 (regularArms p x.rep u).2)) :
    let P := wpField p.r
    let F := sectorField p
    let Z := sectorWalls p ∘ F
    (∀ᵐ h ∂P, sectorShape K p (Z h)) ∧
    Conditional P Z F (highChordKernel K p) ∧
    ∀ z : ℂ, z ≠ 0 →
      (∀ u : ℂ, Complex.exp u = z → stripFromPair K p u) ∧
      ∀ᵐ h ∂P, pt z ∈ (highProjection K p h.rep).trace →
        ∃! j : ℤ, stripInside p (deck j z.log) h.rep :=
  n46_1_of_arms K p hK hp h19 h29 h27 h275 h432 h434 h44 h40
    (fun u => arm_far K p hK hp u h19 h29 h27 h275 h432 h434 h44 h40)
    (fun u => arm_zero K p hK hp u
      (IGBlueprint.Lib.N29_8Closed.n29_8_of @h275 IGBlueprint.Lib.N28_2Proof.n28_2) h19 h29 h27 h275 h432 h434 h44 h40)
    horder

end IGBlueprint.Lib.N46_1
