import IGBlueprint.Lib.N63_1FinAsm
import IGBlueprint.Lib.N48_1Fin
import IGBlueprint.Lib.N31_8FinRules

/-!
# Node 63.1: a clean host has positive probability

`clean_flip`: a clean disk of the past of the field with the exchanged colours is a clean disk of the future of the field, and the disk is the one
which is chosen by any second label in it. `posStep`: the step `PosStep`, from the last clause of 48.1 for the field with the exchanged colours.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw per exists_pull dl swp law_swp measurable_swp Fit chartAt_dl scaled_dl)
open IGBlueprint.Lib.N48_1Fin (Turn diskAt_spec window_dl)
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst)

variable {k : ℝ} {h : PlaneField}

/-- **The clean disk with the exchanged colours.** -/
theorem clean_flip (h2 : 2 < k) {q : ℕ → ℂ} {L R : ℕ → Ray} {L₀ R₀ : PlaneField → Ray} {i : ℕ} {w : ℂ} {u : ℂ}
    (T : Turn k (q i) L₀ R₀ h) (eL : L i = L₀ h) (eR : R i = R₀ h)
    (hq : Sites q u) (G : Geo k q L R (ctr k h))
    (hC : (diskAt k (wls (L₀ (swp k h)) (R₀ (swp k h))) .left (w - q i)).cleanLower k (q i) (wls (L₀ (swp k h)) (R₀ (swp k h)))) :
    ∀ m, q m ∈ points ((diskAt k (wls (L₀ (swp k h)) (R₀ (swp k h))) .left (w - q i)).window (q i)) → (ctr k h).through (q i) < (ctr k h).through (q m) ∧
      (diskAt k (wls (L i) (R i)) .right (q m - q i)).cleanUpper k (q i) (wls (L i) (R i)) := by
  obtain ⟨A, B, N, nA, nB, w1, w2, -⟩ := T.walls
  set l' := diskAt k (wls (L₀ (swp k h)) (R₀ (swp k h))) .left (w - q i) with hl'
  obtain ⟨c1, c2, c3, c4⟩ := hC
  have hl : (dl l' N).atWalls k (wls (L i) (R i)) .right := by
    rw [eL, eR, w1]
    have h1 := N36_2Fin.right_of_left (d := N + 1) (l := l') (k := k) nB nA (by
      rw [show -(N + 1) = -N - 1 by ring, ← w2]; exact c1)
    rwa [add_sub_cancel_right] at h1
  have hF : Fit k (L i) (R i) (dl l' N) := ⟨hl, scaled_dl.2 c2⟩
  intro m hm
  have hm' : q m ∈ points ((dl l' N).window (q i)) := by rw [window_dl]; exact hm
  have h3 := N36_2Fin.later hq G hl hm'
  refine ⟨h3, ?_⟩
  have hDr := G.many h2 i .right
  have h4 : q m ∈ points ((ctr k h).openSide (q i) .right) := (G.prj_act (N36_2Fin.site hq m) i).1 h3
  obtain ⟨d1, d2, d3⟩ := diskAt_spec hDr h4
  set l := diskAt k (wls (L i) (R i)) .right (q m - q i) with hll
  have hF' : Fit k (L i) (R i) l := ⟨d1, d2⟩
  have hW : l.window (q i) = (dl l' N).window (q i) := by
    obtain ⟨v, -, e⟩ := (hDr.2.2 l d1).2.2.1
    obtain ⟨v', -, e'⟩ := (hDr.2.2 _ hl).2.2.1
    refine TopologicalSpace.Opens.ext ?_
    show points (l.window (q i)) = points ((dl l' N).window (q i))
    rw [e] at d3 ⊢
    rw [e'] at hm' ⊢
    rw [connectedComponentIn_eq d3, connectedComponentIn_eq hm']
  have hE : EqOn (l.chartAt (q i)) (l'.chartAt (q i)) (closure half) := by
    have h5 := (N36_2Fin.lens_same G hF' hF hW).2.1
    rwa [chartAt_dl] at h5
  have hsub : ∀ s : Side, s.physicalRay ⊆ closure half := fun s => by
    rintro _ ⟨x, -, rfl⟩; exact (N4_5B.realPt_mem_frontier x).1
  have hW2 : ∀ s : Side, planeBranch (q i) (s.select (wls (L i) (R i)).1 (wls (L i) (R i)).2) =
      planeBranch (q i) (s.select (wls (L₀ (swp k h)) (R₀ (swp k h))).2 (wls (L₀ (swp k h)) (R₀ (swp k h))).1) := fun s => by
    rw [eL, eR, w1, w2]
    cases s
    · show planeBranch _ A.sequence = planeBranch _ (A.addIndex _).sequence
      rw [← PlaneTurn.sequence_addIndex]; rfl
    · show planeBranch _ (B.addIndex _).sequence = planeBranch _ B.sequence
      rw [← PlaneTurn.sequence_addIndex]; rfl
  refine ⟨d1, d2, fun x hx y hy e => c3 hx hy (by rw [← hE hx, ← hE hy]; exact e), fun s => ?_⟩
  obtain ⟨g1, g2⟩ := c4 s
  constructor
  · intro x hx
    show (planeBranch _ _).visits x = 1
    rw [hW2]
    refine g1 x ?_
    rwa [← image_congr (hE.mono (closure_minimal (hsub s) isClosed_closure))]
  · show Disjoint (l.chartAt (q i) '' _) (planeBranch _ _).trace
    rw [hW2, image_congr (hE.mono (hsub s))]
    exact g2

/-- **Each list of the node is a list on the space of plane fields.** -/
theorem exists_rays {K : ℝ} (hK : narrow K) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → PlaneList} (hB : PlaneList.law (dual K) P B) :
    ∃ z L R, Rays K z L R ∧ HasLawOn P (fun x => (B x).h) (plaw (sd (dual K))) ∧ ∀ᵐ x ∂P, B x = lst z L R (B x).h := by
  have hk := flw hK.1
  obtain ⟨hP, z, hz, hl, hr⟩ := hB
  have h0 : ∀ i (s : Side), ∃ A₀, IGBlueprint.Lib.N32_3Fin.Smp (dual K) (z i) s.opp.θ A₀ ∧ HasLawOn P (fun x => (B x).h) (plaw (sd (dual K))) ∧
      ∀ᵐ x ∂P, (B x).ray i s = A₀ ((B x).h) := fun i s => exists_pull hk (hr i s)
  choose A a1 a2 a3 using h0
  have t1 : Side.right.opp.θ = π/2 := by simp [Side.opp, Side.θ, Side.sign]
  have t2 : Side.left.opp.θ = -π/2 := by simp [Side.opp, Side.θ, Side.sign]
  refine ⟨z, fun i => A i .right, fun i => A i .left, ⟨hz, fun i => ⟨t1 ▸ a1 i .right, t2 ▸ a1 i .left⟩⟩, a2 0 .right, ?_⟩
  filter_upwards [ae_all_iff.2 fun i => (a3 i .left).and (a3 i .right)] with x h2
  have e1 : (B x).ray = (lst z (fun i => A i .right) (fun i => A i .left) (B x).h).ray := by
    funext i s
    cases s
    · exact (h2 i).1
    · exact (h2 i).2
  calc B x = ⟨(B x).label, (B x).h, (B x).ray⟩ := rfl
    _ = _ := by rw [hl x, e1]; rfl

/-- A sample of rays along a measurable map with the law of the plane field. -/
theorem sample_along {z : ℂ} {θ : ℝ} {A : PlaneField → Ray} (hA : N32_3Fin.Smp k z θ A) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → PlaneField} (hX : Measurable X) (hl : P.map X = plaw (sd k)) (hk : flowing k) :
    ordinarySample P (.plane (period k)) k z θ X (fun x => A (X x)) := by
  refine ⟨hA.1, by rw [per hk]; exact ⟨hX.aemeasurable, hl⟩, ?_⟩
  have h1 := hA.ray hk
  rw [per hk]
  exact N31_8Fin.sample_over (b := .plane (sd k).r) P hX hl z h1

/-- **Step `PosStep`.** -/
theorem posStep : PosStep := by
  intro h4 Ω _ P K B hK hB
  have hk := flw hK.1
  have h2 := N48_1Fin.dual_wide hK
  obtain ⟨z, L, R, hR, hh, hBe⟩ := exists_rays hK hB
  have hP := hB.1
  set k := dual K with hkd
  -- the field with the exchanged colours
  set X : Ω → PlaneField := fun x => swp k (hh.1.mk _ x) with hX
  have hXm : Measurable X := (measurable_swp hk).comp hh.1.measurable_mk
  have hXl : P.map X = plaw (sd k) := by
    rw [hX, ← Function.comp_def, ← Measure.map_map (measurable_swp hk) hh.1.measurable_mk, ← Measure.map_congr hh.1.ae_eq_mk, hh.2]
    exact law_swp hk
  obtain ⟨w, hw⟩ := N48_1Fin.cleanStep h4 K P (z 0) X (fun x => L 0 (X x)) (fun x => R 0 (X x)) hK hP
    (sample_along (hR.two 0).1 hXm hXl hk) (sample_along (hR.two 0).2 hXm hXl hk)
  by_contra hn
  push Not at hn
  refine absurd hw (not_lt.2 (nonpos_iff_eq_zero.2 ?_))
  obtain ⟨q, L', R', i, hq, hT, hi, hL, hR'⟩ := N36_2Fin.exists_list hk (hR.two 0)
  have g1 := N48_1Fin.geo4 h4 hk h2 hq hT
  have g2 : ∀ᵐ y ∂plaw (sd k), ∀ j, z j ≠ z 0 → ∃ (q : ℕ → ℂ) (L' R' : ℕ → Ray) (a b : ℕ), Sites q (z j) ∧ Geo k q L' R' (ctr k y) ∧
      q a = z 0 ∧ q b = z j ∧ L' a = L 0 y ∧ R' a = R 0 y := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : z j = z 0
    · exact ae_of_all _ fun _ h => absurd hj h
    obtain ⟨q, L', R', a, b, hq, hT, ha, hb, e1, e2, -, -⟩ := N50_2Fin.exists_pair hk (Ne.symm hj) (hR.two 0) (hR.two j)
    filter_upwards [N48_1Fin.geo4 h4 hk h2 hq hT] with y G _
    exact ⟨q, fun i => L' i y, fun i => R' i y, a, b, hq, G, ha, hb, congrFun e1 y, congrFun e2 y⟩
  have pull : ∀ {p : PlaneField → Prop}, (∀ᵐ y ∂plaw (sd k), p y) → ∀ᵐ x ∂P, p (B x).h := fun hp =>
    ae_of_ae_map hh.1 (by rw [hh.2]; exact hp)
  have g3 : ∀ᵐ x ∂P, ∀ i j, ¬ (Host.mk K (B x) i j).clean := ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
    rw [ae_iff]; simpa only [not_not] using nonpos_iff_eq_zero.1 (hn i j)
  have h5 : ∀ᵐ x ∂P, ¬ (w ∈ points ((ordinaryContour k (X x)).openSide (z 0) .left) ∧
      (diskAt k (wls (L 0 (X x)) (R 0 (X x))) .left (w - z 0)).cleanLower k (z 0) (wls (L 0 (X x)) (R 0 (X x)))) := by
    filter_upwards [g3, hBe, hh.1.ae_eq_mk, pull g2, pull (N48_1Fin.turn_ae hk (hR.two 0).1 (hR.two 0).2),
      ae_of_ae_map hXm.aemeasurable (by rw [hXl]; exact g1)] with x a1 a2 a3 a4 a5 a6 ⟨b1, b2⟩
    have eX : X x = swp k (B x).h := congrArg (swp k) a3.symm
    have hD := a6.many h2 i .left
    rw [hi, hL, hR'] at hD
    rw [eX] at b1 b2 hD
    -- the disk contains a label
    obtain ⟨-, -, hwW⟩ := diskAt_spec hD b1
    obtain ⟨j, hj, hj0⟩ : ∃ j, z j ∈ points ((diskAt k (wls (L 0 (swp k (B x).h)) (R 0 (swp k (B x).h))) .left (w - z 0)).window (z 0)) ∧ z j ≠ z 0 := by
      have hO := ((diskAt k (wls (L 0 (swp k (B x).h)) (R 0 (swp k (B x).h))) .left (w - z 0)).window (z 0)).isOpen
      have h6 : (({z 0}ᶜ : Set ℂ) ∩ points ((diskAt k (wls (L 0 (swp k (B x).h)) (R 0 (swp k (B x).h))) .left (w - z 0)).window (z 0))).Nonempty :=
        (dense_compl_singleton (z 0)).inter_open_nonempty _ hO ⟨w, hwW⟩ |>.mono fun y hy => ⟨hy.2, hy.1⟩
      obtain ⟨j, hj⟩ := hR.dense.exists_mem_open (isOpen_compl_singleton.inter hO) h6
      exact ⟨j, hj.2, hj.1⟩
    obtain ⟨q', L₁, R₁, a, b, c1, c2, c3, c4, c5, c6⟩ := a4 j hj0
    rw [← c3, ← c4] at hj
    rw [← c3] at b2 a5
    obtain ⟨m1, m2⟩ := clean_flip h2 a5 c5 c6 c1 c2 b2 b hj
    rw [c3, c4, c5, c6] at m2
    rw [c3, c4] at m1
    refine a1 0 j ?_
    rw [a2]
    exact ⟨m1, m2⟩
  have h6 := ae_iff.1 h5
  simp only [not_not] at h6
  exact h6

end IGBlueprint.Lib.N63_1Fin
