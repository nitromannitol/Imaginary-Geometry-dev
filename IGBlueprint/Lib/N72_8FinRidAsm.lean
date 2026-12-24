import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N72_8FinGoiAsm

/-!
# Node 72.8: G1 and G2 from the two pieces on rides

`rid_of_clearP`: a curve which follows a walk of `ClearP` rides at its times over the half-plane: at such a time the walk is not on the real line, since this point would go to the
circle or to an earlier point of the curve. `ridOfSeen_of`: **G1** from `Goi.RideStep`. `goOfRid_of`: **G2** from `Goi.TwinStep`. `exists_rig`: there is a rigid carrier.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads)
open IGBlueprint.Lib.N72_6Fin (Clear tameWalk)
open IGBlueprint.Lib.N72_6Fin.Car (chart_facts proj_inj exists_clock run_ne)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open Goi (tests plane plane_congr proj_facts rides_image RideStep TwinStep)

variable {p : ConeProfile} {x : DiskPair} {C : Set Sample} {s : Side} {B : Curve} {l r t : ℝ}

theorem exists_rig {k : ℝ} (hk : flowing k) : ∃ C, Rig k C := by
  obtain ⟨C, h1, h2, h3⟩ := N62_8Fin.rigidStep hk
  exact ⟨C, h1, h2, h3⟩

theorem ClearP.of_clear {S : WalkTests} {θ : ℝ} (h : Clear p S x θ B l r) : ClearP p S x θ B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, q⟩ := h
  exact ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, fun y hy => Or.inl (p10 y hy), q⟩

theorem SeenP.of_seen {S : WalkTests} {X : Curve} (h : Seen p S x s X t) : SeenP p S x s X t := by
  obtain ⟨l, hl, r, hr, h⟩ := h
  exact ⟨l, hl, r, hr, ClearP.of_clear h⟩

/-- **A curve which follows a clear walk rides on a strand.** -/
theorem rid_of_clearP (hB : B.Simple) (hl : 0 < l) (hr : r < 1) (ht : t ∈ Ioo l r) (hc : ClearP p (tests C (dual p.K)) x (s.θ + π) B l r) : Rid C p x s B t := by
  intro P hPH hP
  obtain ⟨U, f, a, b, u, O, V, G, hf, hU, hUi, ha, -, -, -, -, -, hre, hO, hV, ⟨⟨⟨g1, -⟩, g3, g4⟩, g5⟩, hres, n, hn, hθ, c, hc, q, hq, w, hw, hRC, hsub, he, hcal⟩ := hc
  set R := (Outward.result (dual p.K) b u G).state.past with hRd
  have hlr : l < r := ht.1.trans ht.2
  have hq0 : 0 ≤ q := hc.1.trans hq.1
  have hfc : ContinuousOn f (R.part q w).trace := hf.1.2.mono (by
    rw [N15_1.trace_part R hq0 hw.1 hw.2]; rintro _ ⟨v, hv, rfl⟩; exact g4 ⟨v, ⟨hq0.trans hv.1, hv.2.trans hw.2⟩, rfl⟩)
  -- the walk moves
  have hR : R.Simple := by
    refine g1 ?_
    by_contra hn
    push Not at hn
    have h1 : f '' (R.part q w).trace = B.run '' Icc l r := by
      rw [← N67_1Fin.trace_map' hfc, he, N15_1.trace_part _ hl.le hlr.le hr.le]
    have h2 : ∀ y ∈ B.run '' Icc l r, y = f (R.run 0) := by
      rw [← h1, N15_1.trace_part R hq0 hw.1 hw.2]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [hn v ⟨hq0.trans hv.1, hv.2.trans hw.2⟩]
    exact hlr.ne (hB ⟨hl.le, by linarith⟩ ⟨by linarith, hr.le⟩ ((h2 _ ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩).trans (h2 _ ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩).symm))
  obtain ⟨-, β, -, hβ, -⟩ := hcal
  obtain ⟨hqw, κ, k1, k2, k3, k4, k5⟩ := exists_clock hR hB hq0 hw.1 hw.2 hl.le hlr hr.le hfc he
  obtain ⟨w₀, hw₀, e₀⟩ : t ∈ κ '' Ioo q w := intermediate_value_Ioo hqw.le k1 (by rwa [k3, k4])
  have hw₀I := Ioo_subset_Icc_self hw₀
  have hmem : MapsTo κ (Icc q w) (Ioo 0 1) := fun v hv =>
    ⟨hl.trans_le (k3 ▸ k2 (left_mem_Icc.2 hqw.le) hv hv.1), (k4 ▸ k2 hv (right_mem_Icc.2 hqw.le) hv.2 : κ v ≤ r).trans_lt hr⟩
  obtain ⟨c1, c2, c3, c4⟩ := chart_facts hf hU
  have hw₀O : R.run w₀ ∈ O := hsub (by rw [N15_1.trace_part R hq0 hw.1 hw.2]; exact ⟨w₀, hw₀I, rfl⟩)
  have e1 : f (R.run w₀) = pt P := by rw [← k5 w₀ hw₀I, e₀, hP]
  -- the point of the walk is over the half-plane
  have hhalf : R.run w₀ ∈ half := by
    rcases N7_3Fin.closed_cases (g4 ⟨w₀, ⟨hq0.trans hw₀.1.le, hw₀.2.le.trans hw.2⟩, rfl⟩) with h | h | ⟨y, h⟩
    · exact h
    · exact absurd h (run_ne hβ g3 ⟨hq0.trans_lt hw₀.1, hw₀.2.trans_le hw.2⟩)
    · have h1 := hre y (h ▸ hw₀O)
      rw [← h, e1] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (N64_4Fin.frontier_half_not ⟨P, hPH, rfl⟩)
      · rw [N15_1.trace_part _ le_rfl hl.le (hlr.le.trans hr.le), ← hP] at h1
        obtain ⟨o, ho, h2⟩ := h1
        exact absurd (hB ⟨ho.1, by linarith [ho.2]⟩ ⟨hl.le.trans ht.1.le, ht.2.le.trans hr.le⟩ h2) (by linarith [ho.2, ht.1] : o < t).ne
  obtain ⟨z₀, hz₀, e2⟩ := hhalf
  have e3 : localCoord f z₀ = P := by
    have h1 := c1 z₀ hz₀
    rw [show pt z₀ = R.run w₀ from e2, e1] at h1
    exact (OnePoint.coe_injective h1).symm
  have hRide := g5 hR n hn s.θ (fun i hi => by rw [hθ i hi]; ring) c hc hRC w₀ ⟨hq.1.trans_lt hw₀.1, hw₀.2.trans_le hw.2⟩ ⟨z₀, hz₀, e2⟩
  -- the image of the chart is open
  have hopen : IsOpen (localCoord f '' H) := QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H c2 c4
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen P ⟨z₀, hz₀, e3⟩
  have hBH : ball P δ ⊆ H := fun y hy => by obtain ⟨z, hz, rfl⟩ := hball hy; exact c3 hz
  have hBi : InjOn (localCoord coneProjection) (ball P δ) := by
    intro y hy y' hy' h
    obtain ⟨z, hz, rfl⟩ := hball hy
    obtain ⟨z', hz', rfl⟩ := hball hy'
    have h1 : ∀ z ∈ H, localCoord (coneProjection ∘ f) z = localCoord coneProjection (localCoord f z) := fun z hz => by
      show value (coneProjection (f (pt z))) = value (coneProjection (pt (localCoord f z))); rw [c1 z hz]
    rw [proj_inj hf hU hUi hz hz' (by rw [h1 z hz, h1 z' hz', h])]
  have hVH : ∀ z, z ∈ points V ↔ pt z ∈ O ∧ z ∈ H := fun z => by
    constructor
    · intro hz
      have h1 : pt z ∈ O ∩ half := hV ▸ ⟨z, hz, rfl⟩
      obtain ⟨h2, z', h3, h4⟩ := h1
      exact ⟨h2, OnePoint.coe_injective h4 ▸ h3⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z', h3, h4⟩ : pt z ∈ onSphere V := hV ▸ ⟨h1, z, h2, rfl⟩
      exact OnePoint.coe_injective h4 ▸ h3
  refine ⟨δ, hδ, hBH, hBi, fun W hW hPW => ?_⟩
  rw [← e₀]
  refine rides_image hRide c1 c2 c3 c4 (proj_inj hf hU hUi) ha (fun z hz => ((hVH z).1 hz).2) hres (hW.trans hBH) (hBi.mono hW) (fun z hz => ?_) hw₀ k1 k2 hmem k5
  have h1 : z = z₀ := OnePoint.coe_injective (hz.symm.trans e2.symm)
  rw [h1]
  exact ⟨(hVH z₀).2 ⟨by rw [show pt z₀ = R.run w₀ from e2]; exact hw₀O, hz₀⟩, by rw [e3]; exact hPW⟩

/-- **G1** from `Goi.RideStep`. -/
theorem ridOfSeen_of (h : RideStep) : RidOfSeen := by
  intro p hp C hC
  refine ⟨tests C (dual p.K), fun b u hb hu hpm => (N72_6Fin.tame_full N72_6Fin.walkStep hp.1 b u hb hu hpm).and (h p.K hp.1 C hC.carrier hC.rigid hC.reads b u hb hu hpm), ?_⟩
  rintro x s X hX t ht ⟨l, hl, r, hr, h1⟩
  exact rid_of_clearP hX hl.1 hr.2 ⟨hl.2, hr.1⟩ h1

/-- **G2** from `Goi.TwinStep`. -/
theorem goOfRid_of (h2 : TwinStep) : GoOfRid := by
  intro p hp C hC x y s X Y hX hY U e t ht v hv e1 hh hU a b
  obtain ⟨P, hPH, hP⟩ := hh
  have hY1 : Y.run v = pt P := by
    have h := congrArg Curve.finish e1
    rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h
    exact h.symm.trans hP.symm
  obtain ⟨δ, hδ, a1, a2, a3⟩ := a P hPH hP.symm
  obtain ⟨δ', hδ', -, -, b3⟩ := b P hPH hY1
  -- the window
  have h5 : localCoord coneProjection P ∈ points U := by
    obtain ⟨z, hz, h6⟩ := hU
    have h7 : value (pt z) = value (coneProjection (pt P)) := by rw [show coneProjection (pt P) = coneProjection (X.run t) from congrArg _ hP]; exact congrArg value h6
    have h8 : z = localCoord coneProjection P := h7
    rw [← h8]; exact hz
  have h6 : ContinuousAt (localCoord coneProjection) P := by
    have h7 : points (win (ball P δ)) = ball P δ := isOpen_ball.interior_eq
    have h8 := (proj_facts (W := win (ball P δ)) (by rw [h7]; exact a1)).1
    rw [h7] at h8
    exact (h8.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).continuousAt
  obtain ⟨δ₁, hδ₁, h7⟩ := Metric.eventually_nhds_iff_ball.1 (h6.eventually (U.isOpen.mem_nhds h5))
  set δ₂ := min δ (min δ' δ₁) with hδ₂
  have h8 : 0 < δ₂ := lt_min hδ (lt_min hδ' hδ₁)
  have h9 : points (win (ball P δ₂)) = ball P δ₂ := isOpen_ball.interior_eq
  have s1 : points (win (ball P δ₂)) ⊆ ball P δ := by rw [h9]; exact ball_subset_ball (min_le_left _ _)
  have s2 : points (win (ball P δ₂)) ⊆ ball P δ' := by rw [h9]; exact ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : points (win (ball P δ₂)) ⊆ ball P δ₁ := by rw [h9]; exact ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have s4 : P ∈ points (win (ball P δ₂)) := by rw [h9]; exact mem_ball_self h8
  refine h2 _ (N47_2Fin.dual_flowing hp.1) C hC.carrier hC.rigid hC.reads s.θ (win (ball P δ₂)) (plane p x _) X Y hX hY t ht v hv e1 (a3 _ s1 s4) ?_
  rw [plane_congr (s1.trans a1) (a2.mono s1) e fun z hz => h7 z (s3 hz)]
  exact b3 _ s2 s4

end IGBlueprint.Lib.N72_8Fin
