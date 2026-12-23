import IGBlueprint.Lib.N72_8FinRunSid
import IGBlueprint.Lib.N72_8FinRunTrn
import IGBlueprint.Lib.N72_8FinInnDefs
import IGBlueprint.Lib.N72_6FinHlrCon

/-!
# Node 72.8: `RunUniq`

`run_hgt`: a walk along the bank with the constant `m` gives the bank, off countably many times and where the walk is over the half-plane, the heights with the offset `-(θ - π) χ - m`
in the plane of the banks, and a side chart. The heights determine the offset (`off_eq`), so two walks with a common time have the same constant: `runUniq`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N72_6Fin (tameWalk crv)
open IGBlueprint.Lib.N72_6Fin.Car
open IGBlueprint.Lib.N66_1Fin (cp reoff Sided)
open IGBlueprint.Lib.N72_5Fin (SecantLift passageField WalkTests Full Calibrated)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N72_8Fin.Goi (plane)

namespace Run

variable {p : ConeProfile} {x : DiskPair} {B : Curve} {α : ℝ → ℝ → ℝ} {t l r m θ : ℝ}

/-- The test of one walk: it is good and tame, and has side charts. -/
def runWalk (k : ℝ) : WalkTests := fun b u => tameWalk k b u ∩ sideWalk k b u

theorem run_full {K : ℝ} (hK : 4 < K) : Full (dual K) (runWalk (dual K)) := fun b u hb hu hp => by
  filter_upwards [N72_6Fin.tame_full N72_6Fin.walkStep hK b u hb hu hp, side_full hK b u hb hu hp] with G h1 h2 using ⟨h1, h2⟩

/-- **The heights of a bank from one walk with a constant.** -/
theorem run_hgt (hB : Arc0 B) (hα : SecantLift B α) {E : Region} (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (h : Inn.Runs m univ univ E p (runWalk (dual p.K)) x θ B l r) : ∃ N : Set ℝ, N.Countable ∧ ∀ t ∈ Ioo l r, t ∉ N → B.run t ∈ E →
      ∃ W : Window, points W ⊆ H ∧ InjOn (localCoord coneProjection) (points W) ∧ pl B t ∈ points W ∧
        Banked (dual p.K) (plane p x W) (reoff (cp B α) (-(θ - π) * chi (dual p.K) - m)) t ∧ Sided (points W) (cp B α) t := by
  obtain ⟨U, f, a, b, u, O, V, G, hf, hU, hUi, -, ha, -, -, -, -, -, hV, ⟨⟨⟨g1, g2⟩, g3, g4⟩, g5⟩, hres, n, hn, hθ, c, hc, q, hq, w, hw, hRC, hsub, he, hEh, hcal⟩ := h
  set R := (Outward.result (dual p.K) b u G).state.past with hRd
  have hs := sem_of hf hU
  have hq0 : 0 ≤ q := hc.1.trans hq.1
  have hfc : ContinuousOn f (R.part q w).trace := hs.cont.mono (by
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
    exact hlr.ne (hB.simple ⟨hl.le, by linarith⟩ ⟨by linarith, hr.le⟩ ((h2 _ ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩).trans (h2 _ ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩).symm))
  obtain ⟨β, κ, T, hβ, k1, k2, k3, k4, k5, hT, hdg, hturn⟩ := walk_turn hs ha hR g3 g4 hB hq0 hw.1 hw.2 hl hlr hr he hα hcal
  have hqw : q < w := lt_of_le_of_ne hw.1 fun h => hlr.ne (by rw [← k3, ← k4, h])
  obtain ⟨E₁, hE₁, h1⟩ := g2 n hn (θ - π) hθ c hc hRC hR β hβ
  obtain ⟨E₂, hE₂, h2⟩ := g5 hR β hβ
  refine ⟨κ '' ((E₁ ∪ E₂) ∩ Ioo q w), ((hE₁.union hE₂).mono inter_subset_left).image _, fun t ht htN htE => ?_⟩
  obtain ⟨v, hv, rfl⟩ : t ∈ κ '' Ioo q w := intermediate_value_Ioo hqw.le k1 (by rwa [k3, k4])
  have hvN : v ∉ E₁ ∪ E₂ := fun h => htN ⟨v, ⟨h, hv⟩, rfl⟩
  have hvI := Ioo_subset_Icc_self hv
  have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨hq0.trans_lt hv.1, hv.2.trans_le hw.2⟩
  have hhalf : R.run v ∈ half := hEh v hvI (by rw [← k5 v hvI]; exact htE)
  have hb0 := (h1 v ⟨hq.1.trans_lt hv.1, hv01.2⟩ fun h => hvN (Or.inl h)).1 hhalf
  have hs0 := h2 v hv01 (fun h => hvN (Or.inr h)) hhalf
  obtain ⟨z₀, hz₀, e2⟩ := hhalf
  have e2' : pl R v = z₀ := by show value (R.run v) = _; rw [← e2]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := chart_facts hf hU
  have hne : ∀ o ∈ Ioo q w, R.run o ≠ pole := fun o ho => run_ne hβ g3 ⟨hq0.trans_lt ho.1, ho.2.trans_le hw.2⟩
  have hco : ∀ o ∈ Ioo q w, localCoord f (pl R o) = pl B (κ o) := fun o ho => by
    show value (f (pt (value (R.run o)))) = value (B.run (κ o))
    rw [N57_2Fin.pt_value (hne o ho), k5 o (Ioo_subset_Icc_self ho)]
  have e3 : localCoord f z₀ = pl B (κ v) := by rw [← e2', hco v hv]
  -- the window of the bank
  have hpi := N72_6Fin.Car.proj_inj hf hU hUi
  have hopen : IsOpen (localCoord f '' H) := QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H c2 c4
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (pl B (κ v)) ⟨z₀, hz₀, e3⟩
  have hBH : ball (pl B (κ v)) δ ⊆ H := fun y hy => by obtain ⟨z, hz, rfl⟩ := hball hy; exact c3 hz
  have hBi : InjOn (localCoord coneProjection) (ball (pl B (κ v)) δ) := by
    intro y hy y' hy' h
    obtain ⟨z, hz, rfl⟩ := hball hy
    obtain ⟨z', hz', rfl⟩ := hball hy'
    have h1 : ∀ z ∈ H, localCoord (coneProjection ∘ f) z = localCoord coneProjection (localCoord f z) := fun z hz => by
      show value (coneProjection (f (pt z))) = value (coneProjection (pt (localCoord f z))); rw [c1 z hz]
    rw [hpi hz hz' (by rw [h1 z hz, h1 z' hz', h])]
  set W := win (ball (pl B (κ v)) δ) with hW
  have hWp : points W = ball (pl B (κ v)) δ := isOpen_ball.interior_eq
  -- the window of the walk
  have hVH : V ≤ hWin := fun z hz => by
    have h1 : pt z ∈ O ∩ half := hV ▸ ⟨z, hz, rfl⟩
    obtain ⟨-, z', h3, h4⟩ := h1
    exact OnePoint.coe_injective h4 ▸ h3
  have hz₀V : z₀ ∈ points V := by
    obtain ⟨z', h3, h4⟩ : pt z₀ ∈ onSphere V := hV ▸ ⟨by
      rw [show pt z₀ = R.run v from e2]; exact hsub (by rw [N15_1.trace_part R hq0 hw.1 hw.2]; exact ⟨v, hvI, rfl⟩), z₀, hz₀, rfl⟩
    exact OnePoint.coe_injective h4 ▸ h3
  have hFc : ContinuousAt (localCoord f) z₀ := (c2.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz₀)).continuousAt
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ points V ∧ localCoord f z ∈ points W := by
    filter_upwards [V.isOpen.mem_nhds hz₀V, hFc.eventually (show points W ∈ 𝓝 (localCoord f z₀) by rw [e3, hWp]; exact ball_mem_nhds _ hδ)] with z a2 a3 using ⟨a2, a3⟩
  obtain ⟨ρ, hρ, hbz⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set V' := win (ball z₀ ρ) with hV'
  have hpts : points V' = ball z₀ ρ := isOpen_ball.interior_eq
  have hV'V : V' ≤ V := fun z hz => (hbz z (hpts ▸ hz)).1
  have hV'H : points V' ⊆ H := fun z hz => hVH (hV'V hz)
  have hmW : MapsTo (localCoord f) (points V') (points W) := fun z hz => (hbz z (hpts ▸ hz)).2
  have hfld : restrictField V' G = shift (coordField V' (localCoord f) a (chi (dual p.K)) (plane p x W)) m := by
    have h3 := N72_6Fin.Hlr.field_walk (G := passageField p x f a) c1 c2 c3 hpi c4 ha.1 rfl hVH hV'V (hWp.subset.trans hBH) (hBi.mono hWp.subset) hmW
    rw [N21_2Fin.shift_zero] at h3
    rw [← h3, ← N28_2Fin.restrict_restrict hV'V hVH, hres, N29_12Fin.restrict_shift hV'V, N28_2Fin.restrict_restrict hV'V hVH]
  -- the inverse clock
  have him : κ '' Icc q w = Icc l r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨o, ho, rfl⟩
      exact ⟨k3 ▸ k2.monotoneOn (left_mem_Icc.2 hqw.le) ho ho.1, k4 ▸ k2.monotoneOn ho (right_mem_Icc.2 hqw.le) ho.2⟩
    · have := intermediate_value_Icc hqw.le k1; rwa [k3, k4] at this
  set σ := Function.invFunOn κ (Icc q w) with hσ
  have s1 : ∀ y ∈ Icc l r, σ y ∈ Icc q w ∧ κ (σ y) = y := fun y hy => by
    rw [← him] at hy; exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have s2 : ContinuousOn σ (Icc l r) := by rw [← him]; exact N66_1Fin.cont_inv isCompact_Icc k1 k2.injOn
  have s3 : StrictMonoOn σ (Icc l r) := fun y hy y' hy' h => (k2.lt_iff_lt (s1 y hy).1 (s1 y' hy').1).1 (by rwa [(s1 y hy).2, (s1 y' hy').2])
  have s4 : σ (κ v) = v := k2.injOn.leftInvOn_invFunOn hvI
  have s5 : ∀ y ∈ Ioo l r, σ y ∈ Ioo q w := fun y hy => by
    obtain ⟨a1, a2⟩ := s1 y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne a1.1 fun h => ?_, lt_of_le_of_ne a1.2 fun h => ?_⟩
    · rw [← h, k3] at a2; exact hy.1.ne a2
    · rw [h, k4] at a2; exact hy.2.ne' a2
  have hRc : ContinuousAt (pl R) v := (N59_2Fin.continuousAt_value' (hne v hv)).comp (N17_2Window.continuous_run R).continuousAt
  have hσc : ContinuousAt σ (κ v) := s2.continuousAt (Icc_mem_nhds ht.1 ht.2)
  set I := {s | s ∈ Ioo l r ∧ pl R (σ s) ∈ points V'} with hI
  have hIn : I ∈ 𝓝 (κ v) := by
    have h3 : ContinuousAt (fun s => pl R (σ s)) (κ v) := ContinuousAt.comp (g := pl R) (by rw [s4]; exact hRc) hσc
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, h3.eventually (show points V' ∈ 𝓝 (pl R (σ (κ v))) by rw [s4, e2', hpts]; exact ball_mem_nhds _ hρ)] with s h4 h5 using ⟨h4, h5⟩
  have hsub01 : ∀ s ∈ Ioo l r, s ∈ Ioo (0 : ℝ) 1 := fun s hs => ⟨hl.trans hs.1, hs.2.trans hr⟩
  have D : Carries (dual p.K) m (points V') (localCoord f) T (reoff (cp B α) (-(θ - π) * chi (dual p.K) - m)) (reoff (cp R β) (-(θ - π) * chi (dual p.K))) I σ := by
    refine ⟨fun s hs => hsub01 s hs.1, fun s hs => ?_, s3.mono fun s hs => Ioo_subset_Icc_self hs.1, s2.mono fun s hs => Ioo_subset_Icc_self hs.1, fun s hs => ⟨hs.2, ?_⟩, fun s hs s' hs' hss => ?_⟩
    · exact ⟨hq0.trans_lt (s5 s hs.1).1, (s5 s hs.1).2.trans_le hw.2⟩
    · show localCoord f (pl R (σ s)) = pl B s
      rw [hco _ (s5 s hs.1), (s1 s (Ioo_subset_Icc_self hs.1)).2]
    · have h3 := hturn (σ s) (s5 s hs.1) (σ s') ⟨s3 (Ioo_subset_Icc_self hs.1) (Ioo_subset_Icc_self hs'.1) hss, (s5 s' hs'.1).2⟩ (hV'H hs.2) (hV'H hs'.2)
      rw [(s1 s (Ioo_subset_Icc_self hs.1)).2, (s1 s' (Ioo_subset_Icc_self hs'.1)).2] at h3
      show -(θ - π) * chi (dual p.K) - m + m + chi (dual p.K) * α s s' = -(θ - π) * chi (dual p.K) + chi (dual p.K) * (β (σ s) (σ s') + T (pl R (σ s)) (pl R (σ s')))
      rw [h3]; ring
  have hTV := N27_4Fin.PairLift.mono' hT hV'H
  refine ⟨W, hWp.subset.trans hBH, hBi.mono hWp.subset, by rw [hWp]; exact mem_ball_self hδ, ?_, ?_⟩
  · exact banked_carry (V := V') (W := hWin) (O := W) hV'H (c2.mono hV'H) (c4.mono hV'H) hmW (ha.1.mono hV'H) hTV (fun z hz => hdg z (hV'H hz)) hfld D hIn s4 hb0
  · obtain ⟨σ', r', Φ, L, α', ρ', S, hS⟩ := N66_1Fin.sided_carry V'.isOpen (c2.mono hV'H) (c4.mono hV'H) hmW hTV (fun z hz => hdg z (hV'H hz)) D hIn s4
      (hs0.reoff (-(θ - π) * chi (dual p.K)))
    exact ⟨σ', r', Φ, L, α', ρ', N66_1Fin.reoff_chart S 0, hS⟩

end Run

open Run N72_6Fin.Hlr in
/-- **The constant of a walk is determined by the bank.** -/
theorem Inn.runUniq : Inn.RunUniq := by
  intro p hp
  refine ⟨runWalk (dual p.K), run_full hp.1.1, fun x B hBs hBc θ E hE hEh m m' l r l' r' hl hr hl' hr' h h' t ht ht' htE => ?_⟩
  obtain ⟨b0, b1, b2⟩ := hBc
  have hB : Arc0 B := ⟨hBs, b0, b2, fun t ht e => ht.2.ne (hBs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans b1.symm))⟩
  have hcal := h
  obtain ⟨U, f, a, b, u, O, V, G, -, -, -, -, -, -, -, -, -, -, -, -, -, n, -, -, c, -, q, -, w, -, -, -, -, -, α, β, hα, -⟩ := hcal
  obtain ⟨N, hN, h1⟩ := run_hgt hB hα hl.1 hr.1 hr.2 h
  obtain ⟨N', hN', h2⟩ := run_hgt hB hα hl'.1 hr'.1 hr'.2 h'
  -- a common time which is good for both walks
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Ioo l r ∧ s ∈ Ioo l' r' ∧ B.run s ∈ E := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, Ioo_mem_nhds ht'.1 ht'.2, (N17_2Window.continuous_run B).continuousAt.eventually (hE.mem_nhds htE)] with s a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 hev
  rw [Real.ball_eq_Ioo] at h3
  obtain ⟨s, hs, hsN⟩ := exists_off (show t - ε < t + ε by linarith) (hN.union hN')
  obtain ⟨a1, a2, a3⟩ := h3 s hs
  obtain ⟨W, c1, c2, c3, c4, c5⟩ := h1 s a1 (fun h => hsN (Or.inl h)) a3
  obtain ⟨W', d1, d2, d3, d4, d5⟩ := h2 s a2 (fun h => hsN (Or.inr h)) a3
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hl.1.trans a1.1, a1.2.trans hr.2⟩
  have e1 := banked_restr (W' := W ⊓ W') inf_le_left c4
  have e2 := banked_restr (W' := W ⊓ W') inf_le_right d4
  rw [plane_restr c1 c2 inf_le_left] at e1
  rw [plane_restr d1 d2 inf_le_right] at e2
  have e3 := sided_restr (W ⊓ W').isOpen ((N72_6Fin.Car.arc_cont hB).continuousAt (Ico_mem_nhds hs1.1 hs1.2)) hs1 ⟨c3, d3⟩ c5
  linarith [off_eq e1 e2 e3]

end IGBlueprint.Lib.N72_8Fin
