import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N72_8FinDefs
import IGBlueprint.Lib.N72_6FinCarClk
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 72.8: `SeenP` is `Seen`

`ClearP` lets a real point near the piece go to the part `[0, l]` of the curve, where `l` is the START of the piece. This part is closed and the piece meets it only at its first
point. So the points which go there can be taken out of the open set `O`, and what is left is a clear walk: `ClearP.clear`, `seenP_iff`.

So `ClearP` allows nothing new. A real point close to the contact `y` of the walk with `X t` can go only to points of `X` close to `X t`, not to `X [0, l]` with `l < t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_6Fin (Clear)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {θ : ℝ} {B : Curve} {l r : ℝ}

/-- **Tests of walks which stay in the closed half-plane and are simple if they move.** It is asked only for plans which end with turns of one angle. -/
def Mvs (k : ℝ) (S : WalkTests) : Prop := ∀ (b : Steps) (u : BoundaryPlan), ∀ G ∈ S b u, ∀ n < u.length, ∀ θ : ℝ, (∀ i ∈ u.drop n, i.θ = θ) →
  (Outward.result k b u G).state.past.trace ⊆ closure half ∧
    ((∃ v ∈ Icc (0 : ℝ) 1, (Outward.result k b u G).state.past.run v ≠ (Outward.result k b u G).state.past.run 0) → (Outward.result k b u G).state.past.Simple)

/-- The window `V` without a closed set. -/
def cutWin (V : Window) (K : Set Sph) (hK : IsClosed K) : Window :=
  ⟨points V ∩ (fun z => pt z) ⁻¹' Kᶜ, V.isOpen.inter (hK.isOpen_compl.preimage OnePoint.continuous_coe)⟩

theorem cutWin_sphere (V : Window) (K : Set Sph) (hK : IsClosed K) : onSphere (cutWin V K hK) = onSphere V ∩ Kᶜ := by
  ext P
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨z, h1, rfl⟩, h2⟩
  · rintro ⟨⟨z, h1, rfl⟩, h2⟩; exact ⟨z, ⟨h1, h2⟩, rfl⟩

/-- **A walk of `ClearP` is clear on each shorter piece**, with the same right end. -/
theorem ClearP.clear (hB : B.Simple) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hs : Mvs (dual p.K) S)
    (h : ClearP p S x θ B l r) : ∃ m ∈ Ioo l r, ∀ l' ∈ Ioo l m, Clear p S x θ B l' r := by
  obtain ⟨U, f, a, b, u, O, V, G, hf, hU, hUi, ha, hb, hu, hbu, hval, hmark, hre, hO, hV, hG, hres, n, hn, hθ, c, hc, q, hq, w, hw, hRC, hsub, he, hcal⟩ := h
  obtain ⟨g4, g1⟩ := hs b u G hG n hn _ hθ
  set R := (Outward.result (dual p.K) b u G).state.past with hRd
  have hq0 : 0 ≤ q := hc.1.trans hq.1
  have hsR : (R.part q w).trace ⊆ closure half := by
    rw [N15_1.trace_part R hq0 hw.1 hw.2]; rintro _ ⟨v, hv, rfl⟩; exact g4 ⟨v, ⟨hq0.trans hv.1, hv.2.trans hw.2⟩, rfl⟩
  have hfc : ContinuousOn f (R.part q w).trace := hf.1.2.mono hsR
  have hR : R.Simple := by
    refine g1 ?_
    by_contra hn
    push Not at hn
    have h1 : f '' (R.part q w).trace = B.run '' Icc l r := by
      rw [← N67_1Fin.trace_map' hfc, he, N15_1.trace_part _ hl hlr.le hr]
    have h2 : ∀ y ∈ B.run '' Icc l r, y = f (R.run 0) := by
      rw [← h1, N15_1.trace_part R hq0 hw.1 hw.2]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [hn v ⟨hq0.trans hv.1, hv.2.trans hw.2⟩]
    exact hlr.ne (hB ⟨hl, hlr.le.trans hr⟩ ⟨hl.trans hlr.le, hr⟩
      ((h2 _ ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩).trans (h2 _ ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩).symm))
  obtain ⟨hqw, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock hR hB hq0 hw.1 hw.2 hl hlr hr hfc he
  obtain ⟨α, β, hα, hβ, t₀, ht₀, v₀, hv₀, e₀, hc₀⟩ := hcal
  have hκ : ∀ v ∈ Icc q w, κ v ∈ Icc l r := fun v hv =>
    ⟨k3 ▸ k2 ⟨le_rfl, hqw.le⟩ hv hv.1, k4 ▸ k2 hv ⟨hqw.le, le_rfl⟩ hv.2⟩
  have i01 : ∀ {s : ℝ}, s ∈ Icc l r → s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨hl.trans hs.1, hs.2.trans hr⟩
  have hκ₀ : κ v₀ = t₀ := hB (i01 (hκ v₀ (Ioo_subset_Icc_self hv₀))) (i01 (Ioo_subset_Icc_self ht₀)) ((k5 v₀ (Ioo_subset_Icc_self hv₀)).trans e₀)
  refine ⟨t₀, ht₀, fun l' hl' => ?_⟩
  -- the later start
  obtain ⟨q', hq', e'⟩ := intermediate_value_Icc hv₀.1.le (k1.mono (Icc_subset_Icc le_rfl hv₀.2.le)) (show l' ∈ Icc (κ q) (κ v₀) by
    rw [k3, hκ₀]; exact Ioo_subset_Icc_self hl')
  have hq1 : q < q' := lt_of_le_of_ne hq'.1 fun h => by rw [← h, k3] at e'; exact hl'.1.ne e'
  have hq2 : q' < v₀ := lt_of_le_of_ne hq'.2 fun h => by rw [h, hκ₀] at e'; exact hl'.2.ne e'.symm
  have hqw' : q' ≤ w := (hq2.trans hv₀.2).le
  have hs' : Icc q' w ⊆ Icc q w := Icc_subset_Icc hq1.le le_rfl
  -- the points which go to the past
  have cB : IsClosed (B.part 0 l).trace := by
    rw [N15_1.trace_part B le_rfl hl (hlr.le.trans hr)]; exact (isCompact_Icc.image (N17_2Window.continuous_run B)).isClosed
  set K : Set Sph := closure half ∩ f ⁻¹' (B.part 0 l).trace with hKd
  have hK : IsClosed K := hf.1.2.preimage_isClosed_of_isClosed isClosed_closure cB
  have hreal : ∀ y : ℝ, realPt y ∈ closure half := fun y => N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 (by simp))
  have hle : cutWin V K hK ≤ V := fun z hz => hz.1
  refine ⟨U, f, a, b, u, O ∩ Kᶜ, cutWin V K hK, G, hf, hU, hUi, ha, hb, hu, hbu, hval, hmark, fun y hy => ?_, hO.inter hK.isOpen_compl, ?_, hG, ?_, n, hn, hθ,
    c, hc, q', ⟨hq.1.trans hq1.le, hqw'.trans hw.2⟩, w, ⟨hqw', hw.2⟩, hRC, ?_, ?_, α, β, hα, hβ, t₀, ⟨hl'.2, ht₀.2⟩, v₀, ⟨hq2, hv₀.2⟩, e₀, hc₀⟩
  · exact (hre y hy.1).resolve_right fun h => hy.2 ⟨hreal y, h⟩
  · rw [cutWin_sphere, hV]; ext P; simp only [mem_inter_iff]; tauto
  · have e1 := congrArg (restrictField (cutWin V K hK)) hres
    have hVH : V ≤ hWin := fun z hz => by
      have h5 : pt z ∈ O ∩ half := by rw [← hV]; exact mem_image_of_mem _ hz
      obtain ⟨z', h6, h7⟩ := h5.2
      exact OnePoint.coe_injective h7 ▸ h6
    rwa [N21_2.restrictField_trans hle hVH, N21_2.restrictField_trans hle hVH] at e1
  · rw [N15_1.trace_part R (hq0.trans hq1.le) hqw' hw.2]
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hsub (by rw [N15_1.trace_part R hq0 hw.1 hw.2]; exact ⟨v, hs' hv, rfl⟩), fun h => ?_⟩
    have h1 := h.2
    rw [mem_preimage, ← k5 v (hs' hv), N15_1.trace_part B le_rfl hl (hlr.le.trans hr)] at h1
    obtain ⟨m, hm, h2⟩ := h1
    have h3 := hB ⟨hm.1, hm.2.trans (hlr.le.trans hr)⟩ (i01 (hκ v (hs' hv))) h2
    have h4 := k2 ⟨hq1.le, hqw'⟩ (hs' hv) hv.1
    rw [e'] at h4
    linarith [hm.2, hl'.1]
  · rw [N60_4Fin.part_map (hq0.trans hq1.le) hqw' hw.2 (hf.1.2.mono g4), ← e']
    have h1 := N47_2Fin.part_of (d := B) (G := fun v => f (R.run v)) hqw' (k1.mono hs') (k2.mono hs') fun v hv => k5 v (hs' hv)
    rw [k4] at h1
    exact h1.symm

/-- **At every inner time `SeenP` is `Seen`.** -/
theorem seenP_iff {s : Side} {X : Curve} (hX : X.Simple) (hs : Mvs (dual p.K) S) {t : ℝ} : SeenP p S x s X t ↔ Seen p S x s X t := by
  constructor
  · rintro ⟨l, hl, r, hr, h⟩
    obtain ⟨m, hm, h1⟩ := h.clear hX hl.1.le (hl.2.trans hr.1) hr.2.le hs
    obtain ⟨l', h2, h3⟩ := exists_between (lt_min hm.1 hl.2)
    exact ⟨l', ⟨hl.1.trans h2, h3.trans_le (min_le_right _ _)⟩, r, hr, h1 l' ⟨h2, h3.trans_le (min_le_left _ _)⟩⟩
  · rintro ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, q⟩
    exact ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, fun y hy => Or.inl (p10 y hy), q⟩

end IGBlueprint.Lib.N72_8Fin
