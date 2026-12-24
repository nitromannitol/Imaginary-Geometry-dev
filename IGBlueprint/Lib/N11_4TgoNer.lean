import IGBlueprint.Lib.N11_4TgaSht

/-! # Node 11.4, `TrimGateStmt`: both gates are seen from the tip (for the clause `first`)

`Two.near` of `N11_4TgaSht` says that near the tip the chord lies in the part of the first gate, off a closed set `Z` which does not meet the gates and the crossing.
The crossing is the line from the foot of each gate to the tip, on both sides; so the same holds from each gate (`Two.near_from`), and the two parts are one (`Two.base_mem`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Scw (long)
open IGBlueprint.Lib.N11_4Sqo (rl rl_long adj real_cont)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

namespace Two
variable {d : ChordData} {c : ℝ} {N₀ : Set Sph} {A : Curve} {q G : Side → ℂ → Sph} {u v : Side → ℝ → ℝ} (W : Two d c N₀ A q G u v)
include W

/-- The base point of each gate, in the chart. -/
theorem base_at (s : Side) : G s ⟨-2, 1/2⟩ ∈ half ∧ G s ⟨-2, 1/2⟩ ∉ J G ∧ d.f (G s ⟨-2, 1/2⟩) = q s ⟨-2, 1/2⟩ :=
  ⟨(W.lf s).up _ (N11_4Scw.rect_inner mid_lo.1), W.off (N11_4Scw.rect_sub_long mid_lo.1) mid_lo.2.ne, (W.lf s).pic _ (N11_4Scw.rect_sub_long mid_lo.1)⟩

/-- **The tip is seen from each gate along the crossing.** -/
theorem near_from (s : Side) {Z : Set Sph} (hZ : IsClosed Z) (hG : Disjoint Z (q s '' withRails)) (hA : Disjoint Z (dilation c '' A.trace)) :
    ∀ᶠ w in 𝓝[half] (pt 0), d.f w ∈ connectedComponentIn (d.region \ (q .left '' transverse ∪ q .right '' transverse ∪ Z)) (q s ⟨-2, 1/2⟩) := by
  obtain ⟨h1, h2, h3⟩ := W.base_at s
  set K : Set Sph := J G ∪ (closure half ∩ d.f ⁻¹' Z) with hK
  have Kcl : IsClosed K := W.Jcl.union (W.ext.2.preimage_isClosed_of_isClosed isClosed_closure hZ)
  have m2 : (-2 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have offZ : ∀ z ∈ withRails, d.f (G s z) ∉ Z := fun z hz k =>
    disjoint_left.1 hG k ⟨z, hz, ((W.lf s).pic z (N11_4Scw.withRails_sub_long hz)).symm⟩
  have h4 : G s ⟨-2, 1/2⟩ ∉ K := fun k => k.elim h2 fun k => offZ _ (rect_sub mid_lo.1) k.2
  have e : connectedComponentIn (d.region \ (q .left '' transverse ∪ q .right '' transverse ∪ Z)) (q s ⟨-2, 1/2⟩) = d.f '' connectedComponentIn (half \ K) (G s ⟨-2, 1/2⟩) := by
    rw [← h3]
    exact img_comp W.ext W.sub (fun p hp => or_congr (W.J_iff hp) ⟨fun h => h.2, fun h => ⟨subset_closure hp, h⟩⟩) h1 h4
  rw [e]
  have u2 := (W.lf s).pos _ m2
  set E : Set Sph := (fun r : ℝ => realPt (s.sign * r)) '' Icc 0 (u s (-2)) with hE
  have EK : Disjoint E K := disjoint_left.2 (by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩ (k | k)
    · have pl := (W.lf .left).pos 0 m0
      have pr := (W.lf .right).pos 0 m0
      have ql := (W.lf .left).lt 0 m0 0 m0
      have qr := (W.lf .right).lt 0 m0 0 m0
      have u0 := (W.lf s).um m2 m0 (by norm_num)
      obtain ⟨t, k⟩ := W.J_real k
      cases s <;> cases t <;> simp only [Side.sign] at k <;> rcases k with k | k <;> linarith
    · exact disjoint_left.1 hA k.2 ((W.lf s).seg _ m2 r ⟨hr1, hr2⟩))
  set V : Set ℂ := {z | z.re = -2 ∧ z.im ∈ Ioo (0 : ℝ) 1} with hV
  have VL : V ⊆ rect := fun z hz => ⟨by rw [hz.1]; norm_num, hz.2⟩
  have Vc : IsPreconnected V := by
    have : V = Complex.reLm ⁻¹' {-2} ∩ Complex.imLm ⁻¹' Ioo 0 1 := by ext z; simp [hV]
    rw [this]; exact (((convex_singleton _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)).isPreconnected
  have hv : G s '' V ⊆ connectedComponentIn (half \ K) (G s ⟨-2, 1/2⟩) :=
    (Vc.image _ ((W.lf s).cont.mono (VL.trans N11_4Scw.rect_sub_long))).subset_connectedComponentIn ⟨_, ⟨rfl, by norm_num⟩, rfl⟩ (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(W.lf s).up z (N11_4Scw.rect_inner (VL hz)), fun k => k.elim (W.off (N11_4Scw.rect_sub_long (VL hz)) (by rw [hz.1]; norm_num)) fun k => offZ _ (rect_sub (VL hz)) k.2⟩)
  have ft := foot_cl (W.lf s).cont m2 (VL.trans N11_4Scw.rect_sub_long) (fun y hy => ⟨rfl, hy⟩) (!ori s)
  rw [(W.lf s).fa _ m2] at ft
  have := adj Kcl (isPreconnected_Icc.image _ (real_cont.comp (continuous_const.mul continuous_id)).continuousOn)
    (by rintro _ ⟨r, -, rfl⟩; exact realPt_mem _) EK
    (show realPt (s.sign * u s (-2)) ∈ E from ⟨_, ⟨u2.le, le_rfl⟩, rfl⟩) (closure_mono hv ft)
    (e' := pt 0) ⟨0, ⟨le_rfl, u2.le⟩, by simpa using realPt_zero⟩
  exact mem_of_superset this fun w hw => ⟨w, hw, rfl⟩

/-- **The base points of both gates lie in one part.** -/
theorem base_mem {Z : Set Sph} (hZ : IsClosed Z) (hG : ∀ s, Disjoint Z (q s '' withRails)) (hA : Disjoint Z (dilation c '' A.trace)) (s : Side) :
    q s ⟨-2, 1/2⟩ ∈ connectedComponentIn (d.region \ (q .left '' transverse ∪ q .right '' transverse ∪ Z)) (q .left ⟨-2, 1/2⟩) := by
  have : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (realPt_zero ▸ realPt_mem 0)
  obtain ⟨w, h1, h2⟩ := ((W.near_from s hZ (hG s) hA).and (W.near_from .left hZ (hG _) hA)).exists
  rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
  refine mem_connectedComponentIn ?_
  by_contra k
  rw [connectedComponentIn_eq_empty k] at h1
  exact h1

end Two

end IGBlueprint.Lib.N11_4Tga
