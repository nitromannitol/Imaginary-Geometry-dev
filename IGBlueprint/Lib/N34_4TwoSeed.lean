import IGBlueprint.Lib.N34_4TwinGerm
import IGBlueprint.Lib.N28_4TwoSeedDefs
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N29_11FinContact
import IGBlueprint.Lib.N29_11Towers

/-! Node 34.4: the rule of a meeting of two flow lines from two seeds, at any two angles.

At a common point of the two lines there are two lines from other seeds which run through the same
points near it and are both fresh there (node 28.2, group L's `ae_twin`; below `8/3` the lines are
simple and serve themselves). The rule holds at such a contact (`ae_fresh_local2`), and it passes
back by `meet_of_germ`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N28_4 (Tame TwoSeedRule)

variable {k θ φ : ℝ} {F : WPField (sd k).r → PlaneRay}

private theorem seed_ray_offset (z : ℂ) (X : Ray) (k θ : ℝ) :
    (Passage.ray ⊤ z X k θ).offset = -θ * chi k := by
  change -θ * chi k - ((0 : ℤ) : ℝ) * (sd k).r = _
  push_cast; ring

/-- At the point `(s,t)` of the lines `x` and `y`, two passages with the same germs satisfy the
alternative of the meeting rule. -/
private def HelpedAt (k θ φ : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ a' b' : Passage, Tame a' ∧ Tame b' ∧ a'.offset = -θ * chi k ∧ b'.offset = -φ * chi k ∧
    ∃ ε > (0 : ℝ), ∃ σ τ : ℝ → ℝ,
      Fol x a'.pos (s - ε) (s + ε) σ ∧ Fol y b'.pos (t - ε) (t + ε) τ ∧
      (a'.sameIn b' (σ s) (τ t) →
        a'.matchedIn b' k (σ s) (τ t) ∧ a'.matchedOut b' k (σ s) (τ t)) ∧
      (¬ a'.sameIn b' (σ s) (τ t) → a'.rule b' k (σ s) (τ t))

/-- The alternative at the fresh contacts of the lines from two seeds. -/
private theorem ae_fresh_pair (h27 : N28_4Fin.Frozen27_5) (hk : flowing k)
    (hF : PlaneVersion (sd k) F)
    (θ φ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∃ a b : Passage, Tame a ∧ Tame b ∧ a.offset = -θ * chi k ∧
      b.offset = -φ * chi k ∧ a.pos = ln F θ z h ∧ b.pos = ln F φ w h ∧
      ∀ s t, Fr (ln F θ z h) s → Fr (ln F φ w h) t → ln F θ z h s = ln F φ w h t →
        (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
          (¬ a.sameIn b s t → a.rule b k s t) := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (fun H : PlaneField => H) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF φ w
  have tS := N29_11.ae_tame (b := Background.plane (sd k).r) (P := plaw (sd k))
    (h := fun H => H) hk (fits_plane hk) rfl hprob hid hS
  have tT := N29_11.ae_tame (b := Background.plane (sd k).r) (P := plaw (sd k))
    (h := fun H => H) hk (fits_plane hk) rfl hprob hid hT
  filter_upwards [N29_11Fin.ae_fresh_local2 h27 hk hF θ φ hS hS' hT hT', hS', hT', tS, tT,
    ae_ray hk hF θ z, ae_ray hk hF φ w] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ ta tb hx hy
  have hpa : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h := by
    rw [hi]; exact funext fun r => hx.pos_eq r
  have hpb : (Passage.fromRay ⊤ w (T h) (sd k) φ 0).pos = ln F φ w h := by
    rw [hj]; exact funext fun r => hy.pos_eq r
  refine ⟨_, _, ta, tb, seed_ray_offset _ _ _ _, seed_ray_offset _ _ _ _, hpa, hpb,
    fun s t hs ht hst => ?_⟩
  have hfr : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ w (T h) (sd k) φ 0) s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
    · rw [hpa, hpb]; exact hst
  obtain ⟨O, H, hrule⟩ := h1 s t hfr
  exact ⟨hrule.1, fun hn => (hrule.2.1 hn).2⟩

/-- Every common point is helped. -/
private theorem ae_helped (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ φ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, ln F θ z h s = ln F φ w h t →
      HelpedAt k θ φ (ln F θ z h) (ln F φ w h) s t := by
  rcases le_or_gt k (8/3) with hk' | hk'
  · filter_upwards [ae_fresh_pair h27 hk hF θ φ z w, ae_injective hk hk' hF θ z,
      ae_injective hk hk' hF φ w, ae_ray hk hF θ z, ae_ray hk hF φ w]
      with h ⟨a, b, ta, tb, oa, ob, pa, pb, H⟩ h2 h3 h4 h5 s t hst
    obtain ⟨m1, m2⟩ := H s t
      (fr_of_ridge (h4.ridge z) (h4.ne_seed s) fun r hr he => hr.ne (h2 he))
      (fr_of_ridge (h5.ridge w) (h5.ne_seed t) fun r hr he => hr.ne (h3 he)) hst
    exact ⟨a, b, ta, tb, oa, ob, 1, one_pos, id, id,
      ⟨continuousOn_id, strictMonoOn_id, fun r _ => by rw [pa]; rfl⟩,
      ⟨continuousOn_id, strictMonoOn_id, fun r _ => by rw [pb]; rfl⟩, m1, m2⟩
  · have hc : (sd k).ρ < avoid (sd k).q := by
      rw [rho_flow]
      show 2 - k < k / 2 - 2
      linarith
    have hG := (graph28_3 h27 h28 hk).1
    have hrep := (h28 (sd k) (good hk) hk.2 hc).1
    have hden := TopologicalSpace.denseRange_denseSeq ℂ
    have h1 := ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun j : ℕ =>
      ae_fresh_pair h27 hk hF θ φ (TopologicalSpace.denseSeq ℂ i + z)
        (TopologicalSpace.denseSeq ℂ j + w)
    filter_upwards [h1, ae_twin hk hG hF hrep θ hden z, ae_twin hk hG hF hrep φ hden w]
      with h h1 h2 h3 s t hst
    obtain ⟨i, u, hu, gu⟩ := h2 s
    obtain ⟨j, v, hv, gv⟩ := h3 t
    have huv := (gu.pos.trans hst).trans gv.pos.symm
    obtain ⟨a, b, ta, tb, oa, ob, pa, pb, H⟩ := h1 i j
    obtain ⟨m1, m2⟩ := H u v hu hv huv
    obtain ⟨e1, he1, σ, rfl, fσ⟩ := gu
    obtain ⟨e2, he2, τ, rfl, fτ⟩ := gv
    have s1 : Icc (s - min e1 e2) (s + min e1 e2) ⊆ Icc (s - e1) (s + e1) :=
      Icc_subset_Icc (by linarith [min_le_left e1 e2]) (by linarith [min_le_left e1 e2])
    have s2 : Icc (t - min e1 e2) (t + min e1 e2) ⊆ Icc (t - e2) (t + e2) :=
      Icc_subset_Icc (by linarith [min_le_right e1 e2]) (by linarith [min_le_right e1 e2])
    refine ⟨a, b, ta, tb, oa, ob, min e1 e2, lt_min he1 he2, σ, τ,
      ⟨fσ.cont.mono s1, fσ.mono.mono s1, fun r hr => ?_⟩,
      ⟨fτ.cont.mono s2, fτ.mono.mono s2, fun r hr => ?_⟩, m1, m2⟩
    · rw [pa]; exact fσ.pos r (s1 hr)
    · rw [pb]; exact fτ.pos r (s2 hr)

/-- **The rule of a meeting of two lines from two seeds, at any two angles.** -/
theorem two_seed_rule (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2)
    (hk : flowing k) (θ φ : ℝ) :
    TwoSeedRule k θ φ := by
  intro Ω _ b P h hfit hu hp hh z w X Y _ hX hY
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have tx := N29_11.ae_tame hk hfit hu hp hh hX
  have ty := N29_11.ae_tame hk hfit hu hp hh hY
  rcases N25_1Fin.bg_cases hfit with ⟨h1, -⟩ | ⟨-, rfl⟩
  · exact absurd hu h1
  have hh' : P.map h = plaw (sd k) := hh.2
  have hc := ae_helped h27 h28 hk hF θ φ z w
  have nx := ae_ray hk hF θ z
  have ny := ae_ray hk hF φ w
  rw [← hh'] at hc nx ny
  replace hc := ae_of_ae_map hh.1 hc
  replace nx := ae_of_ae_map hh.1 nx
  replace ny := ae_of_ae_map hh.1 ny
  filter_upwards [tx, ty, hc, nx, ny, sample_ray hk hF hh hX, sample_ray hk hF hh hY]
    with x ta tb H hx hy ⟨i, hi⟩ ⟨j, hj⟩
  refine ⟨ta, tb, fun s t hst => ?_⟩
  have hpa : (Passage.ray ⊤ z (X x) k θ).pos = ln F θ z (h x) := by
    rw [hi]; exact funext fun r => hx.pos_eq r
  have hpb : (Passage.ray ⊤ w (Y x) k φ).pos = ln F φ w (h x) := by
    rw [hj]; exact funext fun r => hy.pos_eq r
  obtain ⟨a', b', ta', tb', oa, ob, ε, hε, σ, τ, fσ, fτ, m1, m2⟩ :=
    H s t (by rw [← hpa, ← hpb]; exact hst)
  exact meet_of_germ ta tb ta' tb' hε fσ.cont fσ.mono (fun r hr => by rw [hpa]; exact fσ.pos r hr)
    fτ.cont fτ.mono (fun r hr => by rw [hpb]; exact fτ.pos r hr)
    ⟨0, by rw [oa, ob, seed_ray_offset, seed_ray_offset]; simp⟩ m1 m2

end IGBlueprint.Lib.N34_4
