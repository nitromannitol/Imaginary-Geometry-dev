import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_2Clock

/-!
# Node 11.4: curves close to a model follow it through a box

`H` are coordinates of the plane and the model `m` runs, for the parameters in `[α, β]`, along the real line of
these coordinates, meeting the disc of radius ten nowhere else.  Every curve close enough to `m` follows the
same interval of the real line, with an error as small as wished, and enters the disc of radius eight nowhere
else.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric OnePoint

namespace IGBlueprint.Lib.N11_4Tr
attribute [local irreducible] sdist
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.CurveRepMeasurable

/-- A distance below `η` between two curves gives an order preserving matching of their clocks. -/
theorem exists_matching {d m : Curve} {η : ℝ} (h : dist d m < η) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u, sdist (d.rep u) (m.rep (e u)) < η := by
  have h' : matchCost d.rep m.rep < η := by
    rw [← dist_ofRaw, ofRaw_rep, ofRaw_rep]
    exact h
  unfold matchCost at h'
  have hne : {r | ∃ e : unitInterval ≃o unitInterval,
      r = sSup (range fun u => sdist (d.rep u) (m.rep (e u)))}.Nonempty :=
    ⟨_, OrderIso.refl _, rfl⟩
  obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne h'
  refine ⟨e, fun u => lt_of_le_of_lt (le_csSup ?_ (mem_range_self u)) hr⟩
  have hc : Continuous fun u => sdist (d.rep u) (m.rep (e u)) :=
    continuous_sdist.comp (d.rep.continuous.prodMk (m.rep.continuous.comp e.continuous))
  exact (isCompact_range hc).bddAbove

/-- Points of the sphere near a point of the box have coordinates near its coordinates. -/
theorem near_coord (H : ℂ ≃ₜ ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z ∈ closedBall (0 : ℂ) 10, ∀ q : Sph, sdist (pt (H z)) q < η →
      ∃ ζ, q = pt (H ζ) ∧ ‖ζ - z‖ < ε := by
  have hopen : IsOpen {p : ℂ × Sph | ∃ ζ, p.2 = pt (H ζ) ∧ ‖ζ - p.1‖ < ε} := by
    have he : IsOpenEmbedding (fun ζ => pt (H ζ)) :=
      OnePoint.isOpenEmbedding_coe.comp H.isOpenEmbedding
    have hm : IsOpenMap (Prod.map (id : ℂ → ℂ) fun ζ => pt (H ζ)) := IsOpenMap.id.prodMap he.isOpenMap
    have : {p : ℂ × Sph | ∃ ζ, p.2 = pt (H ζ) ∧ ‖ζ - p.1‖ < ε} =
        Prod.map (id : ℂ → ℂ) (fun ζ => pt (H ζ)) '' {p : ℂ × ℂ | ‖p.2 - p.1‖ < ε} := by
      ext ⟨z, q⟩
      constructor
      · rintro ⟨ζ, rfl, h⟩
        exact ⟨(z, ζ), h, rfl⟩
      · rintro ⟨⟨z', ζ⟩, h, he⟩
        simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨ζ, rfl, h⟩
    rw [this]
    exact hm _ (isOpen_lt (continuous_snd.sub continuous_fst).norm continuous_const)
  set P : Set (ℂ × Sph) := closedBall (0 : ℂ) 10 ×ˢ univ ∩
    {p | ∃ ζ, p.2 = pt (H ζ) ∧ ‖ζ - p.1‖ < ε}ᶜ with hP
  have hPc : IsCompact P :=
    ((isCompact_closedBall _ _).prod isCompact_univ).inter_right hopen.isClosed_compl
  have hf : Continuous fun p : ℂ × Sph => sdist (pt (H p.1)) p.2 :=
    continuous_sdist.comp
      ((OnePoint.continuous_coe.comp (H.continuous.comp continuous_fst)).prodMk continuous_snd)
  have hpos : ∀ p ∈ P, 0 < sdist (pt (H p.1)) p.2 := by
    intro p hp
    have h1 : 0 ≤ sdist (pt (H p.1)) p.2 := N1_2.sdist_nonneg _ _
    refine h1.lt_of_ne fun h => hp.2 ⟨p.1, ?_, by simpa using hε⟩
    exact (N1_2.eq_of_sdist_eq_zero h.symm).symm
  obtain ⟨η, hη, hle⟩ := hPc.exists_forall_le' hf.continuousOn hpos
  refine ⟨η, hη, fun z hz q hq => by_contra fun hc => ?_⟩
  exact absurd (hle (z, q) ⟨⟨hz, mem_univ _⟩, hc⟩) (not_le.2 hq)

/-- **Curves close to a model follow it.** -/
theorem near_track (H : ℂ ≃ₜ ℂ) {σ : ℝ → ℝ} {α β : ℝ} (hsub : Icc α β ⊆ Icc (-10) 10)
    (hσm : StrictMonoOn σ (Icc α β)) (hσc : ContinuousOn σ (Icc α β))
    (hσI : MapsTo σ (Icc α β) unitInterval) {m : Curve}
    (hm : ∀ x ∈ Icc α β, m.run (σ x) = pt (H x))
    (honly : ∀ s ∈ unitInterval, m.run s ∈ (fun z => pt (H z)) '' closedBall (0 : ℂ) 10 →
      ∃ x ∈ Icc α β, s = σ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ d : Curve, dist d m < η → ∃ τ : ℝ → ℝ, StrictMonoOn τ (Icc α β) ∧
      ContinuousOn τ (Icc α β) ∧ MapsTo τ (Icc α β) unitInterval ∧
      (∀ x ∈ Icc α β, ∃ ζ, d.run (τ x) = pt (H ζ) ∧ ‖ζ - x‖ < ε) ∧
      ∀ t ∈ unitInterval, ∀ ζ ∈ closedBall (0 : ℂ) 8, d.run t = pt (H ζ) →
        ∃ x ∈ Icc α β, t = τ x ∧ ‖ζ - x‖ < ε := by
  obtain ⟨η, hη, hnear⟩ := near_coord H (lt_min hε one_pos)
  refine ⟨η, hη, fun d hd => ?_⟩
  obtain ⟨e, he⟩ := exists_matching hd
  set τ : ℝ → ℝ := fun x => (e.symm (projIcc (0 : ℝ) 1 zero_le_one (σ x)) : ℝ) with hτ
  have hrun : ∀ (c : Curve) (u : unitInterval), c.run u = c.rep u := fun c u => dif_pos u.2
  have hτval : ∀ x (hx : x ∈ Icc α β), e ⟨τ x, (e.symm _).2⟩ = ⟨σ x, hσI hx⟩ := by
    intro x hx
    show e (e.symm (projIcc (0 : ℝ) 1 zero_le_one (σ x))) = _
    rw [e.apply_symm_apply, projIcc_of_mem zero_le_one (hσI hx)]
  have hx10 : ∀ x ∈ Icc α β, (x : ℂ) ∈ closedBall (0 : ℂ) 10 := by
    intro x hx
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 (hsub hx)
  refine ⟨τ, ?_, ?_, fun x _ => (e.symm _).2, ?_, ?_⟩
  · intro x hx y hy hxy
    refine e.symm.strictMono ?_
    rw [projIcc_of_mem zero_le_one (hσI hx), projIcc_of_mem zero_le_one (hσI hy)]
    exact hσm hx hy hxy
  · exact continuous_subtype_val.comp_continuousOn
      ((e.symm.continuous.comp continuous_projIcc).comp_continuousOn hσc)
  · intro x hx
    have h := he ⟨τ x, (e.symm _).2⟩
    rw [hτval x hx, ← hrun d, ← hrun m] at h
    change sdist (d.run (τ x)) (m.run (σ x)) < η at h
    rw [hm x hx, sdist_comm] at h
    obtain ⟨ζ, hζ, hb⟩ := hnear x (hx10 x hx) _ h
    exact ⟨ζ, hζ, hb.trans_le (min_le_left _ _)⟩
  · intro t ht ζ hζ hdt
    have h := he ⟨t, ht⟩
    rw [← hrun d, ← hrun m] at h
    change sdist (d.run t) (m.run (e ⟨t, ht⟩ : ℝ)) < η at h
    rw [hdt] at h
    rw [mem_closedBall_zero_iff] at hζ
    obtain ⟨ζ', hζ', hb⟩ := hnear ζ (mem_closedBall_zero_iff.2 (by linarith)) _ h
    have hb1 : ‖ζ' - ζ‖ < 1 := hb.trans_le (min_le_right _ _)
    have h9 : ‖ζ'‖ ≤ 10 := by
      have := norm_le_norm_add_norm_sub' ζ' ζ
      linarith
    obtain ⟨x, hx, hux⟩ := honly (e ⟨t, ht⟩ : ℝ) (e ⟨t, ht⟩).2
      ⟨ζ', mem_closedBall_zero_iff.2 h9, hζ'.symm⟩
    have hxζ : ζ' = x := by
      have h1 : m.run (σ x) = pt (H ζ') := by rw [← hux]; exact hζ'
      rw [hm x hx] at h1
      exact (H.injective (OnePoint.coe_injective h1)).symm
    refine ⟨x, hx, ?_, ?_⟩
    · have h1 : e ⟨t, ht⟩ = ⟨σ x, hσI hx⟩ := Subtype.ext hux
      have h2 := e.injective (h1.trans (hτval x hx).symm)
      exact congrArg Subtype.val h2
    · rw [← hxζ, norm_sub_rev]
      exact hb.trans_le (min_le_left _ _)

end IGBlueprint.Lib.N11_4Tr
