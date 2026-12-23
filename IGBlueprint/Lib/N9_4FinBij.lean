import IGBlueprint.Lib.N9_4FinCnjG

/-!
# Node 9.4: the reversal is a bijection of stationary laws

`stat_rev`: the reversal of a stationary law is stationary for the turned profile. `bij_rev`: the reversal is
a bijection of the stationary laws of a profile onto those of the turned profile.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {u : Wall} {M : Curve}

theorem flip_flip' (hu : u.valid) : u.flip.flip = u := by
  have h1 : u.flip.top = -u.bottom := by
    rw [top_eq, flip_eq hu, top_eq]
    simp only [List.map_map, Function.comp_def, List.map_reverse, List.sum_reverse]
    ring
  rw [flip_eq (flip_valid hu), h1, neg_neg]
  rw [flip_eq hu]
  obtain ⟨b, l⟩ := u
  simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, inv_inv]
  congr 1
  exact List.map_id _

theorem turned_valid (hp : p.valid) (h1 : p.one = none) : p.turned.valid :=
  ⟨fun s => flip_valid (hp.1 _), fun h => absurd (by show p.one.map Side.opp = none; rw [h1]; rfl) h⟩

theorem turned_one (h1 : p.one = none) : p.turned.one = none := by
  show p.one.map Side.opp = none
  rw [h1]; rfl

theorem turned_turned (hp : p.valid) (h1 : p.one = none) : p.turned.turned = p := by
  obtain ⟨w, o, r⟩ := p
  have h2 : o = none := h1
  subst h2
  show (⟨fun s => ((w s.opp.opp).flip).flip, _, _⟩ : Profile) = _
  congr 1
  funext s
  rw [opp2]
  exact flip_flip' (hp.1 s)

/-- The exchange of the ends of a pair of shields. -/
def tau (S : Shields) : Shields := (changeEnds S.2, changeEnds S.1)

theorem measurable_tau : Measurable tau :=
  (N17_2Rev.measurable_changeEnds.comp measurable_snd).prodMk (N17_2Rev.measurable_changeEnds.comp measurable_fst)

/-- The redraw is measurable in the shields of a fixed path. -/
theorem rd_aemS (hk : ordinary k) {P : Measure Shields} (hP : ∀ᵐ S ∂P, (M, S) ∈ GP) : AEMeasurable (rd k) P :=
  aem_of_weak (G := {S : Shields | (M, S) ∈ GP}) (κ := rd k) (fun S hS => rd_prob hk (z := (M, S)) hS)
    (fun x _ hx ha hl _ hg => by
      obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
      exact rd_tendsto hk (z := fun n => (M, x n)) hx ha (tendsto_const_nhds.prodMk_nhds hl) hK.continuous hC) hP

/-- **The shields of the reversed path are the reversed shields.** -/
theorem shields_turned (h74 : H74) (h65 : H65) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none)
    (hM : Middle M) : (wk k p.turned (changeEnds M)).map shields = ((wk k p M).map shields).map tau := by
  have hm := N17_2Rev.measurable_changeEnds
  have hM' := middle_ends hM
  have := (shl_facts hk (hp.1 .left) .left hM).1
  have := (shl_facts hk (hp.1 .right) .right hM).1
  have e1 : (shieldLaw k .left (p.wall .left) M).map changeEnds =
      shieldLaw k .right (p.wall .left).flip (changeEnds M) := ss_all h74 h65 hk (hp.1 .left) hM
  have e2 : (shieldLaw k .right (p.wall .right) M).map changeEnds =
      shieldLaw k .left (p.wall .right).flip (changeEnds M) := by
    have h := ss_all h74 h65 hk (flip_valid (hp.1 .right)) hM'
    unfold Ss at h
    rw [flip_flip' (hp.1 .right), N6_5Fin.changeEnds_invol] at h
    rw [← h, Measure.map_map hm hm, show changeEnds ∘ changeEnds = id from funext N6_5Fin.changeEnds_invol,
      Measure.map_id]
  rw [wk_shields (turned_valid hp h1) hk hM', wk_shields hp hk hM]
  change (shieldLaw k .left (p.wall .right).flip (changeEnds M)).prod
    (shieldLaw k .right (p.wall .left).flip (changeEnds M)) = _
  rw [← e1, ← e2, Measure.map_prod_map _ _ hm hm, ← Measure.prod_swap, Measure.map_map (hm.prodMap hm) measurable_swap]
  rfl

/-- **The reversal of a stationary law.** -/
theorem stat_rev (h74 : H74) (h65 : H65) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {μ : Measure Curve}
    (h : p.stationary k μ) : p.turned.stationary k (reverseLaw μ) := by
  have H := fam hk
  have hp' := turned_valid hp h1
  have hm := N17_2Rev.measurable_changeEnds
  obtain ⟨hμ, hmid, hst⟩ := (stat_iff hk H hp h1).1 h
  refine (stat_iff hk H hp' (turned_one h1)).2
    ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ,
      (ae_map_iff hm.aemeasurable measurableSet_middle).2 (hmid.mono fun M hM => middle_ends hM), fun F hF => ?_⟩
  have key : ∀ f : Curve → ℝ≥0∞, ∫⁻ c, f c ∂reverseLaw μ = ∫⁻ c, f (changeEnds c) ∂μ := fun f =>
    lintegral_map_equiv f endsE
  rw [key, key]
  refine (hst (fun c => F (changeEnds c)) (hF.comp hm)).trans ?_
  refine lintegral_congr_ae (hmid.mono fun M hM => ?_)
  have hM' := middle_ends hM
  set Ψ : Shields → ℝ≥0∞ := fun S => ∫⁻ c, F c ∂rd k S with hΨ
  have hs := measurable_shields
  have hgp : ∀ᵐ S ∂(wk k p.turned (changeEnds M)).map shields, (changeEnds M, S) ∈ GP :=
    (ae_map_iff hs.aemeasurable (measurableSet_gp.preimage measurable_prodMk_left)).2 (wk_safe H hp' hM')
  have a1 : AEMeasurable Ψ ((wk k p.turned (changeEnds M)).map shields) :=
    (Measure.measurable_lintegral hF).comp_aemeasurable (rd_aemS hk hgp)
  have a2 : AEMeasurable Ψ (((wk k p M).map shields).map tau) := by rwa [← shields_turned h74 h65 hk hp h1 hM]
  show ∫⁻ W, ∫⁻ c, F (changeEnds c) ∂rd k (shields W) ∂wk k p M = ∫⁻ W, Ψ (shields W) ∂wk k p.turned (changeEnds M)
  rw [← lintegral_map' a1 hs.aemeasurable, shields_turned h74 h65 hk hp h1 hM, lintegral_map' a2 measurable_tau.aemeasurable,
    lintegral_map' (f := fun S => Ψ (tau S)) (a2.comp_measurable measurable_tau) hs.aemeasurable]
  refine lintegral_congr_ae ((wk_safe H hp hM).mono fun W hW => ?_)
  show ∫⁻ c, F (changeEnds c) ∂rd k (shields W) = ∫⁻ c, F c ∂rd k (tau (shields W))
  have e := rd_rev hk hW
  rw [show rd k (tau (shields W)) = (rd k (shields W)).map changeEnds from e.symm, lintegral_map hF hm]

theorem reverse_invol (μ : Measure Curve) : reverseLaw (reverseLaw μ) = μ := by
  have hm := N17_2Rev.measurable_changeEnds
  unfold reverseLaw
  rw [Measure.map_map hm hm, show changeEnds ∘ changeEnds = id from funext N6_5Fin.changeEnds_invol, Measure.map_id]

/-- **The reversal is a bijection of the stationary laws.** -/
theorem bij_rev (h74 : H74) (h65 : H65) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) :
    BijOn reverseLaw {μ | p.stationary k μ} {ν | p.turned.stationary k ν} := by
  refine ⟨fun μ h => stat_rev h74 h65 hk hp h1 h, fun μ _ ν _ h => ?_, fun ν h => ⟨reverseLaw ν, ?_, reverse_invol ν⟩⟩
  · rw [← reverse_invol μ, h, reverse_invol]
  · have := stat_rev h74 h65 hk (turned_valid hp h1) (turned_one h1) h
    rwa [turned_turned hp h1] at this

end IGBlueprint.Lib.N9_4Fin
