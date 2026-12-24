import IGBlueprint.Lib.N11_4ArvLft

/-!
# Node 11.4, the arrival: the later path does not reach the core (`CutStepA`)

The part of the cut of the chord which is not cut out of the alternative domain lies on the later path, since in the
window the flanks run along the line. Near the tip the two domains agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r : Side → ℝ} {k : Key} {a : ChordData} {b ℓ : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

theorem compl_half_arrCut (x : ArrChord) {p : Sph} (h : p ∉ half) : p ∈ arrCut J .free x := by
  obtain ⟨q, rfl⟩ := (arrShift J .free x).surjective p
  exact mem_image_of_mem _ (Or.inl fun hq => h ((dilationHomeo_mem_half (Real.exp_pos _) q).2 hq))

theorem path_arrCut (x : ArrChord) : arrPath J .free x ⊆ arrCut J .free x :=
  image_mono fun _ h => Or.inr (Or.inr h)

/-- Beyond the cut of the key a chord is cut only by the later path. -/
theorem arrCut_sdiff (S : SlitChord J x) : arrCut J .free x \ acut J (x.key J .free) ⊆ arrPath J .free x \ (x.key J .free).2.trace := by
  rintro _ ⟨⟨q, hq, rfl⟩, hn⟩
  obtain ⟨h1, h2, h3⟩ := mem_dom.1 hn
  rcases hq with hq | hq | hq
  · exact absurd ((dilationHomeo_mem_half (Real.exp_pos _) q).1 h1) hq
  · obtain ⟨t, ht⟩ := mem_iUnion.1 hq
    exact absurd h1 (physicalRay_compl_half t (S.flank t ⟨mem_image_of_mem _ ht, not_not.1 h2⟩))
  · exact ⟨mem_image_of_mem _ hq, h3⟩

/-- Points of the domain near the tip are images of points near `0`. -/
theorem SlitChart.near_tip (C : SlitChart J r k a b ℓ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O : Set Sph, IsOpen O ∧ k.2.start ∈ O ∧ ∀ p ∈ O, p ∈ (acut J k)ᶜ → ∃ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im ∧ a.f (pt z) = p := by
  have ho : IsOpen (pt '' Metric.ball (0 : ℂ) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hc : IsClosed (a.f '' (closure half \ pt '' Metric.ball (0 : ℂ) ρ)) :=
    ((isClosed_closure.sdiff ho).isCompact.image_of_continuousOn (C.cont.mono sdiff_subset)).isClosed
  refine ⟨_, hc.isOpen_compl, ?_, fun p hp hd => ?_⟩
  · rintro ⟨v, ⟨hv, hvn⟩, e⟩
    exact hvn (C.tip v hv e ▸ mem_image_of_mem pt (Metric.mem_ball_self hρ))
  · rw [← show a.f '' half = (acut J k)ᶜ from C.region] at hd
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hd
    by_cases h : pt z ∈ pt '' Metric.ball (0 : ℂ) ρ
    · obtain ⟨w, hw, e'⟩ := h
      exact ⟨z, OnePoint.coe_injective e' ▸ hw, hz, e⟩
    · exact absurd ⟨pt z, ⟨subset_closure (mem_image_of_mem pt hz), h⟩, e⟩ hp

/-- In the window the region of the chord lies in the domain. -/
theorem region_dom (ok : x.OK J .free r N₀ B₀) (S : SlitChord J x) {p : Sph} (hp : p ∈ (x.zoomed J .free).region)
    (hn : p ∈ J.e.near (-(20 * J.L))) : p ∈ (acut J (x.key J .free))ᶜ := by
  have h1 : p ∉ arrCut J .free x := by
    obtain ⟨z, -, e⟩ := isComp_arrCut ok
    exact connectedComponentIn_subset _ _ (e ▸ hp)
  refine mem_dom.2 ⟨by_contra fun h => h1 (compl_half_arrCut x h), fun h => h hn, fun h => h1 (path_arrCut x ?_)⟩
  obtain ⟨g, -, -, e, -⟩ := S.rest
  exact e ▸ Or.inl h

theorem tip_closure (ok : x.OK J .free r N₀ B₀) (S : SlitChord J x) :
    (x.key J .free).2.start ∈ closure (x.zoomed J .free).region := by
  rw [S.tip]
  have h1 : ContinuousOn (x.zoomed J .free).f (closure half) := ok.good.2.1.2
  exact ((h1 _ zero_mem_closure_half).mono subset_closure).mem_closure_image zero_mem_closure_half

/-- **A7.** -/
theorem cutStepA : CutStepA := by
  intro J hJ r N₀ B₀ x ok hk S _ Q b ℓ C ⟨N, B, δ, _, hv⟩ P
  obtain ⟨h, hc, h0, hU, h6, h1⟩ := S.rest
  have hcl : IsClosed (h '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have key : ∀ q ∈ fitDom Q, Q.d.f q ∉ h '' Icc 0 1 := by
    rintro q hq ⟨u, hu, e⟩
    exact P.off (joined_path hJ hk C hc h0 h6 h1 hu (fitDom_subset_closure hv hq) e.symm) hq
  refine ⟨?_, fun q hq hn => key q hq (closure_minimal ?_ hcl hn), fun s y hy hq hb hn => ?_⟩
  · obtain ⟨ρ, hρ, hz⟩ := P.zero
    obtain ⟨O, hO, hOs, hOd⟩ := C.near_tip hρ
    have hs : (x.key J .free).2.start ∈ J.e.near (-(20 * J.L)) := by
      obtain ⟨z, hz, e⟩ := hk.start
      exact near_sub J.e (by linarith [hJ.pos]) ((box_near hJ).2 ⟨z, hz.1, e⟩)
    obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := mem_closure_iff.1 (tip_closure ok S) _ (hO.inter (isOpen_near J.e _)) ⟨hOs, hs⟩
    obtain ⟨z, h3, h4, e⟩ := hOd p hp1 (region_dom ok S hp hp2)
    exact ⟨pt z, common_subset_fitDom Q (hz z h3 h4), e.symm ▸ hp⟩
  · intro p hp
    obtain ⟨h2, h3⟩ := arrCut_sdiff S hp
    rw [← hU] at h2
    exact h2.resolve_left h3
  · rw [← hU] at hn
    refine hn.elim (fun h2 => ?_) (key _ hq)
    have h3 := (C.outer s |y| hb).1
    rw [← ray_abs hy] at h3
    exact ray_line h3 (hk.half h2)

end Lib.N11_4Arv
end IGBlueprint
