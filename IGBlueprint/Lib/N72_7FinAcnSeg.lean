import IGBlueprint.Lib.N72_2FinLegLoc
import IGBlueprint.Lib.N72_2FinLegSeg

/-!
# Node 72.7, `AbsNear`: the local segment of a launch

`seg_spec`: the segment of the launch of a symmetric map stays in the closed inner half disc, its image under the map is an initial part of the path, and it reaches the
inner arc if the path goes to infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open scoped unitInterval

theorem seg_spec {R r₁ r₂ r₃ : ℝ} {Q : ℂ → ℂ} (hQ : Sym R Q) (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (h₃ : r₂ < r₃) (hR : r₃ < R) {w : Word} (hw : w.ready)
    {a : ℂ → ℝ} (ha : Lift (ball 0 R) Q a) {c : Curve} (hc0 : c.run 0 = pt 0) (hc : c.trace ⊆ closure half) :
    ((lau w Q a).segment (nst r₁ r₂ r₃) c).trace ⊆ pt '' cdisk r₁ ∧
      (∀ g : SphereMap, (∀ z ∈ cdisk r₁, g (pt z) = pt (Q z)) → (((lau w Q a).segment (nst r₁ r₂ r₃) c).map g).Prefix c) ∧
      (c.run 1 = pole → ¬ ((lau w Q a).segment (nst r₁ r₂ r₃) c).trace ⊆ pt '' ball 0 r₁) := by
  have hN := nst_valid h₁ h₂ h₃
  have h3 : 0 < r₃ := (h₁.trans h₂).trans h₃
  have hv := lau_valid (r₁ := r₁) (r₂ := r₂) hQ h3 hR hw ha
  obtain ⟨c1, c2, c3⟩ := launch_facts hQ h₁ h₂ h₃ hR hw ha hc0 hc
  have hin1 : closure (onSphere (nst r₁ r₂ r₃).inner.inside) = pt '' cdisk r₁ := closure_outer h₁
  set F := (lau w Q a).embed '' (nst r₁ r₂ r₃).inner.edge.trace with hF
  set i := InverseOn (lau w Q a).embed (closure (onSphere (nst r₁ r₂ r₃).outer.inside)) with hi
  set d := c.through F with hd
  have ht : ∀ x ∈ d.trace, ∃ z ∈ cdisk r₁, x = pt (Q z) := fun x hx => by
    obtain ⟨p, hp, he⟩ := N4_1.segment_trace_subset hN hv (c := c) hc0 hc hx
    rw [hin1] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact ⟨z, hz, he.symm⟩
  have hS : (lau w Q a).segment (nst r₁ r₂ r₃) c = d.map i := rfl
  have htr : (d.map i).trace = i '' d.trace := by
    unfold Curve.map
    rw [N5_2.trace_ofFun (c1.comp (N17_2Window.continuous_run d).continuousOn fun t ht => ⟨t, ht, rfl⟩)]
    show (fun t => i (d.run t)) '' _ = _
    rw [← image_image]; rfl
  have hK : IsCompact (pt '' cdisk r₁) := (isCompact_cdisk r₁).image OnePoint.continuous_coe
  have hm : MapsTo i d.trace (pt '' cdisk r₁) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := ht x hx
    rw [c2 z hz]; exact ⟨z, hz, rfl⟩
  rw [hS, htr]
  refine ⟨hm.image_subset, fun g hg => ?_, fun h1 h2 => ?_⟩
  · have hgc : ContinuousOn g (pt '' cdisk r₁) := by
      have h4 : ContinuousOn (lau w Q a).embed (pt '' cdisk r₁) := hv.2.2.1.mono (by
        rw [← hin1]
        have h5 : closure (onSphere (nst r₁ r₂ r₃).outer.inside) = pt '' cdisk r₃ := closure_outer h3
        rw [hin1, h5]
        exact image_mono fun z hz => ⟨hz.1, hz.2.trans (h₂.trans h₃).le⟩)
      refine h4.congr ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hg z hz
    have e : (d.map i).map g = d := by
      rw [N17_2Chart.map_map (N5_4.isCompact_trace d) hK subset_rfl c1 hm hgc]
      refine (N17_2Chart.map_congr (g := id) subset_rfl fun x hx => ?_).trans (N1_1.map_id _)
      obtain ⟨z, hz, rfl⟩ := ht x hx
      show g (i (pt (Q z))) = _
      rw [c2 z hz, hg z hz]; rfl
    rw [e]
    exact ⟨_, N15_3G1Cut.firstTime_mem c F, rfl⟩
  · have hτ := N15_3G1Cut.firstTime_mem c F
    have hcl : IsClosed F := by
      have h4 : (nst r₁ r₂ r₃).inner.edge.trace ⊆ closure (onSphere (nst r₁ r₂ r₃).outer.inside) := by
        rw [show closure (onSphere (nst r₁ r₂ r₃).outer.inside) = pt '' cdisk r₃ from closure_outer h3]
        intro x hx
        obtain ⟨u, hu, rfl⟩ := mem_arc_trace hx
        refine ⟨_, ⟨?_, by rw [norm_arcF h₁.le]; linarith⟩, rfl⟩
        exact arcF_im_nonneg h₁.le hu
      exact ((N5_4.isCompact_trace _).image_of_continuousOn (hv.2.2.1.mono h4)).isClosed
    have h5 : c.run (c.firstTime F) ∈ d.trace := by
      rw [hd]; unfold Curve.through
      rw [N15_1.trace_part c le_rfl hτ.1 hτ.2]; exact ⟨_, ⟨hτ.1, le_rfl⟩, rfl⟩
    have h6 : c.firstTime F ∈ insert (1:ℝ) {t ∈ I | c.run t ∈ F} := by
      refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) ⟨0, ?_⟩
      · exact isClosed_singleton.union (isClosed_Icc.inter (hcl.preimage (N17_2Window.continuous_run c)))
      · rintro t (rfl | ht)
        exacts [zero_le_one, ht.1.1]
    obtain ⟨z, hz, e⟩ := ht _ h5
    rcases h6 with h6 | ⟨-, x, hx, he⟩
    · rw [h6, h1] at e; exact OnePoint.infty_ne_coe _ e
    · obtain ⟨u, hu, rfl⟩ := mem_arc_trace hx
      have hn := norm_arcF h₁.le u
      have h7 : Q (arcF r₁ u) = Q z := OnePoint.coe_injective (he.trans e)
      have h8 := hQ.inj (show arcF r₁ u ∈ ball 0 R by rw [mem_ball_zero_iff, hn]; linarith) (cdisk_sub_ball (by linarith) hz) h7
      have h9 := h2 ⟨_, h5, rfl⟩
      rw [e, c2 z hz] at h9
      obtain ⟨y, hy, hyz⟩ := h9
      rw [OnePoint.coe_injective hyz, ← h8, mem_ball_zero_iff, hn] at hy
      exact lt_irrefl _ hy

end IGBlueprint.Lib.N72_7Fin.Acn
