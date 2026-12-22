import IGBlueprint.Lib.N7_3FinTrav
import IGBlueprint.Lib.N3_2Free
import IGBlueprint.Lib.N3_2ChartUnique
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N9_8U

/-!
# Node 7.3: the chart of the retained pocket

`aff_of_range`: a chart that keeps the pole and has the range of an injective chart is that chart
after an affine map. `retained_chart`: the pocket of a simple chord on a side that it avoids, read
from any chart of the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint InteractingSLE
open N17_2Chart (aff)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- A chart of a part of the half-plane, continuous on the closed half-plane. -/
structure Pre (f : SphereMap) : Prop where
  cont : ContinuousOn f (closure half)
  inj : InjOn f half
  inf : f pole = pole
  up : MapsTo f half half
  diff : DifferentiableOn ℂ (localCoord f) H

theorem Emb.pre {f : SphereMap} (h : Emb f) : Pre f :=
  ⟨h.cont, h.inj.mono subset_closure, h.inf, h.up, h.diff⟩

namespace Pre

variable {f g : SphereMap}

theorem pt_eq (h : Pre f) {z : ℂ} (hz : z ∈ H) : f (pt z) = pt (localCoord f z) := by
  refine (N17_2Chart.pt_value fun e => ?_).symm
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [e] at h1
  obtain ⟨w, -, hw⟩ := h1
  exact OnePoint.coe_ne_infty w hw

theorem mapsH (h : Pre f) : MapsTo (localCoord f) H H := by
  intro z hz
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [h.pt_eq hz] at h1
  exact N17_2Chart.mem_half.1 h1

theorem injH (h : Pre f) : InjOn (localCoord f) H := by
  intro z hz w hw e
  have h1 : f (pt z) = f (pt w) := by rw [h.pt_eq hz, h.pt_eq hw, e]
  exact OnePoint.coe_injective (h.inj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)

theorem conf (h : Pre f) : IsConformalBijection (localCoord f) H (localCoord f '' H) :=
  ⟨h.diff, mapsTo_image _ _, h.injH, surjOn_image _ _⟩

theorem image_half (h : Pre f) : f '' half = pt '' (localCoord f '' H) := by
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (h.pt_eq hz).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨pt z, ⟨z, hz, rfl⟩, h.pt_eq hz⟩

theorem tendsto_inf (h : Pre f) :
    Tendsto (fun z => f (pt z)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 pole) := by
  have h1 : Tendsto pt (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
      exact h.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact subset_closure (N17_2Chart.mem_half.2 hz)
  have h2 := (h.cont pole N17_2Chart.pole_mem).tendsto.comp h1
  rw [h.inf] at h2
  exact h2

end Pre

/-- **Charts with the same range differ by an affine map.** -/
theorem aff_of_range {f g : SphereMap} (hf : Pre f) (hg : Emb g) (he : f '' half = g '' half) :
    ∃ a b : ℝ, 0 < a ∧ EqOn f (g ∘ aff a b) (closure half) := by
  have he' : localCoord f '' H = localCoord g '' H := by
    rw [hf.image_half, hg.pre.image_half] at he
    exact (OnePoint.coe_injective.image_injective) he
  have hF := hf.conf
  rw [he'] at hF
  have hG := hg.pre.conf
  set θ := Function.invFunOn (localCoord g) QuantumZipper.H ∘ localCoord f with hθ
  have hθc : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hG) hF
  have hGθ : ∀ z ∈ QuantumZipper.H, localCoord g (θ z) = localCoord f z := fun z hz =>
    (Function.invFunOn_pos (hG.2.surjOn (hF.2.mapsTo hz))).2
  have key : ∀ z ∈ QuantumZipper.H, g (pt (θ z)) = f (pt z) := fun z hz => by
    rw [hg.pt_eq (hθc.2.mapsTo hz), hf.pt_eq hz]
    exact congrArg pt (hGθ z hz)
  have hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    have hmap : map (pt ∘ θ) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) ≤ 𝓟 half := by
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact N17_2Chart.mem_half.2 (hθc.2.mapsTo hz)
    have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
    have hlim : Tendsto (g ∘ (pt ∘ θ)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 pole) := by
      refine hf.tendsto_inf.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact (key z hz).symm
    have hcl : MapClusterPt (g q) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (g ∘ (pt ∘ θ)) := by
      refine MapClusterPt.tendsto_comp' ?_ hq
      refine (hg.cont q hqc).tendsto.mono_left ?_
      exact inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure))
    have hgq : g q = pole := eq_of_nhds_neBot (ClusterPt.mono hcl hlim)
    exact hg.inj hqc N17_2Chart.pole_mem (hgq.trans hg.inf.symm)
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hEq : EqOn f (g ∘ aff a b) half := by
    rintro _ ⟨z, hz, rfl⟩
    show f (pt z) = g (aff a b (pt z))
    rw [N17_2Chart.aff_pt, ← hab z hz, key z hz]
  exact ⟨a, b, ha, hEq.of_subset_closure hf.cont
    (hg.cont.comp (N17_2Chart.continuous_aff ha b).continuousOn
      (N17_2Chart.mapsTo_aff ha b)) subset_closure subset_rfl⟩

/-- The pocket of a simple chord on a side that it avoids. -/
structure Side1 (s : Side) (A : Curve) (r : Pocket) : Prop where
  walk : Walk s A
  simple : A.Simple
  fin : A.finish = pole
  chord : r.ofChord A
  side : r.side = s.opp

namespace Side1

variable {s : Side} {A : Curve} {r : Pocket}

theorem off (h : Side1 s A r) : Disjoint A.realTrace s.opp.ray := by
  refine disjoint_left.2 fun x hx hs => ?_
  exact disjoint_left.1 h.walk.off (show realPt x ∈ A.trace from hx) ⟨x, hs, rfl⟩

theorem ends (h : Side1 s A r) : r.chart (pt 0) = pt 0 ∧ r.chart pole = pole :=
  N3_2.free_ends h.off h.simple ⟨h.walk.start, h.fin, h.walk.sub⟩ h.chord h.side

theorem base (h : Side1 s A r) : r.base = s.opp.physicalRay :=
  N14_1.base_eq' h.simple h.walk.start h.fin h.off h.chord h.side

theorem dom_sub (h : Side1 s A r) : points r.dom ⊆ H \ A.finiteTrace := by
  obtain ⟨z, -, e⟩ := h.chord.2.2.2.1
  rw [e]
  exact connectedComponentIn_subset _ _

theorem emb (h : Side1 s A r) : Emb r.chart where
  cont := h.chord.2.2.2.2.1.1.1.2
  inj := h.chord.2.2.2.2.1.2
  inf := h.ends.2
  up := fun p hp => by
    obtain ⟨z, hz, e⟩ := h.chord.2.2.2.2.1.1.1.1.2.2.1.mapsTo hp
    exact ⟨z, (h.dom_sub hz).1, e⟩
  diff := by
    have hU : pole ∉ onSphere r.dom := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    exact (N17_2Chart.conformal hU h.chord.2.2.2.2.1).1

theorem image (h : Side1 s A r) : r.chart '' half = onSphere r.dom :=
  h.chord.2.2.2.2.1.1.1.1.2.2.1.image_eq

theorem shut_image (h : Side1 s A r) : r.chart '' shut s = shut s := by
  rw [shut_eq, image_insert_eq, h.ends.1]
  congr 1
  have h1 := h.base
  rw [Pocket.base, bank, h.side] at h1
  exact h1

theorem right (h : Side1 s A r) {x : ℝ} (hx : 0 ≤ s.sign * x) : r.chart (realPt x) ∈ A.trace := by
  rcases hx.eq_or_lt with h0 | h0
  · have : x = 0 := by
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact absurd h (by cases s <;> norm_num [Side.sign])
      · exact h
    rw [this, realPt_zero, h.ends.1, ← h.walk.start]
    exact start_mem A
  · have h1 := h.chord.2.2.2.2.2.2.2.1
    have h2 : r.chart (realPt x) ∈ bank r.chart r.side.opp := by
      refine ⟨_, ⟨x, ?_, rfl⟩, rfl⟩
      rw [h.side]
      cases s <;> exact h0
    rw [h1] at h2
    exact N9_8.openTrace_part_subset A _ _ h2

end Side1

/-- A region that has only boundary points of the chord in the half-plane is the pocket. -/
theorem range_of_region {s : Side} {A : Curve} {r : Pocket} (hr : Side1 s A r) {F : SphereMap}
    (hF : Pre F) (h1 : ∀ p ∈ half, F p ∉ A.trace)
    (h2 : ∀ p ∈ closure half, p ∉ half → F p ∈ half → F p ∈ A.trace)
    (h3 : ∃ u v : ℝ, F (realPt u) = realPt v ∧ s.sign * v < 0) : F '' half = r.chart '' half := by
  set V := localCoord F '' H with hV
  have hVo : IsOpen V := N3_2.open_upper_image hF.diff hF.injH
  have hVc : IsPreconnected V :=
    (convex_halfSpace_im_gt 0).isPreconnected.image _ hF.diff.continuousOn
  have hVs : V ⊆ H \ A.finiteTrace := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hF.mapsH hz, fun hm => h1 (pt z) ⟨z, hz, rfl⟩ ?_⟩
    rw [hF.pt_eq hz]
    exact hm
  have hcl : ∀ w ∈ H \ A.finiteTrace, w ∈ closure V → w ∈ V := by
    intro w hw hc
    have h4 : pt w ∈ closure (F '' half) := by
      rw [hF.image_half]
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hc, rfl⟩
    have h5 : IsClosed (F '' closure half) :=
      (isClosed_closure.isCompact.image_of_continuousOn hF.cont).isClosed
    obtain ⟨p, hp, e⟩ := closure_minimal (image_mono subset_closure) h5 h4
    by_cases hph : p ∈ half
    · obtain ⟨z, hz, rfl⟩ := hph
      rw [hF.pt_eq hz] at e
      exact ⟨z, hz, OnePoint.coe_injective e⟩
    · have h6 : F p ∈ half := by rw [e]; exact ⟨w, hw.1, rfl⟩
      exact (hw.2 (show pt w ∈ A.trace from e ▸ h2 p hp hph h6)).elim
  -- a common point near the base
  obtain ⟨u, v, huv, hv⟩ := h3
  have hvA : realPt v ∉ A.trace := fun hm => disjoint_left.1 hr.walk.off hm (mem_opp.2 hv)
  have hA : IsClosed A.finiteTrace := N9_8.isClosed_finiteTrace A
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl (v : ℂ) hvA
  have hmeet : (V ∩ points r.dom).Nonempty := by
    have hvb : realPt v ∈ r.base := by rw [hr.base]; exact mem_opp.2 hv
    obtain ⟨z₀, hz₀, hz₀i, hz₀d⟩ := N14_1.pocket_near_base hr.chord hvb ε hε
    have hD : Metric.ball (v : ℂ) ε ∩ H ⊆ points r.dom := by
      obtain ⟨z, -, e⟩ := hr.chord.2.2.2.1
      have h6 : IsPreconnected (Metric.ball (v : ℂ) ε ∩ H) :=
        ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
      have h7 := h6.subset_connectedComponentIn (F := H \ A.finiteTrace) ⟨hz₀, hz₀i⟩
        fun w hw => ⟨hw.2, hεA hw.1⟩
      rw [e] at hz₀d ⊢
      rwa [← connectedComponentIn_eq hz₀d] at h7
    have h8 : Tendsto (fun z => localCoord F z) (𝓝[H] (u : ℂ)) (𝓝 (v : ℂ)) := by
      have h9 : Tendsto pt (𝓝[H] (u : ℂ)) (𝓝[closure half] (realPt u)) :=
        tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (u : ℂ)).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz =>
            subset_closure ⟨z, hz, rfl⟩⟩
      have h10 := (hF.cont _ (realPt_mem u)).tendsto.comp h9
      rw [huv] at h10
      exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty (v : ℂ))).tendsto.comp h10
    have : (𝓝[H] (u : ℂ)).NeBot := N6_6.neBot_real u
    obtain ⟨z, hz, hzH⟩ := ((h8.eventually (Metric.ball_mem_nhds _ hε)).and
      self_mem_nhdsWithin).exists
    exact ⟨_, ⟨z, hzH, rfl⟩, hD ⟨hz, hF.mapsH hzH⟩⟩
  have hsub1 : V ⊆ points r.dom := by
    obtain ⟨w, hwV, hwd⟩ := hmeet
    have h7 := hVc.subset_connectedComponentIn (F := H \ A.finiteTrace) hwV hVs
    obtain ⟨z, -, e⟩ := hr.chord.2.2.2.1
    rw [e] at hwd ⊢
    rwa [← connectedComponentIn_eq hwd] at h7
  have hsub2 : points r.dom ⊆ V := by
    have hc : IsPreconnected (points r.dom) := by
      obtain ⟨z, -, e⟩ := hr.chord.2.2.2.1
      rw [e]
      exact isPreconnected_connectedComponentIn
    refine hc.subset_of_closure_inter_subset hVo ?_ fun w hw => hcl w (hr.dom_sub hw.2) hw.1
    rwa [inter_comm] at hmeet
  rw [hr.image, hF.image_half, ← hV, hsub1.antisymm hsub2]
  rfl

end IGBlueprint.Lib.N7_3Fin
