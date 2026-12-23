import IGBlueprint.Lib.N11_4FrVCap
import IGBlueprint.Lib.N11_4Shields

/-!
# Node 11.4, the comparison of the reversed chord: from the chord of the rectangle to the two others

`fit_of`: the change of charts is a `Fit`. `shields_of`: the shields of the pair.
`combine`: two pairs with the same alternative partition give a comparison of the two first partitions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {E : EndBox} {r₀ : ℝ} {d m : ChordData} {ℓ : Side → ℝ}

theorem bare_cum (s : Side) (x : ℝ) : Word.bare.cum s x = 0 := by
  rw [cum_eq]
  cases s <;> simp [Word.bare, Word.atSide, Side.select]

/-- The part of the chart of the rectangle over `0 ≤ re ≤ r₀`, `|im| ≤ 1`. -/
def low (E : EndBox) (r₀ : ℝ) (m : ChordData) : Set Sph := closure half ∩ m.f ⁻¹' (E.F '' cb 0 r₀ 1)

theorem cb1_vb : cb 0 r₀ 1 ⊆ vb r₀ := fun z hz =>
  ⟨⟨by linarith [hz.1.1], hz.1.2⟩, by linarith [hz.2]⟩

theorem low_compact (hE : E.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) {m : ChordData} (hm : m.good) :
    IsCompact (low E r₀ m) := by
  have h1 : IsClosed (E.F '' cb 0 r₀ 1) := ((cb_compact _ _ _).image_of_continuousOn
    (hE.1.mono ((cb1_vb.trans (vb_sub r₀)).trans (cb_frame (rc hr))))).isClosed
  exact (hm.2.1.2.preimage_isClosed_of_isClosed isClosed_closure h1).isCompact

theorem low_seg (hE : E.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) (M : Mid E r₀ m)
    (hseg : ∀ u ∈ closure half, (m.f u ∈ E.F '' wl r₀ (5 / 4) ↔ u ∈ seg ℓ)) : low E r₀ m ⊆ half ∪ seg ℓ := by
  rintro u ⟨hu, z, hz, e⟩
  by_cases k : u ∈ half
  · exact Or.inl k
  · refine Or.inr ((hseg u hu).1 ?_)
    rcases vb_cases (cb1_vb hz) with k' | k'
    · obtain ⟨w, hw, hw', e'⟩ := (rect_chart hE (rc hr) (M.region ▸ M.good.2.1)).2.2 u hu k
      have := hE.2.1 (bx_frame (rc hr) k') (cb_frame (rc hr) hw) (e.trans e')
      exact absurd (this ▸ k') hw'
    · exact ⟨z, k', e⟩

/-- **The change of charts is a `Fit`.** -/
theorem fit_of {core : SphereMap} {gate : Fin 1 → Gate} {N : ℕ} {B δ : ℝ} (hmw : m.w = Word.bare)
    (hQ : Partition.validW (⟨m, core, gate⟩ : Partition 1) N B δ)
    (hfit : fitDom (⟨m, core, gate⟩ : Partition 1) ⊆ half ∪ seg ℓ)
    (hpo : pole ∉ closure (⟨m, core, gate⟩ : Partition 1).common)
    (hcap : (⟨m, core, gate⟩ : Partition 1).inCap 0 pole) {φ : SphereMap} (hφ : Chg d m ℓ φ)
    (hc : pole ∈ connectedComponentIn (closure half \ φ '' (gate 0 '' transverse)) (φ (gate 0 (1 + rCenter)))) :
    Changes d (⟨m, core, gate⟩ : Partition 1) φ ∧ Fit d (⟨m, core, gate⟩ : Partition 1) φ ∧
      (pull d (⟨m, core, gate⟩ : Partition 1) φ).inCap 0 pole := by
  set Q : Partition 1 := ⟨m, core, gate⟩ with hQd
  have hint : fitInt Q ⊆ half := fitInt_subset_half hQ
  have hbd : ∀ w ∈ fitDom Q, w ∉ half → w ∈ seg ℓ := fun w hw hw' => (hfit hw).resolve_left hw'
  have hin : (pull d Q φ).inCap 0 pole := by
    show pole ∈ connectedComponentIn (closure half \ ((φ ∘ gate 0) '' transverse)) (φ (gate 0 (1 + rCenter)))
    rwa [image_comp]
  have hread : ∀ w ∈ fitDom Q, w ∉ half → w ≠ pole → d.sameReading Q.d (φ w) w := by
    intro w hw hwh hwp
    rcases boundary_cases (fitDom_subset_closure hQ hw) hwh with k | k | ⟨s, y, hy, k⟩
    · exact Or.inr (Or.inl ⟨k ▸ hφ.zero, k⟩)
    · exact absurd k hwp
    · obtain ⟨x, hx, e, e', -⟩ := hφ.line s y hy (k ▸ hbd w hw hwh)
      refine Or.inr (Or.inr ⟨s, x, hx, y, hy, k ▸ e, k, ?_⟩)
      show d.w.cum s |x| = m.w.cum s |y|
      rw [e', hmw, bare_cum]
  have hgate : ∀ i, ∀ z ∈ withRails \ rect, Q.gate i z ∈ fitDom Q ∧ Q.gate i z ∉ half ∧ Q.gate i z ≠ pole ∧
      ∃ s : Side, ∃ y ∈ s.ray, Q.gate i z = realPt y := by
    intro i z hz
    obtain ⟨s, y, hy, e, -⟩ := (hQ.2.2.1 i).2.2.2.1 z hz
    exact ⟨gate_mem_fitDom Q i hz.1, e ▸ realPt_notMem y, e ▸ OnePoint.coe_ne_infty _, s, y, hy, e⟩
  have hbdy : ∀ w ∈ closure Q.common, w ∉ half → φ w ∉ half := fun w hw hw' => hφ.out w (hbd w (Or.inl hw) hw')
  refine ⟨⟨fun w hw => hφ.agree w (hfit hw), hφ.cont.mono hfit, hφ.inj.mono hfit, hφ.maps.mono_left hfit, hbdy,
    hφ.int.mono_left hint, fun z hz => hφ.diff z (hint hz)⟩,
    ⟨fun w hw => hφ.agree w (hfit hw), hφ.cont.mono hfit, hφ.inj.mono hfit, hφ.int.mono_left hint,
      fun z hz => hφ.diff z (hint hz), hbdy, hφ.zero, fun i z hz => ?_, fun w hw hw' => ?_, fun i z hz => ?_,
      Or.inr ⟨0, hcap, hin⟩⟩, hin⟩
  · obtain ⟨h1, h2, -, s, y, hy, e⟩ := hgate i z hz
    obtain ⟨x, hx, e1, -, e2⟩ := hφ.line s y hy (e ▸ hbd _ h1 h2)
    exact ⟨s, x, hx, e ▸ e1, e2⟩
  · exact hread w (Or.inl hw) hw' fun k => hpo (k ▸ hw)
  · obtain ⟨h1, h2, h3, -⟩ := hgate i z hz
    exact hread _ h1 h2 h3

/-- **The shields.** -/
theorem shields_of (hE : E.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) (D : Meet E r₀ d) (M : Mid E r₀ m)
    {core : SphereMap} {gate : Fin 1 → Gate} {N : ℕ} {B δ : ℝ}
    (hQ : Partition.validW (⟨m, core, gate⟩ : Partition 1) N B δ)
    (hT1 : low E r₀ m ⊆ closure (⟨m, core, gate⟩ : Partition 1).common)
    (hT2 : Disjoint (low E r₀ m) (⟨m, core, gate⟩ : Partition 1).excluded) {φ : SphereMap}
    (hc : Changes d (⟨m, core, gate⟩ : Partition 1) φ) {use : Curve → Prop}
    (huse : ∀ c, use c → c.trace ⊆ E.F '' {z : ℂ | z.re ∈ Ico 0 (9 / 2) ∧ |z.im| < 1}) :
    (pair d (⟨m, core, gate⟩ : Partition 1) φ).shieldsAll use := by
  have R := rc hr
  have hmc : ContinuousOn m.f (closure half) := M.good.2.1.2
  have hdc : ContinuousOn d.f (closure half) := D.good.2.1.2
  obtain ⟨hinj, him, -⟩ := rect_chart hE R (M.region ▸ M.good.2.1)
  have hfr : {z : ℂ | z.re ∈ Ico 0 (9 / 2) ∧ |z.im| < 1} ⊆ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  have hsub : E.F '' cb 0 r₀ 1 ⊆ m.f '' closure half := him ▸ image_mono (cb1_vb.trans (vb_sub r₀))
  -- the curves lie over the low part
  have hdl : ∀ c : Curve, c.trace ⊆ closure half → use (c.map d.f) → c.trace ⊆ low E r₀ d := by
    intro c hch hu u hut
    have h1 := huse _ hu
    rw [trace_map_on (hdc.mono hch)] at h1
    obtain ⟨z, hz, e⟩ := h1 (mem_image_of_mem _ hut)
    refine ⟨hch hut, z, ⟨⟨hz.1.1, ?_⟩, hz.2.le⟩, e⟩
    by_contra k
    exact D.side u (hch hut) z (hfr hz) ⟨not_le.1 k, hz.1.2⟩ hz.2 e.symm
  have hml : ∀ c : Curve, c.trace ⊆ closure half → use (c.map m.f) → c.trace ⊆ low E r₀ m := by
    intro c hch hu u hut
    have h1 := huse _ hu
    rw [trace_map_on (hmc.mono hch)] at h1
    obtain ⟨z, hz, e⟩ := h1 (mem_image_of_mem _ hut)
    obtain ⟨w, hw, e'⟩ : m.f u ∈ E.F '' cb (-1) r₀ (5 / 4) := him ▸ mem_image_of_mem _ (hch hut)
    have := hE.2.1 (hfr hz) (cb_frame R hw) (e.trans e'.symm)
    exact ⟨hch hut, z, ⟨⟨hz.1.1, this ▸ hw.1.2⟩, hz.2.le⟩, e⟩
  have huq : ∀ u ∈ low E r₀ d, ∀ v ∈ closure half, d.f v = d.f u → v = u := by
    rintro u ⟨hu, z, hz, e⟩ v hv e'
    exact D.uniq z (cb1_vb hz) u hu e.symm v hv (e'.trans e.symm)
  -- the lift
  set g : Sph → Sph := Function.invFunOn m.f (closure half) ∘ d.f with hg
  have gm : ∀ u ∈ low E r₀ d, g u ∈ closure half ∧ m.f (g u) = d.f u := fun u hu =>
    ⟨Function.invFunOn_mem (hsub hu.2), Function.invFunOn_eq (hsub hu.2)⟩
  have gc : ContinuousOn g (low E r₀ d) := by
    have h1 : ContinuousOn (Function.invFunOn m.f (closure half)) (m.f '' closure half) :=
      inv_cont hmc hinj
    exact h1.comp (hdc.mono inter_subset_left) fun u hu => hsub hu.2
  have gi : InjOn g (low E r₀ d) := fun u hu v hv e =>
    huq v hv u hu.1 (by rw [← (gm u hu).2, ← (gm v hv).2, e])
  have hK := low_compact hE hr D.good
  refine shieldsAll_pair hQ M.good hc (fun c _ _ hch hu => ⟨(hml c hch hu).trans hT1, hT2.mono_left (hml c hch hu)⟩)
    (fun c hs h0 hch hu => ?_) (fun c _ _ hch hu u hut v hv e => huq u (hdl c hch hu hut) v hv e)
  have hcl := hdl c hch hu
  obtain ⟨k1, k2⟩ := N27_4.map_simple_trace hK hcl gc gi hs
  have h0' : (pt 0 : Sph) ∈ low E r₀ d := by
    refine ⟨zero_mem_closure_half, ⟨r₀, 0⟩, ⟨⟨by linarith [hr.1], le_rfl⟩, ?_⟩, D.launch.symm⟩
    show |(0 : ℝ)| ≤ 1
    norm_num
  refine ⟨c.map g, k1, ?_, ?_, ?_, ?_⟩
  · rw [N53_2Fin.start_map_on (gc.mono hcl), h0]
    exact hinj (gm _ h0').1 zero_mem_closure_half ((gm _ h0').2.trans (D.launch.trans M.launch.symm))
  · rw [k2]
    rintro _ ⟨u, hu', rfl⟩
    exact (gm u (hcl hu')).1
  · show (c.map g).map m.f = c.map d.f
    rw [N17_2Chart.map_map hK isClosed_closure.isCompact hcl gc (fun u hu => (gm u hu).1) hmc]
    exact N17_2Chart.map_congr hcl fun u hu => (gm u hu).2
  · rintro _ ⟨u, hu', rfl⟩
    refine ⟨g u, k2 ▸ mem_image_of_mem _ hu', (gm u (hcl hu')).2⟩

end Lib.N11_4FrV
end IGBlueprint
