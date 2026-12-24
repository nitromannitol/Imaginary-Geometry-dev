import IGBlueprint.Lib.N77_3FinInner
import IGBlueprint.Lib.N77_3FinBare
import IGBlueprint.Lib.N13_1FinRat
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N4_5ZA

/-!
# Node 77.3: the chord without weights in a subdomain

`dom_fwd`, `dom_back`: let `φ` be the chart of a subdomain of the half-plane which contains full neighborhoods of both
ends. The chord without weights and its image under `φ` have the same null events of paths in the subdomain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb closed_cases realPt_not_half realPt_mem realPt_inj)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N9_3Fin (trace_split)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {φ h : SphereMap}

/-- An embedding with a gap on each side. -/
def Tube (h : SphereMap) : Prop :=
  Emb h ∧ h (pt 0) = pt 0 ∧ ∃ α β : Side → ℝ, (∀ s, 0 < α s) ∧ (∀ s, α s < β s) ∧
    (∀ s : Side, ∀ x : ℝ, 0 < x → x ∉ Icc (α s) (β s) → ∃ t, h (realPt (s.sign * x)) = realPt t) ∧
    ∀ s : Side, ∃ x : ℝ, 0 < x ∧ h (realPt (s.sign * x)) ∈ half

theorem Tube.fwd (hk : ordinary k) (hh : Tube h) {P : Curve → Prop} (hP : ∀ᵐ c ∂chordal k .bare, P c) :
    ∀ᵐ c ∂chordal k .bare, P (c.map h) := by
  obtain ⟨h1, h2, α, β, h3, h4, h5, h6⟩ := hh
  exact two_fwd hk h1 h2 h3 h4 h5 h6 hP

theorem Tube.back (hk : ordinary k) (hh : Tube h) {P : Curve → Prop} (hP : ∀ᵐ c ∂chordal k .bare, P (c.map h)) :
    ∀ᵐ c ∂chordal k .bare, c.trace ⊆ h '' (half ∪ {pt 0, pole}) → P c := by
  obtain ⟨h1, h2, α, β, h3, h4, h5, h6⟩ := hh
  exact two_back hk h1 h2 h3 h4 h5 h6 hP

/-- The image contains the half-plane near both ends. -/
theorem Tube.ends (hh : Tube h) : (∃ ρ > 0, half ∩ disk ρ ⊆ h '' half) ∧ ∃ R > 0, half ∩ far R ⊆ h '' half := by
  obtain ⟨h1, h2, α, β, h3, h4, h5, -⟩ := hh
  set I : Set ℝ := {x | min (α .left) (α .right) ≤ |x| ∧ |x| ≤ max (β .left) (β .right)} with hI
  have h0 : 0 < min (α .left) (α .right) := lt_min (h3 _) (h3 _)
  have hIc : IsCompact I := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max (β .left) (β .right))).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]; exact hx.2
  set K : Set Sph := h '' (realPt '' I) with hK
  have hKc : IsClosed K := by
    refine ((hIc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).image_of_continuousOn
      (h1.cont.mono ?_)).isClosed
    rintro _ ⟨x, -, rfl⟩; exact realPt_mem x
  have hreal : ∀ x : ℝ, x ∉ I → ∃ t, h (realPt x) = realPt t := by
    intro x hx
    rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
    · have := h5 .left (-x) (by linarith) fun hm => hx (by
        have : |x| = -x := abs_of_neg hx0
        exact ⟨by rw [this]; exact (min_le_left _ _).trans hm.1, by rw [this]; exact hm.2.trans (le_max_left _ _)⟩)
      simpa [Side.sign] using this
    · exact ⟨0, by rw [hx0, N7_3Fin.realPt_zero, h2]⟩
    · have := h5 .right x hx0 fun hm => hx (by
        have : |x| = x := abs_of_pos hx0
        exact ⟨by rw [this]; exact (min_le_right _ _).trans hm.1, by rw [this]; exact hm.2.trans (le_max_right _ _)⟩)
      simpa [Side.sign] using this
  have ho : IsOpen (h '' half) := (sem_cht h1.sem).1.1.2.1.1
  have key : ∀ D : Set Sph, IsPreconnected D → D ⊆ half → Disjoint D K → (D ∩ h '' half).Nonempty → D ⊆ h '' half := by
    intro D d1 d2 d3 d4
    refine d1.subset_of_closure_inter_subset ho d4 ?_
    rintro y ⟨hy, hyD⟩
    have h6 : closure (h '' half) ⊆ h '' closure half := closure_minimal (image_mono subset_closure)
      (half_compact.image_of_continuousOn h1.cont).isClosed
    obtain ⟨z, hz, rfl⟩ := h6 hy
    rcases closed_cases hz with h7 | h7 | ⟨x, h7⟩
    · exact ⟨z, h7, rfl⟩
    · exact absurd (d2 hyD) (by rw [h7, h1.inf]; exact N17_2Comp.pole_not_mem_half)
    · by_cases hx : x ∈ I
      · exact absurd ⟨realPt x, ⟨x, hx, rfl⟩, by rw [h7]⟩ (disjoint_left.1 d3 hyD)
      · obtain ⟨t, ht⟩ := hreal x hx
        exact absurd (d2 hyD) (by rw [h7, ht]; exact realPt_not_half t)
  have near : ∀ {e : Sph} {O : Set Sph}, e ∈ closure half → h e = e → O ∈ 𝓝 e → ((half ∩ O) ∩ h '' half).Nonempty := by
    intro e O he hfix hO
    have : (𝓝[half] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1 he
    have h6 : Tendsto h (𝓝[half] e) (𝓝 e) := by
      have := (h1.cont e he).mono_left (nhdsWithin_mono e (subset_closure (s := half)))
      rwa [hfix] at this
    obtain ⟨z, hz, hz'⟩ := ((h6.eventually hO).and self_mem_nhdsWithin).exists
    exact ⟨h z, ⟨h1.up hz', hz⟩, z, hz', rfl⟩
  have k0 : pt 0 ∉ K := by
    rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    have := h1.inj (realPt_mem x) pt_zero_mem (e.trans h2.symm)
    rw [← N7_3Fin.realPt_zero] at this
    rw [realPt_inj this, hI, mem_ofPred_eq, abs_zero] at hx
    exact absurd hx.1 (not_le.2 h0)
  have k1 : pole ∉ K := by
    rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact absurd (h1.inj (realPt_mem x) pole_mem (e.trans h1.inf.symm)) (OnePoint.coe_ne_infty _)
  constructor
  · obtain ⟨ρ, hρ, h6⟩ := disk_small hKc.isOpen_compl k0
    refine ⟨ρ, hρ, key _ ?_ inter_subset_left (disjoint_left.2 fun x hx => h6 hx.2)
      (near pt_zero_mem h2 ?_)⟩
    · have : half ∩ disk ρ = pt '' (H ∩ closedBall 0 ρ) := by
        ext p
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, h7⟩; exact ⟨z, ⟨hz, mem_closedBall_zero_iff.2 (pt_disk.1 h7)⟩, rfl⟩
        · rintro ⟨z, ⟨hz, h7⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, z, h7, rfl⟩
      rw [this]
      exact (((convex_halfSpace_im_gt 0).inter (convex_closedBall _ _)).isPreconnected).image _
        OnePoint.continuous_coe.continuousOn
    · exact Filter.mem_of_superset ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hρ, rfl⟩)
        (image_mono ball_subset_closedBall)
  · obtain ⟨R, hR, h6⟩ := far_small hKc.isOpen_compl k1
    refine ⟨R, hR, key _ ?_ inter_subset_left (disjoint_left.2 fun x hx => h6 hx.2)
      (near pole_mem h1.inf ((far_open R).mem_nhds (pole_far R)))⟩
    have : half ∩ far R = pt '' {z : ℂ | 0 < z.im ∧ R < ‖z‖} := by
      ext p
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, h7⟩; exact ⟨z, ⟨hz, pt_far.1 h7⟩, rfl⟩
      · rintro ⟨z, ⟨hz, h7⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, pt_far.2 h7⟩
    rw [this]
    exact (N4_5ZA.isPreconnected_out R).image _ OnePoint.continuous_coe.continuousOn

/-- **Countably many tubes contain all middle paths**, and each of them stays a tube after the chart `φ`. -/
theorem Inner.tubes (hφ : Inner φ) : ∃ T : Set SphereMap, T.Countable ∧ (∀ h ∈ T, Tube h ∧ Tube (φ ∘ h)) ∧
    ∀ c, Middle c → ∃ h ∈ T, c.openTrace ⊆ h '' half := by
  obtain ⟨a, b, ha, hab, hbank⟩ := hφ.bank
  set I : Set ℝ := {x | |x| ∈ Icc a b} with hI
  have hIc : IsCompact I := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_abs) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := b)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]; exact hx.2
  set V : Set Sph := (realPt '' I)ᶜ with hV
  have hVo : IsOpen V := (hIc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.isOpen_compl
  have hVk : ∀ p, p ∈ half ∨ p = pt 0 ∨ p = pole → p ∈ V := by
    rintro p hp ⟨x, hx, rfl⟩
    rcases hp with h1 | h1 | h1
    · exact realPt_not_half x h1
    · rw [← N7_3Fin.realPt_zero] at h1
      rw [realPt_inj h1, hI, mem_ofPred_eq, abs_zero] at hx
      exact absurd hx.1 (not_le.2 ha)
    · exact OnePoint.coe_ne_infty _ h1
  have hinj : InjOn φ (closure half ∩ V) := by
    rintro p ⟨hp, hpV⟩ q ⟨hq, hqV⟩ e
    rcases closed_cases hp with h1 | h1 | ⟨x, h1⟩
    · by_cases h2 : q ∈ half
      · exact hφ.sem.injh h1 h2 e
      · exact absurd ⟨p, h1, e⟩ (hφ.out hq h2)
    · rw [h1, hφ.inf] at e; rw [h1, hφ.pole_only hq e.symm]
    · rw [h1] at e hpV ⊢
      exact ((hbank x fun h => hpV ⟨x, h, rfl⟩).2 q hq e).symm
  have hex : ∀ c, Middle c → ∃ h, Tube h ∧ Tube (φ ∘ h) ∧ c.openTrace ⊆ h '' half := by
    intro c hc
    obtain ⟨h, α, β, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_tube hc hVo fun p hp => hVk p (by
      rcases trace_split c hp with h | h | h
      · exact .inl (hc.2.2 h)
      · exact .inr (.inl (h.trans hc.1.1))
      · exact .inr (.inr (h.trans hc.1.2.1)))
    have hm : MapsTo h (closure half) (closure half ∩ V) := fun z hz => ⟨h1.maps hz, h7 ⟨z, hz, rfl⟩⟩
    refine ⟨h, ⟨h1, h2, α, β, h3, h4, h5, h6⟩, ⟨⟨hφ.sem.cont.comp h1.cont h1.maps, hinj.comp h1.inj hm, ?_,
      hφ.sem.up.comp h1.up, ?_⟩, ?_, α, β, h3, h4, fun s x hx hn => ?_, fun s => ?_⟩, h8⟩
    · show φ (h pole) = pole; rw [h1.inf, hφ.inf]
    · refine (hφ.sem.diff.comp h1.diff h1.mapsH).congr fun z hz => ?_
      show value (φ (h (pt z))) = value (φ (pt (localCoord h z)))
      rw [h1.pt_eq hz]
    · show φ (h (pt 0)) = pt 0; rw [h2, hφ.zero]
    · obtain ⟨t, ht⟩ := h5 s x hx hn
      obtain ⟨t', ht'⟩ := (hbank t fun h => (hm (realPt_mem (s.sign * x))).2 ⟨t, h, ht.symm⟩).1
      exact ⟨t', by show φ (h _) = _; rw [ht, ht']⟩
    · obtain ⟨x, hx, h9⟩ := h6 s
      exact ⟨x, hx, hφ.sem.up h9⟩
  choose! g hg1 hg2 hg3 using hex
  obtain ⟨T, hT1, hT2, hT3⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := {c : Curve | Middle c})
    (f := fun c => {m : Curve | m.openTrace ⊆ g c '' half}) (fun c hc => by
      obtain ⟨⟨ρ, hρ, e1⟩, R, hR, e2⟩ := (hg1 c hc).ends
      have ho : IsOpen (g c '' half) := (sem_cht (hg1 c hc).1.sem).1.1.2.1.1
      set W : Set Sph := g c '' half ∪ (pt '' ball 0 ρ ∪ Sup.far R) with hW
      have hWo : IsOpen W := ho.union ((OnePoint.isOpenMap_coe _ isOpen_ball).union (far_open R))
      have h1 : c ∈ {m : Curve | Disjoint m.trace Wᶜ} := by
        refine disjoint_left.2 fun p hp hpW => hpW ?_
        rcases trace_split c hp with h | h | h
        · exact .inl (hg3 c hc h)
        · exact .inr (.inl ⟨0, mem_ball_self hρ, (h.trans hc.1.1).symm⟩)
        · rw [h, hc.1.2.1]; exact .inr (.inr (pole_far R))
      filter_upwards [nhdsWithin_le_nhds ((N10_3Fin.isOpen_miss hWo.isClosed_compl).mem_nhds h1),
        self_mem_nhdsWithin] with m h2 h3 p hp
      have h4 := h3.2.2 hp
      rcases not_not.1 (disjoint_left.1 h2 (image_mono Ioo_subset_Icc_self hp)) with h5 | h5 | h5
      · exact h5
      · exact e1 ⟨h4, image_mono ball_subset_closedBall h5⟩
      · exact e2 ⟨h4, h5⟩)
  refine ⟨g '' T, hT2.image _, ?_, fun c hc => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩; exact ⟨hg1 c (hT1 hc), hg2 c (hT1 hc)⟩
  · obtain ⟨c', hc', h1⟩ := mem_iUnion₂.1 (hT3 hc)
    exact ⟨_, ⟨c', hc', rfl⟩, h1⟩

theorem Tube.whole (hh : Tube h) {c : Curve} (h0 : c.start = pt 0) (h1 : c.finish = pole) (ho : c.openTrace ⊆ h '' half) :
    c.trace ⊆ h '' (half ∪ {pt 0, pole}) := by
  intro p hp
  rcases trace_split c hp with h2 | h2 | h2
  · exact image_mono subset_union_left (ho h2)
  · exact ⟨pt 0, .inr (.inl rfl), by rw [hh.2.1, h2, h0]⟩
  · exact ⟨pole, .inr (.inr rfl), by rw [hh.1.inf, h2, h1]⟩

/-- **The image in the subdomain.** -/
theorem dom_fwd (hk : ordinary k) (hφ : Inner φ) {P : Curve → Prop} (hP : ∀ᵐ c ∂chordal k .bare, P c) :
    ∀ᵐ c ∂chordal k .bare, P (c.map φ) := by
  obtain ⟨T, hT, h1, h2⟩ := hφ.tubes
  have h3 : ∀ h ∈ T, ∀ᵐ c ∂chordal k .bare, c.trace ⊆ h '' (half ∪ {pt 0, pole}) → P (c.map φ) := fun h hh => by
    refine (h1 h hh).1.back hk (P := fun c => P (c.map φ)) ?_
    filter_upwards [(h1 h hh).2.fwd hk hP, bare_good hk] with c h4 h5
    rwa [N17_2Chart.map_map half_compact half_compact h5.2.2.2 (h1 h hh).1.1.cont (h1 h hh).1.1.maps hφ.sem.cont]
  filter_upwards [(ae_ball_iff hT).2 h3, N13_1Fin.bare_mid hk] with c h4 h5
  obtain ⟨h, hh, h6⟩ := h2 c h5
  exact h4 h hh ((h1 h hh).1.whole h5.1.1 h5.1.2.1 h6)

/-- **The converse for paths in the subdomain.** -/
theorem dom_back (hk : ordinary k) (hφ : Inner φ) {P : Curve → Prop} (hP : ∀ᵐ c ∂chordal k .bare, P (c.map φ)) :
    ∀ᵐ c ∂chordal k .bare, c.openTrace ⊆ φ '' half → P c := by
  obtain ⟨T, hT, h1, h2⟩ := hφ.tubes
  have h3 : ∀ h ∈ T, ∀ᵐ c ∂chordal k .bare, c.trace ⊆ (φ ∘ h) '' (half ∪ {pt 0, pole}) → P c := fun h hh => by
    refine (h1 h hh).2.back hk ?_
    filter_upwards [(h1 h hh).1.fwd hk hP, bare_good hk] with c h4 h5
    rwa [N17_2Chart.map_map half_compact half_compact h5.2.2.2 (h1 h hh).1.1.cont (h1 h hh).1.1.maps hφ.sem.cont] at h4
  filter_upwards [(ae_ball_iff hT).2 h3, N13_1Fin.bare_mid hk] with c h4 h5 h6
  obtain ⟨h7, h8⟩ := hφ.fine.lift_mid h5.2.1 (by rw [hφ.zero, h5.1.1]) (by rw [hφ.inf, h5.1.2.1]) h6
  set m := c.map (InverseOn φ (closure half))
  obtain ⟨h, hh, h9⟩ := h2 m h7
  refine h4 h hh ((h1 h hh).2.whole h5.1.1 h5.1.2.1 ?_)
  intro p hp
  obtain ⟨z, hz, rfl⟩ := h6 hp
  -- the point on the lifted path
  have hz1 : φ z ∈ (m.map φ).trace := by rw [h8]; exact image_mono Ioo_subset_Icc_self hp
  rw [N6_4Fin.trace_map_on N6_4Fin.cpt_half h7.1.2.2 hφ.sem.cont] at hz1
  obtain ⟨y, hy, e⟩ := hz1
  have hyz : y = z := hφ.fine.sg y (h7.1.2.2 hy) z (N13_1Fin.kor_half hz) e
  subst hyz
  rcases trace_split m hy with h10 | h10 | h10
  · obtain ⟨u, hu, rfl⟩ := h9 h10; exact ⟨u, hu, rfl⟩
  · rw [h10, h7.1.1, ← N7_3Fin.realPt_zero] at hz; exact absurd hz (realPt_not_half 0)
  · rw [h10, h7.1.2.1] at hz; exact absurd hz N17_2Comp.pole_not_mem_half

end IGBlueprint.Lib.N77_3Fin.Sup
