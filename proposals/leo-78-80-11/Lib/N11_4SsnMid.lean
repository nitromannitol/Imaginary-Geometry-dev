import IGBlueprint.Lib.N11_4SsnSee
import IGBlueprint.Lib.N11_4RtwShp
import IGBlueprint.Lib.N15_7Chamber

/-! # Node 11.4, `SeenPart`: after any path the open middle lies on the boundary of the domain of the goal

`mid_side`: in the chart of the lane the path is a compact set off the ray of the middle, so the points beside the middle are joined to the goal. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm

variable {A : Scheme}

/-- Near the image of `u` the points of the domain come from points near `u`. -/
theorem pull {φ : SphereMap} {V : Region} (hφ : Extended φ half V) (hi : InjOn φ (closure half)) {u : Sph} (hu : u ∈ closure half) {O : Set Sph}
    (hO : IsOpen O) (h : u ∈ O) : ∃ N, IsOpen N ∧ φ u ∈ N ∧ ∀ p ∈ N ∩ V, ∃ w ∈ half ∩ O, φ w = p := by
  have hC : IsClosed (φ '' (closure half \ O)) :=
    ((isClosed_closure.sdiff hO).isCompact.image_of_continuousOn (hφ.2.mono sdiff_subset)).isClosed
  refine ⟨_, hC.isOpen_compl, ?_, ?_⟩
  · rintro ⟨w, hw, e⟩
    exact hw.2 (hi hw.1 hu e ▸ h)
  · rintro p ⟨h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := hφ.1.2.2.1.surjOn h2
    exact ⟨w, ⟨hw, by_contra fun h3 => h1 ⟨w, ⟨subset_closure hw, h3⟩, rfl⟩⟩, rfl⟩

theorem ray_conn (s : Side) : IsPreconnected s.ray := by
  cases s
  · have : Side.left.ray = Iio 0 := by ext x; show 0 < -1 * x ↔ x < 0; constructor <;> intro h <;> linarith
    rw [this]; exact isPreconnected_Iio
  · have : Side.right.ray = Ioi 0 := by ext x; show 0 < 1 * x ↔ 0 < x; rw [one_mul]
    rw [this]; exact isPreconnected_Ioi

theorem ray_mem {s : Side} {m : ℝ} (h : 0 < m) : s.sign * m ∈ s.ray := by
  cases s
  · show 0 < -1 * (-1 * m); linarith
  · show 0 < 1 * (1 * m); linarith

theorem ends_turn (Φ : Strand A) : Φ.a.turn pole = Φ.b.turn (pt 0) := by
  have h : ∀ i, (endA i).turn pole = (endB i).turn (pt 0) := by
    have e0 : exchange pole = pt 0 := N15_7.stripChart_exchange.1.2.2
    have e1 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
    intro i
    cases i
    · exact e0
    · exact e1.symm
  exact h Φ.i

variable {Φ : Strand A} {Z : Set Sph} {z : Pt}

/-- **Beside the middle.** A connected part of the lane off the path which comes to the open middle lies in the domain of the goal. -/
theorem mid_side (h : Posed Φ Z z) {G : Set Sph} (hG : IsPreconnected G) (hK : G ⊆ half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace))
    (hV : ∀ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V → z.d.region ⊆ V → G ⊆ V) {q : Sph} (hq : q ∈ closure G)
    (hx : q ∈ z.x.openTrace) : G ⊆ z.d.region := by
  obtain ⟨φ, V, L, -, hRV⟩ := h.lane
  have GV := hV φ V L hRV
  set t := (N11_4Sdp.chartSide Φ.i Φ.s).opp with ht
  set U := z.d.region with hU
  have fc : ContinuousOn φ (closure half) := L.chart.2
  have hPc : IsClosed z.P.trace := N9_8.isClosed_trace _
  have hsub : ⋃ t, (flk Φ z.x z.y t).trace ⊆ (flk Φ z.x z.y Φ.s).trace ∪ z.x.trace := iUnion_subset fun t => by
    by_cases h : t = Φ.s
    · rw [h]; exact subset_union_left
    · rw [show flk Φ z.x z.y t = z.x from ite_eq_right h]; exact subset_union_right
  have hVo : V ⊆ half \ ((flk Φ z.x z.y Φ.s).trace ∪ z.x.trace) := comp_sub L.comp
  -- each point of the closed half plane which is not over the path is beside the domain or beside its complement
  have dich : ∀ u ∈ closure half, φ u ∉ z.P.trace → (∀ᶠ w in 𝓝[half] u, φ w ∈ U) ∨ ∀ᶠ w in 𝓝[half] u, φ w ∉ U := by
    intro u hu hP
    have h1 : {w | φ w ∉ z.P.trace} ∈ 𝓝[half] u :=
      ((fc u hu).mono_left (nhdsWithin_mono _ subset_closure)).eventually (hPc.isOpen_compl.mem_nhds hP)
    obtain ⟨W, w1, w2, w3, w4⟩ := half_local h1
    have h2 : φ '' W ⊆ half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace) := by
      rintro _ ⟨w, hw, rfl⟩
      have h3 := hVo (L.chart.1.2.2.1.mapsTo (w4 hw))
      exact ⟨h3.1, fun h4 => h4.elim (fun h5 => h3.2 (hsub h5)) (w1 hw)⟩
    have h3 : IsPreconnected (φ '' W) := w3.image _ (fc.mono (w4.trans subset_closure))
    by_cases hm : (φ '' W ∩ U).Nonempty
    · exact Or.inl (mem_of_superset w2 fun w hw => comp_max h.region h3 h2 hm (mem_image_of_mem φ hw))
    · exact Or.inr (mem_of_superset w2 fun w hw h4 => hm ⟨φ w, mem_image_of_mem φ hw, h4⟩)
  have nb : ∀ u ∈ closure half, (𝓝[half] u).NeBot := fun u hu => mem_closure_iff_nhdsWithin_neBot.1 hu
  have hpole : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  -- the goal
  have gp : φ pole = z.d.f pole := (L.goal.trans (ends_turn Φ)).trans h.goal.symm
  have good_pole : ∀ᶠ w in 𝓝[half] pole, φ w ∈ U := by
    refine (dich pole hpole (by rw [L.goal, ends_turn]; exact h.aim)).resolve_right fun hbad => ?_
    obtain ⟨O, hO, hp, hOb⟩ := mem_nhdsWithin.1 hbad
    obtain ⟨N, hN, hN0, hNp⟩ := pull L.chart L.inj hpole hO hp
    have h1 : ∀ᶠ w in 𝓝[half] pole, z.d.f w ∈ N :=
      ((h.chart.2 pole hpole).mono_left (nhdsWithin_mono _ subset_closure)).eventually (hN.mem_nhds (gp ▸ hN0))
    have := nb pole hpole
    obtain ⟨w, hw, hw'⟩ := (h1.and self_mem_nhdsWithin).exists
    have h2 : z.d.f w ∈ U := mem_image_of_mem _ hw'
    obtain ⟨y, hy, e⟩ := hNp _ ⟨hw, hRV h2⟩
    exact hOb ⟨hy.2, hy.1⟩ (e.symm ▸ h2)
  have opn : ∀ Q : Sph → Prop, IsOpen {r : ℝ | ∀ᶠ w in 𝓝[half] realPt r, Q w} := fun Q => by
    refine isOpen_iff_mem_nhds.2 fun r hr => ?_
    obtain ⟨O, hO, hp, hOb⟩ := mem_nhdsWithin.1 hr
    have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    exact mem_of_superset ((hO.preimage hc).mem_nhds hp) fun r' hr' => mem_nhdsWithin.2 ⟨O, hO, hr', hOb⟩
  have cl : ∀ r : ℝ, realPt r ∈ closure half := N11_4Rtw.real_cl
  have mid : ∀ r ∈ t.ray, φ (realPt r) ∈ z.x.openTrace := fun r hr => L.bank_mid ▸ mem_image_of_mem φ (mem_image_of_mem realPt hr)
  -- all of the ray of the middle
  have all : t.ray ⊆ {r : ℝ | ∀ᶠ w in 𝓝[half] realPt r, φ w ∈ U} := by
    refine (ray_conn t).subset_left_of_subset_union (opn _) (opn fun w => φ w ∉ U) ?_ ?_ ?_
    · refine disjoint_left.2 fun r h1 h2 => ?_
      have := nb _ (cl r)
      obtain ⟨w, h3, h4⟩ := (Filter.Eventually.and (show ∀ᶠ w in 𝓝[half] realPt r, φ w ∈ U from h1) (show ∀ᶠ w in 𝓝[half] realPt r, φ w ∉ U from h2)).exists
      exact h4 h3
    · exact fun r hr => dich _ (cl r) fun h1 => disjoint_left.1 h.off h1 (mid r hr)
    · obtain ⟨O, hO, hp, hOb⟩ := mem_nhdsWithin.1 good_pole
      obtain ⟨m, hm, hm0⟩ := (((N11_4Rtw.line_pole t).eventually (hO.mem_nhds hp)).and (eventually_gt_atTop 0)).exists
      exact ⟨_, ray_mem hm0, mem_nhdsWithin.2 ⟨O, hO, hm, hOb⟩⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := (L.bank_mid ▸ hx : q ∈ bank φ t)
  obtain ⟨O, hO, hp, hOb⟩ := mem_nhdsWithin.1 (all hr)
  obtain ⟨N, hN, hN0, hNp⟩ := pull L.chart L.inj (cl r) hO hp
  obtain ⟨p, h1, h2⟩ := mem_closure_iff.1 hq N hN (e ▸ hN0)
  obtain ⟨y, hy, e'⟩ := hNp p ⟨h1, GV h2⟩
  exact comp_max h.region hG hK ⟨p, h2, e' ▸ hOb ⟨hy.2, hy.1⟩⟩

end IGBlueprint.Lib.N11_4Ssn
