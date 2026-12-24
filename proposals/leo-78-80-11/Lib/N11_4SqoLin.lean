import IGBlueprint.Lib.N11_4TffGat
import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N7_3FinTrav
import IGBlueprint.Lib.N11_4ScwOrd
import IGBlueprint.Lib.S2_N11_4Access

/-! # Node 11.4, `FitStep`: connected sets on the boundary of the half plane

`adj`: a connected set off a closed set `J` lies beside one component of the half plane off `J`. `unlink`: two disjoint connected sets are not linked on the line.
`gap`: the same if one of them holds an end of the line. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

theorem half_o : IsOpen half := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

theorem real_cont : Continuous fun r : ℝ => realPt r := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem real_inj {r r' : ℝ} (h : realPt r = realPt r') : r = r' := Complex.ofReal_injective (OnePoint.coe_injective h)

theorem real_fin (r : ℝ) : realPt r ≠ pole := OnePoint.coe_ne_infty _

/-- **A connected set off `J` lies beside one component.** -/
theorem adj {J E : Set Sph} (hJ : IsClosed J) (hE : IsPreconnected E) (hs : E ⊆ closure half) (hd : Disjoint E J) {q e : Sph} (he : e ∈ E)
    (h : e ∈ closure (connectedComponentIn (half \ J) q)) {e' : Sph} (he' : e' ∈ E) : connectedComponentIn (half \ J) q ∈ 𝓝[half] e' := by
  set C := connectedComponentIn (half \ J) q with hC
  let u : Set Sph := interior (C ∪ halfᶜ)
  let v : Set Sph := interior (Cᶜ ∪ halfᶜ)
  have hu : ∀ p ∈ E, p ∈ closure C → p ∈ u := fun p hp hc => by
    have h1 := N11_4Tff.comp_nhds hJ hc (disjoint_left.1 hd hp)
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    exact mem_of_superset hO fun y hy => (em (y ∈ half)).imp (fun k => hO' ⟨hy, k⟩) id
  have hv : ∀ p, p ∉ closure C → p ∈ v := fun p hp => by
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hp) fun y hy => Or.inl fun h => hy (subset_closure h)
  have hin : e' ∈ u := by
    by_contra hn
    obtain ⟨p, hp, hpu, hpv⟩ := hE u v isOpen_interior isOpen_interior
      (fun p hp => (em (p ∈ closure C)).imp (hu p hp) (hv p)) ⟨e, he, hu e he h⟩ ⟨e', he', hv _ fun k => hn (hu _ he' k)⟩
    obtain ⟨y, hy, hyh⟩ := mem_closure_iff.1 (hs hp) (u ∩ v) (isOpen_interior.inter isOpen_interior) ⟨hpu, hpv⟩
    rcases interior_subset hy.1 with h1 | h1
    · rcases interior_subset hy.2 with h2 | h2
      · exact h2 h1
      · exact h2 hyh
    · exact h1 hyh
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, mem_interior_iff_mem_nhds.1 hin, ?_⟩
  rintro y ⟨h1 | h1, h2⟩
  · exact h1
  · exact absurd h2 h1

/-- A set which is near a point of the closed half plane has it in its closure. -/
theorem cl_of_nhds {S : Set Sph} {p : Sph} (hp : p ∈ closure half) (h : S ∈ 𝓝[half] p) : p ∈ closure S := by
  obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  refine mem_closure_iff_nhds.2 fun T hT => ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hp (O ∩ T) (inter_mem hO hT)
  exact ⟨y, hy.2, hO' ⟨hy.1, hy'⟩⟩

theorem value_cont : ContinuousOn value {pole}ᶜ := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => exact (OnePoint.continuousAt_coe).2 continuousAt_id

theorem value_im {p : Sph} (hp : p ∈ closure half) (hn : p ≠ pole) : 0 ≤ (value p).im := by
  rcases N7_3Fin.closed_cases hp with ⟨w, hw, rfl⟩ | h | ⟨x, rfl⟩
  · exact le_of_lt hw
  · exact absurd h hn
  · exact (Complex.ofReal_im x).ge

/-- **Two disjoint connected sets are not linked on the line.** -/
theorem unlink {J K : Set Sph} (hJ : IsClosed J) (cJ : IsPreconnected J) (sJ : J ⊆ closure half) (cK : IsPreconnected K) (sK : K ⊆ closure half)
    (hd : Disjoint K J) {a x b : ℝ} (hax : a < x) (hxb : x < b) (ha : realPt a ∈ J) (hb : realPt b ∈ J) (hx : realPt x ∈ K) (hp : pole ∈ K) : False := by
  obtain ⟨T, hT, hT', hc, hh⟩ := half_local (q := realPt x) (s := Jᶜ) (mem_nhdsWithin_of_mem_nhds (hJ.isOpen_compl.mem_nhds (disjoint_left.1 hd hx)))
  have xT : realPt x ∈ closure T := cl_of_nhds (sK hx) hT'
  obtain ⟨q, hq⟩ : T.Nonempty := closure_nonempty_iff.1 ⟨_, xT⟩
  set C := connectedComponentIn (half \ J) q with hC
  have TC : T ⊆ C := hc.subset_connectedComponentIn hq fun p hp => ⟨hh hp, hT hp⟩
  have xC : realPt x ∈ closure C := closure_mono TC xT
  have pC : pole ∈ closure C := cl_of_nhds (sK hp) (adj hJ cK sK hd hx xC hp)
  have Ch : C ⊆ half := fun p hp => (connectedComponentIn_subset _ _ hp).1
  have CJ : ∀ p ∈ C, p ∉ J := fun p hp => (connectedComponentIn_subset _ _ hp).2
  let v : Sph → ℂ := fun p => value p - x
  have hv : ContinuousOn v {pole}ᶜ := value_cont.sub continuousOn_const
  have vi : ∀ {p q : Sph}, p ≠ pole → q ≠ pole → v p = v q → p = q := fun {p q} h h' e => by
    rw [← N17_2Chart.pt_value h, ← N17_2Chart.pt_value h', sub_left_injective e]
  have vr : ∀ y : ℝ, v (realPt y) = ((y - x : ℝ) : ℂ) := fun y => by rw [Complex.ofReal_sub]; rfl
  have vim : ∀ p ∈ closure half, p ≠ pole → 0 ≤ (v p).im := fun p hp hn => by
    have e : (v p).im = (value p).im := by show (value p - x).im = _; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [e]; exact value_im hp hn
  have fJ : ∀ p ∈ J, p ≠ pole := fun p hpJ e => disjoint_left.1 hd hp (e ▸ hpJ)
  have fC : ∀ p ∈ C, p ≠ pole := fun p hp => N11_4Tfr.half_fin (Ch hp)
  have kJ : IsCompact (v '' J) := hJ.isCompact.image_of_continuousOn (hv.mono fJ)
  have kC : IsPreconnected (insert 0 (v '' C)) := by
    refine (isPreconnected_connectedComponentIn.image v (hv.mono fC)).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    have h3 : v (realPt x) = 0 := by rw [vr, sub_self, Complex.ofReal_zero]
    rw [← h3]
    exact ((hv _ (real_fin x)).mono fC).mem_closure_image xC
  obtain ⟨M, hM⟩ := kJ.isBounded.exists_norm_le
  obtain ⟨c, hcC, hcM⟩ : ∃ c ∈ C, M < ‖v c‖ := by
    by_contra hn
    push Not at hn
    refine N11_4Scw.not_bdd Ch pC (isBounded_iff_forall_norm_le.2 ⟨M + ‖(x : ℂ)‖, ?_⟩)
    rintro _ ⟨p, hp, rfl⟩
    have : value p = v p + x := (sub_add_cancel _ _).symm
    rw [this]
    exact (norm_add_le _ _).trans (by gcongr; exact hn p hp)
  obtain ⟨z, hz, q, hq, e⟩ := N10_8Fin.cross_far kJ (cJ.image v (hv.mono fJ)) (by rintro _ ⟨p, hp, rfl⟩; exact vim p (sJ hp) (fJ p hp))
    (sub_neg.2 hax) (sub_pos.2 hxb) ⟨_, ha, vr a⟩ ⟨_, hb, vr b⟩ kC (by rintro _ (rfl | ⟨p, hp, rfl⟩); exacts [le_rfl, vim p (subset_closure (Ch hp)) (fC p hp)])
    (mem_insert _ _) (mem_insert_of_mem _ (mem_image_of_mem v hcC)) fun z hz => (hM z hz).trans_lt hcM
  rcases hz with rfl | ⟨p, hpC, rfl⟩
  · have : q = realPt x := vi (fJ q hq) (real_fin x) (by rw [e, vr, sub_self, Complex.ofReal_zero])
    exact disjoint_left.1 hd hx (this ▸ hq)
  · exact CJ p hpC (vi (fJ q hq) (fC p hpC) e ▸ hq)

theorem exch_real {r : ℝ} (hr : r ≠ 0) : exchange (realPt r) = realPt (-r⁻¹) := DefectA03.exchange_realPt hr

/-- The same on one side of the line, if one of the sets holds an end of the line. -/
theorem gap {J K : Set Sph} (hJ : IsClosed J) (cJ : IsPreconnected J) (sJ : J ⊆ closure half) (cK : IsPreconnected K) (sK : K ⊆ closure half)
    (hd : Disjoint K J) {a x b : ℝ} (hax : a < x) (hxb : x < b) (hs : 0 < a ∨ b < 0) (ha : realPt a ∈ J) (hb : realPt b ∈ J) (hx : realPt x ∈ K)
    (hp : pt 0 ∈ K ∨ pole ∈ K) : False := by
  rcases hp with hp | hp
  · have ec : Continuous exchange := N17_2Rev.continuous_exchange
    have ei : Function.Injective exchange := fun p q h => by
      have := congrArg exchange h
      rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    have em : MapsTo exchange (closure half) (closure half) := N3_2.mapsTo_exchange
    have a0 : a ≠ 0 := by rcases hs with h | h; exacts [h.ne', (hax.trans (hxb.trans h)).ne]
    have x0 : x ≠ 0 := by rcases hs with h | h; exacts [(h.trans hax).ne', (hxb.trans h).ne]
    have b0 : b ≠ 0 := by rcases hs with h | h; exacts [(h.trans (hax.trans hxb)).ne', h.ne]
    have mono : ∀ {y z : ℝ}, y < z → (0 < y ∨ z < 0) → -y⁻¹ < -z⁻¹ := fun {y z} h k => by
      rcases k with k | k
      · exact neg_lt_neg ((inv_lt_inv₀ (k.trans h) k).2 h)
      · exact neg_lt_neg ((inv_lt_inv_of_neg k (h.trans k)).2 h)
    refine unlink (J := exchange '' J) (K := exchange '' K) (hJ.isCompact.image ec).isClosed (cJ.image _ ec.continuousOn) (em.mono_left sJ).image_subset
      (cK.image _ ec.continuousOn) (em.mono_left sK).image_subset ((disjoint_image_iff ei).2 hd) (mono hax (hs.imp_right hxb.trans)) (mono hxb (hs.imp_left fun h => h.trans hax))
      ⟨_, ha, exch_real a0⟩ ⟨_, hb, exch_real b0⟩ ⟨_, hx, exch_real x0⟩ ⟨_, hp, N7_1C.exchange_zero⟩
  · exact unlink hJ cJ sJ cK sK hd hax hxb ha hb hx hp

end IGBlueprint.Lib.N11_4Sqo
