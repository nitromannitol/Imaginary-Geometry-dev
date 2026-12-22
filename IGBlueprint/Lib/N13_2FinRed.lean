import IGBlueprint.Lib.N13_2FinLft
import IGBlueprint.Lib.N13_2FinSpl
import IGBlueprint.Lib.N13_2FinOne
import IGBlueprint.Lib.N13_2FinFlp

/-!
# Node 13.2: domination by the law without shields

`two_ac`: the bare law under an embedding which is real off two compact intervals. `base_ac`: the reference law
of a pair of stubs between shields is absolutely continuous with respect to the one in the whole half-plane.
`domination`: the second part of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb realPt_inj realPt_not_half closed_cases)
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem aff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ}

/-- **The bare law under an inclusion with a gap on each side.** -/
theorem two_ac (hk : ordinary k) {h : SphereMap} (hh : Emb h) (h0 : h (pt 0) = pt 0) {a b : Side → ℝ}
    (ha : ∀ s, 0 < a s) (hab : ∀ s, a s < b s)
    (hr : ∀ s : Side, ∀ x : ℝ, 0 < x → x ∉ Icc (a s) (b s) → ∃ t, h (realPt (s.sign * x)) = realPt t) :
    (chordal k .bare).map (fun c => c.map h) ≪ chordal k .bare := by
  obtain ⟨q, g, hq, hg, q0, g0, hqg, qr, gl, surj⟩ := split hh h0
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  -- the inner map
  have gr : ∀ y ∉ Gap .left (a .right) (b .right), ∃ y', g (realPt y) = realPt y' := by
    intro y hy
    rcases lt_trichotomy y 0 with h1 | h1 | h1
    · obtain ⟨t, -, ht⟩ := gl y h1
      exact ⟨t, ht⟩
    · exact ⟨0, by rw [h1]; exact g0⟩
    · obtain ⟨t, ht⟩ := hr .right y h1 fun h => hy (by simpa [Gap, Side.opp, Side.sign] using h)
      simp only [Side.sign, one_mul] at ht
      have hm := realPt_mem y
      rcases closed_cases (hg.maps hm) with h2 | h2 | h2
      · have h3 := hq.up h2
        rw [hqg _ hm, ht] at h3
        exact (realPt_not_half t h3).elim
      · have h3 := hqg _ hm
        rw [h2, hq.inf, ht] at h3
        exact absurd h3.symm (OnePoint.coe_ne_infty _)
      · exact h2
  have ac1 := one_ac hk hg (ha .right) (hab .right) g0 gr
  -- the outer map
  obtain ⟨α, hα, eα⟩ := gl (-(a .left)) (by linarith [ha .left])
  obtain ⟨β, hβ, eβ⟩ := gl (-(b .left)) (by linarith [ha .left, hab .left])
  have hmono := emb_mono hg (l := -(b .left) - 1) (r := 0) fun t ht => by
    obtain ⟨x, -, hx⟩ := gl t ht.2
    exact ⟨x, hx⟩
  have val : ∀ {y t : ℝ}, g (realPt y) = realPt t → (value (g (realPt y))).re = t := fun e => by rw [e]; rfl
  have hβα : β < α := by
    have := hmono (a := -(b .left)) (b := -(a .left)) ⟨by linarith, by linarith [ha .left, hab .left]⟩
      ⟨by linarith [hab .left], by linarith [ha .left]⟩ (by linarith [hab .left])
    simp only at this
    rwa [val eα, val eβ] at this
  have qr' : ∀ y ∉ Gap .right (-α) (-β), ∃ y', q (realPt y) = realPt y' := by
    intro x hx
    rcases lt_trichotomy x 0 with h1 | h1 | h1
    · obtain ⟨y, hy, ey⟩ := surj x h1
      have hm := realPt_mem y
      rw [← ey, hqg _ hm]
      obtain ⟨t, ht⟩ := hr .left (-y) (by linarith) (fun hI => hx (by
        have hml := emb_mono hg (l := min y (-(b .left)) - 1) (r := 0) fun t ht => by
          obtain ⟨x, -, hx⟩ := gl t ht.2
          exact ⟨x, hx⟩
        have l1 := min_le_left y (-(b .left))
        have l2 := min_le_right y (-(b .left))
        have i0 : y ∈ Ioo (min y (-(b .left)) - 1) 0 := ⟨by linarith, hy⟩
        have i1 : -(b .left) ∈ Ioo (min y (-(b .left)) - 1) 0 := ⟨by linarith, by linarith [ha .left, hab .left]⟩
        have i2 : -(a .left) ∈ Ioo (min y (-(b .left)) - 1) 0 :=
          ⟨by linarith [hab .left], by linarith [ha .left]⟩
        have j1 := (hml.le_iff_le i1 i0).2 (by linarith [hI.2])
        have j2 := (hml.le_iff_le i0 i2).2 (by linarith [hI.1])
        rw [val eβ, val ey] at j1
        rw [val eα, val ey] at j2
        show Side.right.opp.sign * x ∈ Icc (-α) (-β)
        simp only [Side.opp, Side.sign, neg_mul, one_mul]
        exact ⟨by linarith, by linarith⟩))
      simp only [Side.sign, neg_mul, one_mul, neg_neg] at ht
      exact ⟨t, ht⟩
    · exact ⟨0, by rw [h1]; exact q0⟩
    · exact qr x h1
  have ac2 := one_ac hk hq (by linarith : 0 < -α) (by linarith : -α < -β) q0 qr'
  -- the composition
  have m1 := N14_1.aemeasurable_map_chordal hk.1 N1_3.ordered_bare hg.cont
  have m2 := N14_1.aemeasurable_map_chordal hk.1 N1_3.ordered_bare hq.cont
  have e : (chordal k .bare).map (fun c => c.map h) =
      ((chordal k .bare).map fun c => c.map g).map fun c => c.map q := by
    rw [AEMeasurable.map_map_of_aemeasurable (m2.mono_ac ac1) m1]
    refine Measure.map_congr ?_
    filter_upwards [N3_2.ae_trace hk.1 N1_3.ordered_bare] with c hc
    show c.map h = (c.map g).map q
    rw [N17_2Chart.map_map hK hK hc hg.cont hg.maps hq.cont]
    exact N17_2Chart.map_congr hc fun z hz => (hqg z hz).symm
  rw [e]
  exact (ac_map ac1 m2).trans ac2

/-- **The reference law between shields is dominated by the one in the half-plane.** -/
theorem base_ac (hk : ordinary k) {G : Channel} (hG : G.good) {e : StubPair} {n : ℝ}
    (he : e.inside G.region n) (heh : e.inside half n) : G.base k e ≪ whole.base k e := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T⟩ := exists_two hG he
  have hF := (fr_spec hG).img
  set F := fr G with hFd
  obtain ⟨sa', -, -⟩ := stub_map T.emb T.zero T.sa
  obtain ⟨h₁', r₁', s₁'⟩ := exists_slit sa'
  obtain ⟨H₁, eH₁, zH₁, hH₁, rH₁⟩ := lift_slit T.emb T.zero T.sa T.s₁ s₁'
  set J : SphereMap := exchange ∘ H₁ ∘ exchange with hJ
  have eJ : Emb J := emb_exchange eH₁ zH₁
  have zJ : J (pt 0) = pt 0 := by
    show exchange (H₁ (exchange (pt 0))) = pt 0
    rw [N17_2Ends.exchange_pt_zero, eH₁.inf, N17_2Ends.exchange_pole]
  obtain ⟨sb', -, -⟩ := stub_map eJ zJ T.sb
  obtain ⟨h₂', r₂', s₂'⟩ := exists_slit sb'
  obtain ⟨K, eK, zK, hKK, rK⟩ := lift_slit eJ zJ T.sb T.s₂ s₂'
  -- the realness of the double lift
  have hJr : ∀ (s : Side) (m : ℝ), (r₁ s.opp 0)⁻¹ < m → ∃ t, J (realPt (s.sign * m)) = realPt t := by
    intro s m hm
    have p0 := T.s₁.pos s.opp 0 le_rfl
    have hm0 : 0 < m := (inv_pos.2 p0).trans hm
    have hne : s.sign * m ≠ 0 := mul_ne_zero (N13_1Fin.sign_ne s) hm0.ne'
    have e1 : exchange (realPt (s.sign * m)) = realPt (s.opp.sign * m⁻¹) := by
      rw [DefectA03.exchange_realPt hne]
      congr 1
      cases s <;> simp [Side.sign, Side.opp, inv_neg]
    have h1 : m⁻¹ < r₁ s.opp 0 := by
      rw [inv_lt_comm₀ hm0 p0]; exact hm
    have h2 := T.s₁.bank s.opp m⁻¹ (inv_pos.2 hm0) h1
    obtain ⟨t, ht⟩ := rH₁ _ (.inl (image_mono Ioo_subset_Icc_self h2))
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h3 := eH₁.inj (realPt_mem _) pt_zero_mem (ht.trans zH₁.symm)
      have h4 : s.opp.sign * m⁻¹ = 0 := realPt_inj h3
      exact mul_ne_zero (N13_1Fin.sign_ne _) (inv_ne_zero hm0.ne') h4
    refine ⟨-t⁻¹, ?_⟩
    show exchange (H₁ (exchange (realPt (s.sign * m)))) = _
    rw [e1, ht, DefectA03.exchange_realPt ht0]
  have hinv : ∀ s : Side, 0 < (r₁ s.opp 0)⁻¹ := fun s => inv_pos.2 (T.s₁.pos s.opp 0 le_rfl)
  have ac := two_ac hk eK zK (a := fun s => r₂ s 0) (b := fun s => r₂ s (r₁ s.opp 0)⁻¹)
    (fun s => T.s₂.pos s 0 le_rfl) (fun s => T.s₂.mono s (mem_Ici.2 le_rfl) (mem_Ici.2 (hinv s).le) (hinv s)) (by
      intro s x hx hn
      refine rK _ ?_
      rcases lt_or_ge x (r₂ s 0) with h1 | h1
      · exact .inl (image_mono Ioo_subset_Icc_self (T.s₂.bank s x hx h1))
      · obtain ⟨m, hm, rfl⟩ := T.s₂.all s x h1
        right
        rw [T.s₂.val s m hm]
        refine hJr s m (lt_of_not_ge fun hle => hn ⟨h1, ?_⟩)
        exact (T.s₂.mono s).monotoneOn hm (hinv s).le hle)
  -- the charts in the half-plane
  have fH₁ : Fine H₁ := Fine.of_emb eH₁ zH₁
  have T' : Two id e h₁' (h₁' ∘ exchange ∘ h₂') (a.map F) (b.map J) h₁' h₂' r₁' r₂' := by
    refine ⟨Emb.id, rfl, sa', sb', ?_, ?_, s₁', s₂', fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [N61_1.map_id_curve]; exact T.ea
    · rw [← T.eb]
      show (b.map J).map (h₁' ∘ exchange) = _
      have fx : Fine (h₁' ∘ exchange) := (s₁'.fine sa').comp Fine.exch
      rw [N17_2Chart.map_map hK hK T.sb.trace_shut eJ.cont eJ.maps fx.cont]
      refine N17_2Chart.map_congr T.sb.trace_shut fun z hz => ?_
      show h₁' (exchange (exchange (H₁ (exchange z)))) = F (h₁ (exchange z))
      rw [N3_2.exchange_exchange]
      exact hH₁ _ (Fine.exch.maps hz)
  have hwh : whole.good := fun _ h => by cases h
  have b1 := T.base_eq hG he hF hk
  have b2 := T'.base_eq (G := whole) hwh heh (image_id _) hk
  have mH := N14_1.aemeasurable_map_chordal hk.1 N1_3.ordered_bare eK.cont
  have mB := (T'.aem_xi (bare_mid hk)).2.2
  have eq : G.base k e = ((chordal k .bare).map fun c => c.map K).map
      fun C => e.attach (C.map (h₁' ∘ exchange ∘ h₂')) := by
    rw [b1, AEMeasurable.map_map_of_aemeasurable (mB.mono_ac ac) mH]
    refine Measure.map_congr ?_
    filter_upwards [N3_2.ae_trace hk.1 N1_3.ordered_bare] with c hc
    show e.attach (c.map (G.chartB e)) = e.attach ((c.map K).map (h₁' ∘ exchange ∘ h₂'))
    congr 1
    rw [N17_2Chart.map_map hK hK hc eK.cont eK.maps T'.fB.cont]
    refine N17_2Chart.map_congr hc fun z hz => ?_
    rw [T.hB hz]
    show F (h₁ (exchange (h₂ z))) = h₁' (exchange (h₂' (K z)))
    have m2 := (T.s₂.fine T.sb).maps hz
    rw [hKK z hz, ← hH₁ _ (Fine.exch.maps m2)]
    show _ = h₁' (exchange (exchange (H₁ (exchange (h₂ z)))))
    rw [N3_2.exchange_exchange]
  rw [eq, b2]
  exact ac_map ac mB

/-- **Part (2) of the node.** -/
theorem domination (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) {G : Channel} (hG : G.good)
    {e : StubPair} {n : ℝ} (he : e.inside G.region n) (heh : e.inside half n) : G.R p k e ≪ whole.R p k e := by
  have hwh : whole.good := fun _ h => by cases h
  have h1 := (part_two hG hp hw hk he).2.2.2.2.1
  have h2 := (part_two (G := whole) hwh hp hw hk heh).2.2.2.2.1
  exact h1.1.trans ((base_ac hk hG he heh).trans h2.2)

end IGBlueprint.Lib.N13_2Fin
