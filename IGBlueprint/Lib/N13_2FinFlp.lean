import IGBlueprint.Lib.N13_2FinWal
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 13.2: the inclusion between the turned regions

`inc_exchange`: an inclusion for passes along `s`, conjugated by the exchange of `0` and `∞`, is an
inclusion for passes along the opposite side. `flip_mv`: the turned walls correspond.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint
open IGBlueprint.Lib.N6_4Fin (realPt_mem pole_mem pt_ne_pole)
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb sign_opp sign_sq sign_ne realPt_zero)
open N3_2 (exchange_exchange)

variable {s : Side} {F : SphereMap} {T : ℝ ≃o ℝ} {a b : ℝ}

theorem oo (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem ex_real {y : ℝ} (hy : y ≠ 0) : exchange (realPt y) = realPt (-y⁻¹) :=
  DefectA03.exchange_realPt hy

theorem emb_exchange (hF : Emb F) (h0 : F (pt 0) = pt 0) : Emb (exchange ∘ F ∘ exchange) := by
  have hc := N17_2Rev.continuous_exchange
  have hm := N17_2Raw.mapsTo_exchange
  have hi : Function.Injective exchange := fun x y h => by
    rw [← exchange_exchange x, h, exchange_exchange]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hc.comp_continuousOn (hF.cont.comp hc.continuousOn hm)
  · exact hi.injOn.comp (hF.inj.comp hi.injOn hm) (mapsTo_univ _ _)
  · simp only [Function.comp_apply]
    rw [N6_3.exchange_pole, h0, N6_3.exchange_zero]
  · exact N17_2Raw.mapsTo_exchange_half.comp (hF.up.comp N17_2Raw.mapsTo_exchange_half)
  · have hne : ∀ z ∈ H, z ≠ 0 := by
      rintro z hz rfl
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
    have hinv : ∀ z ∈ H, -z⁻¹ ∈ H := by
      intro z hz
      show 0 < (-z⁻¹).im
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hz (Complex.normSq_pos.2 (hne z hz))
    have h1 : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) H := fun z hz =>
      (differentiableAt_inv (hne z hz)).neg.differentiableWithinAt
    have h2 : DifferentiableOn ℂ (fun z : ℂ => -(localCoord F (-z⁻¹))⁻¹) H := by
      have h3 := hF.diff.comp h1 hinv
      exact (h3.inv fun z hz => hne _ (hF.mapsH (hinv z hz))).neg
    refine h2.congr fun z hz => ?_
    show value (exchange (F (exchange (pt z)))) = _
    rw [N6_3.exchange_pt (hne z hz), hF.pt_eq (hinv z hz), N6_3.exchange_pt
      (hne _ (hF.mapsH (hinv z hz)))]
    rfl

/-- **The turned inclusion.** -/
theorem inc_exchange (hF : Inc s F T a b) : ∃ T' a' b',
    Inc s.opp (exchange ∘ F ∘ exchange) T' a' b' ∧
      ∀ r, 0 < r → reO s.opp T' r⁻¹ = (reO s T r)⁻¹ := by
  have ha := hF.incl.apos
  have hab := hF.incl.ab
  have hb : 0 < b := ha.trans hab
  have hoff : ∀ y : ℝ, y ≠ 0 → y ∉ Gap s.opp b⁻¹ a⁻¹ → -y⁻¹ ∉ Gap s a b := by
    intro y hy hn h
    have h1 : s.opp.sign * -y⁻¹ ∈ Icc a b := h
    apply hn
    show s.opp.opp.sign * y ∈ Icc b⁻¹ a⁻¹
    rw [oo]
    have e : s.opp.sign * -y⁻¹ = (s.sign * y)⁻¹ := by
      rw [sign_opp, neg_mul_neg]
      cases s <;> simp [Side.sign, inv_neg]
    rw [e] at h1
    have h2 : 0 < (s.sign * y)⁻¹ := ha.trans_le h1.1
    have h3 : 0 < s.sign * y := inv_pos.1 h2
    exact ⟨inv_le_of_inv_le₀ h3 h1.2, (le_inv_comm₀ ha h3).1 h1.1⟩
  have hT0 : ∀ y : ℝ, y ≠ 0 → T y ≠ 0 := fun y hy h => hy (T.injective (h.trans hF.zero.symm))
  have hval : ∀ y : ℝ, y ≠ 0 → y ∉ Gap s.opp b⁻¹ a⁻¹ →
      (exchange ∘ F ∘ exchange) (realPt y) = realPt (-(T (-y⁻¹))⁻¹) := by
    intro y hy hn
    have h1 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy)
    simp only [Function.comp_apply]
    rw [ex_real hy, hF.real _ (hoff y hy hn), ex_real (hT0 _ h1)]
  have hfix : (exchange ∘ F ∘ exchange) (pt 0) = pt 0 := by
    simp only [Function.comp_apply]
    rw [N6_3.exchange_zero, hF.emb.inf, N6_3.exchange_pole]
  obtain ⟨T', hT'⟩ := Inc.of_emb (s := s.opp) (a := b⁻¹) (b := a⁻¹) (emb_exchange hF.emb hF.fix)
    (inv_pos.2 hb) ((inv_lt_inv₀ hb ha).2 hab) hfix (fun y hy => by
      by_cases hy0 : y = 0
      · exact ⟨0, by rw [hy0, realPt_zero, hfix]⟩
      · exact ⟨_, hval y hy0 hy⟩) (by
      obtain ⟨j, hj0, hj⟩ := hF.miss
      have hj1 : j ≠ 0 := by rintro rfl; simp at hj0
      refine ⟨-j⁻¹, ?_⟩
      rintro ⟨x, hx, e⟩
      refine hj ⟨exchange x, N17_2Raw.mapsTo_exchange hx, ?_⟩
      have h1 := congrArg exchange e
      simp only [Function.comp_apply] at h1
      rw [exchange_exchange, ex_real (neg_ne_zero.2 (inv_ne_zero hj1))] at h1
      rw [h1]
      congr 1
      field_simp)
  refine ⟨T', _, _, hT', fun r hr => ?_⟩
  have h2 : s.opp.sign * r⁻¹ ≠ 0 := mul_ne_zero (sign_ne _) (inv_ne_zero hr.ne')
  have h3 : s.opp.sign * r⁻¹ ∉ Gap s.opp b⁻¹ a⁻¹ := gap_side (inv_pos.2 hb) (by
    rw [← mul_assoc, sign_sq, one_mul]; exact (inv_pos.2 hr).le)
  have h4 := hT'.real _ h3
  rw [hval _ h2 h3] at h4
  have h5 := N7_3Fin.realPt_inj h4
  rw [reO_apply, ← h5, reO_apply]
  have e : -(s.opp.sign * r⁻¹)⁻¹ = s.sign * r := by
    rw [sign_opp]
    cases s <;> simp [Side.sign]
  rw [e, sign_opp]
  cases s <;> simp [Side.sign]

/-- **The turned walls correspond.** -/
theorem flip_mv {T T' : ℝ ≃o ℝ} (h0 : T 0 = 0) {u : Wall} (hu : u.valid)
    (h : ∀ r, 0 < r → T' r⁻¹ = (T r)⁻¹) : (mvU T u).flip = mvU T' u.flip := by
  rw [flip_eq hu, flip_eq (mvU_valid h0 hu)]
  unfold mvU mvM
  simp only
  congr 1
  · rw [top_eq, top_eq]
    simp only [List.map_map]
    rfl
  · rw [← List.map_reverse, List.map_map, List.map_map]
    refine List.map_congr_left fun m hm => ?_
    refine Prod.ext ?_ rfl
    show (T m.1)⁻¹ = T' (m.1)⁻¹
    exact (h _ (((N7_3Fin.valid_iff u).1 hu).2 m (List.mem_reverse.1 hm))).symm

end IGBlueprint.Lib.N13_2Fin
