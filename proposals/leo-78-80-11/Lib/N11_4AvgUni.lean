import IGBlueprint.Lib.N11_4AvgSet
import IGBlueprint.Lib.N11_4AvgPart

/-!
# Node 11.4, the arrival gates: the two discs of a key

`scaled₂`: after an affine map the component of a mark and the component of the end are `Apart` with a constant which depends on
the target only, so one of finitely many disc charts serves. `discs_dis`: the discs of the two marks are disjoint, since the
component of the end joins `0` to `∞` between them. `line_back`: points of the line between a point of a disc and its mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Avg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Rga (Dsk Apart Serves lsph relC relC_pos zp_of_good im_cl mem_cl)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)

variable {J : Junction} {r : Side → ℝ} {k : Key} {a : ChordData} {b ℓ : Side → ℝ}

/-- The chart of the disc about the mark. -/
def aff (β l : ℝ) (L : ℂ → ℂ) : ℂ → ℂ := fun w => (β : ℂ) + (l : ℂ) * L w

theorem scaled₂ (hJ : J.OK) (hk : SlitKey J k) (hd : SlitDomain J k) (C : SlitChart J r k a b ℓ) {s : Side} {t : ℝ}
    (hts : corner J (arriveSide J.e s) = J.e.turn (realPt (t * Real.exp (20 * J.L)))) {P : ℂ} {σ : ℝ} {B O A V : Set Sph}
    {P' : Sph} (X : Place J t P σ B O A V P')
    {u₁ u₂ : ℂ → ℝ} {E₁ E₂ c₀ c₁ b₀ b₁ : ℝ} (h1 : Tfn u₁ E₁) (hc : (c₀ - c₁) ^ 2 = 1) (h1O : ∀ p ∈ O5 J, ext u₁ p = c₀)
    (h1S : ∀ p ∈ S4 J, ext u₁ p = c₁) (h2 : Tfn u₂ E₂) (hb : (b₀ - b₁) ^ 2 = 1) (h2B : ∀ p ∈ B, ext u₂ p = b₀)
    (h2O : ∀ p, p ∉ O → ext u₂ p = b₁) :
    ∃ (l : ℝ) (z : ℂ) (T' : Set ℂ) (W' : Set Sph), 0 < l ∧ 0 < z.im ∧ a.f (pt z) = pt P ∧ ‖z - (s.sign * b s : ℝ)‖ ≤ l ∧
      relC E₂ * (relC E₁ * l) ≤ z.im ∧ Apart (relC E₁) T' W' ∧ ∀ (L : ℂ → ℂ) (R : ℝ), Serves L R T' W' →
        Disjoint (Tn J a) (lsph (aff (s.sign * b s) l L) '' ball 0 1) ∧
        ∀ p ∈ Wn J a b s, ∃ w ∈ N11_4Avg.hd R, lsph (aff (s.sign * b s) l L) w = p := by
  set β : ℝ := s.sign * b s with hβ
  have hβW : pt (β : ℂ) ∈ Wn J a b s := mem_connectedComponentIn (mk_W hJ C s)
  have hWp : pole ∉ Wn J a b s := fun h =>
    disjoint_left.1 (T_W hJ C s) (mem_connectedComponentIn (pole_T hJ C)) h
  have hWr : Wn J a b s ⊆ range (fun w : ℂ => (w : Sph)) := fun p hp => by
    induction p using OnePoint.rec with
    | infty => exact absurd hp hWp
    | coe w => exact ⟨w, rfl⟩
  have hWC : IsCompact (pt ⁻¹' Wn J a b s) :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff hWr).2 (W_closed hJ C s).isCompact
  have hWpre : IsPreconnected (pt ⁻¹' Wn J a b s) :=
    isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe hWr
  -- a second point
  have hℓ : pt ((s.sign * ℓ s : ℝ) : ℂ) ∈ Wn J a b s := by
    refine (isPreconnected_Icc.image (fun v => realPt (s.sign * v)) (side_line s).continuousOn).subset_connectedComponentIn
      (s := (fun v => realPt (s.sign * v)) '' Icc (ℓ s) (b s)) (F := closure half ∩ a.f ⁻¹' O5 J)
      ⟨b s, ⟨(C.short s).2.le, le_rfl⟩, rfl⟩ ?_ ⟨ℓ s, ⟨le_rfl, (C.short s).2.le⟩, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨N2_9.realPt_mem_closure_half _, far_O5 hJ (C.middle s v hv)⟩
  obtain ⟨m, hm, hmax⟩ := hWC.exists_isMaxOn ⟨_, hβW⟩ (f := fun v : ℂ => ‖v - (β : ℂ)‖) (by fun_prop)
  have hl : 0 < ‖m - (β : ℂ)‖ := by
    refine lt_of_lt_of_le ?_ (hmax hℓ)
    show 0 < ‖((s.sign * ℓ s : ℝ) : ℂ) - (β : ℂ)‖
    rw [norm_pos_iff, sub_ne_zero]
    intro e
    have h3 : s.sign * ℓ s = s.sign * b s := ofReal_injective e
    exact (C.short s).2.ne (mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h3)
  obtain ⟨z, hz, hzP, hzW, hzi⟩ := base_facts hJ hk hd C hts X h1 hc h1O h1S h2 hb h2B h2O hm hl
  set l : ℝ := ‖m - (β : ℂ)‖ with hld
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  set h : Sph ≃ₜ Sph := (dilationHomeo hl.ne').trans (SphereRiemann.shiftH (β : ℂ)) with hh
  have hhp : ∀ v : ℂ, h (pt v) = pt (l * v + β) := fun v => rfl
  have hback : ∀ v : ℂ, (l : ℂ) * ((l : ℂ)⁻¹ * (v - β)) + β = v := fun v => by rw [mul_inv_cancel_left₀ hlc, sub_add_cancel]
  have him : ∀ v : ℂ, ((l : ℂ) * v + β).im = l * v.im := fun v => by rw [add_im, ofReal_im, add_zero, im_ofReal_mul]
  refine ⟨l, z, {v | pt (l * v + β) ∈ Wn J a b s}, h ⁻¹' Tn J a, hl, hz, hzP, hmax hzW, hzi, ?_, fun L R hs => ⟨?_, fun p hp => ?_⟩⟩
  · refine ⟨?_, ?_, fun v hv => ?_, fun v hv => ?_, h.isPreconnected_preimage.2 isPreconnected_connectedComponentIn,
      mem_connectedComponentIn (pole_T hJ C), fun p hp => ?_, ⟨(l : ℂ)⁻¹ * (0 - β), ?_⟩, fun v hv w hw => ?_⟩
    · have e : {v : ℂ | pt (l * v + β) ∈ Wn J a b s} = (fun w : ℂ => (l : ℂ)⁻¹ * (w - β)) '' (pt ⁻¹' Wn J a b s) := by
        ext v
        constructor
        · exact fun hv => ⟨l * v + β, hv, by show (l : ℂ)⁻¹ * (l * v + β - β) = v; rw [add_sub_cancel_right, inv_mul_cancel_left₀ hlc]⟩
        · rintro ⟨w, hw, rfl⟩
          show pt (l * ((l : ℂ)⁻¹ * (w - β)) + β) ∈ Wn J a b s
          rw [hback]; exact hw
      rw [e]
      exact hWpre.image _ (by fun_prop)
    · show pt ((l : ℂ) * 0 + β) ∈ Wn J a b s
      rw [mul_zero, zero_add]; exact hβW
    · have h3 := im_cl (W_sub s hv).1
      rw [him] at h3
      exact nonneg_of_mul_nonneg_right h3 hl
    · have h3 : ‖(l : ℂ) * v + β - β‖ ≤ l := hmax hv
      rw [add_sub_cancel_right, norm_mul, norm_real, Real.norm_of_nonneg hl.le] at h3
      exact le_of_mul_le_mul_left (by rwa [mul_one]) hl
    · have h3 := (T_sub hp).1
      induction p using OnePoint.rec with
      | infty => exact N17_2Chart.pole_mem
      | coe v =>
        have h4 := im_cl (z := l * v + β) h3
        rw [him] at h4
        exact mem_cl (nonneg_of_mul_nonneg_right h4 hl)
    · show pt ((l : ℂ) * ((l : ℂ)⁻¹ * (0 - β)) + β) ∈ Tn J a
      rw [hback]; exact zero_T hJ hk hd C
    · have h3 := rel_dist₂ (zp_of_good C.good) h1 hc (K := Wn J a b s) (T := Tn J a) isPreconnected_connectedComponentIn
        (fun p hp => (W_sub s hp).1) (fun p hp => h1O _ (W_sub s hp).2) isPreconnected_connectedComponentIn
        (fun p hp => (T_sub hp).1) (mem_connectedComponentIn (pole_T hJ C)) (fun p hp => h1S _ (T_sub hp).2) hβW hm hl hv hw
      replace h3 : relC E₁ * l ≤ ‖((l : ℂ) * v + β) - ((l : ℂ) * w + β)‖ := h3
      rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hl.le, mul_comm (relC E₁)] at h3
      exact le_of_mul_le_mul_left h3 hl
  · refine disjoint_left.2 ?_
    rintro _ hp ⟨w, hw, rfl⟩
    refine disjoint_left.1 hs.off (show lsph L w ∈ h ⁻¹' Tn J a from ?_) ⟨w, hw, rfl⟩
    show pt ((l : ℂ) * L w + β) ∈ Tn J a
    rw [add_comm]; exact hp
  · obtain ⟨v, rfl⟩ := hWr hp
    obtain ⟨w, w1, w2, w3⟩ := hs.hold ((l : ℂ)⁻¹ * (v - β)) (by
      show pt ((l : ℂ) * ((l : ℂ)⁻¹ * (v - β)) + β) ∈ Wn J a b s
      rw [hback]; exact hp)
    refine ⟨w, ⟨w1, w2⟩, ?_⟩
    show pt ((β : ℂ) + (l : ℂ) * L w) = pt v
    rw [w3, add_comm, hback]

/-- **The discs of the two marks are disjoint.** -/
theorem discs_dis {L₀ L₁ : ℂ → ℂ} (h₀ : Dsc L₀) (h₁ : Dsc L₁) {x y : ℝ} (e₀ : L₀ 0 = x) (e₁ : L₁ 0 = y) (hx : x < 0) (hy : 0 < y)
    {T : Set Sph} (hT : IsClosed T) (hTc : IsPreconnected T) (hTp : pole ∈ T) (hT0 : pt 0 ∈ T) (hTh : T ⊆ closure half)
    (d₀ : Disjoint T (lsph L₀ '' ball 0 1)) (d₁ : Disjoint T (lsph L₁ '' ball 0 1)) : Disjoint (lsph L₀ '' ho) (lsph L₁ '' ho) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, e⟩
  have e : L₁ v = L₀ w := OnePoint.coe_injective e
  set R := max ‖w‖ ‖v‖ with hR
  have hR1 : R < 1 := max_lt hw.2 hv.2
  have hR0 : 0 ≤ R := (norm_nonneg w).trans (le_max_left _ _)
  have hsub : N11_4Avg.hd R ⊆ ball 0 1 := fun u hu => mem_ball_zero_iff.2 (hu.2.trans_lt hR1)
  have h0 : (0 : ℂ) ∈ N11_4Avg.hd R := ⟨by simp, by simpa using hR0⟩
  have c₀ := h₀.diff.continuousOn.mono hsub
  have c₁ := h₁.diff.continuousOn.mono hsub
  obtain ⟨z, hz, hzT⟩ := cross (Z := L₀ '' N11_4Avg.hd R ∪ L₁ '' N11_4Avg.hd R)
    (((hd_compact R).image_of_continuousOn c₀).union ((hd_compact R).image_of_continuousOn c₁))
    (IsPreconnected.union (L₀ w) ⟨w, ⟨hw.1, le_max_left _ _⟩, rfl⟩ ⟨v, ⟨hv.1, le_max_right _ _⟩, e⟩
      ((hd_convex R).isPreconnected.image _ c₀) ((hd_convex R).isPreconnected.image _ c₁))
    (by
      rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact h₀.low u (hsub hu) hu.1
      · exact h₁.low u (hsub hu) hu.1)
    (Or.inl ⟨0, h0, e₀⟩) (Or.inr ⟨0, h0, e₁⟩) hx hy hT hTc hTp hT0 hTh
  rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact disjoint_left.1 d₀ hzT ⟨u, hsub hu, rfl⟩
  · exact disjoint_left.1 d₁ hzT ⟨u, hsub hu, rfl⟩

/-- Between a point of the line in a disc and the centre of the disc there are only points of a smaller half disc. -/
theorem line_back {L : ℂ → ℂ} (h : Dsc L) {w : ℂ} (hw : w ∈ ho) {u β y : ℝ} (e : L w = u) (e0 : L 0 = β) (hy : y ∈ uIcc u β) :
    ∃ v ∈ ho, ‖v‖ ≤ ‖w‖ ∧ L v = y := by
  have hwb := mem_ball_zero_iff.2 hw.2
  have hwi : w.im = 0 := by
    refine le_antisymm (not_lt.1 fun k => ?_) hw.1
    have := (h.up w hwb).2 k
    rw [e, ofReal_im] at this
    exact lt_irrefl _ this
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ ≤ ‖w‖ := fun t ht => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ht => mem_ball_zero_iff.2 ((hn t ht).trans_lt hw.2)
  have hc : ContinuousOn (fun t : ℝ => (L ((t : ℂ) * w)).re) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuous_re.comp_continuousOn (h.diff.continuousOn.comp (by fun_prop) hseg)
  obtain ⟨t, ht, e2⟩ := intermediate_value_uIcc hc (show y ∈ uIcc _ _ by
    simp only [ofReal_zero, zero_mul, ofReal_one, one_mul, e, e0, ofReal_re]
    rwa [uIcc_comm])
  rw [uIcc_of_le zero_le_one] at ht
  have hi : ((t : ℂ) * w).im = 0 := by rw [im_ofReal_mul, hwi, mul_zero]
  have h3 : (L ((t : ℂ) * w)).im = 0 := h.lin (hseg t ht) hi
  exact ⟨_, ⟨hi.ge, mem_ball_zero_iff.1 (hseg t ht)⟩, hn t ht, Complex.ext (by rw [ofReal_re]; exact e2) (by rw [h3, ofReal_im])⟩

end IGBlueprint.Lib.N11_4Avg
