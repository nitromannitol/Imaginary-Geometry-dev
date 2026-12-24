import IGBlueprint.Lib.N11_4TrimSidePlane
import IGBlueprint.Lib.N11_4TrimSideChain
import IGBlueprint.Lib.N11_4TrimNearCross
import IGBlueprint.Lib.N11_4StageChart
import IGBlueprint.Lib.N11_4FitChart

/-!
# Node 11.4: from the first visit to the far foot of the gate, the side stays in the window of the first end

`side_near_gate` is the statement `side_near`.  The chain of `side_chain` is off the image of the half-plane by the chart and deep; with the
gate it bounds a pocket of that image, and the chart sends no point near the far end into the pocket (`pocket_deep`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open InteractingSLE.Foundations.ThetaCurve

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {i : Fin 2} {g : Gate} {y e₁ e₂ rc : ℝ}

private theorem turn_maps_half (e : End) {q : Sph} (h : q ∈ half) : e.turn q ∈ half := by
  cases e
  · rw [turn_bottom]; exact h
  · rw [turn_top]
    obtain ⟨w, hw, rfl⟩ := h
    have hw' : 0 < w.im := hw
    have hw0 : w ≠ 0 := fun k => by rw [k] at hw'; exact lt_irrefl (0 : ℝ) hw'
    have e1 : exchange (pt w) = pt (-1 * w⁻¹) := by
      show dilation (-1) (invert (pt w)) = _
      rw [show invert (pt w) = pt w⁻¹ from if_neg hw0]
      show pt (((-1 : ℝ) : ℂ) * w⁻¹) = _
      push_cast
      rfl
    rw [e1]
    refine ⟨_, ?_, rfl⟩
    show 0 < (-1 * w⁻¹ : ℂ).im
    have : (-1 * w⁻¹ : ℂ).im = w.im / Complex.normSq w := by
      rw [neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
    rw [this]
    exact div_pos hw' (Complex.normSq_pos.2 hw0)

private theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe w => rfl

/-- **From the first visit of the start of the crossing to the far foot of the gate, the side stays in the window of the first end.** -/
theorem side_near_gate (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) (h₁ : e₁ ≤ rc) :
    ∀ r ∈ Icc rc e₂, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) := by
  intro r' hr'
  obtain ⟨S, Sc, Sp, S0, S1, Scut, Sdeep⟩ := side_chain E hκ₀ hκ₁ hroom h ok hs hg sg
  set z := trim J₀ J₁ κ x with hz
  set f : SphereMap := midF J₁ κ Φ z with hf
  -- the chart
  have hn := h.normal x ok hs
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  have hE : Extended f half (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z) :=
    extended_dilation (Real.exp_pos _) hU hn.1 (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  have base := trimRegion_base E hκ₀ hroom h ok hs 0
  have haU : (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ z).region = dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z :=
    hE.1.2.2.1.image_eq
  have hsub : dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z ⊆ half \ regionCut J₀ J₁ κ x₀ R x := by
    rw [← haU, base.1]
    exact connectedComponentIn_subset _ _
  have hmaps : ∀ p ∈ half, f p ∈ half \ regionCut J₀ J₁ κ x₀ R x := fun p hp => hsub (hE.1.2.2.1.mapsTo hp)
  have hinf : J₀.e.turn (f pole) = pole := by
    have h2 : Φ z pole = J₁.e.turn (pt 0) := hn.2.2.2
    have hx : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from if_pos rfl]
      rfl
    change J₀.e.turn (dilation (Real.exp (-midS J₁ κ z)) (Φ z pole)) = pole
    rw [h2]
    have ho := E.other
    cases h0 : J₀.e <;> cases h1 : J₁.e <;> rw [h0, h1] at ho
    · exact absurd rfl ho
    · rw [turn_bottom, turn_top, hx]
      rfl
    · rw [turn_bottom, turn_top]
      show exchange (dilation (Real.exp (-midS J₁ κ z)) (pt 0)) = pole
      rw [show dilation (Real.exp (-midS J₁ κ z)) (pt 0) = pt 0 from by
        show pt (_ * 0) = pt 0
        rw [mul_zero]]
      exact hx
    · exact absurd rfl ho
  set T : Sph → Sph := J₀.e.turn with hT
  set F : Sph → Sph := fun p => T (f p) with hF
  have Tc : Continuous T := turn_cont _
  have TT : ∀ p, T (T p) = p := turn_turn_end _
  have Ti : Function.Injective T := turn_inj _
  have Fc : ContinuousOn F (closure half) := Tc.comp_continuousOn hE.2
  have Fh : ∀ p ∈ half, F p ∈ half := fun p hp => turn_maps_half _ (hmaps p hp).1
  -- the chart in the plane
  set H : Set ℂ := {w : ℂ | 0 < w.im} with hH
  set ff : ℂ → ℂ := fun w => value (F (pt w)) with hff
  have ptH : ∀ w ∈ H, pt w ∈ half := fun w hw => ⟨w, hw, rfl⟩
  have pff : ∀ w ∈ H, pt (ff w) = F (pt w) := fun w hw =>
    pt_value fun k => pole_notMem_half (k ▸ Fh _ (ptH w hw))
  have ffc : ContinuousOn ff H := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    refine ContinuousOn.congr ?_ (fun w hw => pff w hw)
    exact Fc.comp OnePoint.continuous_coe.continuousOn fun w hw => subset_closure (ptH w hw)
  have ffi : InjOn ff H := by
    intro a ha b hb e
    have e1 : F (pt a) = F (pt b) := by rw [← pff a ha, ← pff b hb, e]
    exact OnePoint.coe_injective (hE.1.2.2.1.injOn (ptH a ha) (ptH b hb) (Ti e1))
  have ffo : ∀ V ⊆ H, IsOpen V → IsOpen (ff '' V) := by
    intro V hV hVo
    have o1 : IsOpen (f '' (pt '' V)) :=
      isOpen_image_uniform hE (hsub.trans sdiff_subset) (image_subset_iff.2 fun w hw => ptH w (hV hw))
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo)
    have o2 : IsOpen (T '' (f '' (pt '' V))) := by
      have e : T '' (f '' (pt '' V)) = T ⁻¹' (f '' (pt '' V)) :=
        congrFun (image_eq_preimage_of_inverse TT TT) _
      rw [e]
      exact o1.preimage Tc
    have e : ff '' V = (fun w : ℂ => pt w) ⁻¹' (T '' (f '' (pt '' V))) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        show pt (ff v) ∈ T '' (f '' (pt '' V))
        rw [pff v (hV hv)]
        exact ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, e⟩
        refine ⟨v, hv, OnePoint.coe_injective (X := ℂ) ?_⟩
        exact (pff v (hV hv)).trans e
    rw [e]
    exact o2.preimage OnePoint.continuous_coe
  -- the gate
  have mt : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ withRails := fun t ht => ⟨by norm_num, ht⟩
  have mr : ∀ t ∈ Ioo (0 : ℝ) 1, (⟨0, t⟩ : ℂ) ∈ rect := fun t ht => ⟨by norm_num, ht⟩
  have gcl : MapsTo g withRails (closure half) := by
    intro w hw
    by_cases hr : w ∈ rect
    · exact subset_closure (sg.maps hr)
    · obtain ⟨u, hu⟩ := sg.rails w ⟨hw, hr⟩
      rw [hu]
      have : (u : ℂ) ∈ closure H := by
        rw [hH, closure_setOfPred_lt_im]
        simp
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, this, rfl⟩
  have gfin : ∀ t ∈ Icc (0 : ℝ) 1, g ⟨0, t⟩ ≠ pole := by
    intro t ht k
    have h01 : (0 : ℝ) = y ∨ (0 : ℝ) = 1 - y := by
      rcases sg.end01 with e | e <;> simp [e]
    have h11 : (1 : ℝ) = y ∨ (1 : ℝ) = 1 - y := by
      rcases sg.end01 with e | e <;> simp [e]
    have fin : ∀ u : ℝ, u = y ∨ u = 1 - y → g ⟨0, u⟩ ≠ pole := by
      rintro u (rfl | rfl)
      · rw [sg.first]; exact OnePoint.coe_ne_infty _
      · rw [sg.last]; exact OnePoint.coe_ne_infty _
    rcases ht.1.eq_or_lt with e0 | t0
    · exact fin t (e0 ▸ h01) k
    rcases ht.2.eq_or_lt with e1 | t1
    · exact fin t (e1 ▸ h11) k
    exact pole_notMem_half (k ▸ sg.maps (mr t ⟨t0, t1⟩))
  set b : ℝ → ℂ := fun t => value (g ⟨0, t⟩) with hb
  have pb : ∀ t ∈ Icc (0 : ℝ) 1, pt (b t) = g ⟨0, t⟩ := fun t ht => pt_value (gfin t ht)
  have lc : Continuous fun t : ℝ => (⟨0, t⟩ : ℂ) := by
    have e : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) * I := by
      funext t
      apply Complex.ext <;> simp
    rw [e]
    fun_prop
  have gc : ContinuousOn (fun t : ℝ => g ⟨0, t⟩) (Icc 0 1) := sg.cont.comp lc.continuousOn mt
  have bc : ContinuousOn b (Icc 0 1) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 (gc.congr fun t ht => pb t ht)
  have bi : InjOn b (Icc 0 1) := by
    intro a ha c hc e
    have e1 : g ⟨0, a⟩ = g ⟨0, c⟩ := by rw [← pb a ha, ← pb c hc, e]
    exact congrArg Complex.im (sg.inj (mt a ha) (mt c hc) e1)
  have bH : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (b t).im := by
    intro t ht
    obtain ⟨w, hw, e⟩ := sg.maps (mr t ht)
    have : b t = w := by
      show value (g ⟨0, t⟩) = w
      rw [← e]
      rfl
    rw [this]
    exact hw
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have bv : ∀ (t u : ℝ), g ⟨0, t⟩ = realPt u → b t = u := fun t u e => by
    show value (g ⟨0, t⟩) = u
    rw [e]
    rfl
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v : ℝ, b 0 = u ∧ b 1 = v ∧ uIcc u v = uIcc (s.sign * e₁) (s.sign * e₂) := by
    rcases sg.end01 with e | e
    · have a := sg.first
      have c := sg.last
      rw [e] at a c
      rw [sub_zero] at c
      exact ⟨_, _, bv _ _ a, bv _ _ c, rfl⟩
    · have a := sg.first
      have c := sg.last
      rw [e] at a c
      rw [sub_self] at c
      exact ⟨_, _, bv _ _ c, bv _ _ a, uIcc_comm _ _⟩
  have side : s.sign = 1 ∨ s.sign = -1 := by
    cases s
    · exact Or.inr rfl
    · exact Or.inl rfl
  have uv : u ≠ v := by
    intro e
    have := bi m0 m1 (by rw [hu, hv, e])
    exact zero_ne_one this
  have arc : IsArcFrom b (u : ℂ) v := ⟨bc, bi, hu, hv⟩
  -- the depth
  set θ : ℝ := x.D₀ + (J₀.box κ).off - 20 * J₀.L with hθ
  set Rθ : ℝ := Real.exp (-θ) with hRθ
  have deep : ∀ (d : ℝ) (w : ℂ), low (-d) (pt w) → ‖w‖ < Real.exp (-d) := by
    intro d w hw
    rcases hw with e | ⟨-, hlt⟩
    · obtain rfl : w = 0 := OnePoint.coe_injective e
      rw [norm_zero]
      exact Real.exp_pos _
    · by_cases h0 : w = 0
      · rw [h0, norm_zero]
        exact Real.exp_pos _
      · have h3 : Real.log ‖w‖ < -d := hlt
        exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).1 h3
  have lowfin : ∀ (d : ℝ) (p : Sph), low d p → p ≠ pole := by
    rintro d p (e | ⟨h, -⟩)
    · rw [e]; exact OnePoint.coe_ne_infty _
    · exact h
  -- the gate seen by the chart
  set β : ℝ → ℂ := fun t => value (F (g ⟨0, t⟩)) with hβ
  have Fg : ∀ t ∈ Icc (0 : ℝ) 1, F (g ⟨0, t⟩) = T (phys (x.key J₀ J₁ κ) i ⟨0, t⟩) := fun t ht =>
    congrArg T (sg.pic _ (mt t ht))
  have glow : ∀ t ∈ Icc (0 : ℝ) 1, low (-(x.D₀ - 14 * J₀.L)) (F (g ⟨0, t⟩)) := by
    intro t ht
    rw [Fg t ht]
    exact hg.low i ⟨_, mt t ht, rfl⟩
  have pβ : ∀ t ∈ Icc (0 : ℝ) 1, pt (β t) = F (g ⟨0, t⟩) := fun t ht => pt_value (lowfin _ _ (glow t ht))
  have hL := E.ok₀.pos
  have βc : ContinuousOn β (Icc 0 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    exact (Fc.comp gc fun t ht => gcl (mt t ht)).congr fun t ht => pβ t ht
  have βf : ∀ t ∈ Ioo (0 : ℝ) 1, β t = ff (b t) := by
    intro t ht
    show value (F (g ⟨0, t⟩)) = value (F (pt (b t)))
    rw [pb t (Ioo_subset_Icc_self ht)]
  have hoff : 0 ≤ (J₀.box κ).off := by
    cases κ <;> exact mul_nonneg (Nat.cast_nonneg _) hL.le
  have hoff' : (J₀.box κ).off ≤ J₀.L := by
    have ha1 : (J₀.a : ℝ) ≤ 1 := by exact_mod_cast E.ok₀.small.1
    have hmax : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le E.ok₀.small.1 E.ok₀.small.2.1
    cases κ with
    | walk s => exact mul_le_of_le_one_left hL.le hmax
    | redraw => exact mul_le_of_le_one_left hL.le ha1
    | free => exact mul_le_of_le_one_left hL.le ha1
  have βR : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t‖ < Rθ := by
    intro t ht
    have h1 := deep _ (β t) ((pβ t ht).symm ▸ glow t ht)
    refine h1.trans_le (Real.exp_le_exp.2 ?_)
    rw [hθ]
    linarith
  -- the chain in the plane
  set K : Set ℂ := (fun w : ℂ => pt w) ⁻¹' (T '' S) with hK
  have TS : T '' S ⊆ range (fun w : ℂ => pt w) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨value (T p), pt_value (lowfin _ _ (Sdeep hp))⟩
  have ptK : (fun w : ℂ => pt w) '' K = T '' S := image_preimage_eq_of_subset TS
  have Kc : IsCompact K := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff).2 ?_
    exact (show IsCompact ((fun w : ℂ => pt w) '' K) by rw [ptK]; exact Sc.image Tc)
  have Kp : IsPreconnected K := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
    exact (show IsPreconnected ((fun w : ℂ => pt w) '' K) by rw [ptK]; exact Sp.image _ Tc.continuousOn)
  have Kf : Disjoint K (ff '' H) := by
    rw [disjoint_left]
    rintro w ⟨p, hp, e⟩ ⟨q, hq, rfl⟩
    have e1 : T p = T (f (pt q)) := e.trans (pff q hq)
    exact (hmaps _ (ptH q hq)).2 (Ti e1 ▸ Scut hp)
  have KR : ∀ w ∈ K, ‖w‖ < Rθ := by
    rintro w ⟨p, hp, e⟩
    have e' : T p = pt w := e
    exact deep θ w (e' ▸ Sdeep hp)
  have end01 : ∀ t : ℝ, (t = 0 ∨ t = 1) → β t ∈ K := by
    intro t ht
    have tm : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl; exacts [m0, m1]
    refine ⟨phys (x.key J₀ J₁ κ) i ⟨0, t⟩, ?_, ((pβ t tm).trans (Fg t tm)).symm⟩
    rcases ht with rfl | rfl
    exacts [S0, S1]
  -- the radius
  have Mc : IsCompact (K ∪ β '' Icc 0 1) := Kc.union (isCompact_Icc.image_of_continuousOn βc)
  obtain ⟨m, hm, hmax⟩ := Mc.exists_isMaxOn ⟨β 0, Or.inl (end01 0 (Or.inl rfl))⟩ continuous_norm.continuousOn
  have mR : ‖m‖ < Rθ := by
    rcases hm with hm | ⟨t, ht, rfl⟩
    exacts [KR m hm, βR t ht]
  set σ : ℝ := (‖m‖ + Rθ) / 2 with hσ
  have mσ : ‖m‖ < σ := by rw [hσ]; linarith
  have σR : σ < Rθ := by rw [hσ]; linarith
  have far : ∀ M : ℝ, ∃ q : ℂ, 0 < q.im ∧ M < ‖q‖ ∧ σ ≤ ‖ff q‖ := by
    intro M
    have co : ∀ a : ℝ, IsOpen ((fun w : ℂ => pt w) '' closedBall (0 : ℂ) a)ᶜ := fun a =>
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have cp : ∀ a : ℝ, pole ∈ ((fun w : ℂ => pt w) '' closedBall (0 : ℂ) a)ᶜ := by
      rintro a ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    have : (𝓝[half] (pole : Sph)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 pole_mem_closure_half
    have t1 : Tendsto F (𝓝[half] pole) (𝓝 pole) := by
      have c1 := (Fc pole pole_mem_closure_half).mono subset_closure
      have e : F pole = pole := hinf
      rw [ContinuousWithinAt, e] at c1
      exact c1
    have ev : ∀ᶠ p in 𝓝[half] (pole : Sph), p ∈ half ∧ p ∈ ((fun w : ℂ => pt w) '' closedBall (0 : ℂ) M)ᶜ ∧
        F p ∈ ((fun w : ℂ => pt w) '' closedBall (0 : ℂ) σ)ᶜ :=
      eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds ((co M).mem_nhds (cp M))).and
        (t1.eventually ((co σ).mem_nhds (cp σ))))
    obtain ⟨p, ⟨q, hq, rfl⟩, p2, p3⟩ := ev.exists
    refine ⟨q, hq, ?_, ?_⟩
    · by_contra k
      exact p2 ⟨q, mem_closedBall_zero_iff.2 (not_lt.1 k), rfl⟩
    · by_contra k
      exact p3 ⟨ff q, mem_closedBall_zero_iff.2 (not_le.1 k).le, pff q hq⟩
  have pocket := pocket_deep ffc ffi ffo arc uv bH βc βf Kc Kp Kf (end01 0 (Or.inl rfl)) (end01 1 (Or.inr rfl)) mσ
    (fun w hw => hmax (Or.inl hw)) (fun t ht => hmax (Or.inr ⟨t, ht, rfl⟩)) far
  -- the side
  have rm : s.sign * r' ∈ uIcc u v := by
    rw [huv]
    have a : e₁ ≤ r' := h₁.trans hr'.1
    have b' : r' ≤ e₂ := hr'.2
    rcases side with e | e <;> rw [e]
    · rw [one_mul, one_mul, one_mul]
      exact Icc_subset_uIcc ⟨a, b'⟩
    · rw [neg_one_mul, neg_one_mul, neg_one_mul]
      exact Icc_subset_uIcc' ⟨neg_le_neg b', neg_le_neg a⟩
  set A : Set ℂ := {p : ℂ | 0 < p.im ∧ ‖ff p‖ < σ} with hA
  have cl : realPt (s.sign * r') ∈ closure ((fun w : ℂ => pt w) '' A) :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, pocket _ rm, rfl⟩
  have Ah : (fun w : ℂ => pt w) '' A ⊆ half := image_subset_iff.2 fun w hw => ptH w hw.1
  have rcl : realPt (s.sign * r') ∈ closure half := closure_mono Ah cl
  have img : F (realPt (s.sign * r')) ∈ (fun w : ℂ => pt w) '' closedBall (0 : ℂ) σ := by
    have c1 := ((Fc _ rcl).mono (Ah.trans subset_closure)).mem_closure_image cl
    refine closure_minimal ?_ ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed c1
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨ff w, mem_closedBall_zero_iff.2 hw.2.le, pff w hw.1⟩
  obtain ⟨w, hw, e⟩ := img
  have wR : ‖w‖ < Rθ := (mem_closedBall_zero_iff.1 hw).trans_lt σR
  show low (-θ) (T (f (realPt (s.sign * r'))))
  change low (-θ) (F (realPt (s.sign * r')))
  rw [← e]
  by_cases h0 : w = 0
  · exact Or.inl (by rw [h0])
  · refine Or.inr ⟨OnePoint.coe_ne_infty w, ?_⟩
    show Real.log ‖w‖ < -θ
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 wR

/-- `side_near` with the hypotheses of its statement, the form that `trimNearSideStep_of_near` takes. -/
theorem side_near_of_chain (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (_arc : CompletionArc J₀ J₁ κ R x) (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂)
    (_hrc : 0 < rc) (h₁ : e₁ ≤ rc) (_h₂ : rc ≤ e₂)
    (_hstart : midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * rc)) =
      dilation (Real.exp (J₀.e.sign * ((trim J₀ J₁ κ x).1.1 + (J₀.box κ).off))) (trim J₀ J₁ κ x).2.2.start)
    (_before : ∀ r, 0 ≤ r → r < rc → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ movedCross J₀ κ (trim J₀ J₁ κ x))
    (_after : ∀ r, rc < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x)) :
    ∀ r ∈ Icc rc e₂, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) :=
  side_near_gate E hκ₀ hκ₁ hroom h ok hs hg sg h₁

end IGBlueprint.Lib.N11_4
