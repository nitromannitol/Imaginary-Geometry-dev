import IGBlueprint.Lib.N14_1FinTrcPokU
import IGBlueprint.Lib.N14_1FinTrcFwdGte
import IGBlueprint.Lib.N14_1FinTrcTrfPsh

/-!
# One pocket is removed

`One`: the data `y` are the data `d` without the far pocket on the bank of the side `j`, the word is changed only there. `One.link`: then `d` and `y` differ
behind one cut, the near crosscut of the pocket.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht ext)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **The data `y` are `d` without one pocket.** -/
structure One (j : Side) (κ κ' : ℝ → ℂ) (b c b' c' : ℝ) (d y : ChordData) (φ : SphereMap) (u v : ℂ → ℝ) : Prop where
  good : d.good
  legal : d.w.legal
  good' : y.good
  legal' : y.w.legal
  och : Och φ (pt '' (κ' '' I))
  eq : ∀ p ∈ closure half, y.f p = d.f (φ p)
  sct : Sct j κ b c
  sct' : Sct j κ' b' c'
  inn : |c| < |c'|
  out : |b'| < |b|
  off : Disjoint (κ '' I) (κ' '' I)
  one : ∀ t ∈ I, ext u (d.f (pt (κ t))) = 1
  high : ∀ x ∈ j.ray, |x| ≤ |c| → ext v (d.f (realPt x)) = 1
  low : ∀ x ∈ j.ray, |b| ≤ |x| → ext v (d.f (realPt x)) = 0
  mark : ∀ m ∈ d.w.atSide j, (|c'| < |m.1| ∧ |m.1| < |b'|) ∨ (|b| ≤ |m.1| ∧ ∀ x ∈ j.ray, |m.1| ≤ |x| → ext u (d.f (realPt x)) = 0)
  mark' : ∀ m ∈ y.w.atSide j, φ (realPt m.1) ∈ pt '' (κ' '' I) ∨
    ∃ r ∈ j.ray, |b| ≤ |r| ∧ φ (realPt m.1) = realPt r ∧ ∀ x ∈ j.ray, |r| ≤ |x| → ext u (d.f (realPt x)) = 0
  read : ∀ i r, r ∈ i.ray → (i = j → |r| < |c'| ∨ |b'| < |r|) → ∃ r' ∈ i.ray, φ (realPt r') = realPt r ∧ y.w.cum i |r'| = d.w.cum i |r|
  way : ∃ γ : ℝ → Sph, ContinuousOn γ I ∧ MapsTo γ I (closure half) ∧ γ 0 = pt 0 ∧ γ 1 = pole ∧ ∀ t ∈ I, ext u (d.f (γ t)) = 0

theorem ray_opp_not {j : Side} {x : ℝ} (h : x ∈ j.ray) : ¬ (x = 0 ∨ x ∈ j.opp.ray) := by
  rintro (rfl | h1)
  · exact ray_ne h rfl
  · have := ray_mul h h1; nlinarith [mul_self_nonneg x]

theorem mark_ray {w : Word} (hw : w.ordered) {i : Side} {m : ℝ × ℝ} (hm : m ∈ w.atSide i) : m.1 = 0 ∨ m.1 ∈ i.ray := by
  rcases (side_sign hw hm).eq_or_lt with h | h
  · left; cases i <;> simp only [Side.sign] at h <;> linarith
  · exact .inr h

theorem mark_cases {w : Word} {x : ℝ} (h : x ∈ w.marks) : x = 0 ∨ ∃ i : Side, ∃ m ∈ w.atSide i, m.1 = x := by
  rcases h with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .inl h
  · exact .inr ⟨.left, _, List.get_mem w.left i, rfl⟩
  · exact .inr ⟨.right, _, List.get_mem w.right i, rfl⟩

theorem side_or (i j : Side) : i = j ∨ i = j.opp := by cases i <;> cases j <;> simp [Side.opp]

variable {j : Side} {κ κ' : ℝ → ℂ} {b c b' c' : ℝ} {d y : ChordData} {φ m : SphereMap} {u v : ℂ → ℝ}

/-- **The function of the gate lemma.** -/
theorem gateU {E : ℝ} {u' : ℂ → ℝ} (O : One j κ κ' b c b' c' d y φ u v) (hu : Tfn u E) (hu' : ∀ p, ext u p < 1 / 3 → ext u' p = 0)
    (cu' : Continuous (ext u')) (h1u : ∀ p, ext u p = 1 → ext u' p = 1) (hm : N14_1FinTrcFwd.Cap m) (h0 : m pole = pt 0) (hct : m '' Ct = pt '' (κ '' I)) :
    ∃ U : Sph → ℝ, Rdg (d.f ∘ m) u' U ∧ (∀ x : ℝ, |x| ≤ 1 → U (realPt x) = 1) ∧
      (∀ p ∈ closure half, m p ∈ cray j.opp → JoinedU U p) ∧
      ∀ r ∈ j.ray, |b| ≤ |r| → (∀ x ∈ j.ray, |r| ≤ |x| → ext u (d.f (realPt x)) = 0) → ∀ p ∈ closure half, m p = realPt r → JoinedU U p := by
  classical
  obtain ⟨γ, g1, g2, g3, g4, g5⟩ := O.way
  have cf := O.good.2.1.2
  have ch : ContinuousOn (d.f ∘ m) (closure half) := cf.comp hm.cht.cont hm.cht.maps
  have hG : IsClosed (γ '' I) := (isCompact_Icc.image_of_continuousOn g1).isClosed
  have hWo := offp_open hG
  set W := offp (γ '' I) with hW
  set V := connectedComponentIn W (b : ℂ) with hV
  have hVo : IsOpen V := hWo.connectedComponentIn
  have hκ : κ '' I ⊆ V := by
    refine (isPreconnected_Icc.image _ O.sct.cont).subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, O.sct.zero⟩ ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
    rw [fold_id (O.sct.im_nonneg ht)] at e
    have h2 := O.one t ht
    rw [← e, g5 s hs] at h2; exact zero_ne_one h2
  have hsep : ∀ r : ℝ, r = 0 ∨ r ∈ j.opp.ray → (r : ℂ) ∉ V := fun r hr => fold_sep g1 g2 g3 g4 O.sct.out hr
  set U : Sph → ℝ := fun p => if m p ∈ pt '' V then ext u' (d.f (m p)) else 0 with hU
  -- near each point the function is `u' ∘ h` or `0`
  have near : ∀ p ∈ closure half, (∀ᶠ q in 𝓝[closure half] p, U q = ext u' (d.f (m q))) ∨ ∀ᶠ q in 𝓝[closure half] p, U q = 0 := by
    intro p hp
    have cm := hm.cht.cont p hp
    have zero : ext u (d.f (m p)) = 0 → ∀ᶠ q in 𝓝[closure half] p, U q = 0 := fun h => by
      have h2 : ContinuousWithinAt (fun q => ext u (d.f (m q))) (closure half) p := (hu.cont.comp_continuousOn ch) p hp
      filter_upwards [h2.eventually (gt_mem_nhds (show ext u (d.f (m p)) < 1 / 3 by rw [h]; norm_num))] with q hq
      simp only [hU, hu' _ hq, ite_self]
    have hmp := hm.cht.maps hp
    by_cases hpG : m p ∈ γ '' I
    · obtain ⟨t, ht, e⟩ := hpG
      exact .inr (zero (by rw [← e]; exact g5 t ht))
    have hne : m p ≠ pole := fun e => hpG ⟨1, ⟨zero_le_one, le_rfl⟩, g4.trans e.symm⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hz : pt z = m p := hz
    have hzi : 0 ≤ z.im := N6_3Fin.closure_half_coe (by rw [hz]; exact hmp)
    have hzW : z ∈ W := by show pt (fold z) ∉ _; rw [fold_id hzi, hz]; exact hpG
    by_cases hzV : z ∈ V
    · left
      filter_upwards [cm.eventually ((OnePoint.isOpenMap_coe _ hVo).mem_nhds (show m p ∈ _ from ⟨z, hzV, hz⟩))] with q hq
      have hq : m q ∈ pt '' V := hq
      simp only [hU, ite_eq_left hq]
    · right
      have hVz : IsOpen (connectedComponentIn W z) := hWo.connectedComponentIn
      filter_upwards [cm.eventually ((OnePoint.isOpenMap_coe _ hVz).mem_nhds (show m p ∈ _ from ⟨z, mem_connectedComponentIn hzW, hz⟩))] with q hq
      have : m q ∉ pt '' V := by
        rintro ⟨x, hx, e⟩
        obtain ⟨x', hx', e'⟩ := hq
        have : x' = x := OnePoint.coe_injective (e'.trans e.symm)
        subst this
        have a1 := connectedComponentIn_eq hx
        have a2 := connectedComponentIn_eq hx'
        exact hzV (by rw [hV, a1, ← a2]; exact mem_connectedComponentIn hzW)
      simp only [hU, ite_eq_right this]
  have hz : ∀ p, ext u (d.f (m p)) = 0 → U p = 0 := fun p h => by
    simp only [hU, hu' _ (show ext u (d.f (m p)) < 1 / 3 by rw [h]; norm_num), ite_self]
  have cinv : ContinuousOn (Function.invFunOn m (closure half)) (m '' closure half) := cont_invFunOn isClosed_closure.isCompact hm.cht.cont hm.cht.inj
  have join : ∀ K : Set Sph, IsPreconnected K → K ⊆ closure half → (∀ q ∈ K, q ∉ pt '' (κ '' I)) → pt 0 ∈ K → (∀ q ∈ K, ∀ p, m p = q → U p = 0) →
      ∀ p ∈ closure half, m p ∈ K → JoinedU U p := fun K k1 k2 k3 k4 k5 p hp hpK => by
    have hsub := hm.stay k1 k2 (by rw [hct]; exact k3) k4 ⟨pole, N17_2Chart.pole_mem, h0⟩
    have hv : ∀ q ∈ K, Function.invFunOn m (closure half) q ∈ closure half ∧ m (Function.invFunOn m (closure half) q) = q := fun q hq =>
      ⟨Function.invFunOn_mem (hsub hq), Function.invFunOn_eq (hsub hq)⟩
    refine ⟨Function.invFunOn m (closure half) '' K, k1.image _ (cinv.mono hsub), ?_, ⟨_, k4, ?_⟩, ⟨_, hpK, ?_⟩, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact (hv q hq).1
    · exact hm.cht.inj (hv _ k4).1 N17_2Chart.pole_mem ((hv _ k4).2.trans h0.symm)
    · exact hm.cht.inj (hv _ hpK).1 hp (hv _ hpK).2
    · rintro _ ⟨q, hq, rfl⟩; exact k5 q hq _ (hv q hq).2
  have notκ : ∀ r : ℝ, realPt r ∈ pt '' (κ '' I) → r = b ∨ r = c := by
    rintro r ⟨_, ⟨t, ht, rfl⟩, e⟩
    exact O.sct.real_ends ht (OnePoint.coe_injective e)
  have cr1 : cray j.opp ⊆ closure half := fun q hq => by
    rcases cray_real hq with rfl | ⟨r, rfl, -⟩
    · exact N17_2Chart.pole_mem
    · exact real_closed r
  have cr2 : ∀ q ∈ cray j.opp, q ∉ pt '' (κ '' I) := fun q hq h2 => by
    rcases cray_real hq with rfl | ⟨r, rfl, hr⟩
    · obtain ⟨_, _, e⟩ := h2; exact OnePoint.coe_ne_infty _ e
    · rcases notκ r h2 with rfl | rfl
      · exact ray_opp_not O.sct.out hr
      · exact ray_opp_not O.sct.inn hr
  have cr3 : ∀ q ∈ cray j.opp, ∀ p, m p = q → U p = 0 := fun q hq p e => by
    have : m p ∉ pt '' V := by
      rw [e]
      rintro ⟨z, hz, e2⟩
      rcases cray_real hq with rfl | ⟨r, rfl, hr⟩
      · exact OnePoint.coe_ne_infty _ e2
      · have : z = (r : ℂ) := OnePoint.coe_injective e2
        exact hsep r hr (this ▸ hz)
    simp only [hU, ite_eq_right this]
  refine ⟨U, ⟨fun p hp => ?_, fun z hz' => ?_, fun p _ h => ?_⟩, fun x hx => ?_, join _ (cray_conn _) cr1 cr2 (mem_insert _ _) cr3, fun r hr hbr hr0 p hp e => ?_⟩
  · rcases near p hp with h | h
    · exact ((cu'.comp_continuousOn ch) p hp).congr_of_eventuallyEq h (h.self_of_nhdsWithin hp)
    · exact continuousWithinAt_const.congr_of_eventuallyEq h (h.self_of_nhdsWithin hp)
  · have h2 : Tendsto (fun y : ℂ => pt y) (𝓝 z) (𝓝[closure half] (pt z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.tendsto _, ?_⟩
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with y hy using closed_pt (le_of_lt hy)
    exact (near _ (closed_pt hz'.le)).imp h2.eventually h2.eventually
  · have h : ext u' (d.f (m p)) = 0 := h
    simp only [hU, h, ite_self]
  · have h2 : m (realPt x) ∈ pt '' (κ '' I) := by rw [← hct]; exact ⟨_, ⟨x, abs_le.1 hx, rfl⟩, rfl⟩
    have h3 : m (realPt x) ∈ pt '' V := image_mono hκ h2
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h2
    show (if m (realPt x) ∈ pt '' V then _ else _) = _
    rw [ite_eq_left h3, ← e]; exact h1u _ (O.one t ht)
  · have k1 : IsPreconnected (insert pole (realPt '' {x | x ∈ j.ray ∧ |r| ≤ |x|}) ∪ cray j.opp) :=
      (tail_conn j |r|).union pole (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _)) (cray_conn _)
    refine join _ k1 (union_subset (insert_subset N17_2Chart.pole_mem ?_) cr1) ?_ (.inr (mem_insert _ _)) ?_ p hp (.inl (.inr ⟨r, ⟨hr, le_rfl⟩, e.symm⟩))
    · rintro _ ⟨x, _, rfl⟩; exact real_closed x
    · rintro q ((rfl | ⟨x, ⟨hx, hx2⟩, rfl⟩) | hq) h2
      · obtain ⟨_, _, e⟩ := h2; exact OnePoint.coe_ne_infty _ e
      · have h3 : x = b := (notκ x h2).resolve_right fun h4 => by subst h4; linarith [O.sct.lt]
        subst h3
        have h4 := O.one 0 ⟨le_rfl, zero_le_one⟩
        rw [O.sct.zero, show pt ((x : ℝ) : ℂ) = realPt x from rfl, hr0 x hx hx2] at h4
        exact zero_ne_one h4
      · exact cr2 q hq h2
    · rintro q ((rfl | ⟨x, ⟨hx, hx2⟩, rfl⟩) | hq) p' e'
      · exact cr3 pole (mem_insert_of_mem _ (mem_insert _ _)) p' e'
      · exact hz p' (by rw [e']; exact hr0 x hx hx2)
      · exact cr3 q hq p' e'

end IGBlueprint.Lib.N14_1FinTrcPok
