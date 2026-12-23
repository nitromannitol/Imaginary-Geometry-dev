import IGBlueprint.Lib.N14_1FinTrcPokOut
import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N14_1FinTrcFwdPar
import IGBlueprint.Lib.N15_3Access

/-!
# The image of a chart with cuts, and factors

`Och.stay`: a connected set off the cuts which meets the image is in the image. `Och.facto`: a chart whose image has `0` on its boundary and misses the cuts factors.
`Och.onto`, `Och.real_on`: on a ray without cuts the chart is a bijection of the ray. `out_dis`: the outer side of a crosscut misses a crosscut in the pocket.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N13_1Fin (Sem)
open QuantumZipper (H)

local notation "I" => unitInterval

variable {φ m : SphereMap} {C : Set Sph}

theorem half_pre : IsPreconnected (half : Set Sph) :=
  (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-- The inverse of an embedding of a compact set is continuous. -/
theorem cont_invFunOn {F : Sph → Sph} {K : Set Sph} (hK : IsCompact K) (hc : ContinuousOn F K) (hi : InjOn F K) :
    ContinuousOn (Function.invFunOn F K) (F '' K) := by
  rw [continuousOn_iff_isClosed]
  intro S hS
  refine ⟨F '' (S ∩ K), ((hK.inter_left hS).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
  have e : ∀ {x}, x ∈ K → Function.invFunOn F K (F x) = x := fun hx => hi (Function.invFunOn_mem ⟨_, hx, rfl⟩) hx (Function.invFunOn_eq ⟨_, hx, rfl⟩)
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    exact ⟨⟨x, ⟨by rw [mem_preimage, e hx] at h1; exact h1, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, ⟨h1, hx⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, e hx]; exact h1, ⟨x, hx, rfl⟩⟩

namespace Och

theorem hiff (h : Och φ C) {p : Sph} (hp : p ∈ closure half) (hc : φ p ∉ C) : φ p ∈ half ↔ p ∈ half := by
  refine ⟨fun hm => ?_, fun hm => h.cht.up hm⟩
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact h1
  · rw [h.top] at hm; exact absurd hm pole_not
  · exact absurd (h.bd x hm) hc

theorem closed (h : Och φ C) : IsClosed (φ '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn h.cht.cont).isClosed

theorem rel (h : Och φ C) {p : Sph} (hp : p ∈ closure half) (hc : φ p ∉ C) : ∀ᶠ q in 𝓝 (φ p), q ∈ closure half → q ∈ φ '' closure half := by
  obtain ⟨V, hV, hpV, hVO, hVc⟩ := half_conn (φ p) h.cl.isOpen_compl hc
  have h1 : (V ∩ φ '' half).Nonempty := by
    have : φ p ∈ closure (φ '' half) := h.cht.cont.image_closure ⟨p, hp, rfl⟩
    exact mem_closure_iff.1 this V hV hpV
  have h2 : V ∩ half ⊆ φ '' half ∪ (φ '' closure half)ᶜ := by
    rintro q ⟨hq, hq'⟩
    by_cases hm : q ∈ φ '' closure half
    · obtain ⟨r, hr, rfl⟩ := hm
      exact .inl ⟨r, (h.hiff hr (hVO hq)).1 hq', rfl⟩
    · exact .inr hm
  have h3 : V ∩ half ⊆ φ '' half := by
    refine hVc.subset_left_of_subset_union h.cht.isOpen_image h.closed.isOpen_compl ?_ h2 ?_
    · exact disjoint_left.2 fun q hq hn => hn (image_mono subset_closure hq)
    · obtain ⟨q, hq, hq'⟩ := h1
      exact ⟨q, ⟨hq, h.cht.up.image_subset hq'⟩, hq'⟩
  filter_upwards [hV.mem_nhds hpV] with q hq hq'
  have h4 : q ∈ closure (V ∩ half) := hV.inter_closure ⟨hq, hq'⟩
  exact closure_minimal (h3.trans (image_mono subset_closure)) h.closed h4

/-- **A connected set which avoids the cuts stays in the image.** -/
theorem stay (h : Och φ C) {K : Set Sph} (hK : IsPreconnected K) (hKc : K ⊆ closure half) (hd : ∀ q ∈ K, q ∉ C) {q₀ : Sph} (h0 : q₀ ∈ K)
    (h0' : q₀ ∈ φ '' closure half) : K ⊆ φ '' closure half := by
  have hG : IsOpen {q : Sph | ∀ᶠ q' in 𝓝 q, q' ∈ closure half → q' ∈ φ '' closure half} := isOpen_setOfPred_eventually_nhds
  have h1 : ∀ q ∈ K, q ∈ φ '' closure half → q ∈ {q : Sph | ∀ᶠ q' in 𝓝 q, q' ∈ closure half → q' ∈ φ '' closure half} := by
    rintro _ hq ⟨p, hp, rfl⟩
    exact h.rel hp (hd _ hq)
  intro q hq
  by_contra hn
  obtain ⟨r, hr, hr1, hr2⟩ := hK _ _ hG h.closed.isOpen_compl (fun x hx => (em (x ∈ φ '' closure half)).imp (h1 x hx) id) ⟨q₀, h0, h1 _ h0 h0'⟩ ⟨q, hq, hn⟩
  exact hr2 (hr1.self_of_nhds (hKc hr))

theorem in0 (h : Och φ C) : pt 0 ∈ φ '' closure half := ⟨_, closed_pt (z := 0) le_rfl, h.zero⟩

theorem inp (h : Och φ C) : pole ∈ φ '' closure half := ⟨_, N17_2Chart.pole_mem, h.top⟩

/-- **A factor.** -/
theorem facto (h : Och φ C) (hm : Cht m) (hd : ∀ p ∈ half, m p ∉ C) (h0 : pt 0 ∈ m '' closure half) :
    ∃ e, Cht e ∧ ∀ p ∈ closure half, φ (e p) = m p := by
  obtain ⟨p₀, hp₀, e₀⟩ := h0
  have hsub : m '' half ⊆ φ '' half := by
    have h1 : (m '' half ∩ φ '' closure half).Nonempty := by
      have h2 := h.rel (closed_pt (z := 0) le_rfl) (by rw [h.zero]; exact h.n0)
      rw [h.zero] at h2
      have h3 : pt 0 ∈ closure (m '' half) := e₀ ▸ hm.cont.image_closure ⟨p₀, hp₀, rfl⟩
      obtain ⟨_, h4, ⟨q, hq, rfl⟩⟩ := mem_closure_iff_nhds.1 h3 _ h2
      exact ⟨_, ⟨q, hq, rfl⟩, h4 (subset_closure (hm.up hq))⟩
    obtain ⟨q₀, h2, h3⟩ := h1
    have h4 := h.stay (K := m '' half) (half_pre.image m (hm.cont.mono subset_closure)) (by rintro _ ⟨q, hq, rfl⟩; exact subset_closure (hm.up hq))
      (by rintro _ ⟨q, hq, rfl⟩; exact hd q hq) h2 h3
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, e⟩ := h4 ⟨q, hq, rfl⟩
    exact ⟨r, (h.hiff hr (by rw [e]; exact hd q hq)).1 (by rw [e]; exact hm.up hq), e⟩
  obtain ⟨e, he, h1⟩ := N77_3Fin.Sup.factor (cht_ext h.cht) (cht_ext hm) hsub
  exact ⟨e, ⟨he.cont, fun p hp q hq e' => hm.inj hp hq (by rw [← h1 p hp, ← h1 q hq, e']), he.up, he.diff⟩, h1⟩

/-- The point which goes to a real point is real. -/
theorem pre_real (h : Och φ C) {p : Sph} (hp : p ∈ closure half) {r : ℝ} (e : φ p = realPt r) : ∃ y, p = realPt y := by
  rcases half_cases hp with h1 | rfl | h1
  · exact absurd (e ▸ h.cht.up h1) (real_not r)
  · rw [h.top] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  · exact h1

theorem pre_sign (h : Och φ C) {j : Side} {y r : ℝ} (hr : r ∈ j.ray) (e : φ (realPt y) = realPt r) : y ∈ j.ray := by
  rcases ray_or y j with rfl | h1 | h1
  · have := realPt_inj (e.symm.trans h.zero')
    exact absurd this (ray_ne hr)
  · exact h1
  · have := ray_mul hr (h.sign h1 e); nlinarith [mul_self_nonneg r]

theorem seg_real {j : Side} {r x : ℝ} (hr : r ∈ j.ray) (hx : x ∈ uIcc 0 r) : x = 0 ∨ x ∈ j.ray ∧ |x| ≤ |r| := by
  rcases eq_or_ne x 0 with h | h
  · exact .inl h
  right
  cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hr ⊢
  · rw [uIcc_of_ge (by linarith)] at hx
    have : x < 0 := lt_of_le_of_ne hx.2 h
    refine ⟨by linarith, ?_⟩
    rw [abs_of_neg this, abs_of_neg (by linarith)]; linarith [hx.1]
  · rw [uIcc_of_le (by linarith)] at hx
    have : 0 < x := lt_of_le_of_ne hx.1 h.symm
    refine ⟨by linarith, ?_⟩
    rw [abs_of_pos this, abs_of_pos (by linarith)]; exact hx.2

theorem cont_real : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- **A point of a ray before the cuts** is the image of a point of the ray. -/
theorem real_in (h : Och φ C) {j : Side} {r : ℝ} (hr : r ∈ j.ray) (hd : ∀ x ∈ j.ray, |x| ≤ |r| → realPt x ∉ C) : ∃ y ∈ j.ray, φ (realPt y) = realPt r := by
  have h1 := h.stay (K := realPt '' uIcc 0 r) (isPreconnected_uIcc.image _ cont_real.continuousOn) (by rintro _ ⟨x, _, rfl⟩; exact real_closed x)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rcases seg_real hr hx with rfl | ⟨a, b⟩
      · rw [realPt_zero]; exact h.n0
      · exact hd x a b) ⟨0, left_mem_uIcc, realPt_zero⟩ h.in0 ⟨r, right_mem_uIcc, rfl⟩
  obtain ⟨p, hp, e⟩ := h1
  obtain ⟨y, rfl⟩ := h.pre_real hp e
  exact ⟨y, h.pre_sign hr e, e⟩

theorem near_top (h : Och φ C) : ∃ R : ℝ, ∀ y : ℝ, R < |y| → ∃ r, φ (realPt y) = realPt r := by
  have h1 : {p | p ∈ closure half → φ p ∉ C} ∈ 𝓝 pole := by
    have h2 := (h.cht.cont _ N17_2Chart.pole_mem).eventually (h.cl.isOpen_compl.mem_nhds (show φ pole ∉ C by rw [h.top]; exact h.np))
    exact eventually_nhdsWithin_iff.1 h2
  obtain ⟨R, -, h2⟩ := N15_3Acc.far_of_nhds_pole h1
  exact ⟨R, fun y hy => (h.real_or y).resolve_right (h2 (y : ℂ) (by rwa [Complex.norm_real]) (real_closed y))⟩

/-- **On a ray without cuts the chart is real.** -/
theorem real_on (h : Och φ C) {j : Side} (hd : ∀ x ∈ j.ray, realPt x ∉ C) {y : ℝ} (hy : y ∈ j.ray) : ∃ r ∈ j.ray, φ (realPt y) = realPt r := by
  have hsg : ∀ t : ℝ, 0 < t → j.sign * t ∈ j.ray ∧ |j.sign * t| = t := fun t ht => by
    cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq]
    · exact ⟨by linarith, by rw [abs_of_neg (by linarith)]; ring⟩
    · exact ⟨by linarith, by rw [abs_of_pos (by linarith)]; ring⟩
  have hy0 : 0 < |y| := abs_pos.2 (ray_ne hy)
  obtain ⟨ε, hε, n1⟩ := h.near_real
  obtain ⟨R, n2⟩ := h.near_top
  set t₁ := min (ε / 2) |y|
  set t₂ := max (R + 1) |y|
  have ht₁ : 0 < t₁ := lt_min (half_pos hε) hy0
  have ht₂ : 0 < t₂ := lt_max_of_lt_right hy0
  obtain ⟨r₁, e1⟩ := n1 (j.sign * t₁) (by rw [(hsg _ ht₁).2]; exact (min_le_left _ _).trans_lt (by linarith))
  obtain ⟨r₂, e2⟩ := n2 (j.sign * t₂) (by rw [(hsg _ ht₂).2]; exact (lt_add_one R).trans_le (le_max_left _ _))
  have i1 := h.sign (hsg _ ht₁).1 e1
  have i2 := h.sign (hsg _ ht₂).1 e2
  have hray : ∀ x ∈ uIcc r₁ r₂, x ∈ j.ray := fun x hx => by
    cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at i1 i2 ⊢ <;> rcases mem_uIcc.1 hx with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  -- the inverse on the stretch
  have hci : ContinuousOn (Function.invFunOn φ (closure half)) (φ '' closure half) := cont_invFunOn isClosed_closure.isCompact h.cht.cont h.cht.inj
  have hin : ∀ x ∈ uIcc r₁ r₂, realPt x ∈ φ '' closure half := fun x hx => by
    obtain ⟨y', _, e⟩ := h.real_in (hray x hx) fun x' h1 _ => hd x' h1
    exact ⟨_, real_closed y', e⟩
  set A := (fun x : ℝ => Function.invFunOn φ (closure half) (realPt x)) '' uIcc r₁ r₂ with hA
  have hAc : IsPreconnected A := isPreconnected_uIcc.image _ (hci.comp cont_real.continuousOn hin)
  have hv : ∀ x ∈ uIcc r₁ r₂, Function.invFunOn φ (closure half) (realPt x) ∈ closure half ∧ φ (Function.invFunOn φ (closure half) (realPt x)) = realPt x := fun x hx =>
    ⟨Function.invFunOn_mem (hin x hx), Function.invFunOn_eq (hin x hx)⟩
  have hAr : ∀ q ∈ A, ∃ x : ℝ, q = realPt x := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.pre_real (hv x hx).1 (hv x hx).2
  have hm : ∀ {t r : ℝ}, φ (realPt (j.sign * t)) = realPt r → r ∈ uIcc r₁ r₂ → realPt (j.sign * t) ∈ A := fun {t r} e hr =>
    ⟨r, hr, h.cht.inj (hv r hr).1 (real_closed _) ((hv r hr).2.trans e.symm)⟩
  have a1 := hm e1 left_mem_uIcc
  have a2 := hm e2 right_mem_uIcc
  have hyA : realPt y ∈ A := by
    have g1 : t₁ ≤ |y| := min_le_right _ _
    have g2 : |y| ≤ t₂ := le_max_right _ _
    cases j <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy a1 a2
    · rw [abs_of_neg (by linarith)] at g1 g2
      exact real_between hAc hAr a2 a1 (by linarith) (by linarith)
    · rw [abs_of_pos (by linarith)] at g1 g2
      exact real_between hAc hAr a1 a2 (by linarith) (by linarith)
  obtain ⟨r, hr, e⟩ := hyA
  exact ⟨r, hray r hr, by rw [← e]; exact (hv r hr).2⟩

end Och

variable {j : Side} {κ κ' : ℝ → ℂ} {b c b' c' : ℝ}

/-- **The outer side of a crosscut, with a chart which fixes `0` and `∞`.** -/
theorem och_of (h : Sct j κ b c) : ∃ φ, Och φ (pt '' (κ '' I)) ∧ ∀ p ∈ half, φ p ∉ pt '' (κ '' I) := by
  obtain ⟨m, σ, -, hm, h0, hct, ⟨z, hz⟩, -, -⟩ := outer h
  have hT : Cht (N17_2Chart.aff 1 z ∘ exchange) := (N7_3Fin.Emb.aff one_pos z).cht.comp N9_3Fin.cht_exchange
  have t0 : (N17_2Chart.aff 1 z ∘ exchange) (pt 0) = pole := by
    show N17_2Chart.aff 1 z (exchange (pt 0)) = _
    rw [N17_2Ends.exchange_pt_zero]; rfl
  have t1 : (N17_2Chart.aff 1 z ∘ exchange) pole = realPt z := by
    show N17_2Chart.aff 1 z (exchange pole) = _
    rw [show exchange pole = pt 0 from N17_2Ends.exchange_pole, N17_2Chart.aff_pt]
    show pt _ = pt _
    congr 1; push_cast; ring
  refine ⟨m ∘ (N17_2Chart.aff 1 z ∘ exchange), ⟨hm.cht.comp hT, ?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩, fun p hp hn => ?_⟩
  rotate_right
  · rw [← hct] at hn
    obtain ⟨_, ⟨x, -, rfl⟩, e⟩ := hn
    exact real_not x (hm.cht.inj (real_closed x) (subset_closure (hT.up hp)) e ▸ hT.up hp)
  · show m ((N17_2Chart.aff 1 z ∘ exchange) (pt 0)) = _; rw [t0, h0]
  · show m ((N17_2Chart.aff 1 z ∘ exchange) pole) = _; rw [t1, hz]
  · exact ((isCompact_Icc.image_of_continuousOn h.cont).image OnePoint.continuous_coe).isClosed
  · rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
    rcases h.real_ends ht (x := 0) (by rw [Complex.ofReal_zero]; exact OnePoint.coe_injective e) with h1 | h1
    · exact ray_ne h.out h1.symm
    · exact ray_ne h.inn h1.symm
  · rintro ⟨_, _, e⟩; exact OnePoint.coe_ne_infty _ e
  · rw [← hct]
    by_cases h1 : y = 0
    · subst h1
      have : m ((N17_2Chart.aff 1 z ∘ exchange) (realPt 0)) ∈ half := hy
      rw [realPt_zero, t0, h0, ← realPt_zero] at this
      exact absurd this (real_not 0)
    · have e : (N17_2Chart.aff 1 z ∘ exchange) (realPt y) = realPt (-y⁻¹ + z) := by
        show N17_2Chart.aff 1 z (exchange (realPt y)) = _
        rw [N10_7Fin.exch_real h1]
        show N17_2Chart.aff 1 z (pt _) = _
        rw [N17_2Chart.aff_pt]
        show pt _ = pt _
        congr 1; push_cast; ring
      have h2 : m (realPt (-y⁻¹ + z)) ∈ half := by rw [← e]; exact hy
      refine ⟨realPt (-y⁻¹ + z), ⟨_, abs_le.1 (not_lt.1 fun h3 => hm.bank _ h3.le h2), rfl⟩, ?_⟩
      show m _ = m ((N17_2Chart.aff 1 z ∘ exchange) (realPt y))
      rw [e]

/-- **The outer side misses a crosscut in the pocket.** -/
theorem out_dis (h' : Sct j κ' b' c') (h1 : |c| < |c'|) (h2 : |b'| < |b|) (hd : Disjoint (κ '' I) (κ' '' I)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hm : N14_1FinTrcFwd.Cap m) (h0 : m pole = pt 0) (hct : m '' Ct = pt '' (κ '' I))
    (hl : ∀ x : ℝ, 1 ≤ x → m (realPt (σ * x)) = pole ∨ ∃ r, m (realPt (σ * x)) = realPt r ∧ (r ∈ j.opp.ray ∨ (r ∈ j.ray ∧ |b| ≤ |r|)))
    (hh : ∀ x : ℝ, 1 ≤ x → ∃ r ∈ j.ray, m (realPt (-(σ * x))) = realPt r ∧ |r| ≤ |c|) : ∀ p ∈ closure half, m p ∉ pt '' (κ' '' I) := by
  intro p hp hn
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨q, hq, e⟩ := hm.stay (K := pt '' (κ' '' I)) ((isPreconnected_Icc.image _ h'.cont).image _ OnePoint.continuous_coe.continuousOn)
    (by rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact closed_pt (h'.im_nonneg ht))
    (by
      rintro _ ⟨z, hz, rfl⟩ h3
      rw [hct] at h3
      obtain ⟨z', hz', e⟩ := h3
      exact disjoint_left.1 hd (OnePoint.coe_injective e ▸ hz') hz) hn ⟨p, hp, rfl⟩ (show realPt c' ∈ _ from ⟨_, ⟨1, i1, h'.one⟩, rfl⟩)
  rcases half_cases hq with h3 | rfl | ⟨x, rfl⟩
  · exact real_not c' (e ▸ hm.cht.up h3)
  · rw [h0, ← realPt_zero] at e; exact ray_ne h'.inn (realPt_inj e).symm
  · have h3 : 1 ≤ |x| := not_lt.1 fun h3 => real_not c' (e ▸ hm.cut x h3)
    have key : ∀ t : ℝ, 1 ≤ t → m (realPt (σ * t)) ≠ realPt c' ∧ m (realPt (-(σ * t))) ≠ realPt c' := fun t ht => by
      constructor
      · intro e1
        rcases hl t ht with h4 | ⟨r, h4, h5⟩
        · rw [h4] at e1; exact OnePoint.coe_ne_infty _ e1.symm
        · have h6 := realPt_inj (h4.symm.trans e1)
          subst h6
          rcases h5 with h5 | ⟨-, h5⟩
          · have := ray_mul h'.inn h5; nlinarith [mul_self_nonneg r]
          · have := h'.lt; linarith
      · intro e1
        obtain ⟨r, -, h4, h5⟩ := hh t ht
        have h6 := realPt_inj (h4.symm.trans e1)
        subst h6; linarith
    rcases hσ with rfl | rfl <;> rcases le_abs'.1 h3 with h4 | h4
    · exact (key (-x) (by linarith)).2 (by rw [one_mul, neg_neg]; exact e)
    · exact (key x h4).1 (by rw [one_mul]; exact e)
    · exact (key (-x) (by linarith)).1 (by rw [show -1 * -x = x by ring]; exact e)
    · exact (key x h4).2 (by rw [show -(-1 * x) = x by ring]; exact e)

end IGBlueprint.Lib.N14_1FinTrcPok
