import IGBlueprint.Lib.N11_4WchCut

/-!
# Node 11.4, `WallChange`: the test functions for a cut near the start
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N11_4Wch
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- The trace of a compact set of the sphere in the plane. -/
theorem plane_compact {Q : Set Sph} (hQ : IsCompact Q) (hp : pole ∉ Q) : IsCompact {z : ℂ | pt z ∈ Q} := by
  have h1 : Q ⊆ range (OnePoint.some : ℂ → Sph) := fun q hq => by
    induction q using OnePoint.rec with
    | infty => exact absurd hq hp
    | coe z => exact ⟨z, rfl⟩
  exact (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1).2 hQ

/-- A test function which is `1` on `Q` and `0` off the open set `O`. -/
theorem test_fn {Q O : Set Sph} (hQ : IsCompact Q) (hp : pole ∉ Q) (hO : IsOpen O) (h : Q ⊆ O) :
    ∃ (u : ℂ → ℝ) (E : ℝ), Tfn u E ∧ (∀ p ∈ Q, ext u p = 1) ∧ ∀ p, p ∉ O → ext u p = 0 := by
  obtain ⟨u, E, h1, h2, h3, -⟩ := N14_1FinTrcCor.smooth_cut (plane_compact hQ hp) (hO.preimage OnePoint.continuous_coe) fun z hz => h hz
  refine ⟨u, E, h1, fun p hq => ?_, fun p hq => ?_⟩
  · induction p using OnePoint.rec with
    | infty => exact absurd hq hp
    | coe z => exact h2 z hq
  · induction p using OnePoint.rec with
    | infty => rfl
    | coe z => exact h3 z hq

/-- The function `u ∘ h` inside a half disc. -/
def cutU (h : SphereMap) (u : ℂ → ℝ) (β : ℝ) : Sph → ℝ := fun p => p.elim 0 fun z => if ‖z‖ < β then ext u (h (pt z)) else 0

theorem cutU_in {h : SphereMap} {u : ℂ → ℝ} {β : ℝ} {z : ℂ} (hz : ‖z‖ < β) : cutU h u β (pt z) = ext u (h (pt z)) := ite_eq_left hz
theorem cutU_out {h : SphereMap} {u : ℂ → ℝ} {β : ℝ} {z : ℂ} (hz : β ≤ ‖z‖) : cutU h u β (pt z) = 0 := ite_eq_right (not_lt.2 hz)

/-- The function is read on the half plane when `u` is `0` near the image of the half circle. -/
theorem cutU_rdg {h : SphereMap} {u : ℂ → ℝ} {β E : ℝ} (hh : ContinuousOn h (closure half)) (hu : Tfn u E) {O : Set Sph} (hO : IsOpen O)
    (h0 : ∀ p ∈ O, ext u p = 0) (h1 : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ = β → h (pt z) ∈ O) : Rdg h u (cutU h u β) where
  cont := by
    intro p hp
    have hout : ∀ q, q ∉ pt '' closedBall 0 β → cutU h u β q = 0 := fun q hq => by
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z => exact cutU_out (by by_contra h2; exact hq ⟨z, by rw [mem_closedBall_zero_iff]; exact (not_le.1 h2).le, rfl⟩)
    have hcl : IsClosed (pt '' closedBall (0 : ℂ) β) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    by_cases hq : p ∈ pt '' closedBall 0 β
    · obtain ⟨z, hz, rfl⟩ := hq
      rw [mem_closedBall_zero_iff] at hz
      rcases hz.lt_or_eq with h2 | h2
      · have h3 : pt '' ball 0 β ∈ 𝓝 (pt z) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨z, mem_ball_zero_iff.2 h2, rfl⟩
        refine ((hu.cont.continuousAt.comp_continuousWithinAt (hh _ hp)).congr_of_eventuallyEq ?_ (cutU_in h2))
        filter_upwards [nhdsWithin_le_nhds h3]
        rintro _ ⟨w, hw, rfl⟩
        exact cutU_in (mem_ball_zero_iff.1 hw)
      · have h3 : ∀ᶠ q in 𝓝[closure half] (pt z), h q ∈ O := (hh _ hp).eventually (hO.mem_nhds (h1 z (N6_3Fin.closure_half_coe hp) h2))
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (cutU_out h2.ge)
        filter_upwards [h3] with q hq
        induction q using OnePoint.rec with
        | infty => rfl
        | coe w =>
          by_cases h4 : ‖w‖ < β
          · exact (cutU_in h4).trans (h0 _ hq)
          · exact cutU_out (not_lt.1 h4)
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (hout p hq)
      filter_upwards [nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hq)] with q hq using hout q hq
  loc z hz := by
    rcases lt_trichotomy ‖z‖ β with h2 | h2 | h2
    · left
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h2] with y hy using cutU_in hy
    · right
      have h3 : ContinuousAt (fun y : ℂ => h (pt y)) z := by
        have h4 : closure half ∈ 𝓝 (pt z) := mem_of_superset ((OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).mem_nhds ⟨z, hz, rfl⟩) subset_closure
        exact ContinuousAt.comp (g := h) (hh.continuousAt h4) OnePoint.continuous_coe.continuousAt
      filter_upwards [h3.eventually (hO.mem_nhds (h1 z hz.le h2))] with y hy
      by_cases h4 : ‖y‖ < β
      · exact (cutU_in h4).trans (h0 _ hy)
      · exact cutU_out (not_lt.1 h4)
    · right
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with y hy using cutU_out (le_of_lt hy)
  zero p _ h2 := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      by_cases h4 : ‖z‖ < β
      · exact (cutU_in h4).trans h2
      · exact cutU_out (not_lt.1 h4)

theorem cutU_joined {h : SphereMap} {u : ℂ → ℝ} {β x : ℝ} (hx : β ≤ x) : JoinedU (cutU h u β) (realPt x) := by
  refine ⟨_, far_conn' β, ?_, mem_insert _ _, .inr ⟨x, hx, rfl⟩, ?_⟩
  · rintro _ (rfl | ⟨y, _, rfl⟩)
    · exact N17_2Chart.pole_mem
    · exact real_closed y
  · rintro _ (rfl | ⟨y, hy, rfl⟩)
    · rfl
    · exact cutU_out (by rw [Complex.norm_real, Real.norm_eq_abs]; exact (show β ≤ y from hy).trans (le_abs_self y))

variable {d d' : ChordData} {φ : SphereMap} {ℓ T a b : ℝ}

/-- **The data of the gate lemma for a cut near the start.** -/
theorem Near.cut (n : Near d d' φ ℓ) (hT : 0 < T) (ha : a ∈ Ioo (-ℓ) 0) (hb : b ∈ Ioo 0 ℓ)
    (h1 : ∀ x ∈ Icc 0 b, d.f (realPt x) ≠ d.f (realPt a)) (h2 : ∀ x ∈ Ioo a 0, d.f (realPt x) ≠ d.f (realPt a))
    (h3 : ∀ x ∈ Ioo 0 b, d.f (realPt x) ≠ d.f (realPt b)) {C : Set Sph} (hC : IsClosed C)
    (hQ : ∀ x : ℝ, |x| ≤ 1 → d.f (emb T a b (realPt x)) ∉ C) :
    ∃ (N : ℕ) (B E B₁ ρ : ℝ) (u : ℂ → ℝ) (U : Sph → ℝ) (v : ℂ → ℝ), 0 < B ∧
      CutU N B E B₁ ρ d d' (d.f ∘ emb T a b) (emb T a b) (φ ∘ emb T a b) u U v (-1) ∧ ∀ p ∈ C, ext u p = 0 := by
  have E1 := emb_cht hT ha.2 hb.1
  obtain ⟨ea, eb⟩ := emb_ends hT ha.2 hb.1
  set e := emb T a b with he
  set h : SphereMap := d.f ∘ e with hh
  have dc : ContinuousOn d.f (closure half) := n.good.2.1.2
  have hc : ContinuousOn h (closure half) := dc.comp E1.cont E1.maps
  have rc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hrc : Continuous fun x : ℝ => h (realPt x) := hc.comp_continuous rc real_closed
  have frc : Continuous fun x : ℝ => d.f (realPt x) := dc.comp_continuous rc real_closed
  have hin : ∀ x : ℝ, |x| < 1 → h (realPt x) ∈ d.region := fun x hx => mem_image_of_mem _ (emb_cut hT ha.2 hb.1 hx)
  have ho : ∀ x : ℝ, d.f (realPt x) ∉ d.region := n.real_off
  have npole : ∀ {q}, q ∈ d.region → q ≠ pole := fun hq e0 => pole_not (n.good.2.2 (e0 ▸ hq))
  -- the cut
  set Q : Set Sph := (fun x : ℝ => h (realPt x)) '' Icc (-1) 1 with hQd
  have cQ : IsCompact Q := isCompact_Icc.image hrc
  have ends : ∀ x : ℝ, |x| ≤ 1 → |x| < 1 ∨ x = 1 ∨ x = -1 := fun x hx => by
    rcases hx.lt_or_eq with h4 | h4
    · exact .inl h4
    · exact .inr (eq_or_eq_neg_of_abs_eq h4)
  have h_1 : h (realPt 1) = d.f (realPt a) := congrArg d.f ea
  have h_m : h (realPt (-1)) = d.f (realPt b) := congrArg d.f eb
  have pQ : pole ∉ Q := by
    rintro ⟨x, hx, e0⟩
    rcases ends x (abs_le.2 hx) with h4 | rfl | rfl
    · exact npole (hin x h4) e0
    · exact n.fin a ⟨ha.1, by linarith [ha.2, n.pos]⟩ (h_1.symm.trans e0)
    · exact n.fin b ⟨by linarith [hb.1, n.pos], hb.2⟩ (h_m.symm.trans e0)
  -- the first bank
  set G : Set Sph := (fun x : ℝ => d.f (realPt x)) '' Icc 0 b with hG
  have cG : IsCompact G := isCompact_Icc.image frc
  have a1 : h (realPt 1) ∉ G := by rw [h_1]; rintro ⟨x, hx, e0⟩; exact h1 x hx e0
  obtain ⟨β, hβ, h4⟩ : ∃ β > 1, ∀ x ∈ Icc 1 β, h (realPt x) ∉ G := by
    have h5 : ∀ᶠ x in 𝓝 (1 : ℝ), h (realPt x) ∈ Gᶜ := hrc.continuousAt.eventually (cG.isClosed.isOpen_compl.mem_nhds a1)
    obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨1 + δ / 2, by linarith, fun x hx => h6 ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  have hβ0 : 0 < β := by linarith
  -- the half circle
  set S : Set Sph := h '' (pt '' (sphere 0 β ∩ {z | 0 ≤ z.im})) with hS
  have cS : IsCompact S := by
    refine IsCompact.image_of_continuousOn (((isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image
      OnePoint.continuous_coe) (hc.mono ?_)
    rintro _ ⟨z, hz, rfl⟩; exact closed_pt hz.2
  have hSQ : Disjoint S Q := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨z, ⟨hz, hz0⟩, rfl⟩, rfl⟩ ⟨x, hx, e0⟩
    have hz1 : ‖z‖ = β := mem_sphere_zero_iff_norm.1 hz
    have e0 : h (realPt x) = h (pt z) := e0
    have hx' := abs_le.2 hx
    rcases (show 0 ≤ z.im from hz0).eq_or_lt with him | him
    · -- a real point
      have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← him])
      rw [hzr, Complex.norm_real, Real.norm_eq_abs] at hz1
      set y := z.re
      rw [hzr] at e0
      have e0 : h (realPt x) = h (realPt y) := e0
      obtain ⟨p, -, -, ep⟩ := emb_bank hT ha hb (x := y) (by rw [hz1]; exact hβ.le)
      have hyp : h (realPt y) = d.f (realPt p) := congrArg d.f ep
      rcases ends x hx' with h6 | rfl | rfl
      · exact ho p (hyp ▸ e0 ▸ hin x h6)
      · rcases eq_or_eq_neg_of_abs_eq hz1 with h7 | h7
        · obtain ⟨⟨p, hp, ep⟩, -⟩ := emb_real hT ha.2 hb.1 (x := y) (by linarith)
          have hpa : p ≠ a := by
            rintro rfl
            have := real_inj (E1.inj (real_closed _) (real_closed _) (ep.trans ea.symm)); linarith
          refine h2 p ⟨lt_of_le_of_ne hp.1 hpa.symm, hp.2⟩ ?_
          rw [← h_1, e0]; exact (congrArg d.f ep).symm
        · obtain ⟨-, p, hp, ep⟩ := emb_real hT ha.2 hb.1 (x := -y) (by linarith)
          rw [neg_neg] at ep
          refine h1 p ⟨hp.1.le, hp.2⟩ ?_
          rw [← h_1, e0]; exact (congrArg d.f ep).symm
      · rcases eq_or_eq_neg_of_abs_eq hz1 with h7 | h7
        · refine h4 y ⟨by linarith, h7.le⟩ ?_
          rw [← e0, h_m]; exact ⟨b, ⟨hb.1.le, le_rfl⟩, rfl⟩
        · obtain ⟨-, p, hp, ep⟩ := emb_real hT ha.2 hb.1 (x := -y) (by linarith)
          rw [neg_neg] at ep
          have hpb : p ≠ b := by
            rintro rfl
            have := real_inj (E1.inj (real_closed _) (real_closed _) (ep.trans eb.symm)); linarith
          refine h3 p ⟨hp.1, lt_of_le_of_ne hp.2 hpb⟩ ?_
          rw [← h_m, e0]; exact (congrArg d.f ep).symm
    · have h5 : e (pt z) ∈ half := E1.up ⟨z, him, rfl⟩
      rcases ends x hx' with h6 | rfl | rfl
      · have h7 := E1.inj (real_closed x) (closed_pt him.le) (n.inj_half (emb_cut hT ha.2 hb.1 h6) h5 e0)
        have h8 : (x : ℂ) = z := OnePoint.coe_injective h7
        rw [← h8, Complex.norm_real, Real.norm_eq_abs] at hz1; linarith
      · exact ho a (h_1 ▸ e0 ▸ mem_image_of_mem _ h5)
      · exact ho b (h_m ▸ e0 ▸ mem_image_of_mem _ h5)
  -- the function `u`
  have hCQ : Disjoint (C ∪ S) Q := by
    rw [disjoint_union_left]
    refine ⟨disjoint_left.2 ?_, hSQ⟩
    rintro _ h5 ⟨x, hx, rfl⟩; exact hQ x (abs_le.2 hx) h5
  obtain ⟨O, O', oO, oO', sO, sO', hOO⟩ := SeparatedNhds.of_isCompact_isCompact (hC.isCompact.union cS) cQ hCQ
  obtain ⟨u, E, tu, u1, u0⟩ := test_fn cQ pQ oO' sO'
  have uO : ∀ p ∈ O, ext u p = 0 := fun p hp => u0 p fun h' => disjoint_left.1 hOO hp h'
  -- the function `v`
  set K : Set Sph := (fun x : ℝ => h (realPt x)) '' Icc 1 β with hK
  have cK : IsCompact K := isCompact_Icc.image hrc
  have pK : pole ∉ K := by
    rintro ⟨x, hx, e0⟩
    obtain ⟨⟨p, hp, ep⟩, -⟩ := emb_real hT ha.2 hb.1 hx.1
    exact n.fin p ⟨ha.1.trans_le hp.1, by linarith [hp.2, n.pos]⟩ ((congrArg d.f ep).symm.trans e0)
  obtain ⟨v, E', tv, v1, v0⟩ := test_fn cK pK cG.isClosed.isOpen_compl (by rintro _ ⟨x, hx, rfl⟩; exact h4 x hx)
  obtain ⟨B₁, hB₁⟩ := (tv.supp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (tv.smooth.continuous_fderiv (by simp))
  obtain ⟨ρ, hρ⟩ := tv.supp.isCompact.isBounded.exists_norm_le
  obtain ⟨N, B, hB, hN, hN'⟩ := bound_two d d'
  have mono : ∀ {f : ℂ → ℝ} {E₁ E₂ : ℝ}, Tfn f E₁ → E₁ ≤ E₂ → Tfn f E₂ := fun hf hE => ⟨hf.smooth, hf.supp, hf.cost.trans hE⟩
  have noj : ∀ x : ℝ, 1 ≤ |x| → ∃ s : Side, ∃ p ∈ s.ray, e (realPt x) = realPt p ∧ p ∉ d.w.marks ∧ d.w.cum s |p| = 0 ∧
      ∃ y ∈ s.ray, φ (realPt p) = realPt y ∧ y ∉ d'.w.marks ∧ d'.w.cum s |y| = 0 := fun x hx => by
    obtain ⟨p, hp, hp0, ep⟩ := emb_bank hT ha hb hx
    obtain ⟨s, hs⟩ := ray_ex hp0
    obtain ⟨m1, m2, m3⟩ := n.flat s p hs hp
    exact ⟨s, p, hs, ep, m1, m2, m3⟩
  have nohit : ∀ q ∈ half ∪ seg ℓ, q ≠ pole := by
    rintro q (h5 | ⟨x, -, rfl⟩)
    · exact fun e0 => pole_not (e0 ▸ h5)
    · exact OnePoint.coe_ne_infty _
  have hm := emb_mem hT ha hb
  refine ⟨N, B, max E E', B₁, ρ, u, cutU h u β, v, hB, ⟨n.beyond hT ha hb, n.beyond' hT ha hb, hN, hN', mono tu (le_max_left _ _), ?_, ?_,
    mono tv (le_max_right _ _), hB₁, hρ, .inr rfl, ?_, ?_, ?_, ?_, ?_, .inr ⟨?_, ?_⟩⟩, fun p hp => uO p (sO (.inl hp))⟩
  · exact cutU_rdg hc tu oO uO fun z hz hz1 => sO (.inr ⟨_, ⟨z, ⟨mem_sphere_zero_iff_norm.2 hz1, hz⟩, rfl⟩, rfl⟩)
  · intro x hx
    refine (cutU_in (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)).trans (u1 _ ⟨x, abs_le.1 hx, rfl⟩)
  · intro x hx
    left
    obtain ⟨-, p, hp, ep⟩ := emb_real hT ha.2 hb.1 hx.le
    refine v0 _ fun h5 => h5 ⟨p, ⟨hp.1.le, hp.2⟩, ?_⟩
    rw [neg_one_mul]; exact (congrArg d.f ep).symm
  · intro x hx
    rw [neg_one_mul, neg_neg]
    rcases le_total x β with h5 | h5
    · exact .inl (v1 _ ⟨x, ⟨hx.le, h5⟩, rfl⟩)
    · exact .inr (cutU_joined h5)
  · rintro x hx (h5 | ⟨m, hm1, h5⟩)
    · exact absurd h5 (nohit _ (hm (real_closed x)))
    · obtain ⟨s, p, -, ep, m1, -⟩ := noj x hx
      exact absurd (real_inj (ep.symm.trans h5) ▸ hm1) m1
  · intro x hx h5
    obtain ⟨s, p, -, ep, -, -, y, -, ey, m1, -⟩ := noj x hx
    have e5 : (φ ∘ e) (realPt x) = realPt y := (congrArg φ ep).trans ey
    rw [e5] at h5
    rcases h5 with h5 | ⟨m, hm1, h5⟩
    · exact absurd h5 (OnePoint.coe_ne_infty _)
    · exact absurd (real_inj h5 ▸ hm1) m1
  · intro x hx
    obtain ⟨s, p, hs, ep, -, c1, y, hy, ey, -, c2⟩ := noj x hx
    exact .inr (.inr ⟨s, p, hs, y, hy, ep, (congrArg φ ep).trans ey, c1.trans c2.symm⟩)
  · rintro ⟨q, hq, e0⟩; exact nohit _ (hm hq) e0
  · rintro ⟨q, hq, e0⟩
    rcases hm hq with h5 | ⟨x, hx, h5⟩
    · exact pole_not (e0 ▸ n.up h5)
    · by_cases hx0 : x = 0
      · have e0 : φ (emb T a b q) = pole := e0
        rw [← h5, hx0, ← zero_real, n.zero] at e0; exact OnePoint.coe_ne_infty _ e0
      · obtain ⟨s, hs⟩ := ray_ex hx0
        obtain ⟨-, -, y, -, ey, -⟩ := n.flat s x hs hx
        have e0 : φ (emb T a b q) = pole := e0
        rw [← h5, ey] at e0; exact OnePoint.coe_ne_infty _ e0

end IGBlueprint.Lib.N11_4Wch
