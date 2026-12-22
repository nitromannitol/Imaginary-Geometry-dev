import IGBlueprint.Lib.N7_4FinBM
import IGBlueprint.Lib.N8_2FinCutL
import IGBlueprint.Lib.N10_8FinSep

/-!
# Node 7.4: a line cut at its exit from a ball, after a first cut

`ok_cut`: in the state after the second line has run along `α`, the first line leaves the ball of radius `R`
during its lifetime, has not met the ray of its side before, and is inside the half-plane at this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj)
open IGBlueprint.Lib.N8_3Fin (farSet isClosed_farSet pt_mem_farSet pole_mem_farSet)
open IGBlueprint.Lib.N10_6Fin (Gd ES Tm GSt)

variable {k : ℝ} {s : Side} {w : Word} {α : Curve} {w' : Word} {e' : ℝ} {f : SphereMap} {C : ℝ}

/-- What is known at the cut. -/
def CutOk (s : Side) (f : SphereMap) (R : ℝ) (F : Set Sph) (a : Stage) : Prop :=
  Cl F s a ∧ (a.segment (cT F a)).finish ∈ half ∧ ∀ p ∈ (a.segment (cT F a)).trace, f p ∈ cb R

/-- **A line cut at its exit from a ball, after a first cut.** -/
theorem ok_cut (hk : ordinary k) (h : At k s w (Curve.const (pt 0)) α w' e' f C) (hw : w'.ready) {X r R : ℝ}
    (hB : Base k s w X r) (hr2 : -2 < r) (hr : r ≤ 0) (hR : 0 < R) (hX : 2 * (R + C) + R + C ≤ X)
    {F : Set Sph} (hF : IsClosed F) (hFf : ∀ p ∈ closure half, p ∈ F ↔ f p ∈ farSet R) :
    ∀ᵐ a ∂stageLaw k w', CutOk s f R F a := by
  have hk0 := hk.1
  have hav : -2 < avoid k := by unfold avoid; linarith
  have hav' : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have hC := h.C_nonneg
  set L : ℝ := 2 * (R + C) + R with hL
  obtain ⟨b1, b2⟩ := h.cum_bd hk hB hr hX
  have b3 : ∀ σ : Side, ∀ z ∈ Ico 0 L, -2 < w'.cum σ z := fun σ z hz => by
    rcases N8_1Fin.side_cases s σ with rfl | rfl
    · exact hav.trans_le (b1 z hz)
    · exact hr2.trans_le (b2 z hz)
  -- the point sent to the end of the ball on the other side
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, ∀ y : ℝ, f (realPt y) = realPt (-(s.sign * R)) →
      realPt (-(s.sign * R)) ∉ α.trace → y = y₀ := by
    by_cases hex : ∃ y : ℝ, f (realPt y) = realPt (-(s.sign * R)) ∧ realPt (-(s.sign * R)) ∉ α.trace
    · obtain ⟨y₀, e₀, h₀⟩ := hex
      refine ⟨y₀, fun y e h1 => realPt_inj (h.seen _ (realPt_mem y) _ (realPt_mem y₀) (e.trans e₀.symm) ?_ (e ▸ h1))⟩
      rw [e, N42_1Fin.mem_const]
      exact neg_ne_zero.2 (mul_ne_zero (sign_ne s) hR.ne')
    · exact ⟨0, fun y e h1 => absurd ⟨y, e, h1⟩ hex⟩
  have hpath := PathMeasurable.aemeasurable_path hk0 hw.1
  have m1 : ∀ᵐ a ∂stageLaw k w', ∀ y : ℝ, 0 < s.sign * y → s.sign * y < L / 2 → realPt y ∉ a.path.trace :=
    ae_of_ae_map (f := Stage.path) hpath (miss_near hk hw b1)
  have m2 : ∀ᵐ a ∂stageLaw k w', a.path.finish ≠ pole → ∃ z : ℝ, a.path.finish = realPt z ∧ L ≤ |z| :=
    ae_of_ae_map (f := Stage.path) hpath (finish_far hk hw b3)
  have m3 : ∀ᵐ a ∂stageLaw k w', 0 < s.opp.sign * y₀ → s.opp.sign * y₀ < L / 2 → realPt y₀ ∉ a.path.trace := by
    by_cases hc : 0 < s.opp.sign * y₀ ∧ s.opp.sign * y₀ < L / 2
    swap
    · exact Eventually.of_forall fun a c1 c2 => absurd ⟨c1, c2⟩ hc
    have n1 := (abs_nonneg _).trans (N10_7Fin.cum_abs w' .left 0)
    have n2 := (abs_nonneg _).trans (N10_7Fin.cum_abs w' .right 0)
    have h1 := N10_7Fin.no_real hk hr2 (add_nonneg n1 n2) (s := s.opp) hw (fun σ z _ => ?_) hc.1
      fun z hz => b2 z ⟨hz.1, by linarith [hz.2]⟩
    · have h2 : s.opp.sign * (s.opp.sign * y₀) = y₀ := by rw [← mul_assoc, sign_sq, one_mul]
      rw [h2] at h1
      filter_upwards [ae_of_ae_map (f := Stage.path) hpath h1] with a ha _ _
      exact ha
    · cases σ
      · exact (N10_7Fin.cum_abs w' .left z).trans (le_add_of_nonneg_right n2)
      · exact (N10_7Fin.cum_abs w' .right z).trans (le_add_of_nonneg_left n1)
  filter_upwards [N10_6Fin.ae_Gd hk0 hw.1, N6_2Assembly.ae_life_pos hk hw, m1, m2, m3] with a ha hl m1 m2 m3
  have hgst := N10_6Fin.Gd.gst ha
  have hg := hgst.1
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  have hcl : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life → pt (a.η u) ∈ closure half := fun u hu =>
    N10_8Fin.mem_closed.2 (hg.2.1 _ hu)
  -- the line leaves the ball
  have hES : a ∈ ES (N4_6ClosedHit.closedHit F) := by
    set K : Set Sph := closure half ∩ f ⁻¹' cb R with hK
    have hKc : IsClosed K := h.pre.cont.preimage_isClosed_of_isClosed isClosed_closure (isClosed_cb R)
    have hfin : a.path.finish ∈ Kᶜ := by
      rintro ⟨h1, h2⟩
      by_cases hp : a.path.finish = pole
      · rw [mem_preimage, hp, h.pre.inf] at h2
        obtain ⟨z, -, e⟩ := h2
        exact OnePoint.coe_ne_infty z e
      · obtain ⟨z, e, hz⟩ := m2 hp
        rw [mem_preimage, e] at h2
        have := h.near_cb h2
        linarith
    obtain ⟨t, ht, htK⟩ := N10_7Fin.near_end hg hl hKc.isOpen_compl hfin
    have h1 := hcl t ht.le
    refine (N10_6Fin.of_hit (N4_6ClosedHit.closedHit_valid hF) ha ht ?_).1
    refine Set.not_disjoint_iff.2 ⟨pt (a.η t), (N10_7Fin.mem_seg hg).2 ⟨t, le_rfl, rfl⟩, ?_⟩
    rw [hFf _ h1]
    exact (cb_or_far R (f (pt (a.η t)))).resolve_left fun h2 => htK ⟨h1, h2⟩
  obtain ⟨t1, t2, t3⟩ := visit_spec hF hES
  set T := cT F a with hT
  -- before the cut the image stays in the ball
  have hin : ∀ u ≤ T, f (pt (a.η u)) ∈ cb R := by
    have h1 : ∀ u < T, f (pt (a.η u)) ∈ cb R := fun u hu => by
      have h2 := hcl u ((ENNReal.coe_le_coe.2 hu.le).trans t1.le)
      exact (cb_or_far R _).resolve_right fun h3 => t2 u hu ((hFf _ h2).2 h3)
    intro u hu
    rcases hu.lt_or_eq with h2 | h2
    · exact h1 u h2
    rw [h2]
    by_cases hT0 : T = 0
    · have h3 : pt (a.η T) = pt 0 := by rw [hT0, N4_1.eta_zero hg]
      rw [h3, h.tipM.1, N42_1Fin.finish_const, mem_cb, norm_zero]; exact hR.le
    have hT0' : 0 < T := pos_iff_ne_zero.2 hT0
    have h4 : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0'⟩
    have h5 : Tendsto (fun u => pt (a.η u)) (𝓝[<] T) (𝓝[closure half] (pt (a.η T))) :=
      tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe.comp hη).tendsto T).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun u hu => hcl u ((ENNReal.coe_le_coe.2 (le_of_lt hu)).trans t1.le)⟩
    exact (isClosed_cb R).mem_of_tendsto ((h.pre.cont _ (hcl T t1.le)).tendsto.comp h5)
      (eventually_nhdsWithin_of_forall fun u hu => h1 u hu)
  have hseg : ∀ p ∈ (a.segment T).trace, f p ∈ cb R ∧ p ∈ a.path.trace := fun p hp => by
    obtain ⟨u, hu, rfl⟩ := (N10_7Fin.mem_seg hg).1 hp
    exact ⟨hin u hu, N4_5Q.mem_finiteTrace hg _⟩
  have hoff : ∀ y : ℝ, 0 < s.sign * y → realPt y ∉ (a.segment T).trace := fun y hy hm => by
    obtain ⟨h1, h2⟩ := hseg _ hm
    have h3 := h.near_cb h1
    refine m1 y hy ?_ h2
    have : s.sign * y ≤ |y| := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul]; cases s <;> simp [Side.sign]
    linarith
  have hfm : (a.segment T).finish = pt (a.η T) := by
    rw [N8_2Fin.segment_raw hη, N4_3Rep.finish_ofRaw]
    show pt (a.η ((T : ℝ) * (1 : ℝ)).toNNReal) = _
    rw [mul_one, Real.toNNReal_coe]
  have htm : pt (a.η T) ∈ (a.segment T).trace := (N10_7Fin.mem_seg hg).2 ⟨T, le_rfl, rfl⟩
  have hct : ∀ {p}, p ∈ (Curve.const (pt 0)).trace ↔ p = pt 0 := fun {p} => by
    constructor
    · rintro ⟨u, hu, rfl⟩; exact N42_1Fin.const_run _ u hu
    · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, N42_1Fin.const_run _ 0 ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨⟨hES, disjoint_right.2 ?_⟩, ?_, fun p hp => (hseg p hp).1⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hoff y hy
  rw [hfm]
  rcases N7_3Fin.closed_cases (hcl T t1.le) with h1 | h1 | ⟨y, h1⟩
  · exact h1
  · exact absurd h1 (OnePoint.coe_ne_infty _)
  exfalso
  rw [h1] at htm
  obtain ⟨c1, c2⟩ := hseg _ htm
  have c3 : f (realPt y) ∈ farSet R := by rw [← h1]; exact (hFf _ (hcl T t1.le)).1 t3
  have hy0 : f (realPt y) ≠ pt 0 := fun e => by
    rw [e, pt_mem_farSet, norm_zero] at c3; linarith
  have hys : s.sign * y < 0 := by
    rcases lt_trichotomy (s.sign * y) 0 with h2 | h2 | h2
    · exact h2
    · exfalso
      have : y = 0 := (mul_eq_zero.1 h2).resolve_left (sign_ne s)
      rw [this, realPt_zero, h.tipM.1, N42_1Fin.finish_const] at hy0
      exact hy0 rfl
    · exact absurd htm (hoff y h2)
  have hnσ : f (realPt y) ∉ (Curve.const (pt 0)).trace := fun h2 => hy0 (hct.1 h2)
  rcases h.trich y with h2 | h2 | ⟨z, e, z1, z2⟩
  · exact hnσ h2
  · exact absurd (h.onY y h2 hnσ) (not_le.2 hys)
  obtain ⟨v1, -⟩ := h.vis y z e z1 z2
  have hz1 : |z| = R := by
    rw [e] at c1 c3
    have d1 : ‖(z : ℂ)‖ ≤ R := mem_cb.1 c1
    have d2 : R ≤ ‖(z : ℂ)‖ := pt_mem_farSet.1 c3
    rw [Complex.norm_real, Real.norm_eq_abs] at d1 d2
    exact le_antisymm d1 d2
  have hz2 : z = -(s.sign * R) := by
    have h3 : s.sign * z ≤ 0 := by
      by_contra h3
      exact absurd (h.pos.trans_lt (v1 (not_le.1 h3))) (not_lt.2 hys.le)
    have h4 : |z| = |s.sign * z| := by rw [abs_mul]; cases s <;> simp [Side.sign]
    rw [h4, abs_of_nonpos h3] at hz1
    rw [← hz1, mul_neg, neg_neg, ← mul_assoc, sign_sq, one_mul]
  subst hz2
  have hyy := hy₀ y e z2
  have h5 : |y| ≤ R + C := h.near_cb c1
  have h6 : s.opp.sign * y = |y| := by
    have h7 : |y| = |s.sign * y| := by rw [abs_mul]; cases s <;> simp [Side.sign]
    rw [h7, abs_of_neg hys, sign_opp, neg_mul]
  rw [← hyy] at m3
  exact m3 (by rw [sign_opp, neg_mul]; linarith) (by rw [h6]; linarith) c2

end IGBlueprint.Lib.N7_4Fin
