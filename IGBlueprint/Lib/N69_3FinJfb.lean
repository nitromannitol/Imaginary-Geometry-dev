import IGBlueprint.Lib.N69_3FinJfa

/-!
# Node 69.3, `JunctStep`: the end chart of a state

**`far_inv`**: see `N69_3FinJfa`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open QuantumZipper (Hbar)

variable {C : SphereMap} {f : ℂ → ℂ} {θ : ℂ → ℝ} {E : EndChart} {r₀ R : ℝ}

/-- The composed inverse chart. -/
def invC (C : SphereMap) (θ : ℂ → ℝ) (E : EndChart) (R : ℝ) : EndChart :=
  ⟨fun p => InverseOn C (Out R) (E.f p), fun z => E.arg z - θ (value (InverseOn C (Out R) (E.f (pt z))))⟩

theorem side_real {s s' : Side} {x : ℝ} (h1 : realPt x ∈ s.physicalRay) (h2 : realPt x ∈ s'.physicalRay) : s = s' := by
  obtain ⟨y, hy, e⟩ := h1
  obtain ⟨y', hy', e'⟩ := h2
  rw [N7_3Fin.realPt_inj e] at hy
  rw [N7_3Fin.realPt_inj e'] at hy'
  exact N42_1Fin.side_unique hy hy'

/-- **The end chart of a state.** -/
theorem far_inv (h : FarC C f θ) (hE : ∀ r, 0 < r → r < r₀ → E.sector r .left pole) (h0 : 0 < r₀) :
    ∃ F : EndChart, ∃ r₁ > 0, ∀ r, 0 < r → r < r₁ → F.sector r .left pole ∧ (∀ p ∈ EndChart.base r, C (F.f p) = E.f p ∧ F.f p ∈ closure half) ∧
      ∀ (k : ℝ) (g : HField), F.pull k r (coordField hWin f θ (chi k) g) = E.pull k r g := by
  obtain ⟨R', hR', hinj', hray'⟩ := h.far
  obtain ⟨R, hRR, hinj, hray⟩ : ∃ R, R' < R ∧ InjOn C (Out R) ∧ ∀ s : Side, ∀ v : ℝ, R ≤ s.sign * v → C (realPt v) ∈ s.physicalRay :=
    ⟨R' + 1, lt_add_one _, hinj'.mono (by rintro p (h | ⟨z, h1, h2, h3⟩); exacts [Or.inl h, Or.inr ⟨z, h1, h2, by linarith⟩]), fun s v hv => hray' s v (by linarith)⟩
  have hcpt := out_compact R
  have hcK : ContinuousOn C (Out R) := h.cont.mono (far_sub R)
  have hInv : ContinuousOn (InverseOn C (Out R)) (C '' Out R) := N14_1.continuousOn_inverseOn hcpt hcK hinj
  have hspec : ∀ y ∈ C '' Out R, InverseOn C (Out R) y ∈ Out R ∧ C (InverseOn C (Out R) y) = y := fun y ⟨x, hx, he⟩ =>
    Classical.epsilon_spec (p := fun x => x ∈ Out R ∧ C x = y) ⟨x, hx, he⟩
  -- the radius
  obtain ⟨r₁, hr₁, hr₁0, hin⟩ : ∃ r₁ > 0, r₁ < r₀ ∧ ∀ p ∈ EndChart.base r₁, E.f p ∈ C '' Out R := by
    have hs := hE (r₀/2) (half_pos h0) (half_lt_self h0)
    have hb0 : pt 0 ∈ EndChart.base (r₀/2) := real_base (v := 0) (half_pos h0) (by rw [abs_zero]; exact half_pos h0)
    have hcl : MapsTo E.f (EndChart.base (r₀/2)) (closure half) := by
      have h1 : EndChart.base (r₀/2) ⊆ closure (pt '' halfDisk (r₀/2)) := image_closure_subset_closure_image OnePoint.continuous_coe
      have h2 : IsCompact (EndChart.base (r₀/2)) := by
        refine IsCompact.image ?_ OnePoint.continuous_coe
        exact (isCompact_closedBall (0:ℂ) (r₀/2)).of_isClosed_subset isClosed_closure (closure_minimal (fun w hw => ball_subset_closedBall hw.2) isClosed_closedBall)
      have h3 : EndChart.base (r₀/2) = closure (pt '' halfDisk (r₀/2)) := h1.antisymm (closure_minimal (image_mono subset_closure) h2.isClosed)
      rw [h3]
      exact hs.2.2.2.2.2.2.1.closure_of_continuousOn (h3 ▸ hs.2.2.1)
    have h1 : Tendsto E.f (𝓝[EndChart.base (r₀/2)] (pt 0)) (𝓝[closure half] pole) := by
      have := (hs.2.2.1 _ hb0).tendsto_nhdsWithin hcl
      rwa [hs.2.1] at this
    have h2 := h1 (h.out_image R)
    obtain ⟨O, hO, h3⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
    have h4 : (pt : ℂ → Sph) ⁻¹' O ∈ 𝓝 (0:ℂ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
    obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhds_iff.1 h4
    refine ⟨min (δ/2) (r₀/2), lt_min (half_pos hδ) (half_pos h0), (min_le_right _ _).trans_lt (half_lt_self h0), fun p hp => ?_⟩
    refine h3 ⟨?_, base_mono (min_le_right _ _) hp⟩
    obtain ⟨z, -, hz, rfl⟩ := base_small hp
    exact h5 (mem_ball_zero_iff.2 ((hz.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)))
  refine ⟨invC C θ E R, r₁, hr₁, fun r hr hrr => ?_⟩
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hE r hr (hrr.trans hr₁0)
  set F := invC C θ E R with hF
  have hinr : ∀ p ∈ EndChart.base r, E.f p ∈ C '' Out R := fun p hp => hin p (base_mono hrr.le hp)
  have hFs : ∀ p ∈ EndChart.base r, F.f p ∈ Out R ∧ C (F.f p) = E.f p := fun p hp => hspec _ (hinr p hp)
  have hcF : ContinuousOn F.f (EndChart.base r) := hInv.comp s2 hinr
  have hup : ∀ z ∈ halfDisk r, ∃ w ∈ H, F.f (pt z) = pt w ∧ F.coord z = w ∧ f w = E.coord z := fun z hz => by
    obtain ⟨h1, h2⟩ := hFs _ (half_base hz)
    obtain ⟨e, he, h3⟩ := s6 ⟨z, hz, rfl⟩
    have h4 : E.coord z = e := by show value (E.f (pt z)) = e; rw [← h3]; rfl
    rcases h1 with h1 | ⟨w, hw, h1, h1'⟩
    · rw [h1, h.inf, ← h3] at h2; exact absurd h2.symm (OnePoint.coe_ne_infty _)
    · rw [h1, h.eq w hw, ← h3] at h2
      have h5 : f w = e := OnePoint.coe_injective h2
      refine ⟨w, ?_, h1, by show value (F.f (pt z)) = w; rw [h1]; rfl, h5.trans h4.symm⟩
      by_contra hc
      have h6 : w.im = 0 := le_antisymm (not_lt.1 hc) hw
      have h7 : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h6]; simp)
      have h8 : ‖w‖ = |w.re| := by rw [h7, Complex.norm_real]; simp
      obtain ⟨s, hs⟩ : ∃ s : Side, R ≤ s.sign * w.re := by
        rcases le_total 0 w.re with h9 | h9
        · exact ⟨.right, by rw [h8, abs_of_nonneg h9] at h1'; show R ≤ (1:ℝ) * _; rwa [one_mul]⟩
        · exact ⟨.left, by rw [h8, abs_of_nonpos h9] at h1'; show R ≤ (-1:ℝ) * _; rwa [neg_one_mul]⟩
      obtain ⟨y, -, h9⟩ := hray s w.re hs
      have h10 : realPt y = pt e := by
        rw [h9]; show C (pt ((w.re:ℝ):ℂ)) = _; rw [← h7, h.eq w hw, h5]
      have h11 : (y:ℂ) = e := OnePoint.coe_injective h10
      have h12 : 0 < e.im := he
      rw [← h11] at h12; simp at h12
  -- the real points
  have hreal : ∀ v : ℝ, v ≠ 0 → |v| < r → ∀ s : Side, E.f (realPt v) ∈ s.physicalRay → ∃ x : ℝ, R ≤ s.sign * x ∧ F.f (realPt v) = realPt x := by
    intro v hv hvr s hs
    obtain ⟨h1, h2⟩ := hFs _ (real_base hr hvr)
    obtain ⟨y, hy, h3⟩ := hs
    rcases h1 with h1 | ⟨w, hw, h1, h1'⟩
    · rw [h1, h.inf, ← h3] at h2; exact absurd h2.symm (OnePoint.coe_ne_infty _)
    · have h5 : w.im = 0 := by
        by_contra hc
        have h6 : pt w ∈ half := ⟨w, lt_of_le_of_ne hw (Ne.symm hc), rfl⟩
        have h7 := h.up h6
        rw [← h1, h2, ← h3] at h7
        exact N7_3Fin.realPt_not_half _ h7
      have h7 : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h5]; simp)
      have h8 : ‖w‖ = |w.re| := by rw [h7, Complex.norm_real]; simp
      have h9 : F.f (realPt v) = realPt w.re := by rw [h1, h7]; simp [realPt]
      obtain ⟨s', hs'⟩ : ∃ s : Side, R ≤ s.sign * w.re := by
        rcases le_total 0 w.re with h9 | h9
        · exact ⟨.right, by rw [h8, abs_of_nonneg h9] at h1'; show R ≤ (1:ℝ) * _; rwa [one_mul]⟩
        · exact ⟨.left, by rw [h8, abs_of_nonpos h9] at h1'; show R ≤ (-1:ℝ) * _; rwa [neg_one_mul]⟩
      have h10 := hray s' w.re hs'
      rw [← h9, h2, ← h3] at h10
      have h11 := side_real h10 ⟨y, hy, rfl⟩
      exact ⟨w.re, h11 ▸ hs', h9⟩
  have hflat : ∀ s : Side, ∀ x : ℝ, R ≤ s.sign * x → Tendsto θ (𝓝[H] (x:ℂ)) (𝓝 0) := fun s x hx => by
    refine N59_1Fin.flat_of_tame h.plate (h.tame s) (lt_of_lt_of_le hRR hx) fun v hv => ?_
    obtain ⟨y, -, h1⟩ := hray' s v hv.le
    have h2 : C (pt (v:ℂ)) = pt (f v) := h.eq _ (by show 0 ≤ (v:ℂ).im; simp)
    have h3 : (y:ℂ) = f v := OnePoint.coe_injective (h1.trans h2)
    rw [← h3]; simp
  have hdo : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hFp : ∀ z ∈ halfDisk r, F.f (pt z) = pt (F.coord z) := fun z hz => by obtain ⟨w, -, h1, h2, -⟩ := hup z hz; rw [h1, h2]
  have hFm : MapsTo F.coord (halfDisk r) H := fun z hz => by obtain ⟨w, h0, -, h2, -⟩ := hup z hz; rw [h2]; exact h0
  have hFe : ∀ z ∈ halfDisk r, f (F.coord z) = E.coord z := fun z hz => by obtain ⟨w, -, -, h2, h3⟩ := hup z hz; rw [h2]; exact h3
  have hFc : ContinuousOn F.coord (halfDisk r) := fun z hz => by
    have h1 : ContinuousWithinAt (fun z => pt (F.coord z)) (halfDisk r) z :=
      ((hcF.comp OnePoint.continuous_coe.continuousOn fun w hw => half_base hw) z hz).congr (fun w hw => (hFp w hw).symm) (hFp z hz).symm
    exact OnePoint.isOpenEmbedding_coe.toIsEmbedding.isInducing.continuousWithinAt_iff.2 h1
  have hder : ∀ z ∈ halfDisk r, ∃ v, deriv f (F.coord z) ≠ 0 ∧ HasDerivAt F.coord v z ∧ deriv f (F.coord z) * v = deriv E.coord z := fun z hz => by
    have hw := hFm hz
    have h1 : HasStrictDerivAt f (deriv f (F.coord z)) (F.coord z) :=
      ((h.plate.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds hw)).hasStrictDerivAt)
    have h2 : deriv f (F.coord z) ≠ 0 := (h.plate.lift.2 _ hw).1
    have h3 : ∀ᶠ x in 𝓝 (F.coord z), h1.localInverse f _ _ h2 (f x) = x := h1.eventually_left_inverse h2
    have hcz : ContinuousAt F.coord z := (hFc z hz).continuousAt (hdo.mem_nhds hz)
    have h5 : HasDerivAt E.coord (deriv E.coord z) z := (s5.differentiableAt (hdo.mem_nhds hz)).hasDerivAt
    have h6 : HasDerivAt (h1.localInverse f _ _ h2) (deriv f (F.coord z))⁻¹ (E.coord z) := by
      rw [← hFe z hz]; exact (h1.to_localInverse h2).hasDerivAt
    have h7 : HasDerivAt F.coord ((deriv f (F.coord z))⁻¹ * deriv E.coord z) z := by
      refine (h6.comp z h5).congr_of_eventuallyEq ?_
      filter_upwards [hcz.eventually h3, hdo.mem_nhds hz] with x hx hxd
      show F.coord x = h1.localInverse f _ _ h2 (E.coord x)
      rw [← hFe x hxd, hx]
    exact ⟨_, h2, h7, by rw [mul_inv_cancel_left₀ h2]⟩
  have hFa : ∀ z, F.arg z = E.arg z - θ (F.coord z) := fun _ => rfl
  have hac : ContinuousOn F.arg (halfDisk r) := s7.1.sub (h.plate.lift.1.comp hFc hFm)
  have hbr : ∀ v ∈ Ioo (0:ℝ) r, |v| < r ∧ |(-v)| < r := fun v hv => by rw [abs_neg, abs_of_pos hv.1]; exact ⟨hv.2, hv.2⟩
  have hinjF : InjOn F.f (EndChart.base r) := fun p hp q hq e => s3 hp hq (by rw [← (hFs p hp).2, e, (hFs q hq).2])
  refine ⟨⟨hr, ?_, hcF, hinjF, ?_, fun z hz => ?_, ?_, ⟨hac, fun z hz => ?_⟩, fun v hv => ?_⟩, fun p hp => ⟨(hFs p hp).2, far_sub R (hFs p hp).1⟩, fun k g => ?_⟩
  · show InverseOn C (Out R) (E.f (pt 0)) = pole
    rw [s1]
    have h1 := hspec pole ⟨pole, Or.inl rfl, h.inf⟩
    exact hinj h1.1 (Or.inl rfl) (h1.2.trans h.inf.symm)
  · have h1 : Tendsto C (𝓝[closure half] pole) (𝓝[closure half] pole) := by
      have := (h.cont _ N17_2Chart.pole_mem).tendsto_nhdsWithin h.maps
      rwa [h.inf] at this
    filter_upwards [h1 s4, out_nhds R] with p h2 h3
    obtain ⟨b, hb, h4⟩ := h2
    exact ⟨b, hb, hinj (hFs b hb).1 h3 ((hFs b hb).2.trans h4)⟩
  · obtain ⟨v, -, h1, -⟩ := hder z hz
    exact h1.differentiableAt.differentiableWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    rw [hFp z hz]; exact ⟨_, hFm hz, rfl⟩
  · obtain ⟨v, h1, h2, h3⟩ := hder z hz
    have h4 := N68_3Fin.argOf_div (s7.2 z hz) (h.plate.lift.2 _ (hFm hz))
    rw [← hFa, ← h3, mul_div_cancel_left₀ _ h1] at h4
    rw [h2.deriv]; exact h4
  · obtain ⟨t1, t2, t3⟩ := s8 v hv
    obtain ⟨hv1, hv2⟩ := hbr v hv
    have e1 : Side.left.sign * v = -v := neg_one_mul v
    have e2 : -Side.left.sign * v = v := by show -(-1:ℝ) * v = v; ring
    rw [ite_eq_left rfl] at t1 t2 ⊢
    rw [e1] at t1 t3 ⊢
    rw [e2] at t2 ⊢
    obtain ⟨x, hx, hx'⟩ := hreal (-v) (neg_ne_zero.2 hv.1.ne') hv2 _ t1
    obtain ⟨y, hy, hy'⟩ := hreal v hv.1.ne' hv1 _ t2
    refine ⟨⟨x, lt_of_lt_of_le (hR'.trans hRR) hx, hx'.symm⟩, ⟨y, lt_of_lt_of_le (hR'.trans hRR) hy, hy'.symm⟩, ?_⟩
    have h1 : Tendsto F.coord (𝓝[halfDisk r] ((-v:ℝ):ℂ)) (𝓝[H] (x:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hFm hz⟩
      refine OnePoint.isOpenEmbedding_coe.toIsEmbedding.isInducing.tendsto_nhds_iff.2 ?_
      have h2 : Tendsto (fun z : ℂ => F.f (pt z)) (𝓝[halfDisk r] ((-v:ℝ):ℂ)) (𝓝 (F.f (realPt (-v)))) := by
        refine (hcF _ (real_base hr hv2)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => half_base hz⟩)
        exact OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hx'] at h2
      exact h2.congr' (eventually_mem_nhdsWithin.mono fun z hz => hFp z hz)
    have h3 := t3.sub ((hflat _ x hx).comp h1)
    rwa [sub_zero] at h3
  · have hsub := N62_6Fin.QC.cap_H r
    have hpt : points (hCap r) = halfDisk r := by rw [N62_6Fin.cap_pts']
    refine N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap r) (chi k) h.plate.hol h.plate.inj h.plate.up h.plate.lift.1 ?_ ?_ ?_ ?_ ?_ ?_ g
    · rw [hpt]; exact fun z hz => by obtain ⟨v, -, h1, -⟩ := hder z hz; exact h1.differentiableAt.differentiableWithinAt
    · rw [hpt]; intro a ha b hb e
      exact OnePoint.coe_injective (hinjF (half_base ha) (half_base hb) ((hFp a ha).trans ((congrArg pt e).trans (hFp b hb).symm)))
    · rw [hpt]; exact hFm
    · rw [hpt]; exact hac
    · rw [hpt]; exact fun z hz => hFe z hz
    · rw [hpt]; exact fun z hz => by show θ (F.coord z) + (E.arg z - θ (F.coord z)) = E.arg z; ring

end IGBlueprint.Lib.N69_3Fin
