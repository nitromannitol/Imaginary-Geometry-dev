import IGBlueprint.Lib.N72_6FinPts
import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N49_5FinPrR
import IGBlueprint.Lib.N66_1FinLaw

/-!
# Node 72.6: tools for the assembly of the second half

`meas_cell`: the field of a cell is a measurable function of the pair. `ctr_open`: the disc off the projected banks is open. `mix`: averages of product laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell}

theorem pts_disc : points dWin = D := Metric.isOpen_ball.interior_eq

theorem I_H : Complex.I ∈ H := show 0 < Complex.I.im by simp

theorem cell_cht (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) : N57_2Fin.Cht Complex.I d (localCoord d.f) :=
  N57_2Fin.cht_of I_H hf (h.2.2.1.2.2.2 C hC) (h.2.2.2.2.1.mono fun _ hz => mem_iUnion₂.2 ⟨C, hC, hz⟩)

theorem cone_pt {z : ℂ} (hz : z ≠ 0) : coneProjection (pt z) = pt (Complex.exp (coverTurn z)) := by
  rw [N72_3Fin.cone_eq]
  unfold coverDisk
  have h1 : pt z ≠ pt 0 := fun h => hz (OnePoint.coe_injective h)
  rw [ite_eq_right h1, Complex.arg_one, mul_zero]
  congr 1
  show Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * _ = _
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]; rfl

theorem ne0 {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun e => by
  have h1 : 0 < z.im := hz
  rw [e] at h1; exact lt_irrefl _ h1

/-- **The field of a cell is measurable.** -/
theorem meas_cell (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : d.grounded Z) : Measurable (cellField p d) := by
  have hc := cell_cht h hC hf
  have hn := N47_2FinLaw.conf_neginv
  set G := localCoord d.f
  have e0 : ∀ y ∈ H, exchange (pt y) = pt (-y⁻¹) := fun y hy => by
    rw [N17_2Raw.exchange_pt (ne0 hy)]; push_cast; rw [neg_one_mul]
  have e1 : ∀ y ∈ H, localCoord (d.f ∘ exchange) y = G (-y⁻¹) := fun y hy => by
    show value (d.f (exchange (pt y))) = _; rw [e0 y hy]; rfl
  have e3 : ∀ y ∈ H, localCoord exchange y = -y⁻¹ := fun y hy => by
    show value (exchange (pt y)) = _; rw [e0 y hy]; rfl
  have m1 : MapsTo (fun y : ℂ => G (-y⁻¹)) H H := fun y hy => hc.maps (hn.maps hy)
  have e2 : ∀ y ∈ H, (coneProjection ∘ d.f ∘ exchange) (pt y) = pt (Complex.exp (coverTurn (G (-y⁻¹)))) := fun y hy => by
    show coneProjection (d.f (exchange (pt y))) = _
    rw [e0 y hy, hc.eq _ (hn.maps hy), cone_pt (ne0 (m1 hy))]
  have e4 : ∀ y ∈ H, localCoord (coneProjection ∘ d.f ∘ exchange) y = Complex.exp (coverTurn (G (-y⁻¹))) := fun y hy => by
    show value ((coneProjection ∘ d.f ∘ exchange) (pt y)) = _; rw [e2 y hy]; rfl
  have d1 : DifferentiableOn ℂ (fun y : ℂ => G (-y⁻¹)) H := hc.diff.comp hn.hol hn.maps
  have d2 : DifferentiableOn ℂ (fun y : ℂ => coverTurn (G (-y⁻¹))) H := (differentiableOn_const _).div d1 fun y hy => ne0 (m1 hy)
  have c1 : ContinuousOn (localCoord (d.f ∘ exchange)) H := d1.continuousOn.congr e1
  have m2 : MapsTo (localCoord (d.f ∘ exchange)) H H := fun y hy => by rw [e1 y hy]; exact m1 hy
  have c2 : ContinuousOn (fun y => coverTurn (localCoord (d.f ∘ exchange) y)) H := d2.continuousOn.congr fun y hy => by simp only [e1 y hy]
  have c3 : ContinuousOn (fun y => (localCoord (d.f ∘ exchange) y).arg) H := fun y hy =>
    (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < _ from m2 hy)))).comp_continuousWithinAt (c1 y hy)
  have c4 : ContinuousOn (fun y : ℂ => y.arg) H := fun y hy => (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < y.im from hy)))).continuousWithinAt
  have c5 : ContinuousOn (fun y => d.arg (localCoord exchange y)) H :=
    hg.2.1.1.comp (hn.hol.continuousOn.congr e3) fun y hy => by rw [e3 y hy]; exact hn.maps hy
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := dWin) (V := hWin) (fun _ => localCoord (coneProjection ∘ d.f ∘ exchange))
    (fun _ y =>
      let z := localCoord (d.f ∘ exchange) y;
      let L := coverTurn z;
      -chi p.K*(d.arg (localCoord exchange y) + L.im + π/2 - 2*z.arg - 2*y.arg) + p.circular.strength p.K*L.im - p.b*L.re)
    (fun _ => d2.cexp.congr e4)
    (fun _ y hy z hz e => by
      have hi := h.2.2.2.2.1
      have a1 : ∀ v ∈ H, d.f (exchange (pt v)) ∈ C.U := fun v hv => by
        rw [(N38_1Fin.frontier_strip hf.1).2.2, e0 v hv]; exact ⟨_, ⟨_, hn.maps hv, rfl⟩, rfl⟩
      have a2 : coneProjection (d.f (exchange (pt y))) = coneProjection (d.f (exchange (pt z))) := by
        have b1 := e2 y hy; have b2 := e2 z hz
        rw [e4 y hy, e4 z hz] at e
        exact b1.trans ((congrArg _ e).trans b2.symm)
      have a3 : coverDisk Complex.I (d.f (exchange (pt y))) = coverDisk Complex.I (d.f (exchange (pt z))) := by
        rw [N72_3Fin.cone_ng, N72_3Fin.cone_ng] at a2
        exact N72_3Fin.ng.injective a2
      have a4 := hi (mem_iUnion₂.2 ⟨C, hC, a1 y hy⟩) (mem_iUnion₂.2 ⟨C, hC, a1 z hz⟩) a3
      rw [e0 y hy, e0 z hz, hc.eq _ (hn.maps hy), hc.eq _ (hn.maps hz)] at a4
      have a5 := hf.1.2 (subset_closure ⟨_, hn.maps hy, rfl⟩) (subset_closure ⟨_, hn.maps hz, rfl⟩)
        ((hc.eq _ (hn.maps hy)).trans (a4.trans (hc.eq _ (hn.maps hz)).symm))
      exact hn.inj hy hz (OnePoint.coe_injective a5))
    (fun _ y hy => by
      rw [e4 y hy]
      show _ ∈ points dWin
      rw [pts_disc]
      show _ ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
      · have hz := m1 hy
        have h2 : (coverTurn (G (-y⁻¹))).re = -((G (-y⁻¹)).im / Complex.normSq (G (-y⁻¹))) := by
          simp [coverTurn, Complex.div_re, neg_div]
        rw [h2]
        exact neg_neg_of_pos (div_pos hz (Complex.normSq_pos.2 (ne0 hz))))
    (fun _ _ => measurable_const)
    (fun _ => by
      refine ((continuousOn_const.mul ((((c5.add (Complex.continuous_im.comp_continuousOn c2)).add continuousOn_const).sub (continuousOn_const.mul c3)).sub
        (continuousOn_const.mul c4))).add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn c2))).sub
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn c2)))
    fun _ _ => measurable_const
  exact h1.comp (measurable_snd.prodMk (measurable_const (a := ())))

/-- The projected banks are closed. -/
theorem ctr_closed (h : shape p x Z) : IsClosed (ctr Z) := by
  have h1 : IsCompact Z.rim := (N9_8.isClosed_trace (Z .left)).isCompact.union (N9_8.isClosed_trace (Z .right)).isCompact
  have h2 : IsCompact (coverDisk Complex.I '' Z.rim) := h1.image_of_continuousOn (h.2.2.2.1.mono (N66_1Fin.rim_closed Z))
  have h3 : IsCompact (coneProjection '' Z.rim) := by
    have := h2.image N72_3Fin.ng.continuous
    rw [← image_comp] at this
    rwa [show (coneProjection : SphereMap) = N72_3Fin.ng ∘ coverDisk Complex.I from funext N72_3Fin.cone_ng]
  exact h3.isClosed.preimage OnePoint.continuous_coe

theorem ctr_open (h : shape p x Z) : IsOpen (D \ ctr Z) := Metric.isOpen_ball.sdiff (ctr_closed h)

/-- **A mixture of laws with the same product law.** -/
theorem mix {d : Chamber → RoundCell} (hm : ∀ C ∈ Z.disks, Measurable (cellField p (d C))) {ρ : Measure DiskPair} [IsProbabilityMeasure ρ]
    {N : DiskPair → Measure DiskPair} (hN : ∀ᵐ x ∂ρ, FieldLaw p Z d (N x)) {J : Measure DiskPair}
    (hJ : ∀ A, MeasurableSet A → ∫⁻ x, N x A ∂ρ = J A) : FieldLaw p Z d J := by
  have hc : ∀ {A : Set DiskPair} {c : ℝ≥0∞}, MeasurableSet A → (∀ᵐ x ∂ρ, N x A = c) → J A = c := fun hA h => by
    rw [← hJ _ hA, lintegral_congr_ae h]; simp
  have hl : ∀ C ∈ Z.disks, ∀ S, MeasurableSet S → ∀ᵐ x ∂ρ, N x (cellField p (d C) ⁻¹' S) = (((d C).b.innerWord p.K).field p.K) S := fun C hC S hS => by
    filter_upwards [hN] with x hx
    rw [← (hx.1 C hC).2, Measure.map_apply (hm C hC) hS]
  refine ⟨fun C hC => ⟨(hm C hC).aemeasurable, ?_⟩, ?_⟩
  · ext S hS
    rw [Measure.map_apply (hm C hC) hS]
    exact hc (hm C hC hS) (hl C hC S hS)
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hs
    have hp : ∀ C ∈ S, J (cellField p (d C.val) ⁻¹' sets C) = (((d C.val).b.innerWord p.K).field p.K) (sets C) := fun C hC =>
      hc (hm C.1 C.2 (hs C hC)) (hl C.1 C.2 _ (hs C hC))
    rw [Finset.prod_congr rfl hp]
    refine hc (Finset.measurableSet_biInter _ fun C hC => hm C.1 C.2 (hs C hC)) ?_
    have ha : ∀ᵐ x ∂ρ, ∀ C ∈ (S : Set Z.disks), N x (cellField p (d C.val) ⁻¹' sets C) = (((d C.val).b.innerWord p.K).field p.K) (sets C) :=
      (ae_ball_iff (S.finite_toSet).countable).2 fun C hC => hl C.1 C.2 _ (hs C hC)
    filter_upwards [hN, ha] with x hx hx2
    rw [(iIndepFun_iff_measure_inter_preimage_eq_mul.1 hx.2) S (sets := sets) hs]
    exact Finset.prod_congr rfl fun C hC => hx2 C hC

end IGBlueprint.Lib.N72_6Fin
