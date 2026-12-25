import IGBlueprint.Lib.PrintedP16Statements
import IGBlueprint.Lib.PrintedP16CounterBanks
import IGBlueprint.Lib.CounterFrame
import IGBlueprint.Lib.PrintedP16Cutoff
import IGBlueprint.Lib.PrintedP16SameAtInfinity

/-!
# Theorem 1.6 in the whole plane from the named pieces

Hypotheses: `NamedMean` (times which may be infinite) and `CurveUnique`. Everything else comes from
the library, the components cut off by the path by `Cutoff.theoremA` and `Cutoff.theoremB`; the
change back to the field `h` is `frameBack` and `harmonicBack` below.

Uniqueness of the law of (curve, field) is in the class `ClassCoupling`. The same boundary
conditions far away are `counter_sameAtInfinity`, in the frame of the seed. Not contained: that a
capacity trace alone determines the driver and the coherent mark of that class. The proper domain
is in `PrintedP16RootProper.lean`. The singularity of the print is `singularityAdded`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

private theorem measurable_negRed' {r : ℝ} (hr : 0 < r) : Measurable (negRed r) := by
  have hneg : Measurable fun g : Fld ⊤ => -g :=
    LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => (LQGMetric.GFFInv.measurable_pair φ).neg
  exact (N21_2.measurable_reduce r).comp (hneg.comp (N21_2.measurable_rep hr))

private theorem negRed_negRed' {r : ℝ} (hr : 0 < r) (q : WPField r) :
    negRed r (negRed r q) = q := by
  set j : ℤ := -⌊(-q.rep) (unitTest ⊤) / r⌋ with hj
  have h1 : (negRed r q).rep = shift (-q.rep) (j * r) := by
    change (reduceField r (-q.rep)).rep = _
    rw [N21_2.rep_reduce hr]
    simp [N21_2.canon, hj]
  have h2 : -shift (-q.rep) (j * r) = shift q.rep ((-j : ℤ) * r) := by
    refine DFunLike.ext _ _ fun φ => ?_
    change -(shift (-q.rep) (j * r) φ) = shift q.rep ((-j : ℤ) * r) φ
    rw [N21_2.shift_apply, N21_2.shift_apply]
    change -(-(q.rep φ) + j * r * mass φ) = q.rep φ + ((-j : ℤ) : ℝ) * r * mass φ
    push_cast
    ring
  change reduceField r (-(negRed r q).rep) = q
  rw [h1, h2]
  exact ((Quot.sound ⟨-j, rfl⟩ :
    reduceField r q.rep = reduceField r (shift q.rep ((-j : ℤ) * r))).symm).trans
    (N21_2.reduce_rep hr q)

private theorem outsideUpTo_coe (e : PlaneRay) (s : ℝ) :
    outsideUpTo e (s : EReal) = e.outside s := by
  have h : {u : ℝ | (u : EReal) ≤ (s : EReal)} = Iic s := by
    ext u
    exact EReal.coe_le_coe_iff
  unfold outsideUpTo
  rw [h]
  rfl

/-- The change back to the field `h`. -/
theorem frameBack : FrameBack := fun _ hp z _ hJ hfst τ _ M₀ hM₀ hG =>
  counter_frame_back hp z hJ hfst τ (fun n e => e.prefixTo (stopAt τ n e))
    (fun e => meanUpTo _ e (τ e)) M₀ hM₀ hG

/-- The same change of frame for harmonicity. -/
theorem harmonicBack : HarmonicBack := harmonic_back

/-- The singularity of the print added to the field and to the mean. -/
theorem singularityAdded : SingularityAdded := fun α β z M A m _ hm h φ hφ =>
  singularity_added α β z M A m hm h φ hφ

/-- **The root.** Theorem 1.6 in the whole plane, from the pieces. -/
theorem counter_END_of
    (hNamed : ∀ p : Seed, p.good → NamedMean p) (hUnique : CurveUnique) (K α β : ℝ) (hK : 4 < K) (ha : α < chi K) (z : ℂ) :
    let p := Seed.counter K α β
    ∃ J : Measure (PlanePair p),
      CounterAt p z J ∧ CurveCounterAt p z J ∧ J.map Prod.snd = wpField p.r ∧
      J.map Prod.fst = p.rayLaw ∧ PlaneLaw p.q p.ρ p.μ p.rayLaw ∧
      (∀ τ, CurveStop p.rayLaw τ → CounterLaw p z J τ) ∧
      CounterSides K α β J ∧
      (∀ J', CurveCounterAt p z J' → J'.map (markless p) = J.map (markless p)) ∧
      (∀ Q, ClassCoupling p z Q → Q = J.map (curveField p)) ∧
      (α ≤ -3 * chi (dual K) / 2 → Recovers J Prod.snd (PlaneRay.path ∘ Prod.fst)) := by
  intro p
  obtain ⟨hp, J, h1, h2, h3, h4, -, h6⟩ := counter_plane K α β hK ha z
  have hr : 0 < p.r := IGBlueprint.Lib.N21_2.seed_r_pos hp
  have hg : AEMeasurable (frame p z) J := h1.2.1.comp_aemeasurable h1.1
  have hmap : J.map (frame p z) = (J.map (flip p)).map (seenFrom p z) :=
    (AEMeasurable.map_map_of_aemeasurable h1.2.1 h1.1).symm
  have hP : PlanePrescription p (J.map (frame p z)) := hmap ▸ h1.2.2
  have hfst : (J.map (frame p z)).map Prod.fst = p.rayLaw := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hg]
    exact h3
  have hbanks : ∀ᵐ e ∂p.rayLaw, ∀ t, e.hasBanks p t := counter_hasBanks K α β hK ha
  have hb : ∀ᵐ x ∂J, ∀ t, x.1.hasBanks p t :=
    ae_of_ae_map measurable_fst.aemeasurable (h3 ▸ hbanks)
  have hadm : ∀ᵐ x ∂J, x.1.admissible := ae_of_ae_map hg hP.2.2.1
  have hcurve : CurveCounterAt p z J := by
    refine ⟨h1.1, h1.2.1, hmap ▸ ⟨hP.1, hP.2.1, hP.2.2.1, fun τ hτ hstop => ?_⟩⟩
    rw [hfst] at hτ hstop
    exact plane_markov_curve p hp _ hP hfst hτ hstop
  have huniq : ∀ J', CurveCounterAt p z J' → J'.map (markless p) = J.map (markless p) := by
    intro J' hJ'
    have hF : Measurable (flip p) :=
      measurable_fst.prodMk ((measurable_negRed' hr).comp measurable_snd)
    have hFF : flip p ∘ flip p = id :=
      funext fun x => Prod.ext rfl (negRed_negRed' hr x.2)
    have hml := IGBlueprint.Lib.N21_3Fin.measurable_markless p
    have hcomm : markless p ∘ flip p = flip p ∘ markless p := rfl
    have hfl : (J.map (flip p)).map Prod.fst = p.rayLaw := by
      rw [Measure.map_map measurable_fst hF]
      exact h3
    have h := hUnique p hp z (J.map (flip p)) (J'.map (flip p)) h1.2 hfl hJ'.2
    have back : ∀ m : Measure (PlanePair p), AEMeasurable (flip p) m →
        m.map (markless p) = ((m.map (flip p)).map (markless p)).map (flip p) := by
      intro m hm
      have e1 : (m.map (flip p)).map (flip p) = m := by
        rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hm, hFF, Measure.map_id]
      conv_lhs => rw [← e1]
      rw [Measure.map_map hml hF, hcomm, ← Measure.map_map hF hml]
    rw [back J' hJ'.1, back J h1.1, h]
  refine ⟨J, h1, hcurve, h2, h3, h4, fun τ hτ => ?_, ?_, huniq, fun Q hQ => ?_, h6⟩
  · obtain ⟨M₀, hM₀, hG₀⟩ := hNamed p hp (J.map (frame p z)) hP hfst τ hτ
    obtain ⟨M, hM, hG⟩ := frameBack p hp z J h1 h3 τ hτ M₀ (hM₀.mono fun _ h => h.2) hG₀
    refine ⟨M, ?_, hG⟩
    have hbot : ∀ᵐ x ∂J, τ x.1 ≠ ⊥ :=
      ae_of_ae_map measurable_fst.aemeasurable (h3 ▸ hτ.2.1)
    filter_upwards [ae_of_ae_map hg hM₀, hM, hb, hbot] with x hx₀ hx hbx hbotx
    refine ⟨fun ht => (hx₀.1 ht).1, ?_, hx⟩
    have hu : Harmonic (outsideUpTo x.1 (τ x.1)) (meanUpTo p x.1 (τ x.1)) := by
      rcases eq_or_ne (τ x.1) ⊤ with ht | ht
      · rw [ht]
        exact (hx₀.1 ht).2
      · obtain ⟨s, hs⟩ : ∃ s : ℝ, τ x.1 = (s : EReal) :=
          ⟨(τ x.1).toReal, (EReal.coe_toReal ht hbotx).symm⟩
        have e2 : meanUpTo p x.1 (s : EReal) = x.1.mean p s := by
          funext w
          simp [meanUpTo]
        rw [hs, outsideUpTo_coe, e2]
        exact (hbx s).1
    exact harmonicBack z _ _ hu
  · filter_upwards [hadm, hb] with x hax hbx
    intro s e
    have hX : e.X s ∈ Icc 0 fullTurn := mark_mem e hax s
    obtain ⟨g1, g2⟩ := arc_data K α β (e.U s) (e.X s) hK hX
    refine ⟨hX, lifted_eq e p.ρ s, g1, g2, mean_exact p e s (hax.2 s).1,
      fun V F LF LD hV hF hL => ?_⟩
    obtain ⟨uP, hu, m, hS⟩ := Cutoff.theoremA e s V F (hax.2 _) hV hF
    obtain ⟨c, hc, hD⟩ := Cutoff.theoremB p e s V F LF LD uP m hp (hax.2 _) (hbx s) hV hF hL hS
    exact ⟨uP, hu, m, c, hS, hc, hD⟩
  · obtain ⟨J', hJ', rfl⟩ := hQ
    have hml := IGBlueprint.Lib.N21_3Fin.measurable_markless p
    have hc : Measurable (curveField p) := by
      have hη : Measurable (fun e : PlaneRay => e.η) := fun t ht =>
        ⟨(fun y => y.2.2.1) ⁻¹' t, (measurable_fst.comp (measurable_snd.comp measurable_snd)) ht,
          rfl⟩
      exact (hη.comp measurable_fst).prodMk measurable_snd
    have e : curveField p ∘ markless p = curveField p := rfl
    have h := congrArg (fun m => m.map (curveField p)) (huniq J' hJ')
    simp only [Measure.map_map hc hml, e] at h
    exact h

/-- **The same boundary conditions far away**, for any coupling of the kind in the root. Stated in
the frame of the seed: origin at `z`, field `-h`. No premise. -/
theorem counter_sameAtInfinity (K α β : ℝ) (hK : 4 < K) (ha : α < chi K) (z : ℂ) :
    let p := Seed.counter K α β
    ∀ J : Measure (PlanePair p), CounterAt p z J → J.map Prod.fst = p.rayLaw →
      ∀ τ, CurveStop p.rayLaw τ → SameAtInfinity p (J.map (frame p z)) τ := by
  intro p J h1 h3 τ hτ
  obtain ⟨hp, -⟩ := counter_plane K α β hK ha z
  have hg : AEMeasurable (frame p z) J := h1.2.1.comp_aemeasurable h1.1
  have hmap : J.map (frame p z) = (J.map (flip p)).map (seenFrom p z) :=
    (AEMeasurable.map_map_of_aemeasurable h1.2.1 h1.1).symm
  have hP : PlanePrescription p (J.map (frame p z)) := hmap ▸ h1.2.2
  have hfst : (J.map (frame p z)).map Prod.fst = p.rayLaw := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hg]
    exact h3
  exact sameAtInfinity p hp _ hP hfst τ hτ

end IGBlueprint.PrintedIV
