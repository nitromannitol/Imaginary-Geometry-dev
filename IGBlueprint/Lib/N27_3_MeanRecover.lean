import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3RaySupport
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N21_1DiskBumpMean

/-!
The field of a cut can be read from its record and the boundary values of its
harmonic mean at one point of a flat.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.GFF (bumpTest bumpFun bumpMass bumpMass_pos coe_bumpTest
  integral_mul_bumpFun_of_harmonic)

/-- A pinned field differs from the field by a constant. -/
theorem pin_eq_shift {d : Background} (hd : d.valid) (hU : (points d.U).Nonempty)
    (g : Fld d.U) : ∃ c : ℝ, d.gauge.pin g = shift g c := by
  rcases hd with ⟨-, -, -, hg⟩ | ⟨-, -, hg⟩
  · exact ⟨0, by rw [hg, N25_2Pin.shift_zero]; rfl⟩
  · cases hgg : d.gauge with
    | absolute => rw [hgg] at hg; exact hg.elim
    | constants => exact ⟨_, rfl⟩
    | turns r =>
      rw [hgg] at hg
      rw [N25_2Pin.pin_turns hU hg]
      exact ⟨_, rfl⟩

/-- A harmonic field is read at a point by a small bump test. -/
def bumpRead {U : Window} (g : Fld U) (q : ℂ) (δ : ℝ) : ℝ :=
  if h : 0 < δ ∧ closedBall q δ ⊆ (U : Set ℂ) then
    g (bumpTest q h.1 h.2) / (δ ^ 2 * bumpMass) else 0

theorem measurable_bumpRead {U : Window} (q : ℂ) (δ : ℝ) :
    Measurable fun g : Fld U => bumpRead g q δ := by
  unfold bumpRead
  by_cases h : 0 < δ ∧ closedBall q δ ⊆ (U : Set ℂ)
  · simp only [dif_pos h]
    exact (LQGMetric.measurable_distOn_apply _).div_const _
  · simp only [dif_neg h]
    exact measurable_const

theorem bumpRead_eq {U : Window} {g : Fld U} {m : ℂ → ℝ} {A : Set ℂ} (hA : IsOpen A)
    (hAU : A ⊆ (U : Set ℂ)) (hm : Harmonic A m) (hr : Represents g A m) {q : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hB : closedBall q δ ⊆ A) : bumpRead g q δ = m q := by
  have hBU := hB.trans hAU
  have h0 : (δ ^ 2 * bumpMass : ℝ) ≠ 0 :=
    (mul_pos (pow_pos hδ 2) bumpMass_pos).ne'
  rw [bumpRead, dif_pos ⟨hδ, hBU⟩, div_eq_iff h0,
    ← integral_mul_bumpFun_of_harmonic hA hm hδ hB]
  have hs : tsupport (bumpTest (D := U) q hδ hBU : ℂ → ℝ) ⊆ A := by
    rw [coe_bumpTest]
    exact (InteractingSLE.GFF.tsupport_bumpFun_subset hδ).trans hB
  rw [hr _ hs]
  rfl

attribute [irreducible] bumpRead

/-- The index of a rational point within distance `1/(n+1)`. -/
def nearIndex (n : ℕ) (p : ℂ) : ℕ :=
  Nat.find (show ∃ i, dist (TopologicalSpace.denseSeq ℂ i) p < 1 / ((n : ℝ) + 1) by
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt p
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨i, by rwa [dist_comm]⟩)

theorem dist_nearIndex (n : ℕ) (p : ℂ) :
    dist (TopologicalSpace.denseSeq ℂ (nearIndex n p)) p < 1 / ((n : ℝ) + 1) := by
  unfold nearIndex
  exact Nat.find_spec (p := fun i => dist (TopologicalSpace.denseSeq ℂ i) p < 1 / ((n : ℝ) + 1)) _

theorem measurable_nearIndex (n : ℕ) : Measurable (nearIndex n) := by
  refine measurable_find _ fun i => ?_
  exact measurableSet_lt (measurable_const.dist measurable_id) measurable_const

/-- A bump read at one member of a dense sequence. -/
def discRead {U : Window} (g : Fld U) (i k : ℕ) : ℝ :=
  bumpRead g (TopologicalSpace.denseSeq ℂ i) (1 / ((k : ℝ) + 1))

theorem measurable_discRead {X : Type} [MeasurableSpace X] {U : Window} {g : X → Fld U}
    (hg : Measurable g) {e : X → ℕ} (he : Measurable e) (k : ℕ) :
    Measurable fun x => discRead (g x) (e x) k := by
  have h3 : ∀ i : ℕ, Measurable fun x => discRead (g x) i k := by
    intro i
    have h0 : Measurable fun f : Fld U => discRead f i k :=
      measurable_bumpRead (U := U) (TopologicalSpace.denseSeq ℂ i) (1 / ((k : ℝ) + 1))
    exact Measurable.comp (g := fun f : Fld U => discRead f i k) (f := g) h0 hg
  have h2 : Measurable fun q : ℕ × X => discRead (g q.2) q.1 k :=
    measurable_from_prod_countable_right (f := fun q : ℕ × X => discRead (g q.2) q.1 k) h3
  exact h2.comp (he.prodMk measurable_id)

attribute [irreducible] discRead

/-- The value of the harmonic representative of a field at a point. -/
def pointRead {U : Window} (g : Fld U) (p : ℂ) : ℝ :=
  limUnder atTop fun n => limUnder atTop fun k : ℕ => discRead g (nearIndex n p) k

theorem measurable_pointRead {X : Type} [MeasurableSpace X] {U : Window} {g : X → Fld U}
    {p : X → ℂ} (hg : Measurable g) (hp : Measurable p) :
    Measurable fun x => pointRead (g x) (p x) := by
  have h1 : ∀ n : ℕ, StronglyMeasurable fun x =>
      limUnder atTop fun k : ℕ => discRead (g x) (nearIndex n (p x)) k := fun n =>
    StronglyMeasurable.limUnder fun k =>
      (measurable_discRead hg ((measurable_nearIndex n).comp hp) k).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) h1).measurable

theorem pointRead_eq {U : Window} {g : Fld U} {m : ℂ → ℝ} {A : Set ℂ} (hA : IsOpen A)
    (hAU : A ⊆ (U : Set ℂ)) (hm : Harmonic A m) (hr : Represents g A m) {p : ℂ}
    (hp : p ∈ A) : pointRead g p = m p := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA p hp
  set q : ℕ → ℂ := fun n => TopologicalSpace.denseSeq ℂ (nearIndex n p) with hq
  have hqp : Tendsto q atTop (𝓝 p) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (dist_nearIndex n p).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hmp : Tendsto (fun n => m (q n)) atTop (𝓝 (m p)) :=
    ((hm p hp).1.continuousAt.tendsto).comp hqp
  have hin : ∀ᶠ n in atTop, limUnder atTop (fun k : ℕ => discRead g (nearIndex n p) k)
      = m (q n) := by
    filter_upwards [hqp.eventually (ball_mem_nhds p (half_pos hε))] with n hn
    refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (half_pos hε))] with k hk
    show discRead g (nearIndex n p) k = m (q n)
    unfold discRead
    refine bumpRead_eq (q := q n) hA hAU hm hr (by positivity) fun w hw => hball ?_
    rw [mem_closedBall] at hw
    rw [mem_ball]
    linarith [dist_triangle w (q n) p]
  exact (hmp.congr' (hin.mono fun n h => h.symm)).limUnder_eq

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem mean_recover_of (_hk : flowing k) (d : Background) (P : Measure Ω)
    [IsProbabilityMeasure P] (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U)
    (γ : Ω → Fin 2 → Ray) (hF : OrdinaryFamily d k P z θ h γ)
    (U' : Window) (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ)
    (hsub : ∀ᵐ x ∂P, (∀ i, N27_1.Q025.Items.Transfer.regular d.U (z i) (γ x i)) →
      (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
      R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) → R x ∈ TipReports z c U' a →
      MapsTo (fun w => K.m (R x, w)) H (points (Schedule.outside d.U z (γ x)
        (cuts d.U z c (γ x)))))
    (hmean : ∀ᵐ x ∂P, (∀ i, N27_1.Q025.Items.Transfer.regular d.U (z i) (γ x i)) →
      (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
      R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
      R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
      ∀ ρ' : Fin 2 → ℝ,
        (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
            (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
            (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
          ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
            (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
        ∀ m : ℂ → ℝ, Harmonic (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m →
          Represents (M x) (points (Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)))) m →
        ∀ i, ∀ t ∈ Ioo (-(ρ' i)) (ρ' i),
          Tendsto (fun w => m (K.m (R x, w)) - chi k * K.arg (R x, w)
              - (armGate k sw θ j).steps.mean w)
            (𝓝[H] ((spot sw i + t : ℝ) : ℂ)) (𝓝 0)) :
    ∃ N : Store d.U → Fld d.U, Measurable N ∧
      ∀ᵐ x ∂P, (∀ i, N27_1.Q025.Items.Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          M x = N (R x) := by
  set w : ℕ → ℂ := fun n => (spot sw 0 : ℂ) + Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    with hw
  have hwH : ∀ n, w n ∈ H := fun n => by
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : (w n).im = 1 / ((n : ℝ) + 1) := by
      simp only [hw, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    show (0 : ℝ) < (w n).im
    rw [h1]
    exact h0
  have hwt : Tendsto w atTop (𝓝[H] ((spot sw 0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hwH⟩
    have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (tendsto_const_nhds (x := (spot sw 0 : ℂ))).add
      ((tendsto_const_nhds (x := Complex.I)).mul h1)
    rw [Complex.ofReal_zero, mul_zero, add_zero] at h2
    exact h2
  set e : Store d.U → ℕ → ℝ := fun r n =>
    -(pointRead r.2 (K.m (r, w n)) - chi k * K.arg (r, w n)
      - (armGate k sw θ j).steps.mean (w n)) with he
  have he' : ∀ n, Measurable fun r => e r n := by
    intro n
    have hm : Measurable fun r : Store d.U => K.m (r, w n) :=
      K.measm.comp (measurable_id.prodMk measurable_const)
    have ha : Measurable fun r : Store d.U => K.arg (r, w n) :=
      K.measa.comp (measurable_id.prodMk measurable_const)
    exact (((measurable_pointRead measurable_snd hm).sub (measurable_const.mul ha)).sub
      measurable_const).neg
  refine ⟨fun r => shift r.2 (limUnder atTop (e r)), ?_, ?_⟩
  · have hl : Measurable fun r => limUnder atTop (e r) :=
      (StronglyMeasurable.limUnder fun n => (he' n).stronglyMeasurable).measurable
    exact N21_2.measurable_shift_eval.comp (hl.prodMk measurable_snd)
  have hsplit := hs.2.2.1
  have hharm := hsplit.2.2.2.1
  filter_upwards [hsub, hmean, hharm] with x hsx hmx hHx
  intro hreg hn hR hT hO ρ' hfl
  obtain ⟨mf, hmfh, hmfr⟩ := hHx
  set A := Schedule.outside d.U z (γ x) (cuts d.U z c (γ x)) with hA
  have hAU : A ≤ d.U := N25_1.outside_le d.U z (γ x) (cuts d.U z c (γ x))
  have hmaps := hsx hreg hn hR hT
  have hd : d.valid := hF.2.1.1
  have hUne : (points d.U).Nonempty := hF.2.1.2.1.nonempty
  obtain ⟨c0, hc0⟩ := pin_eq_shift hd hUne (M x)
  have hR2 : (R x).2 = shift (M x) c0 := by
    have h2 : (R x).2 = d.gauge.pin (M x) := by rw [hR]; rfl
    rw [h2, hc0]
  have hmp : Harmonic (points A) (fun p => mf p + c0) := fun p hp =>
    (hmfh p hp).add (InnerProductSpace.harmonicAt_const c0)
  have hrp : Represents (R x).2 (points A) (fun p => mf p + c0) := by
    intro φ hφ
    have hint : Integrable fun p => mf p * φ p := by
      have hcont : ContinuousOn mf (points A) := fun p hp =>
        (hmfh p hp).1.continuousAt.continuousWithinAt
      have h3 := (N25_2.regular_apply (W := A)
        (hcont.locallyIntegrableOn A.isOpen.measurableSet))
      have hc : Continuous fun p => mf p * φ p := by
        refine continuous_of_tsupport fun p hp => ?_
        have hpA : p ∈ points A := hφ (tsupport_mul_subset_right hp)
        exact ((hmfh p hpA).1.continuousAt).mul φ.contDiff.continuous.continuousAt
      exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hint2 : Integrable fun p => c0 * φ p :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c0
    rw [hR2, N25_2Pin.shift_apply, hmfr φ hφ]
    simp only [add_mul]
    rw [integral_add hint hint2, integral_const_mul]
    rfl
  have hlim : Tendsto (e (R x)) atTop (𝓝 (-c0)) := by
    have h0 : (0 : ℝ) ∈ Ioo (-(ρ' 0)) (ρ' 0) := by
      have := (hfl 0).1.1
      exact ⟨by linarith, this⟩
    have h4 := hmx hreg hn hR hT hO ρ' hfl mf hmfh hmfr 0 0 h0
    rw [add_zero] at h4
    have h5 := (h4.comp hwt).add_const c0
    rw [zero_add] at h5
    refine h5.neg.congr fun n => ?_
    have h6 := pointRead_eq (U := d.U) (g := (R x).2) (A.isOpen) (show points A ⊆ (d.U : Set ℂ)
      from hAU) hmp hrp (hmaps (hwH n))
    simp only [he, h6, Function.comp_apply]
    ring
  show M x = shift (R x).2 (limUnder atTop (e (R x)))
  rw [hlim.limUnder_eq, hR2, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]

end IGBlueprint.Lib.N27_3
