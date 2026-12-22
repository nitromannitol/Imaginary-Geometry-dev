import IGBlueprint.Lib.N22_1FinLift
import IGBlueprint.Lib.N22_1FinIdxB

/-!
# Node 22.1: the conditional mean for the lift read at a fixed time

At a stop `σ` the integer between the lift `lift k (min s σ)` of the ray and the given lift `M` of the
conditional mean is read from the record at `σ`. So there is a lift of the conditional mean which
represents the mean of the ray `lift k (min s σ)` (`relift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

theorem known_of_factor {Ω H Z : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace Z]
    {P : Measure Ω} {F : Ω → H} (hF : AEMeasurable F P) {G : H → Z} (hG : Measurable G)
    {X : Ω → Z} (hX : ∀ᵐ x ∂P, X x = G (F x)) {B : Set Z} (hB : MeasurableSet B) :
    Known P (readSigma P F) (X ⁻¹' B) := by
  refine ⟨{y | hF.mk F y ∈ G ⁻¹' B}, mem_readSigma.2 ⟨hF.measurable_mk (hG hB), G ⁻¹' B,
    hG hB, ?_⟩, ?_⟩
  · filter_upwards [hF.ae_eq_mk] with y hy
    show hF.mk F y ∈ _ ↔ _
    rw [hy]
  · filter_upwards [hF.ae_eq_mk, hX] with y hy hx
    show X y ∈ B ↔ G (hF.mk F y) ∈ B
    rw [← hy, hx]

theorem dco_turn' {p : Seed} (hp : p.good) : dco p * fullTurn = p.r := by
  have := Real.sqrt_pos.2 hp.1
  unfold dco fullTurn Seed.r lam InteractingSLE.sleLambda
  field_simp

/-- the centre value read from a ray and a time -/
def centerRead (p : Seed) (y : ℝ × PlaneRay) : ℝ :=
  p.C + dco p * (N20_0.planeContinuous y.2).U y.1 + uco p * (N20_0.planeContinuous y.2).X y.1 +
    p.b * y.1 - π * p.σ

theorem measurable_centerRead (p : Seed) : Measurable (centerRead p) := by
  have h := N20_0.measurable_planeEval (R := fun y : ℝ × PlaneRay => N20_0.planeContinuous y.2)
    (N20_0.measurable_planeContinuous.comp measurable_snd) (fun y => N20_0.planeContinuous_cont _)
    (s := Prod.fst) measurable_fst
  exact (((measurable_const.add (h.1.const_mul _)).add (h.2.1.const_mul _)).add
    (measurable_fst.const_mul _)).sub_const _

theorem centerRead_eq {p : Seed} (hp : p.good) {a : PlaneRay} (ha : a ∈ Good) (n : ℤ) (t : ℝ) :
    centerRead p (t, (a.addIndex n).absolute t) = centerValue a p t + n * p.r := by
  have h1 : N20_0.planeContinuous ((a.addIndex n).absolute t) = (a.addIndex n).absolute t := by
    have := good_absolute (N26_1Fin.good_addIndex ha n) t
    exact if_pos ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  unfold centerRead
  rw [h1, centerValue_eq]
  show p.C + dco p * (a.U (min t t) + n * fullTurn) + uco p * a.X (min t t) + _ - _ = _
  rw [min_self, ← dco_turn' hp]; ring

variable {p : Seed} {ν : Measure (PlanePair p)}

theorem ae_good_fst (hJ : PlanePrescription p ν) : ∀ᵐ a ∂ν.map Prod.fst, a ∈ Good :=
  (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 (hJ.2.2.1.mono fun _ hx =>
    have h := N21_3Fin.admissible_cont hx
    ⟨h.1.1, h.1.2, h.2⟩)

theorem represents_shift {e : PlaneRay} {s : ℝ} (hb : e.hasBanks p s) {M : PlaneField} {n b : ℤ}
    (h : Represents M (e.outside s) fun z => e.mean p s z + n * p.r) :
    Represents (shift M ((b - n : ℤ) * p.r)) (e.outside s) fun z => e.mean p s z + b * p.r := by
  intro φ hφ
  have hc : ∀ c : ℝ, Integrable fun z => (e.mean p s z + c) * φ z := fun c =>
    N26_1Fin.integrable_mul_test φ fun z hz =>
      (HarmonicAt.analyticAt (hb.1 z (hφ hz))).continuousAt.add continuousAt_const
  rw [N21_2Fin.shift_apply, h φ hφ]
  have h1 := hc (n * p.r)
  have h2 : ((b - n : ℤ) : ℝ) * p.r * mass φ = ∫ z, ((b - n : ℤ) : ℝ) * p.r * φ z :=
    (integral_const_mul _ _).symm
  have h3 : Integrable fun z => ((b - n : ℤ) : ℝ) * p.r * φ z :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
  rw [h2, ← integral_add h1 h3]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  push_cast; ring

/-- **The conditional mean for the lift read at the time `s`.** -/
theorem relift (hp : p.good) (hJ : PlanePrescription p ν) {σ : PlaneRay → ℝ} {M n}
    (h : StopData ν σ M n) (s : ℝ) {T : ℝ} (hT : ∀ᵐ x ∂ν, σ x.1 ≤ T) (k : ℤ) :
    ∃ M', StopData ν σ M' fun x => k - turn (x.1.U (min s (σ x.1))) := by
  have := hJ.1
  have hr := r_pos hp
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hne : Nonempty PlaneField := ⟨0⟩
  have hP := ae_good_fst hJ
  have hPp : IsProbabilityMeasure (ν.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  have hH := aem_hist hp hJ h.stop
  obtain ⟨ψ, hψ⟩ := exists_center p T
  obtain ⟨gM, hgM, hM⟩ := known_factor (F := hist σ) (M := M) fun B hB => known_read (h.green.2.1 B hB)
  obtain ⟨g, hg, hgL⟩ := read_lift hP h.stop.1 s k
  let j : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → ℤ := fun y =>
    round ((centerRead p (y.1, g (y.1, y.2.1)) - gM y ψ) / p.r)
  have hjm : Measurable j := by
    have h1 : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
        centerRead p (y.1, g (y.1, y.2.1)) := (measurable_centerRead p).comp
      (measurable_fst.prodMk (hg.comp (measurable_fst.prodMk measurable_snd.fst)))
    have h2 : j = fun y => ⌊(centerRead p (y.1, g (y.1, y.2.1)) - gM y ψ) / p.r + 1 / 2⌋ :=
      funext fun y => round_eq _
    rw [h2]
    exact (((h1.sub ((LQGMetric.measurable_distOn_apply ψ).comp hgM)).div_const _).add_const _).floor
  have hj : ∀ᵐ x ∂ν, k - turn (x.1.U (min s (σ x.1))) - n x = j (hist σ x) := by
    filter_upwards [hM, ae_of_ae_map measurable_fst.aemeasurable hgL, h.rep, hT, hJ.2.2.1,
      ae_of_ae_map measurable_fst.aemeasurable hP] with x h1 h2 h3 h4 h5 h6
    have h7 := hψ.mean x.1 h5 _ h4 (M x) (n x) h3.2
    have h8 := centerRead_eq hp h6 (k - turn (x.1.U (min s (σ x.1)))) (σ x.1)
    change (lift k (min s (σ x.1)) x.1).absolute (σ x.1) = _ at h2
    change centerRead p (σ x.1, (lift k (min s (σ x.1)) x.1).absolute (σ x.1)) = _ at h8
    show _ = round ((centerRead p (σ x.1, g (σ x.1, x.1.past (σ x.1))) - gM (hist σ x) ψ) / p.r)
    rw [← h1, ← h2, h8, h7]
    have h9 : (centerValue x.1 p (σ x.1) + ((k - turn (x.1.U (min s (σ x.1))) : ℤ) : ℝ) * p.r -
        (centerValue x.1 p (σ x.1) + n x * p.r)) / p.r = ((k - turn (x.1.U (min s (σ x.1))) - n x : ℤ) : ℝ) := by
      field_simp; push_cast; ring
    rw [h9, round_intCast]
  let G : (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) → PlaneField := fun y => shift (gM y) (j y * p.r)
  have hGm : Measurable G := by
    have h1 : Measurable fun y : ℤ × PlaneField => shift y.2 (y.1 * p.r) :=
      measurable_from_prod_countable_right fun i =>
        N25_2.measurable_add_fld (regular ⊤ fun _ => (i : ℝ) * p.r)
    exact h1.comp (hjm.prodMk hgM)
  have hMG : ∀ᵐ x ∂ν, shift (M x) ((k - turn (x.1.U (min s (σ x.1))) - n x : ℤ) * p.r) = G (hist σ x) := by
    filter_upwards [hM, hj] with x h1 h2
    show _ = shift (gM _) (j _ * p.r)
    rw [← h1, ← h2]
  refine ⟨fun x => shift (M x) ((k - turn (x.1.U (min s (σ x.1))) - n x : ℤ) * p.r), h.stop, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.rep] with x hx
    exact ⟨hx.1, represents_shift hx.1 hx.2⟩
  · exact (hGm.comp_aemeasurable hH).congr (hMG.mono fun _ hx => hx.symm)
  · exact fun B hB => known_of_factor hH hGm hMG hB
  · intro φ hφ
    refine (h.green.2.2 φ hφ).trans (Eventually.of_forall fun x => ?_)
    obtain ⟨i, hi⟩ := hφ
    show charGaussian (M x φ) _ = charGaussian (shift (M x) _ φ) _
    rw [N21_2Fin.shift_apply]
    set c : ℤ := k - turn (x.1.U (min s (σ x.1))) - n x
    unfold charGaussian
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(c * i), ?_⟩
    have h1 : (c : ℝ) * p.r * mass φ = 2 * π * (c * i : ℤ) := by
      rw [mul_assoc, hi]; push_cast; ring
    rw [h1]; push_cast; ring

end IGBlueprint.Lib.N22_1Fin
