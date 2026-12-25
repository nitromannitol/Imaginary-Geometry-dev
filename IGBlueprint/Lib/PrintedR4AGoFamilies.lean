import IGBlueprint.Lib.PrintedR4AGoGlue
import IGBlueprint.Lib.PrintedR4AGoLines
import IGBlueprint.Lib.PrintedR4AGoReady
import IGBlueprint.Lib.PrintedR4AGoShift
import IGBlueprint.Lib.PrintedR4AGoSimple
import IGBlueprint.Lib.N29_12FinOne
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N43_1FinPce
import IGBlueprint.Lib.N43_1FinHalf

/-!
# Countable families for the covering of the singular line

Countably many travel discs, finite unions of discs and logarithms suffice, and for them the
boundary pieces hold for the field of the word and the plane fields are good for the singular field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H)
open InteractingSLE LQGMetric InteractingSLE.Dimension

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin

/-- A rational disc around a point of an open set, with three times the disc inside. -/
theorem exists_disk (p0 : ℂ) {G : Set ℂ} (hG : IsOpen G) {w : ℂ} (hw : w ∈ G) :
    ∃ (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) ∧ dist w (p0 + ratC q) < ρ ∧
      closedBall (p0 + ratC q) (3 * ρ) ⊆ G := by
  obtain ⟨R, hR, hRG⟩ := Metric.isOpen_iff.1 hG w hw
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show R / 8 < R / 4 by linarith)
  have hρ : (0 : ℝ) < ρ := lt_trans (by linarith) h1
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn
    (show (w - p0).re - ρ / 4 < (w - p0).re + ρ / 4 by linarith)
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn
    (show (w - p0).im - ρ / 4 < (w - p0).im + ρ / 4 by linarith)
  have hd : dist w (p0 + ratC (a, c)) < ρ := by
    rw [dist_eq_norm, ← sub_sub]
    refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
    have e1 : (w - p0 - ratC (a, c)).re = (w - p0).re - a := rfl
    have e2 : (w - p0 - ratC (a, c)).im = (w - p0).im - c := rfl
    have h3 : |(w - p0).re - a| < ρ / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h4 : |(w - p0).im - c| < ρ / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [e1, e2]
    linarith
  refine ⟨(a, c), ρ, hρ, hd, fun v hv => hRG ?_⟩
  have h3 := dist_triangle v (p0 + ratC (a, c)) w
  rw [dist_comm (p0 + ratC (a, c)) w] at h3
  rw [mem_closedBall] at hv
  rw [mem_ball]
  linarith

/-- Finitely many rational discs inside an open set cover a compact subset. -/
theorem exists_ratUnion {U0 K : Set ℂ} (hU : IsOpen U0) (hK : IsCompact K) (hKU : K ⊆ U0) :
    ∃ F : Finset ((ℚ × ℚ) × ℚ), (∀ i ∈ F, closedBall (ratC i.1) i.2 ⊆ U0) ∧
      K ⊆ ⋃ i ∈ F, ball (ratC i.1) i.2 := by
  have hc : K ⊆ ⋃ i ∈ {i : (ℚ × ℚ) × ℚ | closedBall (ratC i.1) i.2 ⊆ U0},
      ball (ratC i.1) (i.2 : ℝ) := fun w hw => by
    obtain ⟨q, ρ, hρ, hd, hs⟩ := exists_disk 0 hU (hKU hw)
    rw [zero_add] at hd hs
    have h1 : closedBall (ratC q) (ρ : ℝ) ⊆ U0 :=
      (closedBall_subset_closedBall (by linarith)).trans hs
    exact mem_biUnion (x := (q, ρ)) h1 (mem_ball.2 hd)
  obtain ⟨t, ht, htf, hcov⟩ := hK.elim_finite_subcover_image
    (fun _ _ => isOpen_ball) hc
  refine ⟨htf.toFinset, fun i hi => ht (htf.mem_toFinset.1 hi), fun w hw => ?_⟩
  obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hcov hw)
  exact mem_biUnion (htf.mem_toFinset.2 hi) hwi

/-- Countably many travel discs: all rational discs about the cone point whose triple lies in the
half plane off the cone point. -/
theorem exists_disks {p0 : ℂ} (hp0 : 0 < p0.im) :
    ∃ B : ℕ → TravelDisk,
      (∀ j, ∃ (q : ℚ × ℚ) (ρ : ℚ), B j = ⟨p0 + ratC q, ρ⟩ ∧ 0 < (ρ : ℝ) ∧
        closedBall (p0 + ratC q) (3 * ρ) ⊆ {w : ℂ | 0 < w.im ∧ w ≠ p0}) ∧
      ∀ (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) →
        closedBall (p0 + ratC q) (3 * ρ) ⊆ {w : ℂ | 0 < w.im ∧ w ≠ p0} →
        ∃ j, B j = ⟨p0 + ratC q, ρ⟩ := by
  set S : Set ((ℚ × ℚ) × ℚ) := {i | 0 < (i.2 : ℝ) ∧
    closedBall (p0 + ratC i.1) (3 * i.2) ⊆ {w : ℂ | 0 < w.im ∧ w ≠ p0}} with hS
  have hne : Nonempty S := by
    have hG : IsOpen {w : ℂ | 0 < w.im ∧ w ≠ p0} :=
      (isOpen_lt continuous_const continuous_im).inter isOpen_ne
    have hw : p0 + I ∈ {w : ℂ | 0 < w.im ∧ w ≠ p0} :=
      ⟨by rw [add_im, I_im]; linarith, fun e => I_ne_zero (add_eq_left.1 e)⟩
    obtain ⟨q, ρ, hρ, -, hs⟩ := exists_disk p0 hG hw
    exact ⟨⟨(q, ρ), hρ, hs⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat S
  refine ⟨fun j => ⟨p0 + ratC (e j).1.1, ((e j).1.2 : ℝ)⟩,
    fun j => ⟨(e j).1.1, (e j).1.2, rfl, (e j).2.1, (e j).2.2⟩, fun q ρ hρ hs => ?_⟩
  obtain ⟨j, hj⟩ := he ⟨(q, ρ), hρ, hs⟩
  exact ⟨j, by simp [hj]⟩

/-- Countably many logarithms: all determinations for all base points. -/
theorem exists_logs {z p0 : ℂ} {x : ℝ} (hz : 0 < z.im) (hp0 : p0 = z - x) (d : ℕ → ℂ)
    (hd : ∀ m, 0 < (d m).im) :
    ∃ u : ℕ → ℂ, (∀ i, 0 < (exp (u i) + z).im) ∧
      ∀ m, d m ≠ p0 → ∀ l, exp l = d m - p0 → ∃ i, u i = l := by
  classical
  set f : ℕ × ℤ → ℂ := fun a =>
    if d a.1 = p0 then I * (π / 2 : ℝ) else log (d a.1 - p0) + a.2 * (2 * π * I) with hf
  refine ⟨fun i => f (Denumerable.ofNat (ℕ × ℤ) i), fun i => ?_, fun m hm l hl => ?_⟩
  · set a := Denumerable.ofNat (ℕ × ℤ) i with ha
    simp only [hf]
    split_ifs with h
    · have e : exp (I * (π / 2 : ℝ)) = I := by
        rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
          Real.sin_pi_div_two]
        simp
      rw [e, add_im, I_im]
      linarith
    · have e : exp (log (d a.1 - p0) + a.2 * (2 * π * I)) = d a.1 - p0 := by
        rw [exp_add, exp_log (sub_ne_zero.2 h), exp_int_mul_two_pi_mul_I, mul_one]
      rw [e]
      have e2 : d a.1 - p0 + z = d a.1 + x := by rw [hp0]; ring
      rw [e2, add_im, ofReal_im, add_zero]
      exact hd _
  · have h0 : d m - p0 ≠ 0 := sub_ne_zero.2 hm
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hl.trans (exp_log h0).symm)
    refine ⟨Encodable.encode (m, n), ?_⟩
    show f (Denumerable.ofNat (ℕ × ℤ) (Encodable.encode (m, n))) = l
    rw [Denumerable.ofNat_encode, hn]
    exact if_neg hm

/-- Almost every field of the word has a continuous sampled line and the boundary pieces, the
launches being read in the field without the constant. -/
theorem ae_boundary {k x θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    (hr : (b.word k x θ).ready) (d : ℕ → ℂ) (hd : denseList hWin d) (B : ℕ → TravelDisk)
    (hBr : ∀ j, 0 < (B j).r) (hBo : ∀ j, closure (points (B j).outer) ⊆ points hWin) :
    ∀ᵐ g ∂(b.word k x θ).field k, Continuous (sampleStage (k, b.word k x θ, g)).η ∧
      ∀ j, ∀ r u v : ℝ≥0, r < u → u < v →
        (v : ℝ≥0∞) < (sampleStage (k, b.word k x θ, g)).life →
        (sampleStage (k, b.word k x θ, g)).η '' Icc r v ⊆ points (B j).inside →
        ∃ i, d i ∈ points (B j).inside ∧ ∃ s ∈ Ioo r u, ∃ e : Curve, e.Nontrivial ∧
          e.finish = pt ((sampleStage (k, b.word k x θ, g)).η s) ∧
          (e.join (((sampleStage (k, b.word k x θ, g)).segment v).after
              ((sampleStage (k, b.word k x θ, g)).segment s))).Prefix
            ((B j).launch k θ (d i) (shift g (-(θ * chi k)))) ∧
          (e.join (((sampleStage (k, b.word k x θ, g)).segment v).after
              ((sampleStage (k, b.word k x θ, g)).segment s))).trace ⊆
            pt '' points (B j).inside := by
  set b' := shiftSteps b x with hb'def
  have hb' : b'.valid := valid_shiftSteps hb x
  have hw : b'.word k 0 θ = b.word k x θ := word_shiftSteps b k x θ
  have m1 : Measurable fun u : HField => shift u (θ * chi k) := N25_2.measurable_add_fld _
  have m2 : Measurable fun u : HField => shift u (-(θ * chi k)) := N25_2.measurable_add_fld _
  have hlaw : b'.law = ((b.word k x θ).field k).map fun u => shift u (-(θ * chi k)) := by
    have e : (fun u : HField => shift u (-(θ * chi k))) ∘ (fun u => shift u (θ * chi k)) = id := by
      funext u
      have h1 := shift_neg_shift u (-(θ * chi k))
      rwa [neg_neg] at h1
    rw [← hw, ← N43_1Fin.boundary_law hk.1 hb' θ, Measure.map_map m2 m1, e, Measure.map_id]
  have h1 := boundary_pieces_ready k θ b' d hk hb' (hw ▸ hr) hd B hBr hBo
  rw [hlaw] at h1
  have h2 := ae_of_ae_map m2.aemeasurable h1
  have h3 := ae_simple_word (show ordinary k from ⟨hk.1, hk.2.le⟩) hr
  filter_upwards [h2, h3] with g hg hc
  refine ⟨hc.1, ?_⟩
  have e : boundarySample k θ b' (shift g (-(θ * chi k))) = sampleStage (k, b.word k x θ, g) := by
    unfold boundarySample
    rw [hw, shift_neg_shift]
  rw [e] at hg
  exact hg

/-- The plane fields of the lines are good for the singular field. -/
theorem ae_gh_moved {κ α β : ℝ} (hk : flowing κ) (hα : -chi κ < α) {b : Steps} (hb : b.valid)
    {z : ℂ} (hz : 0 < z.im) (hG : PlaneGraph (sd κ)) {F : WPField (sd κ).r → PlaneRay}
    (hF : PlaneVersion (sd κ) F) (φ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HField) (hh : Measurable h) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z))) :
    ∀ᵐ ω ∂P, Gh (p := Seed.flow κ α β) hk hG F φ 0 (moveField (around hWin z) z 0 (h ω)) := by
  set moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    with hmoved
  have hm := harmonic_mirrorMean hb α β hz
  have hp : (Seed.flow κ α β).good := flow_good hk hα
  have hfit : moved.fits (Seed.flow κ α β) := moved_fits hm hz _
  have hV : ∀ w ∈ points (around hWin z), w + z ∈ points hWin := fun w hw =>
    N25_1Fin.mem_around.1 hw
  have hmeas : Measurable (moveField (U := hWin) (around hWin z) z 0) :=
    N25_1.measurable_moveField z 0 hV
  have hmlaw : moved.law = (P.map h).map (moveField (around hWin z) z 0) := by
    have e : moved.law = gffLaw (around hWin z) (fun w => mirrorMean b α β z (w + z)) :=
      ite_eq_right (moved_data hm hz).2.2.2.1
    rw [e, hlaw.2, map_moved_gffLaw hm hz]
  have h1 := N29_12Fin.ae_gh (p := Seed.flow κ α β) N29_12Fin.frozen27_3 N29_12Fin.frozen27_5
    N28_2Proof.n28_2 hp hk hfit hG hF φ 0
  rw [hmlaw] at h1
  have h2 := ae_of_ae_map hmeas.aemeasurable h1
  exact ae_of_ae_map hh.aemeasurable h2

end IGBlueprint.PrintedIV.R4A
