import IGBlueprint.Lib.N76_5Mark
import IGBlueprint.Lib.N76_5FarSuffix

/-! Lemma 76.5, far field, common part of the domination: the law of the code of the marked bead, conditioned on the event, is
dominated by one finite measure, uniformly in the scale, and that measure is absolutely continuous
with respect to the codes of the beads of an unconditioned sample. The code of a bead consists of
its field normalized to left length one, the difference of the two shore totals before it divided
by its left length, and the counts of the later beads rescaled by that length. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4Poisson

abbrev FarCode := (Fld quantumStrip × ℝ) × (Finset ℕ × ℕ → ℝ≥0∞)

/-- The field of a bead normalized to left length one. -/
def farNorm (γ : ℝ) (x : ℝ × Fld quantumStrip) : Fld quantumStrip :=
  x.2 + regular quantumStrip (fun _ => -(2 / γ) * Real.log (farSize γ x))

/-- The right total minus the left total before time `t`. -/
def farGap (γ : ℝ) (E : BeadSequence) (t : ℝ) : ℝ :=
  (totals γ E t).2.toReal - (totals γ E t).1.toReal

/-- The code of the bead `n`. -/
def farCode (γ W : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N] (E : BeadSequence)
    (n : ℕ) : FarCode :=
  ((farNorm γ (beadPoint E n), farGap γ E (E n).1 / farSize γ (beadPoint E n)),
    farCnt N γ W (beadPoint E n, beadMeasure E))

theorem regular_const_add (a b : ℝ) :
    regular quantumStrip (fun _ => a) + regular quantumStrip (fun _ => b)
      = regular quantumStrip (fun _ => a + b) := by
  refine DFunLike.ext _ _ fun φ => ?_
  change (regular quantumStrip fun _ => a) φ + (regular quantumStrip fun _ => b) φ
    = (regular quantumStrip fun _ => a + b) φ
  have e : ∀ c : ℝ, (regular quantumStrip fun _ => c) φ = c * ∫ z, φ z := fun c => by
    rw [Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _),
      integral_const_mul]
  rw [e, e, e, add_mul]

theorem measurable_farNorm (γ : ℝ) : Measurable (farNorm γ) := by
  have h : farNorm γ = fun x => (farScale γ 0 (farSize γ x) (0, x.2)).2 := rfl
  rw [h]
  exact ((measurable_farScale_joint γ 0).comp
    ((measurable_farSize γ).prodMk (measurable_const.prodMk measurable_snd))).snd

theorem measurable_farGap (γ : ℝ) :
    Measurable fun p : ℝ × BeadSequence => farGap γ p.2 p.1 :=
  (measurable_totals γ).snd.ennreal_toReal.sub (measurable_totals γ).fst.ennreal_toReal

set_option maxHeartbeats 1000000 in
attribute [local irreducible] farNorm farGap farSize farCnt beadPoint beadMeasure in
theorem measurable_farCode (γ W : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N] (n : ℕ) :
    Measurable fun E => farCode γ W N E n := by
  have hp : Measurable fun E : BeadSequence => beadPoint E n := measurable_beadPoint n
  have h1 : Measurable fun E : BeadSequence => farNorm γ (beadPoint E n) :=
    (measurable_farNorm γ).comp hp
  have hg : Measurable fun E : BeadSequence => farGap γ E (E n).1 :=
    (measurable_farGap γ).comp
      (show Measurable fun E : BeadSequence => ((E n).1, E) from
        (measurable_fst.comp (measurable_pi_apply n)).prodMk measurable_id)
  have h2 : Measurable fun E : BeadSequence =>
      farGap γ E (E n).1 / farSize γ (beadPoint E n) := hg.div ((measurable_farSize γ).comp hp)
  have h3 : Measurable fun E : BeadSequence => farCnt N γ W (beadPoint E n, beadMeasure E) :=
    (measurable_farCnt N γ W).comp (hp.prodMk measurable_beadMeasure)
  unfold farCode
  exact (h1.prodMk h2).prodMk h3

/-- The scaling of the disk law by the gap `d`. -/
theorem far_disk_gap {γ W : ℝ} (hγ : 0 < γ) (hdisk : DiskReadings γ W)
    {N : Measure (Fld quantumStrip)} (hN : diskHeightLaw γ W N) {d : ℝ} (hd : 0 < d)
    (G : Fld quantumStrip → ℝ → ℝ≥0∞)
    (hG : Measurable fun p : Fld quantumStrip × ℝ => G p.1 p.2)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    ∫⁻ f, S.indicator (fun _ => G (farNorm γ (0, f)) (d / farSize γ (0, f)))
        ((beadLen γ .left f).toReal / d, (beadLen γ .right f).toReal / d) ∂N
      = ENNReal.ofReal (d ^ (-(farAlpha γ W))) *
        ∫⁻ g, S.indicator (fun _ => G (farNorm γ (0, g)) (1 / farSize γ (0, g)))
          ((beadLen γ .left g).toReal, (beadLen γ .right g).toReal) ∂N := by
  set c : ℝ := -(2 / γ) * Real.log d with hc
  set F : Fld quantumStrip → ℝ≥0∞ := fun g =>
    S.indicator (fun _ => G (farNorm γ (0, g)) (1 / farSize γ (0, g)))
      ((beadLen γ .left g).toReal, (beadLen γ .right g).toReal) with hF
  have hFm : Measurable F := by
    have h0 : Measurable fun g : Fld quantumStrip => ((0 : ℝ), g) :=
      measurable_const.prodMk measurable_id
    have h1 : Measurable fun g : Fld quantumStrip =>
        G (farNorm γ (0, g)) (1 / farSize γ (0, g)) :=
      hG.comp (((measurable_farNorm γ).comp h0).prodMk
        (measurable_const.div ((measurable_farSize γ).comp h0)))
    have h2 : Measurable fun g : Fld quantumStrip =>
        ((beadLen γ .left g).toReal, (beadLen γ .right g).toReal) :=
      (measurable_beadLen γ .left).ennreal_toReal.prodMk
        (measurable_beadLen γ .right).ennreal_toReal
    have e : F = ((fun g : Fld quantumStrip =>
        ((beadLen γ .left g).toReal, (beadLen γ .right g).toReal)) ⁻¹' S).indicator
        fun g => G (farNorm γ (0, g)) (1 / farSize γ (0, g)) := by
      funext g
      simp only [hF, indicator, mem_preimage]
    rw [e]
    exact h1.indicator (h2 hS)
  have hT : Measurable fun f : Fld quantumStrip => f + regular quantumStrip (fun _ => c) :=
    Lib.N25_2.measurable_add_fld _
  have hexp : Real.exp ((γ / 2 - W / γ) * c) = d ^ (-(farAlpha γ W)) := by
    rw [Real.rpow_def_of_pos hd, hc]
    congr 1
    unfold farAlpha
    field_simp
  have h1 : ∫⁻ f, F (f + regular quantumStrip (fun _ => c)) ∂N
      = ENNReal.ofReal (d ^ (-(farAlpha γ W))) * ∫⁻ g, F g ∂N := by
    rw [← lintegral_map hFm hT, far_disk_scale hdisk hN, lintegral_smul_measure, hexp]
    rfl
  rw [← h1]
  refine lintegral_congr_ae ?_
  filter_upwards [(hdisk.2.2.2 N hN).2] with f hf
  have hshape : ShoreShape γ f := shoreShape_of_readings hf.2
  have he : Real.exp (γ * c / 2) = d⁻¹ := by
    have : γ * c / 2 = -Real.log d := by rw [hc]; field_simp
    rw [this, Real.exp_neg, Real.exp_log hd]
  have hlen : ∀ s, (beadLen γ s (f + regular quantumStrip (fun _ => c))).toReal
      = (beadLen γ s f).toReal / d := fun s => by
    rw [beadLen_add_const hshape, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, he, inv_mul_eq_div]
  have hj : 0 < (beadLen γ .left f).toReal := by
    obtain ⟨ν, hν, h0, htop⟩ := hshape .left
    have h2 := (hf.2.2.2.2.2 .left)
    exact ENNReal.toReal_pos h2.2.2.2.1.ne' h2.2.2.2.2.ne
  have hsize : farSize γ (0, f + regular quantumStrip (fun _ => c))
      = farSize γ (0, f) / d := hlen .left
  have hnorm : farNorm γ (0, f + regular quantumStrip (fun _ => c)) = farNorm γ (0, f) := by
    unfold farNorm
    rw [hsize, add_assoc, regular_const_add]
    congr 3
    funext _
    have hj' : farSize γ (0, f) ≠ 0 := hj.ne'
    rw [Real.log_div hj' hd.ne', hc]
    ring
  simp only [hF]
  rw [hlen .left, hlen .right, hnorm, hsize, one_div_div]

/-- The later beads, seen from the code. -/
def farTailMass (N : Measure (Fld quantumStrip)) [SigmaFinite N] (M : Measure BeadSequence)
    (H : Set FarCode) (g : Fld quantumStrip) (s : ℝ) : ℝ≥0∞ :=
  M {E' | ((g, s), farCounts N (beadMeasure E')) ∈ H}

theorem measurable_farTailMass (N : Measure (Fld quantumStrip)) [SigmaFinite N]
    (M : Measure BeadSequence) [SFinite M] {H : Set FarCode} (hH : MeasurableSet H) :
    Measurable fun p : Fld quantumStrip × ℝ => farTailMass N M H p.1 p.2 := by
  have h : Measurable fun q : (Fld quantumStrip × ℝ) × BeadSequence =>
      (q.1, farCounts N (beadMeasure q.2)) :=
    measurable_fst.prodMk
      (((measurable_farCounts N).comp measurable_beadMeasure).comp measurable_snd)
  exact measurable_measure_prodMk_left (ν := M) (h hH)

variable {γ W : ℝ} {M : Measure BeadSequence} {N : Measure (Fld quantumStrip)} [SigmaFinite N]

/-- The pieces of the later beads are finite for almost every sequence. -/
def FarPieces (N : Measure (Fld quantumStrip)) [SigmaFinite N] (M : Measure BeadSequence) : Prop :=
  ∀ᵐ E ∂M, ∀ k, beadMeasure E (farS N k) < ⊤

/-- The Palm formula of `far_palm`. -/
def FarPalm (γ W : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N]
    (P : Measure BeadSequence) : Prop :=
  ∀ A : Set (ℝ × Fld quantumStrip), MeasurableSet A →
    A ⊆ Ioi 0 ×ˢ {f | beadLen γ .left f ∈ Ioo 0 ⊤} →
    ∀ Φ : (ℝ × Fld quantumStrip) × (ℝ≥0∞ × ℝ≥0∞) × (Finset ℕ × ℕ → ℝ≥0∞) → ℝ≥0∞,
      Measurable Φ →
      ∫⁻ D, ∑' n, A.indicator (fun x => Φ (x, totals γ D x.1,
          farCounts N (farSuffix γ W x.1 (beadLen γ .left x.2).toReal (beadMeasure D))))
          (beadPoint D n) ∂P =
        ∫⁻ x in A, ∫⁻ D, ∫⁻ D', Φ (x, totals γ D x.1, farCounts N (beadMeasure D')) ∂P ∂P
          ∂(volume.restrict (Ioi 0)).prod N

/-- The compensation identity, for a function of the code and of the totals. -/
def FarComp (γ W : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N]
    (M : Measure BeadSequence) : Prop :=
  ∀ (A : Set (ℝ × Fld quantumStrip)), MeasurableSet A →
      A ⊆ Icc (1 : ℝ) 2 ×ˢ {f | 0 < (beadLen γ .left f).toReal} →
      ∀ (w : ℝ × ℝ → ℝ≥0∞), Measurable w → ∀ (H : Set FarCode), MeasurableSet H →
      ∫⁻ E, ∑' n, A.indicator (fun x => w ((totals γ E x.1).1.toReal, (totals γ E x.1).2.toReal)
          * H.indicator 1 ((farNorm γ x, farGap γ E x.1 / farSize γ x),
            farCounts N (farSuffix γ W x.1 (farSize γ x) (beadMeasure E)))) (beadPoint E n) ∂M
        = ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E,
            w ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
              ∫⁻ f, ((fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A).indicator
                (fun f => farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
                  f ∂N ∂M

/-- The event, bead by bead. -/
def FarEvent (γ W : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N]
    (M : Measure BeadSequence) : Prop :=
  let U := volume.restrict (Icc (1 : ℝ) 2)
  ∀ (r : ℝ) (H : Set FarCode), MeasurableSet H →
      let δ := Real.exp (-γ * r / 2)
      let A : Set (ℝ × Fld quantumStrip) := Icc (1 : ℝ) 2 ×ˢ beadWindow γ δ
      let S : ℕ → Set (BeadSequence × ℝ) := fun n =>
        {p | beadAt γ r p.1 p.2 n ∧ farCode γ W N p.1 n ∈ H}
      (∀ n, MeasurableSet (S n)) ∧
      ∑' n, (M.prod U) (S n) = ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E,
        markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
          ∫⁻ f, (beadWindow γ δ).indicator
            (fun f => farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
              f ∂N ∂M

/-- The box of the two left and right lengths of the reference bead. -/
def farBstar : Set (ℝ × ℝ) := Ioo (8 / 5) 5 ×ˢ Ioo (16 / 5) 9

/-- The two lengths of a field. -/
def farPair (γ : ℝ) (g : Fld quantumStrip) : ℝ × ℝ :=
  ((beadLen γ .left g).toReal, (beadLen γ .right g).toReal)

/-- The code made of a field and of the later beads of another sequence. -/
def farPsi (γ : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N]
    (u : Fld quantumStrip × BeadSequence) : FarCode :=
  ((farNorm γ (0, u.1), 1 / farSize γ (0, u.1)), farCounts N (beadMeasure u.2))

/-- The dominating measure. -/
def farL (γ : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N] (M : Measure BeadSequence) :
    Measure FarCode :=
  ((N.restrict (farPair γ ⁻¹' farBstar)).prod M).map (farPsi γ N)

/-- The mass of the marks next to the totals. -/
def farI (γ : ℝ) (M : Measure BeadSequence) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E,
    markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) ∂M

theorem measurableSet_farBstar : MeasurableSet farBstar := measurableSet_Ioo.prod measurableSet_Ioo

theorem measurable_farPair (γ : ℝ) : Measurable (farPair γ) :=
  (measurable_beadLen γ .left).ennreal_toReal.prodMk (measurable_beadLen γ .right).ennreal_toReal

theorem measurable_farPsi (γ : ℝ) (N : Measure (Fld quantumStrip)) [SigmaFinite N] :
    Measurable (farPsi γ N) := by
  have h0 : Measurable fun g : Fld quantumStrip => ((0 : ℝ), g) :=
    measurable_const.prodMk measurable_id
  exact ((((measurable_farNorm γ).comp h0).comp measurable_fst).prodMk
      (measurable_const.div (((measurable_farSize γ).comp h0).comp measurable_fst))).prodMk
      (((measurable_farCounts N).comp measurable_beadMeasure).comp measurable_snd)

theorem far_L_apply [SFinite M] (H : Set FarCode) (hH : MeasurableSet H) :
    farL γ N M H = ∫⁻ g, farBstar.indicator
      (fun _ => farTailMass N M H (farNorm γ (0, g)) (1 / farSize γ (0, g))) (farPair γ g) ∂N := by
  rw [farL, Measure.map_apply (measurable_farPsi γ N) hH,
    Measure.prod_apply (measurable_farPsi γ N hH),
    ← lintegral_indicator (measurable_farPair γ measurableSet_farBstar)]
  rfl

theorem far_cnt (hfinS : FarPieces N M) : ∀ᵐ E ∂M, ∀ n, farCnt N γ W (beadPoint E n, beadMeasure E)
    = farCounts N (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E)) := by
  unfold FarPieces at hfinS
  filter_upwards [hfinS] with E hE n
  exact farCnt_eq N (γ := γ) (W := W) (beadPoint E n) (beadMeasure E) hE

theorem far_gap_bounds (γ : ℝ) : ∀ (δ : ℝ) (E : BeadSequence) (t : ℝ),
    markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) ≠ 0 →
      δ < farGap γ E t ∧ farGap γ E t < 5 / 2 * δ := by
  intro δ E t h0'
  obtain ⟨ℓ, hℓ⟩ := nonempty_of_measure_ne_zero h0'
  have h1 := hℓ.1
  have h2 := hℓ.2
  unfold farGap
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem far_alpha_pos (hγ : 0 < γ) (hW : W < γ ^ 2 / 2) : 0 < farAlpha γ W := by
  unfold farAlpha
  rw [sub_pos, div_lt_one (by positivity)]
  linarith

end IGBlueprint.N765
