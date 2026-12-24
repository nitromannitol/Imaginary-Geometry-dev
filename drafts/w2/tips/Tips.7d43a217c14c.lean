import IGBlueprint.Lib.N77_2FinSec
import IGBlueprint.Lib.N77_2FinPrc
import IGBlueprint.Lib.N78_TipSingle
import IGBlueprint.Lib.N38_6FinOccB

/-!
# Node 81.1: single tips at a generic capacity, reduced to the later visits

`earlier_null`: for a generated ray and almost every time, the tip is not `0` and was not visited before.
`singleTips_ae`: if for almost every time the tip is not visited later, then for almost every `u` both
directed curves have single tips at all levels `u + r`, `r` rational.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N78_Tips
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib

/-- **Earlier visits are null**, for every generated ray. -/
theorem earlier_null {e : PlaneRay} (hg : e.generated) :
    ∀ᵐ s ∂(volume : Measure ℝ), e.η s ≠ 0 ∧ ∀ u < s, e.η u ≠ e.η s := by
  have h1 : ∀ r : ℚ, ∀ᵐ s ∂(volume : Measure ℝ), (r : ℝ) ≤ s → e.η s ∉ e.trace r := by
    intro r
    have h2 := N38_6Fin.occStep _ (N28_1Fin.inward_allGen hg (r : ℝ))
    have h3 : ∀ᵐ v ∂(volume : Measure ℝ), 0 ≤ v → e.η (r + v) ∉ e.trace r := by
      rw [ae_iff]
      refine measure_mono_null (fun v hv => ?_) h2
      simp only [mem_setOf_eq, Classical.not_imp, not_not] at hv ⊢
      refine ⟨hv.1, N28_1Fin.tip_circle_of_trace hg ?_⟩
      rw [Real.coe_toNNReal v hv.1]
      exact hv.2
    have h4 := (measurePreserving_add_right volume (-(r : ℝ))).quasiMeasurePreserving.ae h3
    filter_upwards [h4] with s hs hrs
    have h5 := hs (by linarith)
    rwa [show (r : ℝ) + (s + -(r : ℝ)) = s by ring] at h5
  filter_upwards [ae_all_iff.2 h1, Measure.ae_ne volume (0 : ℝ)] with s hs _
  constructor
  · intro h0
    obtain ⟨r, hr⟩ := exists_rat_lt s
    exact hs r hr.le (by rw [h0]; exact mem_insert _ _)
  · intro u hu he
    obtain ⟨r, hur, hrs⟩ := exists_rat_btwn hu
    refine hs r hrs.le ?_
    rw [← he]
    exact mem_insert_of_mem _ (mem_image_of_mem _ (show u ≤ (r : ℝ) from hur.le))

/-- A tip which is not visited later is single, for almost every capacity. -/
theorem singleTip_of_later {A : Curve} (hA : Lined A) : ∀ᵐ s ∂(volume : Measure ℝ),
    (∀ u, s < u → (coordinateRay' A).η u ≠ (coordinateRay' A).η s) → singleTip' A s := by
  obtain ⟨a, h1, h2⟩ := hA
  obtain ⟨e, c, he, -, -, hp⟩ := stub_of_lift h1 h2
  obtain ⟨hEg, hEt, hEp, -⟩ := he.chosen hp
  have hη : (coordinateRay' A).η = e.η := eta_unique hEg he.gen hEt he.top (hEp.trans hp.symm)
  filter_upwards [earlier_null he.gen] with s hs hl
  refine N78_TipSingle.singleTip_of_once he.gen he.top he.banks hp hs.1 fun u hu => ?_
  rcases lt_trichotomy u s with h | h | h
  · exact absurd hu (hs.2 u h)
  · exact h
  · exact absurd (by rw [hη]; exact hu) (hl u h)

/-- The event that the tip is visited once is jointly null measurable in the pair and the capacity. -/
theorem null_single_prod {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {ν : Measure (Ω × ℝ)} [IsFiniteMeasure ν]
    {f : Ω → Curve} (hf : Measurable f) (hν : ∀ᵐ z ∂ν, Lined (f z.1)) :
    NullMeasurableSet {z : Ω × ℝ | singleTip' (f z.1) z.2} ν := by
  choose G hG hGe using fun q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1} => exists_time_read q.2
  let R : Set ((Ω × ℝ) × (ℝ × ℝ)) := {p | p.2.1 ∈ unitInterval ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 ∧
    (∀ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, ((q : ℚ) : ℝ) < p.2.2 ↔ G q (f p.1.1) < p.1.2) ∧
      (f p.1.1).run p.2.1 = (f p.1.1).run p.2.2 ∧ p.2.1 ≠ p.2.2}
  have m1 : Measurable fun p : (Ω × ℝ) × (ℝ × ℝ) => p.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun p : (Ω × ℝ) × (ℝ × ℝ) => p.2.2 := measurable_snd.comp measurable_snd
  have mf : Measurable fun p : (Ω × ℝ) × (ℝ × ℝ) => f p.1.1 := hf.comp (measurable_fst.comp measurable_fst)
  have hR : MeasurableSet R := by
    have he : R = (fun p : (Ω × ℝ) × (ℝ × ℝ) => p.2.1) ⁻¹' unitInterval ∩
        ((fun p : (Ω × ℝ) × (ℝ × ℝ) => p.2.2) ⁻¹' Ioo (0 : ℝ) 1 ∩
        ((⋂ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1},
            {p : (Ω × ℝ) × (ℝ × ℝ) | ((q : ℚ) : ℝ) < p.2.2 ↔ G q (f p.1.1) < p.1.2}) ∩
          ({p : (Ω × ℝ) × (ℝ × ℝ) | (f p.1.1).run p.2.1 = (f p.1.1).run p.2.2} ∩
            {p : (Ω × ℝ) × (ℝ × ℝ) | p.2.1 = p.2.2}ᶜ))) := by
      ext p
      simp only [R, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, mem_compl_iff, ne_eq]
    rw [he]
    have mr : MeasurableSet {p : (Ω × ℝ) × (ℝ × ℝ) | (f p.1.1).run p.2.1 = (f p.1.1).run p.2.2} :=
      meas_runeq.preimage (mf.prodMk (m1.prodMk m2))
    refine (measurableSet_Icc.preimage m1).inter ((measurableSet_Ioo.preimage m2).inter ((MeasurableSet.iInter fun q => ?_).inter
      (mr.inter (measurableSet_eq_fun m1 m2).compl)))
    exact (measurableSet_lt measurable_const m2).iff
      (measurableSet_lt ((hG q).comp mf) (measurable_snd.comp measurable_fst))
  have hstd : N22_1Fin.StdAe ν := ⟨Ω × ℝ, inferInstance, inferInstance, id, id, measurable_id, measurable_id,
    ae_of_all _ fun _ => rfl⟩
  refine (N27_1Fin.proj_null hstd hR).compl.congr ?_
  filter_upwards [hν] with z hz
  obtain ⟨κ, hκ, hgen, hp, hc⟩ := hz.kap
  set A := f z.1 with hAz
  have hrun : A.run (κ z.2) = pt ((coordinateRay' A).η z.2) := by have := hκ.run z.2; rwa [hp] at this
  have hq (q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}) : G q A < z.2 ↔ ((q : ℚ) : ℝ) < κ z.2 := by
    have := hGe q _ κ hgen hκ z.2; rwa [hp] at this
  have hm := hκ.mem z.2
  have hsing : singleTip' A z.2 ↔ ∀ y ∈ unitInterval, A.run y = A.run (κ z.2) → y = κ z.2 := by
    change A.times (pt ((coordinateRay' A).η z.2)) = {capTime' (coordinateRay' A) A z.2} ↔ _
    rw [hc, ← hrun]
    constructor
    · intro h y hy he
      have : y ∈ A.times (A.run (κ z.2)) := ⟨hy, he⟩
      rw [h] at this; exact this
    · intro h
      exact Subset.antisymm (fun y hy => h y hy.1 hy.2) (singleton_subset_iff.2 ⟨⟨hm.1.le, hm.2.le⟩, rfl⟩)
  refine propext ((?_ : (¬ ∃ y, (z, y) ∈ R) ↔ _).trans hsing.symm)
  constructor
  · intro h y hy he
    by_contra hne
    exact h ⟨(y, κ z.2), hy, hm, fun q => (hq q).symm, he, hne⟩
  · rintro h ⟨⟨y, y'⟩, hy, hy', hqy, he, hne⟩
    have h1 : y' = κ z.2 := by
      rcases lt_trichotomy y' (κ z.2) with h2 | h2 | h2
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
        have h3 : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hy'.1.trans hq1, hq2.trans hm.2⟩
        exact absurd ((hqy ⟨q, h3⟩).2 ((hq ⟨q, h3⟩).2 hq2)) (not_lt.2 hq1.le)
      · exact h2
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
        have h3 : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.trans hq1, hq2.trans hy'.2⟩
        exact absurd ((hq ⟨q, h3⟩).1 ((hqy ⟨q, h3⟩).1 hq2)) (not_lt.2 hq1.le)
    have he : A.run y = A.run y' := he
    rw [h1] at he
    exact hne ((h y hy he).trans h1.symm)

/-- The order of two almost everywhere quantifiers, for a null measurable set. -/
theorem swap_null {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] {S : Set (X × Y)} (hS : NullMeasurableSet S (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ S) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, (x, y) ∈ S := by
  have hT := measurableSet_toMeasurable (μ.prod ν) S
  have e := hS.toMeasurable_ae_eq.mem_iff
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ toMeasurable (μ.prod ν) S := by
    filter_upwards [h, Measure.ae_ae_of_ae_prod e] with x hx hx'
    filter_upwards [hx, hx'] with y hy hy' using hy'.2 hy
  have h2 := (Measure.ae_ae_comm (p := fun x y => (x, y) ∈ toMeasurable (μ.prod ν) S) hT).1 h1
  have h3 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (μa := ν.prod μ) e
  filter_upwards [h2, Measure.ae_ae_of_ae_prod h3] with y hy hy'
  filter_upwards [hy, hy'] with x hx hx' using hx'.1 hx

theorem lined_fst {p : PairParameters} {P : Measure DirectedPair} (h : OrderedResampling' p P) :
    ∀ᵐ x ∂P, Lined x.1 := by
  obtain ⟨K, hK, hR⟩ := h.2.2.1
  have hL : ∀ᵐ A ∂P.map Prod.fst, Lined A := by
    filter_upwards [hR, hK.2.2.2.1] with A hA hM
    obtain ⟨B, hB⟩ := partner hA
    exact ⟨_, (cuts_of_ordered hB).1, hB.1⟩
  exact ae_of_ae_map measurable_fst.aemeasurable hL

/-- Almost every visit is not followed by another one. -/
def LaterFree (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, ∀ᵐ s ∂(volume : Measure ℝ), ∀ u, s < u → (coordinateRay' x.1).η u ≠ (coordinateRay' x.1).η s

theorem single_at {p : PairParameters} {P : Measure DirectedPair} (h : OrderedResampling' p P) (hl : LaterFree P) :
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂P, singleTip' x.1 s := by
  have := h.1
  have hL := lined_fst h
  have h1 : ∀ᵐ x ∂P, ∀ᵐ s ∂(volume : Measure ℝ), singleTip' x.1 s := by
    filter_upwards [hL, hl] with x hx hx'
    filter_upwards [singleTip_of_later hx, hx'] with s hs hs' using hs hs'
  have h2 (n : ℕ) : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc (-(n : ℝ)) n → ∀ᵐ x ∂P, singleTip' x.1 s := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    have hn : ∀ᵐ z ∂P.prod (volume.restrict (Icc (-(n : ℝ)) n)), Lined z.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae hL
    exact swap_null (S := {z : DirectedPair × ℝ | singleTip' z.1.1 z.2})
      (null_single_prod measurable_fst hn) (h1.mono fun x hx => ae_restrict_of_ae hx)
  filter_upwards [ae_all_iff.2 h2] with s hs
  obtain ⟨n, hn⟩ := exists_nat_ge |s|
  exact hs n (abs_le.1 hn)

/-- **Single tips at a generic level**, from the absence of later visits. -/
theorem singleTips_ae {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (h : OrderedResampling' p P)
    (hl : LaterFree P) (hl' : LaterFree (P.map directedReverse)) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ x ∂P, ∀ r : ℚ,
      singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r) := by
  have h1 := single_at h hl
  have h2 := single_at (resampling_rev hp h) hl'
  have h3 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂P, singleTip' x.1 s ∧ singleTip' (invertedReverse x.1) s := by
    filter_upwards [h1, h2] with s hs hs'
    exact hs.and (ae_of_ae_map meas_dir.aemeasurable hs')
  have h4 : ∀ r : ℚ, ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ x ∂P,
      singleTip' x.1 (u + r) ∧ singleTip' (invertedReverse x.1) (u + r) := fun r =>
    (measurePreserving_add_right volume (r : ℝ)).quasiMeasurePreserving.ae h3
  filter_upwards [ae_all_iff.2 h4] with u hu
  filter_upwards [ae_all_iff.2 hu] with x hx r
  exact hx r

/-- **The second curve is forced through the tip.** For almost every time, a lift of the second curve through a lift `z`
of the tip of the first has lifts of the first curve through `z` on both sides of it. -/
def XtwoForced (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, ∀ᵐ s ∂(volume : Measure ℝ), ∀ z ∈ range (relativeLift (heldLift' x.1) x.2).pos,
    Complex.exp z = (coordinateRay' x.1).η s →
      z ∈ range (heldLift' x.1).pos ∧ z - 2 * π * Complex.I ∈ range (heldLift' x.1).pos

/-- **Later visits of the first curve are forced.** For almost every time `s`, at every later visit of the tip the lift
of the first curve has lifts of the second curve through the same point on both sides of it. -/
def LaterXoneForced (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, ∃ c : ℝ ≃o ℝ, (∀ t, (coordinateRay' x.1).η t = Complex.exp ((heldLift' x.1).pos (c t))) ∧
    ∀ᵐ s ∂(volume : Measure ℝ), ∀ u, s < u → (coordinateRay' x.1).η u = (coordinateRay' x.1).η s →
      (heldLift' x.1).pos (c u) ∈ range (relativeLift (heldLift' x.1) x.2).pos ∧
        (heldLift' x.1).pos (c u) + 2 * π * Complex.I ∈ range (relativeLift (heldLift' x.1) x.2).pos

/-- The lifts of one point on a proper line are finitely many. -/
theorem bounded_lifts {f : ℝ → ℂ} (h : N29_1.ProperLine f) (z : ℂ) :
    BddAbove {k : ℤ | z - (k : ℂ) * (2 * π * Complex.I) ∈ range f} ∧
      BddBelow {k : ℤ | z - (k : ℂ) * (2 * π * Complex.I) ∈ range f} := by
  have hc : IsCompact {t | (f t).re = z.re} := by
    have hcl : IsClosed {t | (f t).re = z.re} :=
      isClosed_eq (Complex.continuous_re.comp h.cont) continuous_const
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h.lo.eventually (eventually_lt_atBot z.re))
    obtain ⟨b, hb⟩ := eventually_atTop.1 (h.hi.eventually (eventually_gt_atTop z.re))
    refine (isCompact_Icc (a := a) (b := b)).of_isClosed_subset hcl fun t ht => ⟨?_, ?_⟩
    · by_contra hn
      exact (ha t (not_le.1 hn).le).ne ht
    · by_contra hn
      exact (hb t (not_le.1 hn).le).ne' ht
  obtain ⟨M, hM⟩ := (hc.image (Complex.continuous_im.comp h.cont)).isBounded.subset_closedBall 0
  have key : ∀ k : ℤ, z - (k : ℂ) * (2 * π * Complex.I) ∈ range f → |(k : ℝ)| ≤ (M + |z.im|) / (2 * π) := by
    rintro k ⟨t, ht⟩
    have hre : (f t).re = z.re := by rw [ht]; simp
    have h1 := hM (mem_image_of_mem (Complex.im ∘ f) hre)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, Function.comp_apply, ht] at h1
    have h2 : (z - (k : ℂ) * (2 * π * Complex.I)).im = z.im - k * (2 * π) := by simp
    rw [h2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h3 : |(k : ℝ) * (2 * π)| ≤ M + |z.im| := by
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * (2 * π)) z.im
      rw [abs_sub_comm] at this
      linarith
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
  obtain ⟨N, hN⟩ := exists_int_gt ((M + |z.im|) / (2 * π))
  constructor
  · refine ⟨N, fun k hk => ?_⟩
    have : (k : ℝ) ≤ N := ((le_abs_self _).trans (key k hk)).trans hN.le
    exact_mod_cast this
  · refine ⟨-N, fun k hk => ?_⟩
    have : -(N : ℝ) ≤ k := by
      have := (neg_le_abs (k : ℝ)).trans (key k hk)
      linarith
    exact_mod_cast this

/-- **No later visit**, from the two forcing statements. -/
theorem laterFree_of_forced {p : PairParameters} {P : Measure DirectedPair} (h : OrderedResampling' p P)
    (h2 : XtwoForced P) (h1 : LaterXoneForced P) : LaterFree P := by
  obtain ⟨K, hK, hR⟩ := h.2.2.1
  have hL : ∀ᵐ A ∂P.map Prod.fst, (coordinateRay' A).generated ∧ Cuts (heldLift' A).pos := by
    filter_upwards [hR, hK.2.2.2.1] with A hA hM
    obtain ⟨B, hB⟩ := partner hA
    have hc := (cuts_of_ordered hB).1
    obtain ⟨-, -, hg, -⟩ := Lined.kap (A := A) ⟨_, hc, hB.1⟩
    exact ⟨hg, hc⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hL, h2, h1] with x hx hx2 hx1
  obtain ⟨c, hc, hx1⟩ := hx1
  set a := heldLift' x.1 with ha
  set η := (coordinateRay' x.1).η with hη
  filter_upwards [earlier_null hx.1, hx1, hx2] with s he h1s h2s u hsu hus
  set z := a.pos (c s) with hz
  let S : Set ℤ := {k | z - (k : ℂ) * (2 * π * Complex.I) ∈ range a.pos}
  have hexp (k : ℤ) : Complex.exp (z - (k : ℂ) * (2 * π * Complex.I)) = η s := by
    rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hc s]
  have hstep : ∀ k ∈ S, k ≠ 0 → k + 1 ∈ S ∧ k - 1 ∈ S := by
    rintro k ⟨t, ht⟩ hk
    obtain ⟨v, rfl⟩ := c.surjective t
    have hv : η v = η s := by rw [hc v, ht, hexp]
    have hvs : v ≠ s := by
      rintro rfl
      have : (k : ℂ) * (2 * π * Complex.I) = 0 := by
        have h3 : z = z - (k : ℂ) * (2 * π * Complex.I) := ht
        linear_combination h3
      rcases mul_eq_zero.1 this with h4 | h4
      · exact hk (by exact_mod_cast h4)
      · exact Complex.two_pi_I_ne_zero h4
    have hsv : s < v := lt_of_le_of_ne (not_lt.1 fun hlt => he.2 v hlt hv) hvs.symm
    obtain ⟨hb0, hb1⟩ := h1s v hsv hv
    rw [ht] at hb0 hb1
    constructor
    · have h3 := (h2s _ hb0 (hexp k)).2
      show z - ((k + 1 : ℤ) : ℂ) * (2 * π * Complex.I) ∈ range a.pos
      rwa [show z - ((k + 1 : ℤ) : ℂ) * (2 * π * Complex.I)
        = z - (k : ℂ) * (2 * π * Complex.I) - 2 * π * Complex.I by push_cast; ring]
    · have e1 : z - (k : ℂ) * (2 * π * Complex.I) + 2 * π * Complex.I
          = z - ((k - 1 : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
      rw [e1] at hb1
      exact (h2s _ hb1 (hexp (k - 1))).1
  -- a later visit is a lift other than the visit at `s`
  have hzu : Complex.exp (a.pos (c u)) = Complex.exp z := by rw [← hc u, ← hc s, hus]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hzu
  have hnS : -n ∈ S := ⟨c u, by rw [hn]; push_cast; ring⟩
  have hn0 : -n ≠ 0 := by
    intro h0
    have : n = 0 := by omega
    rw [this, Int.cast_zero, zero_mul, add_zero] at hn
    exact hsu.ne' (c.injective (hx.2.line.inj hn))
  have hbd : BddAbove S ∧ BddBelow S := bounded_lifts hx.2.line z
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · obtain ⟨m, ⟨hmS, hm0⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun k => k ∈ S ∧ k < 0)
      (hbd.2.imp fun b hb k hk => hb hk.1) ⟨_, hnS, hneg⟩
    have h3 := (hstep m hmS hm0.ne).2
    have := hmin (m - 1) ⟨h3, by omega⟩
    omega
  · obtain ⟨m, ⟨hmS, hm0⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => k ∈ S ∧ 0 < k)
      (hbd.1.imp fun b hb k hk => hb hk.1) ⟨_, hnS, hpos⟩
    have h3 := (hstep m hmS hm0.ne').1
    have := hmax (m + 1) ⟨h3, by omega⟩
    omega

/-- **Single tips at a generic level**, from the two forcing statements for the pair and the reversed pair. -/
theorem singleTips_of_forced {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (h : OrderedResampling' p P)
    (h2 : XtwoForced P) (h1 : LaterXoneForced P) (h2' : XtwoForced (P.map directedReverse))
    (h1' : LaterXoneForced (P.map directedReverse)) :
    ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ x ∂P, ∀ r : ℚ,
      singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r) :=
  singleTips_ae hp h (laterFree_of_forced h h2 h1) (laterFree_of_forced (resampling_rev hp h) h2' h1')

end IGBlueprint.Lib.N78_Tips

#print axioms IGBlueprint.Lib.N78_Tips.laterFree_of_forced
#print axioms IGBlueprint.Lib.N78_Tips.singleTips_of_forced
