import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.Lib.N24_1FinRead
import IGBlueprint.Lib.N24_1FinKer
import IGBlueprint.Lib.N29_1OpeningCalibratedMean
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_2Fin
import IGBlueprint.Lib.N21_2FinModA

/-!
# Node 24.1: the plane windows

At a valid unforced opening of a reciprocal word the calibration vanishes, the bank of the chart
pullback is read at the chordal height, and hence the anchored representative of the reduced
field is the disk local field. The disk graph then gives the plane graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib

variable {o : Opening} {p : Seed}

/-- A reciprocal word has the centered form used by the opening lemmas. -/
theorem reciprocal_form {a : CircleWord} {w v ρ : ℝ} (ha : a = CircleWord.reciprocal w v ρ)
    (hord : a.ordered) : ∃ U X : ℝ, X ∈ Icc 0 fullTurn ∧
      a = CircleWord.reciprocal (-U) (-(U + X)) ρ := by
  subst ha
  have h := hord.2 ⟨0, by simp [CircleWord.reciprocal]⟩
  have e : (CircleWord.reciprocal w v ρ).gap ⟨0, by simp [CircleWord.reciprocal]⟩ =
      v + 2 * π - w := by
    show v + CircleWord.offset _ _ - w = _
    have e1 : (CircleWord.reciprocal w v ρ).offset ⟨0, by simp [CircleWord.reciprocal]⟩ =
        2 * π * ((1 : ℤ) : ℝ) := rfl
    rw [e1, Int.cast_one, mul_one]
  rw [e] at h
  refine ⟨-w, w - v, ⟨by linarith [h.2], ?_⟩, ?_⟩
  · unfold fullTurn; linarith [h.1]
  · rw [neg_neg]; congr 1; ring

theorem calibration_zero (hp : p.good) (hv : o.valid) (hu : o.unforced) {U X : ℝ}
    (hX : X ∈ Icc 0 fullTurn) (ha : o.a = CircleWord.reciprocal (-U) (-(U + X)) p.ρ) :
    o.calibration p.q p.b p.C = 0 := by
  have hx : o.x ∈ o.interval := by
    obtain ⟨h1, h2, -⟩ := BankTest.bump_spec hv
    rw [h1]
    exact ⟨by linarith [h2.1], by linarith [h2.1]⟩
  obtain ⟨a, z, R, x⟩ := o
  change a = _ at ha
  subst ha
  have h := N29_1.opening_real_mean_eq hp U X hX z R x hv hu hx
  exact sub_eq_zero.2 h

theorem ae_Rd (hp : p.good) (hv : o.valid) (hu : o.unforced) {U X : ℝ}
    (hX : X ∈ Icc 0 fullTurn) (ha : o.a = CircleWord.reciprocal (-U) (-(U + X)) p.ρ)
    {J : Measure DiskPair} (hJ : J.map Prod.snd = gffLaw dWin (o.a.harmonic p.q p.C)) :
    ∀ᵐ x ∂J, restrictField punctured x.2 ∈ Rd o p 0 := by
  obtain ⟨a, z, R, x⟩ := o
  change a = _ at ha
  subst ha
  have hG := N25_2.gff_gffLaw N21_1Pair.diskWin_admissible
    (harm_locInt (CircleWord.reciprocal (-U) (-(U + X)) p.ρ) p.q p.C)
  have h := N28_3.ae_arbitrary_opening_disk_reads hp U X hX z R x hv hu hG
  change J.map Prod.snd = gffLaw dWin ((CircleWord.reciprocal (-U) (-(U + X)) p.ρ).harmonic p.q p.C)
    at hJ
  rw [← hJ] at h
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h] with y hy
  have hy' : Tendsto _ _ _ := hy
  show Tendsto _ _ _
  rw [Int.cast_zero, zero_mul, add_zero]
  exact hy'

theorem measurable_reduction (r : ℝ) : Measurable (diskReduction r) :=
  measurable_fst.prodMk ((N21_2Fin.measurable_reduce r).comp
    ((N2_3R.measurable_restrictField punctured_le).comp measurable_snd))

/-- **The plane graph from a surviving disk pair.** -/
theorem planeGraph_of_surv (hp : p.good) (hq : 0 < p.q) (hv : o.valid) (hu : o.unforced)
    {w v : ℝ} (ha : o.a = CircleWord.reciprocal w v p.ρ) {J : Measure DiskPair}
    (hS : Surv (geo_of_valid hv) p.q p.b p.C J) : o.planeGraph p (J.map (diskReduction p.r)) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hc := chartOK_of p hv ha
  obtain ⟨U, X, hX, ha'⟩ := reciprocal_form ha hv.1.1
  have h0 := calibration_zero hp hv hu hX ha'
  have hRd := ae_Rd hp hv hu hX ha' hS.snd
  set g := geo_of_valid hv with hg
  obtain ⟨A⟩ := exists_gset (ae_gd hq hv g hS)
  obtain ⟨c, hcm, hc'⟩ := exists_cutM A g
  have hred := measurable_reduction p.r
  have hanc : ∀ᵐ x ∂J, o.anchored p (diskReduction p.r x).2 = o.localField p.q p.b p.C x.2 := by
    filter_upwards [hRd] with x hx
    show o.anchored p (reduceField p.r _) = _
    rw [anchored_of_mem hc hr hx, localField_k0 hc h0]
    simp [N25_2Pin.shift_zero]
  refine ⟨h0, ?_, ?_⟩
  · have hB : MeasurableSet {y : Radial × ModField punctured p.r | y.1 ∈ A.G ∧
        ∃! k, reduceField p.r k = o.quotient p y.2 ∧ o.reads p.q k} := by
      have h1 : MeasurableSet {h : ModField punctured p.r |
          ∃! k, reduceField p.r k = o.quotient p h ∧ o.reads p.q k} := by
        show MeasurableSet (reduceField p.r ⁻¹' _)
        have e : reduceField p.r ⁻¹' {h : ModField punctured p.r |
            ∃! k, reduceField p.r k = o.quotient p h ∧ o.reads p.q k} = ⋃ j : ℤ, Rd o p j := by
          ext K
          simp only [mem_preimage, mem_setOf_eq, mem_iUnion]
          constructor
          · rintro ⟨k, hk, -⟩
            obtain ⟨j, hj, -⟩ := (anchor_iff hc hr K k).1 hk
            exact ⟨j, hj⟩
          · rintro ⟨j, hj⟩
            exact existsUnique_anchor hc hr hj
        rw [e]
        exact MeasurableSet.iUnion fun j => measurableSet_Rd hc j
      exact (measurable_fst A.meas).inter (measurable_snd h1)
    have h2 : ∀ᵐ y ∂J.map (diskReduction p.r), y.1 ∈ A.G ∧
        ∃! k, reduceField p.r k = o.quotient p y.2 ∧ o.reads p.q k := by
      refine (ae_map_iff hred.aemeasurable hB).2 ?_
      filter_upwards [A.ae, hRd] with x h1 h2
      exact ⟨h1, existsUnique_anchor hc hr h2⟩
    filter_upwards [h2] with y hy
    exact ⟨((A.good _ hy.1).reg.exit_spec g.z_big g.R_pos).2.2.1, hy.2⟩
  · have hcut : ∀ᵐ y ∂J.map (diskReduction p.r), c y.1 = o.cut y.1 := by
      have h2 : ∀ᵐ y ∂J.map (diskReduction p.r), y.1 ∈ A.G :=
        (ae_map_iff hred.aemeasurable (measurable_fst A.meas)).2 A.ae
      filter_upwards [h2] with y hy using hc' _ hy
    have e1 : (J.map (diskReduction p.r)).map (fun x => (o.cut x.1, o.anchored p x.2)) =
        J.map fun x => (o.cut x.1, o.localField p.q p.b p.C x.2) := by
      have h3 : (J.map (diskReduction p.r)).map (fun x => (o.cut x.1, o.anchored p x.2)) =
          (J.map (diskReduction p.r)).map (fun x => (c x.1, o.anchored p x.2)) :=
        Measure.map_congr (by filter_upwards [hcut] with y hy; rw [hy])
      have hm : Measurable fun x : Radial × ModField punctured p.r => (c x.1, o.anchored p x.2) :=
        (hcm.comp measurable_fst).prodMk ((measurable_anchored hc hr).comp measurable_snd)
      rw [h3, Measure.map_map hm hred]
      refine Measure.map_congr ?_
      filter_upwards [A.ae, hanc] with x h1 h2
      show (c x.1, o.anchored p (diskReduction p.r x).2) = _
      rw [hc' _ h1, h2]
    rw [e1]
    exact (graph_of_surv hq hv hS).2

/-- The entrance law has the listed properties. -/
theorem isEntrance_entrance (hp : p.good) (hq : 0 < p.q) : IsEntrance p (entrance p) :=
  Classical.epsilon_spec (p := IsEntrance p)
    (N21_2Fin.n21_2_of_kernels p hp ⟨_, diskKernels_diskK hq⟩).2

/-- **The plane half of node 24.1.** -/
theorem planeWindows (hp : p.good) (hq : 0 < p.q) : PlaneWindows p := by
  intro τ hτ
  obtain ⟨hcp, -, -, L, hL, hG⟩ := isEntrance_entrance hp hq
  have hG' := hG τ (by rw [hcp.1]; exact hτ)
  refine ⟨_, hG', ?_⟩
  have hB : MeasurableSet {z : N20_0.PlaneRecord | z.2.2 ∈ N20_0.reciprocalSet p.ρ} :=
    (measurable_snd.comp measurable_snd) (N20_0.measurableSet_reciprocalSet p.ρ)
  have h1 : ∀ᵐ z ∂(entrance p).map (fun x => x.1.record p.ρ (τ x.1)),
      z.2.2 ∈ N20_0.reciprocalSet p.ρ :=
    (ae_map_iff hG'.1 hB).2 (ae_of_all _ fun x => ⟨rfl, ⟨(_, p.ρ, 1), rfl, rfl⟩⟩)
  filter_upwards [h1] with z hz o ho hv hu
  rw [← ho]
  rw [← ho] at hz
  exact planeGraph_of_surv hp hq hv hu (N20_0.eq_reciprocal_of_mem hz)
    (surv_of_kernels hq _ hv.1 hL)

end IGBlueprint.Lib.N24_1Fin
