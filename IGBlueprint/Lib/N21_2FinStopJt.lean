import IGBlueprint.Lib.N21_2FinStop
import IGBlueprint.Lib.N21_2FinDisk
import IGBlueprint.Lib.N21_2FinChart

/-! # Node 21.2: the restart of the plane ray and the disk field

`stop_jt`: under the joint law of the entrance ray and the disk field at `s`, given the record at a
stop after `s`, the inward path and the recharted disk field have the law of the disk kernel at the
word of the stop. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

section Delay

variable {p : Seed} [hg : Fact p.good] {τ : PlaneRay → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ}
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

/-! ## The restart -/

theorem measurable_turnR_joint : Measurable fun x : ℝ × Radial => turnR x.1 x.2 := by
  refine Measurable.of_comap_le (show MeasurableSpace.comap _
    (MeasurableSpace.comap _ inferInstance) ≤ _ from ?_)
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  refine (Measurable.of_eval fun u => ?_).prodMk ((Measurable.of_eval fun i => Measurable.of_eval fun u =>
    ?_).prodMk (Measurable.prodMk ?_ ?_))
  · exact ((measurable_radW u).comp measurable_snd).add measurable_fst
  · by_cases hi : i = 0
    · subst hi
      exact ((measurable_radV 0 u).comp measurable_snd).add measurable_fst
    · have h : (fun x : ℝ × Radial => (turnR x.1 x.2).V i u) = fun x => x.2.V i u :=
        funext fun x => congrFun (turnR_Vi _ _ hi) u
      show Measurable fun x : ℝ × Radial => (turnR x.1 x.2).V i u
      rw [h]; exact (measurable_radV i u).comp measurable_snd
  · exact (show Measurable fun x : ℝ × Radial => x.2.life from measurable_radlife.comp measurable_snd)
  · have h : (fun x : ℝ × Radial => decide (Continuous (turnR x.1 x.2).W ∧
        ∀ i, Continuous ((turnR x.1 x.2).V i))) =
        fun x => decide (Continuous x.2.W ∧ ∀ i, Continuous (x.2.V i)) :=
      funext fun x => by rw [decide_eq_decide]; exact continuous_turnR_iff _ _
    show Measurable fun x : ℝ × Radial => decide (Continuous (turnR x.1 x.2).W ∧
        ∀ i, Continuous ((turnR x.1 x.2).V i))
    rw [h]
    exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (comap_measurable _)))).comp measurable_snd

theorem measurable_shift_joint {V : Window} [Fact (points V).Nonempty] :
    Measurable fun x : Fld V × ℝ => shift x.1 x.2 := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h : (fun x : Fld V × ℝ => shift x.1 x.2 φ) = fun x => x.1 φ + x.2 * mass φ :=
    funext fun x => shift_apply _ _ _
  rw [h]
  exact ((LQGMetric.measurable_distOn_iff.1 measurable_id φ).comp measurable_fst).add
    (measurable_snd.mul_const _)

instance : Fact (points dWin).Nonempty :=
  ⟨by rw [N21_1Pair.points_diskWin]; exact ⟨0, Metric.mem_ball_self one_pos⟩⟩

/-- The turn of the word at the end of a record. -/
def recTurn (y : RadRecord) : ℤ := wind (lastW y)

theorem measurable_recTurn : Measurable fun y : RadRecord => (recTurn y : ℝ) :=
  (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_wind.comp measurable_lastW)

/-- The whole number of turns, applied to a radial path and a disk field. -/
def turnPair (r₀ : ℝ) (x : RadRecord × DiskPair) : DiskPair :=
  (turnR (2 * π * recTurn x.1) x.2.1, shift x.2.2 (-(recTurn x.1 * r₀)))

theorem measurable_turnPair (r₀ : ℝ) : Measurable (turnPair r₀) := by
  have h : Measurable fun x : RadRecord × DiskPair => (recTurn x.1 : ℝ) :=
    measurable_recTurn.comp measurable_fst
  exact (measurable_turnR_joint.comp ((h.const_mul (2 * π)).prodMk measurable_snd.fst)).prodMk
    ((measurable_shift_joint (V := dWin)).comp (measurable_snd.snd.prodMk (h.mul_const r₀).neg))

theorem seed_r (p : Seed) : p.r = (p.ρ + 2) * π / Real.sqrt p.q := by
  unfold Seed.r lam InteractingSLE.sleLambda; ring

/-- The restart on one fiber. -/
theorem stop_fiber (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    {z : PlaneRecord} (hz : Legal p.ρ (word z)) (s : ℝ) {θ : Radial → ℝ≥0}
    (hθ : RecordStop (radial p.q (p.b/Real.sqrt p.q) (word z)) Radial.past θ) :
    GivenL (wordK K z) (fun x : DiskPair => recGlue p.ρ s (z, x.1.record (word z) (θ x.1)))
      (fun x => turnPair p.r (x.1.record (word z) (θ x.1),
        (x.1.rest (θ x.1), x.1.rechart p.a p.σ p.b (θ x.1) x.2))) (wordK K) := by
  obtain ⟨w, v, hx, hwz⟩ := hz
  have ho : (CircleWord.reciprocal w v p.ρ).ordered := recip_ordered hx
  obtain ⟨M, hM⟩ := exists_kernelData (ρ := p.ρ) hL hg.out.2 hx
  have hKz : wordK K z = L (CircleWord.reciprocal w v p.ρ) := by
    show K (word z) = _
    rw [hwz, hK _ ho]
  rw [hwz] at hθ ⊢
  rw [hKz]
  have := hM.prob
  have hgap : ∀ᵐ x ∂L (CircleWord.reciprocal w v p.ρ), ∀ t : ℝ≥0,
      x.1.V 0 t + 2 * π - x.1.W t ∈ Icc 0 (2 * π) := by
    have h := ae_gap (q := p.q) (μ := p.b/Real.sqrt p.q) hg.out.2 hx
    rw [← hM.fst] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun x hx => hx.2.2
  have hcut : ∀ r : Radial, ∀ t : ℝ≥0, r.atCut (CircleWord.reciprocal w v p.ρ) t =
      CircleWord.reciprocal (r.W t) (r.V 0 t) p.ρ := fun r t => N21_3.atCut_sw _ _ _ _ r t
  have h1 := hM.given θ hθ
  rw [seed_a p w v] at h1
  have h2 : GivenL (L (CircleWord.reciprocal w v p.ρ))
      (fun x : DiskPair => x.1.record (CircleWord.reciprocal w v p.ρ) (θ x.1))
      (fun x => (x.1.rest (θ x.1), x.1.rechart p.a p.σ p.b (θ x.1) x.2))
      (K.comap (fun y : RadRecord => y.2.2) measurable_snd.snd) := by
    refine givenL_of_given h1 (hgap.mono fun x hx => ?_)
    show L (x.1.atCut _ _) = K (x.1.atCut _ _)
    rw [hcut, hK _ (recip_ordered (hx _))]
  have h3 := h2.output (K' := (wordK K).comap (fun y : RadRecord => recGlue p.ρ s (z, y))
    ((measurable_recGlue p.ρ s).comp measurable_prodMk_left)) (measurable_turnPair p.r) (by
      refine hgap.mono fun x hx => ?_
      have ht : (x.1.V 0 (θ x.1) + 2 * π * (wind (x.1.W (θ x.1)) : ℝ)) + 2 * π -
          (x.1.W (θ x.1) + 2 * π * (wind (x.1.W (θ x.1)) : ℝ)) ∈ Icc 0 (2 * π) := by
        have h := hx (θ x.1)
        convert h using 1
        ring
      have hW := lastW_record x.1 (CircleWord.reciprocal w v p.ρ) (θ x.1)
      have hV := lastV_record x.1 (CircleWord.reciprocal w v p.ρ) (θ x.1)
      show (K (x.1.atCut _ _)).map _ = K (CircleWord.reciprocal
        (lastW (x.1.record (CircleWord.reciprocal w v p.ρ) (θ x.1)) + 2 * π *
          wind (lastW (x.1.record (CircleWord.reciprocal w v p.ρ) (θ x.1))))
        (lastV (x.1.record (CircleWord.reciprocal w v p.ρ) (θ x.1)) + 2 * π *
          wind (lastW (x.1.record (CircleWord.reciprocal w v p.ρ) (θ x.1)))) p.ρ)
      rw [hcut, hW, hV, hK _ (recip_ordered (hx _)), hK _ (recip_ordered ht),
        kernel_turn hL hg.out.1 hg.out.2 (hx (θ x.1)), ← seed_r]
      unfold turnPair recTurn
      simp only [hW])
  exact h3.coarsen ((measurable_recGlue p.ρ s).comp measurable_prodMk_left)
    (Eventually.of_forall fun x => rfl)

/-- The record of the inward path at the delay. -/
def baseR (g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ) (s : ℝ) (x : PlaneRecord × DiskPair) :
    RadRecord := x.2.1.record (word x.1) (delay g s (x.1, x.2.1))

/-- The rest of the inward path and the recharted field at the delay. -/
def baseG (p : Seed) (g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ) (s : ℝ) (x : PlaneRecord × DiskPair) :
    DiskPair := (x.2.1.rest (delay g s (x.1, x.2.1)),
      x.2.1.rechart p.a p.σ p.b (delay g s (x.1, x.2.1)) x.2.2)

def baseRC (g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ) (s : ℝ) (x : PlaneRecord × DiskPair) :
    RadRecord := (delay g s (x.1, x.2.1), (radC x.2.1).past (delay g s (x.1, x.2.1)), word x.1)

def baseGC (p : Seed) (g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ) (s : ℝ) (x : PlaneRecord × DiskPair) :
    DiskPair := ((radC x.2.1).rest (delay g s (x.1, x.2.1)),
      (radC x.2.1).rechart p.a p.σ p.b (delay g s (x.1, x.2.1)) x.2.2)

omit hg in
theorem baseGC_eq {s : ℝ} {x : PlaneRecord × DiskPair} (h : x.2.1 ∈ N21_3.Cset) :
    baseGC p g s x = baseG p g s x := by unfold baseGC baseG; rw [radC_of_mem h]

/-- `recGlue` does not read the word of the inner record. -/
theorem recGlue_word (ρ s : ℝ) (z : PlaneRecord) (u : ℝ≥0) (y : RadPast) (a a' : CircleWord) :
    recGlue ρ s (z, (u, y, a)) = recGlue ρ s (z, (u, y, a')) := rfl

theorem turnPair_word (r₀ : ℝ) (u : ℝ≥0) (y : RadPast) (a a' : CircleWord) (x : DiskPair) :
    turnPair r₀ ((u, y, a), x) = turnPair r₀ ((u, y, a'), x) := rfl

omit hg in
theorem recGlue_baseRC {s : ℝ} {x : PlaneRecord × DiskPair} (h : x.2.1 ∈ N21_3.Cset) :
    recGlue p.ρ s (x.1, baseRC g s x) = recGlue p.ρ s (x.1, baseR g s x) := by
  unfold baseRC baseR Radial.record
  rw [radC_of_mem h]
  exact recGlue_word _ _ _ _ _ _ _

omit hg in
theorem turnPair_baseRC {s : ℝ} {x : PlaneRecord × DiskPair} (h : x.2.1 ∈ N21_3.Cset) :
    turnPair p.r (baseRC g s x, baseGC p g s x) = turnPair p.r (baseR g s x, baseG p g s x) := by
  rw [baseGC_eq h]
  unfold baseRC baseR Radial.record
  rw [radC_of_mem h]
  exact turnPair_word _ _ _ _ _ _

omit hg in
theorem measurable_baseRC (hgm : Measurable g) (s : ℝ) :
    Measurable (baseRC g s) ∧ Measurable (baseGC p g s) := by
  have hd : Measurable fun x : PlaneRecord × DiskPair => delay g s (x.1, x.2.1) :=
    (measurable_delay hgm s).comp (measurable_fst.prodMk measurable_snd.fst)
  have hdr : Measurable fun x : PlaneRecord × DiskPair => (delay g s (x.1, x.2.1), x.2.1) :=
    hd.prodMk measurable_snd.fst
  have h1 : Measurable fun x : PlaneRecord × DiskPair => (radC x.2.1).past (delay g s (x.1, x.2.1)) :=
    measurable_radC_past.comp (g := fun y : ℝ≥0 × Radial => (radC y.2).past y.1) hdr
  have h2 : Measurable fun x : PlaneRecord × DiskPair => (radC x.2.1).rest (delay g s (x.1, x.2.1)) :=
    measurable_radC_rest.comp (g := fun y : ℝ≥0 × Radial => (radC y.2).rest y.1) hdr
  have h3 : Measurable fun x : PlaneRecord × DiskPair =>
      (radC x.2.1).rechart p.a p.σ p.b (delay g s (x.1, x.2.1)) x.2.2 :=
    (measurable_rechart p.a p.σ p.b).comp
      (g := fun y : DiskField × (ℝ≥0 × Radial) => (radC y.2.2).rechart p.a p.σ p.b y.2.1 y.1)
      (f := fun x : PlaneRecord × DiskPair => (x.2.2, (delay g s (x.1, x.2.1), x.2.1)))
      (measurable_snd.snd.prodMk hdr)
  have h4 : Measurable fun x : PlaneRecord × DiskPair => word x.1 := measurable_word.comp measurable_fst
  exact ⟨hd.prodMk (h1.prodMk h4), h2.prodMk h3⟩

omit [IsMarkovKernel K] in
theorem ae_base_Cset (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (s : ℝ) : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ s), ∀ᵐ x ∂wordK K z, x.1 ∈ N21_3.Cset := by
  filter_upwards [ae_legal hg.out s] with z hz
  obtain ⟨w, v, hx, hwz⟩ := hz
  have h := ae_gap (q := p.q) (μ := p.b/Real.sqrt p.q) hg.out.2 hx
  rw [← hwz, ← fst_kernel K hL hK (Legal.ordered ⟨w, v, hx, hwz⟩)] at h
  exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun x hx => hx.1

/-- The restart for the record, the inward path and the disk field at `s`. -/
theorem stop_base (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) {s : ℝ} (hs : ∀ᵐ e ∂p.rayLaw, s ≤ τ e)
    (hgm : Measurable g) (hgτ : ∀ᵐ e ∂p.rayLaw, τ e = g (e.U, e.X, e.η)) :
    GivenL (baseLaw K p s) (fun x => recGlue p.ρ s (x.1, baseR g s x))
      (fun x => turnPair p.r (baseR g s x, baseG p g s x)) (wordK K) := by
  obtain ⟨hR, hG⟩ := measurable_baseRC (p := p) hgm s
  have hC := ae_base_Cset K hL hK s
  have hmain : GivenL (baseLaw K p s) (fun x => recGlue p.ρ s (x.1, baseRC g s x))
      (fun x => turnPair p.r (baseRC g s x, baseGC p g s x)) (wordK K) := by
    refine givenL_of_fibers ((measurable_recGlue p.ρ s).comp (measurable_fst.prodMk hR))
      ((measurable_turnPair p.r).comp (hR.prodMk hG)) ?_
    filter_upwards [ae_legal hg.out s, ae_recordStop_delay K hL hK hτ hs hgm hgτ, hC] with z hz hθ hCz
    exact (stop_fiber K hL hK hz s hθ).congr
      (hCz.mono fun x hx => (recGlue_baseRC (p := p) (g := g) (s := s) (x := (z, x)) hx).symm)
      (hCz.mono fun x hx => (turnPair_baseRC (p := p) (g := g) (s := s) (x := (z, x)) hx).symm)
  have hC' : ∀ᵐ x ∂baseLaw K p s, x.2.1 ∈ N21_3.Cset :=
    Measure.ae_compProd_of_ae_ae (measurable_snd.fst N21_3.measurableSet_Cset) hC
  exact hmain.congr (hC'.mono fun x hx => recGlue_baseRC hx) (hC'.mono fun x hx => turnPair_baseRC hx)

/-- The number of turns between the cuts `s` and `t`. -/
def turnsAt (e : PlaneRay) (s t : ℝ) : ℤ := wind ((e.inward s).W (t - s).toNNReal)

/-- The disk field at the time `t`, from the disk field `k` at the time `s`. -/
def moved (p : Seed) (s t : ℝ) (e : PlaneRay) (k : DiskField) : DiskField :=
  shift ((e.inward s).rechart p.a p.σ p.b (t - s).toNNReal k) (-(turnsAt e s t * p.r))

/-- **The restart of the plane ray and the disk field at a stop after `s`.** -/
theorem stop_jt (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) {s : ℝ} (hs : ∀ᵐ e ∂p.rayLaw, s ≤ τ e) :
    GivenL (jt K p s) (fun x => x.1.record p.ρ (τ x.1))
      (fun x => (x.1.inward (τ x.1), moved p s (τ x.1) x.1 x.2)) (wordK K) := by
  obtain ⟨g, hgm, hgτ⟩ := exists_stopRead hτ.1
  have h := stop_base K hL hK hτ hs hgm hgτ
  rw [← jt_base K hL hK s] at h
  have h2 := h.of_map (aem_toBase K s)
  have hgood := ae_jt K s ((ae_fine hg.out).and (hs.and hgτ))
  have hθ : ∀ᵐ x ∂jt K p s, delay g s (x.1.record p.ρ s, x.1.inward s) = (τ x.1 - s).toNNReal ∧
      s + ((τ x.1 - s).toNNReal : ℝ) = τ x.1 := hgood.mono fun x hx =>
    ⟨delay_eq hx.1 hx.2.2 s, by rw [Real.coe_toNNReal _ (by linarith [hx.2.1])]; ring⟩
  refine h2.congr ?_ ?_
  · filter_upwards [hgood, hθ] with x hx hx'
    show recGlue p.ρ s (x.1.record p.ρ s, (x.1.inward s).record (x.1.initial p.ρ s)
      (delay g s (x.1.record p.ρ s, x.1.inward s))) = _
    rw [recGlue_eq hx.1, hx'.1, hx'.2]
  · filter_upwards [hgood, hθ] with x hx hx'
    show turnPair p.r ((x.1.inward s).record (x.1.initial p.ρ s)
        (delay g s (x.1.record p.ρ s, x.1.inward s)),
      ((x.1.inward s).rest (delay g s (x.1.record p.ρ s, x.1.inward s)),
        (x.1.inward s).rechart p.a p.σ p.b (delay g s (x.1.record p.ρ s, x.1.inward s)) x.2)) = _
    rw [hx'.1]
    unfold turnPair recTurn moved turnsAt
    simp only [lastW_record]
    rw [← inward_add, hx'.2]

end Delay

end IGBlueprint.Lib.N21_2Fin
