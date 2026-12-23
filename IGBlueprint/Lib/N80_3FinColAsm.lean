import IGBlueprint.Lib.N80_3FinColPts
import IGBlueprint.Lib.N80_3FinRad
import IGBlueprint.Lib.RepDisk
import IGBlueprint.Lib.N34_2_Angles
import IGBlueprint.Lib.N37_3
import IGBlueprint.Lib.N81_3Fin

/-!
# `CollarStep` of node 80.3: the assembly from the seven parts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Col

open IGBlueprint

/-! ### The frozen path -/

theorem measurable_radial_parts : Measurable fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
  comap_measurable _

theorem freeze_cont (r : Radial) : Continuous (freeze r).W ∧ ∀ i, Continuous ((freeze r).V i) := by
  unfold freeze
  split_ifs with h
  · exact ⟨h.1.comp (continuous_id.min continuous_const), fun i => (h.2 i).comp (continuous_id.min continuous_const)⟩
  · exact ⟨continuous_const, fun _ => continuous_const⟩

theorem measurable_freeze : Measurable freeze := by
  have h := measurable_radial_parts
  have hs : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
    have := h.snd.snd.snd (measurableSet_singleton true)
    convert this using 1
    ext r; simp
  refine measurable_comap_iff.2 ?_
  have hW : Measurable fun r : Radial => (freeze r).W := by
    refine Measurable.of_eval fun t => ?_
    have e : (fun r : Radial => (freeze r).W t) = fun r => if Continuous r.W ∧ ∀ i, Continuous (r.V i) then r.W (min t 1) else 0 := by
      funext r; unfold freeze; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hs ((measurable_pi_apply (min t 1)).comp h.fst) measurable_const
  have hV : Measurable fun r : Radial => (freeze r).V := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
    have e : (fun r : Radial => (freeze r).V i t) = fun r => if Continuous r.W ∧ ∀ i, Continuous (r.V i) then r.V i (min t 1) else 0 := by
      funext r; unfold freeze; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hs ((measurable_pi_apply (min t 1)).comp ((measurable_pi_apply i).comp h.snd.fst)) measurable_const
  have hl : (fun r : Radial => (freeze r).life) = fun _ => ⊤ := by
    funext r; unfold freeze; split_ifs <;> rfl
  have hb : (fun r : Radial => decide (Continuous (freeze r).W ∧ ∀ i, Continuous ((freeze r).V i))) = fun _ => true := by
    funext r; exact decide_eq_true (freeze_cont r)
  exact hW.prodMk (hV.prodMk ((hl ▸ measurable_const).prodMk (hb ▸ measurable_const)))

theorem freeze_same {r : Radial} (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) : SameToOne (freeze r) r := by
  have e : freeze r = ⟨fun t => r.W (min t 1), fun i t => r.V i (min t 1), ⊤⟩ := ite_eq_left h
  rw [e]
  refine ⟨h.1.comp (continuous_id.min continuous_const), (h.2 0).comp (continuous_id.min continuous_const), h.1, h.2 0, fun t ht => ?_⟩
  simp [min_eq_left ht]

/-! ### The law of the frozen path as a function of the field in the collar -/

theorem collar_le : collar ≤ dWin :=
  interior_mono fun _ hz => mem_ball_zero_iff.2 hz.2

theorem word_legal {ρ w x : ℝ} (hx : x ∈ Ioo 0 fullTurn) (hρ : -2 < ρ) : (refWord ρ w x).legal :=
  reciprocal_legal ⟨hx.1.le, hx.2.le⟩ hρ

variable {q ρ w x : ℝ} {F : Fld collar → Radial}

/-- The set of fields whose line is in `N` has the probability of the frozen radial path being in `N`. -/
theorem ref_apply (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 fullTurn) (hF : ReadsLine q ρ w x F) {N : Set Radial} (hN : MeasurableSet N) :
    refCollar q ρ w x (F ⁻¹' N) = radial q 0 (refWord ρ w x) (freeze ⁻¹' N) := by
  have ho : (refWord ρ w x).ordered := (word_legal hx hρ).1
  have hk := RepDisk.diskKernels_diskK (b := 0) (C := refC q ρ) hq
  have h1 : (diskK q 0 (refC q ρ) (refWord ρ w x)).map Prod.fst = radial q 0 (refWord ρ w x) := by
    have := N34_2.diskKernels_fst hk ho
    rwa [zero_div] at this
  have h2 : (diskK q 0 (refC q ρ) (refWord ρ w x)).map Prod.snd = gffLaw dWin ((refWord ρ w x).harmonic q (refC q ρ)) :=
    (hk.2 _ ho).1.2
  have hR : Measurable (restrictField collar : DiskField → Fld collar) := N37_3.measurable_restrictField collar_le
  unfold refCollar
  rw [Measure.map_apply hR (hF.1 hN), ← h2, Measure.map_apply measurable_snd (hR (hF.1 hN)), ← h1,
    Measure.map_apply measurable_fst (measurable_freeze hN)]
  refine measure_congr ?_
  filter_upwards [hF.2] with z hz
  show (F (restrictField collar z.2) ∈ N) = (freeze z.1 ∈ N)
  rw [hz]

/-- For events which see the path only up to time 1 the frozen path can be replaced by the path. -/
theorem ref_event (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 fullTurn) (hF : ReadsLine q ρ w x F) {E : Set Radial} (hE : MeasurableSet E)
    (hs : ∀ r r', SameToOne r r' → (r ∈ E ↔ r' ∈ E)) :
    refCollar q ρ w x (F ⁻¹' E) = radial q 0 (refWord ρ w x) E := by
  rw [ref_apply hq hρ hx hF hE]
  refine measure_congr ?_
  filter_upwards [N24_2.ae_radial_cont (μ := 0) hq (word_legal (w := w) hx hρ)] with r hr
  exact propext (hs _ _ (freeze_same hr))

/-- What holds for the frozen radial path holds for the line of a field with an absolutely continuous reading. -/
theorem ae_line (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 fullTurn) (hF : ReadsLine q ρ w x F) {X : Type*} [MeasurableSpace X]
    {P : Measure X} {f : X → Fld collar} (hf : AEMeasurable f P) (hac : P.map f ≪ refCollar q ρ w x) {S : Radial → Prop}
    (hS : ∀ᵐ r ∂(radial q 0 (refWord ρ w x)).map freeze, S r) : ∀ᵐ h ∂P, S (F (f h)) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  rw [Measure.map_apply measurable_freeze hNm, ← ref_apply hq hρ hx hF hNm] at hN0
  have h := hac hN0
  rw [Measure.map_apply_of_aemeasurable hf (hF.1 hNm)] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with y hy
  exact not_not.1 fun hc => hy (hN hc)

/-! ### The assembly -/

/-- **`CollarStep` from 79.1 and the seven parts.** -/
theorem collarStep_of (h79 : Open79_1) (hChart : ChartStep) (hField : FieldStep) (hLocal : LocalStep) (hFollow : FollowStep)
    (hUnique : UniqueStep) (hMark : MarkStep) (hGrow : GrowStep) : CollarStep := by
  intro p hp M hM hMp
  obtain ⟨s₁, h1⟩ := hChart M hM
  obtain ⟨s₂, h2⟩ := hField p hp M hM hMp
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := (N81_3Fin.pair_facts hp).2.1
  refine ⟨max s₁ s₂, fun a b C ha hab hC θ hθ => ?_⟩
  obtain ⟨ε, hε, h3⟩ := h2 a b C ((le_max_right _ _).trans ha) hab hC θ hθ
  refine ⟨ε, hε, fun I hI hIs hIM hm hsl => ?_⟩
  have hms : max s₁ s₂ ≤ I.modulus := ha.trans hm.1
  obtain ⟨e, x, hr, hw⟩ := h1 I hI hIs hIM ((le_max_left _ _).trans hms)
  have hx : x ∈ Ioo 0 fullTurn := hr.2.2.2.1
  obtain ⟨F, hF⟩ := hLocal p.q p.ρ (e.w I.time) x hq hp.1.2 hρ hx
  obtain ⟨hf, hB⟩ := h3 I e x hI hIs hIM hm hsl hr hw
  have hac : (I.gaussian p).map (collarRead p I e) ≪ refCollar p.q p.ρ (e.w I.time) x := by
    refine Measure.AbsolutelyContinuous.mk fun B hBm hB0 => ?_
    by_contra hne
    obtain ⟨ε', hε', h4⟩ := h2 I.modulus I.modulus |I.slope p| ((le_max_right _ _).trans hms) le_rfl (abs_nonneg _) _ (pos_iff_ne_zero.2 hne)
    have := ((h4 I e x hI hIs hIM ⟨le_rfl, le_rfl⟩ le_rfl hr hw).2 B hBm).2 le_rfl
    rw [hB0] at this
    exact absurd hε' (not_lt.2 this)
  have hIp : I.outer.matched p := hIM ▸ hMp
  have hMk := ae_line hq hρ hx hF hf hac (hMark p.q p.ρ (e.w I.time) x hq hp.1.2 hρ hx)
  have hRun := hFollow p I e x F hp hI hIs hIp hr hw hF hf hac
  have hgr := (h79 p I hp hI hIs hIp).2.2.2.2.2.2.2
  refine ⟨e.w I.time, x, fun h => F (collarRead p I e h), ⟨⟨hx.1.le, hx.2.le⟩, hF.1.comp_aemeasurable hf, ?_,
    ⟨e, hr.1, hr.2.1, hr.2.2.1, rfl, hr.2.2.2.2⟩, ?_⟩, ?_⟩
  · filter_upwards [hMk] with h hh
    exact ⟨hh.1, hh.2.1⟩
  · intro u hu v hv
    have hv' : v ∈ Ioo 0 I.modulus := ⟨hu.1.trans_le hv.1, hv.2⟩
    filter_upwards [hMk, hRun, hUnique p I hp hI hIs hIp, (hgr u hu).1.2.1, (hgr v hv').1.2.1] with h k1 k2 k4 k5 k6
    have m5 : (I.unselectedGrowth p u h).modulus = u := by obtain ⟨A, -, hA⟩ := k5; exact hA.2.2.1
    have m6 : (I.unselectedGrowth p v h).modulus = v := by obtain ⟨A, -, hA⟩ := k6; exact hA.2.2.1
    have := hGrow p I e x h _ (I.unselectedGrowth p u h) (I.unselectedGrowth p v h) hp hI hIs hr k2 k1 k4
      (by rw [m5]; exact k5) (by rw [m6]; exact k6) (by rw [m5, m6]; exact hv.1)
    unfold Together at this
    rw [m5, m6] at this
    exact this
  · intro E hE hs
    have h5 := hB _ (hF.1 hE)
    rw [ref_event hq hρ hx hF hE hs, Measure.map_apply_of_aemeasurable hf (hF.1 hE)] at h5
    exact h5

end IGBlueprint.Lib.N80_3Fin.Col
