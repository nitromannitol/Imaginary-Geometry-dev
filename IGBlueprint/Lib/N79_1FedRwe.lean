import IGBlueprint.Lib.N79_1FedBev
import IGBlueprint.Lib.N79_1FedRwfPts
import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N4_1Meas

/-!
# `EventPart` of node 79.1

One door `d` and one value `v` of the constant are fixed. If `d` is a door at the wall of one field, then the clauses of `Door.On` without the wall hold, so the field read in the
door and its lines are measurable (`read_meas`, `flatLine_meas`, `trail_meas`). That the line and the trail agree in a set of a countable basis is an event up to null sets
(`agree_null`); it does not contain the time. The bad set is then a projection over the time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N79_1FedRwf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd IGBlueprint.Lib.N79_1FedBev
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N24_2Fin (stdAe_std)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {q v : ℝ} {d : Door} {K : Set ℂ} {o ρ : ℝ}

/-- The line of the constant data is a measurable function of the field in the half disc. -/
theorem flatLine_meas (hq : flowing q) {y : ℚ} (hy : d.Fine q v y) : Measurable (flatLine q v d.c d.ε y) := by
  have hv : (flat v).valid := fun _ _ => Eventually.of_forall fun _ => rfl
  have h : ∃ F, Reads q (flat v) d.c d.ε y F := HalfDiscLine.exists_stopped_line_reader hq hv (-(y : ℝ)) 0 d.c d.ε hy.2 (by
    rw [show -(y : ℝ) + d.c = -((y : ℝ) - d.c) by ring, abs_neg]; exact hy.1)
  exact (Classical.epsilon_spec h).1

/-- The field read in a door is a measurable function of the field. -/
theorem read_meas (hd : d.On K o ρ) (n : ℤ) (χ : ℝ) : Measurable ((turn n d).read χ : HField → Fld (halfDisc d.c d.ε)) := by
  have hε : (0 : ℝ) < d.ε := by exact_mod_cast hd.pos
  have hpt : points (halfDisc (d.c : ℝ) (d.ε : ℝ)) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + ((d.c : ℝ) : ℂ)‖ < (d.ε : ℝ)} :=
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (f := fun ζ : ℂ => ‖ζ + ((d.c : ℝ) : ℂ)‖) (by fun_prop) continuous_const)).interior_eq
  have hsub : points (halfDisc (d.c : ℝ) (d.ε : ℝ)) ⊆ upS d.c d.ε := fun ζ h => by
    rw [hpt] at h; exact ⟨h.1, h.2.trans (by linarith)⟩
  have hdiff := hd.diff
  have hl := hd.lift
  rw [up_points] at hdiff hl
  refine N4_1.measurable_pullAdd (hdiff.mono hsub) (hd.inj.mono fun ζ h => up_low (hsub h)) (fun ζ h => ?_) (fun ζ h => (hl.2 ζ (hsub h)).1) ?_
  · exact (hd.room ζ (up_low (hsub h)) (hsub h).1).2.1
  · exact continuousOn_const.mul ((hl.1.mono hsub).add continuousOn_const)

variable {Ω : Type} [MeasurableSpace Ω]

/-- To be on the trail is an event. -/
theorem trail_meas (hq : flowing q) (hd : d.On K o ρ) (n : ℤ) {y : ℚ} (hy : d.Fine q v y) {g : Ω → HField} (hg : Measurable g) {w : Ω → Sph} (hw : Measurable w) :
    MeasurableSet {ω | w ω ∈ (turn n d).trail q v y ((turn n d).read (chi q) (g ω))} := by
  have hC : Measurable fun ω => flatLine q v d.c d.ε y ((turn n d).read (chi q) (g ω)) := (flatLine_meas hq hy).comp ((read_meas hd n _).comp hg)
  have hc : Continuous fun ζ : lowS d.c d.ε => d.Θ ζ := hd.cont.comp_continuous continuous_subtype_val fun ζ => ζ.2
  have hσ : SigmaCompactSpace (lowS d.c d.ε) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have h : MeasurableSet {ω | ∃ ζ : lowS d.c d.ε, trd id (flatLine q v d.c d.ε y ((turn n d).read (chi q) (g ω))) (pt ζ) + dist (w ω) (pt (d.Θ ζ)) = 0} := by
    refine ex_zero (fun ω ζ => add_nonneg (trd_nonneg _ _ _) dist_nonneg) (fun ω => ?_) fun ζ => ?_
    · exact ((trd_cont _ _).comp (pt_cont.comp continuous_subtype_val)).add (continuous_const.dist (pt_cont.comp hc))
    · exact (trd_meas continuous_id hC measurable_const).add (hw.dist measurable_const)
  convert h using 1
  ext ω
  constructor
  · rintro ⟨ζ, h1, h2, h3⟩
    refine ⟨⟨ζ, h1⟩, ?_⟩
    have a : trd id (flatLine q v d.c d.ε y ((turn n d).read (chi q) (g ω))) (pt ζ) = 0 := (trd_zero continuous_id).2 (by rw [image_id]; exact h2)
    have b : dist (w ω) (pt (d.Θ ζ)) = 0 := dist_eq_zero.2 h3
    show _ + _ = _
    rw [a, b, add_zero]
  · rintro ⟨ζ, h1⟩
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (trd_nonneg _ _ _) dist_nonneg).1 h1
    have a := (trd_zero continuous_id).1 a
    rw [image_id] at a
    exact ⟨ζ, ζ.2, a, dist_eq_zero.1 b⟩

/-- **The line and the trail agree in a given set: an event up to null sets.** -/
theorem agree_null (hq : flowing q) (hd : d.On K o ρ) (n : ℤ) {y : ℚ} (hy : d.Fine q v y) (b : Steps) (x : ℝ) {B : Set Sph} (hB : MeasurableSet B)
    (μ : Measure HField) [IsFiniteMeasure μ] :
    NullMeasurableSet {h | ∀ w, w ∈ B → (w ∈ (b.line q x 0 h).trace ↔ w ∈ (turn n d).trail q v y ((turn n d).read (chi q) h))} μ := by
  have h1 : MeasurableSet {z : HField × Sph | z.2 ∈ (b.line q x 0 z.1).trace} := by
    have := measurableSet_le (trd_meas continuous_id ((N27_3Fin.measurable_line hq b x 0).comp measurable_fst) (measurable_snd (α := HField) (β := Sph)))
      (measurable_const (a := (0:ℝ)))
    convert this using 1
    ext z
    show _ ↔ trd id _ _ ≤ 0
    rw [trd_le continuous_id, image_id]; rfl
  have hR : MeasurableSet {z : HField × Sph | z.2 ∈ B → (z.2 ∈ (b.line q x 0 z.1).trace ↔ z.2 ∈ (turn n d).trail q v y ((turn n d).read (chi q) z.1))} :=
    MeasurableSet.imp (measurable_snd hB) (h1.iff (trail_meas hq hd n hy measurable_fst measurable_snd))
  have s1 : StandardBorelSpace Sph := inferInstance
  exact N27_1Fin.forall_null (stdAe_std μ) hR

/-- The continuous chart of a door. -/
def chr (hd : d.On K o ρ) : Th d.c d.ε := ⟨fun ζ => d.Θ ζ, hd.cont.comp_continuous continuous_subtype_val fun ζ => ζ.2⟩

theorem chr_eq (hd : d.On K o ρ) : EqOn d.Θ (drs (chr hd) 0).Θ d.low := fun _ hζ => (exv_of (chr hd) hζ).symm

/-- For a door at one wall, only `wall` and `room` depend on the wall. -/
theorem on_other (hd : d.On K o ρ) (K' : Set ℂ) (o' ρ' : ℝ) : d.On K' o' ρ' ↔ OnE (chr hd) K' o' ρ' := by
  constructor
  · intro h
    refine ⟨fun ζ ζ' e => Subtype.ext (h.inj ζ.2 ζ'.2 e), ?_, fun y => ?_, fun ζ => h.room ζ ζ.1.2 ζ.2⟩
    · have := h.diff
      rw [up_points] at this
      exact this.congr fun ζ hζ => (chr_eq hd (up_low hζ)).symm
    · rw [exv_of (chr hd) (real_low y.2)]; exact h.wall y y.2
  · intro h
    refine ⟨hd.pos, hd.cont, hd.inj, hd.diff, hd.lift, fun y hy => ?_, fun ζ hζ h0 => h.room ⟨⟨ζ, hζ⟩, h0⟩⟩
    have := h.wall ⟨y, hy⟩
    rwa [exv_of (chr hd) (real_low hy)] at this

theorem at_other (hd : d.On K o ρ) {C : Curve} {t : ℝ} : d.At id C t ↔ AtQ hd.pos id (chr hd) C t := by
  have hi : Function.Injective (chr hd) := fun ζ ζ' e => Subtype.ext (hd.inj ζ.2 ζ'.2 e)
  rw [← at_iff hd.pos continuous_id Function.injective_id hi]
  exact ⟨fun h => at_congr (d := d) (d' := drs (chr hd) 0) rfl rfl hd.pos (chr_eq hd) h,
    fun h => at_congr (d := drs (chr hd) 0) (d' := d) rfl rfl hd.pos (fun ζ hζ => (chr_eq hd hζ).symm) h⟩

/-- **The good set is an event.** -/
theorem eventPart : EventPart := by
  intro q hq V hV v b _ x θ o ρ d μ _
  by_cases hne : ∃ h₀, d.On (wallOf (b.line q x θ h₀) o ρ) o ρ
  swap
  · have : {h | ValueGood q V v b x θ o ρ d h} = univ := eq_univ_of_forall fun h h1 => absurd ⟨h, h1⟩ hne
    rw [this]; exact nullMeasurableSet_univ
  obtain ⟨h₀, hd⟩ := hne
  have mL : Measurable (b.line q x 0) := N27_3Fin.measurable_line hq b x 0
  have mW : Measurable (b.line q x θ) := N27_3Fin.measurable_line hq b x θ
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Sph
  have : Countable B := hBc.to_subtype
  have hE : ∀ i : ℤ × {y : ℚ // d.Fine q v y} × B, ∃ E : Set HField, MeasurableSet E ∧ ∀ᵐ h ∂μ,
      ((∀ w, w ∈ (i.2.2 : Set Sph) → (w ∈ (b.line q x 0 h).trace ↔ w ∈ (turn i.1 d).trail q v i.2.1 ((turn i.1 d).read (chi q) h))) ↔ h ∈ E) := fun i => by
    obtain ⟨E, -, h1, h2⟩ := (agree_null hq hd i.1 i.2.1.2 b x (hB.isOpen i.2.2.2).measurableSet μ).exists_measurable_subset_ae_eq
    exact ⟨E, h1, h2.mem_iff.mono fun h hh => hh.symm⟩
  choose E mE hE using hE
  have mV : ∀ n : ℤ, MeasurableSet {h : HField | V d.c d.ε ((turn n d).read (chi q) h) = v} := fun n =>
    measurableSet_eq_fun ((hV d.c d.ε hd.pos).1.comp (read_meas hd n _)) measurable_const
  have mO : MeasurableSet {h : HField | OnE (chr hd) (wallOf (b.line q x θ h) o ρ) o ρ} := OnE_meas measurable_const mW _ _
  have hR : MeasurableSet {z : HField × ℝ | OnE (chr hd) (wallOf (b.line q x θ z.1) o ρ) o ρ → z.2 ∈ Ioo (0:ℝ) 1 → AtQ hd.pos id (chr hd) (b.line q x 0 z.1) z.2 →
      ∃ i : ℤ × {y : ℚ // d.Fine q v y} × B, V d.c d.ε ((turn i.1 d).read (chi q) z.1) = v ∧ (b.line q x 0 z.1).run z.2 ∈ (i.2.2 : Set Sph) ∧ z.1 ∈ E i} := by
    refine MeasurableSet.imp (measurable_fst mO) (MeasurableSet.imp (measurable_snd measurableSet_Ioo)
      (MeasurableSet.imp (AtQ_meas hd.pos continuous_id measurable_const (mL.comp measurable_fst) measurable_snd) ?_))
    simp only [ofPred_exists]
    exact .iUnion fun i => (measurable_fst (mV i.1)).inter
      (((run_meas (mL.comp measurable_fst) measurable_snd) (hB.isOpen i.2.2.2).measurableSet).inter (measurable_fst (mE i)))
  refine (N27_1Fin.forall_null (stdAe_std μ) hR).congr ?_
  filter_upwards [ae_all_iff.2 hE] with h hh
  refine propext ⟨fun H h1 τ hτ h2 => ?_, fun H τ h1 hτ h2 => ?_⟩
  · obtain ⟨⟨n, y, O⟩, a1, a2, a3⟩ := H τ ((on_other hd _ _ _).1 h1) hτ ((at_other hd).1 h2)
    exact ⟨n, a1, y, y.2, O, (hB.isOpen O.2).mem_nhds a2, (hh (n, y, O)).2 a3⟩
  · obtain ⟨n, a1, y, a2, O, hO, a3⟩ := H ((on_other hd _ _ _).2 h1) τ hτ ((at_other hd).2 h2)
    obtain ⟨O', hO', a4, a5⟩ := hB.mem_nhds_iff.1 hO
    exact ⟨(n, ⟨y, a2⟩, ⟨O', hO'⟩), a1, a4, (hh (n, ⟨y, a2⟩, ⟨O', hO'⟩)).1 fun w hw => a3 w (a5 hw)⟩

end IGBlueprint.Lib.N79_1FedRwf
