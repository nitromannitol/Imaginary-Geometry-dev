import IGBlueprint.Lib.N79_1FedRwe
import IGBlueprint.Lib.N79_1FedPtrPts

/-!
# `EventPartS` of node 79.1

The proof of `N79_1FedRwf.eventPart`. For one door and one root the new clause says that the contact is not in a fixed Borel set of the plane (`bad_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N79_1FedPtr

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd IGBlueprint.Lib.N79_1FedBev IGBlueprint.Lib.N79_1FedRwf
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N24_2Fin (stdAe_std)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The points of the flat side of the door on the wrong side of the root. -/
def bad (d : Door) (σ : ℝ) (y : ℚ) : Set Sph := (fun ξ : ℝ => pt (d.Θ ξ)) '' {ξ : ℝ | |ξ + d.c| < d.ε ∧ σ * (ξ + y) ≤ 0}

theorem bad_meas {d : Door} {K : Set ℂ} {o ρ : ℝ} (hd : d.On K o ρ) (σ : ℝ) (y : ℚ) : MeasurableSet (bad d σ y) := by
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  set A : Set ℝ := {ξ : ℝ | |ξ + d.c| < d.ε ∧ σ * (ξ + y) ≤ 0} with hA
  have hl : IsLocallyClosed A := (isOpen_lt (f := fun ξ : ℝ => |ξ + d.c|) (by fun_prop) continuous_const).isLocallyClosed.inter
    (isClosed_le (f := fun ξ : ℝ => σ * (ξ + y)) (by fun_prop) continuous_const).isLocallyClosed
  have := hl.locallyCompactSpace
  have hs : SigmaCompactSpace A := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hc : Continuous fun ξ : A => pt (d.Θ ((ξ : ℝ) : ℂ)) := pt_cont.comp (hd.cont.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val) fun ξ =>
    ⟨by simp, by
      have h1 := ξ.2.1
      show ‖((ξ : ℝ) : ℂ) + ((d.c : ℝ) : ℂ)‖ < _
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith⟩)
  obtain ⟨C, hC, hu⟩ := isSigmaCompact_range hc
  have e : bad d σ y = ⋃ n, C n := by rw [hu]; exact image_eq_range _ _
  rw [e]; exact .iUnion fun n => (hC n).isClosed.measurableSet

theorem side_iff {d : Door} {C : Curve} {t σ : ℝ} {y : ℚ} : d.Side id C t σ y ↔ C.run t ∉ bad d σ y := by
  constructor
  · rintro h ⟨ξ, ⟨h1, h2⟩, e⟩
    exact (h ξ h1 e.symm).not_ge h2
  · exact fun h ξ h1 e => not_le.1 fun h2 => h ⟨ξ, ⟨h1, h2⟩, e.symm⟩

/-- **The good set is an event.** -/
theorem eventPartS : EventPartS := by
  intro q hq V hV v b _ x θ o ρ d μ _
  by_cases hne : ∃ h₀, d.On (wallOf (b.line q x θ h₀) o ρ) o ρ
  swap
  · have : {h | ValueGoodS q V v b x θ o ρ d h} = univ := eq_univ_of_forall fun h h1 => absurd ⟨h, h1⟩ hne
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
      ∃ i : ℤ × {y : ℚ // d.Fine q v y} × B, V d.c d.ε ((turn i.1 d).read (chi q) z.1) = v ∧ (b.line q x 0 z.1).run z.2 ∈ (i.2.2 : Set Sph) \ bad d (-θ) i.2.1 ∧ z.1 ∈ E i} := by
    refine MeasurableSet.imp (measurable_fst mO) (MeasurableSet.imp (measurable_snd measurableSet_Ioo)
      (MeasurableSet.imp (AtQ_meas hd.pos continuous_id measurable_const (mL.comp measurable_fst) measurable_snd) ?_))
    simp only [ofPred_exists]
    exact .iUnion fun i => (measurable_fst (mV i.1)).inter
      (((run_meas (mL.comp measurable_fst) measurable_snd) ((hB.isOpen i.2.2.2).measurableSet.diff (bad_meas hd _ _))).inter (measurable_fst (mE i)))
  refine (N27_1Fin.forall_null (stdAe_std μ) hR).congr ?_
  filter_upwards [ae_all_iff.2 hE] with h hh
  refine propext ⟨fun H h1 τ hτ h2 => ?_, fun H τ h1 hτ h2 => ?_⟩
  · obtain ⟨⟨n, y, O⟩, a1, a2, a3⟩ := H τ ((on_other hd _ _ _).1 h1) hτ ((at_other hd).1 h2)
    exact ⟨n, a1, y, y.2, side_iff.2 a2.2, O, (hB.isOpen O.2).mem_nhds a2.1, (hh (n, y, O)).2 a3⟩
  · obtain ⟨n, a1, y, a2, a6, O, hO, a3⟩ := H ((on_other hd _ _ _).2 h1) τ hτ ((at_other hd).2 h2)
    obtain ⟨O', hO', a4, a5⟩ := hB.mem_nhds_iff.1 hO
    exact ⟨(n, ⟨y, a2⟩, ⟨O', hO'⟩), a1, ⟨a4, side_iff.1 a6⟩, (hh (n, ⟨y, a2⟩, ⟨O', hO'⟩)).1 fun w hw => a3 w (a5 hw)⟩

end IGBlueprint.Lib.N79_1FedPtr
