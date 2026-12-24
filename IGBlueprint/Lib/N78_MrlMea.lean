import IGBlueprint.Lib.N78_MrlFib
import IGBlueprint.Lib.N78_MirMea
import IGBlueprint.Lib.N79_1CloEdg
import IGBlueprint.Lib.N80_3FinRibTrv

/-!
# Node 78.1, `RealStep`: the event is null measurable

`onLine_iff`: the pieces can be taken between rational times and in half discs of rational radius. `null_real`: the event of `RealStep` is null measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mrl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N78_Mom (OnLine)
open IGBlueprint.Lib.N79_1Cov (discOut)

attribute [-instance] curveTopology

variable {q : ℝ} {w : Word}

/-- The countable set of the rational data. -/
abbrev Dt (q : ℝ) (w : Word) : Type := ({x' : ℚ // ((N7_1H.stepsOf q w).word q x' 0).ready} × {r : ℚ // (0:ℝ) < r}) ×
  {t : ℚ × ℚ // (0:ℝ) ≤ t.1 ∧ (t.1 : ℝ) < t.2 ∧ (t.2 : ℝ) ≤ 1}

theorem out_mono {x r r' : ℝ} (h : r ≤ r') : discOut x r' ⊆ discOut x r :=
  compl_subset_compl.2 (image_mono fun _ hζ => ⟨hζ.1, hζ.2.trans_le h⟩)

/-- The piece with the data `i`. -/
def Pl (q : ℝ) (w : Word) (i : Dt q w) (h : HField) (c : Curve) : Prop :=
  (c.part i.2.1.1 i.2.1.2).subarc (((N7_1H.stepsOf q w).line q i.1.1.1 0 h).through (discOut i.1.1.1 i.1.2.1))

theorem onLine_iff {h : HField} {C : Curve} {s : ℝ} : OnLine q w h C s ↔ ∃ i : Dt q w, s ∈ Ioo (i.2.1.1 : ℝ) i.2.1.2 ∧ Pl q w i h C := by
  constructor
  · rintro ⟨x', r, hr, hx, a, b, h1, h2, h3, h4, h5⟩
    obtain ⟨t, t1, t2, t3⟩ := N78_Mir.rat_times h1 h2 h3 h4
    obtain ⟨r', hr', -⟩ := exists_rat_btwn (lt_add_one r)
    exact ⟨((⟨x', hx⟩, ⟨r', hr.trans hr'⟩), t), t3, N63_1Fin.subarc_trans (N79_1Pos.part_subarc C t1 (t.2.2.1.le) t2 (h2.trans h3))
      (N63_1Fin.subarc_trans h5 (N79_1Clo.through_subarc _ (out_mono hr'.le)))⟩
  · rintro ⟨⟨⟨⟨x', hx⟩, ⟨r, hr⟩⟩, t⟩, h1, h2⟩
    exact ⟨x', r, hr, hx, t.1.1, t.1.2, t.2.1, h1.1, h1.2, t.2.2.2, h2⟩

/-- In the closed half-plane the half disc and the disc are the same. -/
theorem out_iff {x r : ℝ} {p : Sph} (hp : p ∈ closure half) : p ∈ discOut x r ↔ p ∈ (pt '' ball (x : ℂ) r)ᶜ := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨ζ, h, rfl⟩
    exact ⟨ζ, mem_ball_iff_norm.2 h.2, rfl⟩
  · rintro ⟨ζ, h, rfl⟩
    refine ⟨ζ, ⟨?_, mem_ball_iff_norm.1 h⟩, rfl⟩
    rcases N7_3Fin.closed_cases hp with ⟨u, hu, e⟩ | e | ⟨t, e⟩
    · rw [← OnePoint.coe_injective e]; exact (show 0 < u.im from hu).le
    · exact absurd e (OnePoint.coe_ne_infty _)
    · rw [show ζ = (t : ℂ) from OnePoint.coe_injective e]; simp

theorem closed_out (x r : ℝ) : IsClosed (pt '' ball (x : ℂ) r)ᶜ :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

theorem null_piece (hq : flowing q) {C : HField → Curve} (hC : Measurable C) (i : Dt q w) : NullMeasurableSet {h | Pl q w i h (C h)} (w.field q) := by
  have hb := N7_1H.stepsOf_valid q w
  have h1 : MeasurableSet {h | ((C h).part i.2.1.1 i.2.1.2).subarc
      (((N7_1H.stepsOf q w).line q i.1.1.1 0 h).through (pt '' ball (((i.1.1.1 : ℚ) : ℝ) : ℂ) i.1.2.1)ᶜ)} :=
    N78_Mir.meas_sub (N78_Mir.meas_cut hC _ _) ((N37_3.measurable_through (closed_out _ _)).comp (N27_3Fin.measurable_line hq _ _ _))
  refine h1.nullMeasurableSet.congr ?_
  have h2 := N79_1Clo.line_geom hq hb i.1.1.2
  rw [N43_2Fin.law_stepsOf w] at h2
  filter_upwards [h2] with h a
  refine propext (iff_of_eq (congrArg (fun c => ((C h).part i.2.1.1 i.2.1.2).subarc c) ?_))
  exact N80_3Fin.through_congr fun x hx => (out_iff (a.2.2 hx)).symm

/-- The real points of the sphere. -/
theorem meas_reals : MeasurableSet (range fun y : ℝ => realPt y) := by
  have e : (range fun y : ℝ => realPt y) = closure half \ (half ∪ {pole}) := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨N7_3Fin.realPt_mem y, ?_⟩
      rintro (⟨u, hu, e⟩ | e)
      · rw [show u = (y : ℂ) from OnePoint.coe_injective e] at hu
        exact lt_irrefl (0:ℝ) (by simpa using (show 0 < ((y : ℝ) : ℂ).im from hu))
      · exact OnePoint.coe_ne_infty _ e
    · rintro ⟨h1, h2⟩
      rcases N7_3Fin.closed_cases h1 with h | h | ⟨t, h⟩
      · exact absurd (.inl h) h2
      · exact absurd (.inr h) h2
      · exact ⟨t, h.symm⟩
  rw [e]
  exact isClosed_closure.measurableSet.diff (N1_2.isRegion_half.1.measurableSet.union (measurableSet_singleton _))

/-- **The event of `RealStep` is null measurable.** -/
theorem null_real (hq : flowing q) {C : HField → Curve} (hC : AEMeasurable C (w.field q)) : NullMeasurableSet {h | Rl q w h (C h)} (w.field q) := by
  have hr : Measurable fun p : HField × ℝ => (hC.mk C p.1).run p.2 :=
    N79_1Cross.measurable_run.comp ((hC.measurable_mk.comp measurable_fst).prodMk measurable_snd)
  have h1 := N78_Mir.null_times (μ := w.field q) (hr meas_reals) (I := fun i : Dt q w => Ioo (i.2.1.1 : ℝ) i.2.1.2) (fun i => measurableSet_Ioo)
    (R := fun i => {h | Pl q w i h (hC.mk C h)}) fun i => null_piece hq hC.measurable_mk i
  refine h1.congr ?_
  filter_upwards [hC.ae_eq_mk] with h a
  have h2 : Rl q w h (hC.mk C h) ↔ ∀ s ∈ Ioo (0:ℝ) 1, (h, s) ∈ (fun p : HField × ℝ => (hC.mk C p.1).run p.2) ⁻¹' (range fun y : ℝ => realPt y) →
      ∃ i : Dt q w, s ∈ Ioo (i.2.1.1 : ℝ) i.2.1.2 ∧ h ∈ {h | Pl q w i h (hC.mk C h)} :=
    ⟨fun a s hs ⟨y, hy⟩ => onLine_iff.1 (a s hs y hy.symm), fun a s hs y hy => onLine_iff.2 (a s hs ⟨y, hy.symm⟩)⟩
  exact propext (h2.symm.trans (iff_of_eq (congrArg (Rl q w h) a.symm)))

end IGBlueprint.Lib.N78_Mrl
