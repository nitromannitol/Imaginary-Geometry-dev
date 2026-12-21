import IGBlueprint.Lib.N14_2Traversal

/-! Observable excursions before a return to the origin. Going outside
every disk before a return would force a visit to the pole too early. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

def excursions (r : ℝ) (p : RawCurve) : Set (unitInterval × unitInterval) :=
  {u | u.1 ≤ u.2 ∧ p u.1 ∉ pt '' Metric.ball (0 : ℂ) r ∧ p u.2 = pt 0}

theorem closed_excursions (r : ℝ) :
    IsClosed {z : RawCurve × (unitInterval × unitInterval) | z.2 ∈ excursions r z.1} := by
  have ho : IsOpen (pt '' Metric.ball (0 : ℂ) r) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hf : Continuous (fun z : RawCurve × (unitInterval × unitInterval) => z.1 z.2.1) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hg : Continuous (fun z : RawCurve × (unitInterval × unitInterval) => z.1 z.2.2) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
    ((ho.isClosed_compl.preimage hf).inter (isClosed_eq hg continuous_const))

theorem measurable_excursion (r : ℝ) :
    MeasurableSet {c : Curve | (excursions r c.rep).Nonempty} := by
  have he : {c : Curve | (excursions r c.rep).Nonempty} =
      Curve.rep ⁻¹' (Prod.fst '' {z : RawCurve × (unitInterval × unitInterval) |
        z.2 ∈ excursions r z.1}) := by
    ext c
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(c.rep,u),hu,rfl⟩
    · rintro ⟨⟨p,u⟩,hu,he⟩
      change p = c.rep at he
      exact ⟨u,he ▸ (show u ∈ excursions r p from hu)⟩
  rw [he]
  exact CurveRepMeasurable.measurable_rep
    (isClosedMap_fst_of_compactSpace _ (closed_excursions r)).measurableSet

theorem excursion_anti {a b : ℝ} (hab : a ≤ b) (p : RawCurve) :
    excursions b p ⊆ excursions a p :=
  fun _ h => ⟨h.1,fun ha => h.2.1 (image_mono (Metric.ball_subset_ball hab) ha),h.2.2⟩

theorem bounded_return {c : Curve} (hc : c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) :
    ¬ ∀ n : ℕ, (excursions n c.rep).Nonempty := by
  intro hall
  have hcl (n : ℕ) : IsClosed (excursions n c.rep) :=
    (closed_excursions n).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨⟨s,t⟩,hst⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => excursions n c.rep) (fun n => excursion_anti (by exact_mod_cast Nat.le_succ n) _)
    hall (hcl 0).isCompact hcl
  have h := mem_iInter.mp hst
  have hst' : s ≤ t := (h 0).1
  have hp : c.rep s = pole := by
    by_contra hn
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact (h n).2.1 ⟨z,by simpa using hn,hz⟩
  have ht : c.rep t = pt 0 := (h 0).2.2
  have hs0 : 0 < s := lt_of_le_of_ne bot_le fun e => by
    rw [← e,N7_1C.rep_zero,← Curve.start,hc.1] at hp
    exact OnePoint.coe_ne_infty _ hp
  have ht1 : t < 1 := lt_of_le_of_ne le_top fun e => by
    rw [e,N7_1C.rep_one,← Curve.finish,hc.2.1] at ht
    exact OnePoint.coe_ne_infty _ ht.symm
  exact rep_avoids hc.2.2 ⟨hs0,hst'.trans_lt ht1⟩ hp

end IGBlueprint.Lib.N14_2
