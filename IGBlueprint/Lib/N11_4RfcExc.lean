import IGBlueprint.Lib.N11_4RfcGat
import IGBlueprint.Lib.N11_1WidRReadRec
import IGBlueprint.Lib.CurveRepMeasurable

/-! # Node 11.4, `FacFull`: missing the tall gates is a Borel condition

A curve misses the compact image of a box under a gate iff the distances of its values at a dense set of times to the values of the gate at a dense
set of interior points of the box are bounded below (`miss_iff`). So for a Borel family the pairs of a parameter and a curve which misses the
excluded gates are a Borel set (`meas_excl`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_1Wid (tallC)
open IGBlueprint.Lib.Wid (Tall Hh Hh_pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem trace_rep (c : Curve) : c.trace = range c.rep := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, N17_2Chart.run_coe c t⟩

theorem miss_iff {K O : Set ℂ} (hK : IsCompact K) (hOK : O ⊆ K) (hKO : K ⊆ closure O) {u : ℂ → Sph} (hu : ContinuousOn u K) {D : ℕ → O}
    (hD : DenseRange D) (c : Curve) :
    Disjoint c.trace (u '' K) ↔ ∃ n : ℕ, ∀ a b : ℕ, 1 / ((n : ℝ) + 1) ≤ dist (c.rep (denseSeq I a)) (u (D b)) := by
  rw [trace_rep]
  constructor
  · intro h
    obtain ⟨r, h1, h2⟩ := Metric.exists_pos_forall_lt_edist (isCompact_range c.rep.continuous) (hK.image_of_continuousOn hu).isClosed h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 h1)
    refine ⟨n, fun a b => hn.le.trans ?_⟩
    have h3 := h2 _ (mem_range_self (denseSeq I a)) _ (mem_image_of_mem u (hOK (D b).2))
    rw [edist_nndist, ENNReal.coe_lt_coe] at h3
    exact (NNReal.coe_lt_coe.2 h3).le
  · rintro ⟨n, h⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨ζ, hζ, e⟩
    have h1 : ∀ b, 1 / ((n : ℝ) + 1) ≤ dist (c.rep t) (u (D b)) := fun b => by
      have hc : IsClosed {t : I | 1 / ((n : ℝ) + 1) ≤ dist (c.rep t) (u (D b))} := isClosed_le continuous_const (c.rep.continuous.dist continuous_const)
      have hr : range (denseSeq I) ⊆ {t : I | 1 / ((n : ℝ) + 1) ≤ dist (c.rep t) (u (D b))} := by rintro _ ⟨a, rfl⟩; exact h a b
      exact closure_minimal hr hc ((denseRange_denseSeq I) t)
    have h2 : ζ ∈ closure (range fun b => (D b : ℂ)) := by
      refine closure_minimal ?_ isClosed_closure (hKO hζ)
      intro x hx
      have h3 := image_closure_subset_closure_image (f := ((↑) : O → ℂ)) continuous_subtype_val (mem_image_of_mem _ (hD ⟨x, hx⟩))
      rwa [← range_comp] at h3
    have h3 : (𝓝[range fun b => (D b : ℂ)] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    have h4 : range (fun b => (D b : ℂ)) ⊆ K := by rintro _ ⟨b, rfl⟩; exact hOK (D b).2
    have h5 : Tendsto (fun x => dist (c.rep t) (u x)) (𝓝[range fun b => (D b : ℂ)] ζ) (𝓝 (dist (c.rep t) (u ζ))) :=
      tendsto_const_nhds.dist ((hu ζ hζ).mono h4)
    have h6 : 1 / ((n : ℝ) + 1) ≤ dist (c.rep t) (u ζ) := by
      refine ge_of_tendsto h5 ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨b, rfl⟩ := hx
      exact h1 b
    rw [e, dist_self] at h6
    exact absurd h6 (not_le.2 (by positivity))

section

/-- The half width of the box number `m`. -/
def hw (m : ℕ) : ℝ := 4 - 1 / ((m : ℝ) + 1)

theorem hw_mem (m : ℕ) : 0 < hw m ∧ hw m < 4 := by
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  unfold hw
  constructor <;> linarith

variable [Tall]

/-- The interior of the box. -/
def bO (m : ℕ) : Set ℂ := Ioo (-hw m) (hw m) ×ℂ Ioo 0 Hh

theorem bO_ne (m : ℕ) : Nonempty (bO m) := by
  have h := hw_mem m
  have h' := Hh_pos
  exact ⟨⟨⟨0, Hh / 2⟩, ⟨by show -hw m < 0; linarith, h.1⟩, ⟨by show 0 < Hh / 2; linarith, by show Hh / 2 < Hh; linarith⟩⟩⟩

theorem bO_cl (m : ℕ) : closure (bO m) = Icc (-hw m) (hw m) ×ℂ Icc 0 Hh := by
  have h := hw_mem m
  unfold bO
  rw [Complex.closure_reProdIm, closure_Ioo (by linarith), closure_Ioo Hh_pos.ne]

/-- A dense sequence in the box. -/
def bD (m : ℕ) : ℕ → bO m := haveI := bO_ne m; denseSeq (bO m)

theorem bD_dense (m : ℕ) : DenseRange (bD m) := haveI := bO_ne m; denseRange_denseSeq _

theorem bO_rect {m : ℕ} {ζ : ℂ} (h : ζ ∈ bO m) : ζ ∈ Wid.rect := by
  have h1 := hw_mem m
  exact ⟨abs_lt.2 ⟨by linarith [h.1.1], h.1.2.trans h1.2⟩, h.2⟩

theorem bO_rails {m : ℕ} {ζ : ℂ} (h : ζ ∈ closure (bO m)) : ζ ∈ Wid.withRails := by
  rw [bO_cl] at h
  have h1 := hw_mem m
  exact ⟨abs_lt.2 ⟨by linarith [h.1.1], h.1.2.trans_lt h1.2⟩, h.2⟩

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {n N : ℕ} {C : Z → Comparison n} {k δ B : ℝ}

/-- **Missing the excluded gates is a Borel condition.** -/
theorem meas_excl (hV : Ana V) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)
    (t : Bool) : MeasurableSet {x : V × Curve | Disjoint x.2.trace ((tallC (C x.1) δ).A t).excluded} := by
  have key : ∀ x : V × Curve, Disjoint x.2.trace ((tallC (C x.1) δ).A t).excluded ↔ ∀ p : Fin n × ℕ, ∃ l : ℕ, ∀ a b : ℕ,
      1 / ((l : ℝ) + 1) ≤ dist (x.2.rep (denseSeq I a)) (((tallC (C x.1) δ).A t).gate p.1 (bD p.2 b)) := fun x => by
    rw [Wid.N11_1Rep.excluded_eq, disjoint_iUnion_right]
    refine forall_congr' fun p => ?_
    refine miss_iff (isCompact_Icc.reProdIm isCompact_Icc) (O := bO p.2) ?_ ?_ ?_ (bD_dense p.2) x.2
    · rw [show (Icc (-(4 - 1 / ((p.2 : ℝ) + 1))) (4 - 1 / ((p.2 : ℝ) + 1)) ×ℂ Icc 0 Hh) = closure (bO p.2) from (bO_cl p.2).symm]
      exact subset_closure
    · rw [bO_cl]; exact Subset.rfl
    · refine ((tval hH hδ hC x.1 t).2.2.1 p.1).1.mono fun ζ hζ => bO_rails (m := p.2) ?_
      rw [bO_cl]; exact hζ
  have hr : Measurable Curve.rep := CurveRepMeasurable.measurable_rep
  have e : {x : V × Curve | Disjoint x.2.trace ((tallC (C x.1) δ).A t).excluded} = ⋂ p : Fin n × ℕ, ⋃ l : ℕ, ⋂ a : ℕ, ⋂ b : ℕ,
      {x | 1 / ((l : ℝ) + 1) ≤ dist (x.2.rep (denseSeq I a)) (((tallC (C x.1) δ).A t).gate p.1 (bD p.2 b))} := by
    ext x
    simp only [mem_ofPred_eq, key, mem_iInter, mem_iUnion]
  rw [e]
  refine MeasurableSet.iInter fun p => MeasurableSet.iUnion fun l => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  refine measurableSet_le measurable_const (Measurable.dist ?_ ?_)
  · exact (continuous_eval_const (F := RawCurve) (denseSeq I a)).measurable.comp (hr.comp measurable_snd)
  · exact (meas_gate hV hH hδ hC F t p.1 (bO_rect (bD p.2 b).2)).comp measurable_fst

end

end IGBlueprint.Lib.N11_4Rfc
