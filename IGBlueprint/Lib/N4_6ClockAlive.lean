import IGBlueprint.Lib.N4_6LandingDensity

/-! The actual canonical clock of an alive simple stage preserves the
orientation of capacity time and the excursion ending condition. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ClockAlive

open IGBlueprint IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N1_1 IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6LandingDensity
open IGBlueprint.Lib.N4_5ZF (par raw_par)
open IGBlueprint.Lib.N2_8

/-- The canonical parameter of a capacity cut yields its actual tip. -/
theorem run_cl_eq {a : Stage} (hg : a.generated) (hL : 0 < Curve.clock (raw a) 1) (t : ℝ≥0) :
    a.path.run (cl a t) = pt (a.η t) := by
  have he : projIcc 0 1 zero_le_one ((t : ℝ)/(1+t)) = par t := projIcc_of_mem zero_le_one (par t).2
  rw [cl,phr,he,N1_2.run_eq_rep,path_eq_raw (good_of_generated hg),rep_ofRaw_Phi hL,raw_par hg]

/-- Capacity is strictly ordered by the canonical clock on the alive part of
a simple stage. -/
theorem cl_strict {a : Stage} (hg : a.generated) (hs : SimpleStage a)
    (hL : 0 < Curve.clock (raw a) 1) : StrictMonoOn (cl a) {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} := by
  intro u hu v hv huv
  refine lt_of_le_of_ne (cl_mono a huv.le) ?_
  intro he
  have hη : a.η u = a.η v := OnePoint.coe_injective ((run_cl_eq hg hL u).symm.trans
    (congrArg a.path.run he |>.trans (run_cl_eq hg hL v)))
  exact huv.ne (hs.1 hu hv hη)

/-- An alive capacity time has a proper canonical curve parameter. -/
theorem cl_lt_one {a : Stage} (hg : a.generated) (hs : SimpleStage a)
    (hL : 0 < Curve.clock (raw a) 1) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) : cl a t < 1 := by
  obtain ⟨r,htr,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  exact (cl_strict hg hs hL ht hr (ENNReal.coe_lt_coe.1 htr)).trans_le (cl_mem a r).2

/-- Every genuine real visit preceded by a real-avoiding interval in the
canonical curve clock is an actual capacity landing end. -/
theorem landingEnd_of_clock {a : Stage} {w : Word} {s : Side} {v : ℝ}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hl : 0 < a.life)
    (hs : SimpleStage a) {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (ht : t < 1)
    {x : ℝ} (htip : a.path.run t = realPt x) (hx : x ∈ s.ray) (hmark : x ∉ w.marks)
    (hcum : w.cum s |x| = v) (havoid : ∀ q ∈ Ioo u t, a.path.run q ∈ half) :
    ∃ τ : ℝ≥0, cl a τ = t ∧ a.landingEnd w s v τ := by
  have hL := clock_raw_pos_alive hg hW h0 hl
  obtain ⟨b,hb,hcb,-⟩ := exists_alive_time_of_run hg hW h0 hl ⟨hu,hut.trans ht⟩
  obtain ⟨τ,hτ,hcτ,hητ⟩ := exists_alive_time_of_run hg hW h0 hl ⟨hu.trans hut.le,ht⟩
  have hbτ : b < τ := by
    by_contra! h
    have hh := cl_mono a h
    rw [hcτ,hcb] at hh
    exact hut.not_ge hh
  have hreal : a.η τ = (x : ℂ) := OnePoint.coe_injective (hητ.symm.trans htip)
  have him : (a.η τ).im = 0 := by rw [hreal]; simp
  obtain ⟨s',hrec⟩ := hs.2.1 τ (zero_le.trans_lt hbτ) hτ him
  have hss : s' = s := by
    have hside := hrec.2.1
    rw [hreal,Complex.ofReal_re] at hside
    cases s <;> cases s' <;> simp [Side.ray,Side.sign] at hside hx ⊢ <;> linarith
  subst s'
  refine ⟨τ,hcτ,hτ,hrec,by rwa [hreal,Complex.ofReal_re],by rwa [hreal,Complex.ofReal_re],b,hbτ,?_⟩
  intro r hr
  have hrL : (r : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hr.2.le).trans_lt hτ
  have hr1 := cl_strict hg hs hL hb hrL hr.1
  have hr2 := cl_strict hg hs hL hrL hτ hr.2
  rw [hcb] at hr1
  rw [hcτ] at hr2
  obtain ⟨z,hz,hze⟩ := havoid (cl a r) ⟨hr1,hr2⟩
  have he : a.η r = z := OnePoint.coe_injective ((run_cl_eq hg hL r).symm.trans hze.symm)
  rw [he]
  exact ne_of_gt hz

/-- Every nonempty interval in the proper canonical curve clock contains an
interior tip. -/
theorem exists_interior_clock {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : 0 < a.life) (hs : SimpleStage a) {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (ht : t < 1) :
    ∃ q ∈ Ioo u t, a.path.run q ∈ half := by
  have hL := clock_raw_pos_alive hg hW h0 hl
  obtain ⟨b,hb,hcb,-⟩ := exists_alive_time_of_run hg hW h0 hl ⟨hu,hut.trans ht⟩
  obtain ⟨τ,hτ,hcτ,-⟩ := exists_alive_time_of_run hg hW h0 hl ⟨hu.trans hut.le,ht⟩
  have hbτ : b < τ := by
    by_contra! h
    have hh := cl_mono a h
    rw [hcτ,hcb] at hh
    exact hut.not_ge hh
  obtain ⟨r,hr,hH⟩ := IGBlueprint.Lib.N4_6LiftDense.exists_interior_between hg hW h0 hbτ hτ
  have hrL : (r : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hr.2.le).trans_lt hτ
  refine ⟨cl a r,⟨?_,?_⟩,?_⟩
  · rw [← hcb]; exact cl_strict hg hs hL hb hrL hr.1
  · rw [← hcτ]; exact cl_strict hg hs hL hrL hτ hr.2
  · rw [run_cl_eq hg hL r]
    exact ⟨_,hH,rfl⟩

end IGBlueprint.Lib.N4_6ClockAlive
