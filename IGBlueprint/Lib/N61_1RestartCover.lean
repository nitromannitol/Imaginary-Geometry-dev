import IGBlueprint.Lib.N61_1LateCut

/-! A strict record before the terminal hit transfers to the raw restarted
path with the full avoidance of nonzero marks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open QuantumZipper.RS (shiftDrive)
open IGBlueprint.Lib.StageMarkov

variable {a : Stage} {s : Side} {x : ℝ} {w : Word} {T t : ℝ≥0}

theorem before_raw {A : Curve} {r m : ℝ} (hs : skips A s r x)
    (hm : realPt m ∈ A.run '' Icc (0 : ℝ) r) (hne : m ≠ x) :
    realPt m ∈ preVisit A.rep (realPt x) := by
  obtain ⟨v,hv,hv'⟩ := hm
  obtain ⟨hr,he,-,y,hy,hmax⟩ := hs
  have hv1 : v ∈ unitInterval := ⟨hv.1,hv.2.trans hr.2⟩
  have hvlt : v < r := hv.2.lt_of_ne fun heq =>
    hne (realPt_injective (hv'.symm.trans (heq.symm ▸ he)))
  refine ⟨⟨v,hv1⟩,?_,?_⟩
  · rwa [run_of_mem hv1] at hv'
  · intro u hu h
    refine (not_le.mpr hy) (hmax x ⟨u,⟨u.2.1,lt_of_le_of_lt hu hvlt⟩,?_⟩)
    rw [run_of_mem u.2]
    exact h

theorem avoid_in_raw (hg : a ∈ PathMeasurable.good) (hl : a.life = ⊤)
    {r m : ℝ} (hs : skips (Curve.ofRaw (PathMeasurable.raw a)) s r x)
    (hT : a.η T = (x : ℂ)) (hm : ∀ u ≤ T, a.η u ≠ (m : ℂ)) :
    realPt m ∉ (Curve.ofRaw (PathMeasurable.raw a)).run '' Icc (0 : ℝ) r := by
  intro h
  have hpre := before_raw hs h (fun he => hm T le_rfl (he.symm ▸ hT))
  rw [preVisit_eq (N17_2Rev.matchCost_rep_ofRaw _)] at hpre
  obtain ⟨u,hu,hbefore⟩ := hpre
  obtain ⟨hu1,hval⟩ := raw_eq_realPt hg hl hu
  rcases le_total (((u : ℝ) / (1 - u)).toNNReal) T with ht|ht
  · exact hm _ ht hval
  · apply hbefore (uOf T) (uOf_le hu1 ht)
    simp only [raw_lt hg (uOf_lt T),uOf_time,hT,realPt]

theorem restart_skip_cover (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) (htr : a.toDrive.transports w)
    (hs : SkipT a.η s x) (hm : x ∉ w.marks) :
    ∃ q : ℚ, let t := (q : ℝ).toNNReal
      0 < t ∧ x ∈ alive a.toDrive.realDriver t ∧ ∃ r : ℝ,
        skips (rpath w t a) s r (bmap a.toDrive.realDriver t x) ∧
        ∀ z ∈ (a.reword w t).marks, z ≠ 0 →
          realPt z ∉ (rpath w t a).run '' Icc (0 : ℝ) r := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := hl ▸ hg.1
  have hc : Continuous a.η := continuousOn_univ.mp
    (hγ.2.1.mono fun u _ => show (u : ℝ≥0∞) ≤ ⊤ from le_top)
  let T := sInf {v : ℝ≥0 | a.η v = (x : ℂ)}
  have hT : a.η T = (x : ℂ) :=
    (isClosed_eq hc continuous_const).csInf_mem hs.2.1 (OrderBot.bddBelow _)
  have hfirst (u : ℝ≥0) (hu : u < T) : a.η u ≠ (x : ℂ) := fun he =>
    (not_le.mpr hu) (csInf_le (OrderBot.bddBelow _) (show u ∈ {v | a.η v = (x : ℂ)} from he))
  obtain ⟨y,hy,hprev⟩ := hs.2.2
  have hbefore : ∀ u < T, ∀ z : ℝ, a.η u = z → s.sign * z ≤ y :=
    fun u hu => hprev u (fun v hv => hfirst v (hv.trans_lt hu))
  obtain ⟨q,hq,ht,haway⟩ := late_rational_cut hγ hT (s := s) hs.1 hy hm
  let t := (q : ℝ).toNNReal
  let W := a.toDrive.realDriver
  let η' : ℝ≥0 → ℂ := fun u => InteractingSLE.loewnerTip (shiftDrive W t) u
  have hh : x ∈ alive W t ∧ SkipT η' s (bmap W t x) := by
    cases s with
    | left => exact skipT_restart_left hW hw0 hg hl hs hT hfirst ht
    | right => exact skipT_restart_right hW hw0 hg hl hs hT hfirst ht
  refine ⟨q,hq,hh.1,?_⟩
  have hcW : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero,hw0]
  have hη : InteractingSLE.IsLoewnerTrace W (fun v : ℝ => a.η v.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hhit : η' (T - t) = ((bmap W t x : ℝ) : ℂ) := by
    obtain ⟨v,hv⟩ := hh.1
    have hreal : QuantumZipper.fwdMap W t (x : ℂ) = ((bmap W t x : ℝ) : ℂ) :=
      Complex.ext (by simp [bmap]) (by
        rw [InteractingSLE.ZhanGT4.fwdMap_real_im hcW hv ⟨t.coe_nonneg,le_rfl⟩]; simp)
    rw [← hreal,InteractingSLE.fwdMap_eq_of_isForwardSol hcW hv ⟨t.coe_nonneg,le_rfl⟩]
    refine N15_3.tip_eq_of_hit hη hcW hW0 t.coe_nonneg (NNReal.coe_nonneg (T - t)) hv ?_
    rw [NNReal.coe_sub ht.le,add_sub_cancel,Real.toNNReal_coe,hT]
  obtain ⟨b,hb,hbl,hb0,hr,hbη⟩ := N15_3.rpath_stage (w := w) (t := t) hW hV hw0 hg hl
  have hs' : SkipT b.η s (bmap W t x) := hbη.symm ▸ hh.2
  obtain ⟨r,hskip⟩ := skips_of_skipT hb hbl hb0 hs'
  refine ⟨r,?_,?_⟩
  · rw [hr]; exact hskip
  · intro z hz hne
    rw [hr]
    refine avoid_in_raw hb hbl hskip (T := T - t) ?_ ?_
    · rw [hbη]; exact hhit
    · rw [hbη]
      exact shifted_misses_marks hγ hW hw0 hl htr hbefore ht haway hz hne

end IGBlueprint.Lib.N61_1
