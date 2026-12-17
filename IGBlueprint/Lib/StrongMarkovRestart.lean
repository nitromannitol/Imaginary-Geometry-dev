import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_1Simple
import InteractingSLE.Spec.Supplement.GW4IdentHull
import InteractingSLE.Spec.Sec6.DrivingCriterion
import InteractingSLE.Foundations.Loewner.HullFilling
import InteractingSLE.Foundations.Loewner.CapacityEstimates
import QuantumZipper.Proofs.Zipper.RegContRandom

/-!
# The restart property at a prefix stop

* `tail_eq_part`, `measurable_tailM`: on good stages the tail of the path after a valid prefix stop
  is the piece of the path after the clock time of the hitting time, a measurable function of the
  stage.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint

local notation "I" => unitInterval

/-! ### The tail as a piece -/

/-- The tail after a prefix given by a clock time is the piece after that time. -/
theorem after_part {c : Curve} (hc : 0 < N1_1.Lc c) {τ : ℝ} (hτ : τ ∈ I) :
    c.after (c.part 0 τ) = c.part τ 1 := by
  have hex : ∃ d, ∃ t ∈ I, c.part 0 t = c.part 0 τ ∧ c.part t 1 = d :=
    ⟨c.part τ 1, τ, hτ, rfl, rfl⟩
  obtain ⟨t, ht, e1, e2⟩ := Classical.epsilon_spec hex
  have hpre : ∀ {x y : ℝ}, c.part 0 x = c.part 0 y → (c.part 0 x).Prefix (c.part 0 y) :=
    fun {x y} e => ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [part_zero_one', e]⟩
  have htτ : t = τ := le_antisymm (le_of_prefix_part hc ht hτ (hpre e1))
    (le_of_prefix_part hc hτ ht (hpre e1.symm))
  show Classical.epsilon _ = _
  rw [← e2, htτ]

/-- **The tail at a prefix stop is the piece after the hitting time.** -/
theorem tail_eq_part {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt)
    (hp : a.path ∈ S.live) : S.tail a.path = a.path.part (cl a (hitE S a).toNNReal) 1 := by
  show a.path.after (S.cut a.path) = _
  rw [← segment_hitE hS ha hp, segment_eq_part ha.1 ha.2.1]
  exact after_part (Lc_path_pos ha.1 ha.2.1) (cl_mem a _)

theorem measurable_phr_at' (x : ℝ) : Measurable fun p : RawCurve => phr p x := by
  unfold phr N4_3Rep.Phi
  exact measurable_subtype_coe.comp (continuous_projIcc.measurable.comp
    ((CurveRepMeasurable.measurable_clock _).div (CurveRepMeasurable.measurable_clock 1)))

set_option maxHeartbeats 400000 in
theorem measurable_phr' : Measurable fun q : ℝ × RawCurve => phr q.2 q.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun x p => phr p x)
    (fun p => continuous_phr p) measurable_phr_at'

theorem measurable_cl_hitE {S : PrefixStop} (hS : S.Valid) :
    Measurable fun a => cl a (hitE S a).toNNReal := by
  have h1 : Measurable fun a => ((hitE S a).toNNReal : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_hitE hS).ennreal_toNNReal
  have h2 : Measurable fun a => ((hitE S a).toNNReal : ℝ) / (1 + ((hitE S a).toNNReal : ℝ)) :=
    h1.div (measurable_const.add h1)
  have e : (fun a => cl a (hitE S a).toNNReal) = (fun q : ℝ × RawCurve => phr q.2 q.1) ∘
      fun a => (((hitE S a).toNNReal : ℝ) / (1 + ((hitE S a).toNNReal : ℝ)),
        PathMeasurable.raw a) := rfl
  rw [e]
  exact Measurable.comp (β := ℝ × RawCurve) measurable_phr' (h2.prodMk PathMeasurable.measurable_raw)

/-- The measurable tail on stages. -/
def tailM (S : PrefixStop) (a : Stage) : Curve :=
  (Curve.ofRaw (PathMeasurable.raw a)).part (cl a (hitE S a).toNNReal) 1

theorem measurable_tailM {S : PrefixStop} (hS : S.Valid) : Measurable (tailM S) := by
  have e : tailM S = (Curve.ofRaw ∘ fun x : RawCurve × ℝ × ℝ => N17_2Raw.piece x.1 x.2.1 x.2.2) ∘
      fun a => ((Curve.ofRaw (PathMeasurable.raw a)).rep, cl a (hitE S a).toNNReal, (1 : ℝ)) :=
    funext fun a => N17_2Step.part_eq_piece _ _ _
  rw [e]
  exact (CurveBorel.continuous_ofRaw.comp N17_2Step.continuous_piece).measurable.comp
    ((CurveRepMeasurable.measurable_rep.comp PathMeasurable.measurable_path').prodMk
      ((measurable_cl_hitE hS).prodMk measurable_const))

/-- **(M1)** The tail is the measurable tail on good live stages. -/
theorem tailM_eq {S : PrefixStop} (hS : S.Valid) {a : Stage} (ha : a ∈ GoodSt)
    (hp : a.path ∈ S.live) : tailM S a = S.tail a.path := by
  rw [tail_eq_part hS ha hp, tailM,
    ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)]

/-! ### The zipping chart is read off the segment -/

/-- **The Loewner hull of a good stage is the filled trace.** -/
theorem hull_eq_fillH {a : Stage} (ha : a ∈ GoodSt) (s : ℝ≥0) :
    QuantumZipper.fwdHull a.toDrive.realDriver s = InteractingSLE.fillH (a.η '' Icc 0 s) := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  have hA : IsCompact (a.η '' Icc 0 s) := isCompact_Icc.image hη
  have hfill : InteractingSLE.IsFilling (QuantumZipper.fwdHull a.toDrive.realDriver s)
      (a.η '' Icc 0 s) := ha.1.1.2.2 s (by rw [ha.2.1]; exact ENNReal.coe_lt_top)
  exact (InteractingSLE.fillH_eq_iff_isFilling_of_isClosed hA.isBounded hA.isClosed
    (fun _ hz => hz.1)).1 hfill

/-- The finite trace of a segment is the trace of the stage up to that time. -/
theorem trace_segment {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    (a.segment t).trace = pt '' (a.η '' Icc 0 t) := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  have htt : (0 : ℝ) ≤ t := t.2
  have htp : (0 : ℝ) < t := ht
  let R : RawCurve := ⟨fun u => pt (a.η ((t : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hseg : a.segment t = Curve.ofRaw R := N1_2.ofFun_eq_ofRaw (q := R) fun _ => rfl
  have hrange : range R = pt '' (a.η '' Icc 0 t) := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨a.η ((t : ℝ) * u).toNNReal, ⟨_, ⟨bot_le, ?_⟩, rfl⟩, rfl⟩
      rw [Real.toNNReal_le_iff_le_coe]
      exact mul_le_of_le_one_right htt u.2.2
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨⟨(s : ℝ) / t, div_nonneg s.2 htt, (div_le_one htp).2 (NNReal.coe_le_coe.2 hs.2)⟩, ?_⟩
      show pt (a.η ((t : ℝ) * ((s : ℝ) / t)).toNNReal) = pt (a.η s)
      rw [mul_div_cancel₀ _ htp.ne', Real.toNNReal_coe]
  rw [hseg, N19_2.trace_ofRaw, hrange]

theorem finiteTrace_segment {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) :
    (a.segment t).finiteTrace = a.η '' Icc 0 t := by
  show pt ⁻¹' (a.segment t).trace = _
  rw [trace_segment ha ht]
  exact preimage_image_eq _ fun x y hxy => OnePoint.coe_injective hxy

theorem exists_part_segment {a : Stage} (ha : a ∈ GoodSt) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ u ∈ I, (a.segment t).part 0 u = a.segment s := by
  rw [segment_eq_part ha.1 ha.2.1 t, segment_eq_part ha.1 ha.2.1 s]
  exact prefix_part (cl_mem a s) (cl_mem a t) (cl_mono a hst)

/-- The filled traces of the initial pieces of a curve. -/
def pieceHull (c : Curve) (u : ℝ) : Set ℂ := InteractingSLE.fillH (c.part 0 u).finiteTrace

theorem pieceHull_mono (c : Curve) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
    pieceHull c u ⊆ pieceHull c v := by
  refine InteractingSLE.fillH_mono (preimage_mono ?_)
  rw [N15_1.trace_part c le_rfl hu.1 hu.2, N15_1.trace_part c le_rfl hv.1 hv.2]
  exact image_mono (Icc_subset_Icc_right huv)

theorem hull_eq_pieceHull {a : Stage} (ha : a ∈ GoodSt) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    ∃ u ∈ I, QuantumZipper.fwdHull a.toDrive.realDriver s = pieceHull (a.segment t) u := by
  obtain ⟨u, hu, e⟩ := exists_part_segment ha hst
  exact ⟨u, hu, by rw [hull_eq_fillH ha s, ← finiteTrace_segment ha hs, ← e]; rfl⟩

theorem continuous_realDriver {a : Stage} (ha : a ∈ GoodSt) : Continuous a.toDrive.realDriver :=
  ha.2.2.1.1.comp continuous_real_toNNReal

theorem realDriver_zero {a : Stage} (ha : a ∈ GoodSt) : a.toDrive.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]
  exact ha.2.2.2

/-- **The segment determines its time and the driver up to it.** -/
theorem driver_eq_of_segment {a a' : Stage} (ha : a ∈ GoodSt) (ha' : a' ∈ GoodSt) {t t' : ℝ≥0}
    (ht : 0 < t) (ht' : 0 < t') (h : a.segment t = a'.segment t') :
    t = t' ∧ EqOn a.toDrive.realDriver a'.toDrive.realDriver (Icc 0 t) := by
  have hW := continuous_realDriver ha
  have hW' := continuous_realDriver ha'
  have hKK : QuantumZipper.fwdHull a.toDrive.realDriver t =
      QuantumZipper.fwdHull a'.toDrive.realDriver t' := by
    rw [hull_eq_fillH ha, hull_eq_fillH ha', ← finiteTrace_segment ha ht,
      ← finiteTrace_segment ha' ht', h]
  have htt : t = t' := by
    have e := InteractingSLE.HPHull.hcap_congr
      (A := ⟨_, InteractingSLE.isHPHull_fwdHull hW t.2⟩)
      (B := ⟨_, InteractingSLE.isHPHull_fwdHull hW' t'.2⟩) hKK
    rw [InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hW t.2,
      InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hW' t'.2] at e
    have e' := mul_left_cancel₀ (two_ne_zero (α := ℝ)) e
    exact NNReal.eq e'
  subst htt
  refine ⟨rfl, InteractingSLE.Sec6.eqOn_of_fwdHull_eq hW hW' (realDriver_zero ha)
    (realDriver_zero ha') t.2 fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with h0 | h0
  · subst h0
    rw [QuantumZipper.RS.fwdHull_zero_eq_empty hW, QuantumZipper.RS.fwdHull_zero_eq_empty hW']
  · have hs' : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    have hpos : 0 < s.toNNReal := Real.toNNReal_pos.2 h0
    have hle : s.toNNReal ≤ t := by rw [← NNReal.coe_le_coe, hs']; exact hs.2
    obtain ⟨u₁, hu₁, e₁⟩ := hull_eq_pieceHull ha hpos hle
    obtain ⟨u₂, hu₂, e₂⟩ := hull_eq_pieceHull ha' hpos hle
    rw [← h] at e₂
    rw [← hs']
    rcases le_total u₁ u₂ with h12 | h12
    · refine InteractingSLE.Theorem14.GW4Ident.fwdHull_eq_of_subset hW hW' (s.toNNReal).2 ?_
      exact (e₁.le.trans (pieceHull_mono _ hu₁ hu₂ h12)).trans e₂.ge
    · refine (InteractingSLE.Theorem14.GW4Ident.fwdHull_eq_of_subset hW' hW (s.toNNReal).2 ?_).symm
      exact (e₂.le.trans (pieceHull_mono _ hu₂ hu₁ h12)).trans e₁.ge

theorem uzChart_congr {W W' : ℝ → ℝ} {t : ℝ}
    (h : EqOn (QuantumZipper.fwdMapInv W t) (QuantumZipper.fwdMapInv W' t) QuantumZipper.H) :
    N6_3Inv.uzChart W t = N6_3Inv.uzChart W' t := by
  have e : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv W t) =
      extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv W' t) := by
    funext z
    simp only [extendFrom, limUnder]
    rw [Filter.map_congr (eventuallyEq_nhdsWithin_of_eqOn h)]
  unfold N6_3Inv.uzChart
  rw [e]

/-- **The zipping chart is read off the segment**: two good stages with the same segment have the
same zipping chart on the closed upper half. -/
theorem zipChart_eqOn_of_segment {a a' : Stage} (ha : a ∈ GoodSt) (ha' : a' ∈ GoodSt)
    {t t' : ℝ≥0} (ht : 0 < t) (ht' : 0 < t') (h : a.segment t = a'.segment t') :
    t = t' ∧ EqOn (a.zipChart t) (a'.zipChart t') (closure half) := by
  obtain ⟨rfl, hE⟩ := driver_eq_of_segment ha ha' ht ht' h
  refine ⟨rfl, fun p hp => ?_⟩
  have hW := continuous_realDriver ha
  have hW' := continuous_realDriver ha'
  have hinv := QuantumZipper.RegCont.fwdMapInv_congr hW (realDriver_zero ha) hW'
    (realDriver_zero ha') hE (show (t : ℝ) ∈ Icc 0 (t : ℝ) from ⟨t.2, le_rfl⟩)
  rw [← N6_3.foldChart_of_mem (a.zipChart t) hp, ← N6_3.foldChart_of_mem (a'.zipChart t) hp,
    N6_3.foldChart_zipChart ha.2.2.1.1 ha.2.2.2 ha.1 ha.2.1 ht,
    N6_3.foldChart_zipChart ha'.2.2.1.1 ha'.2.2.2 ha'.1 ha'.2.1 ht, uzChart_congr hinv]

open IGBlueprint.Lib.N4_3Rep in
/-- **The restarted path of a good stage lies in the closed upper half.** -/
theorem rpath_trace (w : Word) {a : Stage} (ha : a ∈ ContStage) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    (rpathAt w (fun _ => t) a).trace ⊆ closure half := by
  have hW : Continuous a.W := ha.1
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hend : Tendsto (fun s => pt (a.η s)) atTop (𝓝 pole) := by
    have h := PathMeasurable.tendsto_end hg
    simpa [Stage.endPoint, hl] using h
  obtain ⟨η₂, hη₂, htr₂, heq, h0⟩ :=
    InteractingSLE.Supp8.GB8.exists_restart_trace hW hw0 hγ (norm_tendsto_of_pole hend) t
  set b := N2_1.Ψ w (cSh w (fun _ => t) a)
  obtain ⟨hbW, hbl⟩ := Ψ_cSh w t ha hl
  have hv : Continuous (InteractingSLE.Sec7.shiftNN a.W t) :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hv0 := InteractingSLE.Sec7.shiftNN_zero a.W t
  have hct := ctrace_eq hv hv0 hη₂ hbW hbl
  have hSg := generated_mkStage hv hv0 hη₂ htr₂ hbW hbl
  have hSgood := PathMeasurable.good_of_generated hSg
  set S := N61_1.mkStage b
  have hSl : S.life = ⊤ := hbl
  have hSη : S.η = η₂ := hct
  set P₂ := PathMeasurable.raw S
  have hP₂ : ∀ u, P₂ u ∈ closure half := fun u => by
    rw [PathMeasurable.raw_apply, if_pos hSgood]
    show (if (u : ℝ) < 1 then _ else S.endPoint) ∈ closure half
    split_ifs
    · rw [hSη]
      exact pt_mem_closure_half'
        (InteractingSLE.Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη₂ hv.continuousOn hv0 _)
    · simp only [Stage.endPoint, hSl, if_true]
      exact N1_1.pole_mem_closure_half
  have e1 : rpathAt w (fun _ => t) a = Curve.ofRaw P₂ := rfl
  rw [e1, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  exact hP₂ u

/-- Maps agreeing on the closed upper half read a curve there alike. -/
theorem map_congr_half {f g : SphereMap} (h : EqOn f g (closure half)) {c : Curve}
    (hc : c.trace ⊆ closure half) : c.map f = c.map g :=
  N6_3.ofFun_congr fun u hu => h (hc ⟨u, hu, rfl⟩)

end IGBlueprint.Lib.StrongMarkov
