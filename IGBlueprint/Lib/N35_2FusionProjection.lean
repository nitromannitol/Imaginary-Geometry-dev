import IGBlueprint.Lib.N35_2CoincidentField
import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.N21_1PairStrongRecovery

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneRad
open InteractingSLE.Sec2.Assembly (enc)

/-- Borel version of the labelled expansion on continuous paths. -/
def expandFusion (a : CircleWord) (r : Radial) := expandCoincident a (decodeRadial (encodeRadial r))

theorem measurable_expandFusion (a : CircleWord) : Measurable (expandFusion a) :=
  (measurable_expandCoincident_decode a).comp measurable_encodeRadial

theorem expandFusion_eq (a : CircleWord) {r : Radial} (hc : r ∈ IGBlueprint.Lib.RadTransfer.Cont) :
    expandFusion a r = expandCoincident a r := by simp [expandFusion,decodeRadial_encode hc]

/-- Collapse a nonempty coincident word to a single normalized passive mark. -/
def collapseFusion (a : CircleWord) (j : a.Idx) (r : Radial) :=
  let z := decodeRadial (encodeRadial r)
  Radial.mk z.W (fun i t => if i=0 then z.V j.val t+a.offset j else 0) z.life

theorem measurable_collapseFusion (a : CircleWord) (j : a.Idx) : Measurable (collapseFusion a j) := by
  let f (c : RadialCode) : Radial :=
    ⟨(decodeRadial c).W,fun i t => if i=0 then (decodeRadial c).V j.val t+a.offset j else 0,(decodeRadial c).life⟩
  have hf : Measurable f := by
    apply measurable_comap_iff.2
    have hc (c : RadialCode) : decide (Continuous (f c).W ∧ ∀ i, Continuous ((f c).V i)) = true := by
      apply decide_eq_true
      refine ⟨(decodeRadial_continuous c).1,fun i => ?_⟩
      by_cases hi : i=0
      · simp only [f,hi,if_true]
        exact ((decodeRadial_continuous c).2 j.val).add continuous_const
      · simpa [f,hi] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))
    change Measurable (fun c : RadialCode => ((f c).W,(f c).V,(f c).life,decide (Continuous (f c).W ∧ ∀ i, Continuous ((f c).V i))))
    simp only [hc]
    refine (measurable_decodeAngle.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => ?_).prodMk (measurable_snd.snd.prodMk measurable_const))
    apply Measurable.of_eval
    intro t
    by_cases hi : i=0
    · simp only [f,hi,if_true]
      exact ((measurable_pi_apply t).comp (measurable_decodeAngle.comp ((measurable_pi_apply j.val).comp measurable_snd.fst))).add_const (a.offset j)
    · simp [f,hi]
  exact hf.comp measurable_encodeRadial

/-- Adding the zero-weight geometric mark is a Borel function of the
driver when the original word is empty. -/
theorem empty_fusion_inverse {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.data.length = 0) :
    ∃ F : Radial → Radial, Measurable F ∧
      ∀ᵐ r ∂radial q μ (fusedWord a), F (expandFusion a r) = r := by
  have hρ : a.total = 0 := by
    unfold CircleWord.total
    haveI : IsEmpty a.Idx := ⟨fun i => by have h := i.isLt; omega⟩
    simp
  have hgap (i : (fusedWord a).Idx) : (fusedWord a).gap i = 0 := by
    change (CircleWord.one a.w a.w a.total).gap i = 0
    unfold CircleWord.gap
    rw [one_v,one_offset]
    simp [CircleWord.one]
  have hord : (fusedWord a).ordered := ⟨fun i j _ => by rw [hgap i,hgap j],fun i => by rw [hgap i]; exact ⟨le_rfl,by positivity⟩⟩
  have hkill : ¬(fusedWord a).killed := by
    have h := IGBlueprint.Lib.N21_1.one_not_killed a.w 0 a.total (by rw [hρ]; norm_num)
    simpa [fusedWord] using h
  obtain ⟨P,hP,G,X,hX,hXc,hLaw⟩ := exists_radialCode_experiment (μ := μ) hq hord hkill
  letI := hP
  obtain ⟨g,hg,hread,_⟩ := exists_canonical_radial_read hq hX.2.2.1 continuous_codeNoise codeNoise_zero hX.2.2.2.1 hX.2.1 hX.2.2.2.2
  let noise (r : Radial) (t : ℝ≥0) := (r.W t-a.w-q*μ*t)/Real.sqrt q
  let F (r : Radial) := decodeRadial (g (enc (noise r)))
  have hnoise : Measurable noise := Measurable.of_eval fun t =>
    (((IGBlueprint.Lib.RadTransfer.measurable_W t).sub_const a.w).sub_const (q*μ*t)).div_const (Real.sqrt q)
  refine ⟨F,measurable_decodeRadial.comp (hg.comp (IGBlueprint.Lib.OneStrong.measurable_enc.comp hnoise)),?_⟩
  rw [←hLaw]
  apply ae_radial_of_experiment hX.2.1 hXc
  filter_upwards [hread,hX.2.2.2.2] with x hx hs
  have hzero (i : (fusedWord a).Idx) : (fusedWord a).ρ i = 0 := by change (CircleWord.one a.w a.w a.total).ρ i = 0; rw [one_ρ,hρ]
  have he : noise (expandFusion a (X x)) = (codeNoise · x) := by
    funext t
    rw [expandFusion_eq a (hXc x)]
    have hw := (hs.2 t (by have hh := life_eq_top_of_solves (by rw [hρ]; norm_num : -2 < a.total) (show (X x).solves q μ (.one a.w a.w a.total) (codeNoise · x) from hs); simp [hh])).2.2.2
    simp only [hzero,zero_mul,Finset.sum_const_zero,zero_div,sub_zero] at hw
    change ((X x).W t-a.w-q*μ*t)/Real.sqrt q = _
    rw [hw]
    change (a.w+Real.sqrt q*codeNoise t x+q*μ*t-a.w-q*μ*t)/Real.sqrt q = _
    field_simp [Real.sqrt_ne_zero'.2 hq]
    ring
  simp only [F,he,hx,decodeRadial_encode (hXc x)]

end IGBlueprint.Lib.N35_2
