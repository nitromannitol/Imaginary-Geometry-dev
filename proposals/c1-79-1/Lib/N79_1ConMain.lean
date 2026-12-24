import IGBlueprint.Lib.N79_1ConStart
import IGBlueprint.Lib.N79_1ConChart
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N67_1FinClk

/-! # `StartFreeStopped` from one fact about line 1 and the force point -/

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Lib
  IGBlueprint.Lib.HalfDiscLine IGBlueprint.Lib.N79Transfer IGBlueprint.Lib.N79_1EdgeLaunch IGBlueprint.Lib.N5_2
  MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.StartFree

/-- **The open part.** Line 1 of `I` does not pass through the force point: the closed-strip map takes the force mark
of `J` to that of `I`, and a piece of the left edge around it to the left edge. -/
def StartOld (p : PairParameters) : Prop :=
  AtGrown p fun I J _ Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force : ℂ) * Complex.I) = (I.force : ℂ) * Complex.I ∧
      ∃ ρ > 0, ∀ y : ℝ, |y - J.force| < ρ → (Φc (y * Complex.I)).re = 0

/-! ## Maps of the sphere -/

def turnOut : SphereMap := atInfinity fun ζ => -Complex.I * ζ

def turnIn (a : ℝ) : SphereMap := atInfinity fun w => Complex.I * w + a

theorem translate_neg (a : ℝ) (x : Sph) : translate (a : ℂ) (translate ((-a : ℝ) : ℂ) x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
      show pt (z + ((-a : ℝ) : ℂ) + a) = pt z
      congr 1; push_cast; ring

theorem translate_inj (a : ℂ) : Function.Injective (translate a) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe w => exact absurd h (OnePoint.infty_ne_coe _)
  | coe z =>
      induction y using OnePoint.rec with
      | infty => exact absurd h (OnePoint.coe_ne_infty _)
      | coe w =>
          have h' : pt (z + a) = pt (w + a) := h
          exact congrArg pt (add_right_cancel (OnePoint.coe_injective h'))

/-! ## Windows -/

theorem window_le {I J : AnnularCut} (ho : J.outer = I.outer) (hs : I.stub.Prefix J.stub) :
    J.window ≤ I.window := by
  have ht := prefix_trace hs
  have hf : I.fill ⊆ J.fill := by
    unfold AnnularCut.fill
    exact compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 ht))
  have hr : J.region ⊆ I.region := by
    unfold AnnularCut.region
    rw [ho]; exact diff_subset_diff_right hf
  exact win_mono (preimage_mono hr)

theorem restrict_pull {U V W : Window} (hVW : points V ⊆ points W) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W)) (hm : MapsTo f (points W) (points U))
    (ha : ContinuousOn a (points W)) (h : Fld U) :
    restrictField V (pullAdd W f a h : Fld W) = pullAdd V f a h := by
  have hle : V ≤ W := fun z hz => hVW hz
  rw [← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hle,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hd hi hm ha differentiableOn_id (injOn_id _)
      (fun z hz => hVW hz) continuousOn_const]
  exact IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun z _ => rfl) (fun z _ => by simp) h

theorem pull_restrict {U D V : Window} (hDU : points D ⊆ points U) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points D))
    (ha : ContinuousOn a (points V)) (h : Fld U) :
    pullAdd V f a (restrictField D h) = pullAdd V f a h := by
  have hle : D ≤ U := fun z hz => hDU hz
  rw [← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hle,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
      (fun z hz => hDU hz) continuousOn_const hd hi hm ha]
  exact IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun z _ => rfl) (fun z _ => by simp) h

theorem points_halfDisc (c ε : ℝ) : points (halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε} :=
  IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_id.add continuous_const).norm continuous_const))

/-! ## Lines of ready words -/

theorem ae_graph {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) :
    ∀ᵐ H ∂w.field k, (graphPath k w H).start = pt 0 ∧ (graphPath k w H).trace ⊆ closure half := by
  have hpath := N14_1.pathOf_graphPath hk hw.1 (N14_1.hasLawOn_id (w.field k))
  have hreg : ∀ᵐ z ∂paired k w, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
    refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
      (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
    rw [N15_6.paired_fst hk hw.1]
    have hstart := N4_3Start.ae_start hk hw.1 (PathMeasurable.aemeasurable_path hk hw.1)
    simpa only [realPt, Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hk hw.1)
  have hFG := (N15_6.fieldGraph_graphPath hk hw.1).2
  have h' : ∀ᵐ z ∂paired k w, (graphPath k w z.2).start = pt 0 ∧ (graphPath k w z.2).trace ⊆ closure half := by
    filter_upwards [hreg, hFG] with z hz hg
    rw [hg]; exact hz
  rw [← hpath.2] at h'
  exact ae_of_ae_map hpath.1 h'

theorem read_launch {N : Nest} {k : ℝ} (hk : 0 < k) (B : Launch) (hw : B.word.ready)
    {G : Fld N.middle.inside → Curve} (hA : B.agreement N k G) :
    ∀ᵐ H ∂B.word.field k, G (B.localField N k H) = B.segment N (graphPath k B.word H) := by
  have hpath := N14_1.pathOf_graphPath hk hw.1 (N14_1.hasLawOn_id (B.word.field k))
  have hFG := (N15_6.fieldGraph_graphPath hk hw.1).2
  have h' : ∀ᵐ z ∂paired k B.word, G (B.localField N k z.2) = B.segment N (graphPath k B.word z.2) := by
    filter_upwards [hA.1, hFG] with z hz hg
    rw [hg]; exact hz
  rw [← hpath.2] at h'
  exact ae_of_ae_map hpath.1 h'

theorem exp_snd {N : Nest} {k : ℝ} (hk : 0 < k) (B : Launch) (hw : B.word.ready)
    (hm : Measurable (B.localField N k)) {G : Fld N.middle.inside → Curve} (hG : Measurable G)
    (hA : B.agreement N k G) :
    (B.experiment N k).map Prod.snd = (B.word.field k).map (B.localField N k) := by
  have hpair : Measurable fun H : HField => (G (B.localField N k H), B.localField N k H) := (hG.comp hm).prodMk hm
  have hae : (fun z : Curve × HField => (B.segment N z.1, B.localField N k z.2)) =ᵐ[paired k B.word]
      (fun H : HField => (G (B.localField N k H), B.localField N k H)) ∘ Prod.snd := by
    filter_upwards [hA.1] with z hz
    simp only [Function.comp_apply, hz]
  change ((paired k B.word).map _).map Prod.snd = _
  rw [Measure.map_congr hae, ← Measure.map_map hpair measurable_snd, N37_3.paired_snd hk hw.1,
    Measure.map_map measurable_snd hpair]
  rfl

theorem ae_line {k x θ : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (hready : (b.word k x θ).ready) :
    ∀ᵐ g ∂b.law, (graphPath k (b.word k x θ) (N79Transfer.shift k x θ g)).start = pt 0 ∧
      (graphPath k (b.word k x θ) (N79Transfer.shift k x θ g)).trace ⊆ closure half ∧
      b.line k x θ g = (graphPath k (b.word k x θ) (N79Transfer.shift k x θ g)).map (translate x) := by
  have hL := field_law hk hb x θ hready
  have h := ae_graph hk hready
  rw [← hL.1.2] at h
  filter_upwards [ae_of_ae_map hL.1.1 h] with g hg
  exact ⟨hg.1, hg.2, hL.2 g⟩

theorem through_cap_trace {c : Curve} (h0 : c.start = pt 0) {x a r : ℝ} (hx : |x + a| ≤ r) :
    ((c.map (translate x)).through (openCap a r)ᶜ).trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (a : ℂ)‖ ≤ r} := by
  have hK : IsCompact {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (a : ℂ)‖ ≤ r} := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (continuous_id.add continuous_const).norm continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (-a : ℂ)) (r := r)).subset fun ζ hζ => ?_
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact hζ.2
  refine through_trace_sub (hK.image OnePoint.continuous_coe).isClosed ?_ ?_
  · rw [IGBlueprint.Lib.N62_6Fin.start_map' (IGBlueprint.Lib.N5_2.continuous_translate _).continuousOn, h0]
    refine ⟨0 + (x : ℂ), ⟨by simp, ?_⟩, rfl⟩
    rw [zero_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  · rintro y ⟨-, hy⟩
    rw [compl_compl] at hy
    obtain ⟨ζ, hζ, rfl⟩ := hy
    exact ⟨ζ, ⟨hζ.1, hζ.2.le⟩, rfl⟩

theorem ae_trace (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) :
    ∀ᵐ h ∂I.gaussian p, ∀ c ε : ℚ, EdgeOk p I true (c,ε,I.force) →
      (Classical.epsilon (I.EdgeVersion p true c ε I.force) (I.edgeField p h c ε)).trace ⊆
        pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c:ℝ) : ℂ)‖ ≤ (ε:ℝ)} := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hF := edgeFacts_marked p I hI
  rw [ae_all_iff]; intro c; rw [ae_all_iff]; intro ε
  by_cases hok : EdgeOk p I true (c,ε,I.force)
  swap
  · exact Eventually.of_forall fun h hc => absurd hc hok
  have hok' := hok
  obtain ⟨hε, hεm, hfc, -, hready⟩ := hok'
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hmem := (edgeWords p I hp true).member c ε I.force hok
  have hV : I.EdgeVersion p true c ε I.force (Classical.epsilon (I.EdgeVersion p true c ε I.force)) :=
    Classical.epsilon_spec hmem
  set F := Classical.epsilon (I.EdgeVersion p true c ε I.force)
  have hbv := (edgeSteps_spec p I c hε').1
  have hQ : ∀ᵐ g ∂(I.edgeSteps p c ε).law, (F (restrictField (halfDisc c ε) g)).trace ⊆
      pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c:ℝ) : ℂ)‖ ≤ (ε:ℝ)} := by
    filter_upwards [hV.2, ae_line hk.1 hbv hready] with g h1 h2
    rw [h1, h2.2.2]
    refine through_cap_trace h2.1 ?_
    rw [show -I.force + (c:ℝ) = -(I.force - c) by ring, abs_neg]
    exact hfc.le
  have h := edge_ae p I hF (m := (c:ℝ)) (R := (ε:ℝ)) (ρ := 2*ε) hε' (by linarith) hεm.le _ hbv
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (I.edgeSteps p c ε).changes.finite_toSet (fun t ht htc => ?_)
    (Q := fun y => (F y).trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c:ℝ) : ℂ)‖ ≤ (ε:ℝ)}) hQ
  · exact h.mono fun g hg _ => hg
  rw [(edgeSteps_spec p I c hε').2 t htc]
  have h3 := abs_lt.1 ht
  have e : max ((c:ℝ)-2*ε) (min ((c:ℝ)+2*ε) (-t)) = -t := by
    rw [min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  rw [e]

/-! ## The charts of the edge field -/

theorem edge_data (p : PairParameters) (I : AnnularCut) (hI : I.marked) {W : Window} {c ε : ℝ}
    (hε : 2*ε < min π I.modulus) (hW : ∀ ζ ∈ points W, 0 < ζ.im ∧ ‖ζ + (c : ℂ)‖ < ε) :
    DifferentiableOn ℂ (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ)) (points W) ∧
      InjOn (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ)) (points W) ∧
      MapsTo (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ)) (points W) (points I.window) ∧
      ContinuousOn (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im - chi p.q*I.diskTurn (-Complex.I*ζ)
        + π*chi p.q/2) (points W) := by
  have h := I.chartFacts hI
  have hre : ∀ ζ : ℂ, (-Complex.I*ζ).re = ζ.im := fun ζ => by simp
  have him : ∀ ζ : ℂ, (-Complex.I*ζ).im = -ζ.re := fun ζ => by simp
  have hu : MapsTo (fun ζ => -Complex.I*ζ) (points W) I.openStrip := by
    intro ζ hζ
    have h1 := hW ζ hζ
    have h2 : ζ.im ≤ ‖ζ + (c : ℂ)‖ := by
      have := Complex.abs_im_le_norm (ζ + (c : ℂ))
      rw [Complex.add_im, Complex.ofReal_im, add_zero] at this
      exact (le_abs_self _).trans this
    have h3 := hε.trans_le (min_le_right _ _)
    change (-Complex.I*ζ).re ∈ Ioo 0 I.modulus
    rw [hre]
    exact ⟨h1.1, by linarith [norm_nonneg (ζ + (c : ℂ))]⟩
  have hud : DifferentiableOn ℂ (fun ζ => -Complex.I*ζ) (points W) := (differentiable_id.const_mul _).differentiableOn
  have hl := IGBlueprint.QLines.cut_lift hI
  refine ⟨h.diff.comp hud hu, ?_, h.maps.comp hu, ?_⟩
  · intro x hx y hy e
    have h1 := h.inj _ (hu hx) _ (hu hy) e ?_
    · exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1
    have h2 : ∀ ζ ∈ points W, |ζ.re + c| < ε := fun ζ hζ => by
      have := Complex.abs_re_le_norm (ζ + (c : ℂ))
      rw [Complex.add_re, Complex.ofReal_re] at this
      exact this.trans_lt (hW ζ hζ).2
    have a := abs_lt.1 (h2 x hx)
    have b := abs_lt.1 (h2 y hy)
    have h3 := hε.trans_le (min_le_left _ _)
    have hf : fullTurn = 2*π := rfl
    rw [him, him, hf, abs_lt]
    constructor <;> linarith [a.1, a.2, b.1, b.2, Real.pi_pos]
  · have h1 : ContinuousOn (fun ζ => I.diskLift (-Complex.I*ζ)) (points W) :=
      hl.1.1.continuousOn.comp hud.continuousOn hu
    have h2 : ContinuousOn (fun ζ => I.diskTurn (-Complex.I*ζ)) (points W) :=
      hl.2.2.2.1.1.comp hud.continuousOn hu
    exact (((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
      (continuousOn_const.mul h2)).add continuousOn_const)

theorem edgeField_eq (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε : ℝ) :
    I.edgeField p h c ε = pullAdd (halfDisc c ε) (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ))
      (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im - chi p.q*I.diskTurn (-Complex.I*ζ) + π*chi p.q/2) h := rfl

end IGBlueprint.StartFree
