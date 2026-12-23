import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N2_3Graph
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N39_2FinMeas
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N4_5ZY
import IGBlueprint.Lib.N47_3FinCrv

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real

/-!
# One jointly Borel reader of the lines of all boundary data in a half disc

For fixed data the line up to its first exit from a half disc is a function of the field in that half disc.
Here one Borel function of the boundary word, the starting point, the height and the code of the field
does it for all boundary data at once. This is the measurability behind the piece `EdgeBorel` of node 79.1.
-/

namespace IGBlueprint.Lib.EdgeRead

noncomputable section

/-- The half disc of radius `ε` about the point `-c` of the real line. -/
def disc (c ε : ℝ) : Window := win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε}

/-- The set at which the line in the half disc is stopped. -/
def rim (c ε : ℝ) : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ+c‖ < ε})ᶜ

/-- For fixed data the stopped line is a Borel function of the field in the half disc. -/
def LineReader (k : ℝ) : Prop :=
  ∀ b : Steps, b.valid → ∀ x θ c ε : ℝ, (b.word k x θ).ready → |x+c| < ε →
    ∃ F : Fld (disc c ε) → Curve, Measurable F ∧
      ∀ᵐ h ∂b.law, F (restrictField (disc c ε) h) = (b.line k x θ h).through (rim c ε)

/-- The field seen from the starting point: translated to `x`, with the height `a` removed. -/
def back (x a : ℝ) (H : HField) : HField := pullAdd hWin (fun z => z - (x : ℂ)) (fun _ => -a) H

theorem measurable_back : Measurable fun p : HField × (ℝ × ℝ) => back p.2.1 p.2.2 p.1 := by
  have h := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin)
    (f := fun (q : ℝ × ℝ) (z : ℂ) => z - (q.1 : ℂ)) (g := fun (q : ℝ × ℝ) (_ : ℂ) => -q.2)
    (fun _ => differentiableOn_id.sub (differentiableOn_const _))
    (fun q z₁ _ z₂ _ h => by simpa using h)
    (fun q z hz => by
      show 0 < (z - (q.1 : ℂ)).im
      simpa using (show (0 : ℝ) < z.im from hz))
    (fun z _ => (continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).measurable)
    (fun _ => continuousOn_const)
    (fun _ _ => measurable_snd.neg)
  exact h

theorem back_translate (x a : ℝ) (h : HField) :
    back x a (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => a) h) = h := by
  have h1 : MapsTo (fun z : ℂ => z + (x : ℂ)) (points hWin) (points hWin) := fun z hz => by
    change z ∈ hWin at hz
    show z + (x : ℂ) ∈ hWin
    change 0 < z.im at hz
    change 0 < (z + (x : ℂ)).im
    simpa using hz
  have h2 : MapsTo (fun z : ℂ => z - (x : ℂ)) (points hWin) (points hWin) := fun z hz => by
    change z ∈ hWin at hz
    show z - (x : ℂ) ∈ hWin
    change 0 < z.im at hz
    change 0 < (z - (x : ℂ)).im
    simpa using hz
  rw [back, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp
    (f := fun z : ℂ => z + (x : ℂ)) (g := fun z : ℂ => z - (x : ℂ)) (a := fun _ => a) (b := fun _ => -a)
    (differentiableOn_id.add (differentiableOn_const _)) (fun z₁ _ z₂ _ h => add_right_cancel h) h1
    continuousOn_const (differentiableOn_id.sub (differentiableOn_const _))
    (fun z₁ _ z₂ _ h => by simpa using h) h2 continuousOn_const]
  have e1 : ((fun z : ℂ => z + (x : ℂ)) ∘ fun z => z - (x : ℂ)) = fun z => z := by
    funext z
    simp
  have e2 : (fun _ : ℂ => a + -a) = fun _ => (0 : ℝ) := by
    funext z
    ring
  rw [e1, e2]
  exact (IGBlueprint.Lib.N37_3.pullAdd_id le_rfl (fun _ => 0) (fun _ => rfl) h).trans
    (IGBlueprint.Lib.N21_2.restrictField_self h)

theorem measurable_stop {X : Type*} [MeasurableSpace X] {x : X → ℂ} {u : X → Curve}
    (hx : Measurable x) (hu : Measurable u) {B : Set Sph} (hB : IsClosed B) :
    Measurable fun a => ((u a).map (translate (x a))).through B := by
  have h : Measurable fun a => (u a).map (translate (x a)) :=
    IGBlueprint.Lib.N39_2Fin.measurable_map_tr.comp (hx.prodMk hu)
  exact (IGBlueprint.Lib.N2_9.measurable_through hB).comp h

/-- The code of the field seen from the starting point, in the half disc. -/
def readF (D : Window) (θ : Word × (ℝ × ℝ)) (H : HField) : N79_1Field.Code :=
  N79_1Field.code D (restrictField D (back θ.2.1 θ.2.2 H))

theorem measurable_readF {D : Window} (hDH : D ≤ hWin) : Measurable (Function.uncurry (readF D)) := by
  have h1 : Measurable fun q : (Word × (ℝ × ℝ)) × HField => back q.1.2.1 q.1.2.2 q.2 :=
    measurable_back.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h2 : Measurable fun H : HField => N79_1Field.code D (restrictField D H) :=
    (N79_1Field.measurable_code D).comp (IGBlueprint.Lib.N2_3R.measurable_restrictField hDH)
  exact h2.comp h1

/-- The stopped line read from the translated field. `Un` is the uniform graph. -/
def readG (Un : (ℝ × Word) × HField → Curve) (k : ℝ) (B : Set Sph) (θ : Word × (ℝ × ℝ))
    (H : HField) : Curve :=
  ((Un ((k, θ.1), H)).map (translate (θ.2.1 : ℂ))).through B

theorem measurable_readG {Un : (ℝ × Word) × HField → Curve} (hU : Measurable Un) (k : ℝ)
    {B : Set Sph} (hB : IsClosed B) : Measurable (Function.uncurry (readG Un k B)) := by
  have h1 : Measurable fun q : (Word × (ℝ × ℝ)) × HField => Un ((k, q.1.1), q.2) :=
    hU.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have h0 : Measurable fun q : (Word × (ℝ × ℝ)) × HField => ((q.1.2.1 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  exact measurable_stop h0 h1 hB

/-- The field translated to the starting point, with the height removed: a field with the word data whose
graph is the line of the half-plane field. -/
theorem exists_shifted {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    (hready : (b.word k x θ).ready) :
    ∃ H : HField → HField, HasLawOn b.law H ((b.word k x θ).field k) ∧
      (∀ h, back x (θ * chi k) (H h) = h) ∧
      ∀ h, b.line k x θ h = (graphPath k (b.word k x θ) (H h)).map (translate (x : ℂ)) := by
  set w := b.word k x θ with hw
  have hbprob : IsProbabilityMeasure b.law := IGBlueprint.Lib.N43_3Fin.prob_steps hb
  have hgff : InteractingSLE.IsGFFWithBoundaryData b.law id b.value b.changes := by
    refine ⟨measurable_id, fun u₀ hu₀ => ?_⟩
    have he : EqOn u₀ b.mean QuantumZipper.H :=
      InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension b.changes.finite_toSet
        (IGBlueprint.Lib.N25_6Fin.mean_spec hb) hu₀
    have h := (IGBlueprint.Lib.N25_2.gff_gffLaw IGBlueprint.Lib.N7_1F.hWin_adm
      (IGBlueprint.Lib.N43_3Fin.mean_loc hb)).2.2
    have e : (fun φ (f : HField) => f φ - ∫ z, u₀ z * φ z) =
        fun φ (f : HField) => f φ - ∫ z, b.mean z * φ z := by
      funext φ f
      rw [IGBlueprint.Lib.N7_1F.integral_congr_H he φ]
    show LQGMetric.IsZBGFFProcess _ (fun φ (f : HField) => f φ - ∫ z, u₀ z * φ z) b.law
    rw [e]
    exact h
  obtain ⟨η, ζ, hFl⟩ := IGBlueprint.Lib.N7_1L.exists_isFlowLine_pos hk hb (x := x) (θ := θ) hgff
  obtain ⟨H, hT, -, hP⟩ := IGBlueprint.Lib.N5_2Fin.flow_path hk hFl
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hH : ∀ h, H h = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h := fun h =>
    IGBlueprint.Lib.N5_2.translate_eq_pullAdd (hT h)
  have hlaw : HasLawOn b.law H (w.field k) := by
    refine ⟨(measurable_snd.aemeasurable.comp_aemeasurable hP.1), ?_⟩
    rw [← IGBlueprint.Lib.N37_3.paired_snd hk (show w.ordered from hready.1), ← hP.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
    rfl
  refine ⟨H, hlaw, fun h => ?_, fun h => ?_⟩
  · rw [hH h, back_translate]
  · rw [hH h]
    rfl

/-- The stopped line of the reader stays in the closed half disc, so it never meets infinity. -/
theorem trace_stopped {k : ℝ} (hk : 0 < k) (hk4 : ordinary k) {b : Steps} (hb : b.valid) (x θ c ε : ℝ)
    (hready : (b.word k x θ).ready) (hx : |x+c| < ε) :
    ∀ᵐ h ∂b.law, ((b.line k x θ h).through (rim c ε)).trace ⊆
      pt '' Metric.closedBall (-(c : ℂ)) ε := by
  obtain ⟨H, hlaw, -, hline⟩ := exists_shifted hk hb x θ hready
  set w := b.word k x θ with hw
  have hbprob : IsProbabilityMeasure b.law := IGBlueprint.Lib.N43_3Fin.prob_steps hb
  have hreg : ∀ᵐ Y ∂w.field k, (graphPath k w Y).run 0 = pt 0 := by
    have hw' : w.ordered := hready.1
    have hpath := IGBlueprint.Lib.N14_1.pathOf_graphPath hk hw'
      (IGBlueprint.Lib.N14_1.hasLawOn_id (w.field k))
    have h1 : ∀ᵐ z ∂paired k w, z.1.run 0 = pt 0 := by
      refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
        (p := fun c : Curve => c.run 0 = pt 0) ?_
      rw [IGBlueprint.Lib.N15_6.paired_fst hk hw']
      filter_upwards [IGBlueprint.Lib.N4_5ZY.ae_rooted_noPole hk4 hready] with c hc
      exact hc.1
    have h2 : ∀ᵐ z ∂paired k w, (graphPath k w z.2).run 0 = pt 0 := by
      filter_upwards [h1, (IGBlueprint.Lib.N15_6.fieldGraph_graphPath hk hw').2] with z hz hg'
      rw [hg']
      exact hz
    rw [← hpath.2] at h2
    exact ae_of_ae_map hpath.1 h2
  have hreg' := ae_of_ae_map hlaw.1 (show ∀ᵐ Y ∂(b.law.map H), (graphPath k w Y).run 0 = pt 0 by
    rw [hlaw.2]; exact hreg)
  filter_upwards [hreg'] with h hh
  set L := b.line k x θ h with hL
  set K : Set Sph := pt '' Metric.closedBall (-(c : ℂ)) ε with hK
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h0 : L.run 0 = pt (x : ℂ) := by
    rw [hL, hline h]
    change (Curve.ofFun (translate (x : ℂ) ∘ (graphPath k w (H h)).run)).start = _
    rw [N4_3Rep.start_ofFun ((IGBlueprint.Lib.N5_2.continuous_translate _).comp_continuousOn
      (N1_2.continuousOn_run _))]
    show translate (x : ℂ) ((graphPath k w (H h)).run 0) = _
    rw [hh]
    show pt ((0 : ℂ) + x) = _
    rw [zero_add]
  have h0K : L.run 0 ∈ K := by
    rw [h0]
    refine ⟨(x : ℂ), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    have : ‖(x : ℂ) + c‖ = |x+c| := by
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    exact hx.le
  set T := L.firstTime (rim c ε) with hT
  have hbdd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | L.run t ∈ rim c ε}) := by
    refine ⟨0, ?_⟩
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.1]
  have hT0 : 0 ≤ T := by
    refine le_csInf ⟨1, mem_insert _ _⟩ ?_
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.1]
  have hT1 : T ≤ 1 := csInf_le hbdd (mem_insert _ _)
  have hbefore : ∀ s ∈ Ico 0 T, L.run s ∈ K := by
    intro s hs
    have hs1 : s ∈ unitInterval := ⟨hs.1, hs.2.le.trans hT1⟩
    have hnot : L.run s ∉ rim c ε := fun h' =>
      (not_le.2 hs.2) (csInf_le hbdd (mem_insert_of_mem _ ⟨hs1, h'⟩))
    obtain ⟨z, hz, he⟩ := not_not.1 hnot
    refine ⟨z, ?_, he⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact hz.2.le
  have hall : L.run '' Icc 0 T ⊆ K := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hT0 with h | h
    · have : s = 0 := le_antisymm (h ▸ hs.2) hs.1
      rw [this]
      exact h0K
    · have hsc : s ∈ closure (Ico 0 T) := by rwa [closure_Ico h.ne]
      have hcont : ContinuousWithinAt L.run (Ico 0 T) s :=
        ((N1_2.continuousOn_run L) s ⟨hs.1, hs.2.trans hT1⟩).mono fun t ht => ⟨ht.1, ht.2.le.trans hT1⟩
      have := hcont.mem_closure_image hsc
      exact hKc.closure_subset_iff.2 (image_subset_iff.2 fun t ht => hbefore t ht) this
  show (L.part 0 T).trace ⊆ K
  rw [IGBlueprint.Lib.N47_3Fin.trace_part L le_rfl hT0 hT1]
  exact hall

/-- **One jointly Borel reader.** -/
theorem exists_uniform_line {k : ℝ} (hk : 0 < k) (hR : LineReader k) (c ε : ℝ) :
    ∃ g : (Word × (ℝ × ℝ)) × N79_1Field.Code → Curve, Measurable g ∧
      ∀ b : Steps, b.valid → ∀ x θ : ℝ, (b.word k x θ).ready → |x+c| < ε →
        ∀ᵐ h ∂b.law, g ((b.word k x θ, (x, θ * chi k)),
            N79_1Field.code (disc c ε) (restrictField (disc c ε) h)) =
          (b.line k x θ h).through (rim c ε) := by
  set D : Window := disc c ε with hDdef
  have hDo : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)
  have hDH : D ≤ hWin := fun z hz => by
    have h : z ∈ points D := hz
    rw [show points D = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} from hDo.interior_eq] at h
    exact h.1
  set B : Set Sph := (pt '' Metric.ball (-(c : ℂ)) ε)ᶜ with hBdef
  have hBc : IsClosed B :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl
  have hK : ProbKernelOn (univ : Set (Word × (ℝ × ℝ))) (fun θ => θ.1.field k) :=
    ⟨⟨fun θ => θ.1.field k, (IGBlueprint.Lib.N7_3Base.measurable_word_field k hk).comp measurable_fst,
      fun _ _ => rfl⟩, fun θ _ => IGBlueprint.Lib.N7_3Base.isProbabilityMeasure_word_field hk θ.1⟩
  obtain ⟨Un, hUndef⟩ : ∃ Un : (ℝ × Word) × HField → Curve, Un = IGBlueprint.Lib.N5_3.uniformGraph :=
    ⟨_, rfl⟩
  have hUnm : Measurable Un := by
    rw [hUndef]
    exact IGBlueprint.Lib.N5_3.measurable_uniformGraph
  have hF := measurable_readF hDH
  have hG := measurable_readG hUnm k hBc
  set F := readF D with hFdef
  set G := readG Un k B with hGdef
  obtain ⟨g, hgm, hg⟩ := IGBlueprint.Lib.N2_3Graph.exists_uniform_graph hK hF hG
  refine ⟨g, hgm, fun b hb x θ hready hx => ?_⟩
  set w := b.word k x θ with hw
  have hbprob : IsProbabilityMeasure b.law := IGBlueprint.Lib.N43_3Fin.prob_steps hb
  obtain ⟨H, hlaw, hback, hline⟩ := exists_shifted hk hb x θ hready
  rw [← hw] at hlaw hline
  have hreg : ∀ᵐ Y ∂w.field k, (graphPath k w Y).trace ⊆ closure half := by
    have hw' : w.ordered := hready.1
    have hpath := IGBlueprint.Lib.N14_1.pathOf_graphPath hk hw'
      (IGBlueprint.Lib.N14_1.hasLawOn_id (w.field k))
    have h1 : ∀ᵐ z ∂paired k w, z.1.trace ⊆ closure half := by
      refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
        (p := fun c : Curve => c.trace ⊆ closure half) ?_
      rw [IGBlueprint.Lib.N15_6.paired_fst hk hw']
      exact IGBlueprint.Lib.N3_2.ae_trace hk hw'
    have h2 : ∀ᵐ z ∂paired k w, (graphPath k w z.2).trace ⊆ closure half := by
      filter_upwards [h1, (IGBlueprint.Lib.N15_6.fieldGraph_graphPath hk hw').2] with z hz hg'
      rw [hg']
      exact hz
    rw [← hpath.2] at h2
    exact ae_of_ae_map hpath.1 h2
  have hstop : ∀ᵐ h ∂b.law, ((b.line k x θ h).through (rim c ε)) = (b.line k x θ h).through B := by
    have hreg' := ae_of_ae_map hlaw.1 (show ∀ᵐ Y ∂(b.law.map H), (graphPath k w Y).trace ⊆ closure half by
      rw [hlaw.2]; exact hreg)
    filter_upwards [hreg'] with h hh
    have htr : (b.line k x θ h).trace ⊆ closure half := by
      rw [hline h, IGBlueprint.Lib.N7_1C.trace_map _ (IGBlueprint.Lib.N5_2.continuous_translate _)]
      rintro _ ⟨y, hy, rfl⟩
      exact IGBlueprint.Lib.N7_4.mapsTo_translate_closure_half x (hh hy)
    have hmem : ∀ t ∈ unitInterval, ((b.line k x θ h).run t ∈ rim c ε ↔ (b.line k x θ h).run t ∈ B) := by
      intro t ht
      have hp : (b.line k x θ h).run t ∈ closure half := htr ⟨t, ht, rfl⟩
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨z, hz, he⟩
        exact ⟨z, by rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]; exact hz.2, he⟩
      · rintro ⟨z, hz, he⟩
        rw [← he] at hp
        refine ⟨z, ⟨IGBlueprint.Lib.N1_1.mem_closure_half hp, ?_⟩, he⟩
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
        exact hz
    have hft : (b.line k x θ h).firstTime (rim c ε) = (b.line k x θ h).firstTime B := by
      refine congrArg sInf (congrArg (insert 1) ?_)
      ext t
      exact and_congr_right fun ht => hmem t ht
    show (b.line k x θ h).part 0 _ = (b.line k x θ h).part 0 _
    rw [hft]
  have hU : ∀ᵐ h ∂b.law, Un ((k, w), H h) = graphPath k w (H h) := by
    refine ae_of_ae_map (p := fun Y => Un ((k, w), Y) = graphPath k w Y) hlaw.1 ?_
    rw [hlaw.2, hUndef]
    exact IGBlueprint.Lib.N5_3.uniformGraph_ae_eq hk hready.1
  obtain ⟨R, hRm, hRae⟩ := hR b hb x θ c ε hready hx
  set p : Word × (ℝ × ℝ) := (w, (x, θ * chi k)) with hp
  have hGae : ∀ᵐ h ∂b.law, G p (H h) = (b.line k x θ h).through (rim c ε) := by
    filter_upwards [hU, hstop] with h h1 h2
    rw [hGdef]
    show ((Un ((k, w), H h)).map (translate (x : ℂ))).through B = _
    rw [h1, ← hline h, h2]
  have hFeq : ∀ h, F p (H h) = N79_1Field.code D (restrictField D h) := fun h => by
    rw [hFdef]
    show N79_1Field.code D (restrictField D (back x (θ * chi k) (H h))) = _
    rw [hback]
  have hFp : Measurable (F p) := Measurable.of_uncurry_left hF
  have hGp : Measurable (G p) := Measurable.of_uncurry_left hG
  have hrec : Recovers (w.field k) (F p) (G p) := by
    refine ⟨hFp.aemeasurable, fun y => R (N79_1Field.decode D y), hRm.comp (N79_1Field.measurable_decode D), ?_⟩
    have hm : MeasurableSet {Y : HField | R (N79_1Field.decode D (F p Y)) = G p Y} :=
      measurableSet_eq_fun (hRm.comp ((N79_1Field.measurable_decode D).comp hFp)) hGp
    rw [← hlaw.2]
    refine (ae_map_iff hlaw.1 hm).2 ?_
    filter_upwards [hGae, hRae] with h h1 h2
    rw [h1, hFeq, N79_1Field.decode_code]
    exact h2
  have hgg := hg p (mem_univ _) hrec
  rw [← hlaw.2] at hgg
  filter_upwards [ae_of_ae_map hlaw.1 hgg, hGae] with h h1 h2
  rw [hFeq] at h1
  rw [h1, h2]

end

end IGBlueprint.Lib.EdgeRead
