import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N79_1PosStaMat

/-!
# Node 79.1, lines in small windows: one reader for two boundary data

`two_readers`: two half-plane fields whose data agree on the diameter of a half disc have one function of the field in the half disc which gives
the line of each of them up to its exit. The proof is that of `exists_stopped_line_reader` with the two launches of node 4.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.HalfDiscLine
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq eventually_limL eventually_limR word_marks word_heights)

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- What a reader of the field in the middle cap gives for the word `w`. -/
def ReadsWord (N : Nest) (k : ℝ) (w : Word) (G : Fld N.middle.inside → Curve) : Prop :=
  ∀ᵐ H ∂w.field k, G (restrictField N.middle.inside H) = (graphPath k w H).through N.inner.edge.trace ∧
    (graphPath k w H).start = pt 0 ∧ (graphPath k w H).trace ⊆ closure half

theorem readsWord_of {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) {G : Fld N.middle.inside → Curve}
    (hA : ∀ᵐ x ∂paired k w, G ((N37_3.idLaunch w).localField N k x.2) = (N37_3.idLaunch w).segment N x.1) : ReadsWord N k w G := by
  have hpath := N14_1.pathOf_graphPath hk hw.1 (N14_1.hasLawOn_id (w.field k))
  have hreg : ∀ᵐ z ∂paired k w, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
    refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
      (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
    rw [N15_6.paired_fst hk hw.1]
    have hstart := N4_3Start.ae_start hk hw.1 (PathMeasurable.aemeasurable_path hk hw.1)
    simpa only [realPt, Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hk hw.1)
  have hFG := (N15_6.fieldGraph_graphPath hk hw.1).2
  have h' : ∀ᵐ z ∂paired k w, G (restrictField N.middle.inside z.2) =
      (graphPath k w z.2).through N.inner.edge.trace ∧
      (graphPath k w z.2).start = pt 0 ∧ (graphPath k w z.2).trace ⊆ closure half := by
    filter_upwards [hA, hreg, hFG] with z hz hreg' hg
    rw [N37_3.localField_id hN k w z.2, N37_3.segment_id hN w hreg'.1 hreg'.2] at hz
    rw [hg]
    exact ⟨hz, hreg'⟩
  rw [← hpath.2] at h'
  exact ae_of_ae_map hpath.1 h'

/-- One reader for two words which match on the outer cap. -/
theorem read_two {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k) {w w' : Word} (hw : w.ready) (hw' : w'.ready)
    (hm : (N37_3.idLaunch w).matchesOn N k (N37_3.idLaunch w')) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧ ReadsWord N k w G ∧ ReadsWord N k w' G := by
  obtain ⟨_, G, hG, hA, hB⟩ := (n4_1 k hk).1 N _ _ hN (N37_3.idLaunch_valid hN hw) (N37_3.idLaunch_valid hN hw') hm
  exact ⟨G, hG, readsWord_of hN hk hw hA.1, readsWord_of hN hk hw' hB.1⟩

/-- The one-sided values of data which agree near a point. -/
theorem lims_eq {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {S : Set ℝ} (hS : IsOpen S)
    (h : ∀ x ∈ S, x ∉ b.changes → x ∉ b'.changes → b.value x = b'.value x) {y : ℝ} (hy : y ∈ S) :
    limL b.value y = limL b'.value y ∧ limR b.value y = limR b'.value y := by
  constructor
  · obtain ⟨z, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := ((eventually_limL hb y).and ((eventually_limL hb' y).and (nhdsWithin_le_nhds (hS.mem_nhds hy)))).exists
    rw [← h2, ← h4, h z h5 h1 h3]
  · obtain ⟨z, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := ((eventually_limR hb y).and ((eventually_limR hb' y).and (nhdsWithin_le_nhds (hS.mem_nhds hy)))).exists
    rw [← h2, ← h4, h z h5 h1 h3]

/-- The words of a point match where the data agree. -/
theorem words_match {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {S : Set ℝ} (hS : IsOpen S)
    (h : ∀ x ∈ S, x ∉ b.changes → x ∉ b'.changes → b.value x = b'.value x) (x θ : ℝ) {N : Nest}
    (hN : ∀ y ∈ Ioo N.outer.l N.outer.r, y + x ∈ S) :
    (N37_3.idLaunch (b.word k x θ)).matchesOn N k (N37_3.idLaunch (b'.word k x θ)) := by
  intro y hy
  obtain ⟨e1, e2⟩ := lims_eq hb hb' hS h (hN y hy)
  have e : y ∈ (b.word k x θ).marks ↔ y ∈ (b'.word k x θ).marks := by rw [word_marks hb, word_marks hb', e1, e2]
  refine ⟨e, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hn => ?_⟩
  have hn' : y ∉ (b.word k x θ).marks := hn
  show (b.word k x θ).heights k y = (b'.word k x θ).heights k y
  rw [word_heights hk hb x θ hn', word_heights hk hb' x θ fun h' => hn' (e.2 h'), e2]

/-- The translated field of the line has the law of its word. -/
theorem moved_law {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} (hready : (b.word k x θ).ready) :
    HasLawOn b.law (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k)) ((b.word k x θ).field k) := by
  have hprob := prob_steps hb
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (gff_steps hb)
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk.1 hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : h' = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) := funext fun g => N5_2.translate_eq_pullAdd (hT g)
  rw [← hh']
  refine ⟨(measurable_snd.aemeasurable.comp_aemeasurable hP.1), ?_⟩
  rw [← N37_3.paired_snd hk.1 (show (b.word k x θ).ordered from hready.1), ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
  rfl

/-- The three caps of radii `ρ < ρ₂ < ρ₃`, seen from the starting point `x`. -/
def nestAt (x c ρ ρ₂ ρ₃ : ℝ) : Nest := ⟨cap (-c - x) ρ, cap (-c - x) ρ₂, cap (-c - x) ρ₃⟩

/-- **One radius.** A reader for the word gives a reader for the line up to the half circle, the same for all data with that reader. -/
theorem one_radius {k x θ c ε ρ ρ₂ ρ₃ : ℝ} (hk : flowing k) (h1a : |-c - x| < ρ) (h2ε : ρ₂ < ε)
    {G : Fld (nestAt x c ρ ρ₂ ρ₃).middle.inside → Curve} (hG : Measurable G) :
    ∃ F : Fld (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) → Curve, Measurable F ∧ ∀ b : Steps, b.valid → (b.word k x θ).ready →
      ReadsWord (nestAt x c ρ ρ₂ ρ₃) k (b.word k x θ) G →
      ∀ᵐ g ∂b.law, F (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) g) = (b.line k x θ g).through (rim c ρ) ∧
        (b.line k x θ g).start = pt (x : ℂ) ∧ (b.line k x θ g).trace ⊆ closure half := by
  set D : Window := win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} with hD
  have hDo : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)
  have hDp : points D = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} := hDo.interior_eq
  have hDH : D ≤ hWin := fun z hz => by
    have h : z ∈ points D := hz
    rw [hDp] at h
    exact h.1
  set a : ℝ := -c - x with ha
  let N : Nest := nestAt x c ρ ρ₂ ρ₃
  set h' : HField → HField := pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) with hh'
  let V := N.middle.inside
  have hVp : points V = HalfDiscLine.disc a ρ₂ := points_cap _ _
  have hVH : V ≤ hWin := fun z hz => by
    have h : z ∈ points V := hz
    rw [hVp] at h
    exact h.1
  set f : ℂ → ℂ := fun z => z + (x : ℂ) with hf
  have hfd : ∀ z, ‖deriv f z‖ ^ 2 = 1 := fun z => by
    rw [hf, deriv_add_const, deriv_id'', norm_one, one_pow]
  have hfdiff : Differentiable ℂ f := differentiable_id.add_const _
  have hfinj : Function.Injective f := add_left_injective _
  have hmD : MapsTo f (points V) (points D) := by
    intro z hz
    rw [hVp] at hz
    rw [hDp]
    refine ⟨?_, ?_⟩
    · have h : 0 < z.im := hz.1
      simpa [hf] using h
    · have h := hz.2
      rw [Metric.mem_ball, dist_eq_norm] at h
      have e : f z + (c : ℂ) = z - (a : ℂ) := by
        rw [hf, ha]; push_cast; ring
      rw [e]
      exact h.trans h2ε
  have hmH : MapsTo f (points hWin) (points hWin) := by
    intro z hz
    have h : 0 < z.im := hz
    show 0 < (f z).im
    simpa [hf] using h
  set g0 : ℂ → ℝ := fun _ => θ * chi k with hg0
  obtain ⟨P, hPs, hPv, -, hPf⟩ := N4_6FieldCompose.pullAdd_rule (U := D) (V := V) (f := f)
    (b := g0) hfdiff.differentiableOn hfinj.injOn hmD continuousOn_const
  obtain ⟨Q, hQs, hQv, -, hQf⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := f)
    (b := g0) hfdiff.differentiableOn hfinj.injOn hmH continuousOn_const
  have hcomm : ∀ g : HField, pullAdd V f g0 (restrictField D g) = restrictField V (h' g) := by
    intro g
    refine DFunLike.ext _ _ fun φ => ?_
    have hφ : ∀ z, asTest hWin φ z = φ z := N4_7.asTest_apply hVH φ
    have hφ0 : ∀ z, z ∉ points V → φ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
    have hPval : ∀ y, P φ y = φ (y - x) := by
      intro y
      by_cases hy : y - x ∈ points V
      · have h := hPf φ _ hy
        rw [hfd, mul_one] at h
        simpa [hf] using h
      · rw [hφ0 _ hy]
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        obtain ⟨z, hz, rfl⟩ := hPs φ h
        exact hy (by simpa [hf] using hz)
    have hQval : ∀ y, Q (asTest hWin φ) y = φ (y - x) := by
      intro y
      by_cases hy : y - x ∈ points hWin
      · have h := hQf (asTest hWin φ) _ hy
        rw [hfd, mul_one, hφ] at h
        simpa [hf] using h
      · rw [hφ0 _ fun h => hy (hVH h)]
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        obtain ⟨z, hz, rfl⟩ := hQs _ h
        exact hy (by simpa [hf] using hz)
    have hPQ : asTest hWin (P φ) = Q (asTest hWin φ) := by
      refine DFunLike.ext _ _ fun y => ?_
      rw [N4_7.asTest_apply hDH, hPval, hQval]
    rw [hPv, N4_7.restrictField_apply hDH, N4_7.restrictField_apply hVH, hQv, hPQ]
    simp only [hφ]
  have hpm : Measurable (pullAdd V f g0 : Fld D → Fld V) := by
    refine N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [hPv]
    exact (N25_2.measurable_eval (P φ)).add_const _
  refine ⟨fun kD => (G (pullAdd V f g0 kD)).map (translate x),
    (N17_2Chart.continuous_mapCurve (N30_2Trace.continuous_translate _)).measurable.comp
      (hG.comp hpm), fun b hb hready hae => ?_⟩
  set w := b.word k x θ with hw
  have hlaw : HasLawOn b.law h' (w.field k) := moved_law hk hb hready
  unfold ReadsWord at hae
  rw [← hlaw.2] at hae
  filter_upwards [ae_of_ae_map hlaw.1 hae] with g hg
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have hline : b.line k x θ g = (graphPath k w (h' g)).map (translate x) := by
    rw [hh']
    rfl
  have hT' := N30_2Trace.continuous_translate (x : ℂ)
  have hTi := translate_injective (x : ℂ)
  have hcl : IsClosed (N.inner.edge.trace) := by
    change IsClosed ((N6_3Nest.arc ρ).map (translate (a : ℂ))).trace
    rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate _), N6_3Nest.arc_trace]
    exact ((isCompact_range (map_continuous _)).image
      (N30_2Trace.continuous_translate _)).isClosed
  have hrim : translate x '' N.inner.edge.trace = rim c ρ := by
    have hρ0 : 0 ≤ ρ := (abs_nonneg a).trans h1a.le
    have e : ∀ z : ℂ, z + (a : ℂ) + x + c = z := fun z => by
      rw [ha]; push_cast; ring
    change translate x '' (cap a ρ).edge.trace = _
    rw [trace_cap]
    ext y
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hu
      refine ⟨N6_3Nest.arcF ρ s + a + x, ⟨?_, ?_⟩, rfl⟩
      · simpa using N6_3Nest.arcF_im_nonneg hρ0 hs
      · rw [e, N6_3Nest.norm_arcF hρ0]
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨pt (z + c + a), ⟨pt (z + c), N6_3Nest.pt_mem_arc_trace hz2 (by simpa using hz1), rfl⟩, ?_⟩
      show pt (z + c + a + x) = pt z
      congr 1
      rw [ha]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomm, hg1, hline, ← hrim]
    exact (N4_1.through_map_injective hT' hTi hcl _).symm
  · rw [hline]
    refine (N6_3Fin.map_start_of hT' _).trans ?_
    rw [hg2]
    exact congrArg pt (zero_add _)
  · rw [hline, N30_2Trace.trace_map _ hT']
    refine (image_mono hg3).trans ((image_closure_subset_closure_image hT').trans
      (closure_mono ?_))
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z + x, ?_, rfl⟩
    have h : 0 < z.im := hz
    show 0 < (z + (x : ℂ)).im
    simpa using h
/-- **One reader for two boundary data** which agree on the diameter of the half disc. -/
theorem two_readers {k : ℝ} (hk : flowing k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) (x θ c ε : ℝ)
    (hr : (b.word k x θ).ready) (hr' : (b'.word k x θ).ready) (hx : |x + c| < ε)
    (h : ∀ y : ℝ, |y + c| < ε → y ∉ b.changes → y ∉ b'.changes → b.value y = b'.value y) :
    ∃ F : Fld (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) → Curve, Measurable F ∧
      (∀ᵐ g ∂b.law, F (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) g) =
        (b.line k x θ g).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ) ∧
      ∀ᵐ g ∂b'.law, F (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) g) =
        (b'.line k x θ g).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ := by
  have haε : |-c - x| < ε := by rw [show -c - x = -(x + c) by ring, abs_neg]; exact hx
  obtain ⟨ρ, hmo, hmem, hlim⟩ := exists_seq_strictMono_tendsto' haε
  have h1a := fun n => (hmem n).1
  have h1ε := fun n => (hmem n).2
  have key : ∀ n, ∃ F : Fld (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) → Curve, Measurable F ∧
      ∀ d ∈ ({b, b'} : Set Steps), ∀ᵐ g ∂d.law, F (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) g) =
        (d.line k x θ g).through (rim c (ρ n)) ∧
        (d.line k x θ g).start = pt (x : ℂ) ∧ (d.line k x θ g).trace ⊆ closure half := by
    intro n
    have h12 := hmo (Nat.lt_succ_self n)
    have h23 := hmo (Nat.lt_succ_self (n + 1))
    have hN : (nestAt x c (ρ n) (ρ (n + 1)) (ρ (n + 1 + 1))).valid :=
      ⟨cap_valid (h1a n), cap_valid (h1a _), cap_valid (h1a _), cap_within (h1a n) h12, cap_within (h1a _) h23⟩
    have hS : IsOpen {y : ℝ | |y + c| < ε} := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨G, hG, g1, g2⟩ := read_two hN hk.1 hr hr' (words_match hk.1 hb hb' hS h x θ (fun y hy => by
      have h1 : -c - x - ρ (n + 1 + 1) < y := hy.1
      have h2 : y < -c - x + ρ (n + 1 + 1) := hy.2
      have h3 := h1ε (n + 1 + 1)
      show |y + x + c| < ε
      exact abs_lt.2 ⟨by linarith, by linarith⟩))
    obtain ⟨F, hF, hF'⟩ := one_radius hk (h1a n) (h1ε (n + 1)) hG
    refine ⟨F, hF, ?_⟩
    rintro d (rfl | rfl)
    · exact hF' _ hb hr g1
    · exact hF' _ hb' hr' g2
  choose F hFm hFae using key
  have fin : ∀ d ∈ ({b, b'} : Set Steps), ∀ᵐ g ∂d.law,
      limUnder atTop (fun n => F n (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) g)) =
        (d.line k x θ g).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ := by
    intro d hd
    filter_upwards [ae_all_iff.2 fun n => hFae n d hd] with g hg
    refine Tendsto.limUnder_eq ?_
    have h := tendsto_through (η := d.line k x θ g) (hg 0).2.1 (hg 0).2.2
      (fun n => by
        have h := h1a n
        rwa [show -c - x = -(x + c) by ring, abs_neg] at h) h1ε hlim
    exact h.congr fun n => (hg n).1.symm
  exact ⟨fun kD => limUnder atTop fun n => F n kD,
    (StronglyMeasurable.limUnder fun n => (hFm n).stronglyMeasurable).measurable, fin b (Or.inl rfl), fin b' (Or.inr rfl)⟩

end IGBlueprint.Lib.N79_1Clo
