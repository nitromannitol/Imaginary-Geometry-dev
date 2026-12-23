import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.S73ChangesData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-!
A reader of the stopped boundary line which is right for one boundary data is right for every
boundary data with the same values near the half disc.
-/

namespace IGBlueprint.Lib.N79Transfer

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.HalfDiscLine IGBlueprint.Lib.N5_2
  IGBlueprint.Lib.N5_2Fin

attribute [-instance] curveTopology

/-! ### Words of two boundary data which agree near a point -/

theorem lim_agree {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {c R : ℝ}
    (hag : ∀ t, |t + c| < R → t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t)
    {t : ℝ} (ht : |t + c| < R) :
    limL b.value t = limL b'.value t ∧ limR b.value t = limR b'.value t := by
  have hN : ∀ᶠ z in 𝓝 t, |z + c| < R :=
    ((continuous_abs.comp (continuous_id.add continuous_const)).tendsto t).eventually_lt_const ht
  constructor
  · obtain ⟨z, h1, h2, h3⟩ := ((eventually_limL hb t).and ((eventually_limL hb' t).and
      (nhdsWithin_le_nhds hN))).exists
    rw [← h1.2, ← h2.2]
    exact hag z h3 h1.1 h2.1
  · obtain ⟨z, h1, h2, h3⟩ := ((eventually_limR hb t).and ((eventually_limR hb' t).and
      (nhdsWithin_le_nhds hN))).exists
    rw [← h1.2, ← h2.2]
    exact hag z h3 h1.1 h2.1

theorem match_words {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {c R : ℝ}
    (hag : ∀ t, |t + c| < R → t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t)
    (x θ : ℝ) {N : Nest} (hN : ∀ y ∈ Ioo N.outer.l N.outer.r, |y + x + c| < R) :
    (N37_3.idLaunch (b.word k x θ)).matchesOn N k (N37_3.idLaunch (b'.word k x θ)) := by
  intro y hy
  have hlim := lim_agree hb hb' hag (hN y hy)
  have hm : y ∈ (b.word k x θ).marks ↔ y ∈ (b'.word k x θ).marks := by
    rw [word_marks hb, word_marks hb', hlim.1, hlim.2]
  refine ⟨hm, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hy' => ?_⟩
  change y ∉ (b.word k x θ).marks at hy'
  change (b.word k x θ).heights k y = (b'.word k x θ).heights k y
  rw [word_heights hk hb x θ hy', word_heights hk hb' x θ (fun h => hy' (hm.2 h)), hlim.2]

theorem ready_agree {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {c R : ℝ}
    (hag : ∀ t, |t + c| < R → t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t)
    {x θ : ℝ} (hx : |x + c| < R) (hready : (b.word k x θ).ready) :
    (b'.word k x θ).ready := by
  rw [N42_1Fin.ready_iff] at hready ⊢
  refine ⟨word_ordered b' k x θ, fun s => ?_⟩
  have hl : lam k ≠ 0 := by
    show InteractingSLE.sleLambda k ≠ 0
    unfold InteractingSLE.sleLambda
    exact div_ne_zero Real.pi_ne_zero (Real.sqrt_ne_zero'.2 hk)
  have hlim := lim_agree hb hb' hag hx
  have h := hready.2 s
  have e : (b'.word k x θ).cum s 0 = (b.word k x θ).cum s 0 := by
    cases s with
    | left =>
      have h1 := cum_left_lim hk hb x θ le_rfl
      have h2 := cum_left_lim hk hb' x θ le_rfl
      rw [neg_zero, zero_add] at h1 h2
      rw [← hlim.1, ← h1] at h2
      have := mul_left_cancel₀ (neg_ne_zero.2 hl) h2
      linarith
    | right =>
      have h1 := cum_right_lim hk hb x θ le_rfl
      have h2 := cum_right_lim hk hb' x θ le_rfl
      rw [zero_add] at h1 h2
      rw [← hlim.2, ← h1] at h2
      have := mul_left_cancel₀ hl h2
      linarith
  rwa [e]

/-! ### Fields -/

theorem measurable_pull {U V : Window} {f : ℂ → ℂ} {g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hg : ContinuousOn g (points V)) :
    Measurable (pullAdd V f g : Fld U → Fld V) := by
  obtain ⟨P, -, hPv, -, -⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hg
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [hPv]
  exact (N25_2.measurable_eval (P φ)).add_const _

theorem measurable_restrict {V : Window} (hV : V ≤ hWin) :
    Measurable (restrictField V : HField → Fld V) := by
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [N4_7.restrictField_apply hV]
  exact N25_2.measurable_eval _

/-- The field of the word, read from the half-plane field. -/
def shift (k x θ : ℝ) (g : HField) : HField :=
  pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g

theorem mapsTo_shift (x : ℝ) : MapsTo (fun z : ℂ => z + (x : ℂ)) (points hWin) (points hWin) := by
  intro z hz
  have hH : points hWin = QuantumZipper.H := rfl
  rw [hH] at hz ⊢
  have h : 0 < z.im := hz
  show 0 < (z + (x : ℂ)).im
  simpa using h

theorem measurable_shift (k x θ : ℝ) : Measurable (shift k x θ) :=
  measurable_pull (differentiable_id.add_const _).differentiableOn
    (add_left_injective _).injOn (mapsTo_shift x) continuousOn_const

theorem field_law {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    (hready : (b.word k x θ).ready) :
    HasLawOn b.law (shift k x θ) ((b.word k x θ).field k) ∧
      ∀ g, b.line k x θ g = (graphPath k (b.word k x θ) (shift k x θ g)).map (translate x) := by
  have hprob := prob_steps hb
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk hb (x := x) (θ := θ) (gff_steps hb)
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : h' = shift k x θ := funext fun g => N5_2.translate_eq_pullAdd (hT g)
  subst hh'
  refine ⟨⟨(measurable_shift k x θ).aemeasurable, ?_⟩, fun g => rfl⟩
  rw [← N37_3.paired_snd hk (show (b.word k x θ).ordered from hready.1), ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
  rfl

/-! ### Reading both words with one reader -/

theorem read_of_agreement {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k) {w : Word}
    (hw : w.ready) {G : Fld N.middle.inside → Curve}
    (hA : (N37_3.idLaunch w).agreement N k G) :
    ∀ᵐ H ∂w.field k, G (restrictField N.middle.inside H) =
        (graphPath k w H).through N.inner.edge.trace ∧
      (graphPath k w H).start = pt 0 ∧ (graphPath k w H).trace ⊆ closure half := by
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
    filter_upwards [hA.1, hreg, hFG] with z hz hreg' hg
    rw [N37_3.localField_id hN k w z.2, N37_3.segment_id hN w hreg'.1 hreg'.2] at hz
    rw [hg]
    exact ⟨hz, hreg'⟩
  rw [← hpath.2] at h'
  exact ae_of_ae_map hpath.1 h'

/-- The law of the restricted word field, from the joint experiment of node 4.1. -/
theorem experiment_snd {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready)
    {G : Fld N.middle.inside → Curve} (hG : Measurable G)
    (hA : (N37_3.idLaunch w).agreement N k G) :
    ((N37_3.idLaunch w).experiment N k).map Prod.snd =
      (w.field k).map (restrictField N.middle.inside) := by
  have hV : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hR := measurable_restrict hV
  have hpair : Measurable fun H : HField =>
      (G (restrictField N.middle.inside H), restrictField N.middle.inside H) :=
    (hG.comp hR).prodMk hR
  have hae : (fun z : Curve × HField => ((N37_3.idLaunch w).segment N z.1,
        (N37_3.idLaunch w).localField N k z.2)) =ᵐ[paired k w]
      (fun H : HField => (G (restrictField N.middle.inside H), restrictField N.middle.inside H)) ∘
        Prod.snd := by
    filter_upwards [hA.1] with z hz
    rw [N37_3.localField_id hN k w z.2] at hz
    simp only [Function.comp_apply, N37_3.localField_id hN k w z.2, hz]
  change ((paired k w).map _).map Prod.snd = _
  rw [Measure.map_congr hae, ← Measure.map_map hpair measurable_snd, N37_3.paired_snd hk hw.1,
    Measure.map_map measurable_snd hpair]
  rfl

/-! ### The field in the half disc -/

theorem restrict_ac {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {x θ c ε : ℝ}
    (hag : ∀ t, |t + c| < 2 * ε → t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t)
    (hready : (b.word k x θ).ready) (hx : |x + c| < ε) :
    b'.law.map (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε})) ≪
      b.law.map (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε})) := by
  set D : Window := win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} with hD
  have hDo : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)
  have hDp : points D = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} := hDo.interior_eq
  have hH : points hWin = QuantumZipper.H := rfl
  have hDH : D ≤ hWin := fun z hz => by
    have h : z ∈ points D := hz
    rw [hDp] at h
    exact h.1
  set a : ℝ := -c - x with ha
  have haε : |a| < ε := by
    rw [ha, show -c - x = -(x + c) by ring, abs_neg]
    exact hx
  have hε : 0 < ε := (abs_nonneg _).trans_lt haε
  have hready' : (b'.word k x θ).ready :=
    ready_agree hk hb hb' hag (hx.trans (by linarith)) hready
  have h1 : |a| < 5 * ε / 4 := by linarith
  have h2 : 5 * ε / 4 < 3 * ε / 2 := by linarith
  have h3 : 3 * ε / 2 < 7 * ε / 4 := by linarith
  let N : Nest := ⟨cap a (5 * ε / 4), cap a (3 * ε / 2), cap a (7 * ε / 4)⟩
  have hN : N.valid :=
    ⟨cap_valid h1, cap_valid (h1.trans h2), cap_valid ((h1.trans h2).trans h3),
      cap_within h1 h2, cap_within (h1.trans h2) h3⟩
  have hm : (N37_3.idLaunch (b.word k x θ)).matchesOn N k
      (N37_3.idLaunch (b'.word k x θ)) := by
    refine match_words hk hb hb' hag x θ fun y hy => ?_
    have hy' : y ∈ Ioo (a - 7 * ε / 4) (a + 7 * ε / 4) := hy
    rw [show y + x + c = y - a by rw [ha]; ring, abs_lt]
    constructor <;> linarith [hy'.1, hy'.2]
  obtain ⟨heq, G, hG, hA, hB⟩ := (n4_1 k hk).1 N _ _ hN
    (N37_3.idLaunch_valid hN hready) (N37_3.idLaunch_valid hN hready') hm
  set V := N.middle.inside with hVdef
  have hVp : points V = HalfDiscLine.disc a (3 * ε / 2) := points_cap _ _
  have hV : V ≤ hWin := N37_3.inside_le_hWin hN.2.1
  -- the word fields restricted to the middle window
  have hac : ((b'.word k x θ).field k).map (restrictField V) ≪
      ((b.word k x θ).field k).map (restrictField V) := by
    rw [← experiment_snd hN hk hready hG hA, ← experiment_snd hN hk hready' hG hB]
    exact heq.2.map measurable_snd
  -- the half disc field is a function of the restricted word field
  set f : ℂ → ℂ := fun z => z + (x : ℂ) with hf
  set g : ℂ → ℂ := fun z => z - (x : ℂ) with hg
  set g0 : ℂ → ℝ := fun _ => θ * chi k with hg0
  have hfd : DifferentiableOn ℂ f (points V) := (differentiable_id.add_const _).differentiableOn
  have hfi : InjOn f (points V) := (add_left_injective _).injOn
  have hfm : MapsTo f (points V) (points hWin) := fun z hz => by
    rw [hVp] at hz
    rw [hH]
    have h : 0 < z.im := hz.1
    show 0 < (f z).im
    simpa [hf] using h
  have hgd : DifferentiableOn ℂ g (points D) := (differentiable_id.sub_const _).differentiableOn
  have hgi : InjOn g (points D) := (sub_left_injective).injOn
  have hgm : MapsTo g (points D) (points V) := fun z hz => by
    rw [hDp] at hz
    rw [hVp]
    refine ⟨?_, ?_⟩
    · have h : 0 < z.im := hz.1
      show 0 < (g z).im
      simpa [hg] using h
    · rw [Metric.mem_ball, dist_eq_norm]
      have e : g z - (a : ℂ) = z + (c : ℂ) := by
        rw [hg, ha]; push_cast; ring
      rw [e]
      exact hz.2.trans (by linarith)
  set Q : Fld V → Fld D := pullAdd D g (fun _ => -(θ * chi k)) with hQ
  have hQm : Measurable Q := measurable_pull hgd hgi hgm continuousOn_const
  have hcomm : ∀ h : HField, Q (restrictField V (shift k x θ h)) = restrictField D h := by
    intro h
    have e1 : restrictField V (shift k x θ h) = pullAdd V f g0 h := by
      rw [← N37_3.pullAdd_id hV (fun _ => 0) (fun _ => rfl) (shift k x θ h)]
      unfold shift
      rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := V)
        (f := fun z => z + (x : ℂ)) (g := fun z => z) (b := fun _ => (0 : ℝ))
        (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
        (mapsTo_shift x) continuousOn_const differentiableOn_id (injOn_id _)
        (fun z hz => by
          have h' : z ∈ points hWin := by
            rw [hH]
            rw [hVp] at hz
            exact hz.1
          exact h') continuousOn_const h]
      simp only [add_zero]
      rfl
    rw [e1, hQ, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := V) (W := D) (f := f) (g := g)
      (a := g0) (b := fun _ => -(θ * chi k)) hfd hfi hfm
      continuousOn_const hgd hgi hgm continuousOn_const h]
    have e2 : f ∘ g = fun z => z := by
      funext z
      simp [hf, hg]
    rw [e2]
    exact N37_3.pullAdd_id hDH _ (fun z => by simp [hg0]) h
  have hmap : ∀ {b₀ : Steps} (hb₀ : b₀.valid), (b₀.word k x θ).ready →
      b₀.law.map (restrictField D) =
        (((b₀.word k x θ).field k).map (restrictField V)).map Q := by
    intro b₀ hb₀ hr
    have hl := (field_law hk hb₀ x θ hr).1
    rw [← hl.2, Measure.map_map (measurable_restrict hV) (measurable_shift k x θ),
      Measure.map_map hQm ((measurable_restrict hV).comp (measurable_shift k x θ))]
    congr 1
    funext h
    exact (hcomm h).symm
  rw [hmap hb hready, hmap hb' hready']
  exact hac.map hQm

/-! ### The lemma -/

theorem stopped_line_transfer {k : ℝ} (hk : flowing k) {b b' : Steps} (hb : b.valid)
    (hb' : b'.valid) {x θ c ε : ℝ}
    (hag : ∀ t, |t + c| < 2 * ε → t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t)
    (hready : (b.word k x θ).ready) (hx : |x + c| < ε)
    {F : Fld (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) → Curve} (hF : Measurable F)
    (hae : ∀ᵐ h ∂b.law, F (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) h) =
      (b.line k x θ h).through (openCap c ε)ᶜ) :
    ∀ᵐ h ∂b'.law, F (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) h) =
      (b'.line k x θ h).through (openCap c ε)ᶜ := by
  have hac := restrict_ac hk.1 hb hb' (θ := θ) hag hready hx
  obtain ⟨D, hD⟩ : ∃ D : Window, win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} = D := ⟨_, rfl⟩
  rw [hD] at hac
  revert hae hF F
  rw [hD]
  intro F hF hae
  have hDo : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)
  have hDp : points D = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} := by
    rw [← hD]
    exact hDo.interior_eq
  have hDH : D ≤ hWin := fun z hz => by
    have h : z ∈ points D := hz
    rw [hDp] at h
    exact h.1
  set a : ℝ := -c - x with ha
  set δ := ε - |a| with hδ
  have haε : |a| < ε := by
    rw [ha, show -c - x = -(x + c) by ring, abs_neg]
    exact hx
  have hε : 0 < ε := (abs_nonneg _).trans_lt haε
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hready' : (b'.word k x θ).ready :=
    ready_agree hk.1 hb hb' hag (hx.trans (by linarith)) hready
  set ρ : ℕ → ℝ := fun n => ε - δ / (n + 2) with hρ
  set ρ₂ : ℕ → ℝ := fun n => ε - δ / (2 * (n + 2)) with hρ₂
  set ρ₃ : ℕ → ℝ := fun n => ε - δ / (4 * (n + 2)) with hρ₃
  have hn2 : ∀ n : ℕ, (0 : ℝ) < n + 2 := fun n => by positivity
  have h1a : ∀ n, |a| < ρ n := fun n => by
    have h : δ / (n + 2) < δ := by
      refine div_lt_self hδ0 ?_
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [hρ]
    linarith [hδ]
  have h12 : ∀ n, ρ n < ρ₂ n := fun n => by
    have h : δ / (2 * (n + 2)) < δ / (n + 2) :=
      div_lt_div_of_pos_left hδ0 (hn2 n) (by linarith [hn2 n])
    simp only [hρ, hρ₂]; linarith
  have h23 : ∀ n, ρ₂ n < ρ₃ n := fun n => by
    have h : δ / (4 * (n + 2)) < δ / (2 * (n + 2)) :=
      div_lt_div_of_pos_left hδ0 (by linarith [hn2 n]) (by linarith [hn2 n])
    simp only [hρ₂, hρ₃]; linarith
  have h3ε : ∀ n, ρ₃ n < ε := fun n => by
    have : 0 < δ / (4 * (n + 2)) := div_pos hδ0 (by linarith [hn2 n])
    simp only [hρ₃]; linarith
  have h1ε : ∀ n, ρ n < ε := fun n => ((h12 n).trans (h23 n)).trans (h3ε n)
  have hlim : Tendsto ρ atTop (𝓝 ε) := by
    have h : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h' := h.const_sub ε
    rwa [sub_zero] at h'
  -- one reader for each radius, right for both data
  have key : ∀ n, ∃ Fn : Fld D → Curve, Measurable Fn ∧
      ∀ b₀ : Steps, b₀.valid → b₀ = b ∨ b₀ = b' →
        ∀ᵐ g ∂b₀.law, Fn (restrictField D g) = (b₀.line k x θ g).through (rim c (ρ n)) ∧
          (b₀.line k x θ g).start = pt (x : ℂ) ∧ (b₀.line k x θ g).trace ⊆ closure half := by
    intro n
    let N : Nest := ⟨cap a (ρ n), cap a (ρ₂ n), cap a (ρ₃ n)⟩
    have hN : N.valid :=
      ⟨cap_valid (h1a n), cap_valid ((h1a n).trans (h12 n)),
        cap_valid (((h1a n).trans (h12 n)).trans (h23 n)), cap_within (h1a n) (h12 n),
        cap_within ((h1a n).trans (h12 n)) (h23 n)⟩
    have hm : (N37_3.idLaunch (b.word k x θ)).matchesOn N k
        (N37_3.idLaunch (b'.word k x θ)) := by
      refine match_words hk.1 hb hb' hag x θ fun y hy => ?_
      have hy' : y ∈ Ioo (a - ρ₃ n) (a + ρ₃ n) := hy
      have h3 := h3ε n
      rw [show y + x + c = y - a by rw [ha]; ring, abs_lt]
      constructor <;> linarith [hy'.1, hy'.2]
    obtain ⟨-, G, hG, hA, hB⟩ := (n4_1 k hk.1).1 N _ _ hN
      (N37_3.idLaunch_valid hN hready) (N37_3.idLaunch_valid hN hready') hm
    let V := N.middle.inside
    have hVp : points V = HalfDiscLine.disc a (ρ₂ n) := points_cap _ _
    have hVH : V ≤ hWin := N37_3.inside_le_hWin hN.2.1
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
        exact h.trans ((h23 n).trans (h3ε n))
    have hmH : MapsTo f (points hWin) (points hWin) := mapsTo_shift x
    set g0 : ℂ → ℝ := fun _ => θ * chi k with hg0
    obtain ⟨P, hPs, hPv, -, hPf⟩ := N4_6FieldCompose.pullAdd_rule (U := D) (V := V) (f := f)
      (b := g0) hfdiff.differentiableOn hfinj.injOn hmD continuousOn_const
    obtain ⟨Q, hQs, hQv, -, hQf⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := f)
      (b := g0) hfdiff.differentiableOn hfinj.injOn hmH continuousOn_const
    have hcomm : ∀ g : HField,
        pullAdd V f g0 (restrictField D g) = restrictField V (shift k x θ g) := by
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
      rw [hPv, N4_7.restrictField_apply hDH, N4_7.restrictField_apply hVH]
      unfold shift
      rw [hQv, hPQ]
      simp only [hφ, hf, hg0]
    have hpm : Measurable (pullAdd V f g0 : Fld D → Fld V) :=
      measurable_pull hfdiff.differentiableOn hfinj.injOn hmD continuousOn_const
    have hrim : translate x '' N.inner.edge.trace = rim c (ρ n) := by
      have hρ0 : 0 ≤ ρ n := (abs_nonneg a).trans (h1a n).le
      have e : ∀ z : ℂ, z + (a : ℂ) + x + c = z := fun z => by
        rw [ha]; push_cast; ring
      change translate x '' (cap a (ρ n)).edge.trace = _
      rw [trace_cap]
      ext y
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hu
        refine ⟨N6_3Nest.arcF (ρ n) s + a + x, ⟨?_, ?_⟩, rfl⟩
        · simpa using N6_3Nest.arcF_im_nonneg hρ0 hs
        · rw [e, N6_3Nest.norm_arcF hρ0]
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        refine ⟨pt (z + c + a),
          ⟨pt (z + c), N6_3Nest.pt_mem_arc_trace hz2 (by simpa using hz1), rfl⟩, ?_⟩
        show pt (z + c + a + x) = pt z
        congr 1
        rw [ha]; push_cast; ring
    have hcl : IsClosed (N.inner.edge.trace) := by
      change IsClosed ((N6_3Nest.arc (ρ n)).map (translate (a : ℂ))).trace
      rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate _), N6_3Nest.arc_trace]
      exact ((isCompact_range (map_continuous _)).image
        (N30_2Trace.continuous_translate _)).isClosed
    refine ⟨fun kD => (G (pullAdd V f g0 kD)).map (translate x),
      (N17_2Chart.continuous_mapCurve (N30_2Trace.continuous_translate _)).measurable.comp
        (hG.comp hpm), ?_⟩
    intro b₀ hb₀ h01
    have hr : (b₀.word k x θ).ready := by
      rcases h01 with h | h <;> rw [h] <;> assumption
    have hA0 : (N37_3.idLaunch (b₀.word k x θ)).agreement N k G := by
      rcases h01 with h | h <;> rw [h] <;> assumption
    have hl := field_law hk.1 hb₀ x θ hr
    have hread := read_of_agreement hN hk.1 hr hA0
    rw [← hl.1.2] at hread
    filter_upwards [ae_of_ae_map hl.1.1 hread] with g hg
    obtain ⟨hg1, hg2, hg3⟩ := hg
    have hline := hl.2 g
    have hT' := N30_2Trace.continuous_translate (x : ℂ)
    have hTi := translate_injective (x : ℂ)
    refine ⟨?_, ?_, ?_⟩
    · show (G (pullAdd V f g0 (restrictField D g))).map (translate x) = _
      rw [hcomm g, hg1, hline, ← hrim]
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
  choose Fn hFn hread using key
  have hS : MeasurableSet {kD : Fld D | Tendsto (fun n => Fn n kD) atTop (𝓝 (F kD))} :=
    measurableSet_tendsto_fun hFn hF
  have hmR := measurable_restrict hDH
  have htend : ∀ b₀ : Steps, b₀.valid → b₀ = b ∨ b₀ = b' →
      ∀ᵐ g ∂b₀.law, Tendsto (fun n => Fn n (restrictField D g)) atTop
        (𝓝 ((b₀.line k x θ g).through (openCap c ε)ᶜ)) := by
    intro b₀ hb₀ h01
    have h := ae_all_iff.2 fun n => hread n b₀ hb₀ h01
    filter_upwards [h] with g hg
    have h2 := tendsto_through (hg 0).2.1 (hg 0).2.2 (ρ := ρ) (c := c)
      (fun n => by
        rw [show x + c = -a by rw [ha]; ring, abs_neg]
        exact h1a n) h1ε hlim
    exact h2.congr fun n => (hg n).1.symm
  have h1 : ∀ᵐ kD ∂b.law.map (restrictField D),
      Tendsto (fun n => Fn n kD) atTop (𝓝 (F kD)) := by
    rw [ae_map_iff hmR.aemeasurable hS]
    filter_upwards [htend b hb (Or.inl rfl), hae] with g hg1 hg2
    rwa [hg2]
  have h2 : ∀ᵐ kD ∂b'.law.map (restrictField D),
      Tendsto (fun n => Fn n kD) atTop (𝓝 (F kD)) := hac.ae_le h1
  rw [ae_map_iff hmR.aemeasurable hS] at h2
  filter_upwards [h2, htend b' hb' (Or.inr rfl)] with g hg1 hg2
  exact tendsto_nhds_unique hg1 hg2

end IGBlueprint.Lib.N79Transfer
