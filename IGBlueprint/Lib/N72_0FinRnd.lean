import IGBlueprint.Lib.N72_0FinOn
import IGBlueprint.Lib.N5_2FinH

/-!
# Node 72.0: a chart which depends on the past

`fib_rule`: a statement which holds in almost every fibre of `Z` holds almost surely, when it is an event up to null sets.
`rand_on`: the image of a ray under a chart which is a function of the past `Z`, when the field given `Z` is a free field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N27_3K8 (Ob)
open IGBlueprint.Lib.N24_3Fin (Ch fldI meanI)
open IGBlueprint.Lib.N72_0Fin.Cov (Twist cor)

theorem fib_rule {Ω α Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → α} (hZ : Measurable Z) {Φ : Ω → Y} (hΦ : Measurable Φ)
    {K : α → Measure Y} (hG : Given P Z Φ K) {A : α → Prop} {S R : Ω → Prop} (hS : NullMeasurableSet {x | S x} P) (hR : ∀ᵐ x ∂P, R x)
    (h : ∀ᵐ z ∂P.map Z, A z → ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q.map Φ = K z → (∀ᵐ x ∂Q, Z x = z) → (∀ᵐ x ∂Q, R x) →
      ∀ᵐ x ∂Q, S x) : ∀ᵐ x ∂P, A (Z x) → S x := by
  set κ : Kernel α Ω := condDistrib id Z P with hκ
  have e0 : P.map (fun x => (Z x, id x)) = P.map Z ⊗ₘ κ := (compProd_map_condDistrib hZ.aemeasurable aemeasurable_id).symm
  have hp : Measurable fun x => (Z x, id x) := hZ.prodMk measurable_id
  have e1 : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → ∀ᵐ z ∂P.map Z, ∀ᵐ x ∂κ z, p x := by
    intro p hp'
    refine Measure.ae_ae_of_ae_compProd (p := fun q : α × Ω => p q.2) ?_
    rw [← e0]
    have h1 : (P.map fun x => (Z x, id x)).map Prod.snd = P := by rw [Measure.map_map measurable_snd hp]; exact Measure.map_id
    rw [← h1] at hp'
    exact ae_of_ae_map measurable_snd.aemeasurable hp'
  have e2 : ∀ᵐ z ∂P.map Z, ∀ᵐ x ∂κ z, Z x = z := by
    refine Measure.ae_ae_of_ae_compProd (p := fun q : α × Ω => Z q.2 = q.1) ?_
    rw [← e0]
    exact (ae_map_iff hp.aemeasurable (measurableSet_eq_fun (hZ.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun x => rfl)
  have e3 : ∀ᵐ z ∂P.map Z, (κ z).map Φ = K z := by
    obtain ⟨η, hη, hηK, he⟩ := N1_1.map_pair_eq_compProd hG
    have h1 := condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hΦ.aemeasurable he
    have h2 := condDistrib_comp (μ := P) (X := Z) (Y := id) hZ.aemeasurable aemeasurable_id hΦ
    filter_upwards [h1, h2, hηK] with z x1 x2 x3
    rw [← Kernel.map_apply _ hΦ, ← x2, ← x3, ← x1]; rfl
  obtain ⟨S', hS'm, hS'⟩ := hS
  have e4 : ∀ᵐ x ∂P, S x ↔ x ∈ S' := hS'.mono fun x hx => Iff.of_eq hx
  have hG' : Given P Z id κ :=
    (IGBlueprint.Lib.N21_2Fin.givenL_of_map_eq hZ.aemeasurable aemeasurable_id e0).given
  have h5 := IGBlueprint.Lib.N5_2Fin.ae_of_given_on hG' (S := Prod.snd ⁻¹' S') (measurable_snd hS'm) (A := A) (by
    filter_upwards [h, e1 hR, e2, e3, e1 e4] with z x1 x2 x3 x4 x5 hA
    filter_upwards [x1 hA (κ z) inferInstance x4 x3 x2, x5] with x y1 y2 using y2.1 y1)
  filter_upwards [h5, e4] with x x1 x2 hA using x2.2 (x1 hA)

variable {p : Seed}

theorem Ln.tipped {V : Window} {e : PlaneRay} (h : Ln p V e) {s : ℝ} (hs : s ≤ e.exitTime V) : N27_1Fin.Tipped s e :=
  ⟨h.adm.good, h.adm.tendsto, ((h.adm.geometricTo_le le_rfl).2.2.2 s hs).2.1⟩

theorem Ln.neg {V : Window} {e : PlaneRay} (h : Ln p V e) (h0 : (0 : ℂ) ∈ points V) (hV : closure (points V) ⊆ Metric.ball 0 1) {s : ℝ} (hs : s ≤ e.exitTime V) :
    (e.tipLog s).re < 0 := by
  rw [N29_1.re_tipLog ((h.adm.geometricTo_le le_rfl).2.2.2 s hs).2.1 (h.ne s hs)]
  have h1 : e.η s ∈ Metric.ball (0 : ℂ) 1 := hV (h.adm.trace_subset h0 le_rfl (mem_insert_of_mem _ ⟨s, hs, rfl⟩))
  exact Real.log_neg (norm_pos_iff.2 (h.ne s hs)) (mem_ball_zero_iff.1 h1)

/-- **The event.** -/
theorem on_null {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V V' : Window} (h0 : (0 : ℂ) ∈ points V) (hV : closure (points V) ⊆ Metric.ball 0 1)
    {e e' : Ω → PlaneRay} (he : Measurable e) (he' : Measurable e') (hl : ∀ x, Ln p V (e x)) (hl' : ∀ x, Ln p V' (e' x)) {E : Ω → ℂ → ℂ}
    (hE : ∀ v : ℂ, v.re < 0 → AEMeasurable (fun x => E x v) P) (hc : ∀ᵐ x ∂P, Lm (E x)) :
    NullMeasurableSet {x | On (E x) (e x).tipLog (e' x).tipLog ((e x).exitTime V) ((e' x).exitTime V')} P := by
  classical
  choose M hM hMe using N27_1Fin.exists_tip_read
  have hT : Measurable fun x => (e x).exitTime V := by
    have h1 : (fun x => (e x).exitTime V) = fun x => onGood (fun e => e.exitTime V) (e x) :=
      funext fun x => (onGood_eq (f := fun e => e.exitTime V) (hl x).adm.good).symm
    rw [h1]
    exact (measurable_onGood (f := fun e => e.exitTime V) (measurable_exitTime V)).comp he
  have hT' : Measurable fun x => (e' x).exitTime V' := by
    have h1 : (fun x => (e' x).exitTime V') = fun x => onGood (fun e => e.exitTime V') (e' x) :=
      funext fun x => (onGood_eq (f := fun e => e.exitTime V') (hl' x).adm.good).symm
    rw [h1]
    exact (measurable_onGood (f := fun e => e.exitTime V') (measurable_exitTime V')).comp he'
  let w : ℝ → Ω → ℂ := fun s x => if s ≤ (e x).exitTime V then M s (e x) else -1
  have hw : ∀ s, Measurable (w s) := fun s => Measurable.ite (measurableSet_le measurable_const hT) ((hM s).comp he) measurable_const
  have hwe : ∀ s x, s ≤ (e x).exitTime V → w s x = (e x).tipLog s := fun s x hs => by
    show (if s ≤ (e x).exitTime V then M s (e x) else -1) = _
    rw [ite_eq_left hs]; exact hMe s _ ((hl x).tipped hs) ((hl x).ne s hs)
  have hwn : ∀ s x, (w s x).re < 0 := fun s x => by
    by_cases hs : s ≤ (e x).exitTime V
    · rw [hwe s x hs]; exact (hl x).neg h0 hV hs
    · show (if s ≤ (e x).exitTime V then M s (e x) else -1).re < 0
      rw [ite_eq_right hs]; simp
  have hEw : ∀ s, AEMeasurable (fun x => E x (w s x)) P := fun s => aem_eval hE (hc.mono fun x hx => hx.cont) (hw s) (hwn s)
  let B : Set Ω := {x | ∃ N : ℕ, ∀ q : ℚ, (q : ℝ) < -(N : ℝ) → (q : ℝ) ≤ (e' x).exitTime V' ∧
    ∀ m : ℕ, ∃ s : ℚ, (s : ℝ) ≤ (e x).exitTime V ∧ ‖M q (e' x) - E x (w s x)‖ < 1 / ((m : ℝ) + 1)}
  have hB : NullMeasurableSet B P := by
    have e1 : B = ⋃ N : ℕ, ⋂ q : ℚ, ⋂ (_ : (q : ℝ) < -(N : ℝ)), {x | (q : ℝ) ≤ (e' x).exitTime V'} ∩
        ⋂ m : ℕ, ⋃ s : ℚ, {x | (s : ℝ) ≤ (e x).exitTime V} ∩ {x | ‖M q (e' x) - E x (w s x)‖ < 1 / ((m : ℝ) + 1)} := by
      ext x; simp only [B, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff]
    rw [e1]
    refine NullMeasurableSet.iUnion fun N => NullMeasurableSet.iInter fun q => NullMeasurableSet.iInter fun _ =>
      (measurableSet_le measurable_const hT').nullMeasurableSet.inter (NullMeasurableSet.iInter fun m => NullMeasurableSet.iUnion fun s =>
        (measurableSet_le measurable_const hT).nullMeasurableSet.inter ?_)
    exact nullMeasurableSet_lt ((((hM q).comp he').aemeasurable.sub (hEw s)).norm) aemeasurable_const
  refine hB.congr ?_
  filter_upwards [hc] with x hx
  refine propext ?_
  have h1 := on_iff hx (hl x).cont (hl x).low (fun s hs => (hl x).neg h0 hV hs) (hl' x).cont
  refine Iff.trans ?_ h1.symm
  refine exists_congr fun N => forall_congr' fun q => imp_congr_right fun _ => and_congr_right fun hq => forall_congr' fun m => exists_congr fun s =>
    and_congr_right fun hs => ?_
  rw [hMe _ _ ((hl' x).tipped hq) ((hl' x).ne _ hq), hwe _ _ hs]

/-- A chart of a window onto a window, with the mean of the field in the first one. -/
structure Dat where
  V : Window
  f : ℂ → ℂ
  g : ℂ → ℂ
  a : ℂ → ℝ
  ℓ : ℂ → ℂ
  m : ℂ → ℝ

/-- The map of logarithms. -/
def Dat.E (d : Dat) (v : ℂ) : ℂ := v + d.ℓ (Complex.exp v)

/-- The mean of the image field. -/
def Dat.mean (d : Dat) (p : Seed) : ℂ → ℝ := meanI d.g (cor p d.a d.ℓ d.g) 1 d.m

/-- The image field. -/
def Dat.image (d : Dat) (p : Seed) {U : Window} (φ : Fld U) : Fld d.V := fldI d.V d.g (cor p d.a d.ℓ d.g) 1 φ

structure Dat.Good (d : Dat) (U : Window) : Prop where
  ch : Ch (points U) (points d.V) d.f d.g d.a
  tw : Twist (points U) d.f d.a d.ℓ
  pr : properData U d.m

theorem Dat.Good.lm {d : Dat} {U : Window} (h : d.Good U) (hU : Metric.ball (0 : ℂ) 1 ⊆ points U) : Lm d.E := by
  have hexp : MapsTo Complex.exp {v : ℂ | v.re < 0} (points U) := fun v hv => hU (by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_exp.2 hv).trans_eq Real.exp_zero)
  refine ⟨continuousOn_id.add (h.tw.diff.continuousOn.comp Complex.continuous_exp.continuousOn hexp), fun M => ?_⟩
  have h0 : ContinuousAt d.ℓ 0 := (h.tw.diff.continuousOn 0 h.ch.zU).continuousAt (h.ch.oU.mem_nhds h.ch.zU)
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 h0 1 one_pos
  refine ⟨min (Real.log δ) (M - ‖d.ℓ 0‖ - 1), fun v hv => ?_⟩
  have h2 := h1 (x := Complex.exp v) (by
    rw [dist_zero_right, Complex.norm_exp]
    calc Real.exp v.re < Real.exp (Real.log δ) := Real.exp_lt_exp.2 (hv.trans_le (min_le_left _ _))
      _ = δ := Real.exp_log hδ)
  have h3 : (d.ℓ (Complex.exp v)).re ≤ ‖d.ℓ 0‖ + 1 := by
    have h4 := Complex.re_le_norm (d.ℓ (Complex.exp v))
    have h5 := norm_le_norm_add_norm_sub (d.ℓ 0) (d.ℓ (Complex.exp v))
    rw [dist_eq_norm] at h2
    have h6 : ‖d.ℓ (Complex.exp v)‖ ≤ ‖d.ℓ 0‖ + ‖d.ℓ (Complex.exp v) - d.ℓ 0‖ := by
      have := norm_add_le (d.ℓ 0) (d.ℓ (Complex.exp v) - d.ℓ 0)
      rwa [add_sub_cancel] at this
    linarith
  have h7 := hv.trans_le (min_le_right _ _)
  show (v + d.ℓ (Complex.exp v)).re < M
  rw [Complex.add_re]; linarith

/-- **The image of the ray under a chart of the past.** -/
theorem rand_on {Ω α : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace α] [StandardBorelSpace α] {P : Measure Ω}
    [IsFiniteMeasure P] (hp : p.good) (hq : flowing p.q) {θ : ℝ} {U B₁ O₁ B₂ O₂ : Window} (hU : Metric.ball (0 : ℂ) 1 ⊆ points U) {Z : Ω → α} (hZ : Measurable Z) {Φ : Ω → Fld U}
    (hΦ : Measurable Φ) {G : Ω → Fld O₂} (hGm : Measurable G) {D : α → Dat} (hK : Given P Z Φ fun z => gffLaw U (D z).m)
    (hD : ∀ᵐ z ∂P.map Z, (D z).Good U) (hr : ∀ᵐ x ∂P, O₂ ≤ (D (Z x)).V → G x = restrictField O₂ ((D (Z x)).image p (Φ x)))
    (h1 : Ob (.proper U 0) 0 B₁ O₁) (hB : closure (points B₁) ⊆ Metric.ball 0 1) {c₁ : Fld O₁ → RayPath} {c₂ : Fld O₂ → RayPath}
    (hc₁ : Reads p θ B₁ O₁ c₁) (hl₁ : ∀ φ, Ln p B₁ (rayDecode (c₁ φ))) (hc₂ : Reads p θ B₂ O₂ c₂) (hl₂ : ∀ φ, Ln p B₂ (rayDecode (c₂ φ)))
    (hE : ∀ v : ℂ, v.re < 0 → AEMeasurable (fun x => (D (Z x)).E v) P) :
    ∀ᵐ x ∂P, Ob (.proper (D (Z x)).V ((D (Z x)).mean p)) 0 B₂ O₂ →
      On (D (Z x)).E (rayDecode (c₁ (restrictField O₁ (Φ x)))).tipLog (rayDecode (c₂ (G x))).tipLog
        ((rayDecode (c₁ (restrictField O₁ (Φ x)))).exitTime B₁) ((rayDecode (c₂ (G x))).exitTime B₂) := by
  have hsU : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hO₁ : O₁ ≤ U := h1.le
  have m1 : Measurable fun x => rayDecode (c₁ (restrictField O₁ (Φ x))) :=
    measurable_rayDecode.comp (hc₁.1.comp ((N25_2.measurable_restrictField hO₁).comp hΦ))
  have m2 : Measurable fun x => rayDecode (c₂ (G x)) := measurable_rayDecode.comp (hc₂.1.comp hGm)
  have hS := on_null (P := P) h1.zero hB m1 m2 (fun x => hl₁ _) (fun x => hl₂ _) hE
    ((ae_of_ae_map hZ.aemeasurable hD).mono fun x hx => hx.lm hU)
  have : Nonempty (Fld U) := ⟨0⟩
  refine fib_rule hZ hΦ hK (A := fun z => Ob (.proper (D z).V ((D z).mean p)) 0 B₂ O₂) hS hr ?_
  filter_upwards [hD] with z hz hA Q hQ hQΦ hQZ hQr
  have h2 := mov_fixed hp hq θ hz.ch hz.pr hz.tw (O₁ := O₁) (B₁ := B₁) ⟨h1.mem, h1.zero, h1.conn, h1.inO, h1.inU⟩ hA hc₁ hc₂
  rw [← hQΦ] at h2
  filter_upwards [ae_of_ae_map hΦ.aemeasurable h2, hQZ, hQr] with x x1 x2 x3
  have x3' := x3 (by rw [x2]; exact hA.le)
  rw [x3', x2]
  exact x1

end IGBlueprint.Lib.N72_0Fin.Loc
