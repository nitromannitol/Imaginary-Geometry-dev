import IGBlueprint.Lib.N72_7FinAcvRot
import IGBlueprint.Lib.N72_7FinAcvWd
import IGBlueprint.Lib.N72_7FinAcnMix
import IGBlueprint.Lib.N72_7FinAcnAsm
import IGBlueprint.Lib.N72_7FinAcw
import IGBlueprint.Lib.N72_2FinFoP
import IGBlueprint.Lib.N72_2FinLegJun
import IGBlueprint.Lib.N43_4FinJrt
import IGBlueprint.Lib.N51_3FinBra
import IGBlueprint.Lib.N63_3FinSkp
import IGBlueprint.Lib.N63_7FinCur

/-!
# Node 72.7, `WinStep`: one window for a random word

`Rl`: the relation between the path, the word and the field for one window: the path is good, and at each time of a countable set, as long as the path is in the window, it is an
initial part of the chord; and the chord does not hit `y`. `rl_fib`: for each word this holds almost surely. `rl_null`: it is null-measurable for each random word. `rl_rnd`: so it
holds for each random word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS ze ze_im chS_cont Vp Pw XF Reg follow_wide)
open IGBlueprint.Lib.N61_2Fin (rotH)

variable {p : ConeProfile} {y ρ e : ℝ} {b : CircleWord} {l : List ℂ} {M c : ℝ} {r : Radial}

/-- The times. -/
def Tm : Set ℝ≥0 := range fun q : ℚ => (q : ℝ).toNNReal

theorem tm_dense : Dense Tm :=
  DenseRange.comp (g := Real.toNNReal) (Function.Surjective.denseRange fun x => ⟨(x : ℝ), Real.toNNReal_coe⟩) (Rat.denseRange_cast (𝕜 := ℝ)) continuous_real_toNNReal

theorem tm_zero : 0 ∈ Tm := ⟨0, by simp⟩

theorem tm_count : Tm.Countable := countable_range _

/-- The chord of the window. -/
def Cf (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (q : CircleWord × DiskPair) : Curve := crd p.K (opb q.1 e).word (mpF p e l M c (q.1, q.2.2))

theorem cf_meas (he : e ∈ Ioo 0 (2 * π)) : Measurable (Cf p e l M c) := by
  have h1 : Measurable fun q : CircleWord × DiskPair => mpF p e l M c (q.1, q.2.2) := (mpF_meas he).comp (measurable_fst.prodMk measurable_snd.snd)
  exact (meas_crd p.K).comp ((((opb_meas e).comp measurable_fst).prodMk (measurable_const (a := (0 : ℝ)))).prodMk h1)

/-- **The relation of one window.** -/
def Rl (p : ConeProfile) (y e : ℝ) (l : List ℂ) (M c : ℝ) (F : Sph → Sph) (q : CircleWord × DiskPair) : Prop :=
  Gd q.1 q.2.1 ∧ (Cf p e l M c q).trace ⊆ closure half ∧ realPt (px y e q.1.w) ∉ (Cf p e l M c q).trace ∧
    ∀ t ∈ Tm, Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)

theorem rl_null (he : e ∈ Ioo 0 (2 * π)) {F : Sph → Sph} (hF : Continuous F) {m : Measure (CircleWord × DiskPair)} (h : ∀ᵐ q ∂m, Gd q.1 q.2.1) :
    NullMeasurableSet {q | Rl p y e l M c F q} m := by
  have mC := cf_meas (p := p) (l := l) (M := M) (c := c) he
  have mP : Measurable fun q : CircleWord × DiskPair => (realPt (px y e q.1.w) : Sph) :=
    PathMeasurable.measurable_pt.comp (Complex.measurable_ofReal.comp ((num_meas y e).1.comp measurable_fst))
  have h1 : MeasurableSet {q : CircleWord × DiskPair | (Cf p e l M c q).trace ⊆ closure half} := mC half_meas
  have h2 : MeasurableSet {q : CircleWord × DiskPair | realPt (px y e q.1.w) ∉ (Cf p e l M c q).trace} := ((mP.prodMk mC) N43_4Fin.measurableSet_mem_trace).compl
  have h3 : ∀ t ∈ Tm, NullMeasurableSet {q | Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)} m := fun t _ => by
    have hA := af_meas h t
    have a1 : NullMeasurableSet {q | Disjoint (Af t q).trace (Ke e l M c)} m := hA.nullMeasurableSet_preimage (N4_1.measurableSet_disjoint_trace ke_compact)
    have a2 : NullMeasurableSet {q | (Af t q).Prefix ((Cf p e l M c q).map F)} m :=
      (hA.prodMk ((N61_1.measurable_cmap hF).comp mC).aemeasurable).nullMeasurableSet_preimage N64_3Fin.measurableSet_prefix
    have e1 : {q | Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)} =
        {q | Disjoint (Af t q).trace (Ke e l M c)}ᶜ ∪ {q | (Af t q).Prefix ((Cf p e l M c q).map F)} := by
      ext q; exact imp_iff_not_or
    rw [e1]; exact a1.compl.union a2
  have e2 : {q | Rl p y e l M c F q} = {q | Gd q.1 q.2.1} ∩ ({q | (Cf p e l M c q).trace ⊆ closure half} ∩ ({q | realPt (px y e q.1.w) ∉ (Cf p e l M c q).trace} ∩
      ⋂ t ∈ Tm, {q | Disjoint (Af t q).trace (Ke e l M c) → (Af t q).Prefix ((Cf p e l M c q).map F)})) := by
    ext q; simp only [Rl, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  rw [e2]
  exact gd_meas.nullMeasurableSet.inter (h1.nullMeasurableSet.inter (h2.nullMeasurableSet.inter (NullMeasurableSet.biInter tm_count h3)))

theorem cum_px (h0 : 0 < ρ) (h : Far p y ρ e b) : (opb b e).word.cum .right (px y e b.w) = p.c := by
  rw [N8_3Fin.cum_beyond, tot_far h0 h]
  intro m hm
  rw [word_far h0 h] at hm
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hm
  obtain ⟨h1, h2⟩ := px_mark h0 h i
  rw [abs_of_pos h1]; exact h2.le

/-- As long as the path is in the window, the time of exit has not come. -/
theorem le_time (g : N72_2Fin.Fo.Geo (wn b e l M c)) {r : Radial} (hr : Reg (wn b e l M c) r) {t : ℝ≥0}
    (h : ∀ v ∈ r.trace t, v ≠ (opb b e).poleImage ∧ (opb b e).inv v ∈ Vp (ze e) l M c) : t ≤ (wn b e l M c).time r := by
  refine le_csInf (hr.exists_exit g) fun u hu => ?_
  by_contra hc
  exact hu (h _ ⟨u, ⟨zero_le, (not_le.1 hc).le⟩, rfl⟩).2

theorem rot_back (w : ℝ) (q : Sph) : rotH (-w) (rotH w q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe v =>
    show pt (cis (-w) * (cis w * v)) = pt v
    rw [← mul_assoc, cis_mul, neg_add_cancel]; simp [cis]

/-- **Turning the relation.** -/
theorem turn_iff (hr : Whole r) (he : e ∈ Ioo 0 (2 * π)) {F : Sph → Sph} (hF : Continuous F) (hFe : ∀ q ∈ closure half, F q = chS (opb b0 e) q)
    (t : ℝ≥0) (h : DiskField) {C : Curve} (hC : C.trace ⊆ closure half) :
    (Af t (b, (r, h))).Prefix (C.map F) ↔ ∃ τ ∈ Icc (0 : ℝ) 1, r.arc t = (C.part 0 τ).map (chS (opb b e)) := by
  rw [pre_iff hF, af_eq hr]
  refine exists_congr fun τ => and_congr_right fun hτ => ?_
  have hs : (C.part 0 τ).trace ⊆ closure half := (N63_7Fin.trace_begin hτ).trans hC
  have hB : ContinuousOn (chS (opb b e)) (C.part 0 τ).trace := (chS_cont (ze_im he)).mono hs
  have e1 : (C.part 0 τ).map F = ((C.part 0 τ).map (chS (opb b e))).map (rotH (-b.w)) := by
    rw [N67_1Fin.map_map' hB (rotH (-b.w)).continuous.continuousOn]
    refine N60_4Fin.map_congr fun q hq => ?_
    rw [hFe q (hs hq), Function.comp_apply, chS_rot (b := b), rot_back]
  rw [e1]
  constructor
  · intro h1
    have h2 := congrArg (fun A : Curve => A.map (rotH b.w)) h1
    have k : ∀ A : Curve, (A.map (rotH (-b.w))).map (rotH b.w) = A := fun A => by
      rw [N67_1Fin.map_map' (rotH (-b.w)).continuous.continuousOn (rotH b.w).continuous.continuousOn]
      refine N60_4Fin.map_self fun q _ => ?_
      have := rot_back (-b.w) q
      rwa [neg_neg] at this
    simpa only [k] using h2
  · intro h1; rw [h1]

/-- **For each word.** -/
theorem rl_fib (hp : Fit p) (hc : crit p.K < p.c) (h0 : 0 < ρ) (h : Far p y ρ e b) (hw : Pw (ze e) l M c) {F : Sph → Sph} (hF : Continuous F)
    (hFe : ∀ q ∈ closure half, F q = chS (opb b0 e) q) :
    (diskK p.K (-p.b) p.C b).map (fun r => mpF p e l M c (b, r.2)) ≪ (opb b e).word.field p.K ∧ ∀ᵐ r ∂diskK p.K (-p.b) p.C b, Rl p y e l M c F (b, r) := by
  have hK : 4 < p.K := hp.1.1
  have hK0 : 0 < p.K := by linarith
  have g := h.geo h0 hw
  have hl : (opb b e).word.legal := (legal_far hK hp.2.2 h0 h).1
  obtain ⟨h1, h2⟩ := follow_wide (b := -p.b) (C := p.C) hK0 g h.wd.legal hl
  have e1 : (fun r : DiskPair => mpF p e l M c (b, r.2)) = fun r => XF g p.K (-p.b) p.C r.2 := funext fun r => mpF_eq h0 h g r.2
  have hac : (diskK p.K (-p.b) p.C b).map (fun r => mpF p e l M c (b, r.2)) ≪ (opb b e).word.field p.K := by rw [e1]; exact h1
  refine ⟨hac, ?_⟩
  have mm : Measurable fun r : DiskPair => mpF p e l M c (b, r.2) := (mpF_meas (h.ioo h0)).comp (measurable_const.prodMk measurable_snd)
  have x0 := h.px_pos h0
  have k1 : ∀ᵐ d ∂(opb b e).word.field p.K, (crd p.K (opb b e).word d).trace ⊆ closure half ∧ realPt (px y e b.w) ∉ (crd p.K (opb b e).word d).trace := by
    have a1 := N63_3Fin.graph_ae hK0 hl half_meas ((N72_2Fin.Leg.chordal_sites hK hl).mono fun c h => h.1)
    have a2 := N63_3Fin.graph_ae hK0 hl (N15_3.measurableSet_mem_trace' (realPt (px y e b.w))).compl
      (N51_3Fin.miss_point hK0 hl.1 (s := .right) (by simpa [Side.ray, Side.sign] using x0) (fun s h _ => hl.2 _ s h) (by rw [abs_of_pos x0, cum_px h0 h]; exact hc))
    filter_upwards [a1, a2] with d d1 d2 using ⟨d1, d2⟩
  have k2 := ae_of_ae_map mm.aemeasurable (hac.ae_le k1)
  filter_upwards [gd_ae hK0 h.wd.legal, k2, h2] with r r1 r2 r3
  obtain ⟨w1, w2, w3⟩ := gd_good r1
  refine ⟨r1, r2.1, r2.2, fun t _ hd => ?_⟩
  obtain ⟨r, d⟩ := r
  refine (turn_iff w1 (h.ioo h0) hF hFe t d r2.1).2 ?_
  obtain ⟨τ, hτ, h5⟩ := r3.2 t (le_time g r3.1 ((ke_iff w1 t d).1 hd))
  refine ⟨τ, hτ, h5.trans ?_⟩
  show _ = ((crd p.K (opb b e).word (mpF p e l M c (b, d))).part 0 τ).map _
  rw [mpF_eq h0 h g d]
  rfl

end IGBlueprint.Lib.N72_7Fin.Acn
