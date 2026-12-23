import IGBlueprint.Lib.N72_7FinCcfJmp
import IGBlueprint.Lib.N72_7FinCcfPas
import IGBlueprint.Lib.N72_7FinCcfHgt
import IGBlueprint.Lib.N72_7FinAbf
import IGBlueprint.Lib.N40_2RepNull
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# Node 72.7, `CcpField`

`ccpField`: near the corner the passage field in the chart agrees on the half disc of radius `2` with a field of a given full set of the corner data. The conditional law of the field
in the domain at a rational time, with the last mark as a function of the record (`fibre`), its law near the last mark (`law_jump`), the two values (`hgt_low`, `hgt_high`) and the
identity in the chart (`field_cor`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T hK0 i0 i1 marked_ordered ae_all used72 marginal)

namespace Ccf

open IGBlueprint.Lib.N63_3Fin (two)
open IGBlueprint.Lib.N72_7Fin.Abf (marked_strength cut_strength mu)

theorem cap_eq : capWin = hCap 2 := by
  refine TopologicalSpace.Opens.ext ?_
  have : (hCap 2 : Set ℂ) = halfDisk 2 := N27_1Q3.points_hCap 2
  rw [this]
  exact inter_comm _ _

/-- The added number. -/
def az (p : ConeProfile) (A : ℝ) : ℝ := period (dual p.K) / 2 + 2 * π * chi (dual p.K) - p.circular.strength p.K * A

theorem adc_eq (p : ConeProfile) (A ρ : ℝ) : adc p A ρ = adj (dual p.K) A ρ (az p A) (-p.circular.strength p.K) (-p.b) := funext fun z => by
  have h1 : (xi A ρ z).re = A + ρ * (mu (mo z)).re := by
    show ((A : ℂ) + ρ * mu (mo z)).re = _
    simp
  have h2 : (xi A ρ z).im = ρ * (mu (mo z)).im := by
    show ((A : ℂ) + ρ * mu (mo z)).im = _
    simp
  unfold adc adj az; rw [h1, h2]; ring

theorem bval_eq (p : ConeProfile) (r : Radial) (v : ℝ≥0) (A θ : ℝ) :
    bval (r.atCut (markedWord p) v) p.K p.C (dual p.K) A (az p A) (-p.circular.strength p.K) θ = val p r v θ := by
  unfold bval val az; ring

/-- The last mark of the word. -/
def lst (p : ConeProfile) (c : CircleWord) : ℝ := N40_2Rep.pl c (i1 p).val

theorem lst_cut (p : ConeProfile) (r : Radial) (v : ℝ≥0) : lst p (r.atCut (markedWord p) v) = r.V (i1 p).val v := by
  unfold lst N40_2Rep.pl Radial.atCut
  simp

/-- What is known of the word at the time `v`. -/
def Cond (p : ConeProfile) (ρ L R : ℝ) (c : CircleWord) : Prop := c.ordered ∧ c.strength p.K = p.circular.strength p.K ∧ Corn c (lst p c) ρ ∧
  (∀ θ ∈ Ioo (lst p c - ρ) (lst p c), bval c p.K p.C (dual p.K) (lst p c) (az p (lst p c)) (-p.circular.strength p.K) θ = L) ∧
  ∀ θ ∈ Ioo (lst p c) (lst p c + ρ), bval c p.K p.C (dual p.K) (lst p c) (az p (lst p c)) (-p.circular.strength p.K) θ = R

/-- The type of the stopped record. -/
abbrev Rd3 := ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord

/-- **The fibre at a fixed time.** -/
theorem fibre {p : ConeProfile} (hp : Fit p) {L R : ℝ} {N : Set (Fld (hCap 2))} (hN : MeasurableSet N) (hN0 : (two L R).law.map (restrictField (hCap 2)) N = 0)
    (v : ℝ≥0) {ρ : ℝ} (h0 : 0 < ρ) (hπ : ρ ≤ π) : ∀ᵐ x ∂markedLaw p, Cond p ρ L R (x.1.atCut (markedWord p) v) →
      pullAdd (hCap 2) (phc (corA p x v) ρ) (adc p (corA p x v) ρ) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) ∉ N := by
  have hK := hK0 hp
  have hspec := N35_2Fin.diskK_spec p.K (-p.b) p.C hK
  obtain ⟨M, h⟩ := N35_2Fin.exists_data hspec (marked_ordered hp.1) ((ae_all used72 hp).mono fun r h => h.1.life)
  have hg := h.given _ (N21_2Fin.recordStop_const v)
  rw [marked_strength] at hg
  have hsH : points (hCap 2) ⊆ H := by rw [N27_1Q3.points_hCap]; exact inter_subset_left
  have d1 : ∀ A : ℝ, DifferentiableOn ℂ (phc A ρ) (points (hCap 2)) := fun A => phc_diff.mono hsH
  have d2 : ∀ A : ℝ, InjOn (phc A ρ) (points (hCap 2)) := fun A => (phc_inj h0 hπ).mono hsH
  have d3 : ∀ A : ℝ, MapsTo (phc A ρ) (points (hCap 2)) (points dWin) := fun A z hz => by rw [N46_1Noise.dpts]; exact phc_D h0 (hsH hz)
  have d4 : ∀ A : ℝ, ContinuousOn (adc p A ρ) (points (hCap 2)) := fun A => by
    have cx : ContinuousOn (xi A ρ) (points (hCap 2)) := xi_cont.mono (hsH.trans up_ne)
    exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cx))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cx))).sub (continuousOn_const.mul ((twc_lift h0).1.mono hsH))
  have mj : Measurable fun q : DiskField × ℝ => pullAdd (hCap 2) (phc q.2 ρ) (adc p q.2 ρ) q.1 :=
    N29_2.measurable_pullAdd_chartFamily (fun A => phc A ρ) (fun A => adc p A ρ) d1 d2 d3
      (fun z _ => by unfold phc Abf.ph; fun_prop) d4 (fun z _ => by
        unfold adc xi twc Abf.ta Abt.yy
        have : Measurable fun A : ℝ => ((A : ℂ) + ρ * mu (mo z)) := by fun_prop
        have h1 := Complex.measurable_re.comp this
        have h2 := Complex.measurable_im.comp this
        simp only [Function.comp_def] at h1 h2
        fun_prop)
  have mn : Measurable fun g : DiskField => -g := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have ml : Measurable (lst p) := N40_2Rep.measurable_pl _
  have hE : MeasurableSet {z : Rd3 × DiskPair |
      pullAdd (hCap 2) (phc (lst p z.1.2.2) ρ) (adc p (lst p z.1.2.2) ρ) (-z.2.2) ∉ N} := by
    have h1 : Measurable fun z : Rd3 × DiskPair => ((-z.2.2, lst p z.1.2.2) : DiskField × ℝ) :=
      (mn.comp measurable_snd.snd).prodMk (ml.comp measurable_fst.snd.snd)
    exact ((mj.comp h1) hN).compl
  have : IsFiniteMeasure (diskK p.K (-p.b) p.C (markedWord p)) := ⟨by rw [h.prob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hk : 0 < dual p.K := div_pos (by norm_num) hK
  have key := N5_2Fin.ae_of_given_on hg hE (S := {z : Rd3 × DiskPair |
      pullAdd (hCap 2) (phc (lst p z.1.2.2) ρ) (adc p (lst p z.1.2.2) ρ) (-z.2.2) ∉ N}) (A := fun z => Cond p ρ L R z.2.2) (Eventually.of_forall fun z hz => by
    obtain ⟨hc, hst, hco, hl, hr⟩ := hz
    set c := z.2.2 with hcdef
    set A := lst p c with hA
    have mp : Measurable (pullAdd (hCap 2) (phc A ρ) (adc p A ρ) : DiskField → Fld (hCap 2)) := N27_1Q8.meas_pull (d1 A) (d2 A) (d3 A) (d4 A)
    have hE1 : MeasurableSet ((fun g : DiskField => pullAdd (hCap 2) (phc A ρ) (adc p A ρ) (-g)) ⁻¹' N) := (mp.comp mn) hN
    have h1 := law_jump (q := p.K) (C := p.C) hco h0 hπ hk (az p A) (-p.circular.strength p.K) (-p.b)
      (by rw [hst, N72_5Fin.chi_dual' hK]; ring) hl hr
    rw [← adc_eq] at h1
    have h2 := h1 hN0
    have e : (gffLaw dWin (c.harmonic p.K p.C)).map (fun g : DiskField => -g) = gffLaw dWin fun ζ => -c.harmonic p.K p.C ζ :=
      N34_5FinDsk.neg_law N21_1Pair.diskWin_admissible (N72_4Fin.Pex.harm_cont _ _ _)
    rw [← e, Measure.map_map mp mn, Measure.map_apply (mp.comp mn) hN, ← (hspec.2 _ hc).1.2, Measure.map_apply measurable_snd ((mp.comp mn) hN)] at h2
    exact measure_eq_zero_iff_ae_notMem.1 h2)
  filter_upwards [key] with x hx hc
  have := hx hc
  have e : lst p (x.1.atCut (markedWord p) v) = corA p x v := lst_cut p x.1 v
  show pullAdd (hCap 2) (phc (corA p x v) ρ) (adc p (corA p x v) ρ) _ ∉ N
  rw [← e]; exact this

/-- **The word at the time `v`.** -/
theorem cond_of {p : ConeProfile} (hp : Fit p) (hc : p.c = crit p.K) {x : DiskPair} (hs : St p x.1) {v : ℝ≥0} (hv : v < T p x.1)
    (ho : (x.1.atCut (markedWord p) v).ordered) {ρ h : ℝ} (hA : ArcAt p x v ρ) (hh : ArcHeight p (corF p x v ρ) h) :
    Cond p ρ h (wallHeight (dual p.K)) (x.1.atCut (markedWord p) v) := by
  have e : lst p (x.1.atCut (markedWord p) v) = corA p x v := lst_cut p x.1 v
  have hap := hs.apart hv
  have hlow := hA.low
  have htop := hA.top
  have hpos := hA.pos
  have h0 : x.1.V (i0 p) v < corA p x v - ρ := (hA.mark (i0 p)).resolve_left hap.ne
  unfold Cond
  rw [e]
  refine ⟨ho, by rw [cut_strength, marked_strength], fun θ hθ => ⟨?_, fun i => ?_⟩, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · exact cis_ne (A := x.1.W v) (abs_lt.2 ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩) (by linarith [hθ.1] : x.1.W v < θ).ne'
  · obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
    rw [N21_1Pair.cutLabel_v]
    rcases hA.mark j with h1 | h1
    · left; rw [h1]
    · right
      have h2 := (hs.range j v).1
      exact cis_ne (abs_lt.2 ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩) (h1.trans hθ.1).ne'
  · rw [bval_eq]
    obtain ⟨q, q1, -, q3⟩ := hh (-1) (by norm_num)
    obtain ⟨θ₁, h1, h2⟩ := xi_neg (A := corA p x v) hpos (y := -1) (by norm_num)
    rw [← q3]
    refine hgt_low hp hs hv ⟨h0.trans hθ.1, hθ.2⟩ (θ₁ := θ₁) ⟨h0.trans h1.1, h1.2⟩ (fun i => ?_) ?_
    · rcases hA.mark i with h3 | h3
      · right; rw [h3]; exact ⟨hθ.2, h1.2⟩
      · left; exact ⟨h3.trans hθ.1, h3.trans h1.1⟩
    · rw [← q1, ← h2]
      show _ = N72_3Fin.Lap.dn (N23_1.radialCoverInv x.1.W v ((corA p x v : ℂ) + ρ * hdc (pt ((-1 : ℝ) : ℂ))))
      rw [hdc_eq (by norm_num)]; rfl
  · rw [bval_eq]
    refine hgt_high hp hc hs ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ fun i => ?_
    rcases hA.mark i with h3 | h3
    · rw [h3]; exact hθ.1
    · linarith [hθ.1]

end Ccf

open Ccf in
/-- **The field near the corner.** -/
theorem ccpField : CcpField := by
  intro p hp hc h A hA
  have hK := hK0 hp
  have hle : hCap 2 ≤ hWin := fun z hz => by
    have h1 : z ∈ halfDisk 2 := by rw [← N27_1Q3.points_hCap]; exact hz
    exact h1.1
  have hr : Measurable (restrictField (hCap 2) : HField → Fld (hCap 2)) := N2_3R.measurable_restrictField hle
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap 2)) := LQGMetric.standardBorelSpace_distOn _
  set b := N63_3Fin.two h (wallHeight (dual p.K)) with hb
  have : IsProbabilityMeasure b.law := by rw [← two_field one_pos]; exact N7_1F.isProb_word _ _
  have h4 := ae_iff.1 (N72_5Fin.ae_image (μ := b.law) (ν := b.law.map (restrictField (hCap 2))) (F := id) hr measurable_id (by rw [Measure.map_id]) hA)
  set N := toMeasurable (b.law.map (restrictField (hCap 2))) {k | ¬∃ G, G ∈ A ∧ restrictField (hCap 2) G = id k} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : b.law.map (restrictField (hCap 2)) N = 0 := by rw [hNdef, measure_toMeasurable]; exact h4
  have hf : ∀ᵐ x ∂markedLaw p, ∀ (v : ℚ≥0) (ρ : ℚ), 0 < (ρ : ℝ) → (ρ : ℝ) ≤ π → Cond p ρ h (wallHeight (dual p.K)) (x.1.atCut (markedWord p) v) →
      pullAdd (hCap 2) (phc (corA p x v) ρ) (adc p (corA p x v) ρ) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) ∉ N := by
    simp only [ae_all_iff]
    exact fun v ρ h0 hπ => fibre hp hN hN0 v h0 hπ
  have hk : ¬ (markedWord p).killed := fun hk => by
    have := N72_3Fin.prob_rad hp
    obtain ⟨r, h2, h3⟩ := ((ae_all used72 hp).and (N21_1Pair.ae_radial_valid_all (μ := -p.b / Real.sqrt p.K) hK (marked_ordered hp.1))).exists
    have := h3.2.2 hk
    rw [h2.1.life] at this
    exact ENNReal.top_ne_zero this
  have ho := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact N21_1Parts.ae_live_cut hK (marked_ordered hp.1) hk :
    ∀ᵐ r ∂(markedLaw p).map Prod.fst, ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life → (r.atCut (markedWord p) t).ordered ∧ ¬(r.atCut (markedWord p) t).killed)
  have hs := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact ae_st hp : ∀ᵐ r ∂(markedLaw p).map Prod.fst, St p r)
  filter_upwards [hf, ho, hs] with x h1 h2 h3 v ρ a hv hArc ha hh
  have hπ : (ρ : ℝ) ≤ π := by linarith [hArc.one, Real.pi_gt_three]
  have hord := (h2 v (by rw [h3.sol.life]; exact ENNReal.coe_lt_top)).1
  have h5 := h1 v ρ hArc.pos hπ (cond_of hp hc h3 hv hord hArc hh)
  have hgen := h3.snd.gen
  have hlo : x.1.V (i0 p) v < corA p x v - ρ := (hArc.mark (i0 p)).resolve_left (h3.apart hv).ne
  have e := field_cor hK hArc.pos hπ hgen (flat_eq hArc.pos hgen (fun s hs => by
    obtain ⟨b, hb, e, -⟩ := h3.arc_order hv (ξ := s) ⟨hlo.trans hs.1, hs.2⟩
    exact ⟨b, hb.1, e⟩) ha)
  rw [cap_eq, e]
  have h6 : restrictField (hCap 2) (pullAdd hWin (phc (corA p x v) ρ) (adc p (corA p x v) ρ) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2))) =
      pullAdd (hCap 2) (phc (corA p x v) ρ) (adc p (corA p x v) ρ) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) := by
    have hH : points hWin = H := rfl
    have cx : ContinuousOn (xi (corA p x v) ρ) H := xi_cont.mono up_ne
    refine N53_3Fin.Rd.restr hle (by rw [hH]; exact phc_diff) (by rw [hH]; exact phc_inj hArc.pos hπ)
      (by rw [hH, N46_1Noise.dpts]; exact fun z hz => phc_D hArc.pos hz) ?_
    rw [hH]
    exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cx))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cx))).sub (continuousOn_const.mul (twc_lift hArc.pos).1)
  rw [h6]
  by_contra hno
  exact h5 (subset_toMeasurable _ _ fun ⟨G, g1, g2⟩ => hno ⟨G, g1, g2⟩)

end IGBlueprint.Lib.N72_7Fin
