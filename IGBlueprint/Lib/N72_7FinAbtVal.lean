import IGBlueprint.Lib.N72_7FinAbtTur
import IGBlueprint.Lib.N72_7FinAbtZer
import IGBlueprint.Lib.N72_7FinAbtGlu
import IGBlueprint.Lib.N72_7FinAbtRnd
import IGBlueprint.Lib.N46_3FinRdXRes
import IGBlueprint.Lib.N72_3FinRnn
import IGBlueprint.Lib.N72_4FinSen

/-!
# Node 72.7, `AbtField`: the boundary value

`harm_arc`: the harmonic function of the marks on the arc beyond all marks. `bv_val`: on the free arc beyond all marks the passage field has the boundary value `beta p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good hK0)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts)
open IGBlueprint.Lib.N46_1Noise (inAtlas)
open IGBlueprint.Lib.N72_7Fin.Abf

theorem harm_arc (a : CircleWord) (q C : ℝ) {θ : ℝ} (h0 : θ - a.w ∈ Ioo 0 (2 * π)) (h : ∀ i, θ - a.v i ∈ Ioo 0 (2 * π)) :
    a.harmonic q C (cis θ) = C - (2 + a.total) / (2 * Real.sqrt q) * (θ - π) := by
  have h1 := congrFun (N21_1.harmonic_cis a q C) θ
  have hA : ∀ {t : ℝ}, t ∈ Ioo 0 (2 * π) → N21_1.A t = t / 2 - π / 2 := fun {t} ht => by
    have := N21_1.A_eq_of (θ := t) (k := 0) (by simpa using ht)
    rw [this]; push_cast; ring
  have h2 : ∑ i, a.ρ i / Real.sqrt q * N21_1.A (θ - a.v i) = (θ - π) / (2 * Real.sqrt q) * a.total - (∑ i, a.ρ i * a.v i) / (2 * Real.sqrt q) := by
    unfold CircleWord.total
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA (h i)]; ring
  simp only [Function.comp] at h1
  rw [h1, hA h0, h2]; ring

variable {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap}

/-- The marks lie between the tip and its next copy. -/
theorem mark_range (hG : Good p x.1) (i : (markedWord p).Idx) (v : ℝ≥0) : x.1.W v ≤ x.1.V i v ∧ x.1.V i v ≤ x.1.W v + 2 * π := by
  obtain ⟨i₀, j₀, o1, o2, hm, hk⟩ := hG.run.marks
  obtain ⟨k1, k2⟩ := hk v i
  unfold Radial.gap at k1 k2
  rw [N72_3Fin.all_offset, N72_3Fin.all_offset] at k1 k2
  have h1 := hm.low v
  have h2 := hm.high v
  constructor <;> linarith

/-- The value of the added function and of the harmonic function. -/
theorem val_eq (hp : Fit p) {t m c : ℝ} (hm : m = p.C - (2 + p.c) / (2 * Real.sqrt p.K) * (t - π)) (hc : c = period (dual p.K) / 2 + 2 * π * chi (dual p.K) -
    p.circular.strength p.K * t - chi (dual p.K) * (π / 2 + t)) : c - m = beta p := by
  have hK := hK0 hp
  have hs := Real.sqrt_pos.2 hK
  have h1 : p.circular.strength p.K = -chi (dual p.K) + (2 + p.c) / (2 * Real.sqrt p.K) := by
    unfold CircleWord.strength; rw [N72_4Fin.circular_total, N72_4Fin.chi_neg hK]; ring
  have h2 : period (dual p.K) = 4 * lam (dual p.K) - 4 * lam p.K := by
    rw [N72_4Fin.lam_dual' hK]; unfold period; ring
  have h3 : lam p.K = π / Real.sqrt p.K := rfl
  rw [hm, hc, h1]
  unfold beta ConeProfile.C
  rw [h2, h3]
  field_simp
  ring

/-- **The boundary value on the arc beyond all marks.** -/
theorem bv_val (hp : Fit p) (hG : Good p x.1) (hz : ∀ i, boundaryValue (inAtlas i (zb p x v)) univ 0) (h : Near p x v y ρ f) (hc : Cht x.1.W v y ρ f)
    (hw : ∀ θ ∈ Icc (y - ρ) (y + ρ), (∀ i : (markedWord p).Idx, x.1.V i v < θ) ∧ θ < x.1.W v + 2 * π) :
    boundaryValue (passageField p x f (aa x.1.W v y ρ)) (Ioo (-(1 / 2)) (1 / 2)) (beta p) := by
  have hA := hG.sound.gen
  have hK := hK0 hp
  have hπ := Near.le_pi h
  have hf := Near.free h
  set w := x.1.atCut (markedWord p) v with hwd
  set m := w.harmonic p.K p.C with hmd
  set R := x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2 with hR
  rw [field_full hK hA h hπ hc]
  refine bv_glue fun t ht => ?_
  have ht' : |t| < 1/2 := abs_lt.2 ht
  set r : ℝ := 1/2 - |t| with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hb1 : ∀ z ∈ ball (t : ℂ) r, ‖z‖ < 1/2 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - t) + t‖ := by congr 1; ring
      _ ≤ ‖z - t‖ + ‖(t:ℂ)‖ := norm_add_le _ _
      _ < 1/2 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hD : points dWin = D := N46_1Noise.dpts
  have cad : ContinuousOn (ad p y ρ 0 (-1)) (points hWin) := by
    have cmu : ContinuousOn mu (points hWin) := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hz)
    exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul (ta_lift h.pos).1)
  have cγ : ContinuousOn (fun z => ad p y ρ 0 (-1) z - m (ph y ρ z)) (ball (t : ℂ) r ∩ {z | 0 ≤ z.im}) := by
    intro z hz
    have hz1 := hb1 z hz.1
    have hz0 : 0 ≤ z.im := hz.2
    have cm : ContinuousWithinAt mu {z | 0 ≤ z.im} z := mu_cont z hz0
    have c1 : ContinuousWithinAt (ad p y ρ 0 (-1)) {z | 0 ≤ z.im} z :=
      ((continuousWithinAt_const.add (continuousWithinAt_const.mul (continuousWithinAt_const.mul (Complex.continuous_re.continuousAt.comp_continuousWithinAt cm)))).add
        (continuousWithinAt_const.mul (continuousWithinAt_const.mul (Complex.continuous_im.continuousAt.comp_continuousWithinAt cm)))).sub
          (continuousWithinAt_const.mul (ta_at hz0 (mu_lt hz0 hz1)))
    obtain ⟨s1, s2⟩ := ph_free hf h.pos hz0 hz1
    have c2 : ContinuousWithinAt (fun z => m (ph y ρ z)) {z | 0 ≤ z.im} z :=
      ContinuousAt.comp_continuousWithinAt (g := m) (f := ph y ρ) (harm_smooth p.K p.C s1 s2).continuousAt (ph_cont z hz0)
    exact (c1.sub c2).mono inter_subset_right
  have h1 := N72_4Fin.rd_neg (zero_ph (y := y) (ρ := ρ) hz h.pos ht')
  have h2 := N72_4Fin.rd_add h1 hr0 cγ (c := beta p) fun s hs => ?_
  · obtain ⟨ε, hε, a1, a2, a3, a4, a5⟩ := h2
    have hle : HB t ε ≤ hWin := fun z hz => by
      have h3 : z ∈ points (HB t ε) := hz
      rw [HB_pts] at h3; exact h3.2
    refine ⟨ε, hε, N46_3Fin.RdX.bv_up hle ?_⟩
    have hm3 : MapsTo (ph y ρ) (points hWin) (points dWin) := fun z hz => by rw [hD]; exact ph_D h.pos hz
    rw [N53_3Fin.Rd.restr hle ph_diff (ph_inj h.pos hπ) hm3 cad]
    rw [neg_zero, zero_add] at a5
    rw [← N72_4Fin.pa_mean (m := m) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (cad.mono hle) (N72_4Fin.Pex.harm_cont _ _ _)]
    simp only [zero_add] at a5
    exact a5
  · have hs1 : |s| < 1/2 := by have := hb1 _ hs; rwa [Complex.norm_real] at this
    have hs2 : ‖mu (s:ℂ)‖ < 1 := mu_lt (by simp) (by rwa [Complex.norm_real])
    obtain ⟨m1, m2⟩ := mu_real hs1
    have hθ := arc_mem (y := y) h.pos hs2
    set θ := y + ρ * (mu s).re with hθd
    obtain ⟨w1, w2⟩ := hw θ (Ioo_subset_Icc_self hθ)
    have hi : ∀ i, θ - w.v i ∈ Ioo 0 (2 * π) := fun i => by
      obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
      have h3 : w.v (N21_1Pair.cutLabel x.1 (markedWord p) v j) = x.1.V j.val v := N21_1Pair.cutLabel_v _ _ _ _
      rw [h3]
      have := mark_range hG j v
      exact ⟨by linarith [w1 j], by linarith⟩
    have h0 : θ - w.w ∈ Ioo 0 (2 * π) := by
      obtain ⟨j, -⟩ := hG.run.marks
      have h3 := mark_range hG j v
      show θ - x.1.W v ∈ _
      exact ⟨by linarith [w1 j], by linarith⟩
    have ht0 : w.total = p.c := by
      rw [← N72_3Fin.total_marked p]
      exact (Fintype.sum_equiv (N21_1Pair.cutLabel x.1 (markedWord p) v) _ _ fun i => (N21_1Pair.cutLabel_ρ x.1 (markedWord p) v i).symm).symm
    refine val_eq hp (t := θ) ?_ ?_
    · rw [ph_cis m1, hmd, harm_arc w p.K p.C h0 hi, ht0]
    · unfold ad
      rw [ta_real hs1, m1]
      push_cast
      ring

end IGBlueprint.Lib.N72_7Fin.Abt
