import IGBlueprint.Lib.N37_2FinRnd
import IGBlueprint.Lib.N43_1FinClr
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N12_1FinPat

/-!
# Node 37.2: the chordal experiment near its opening

`bare_nice`: the field of a chord without forces, minus its mean, vanishes at the bank of every half disk. `cho_field`: for a
word whose marks are not in the interval of length `6R` about the opening, the cap graph of the word agrees on the field in the
half disk of radius `2R` with the cap graph of the word without forces, and the field minus the mean without forces vanishes at
the bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1Fin (kcap inest karc CapChart)
open IGBlueprint.Lib.N27_5Fin (mid points_mid)

local notation "I" => unitInterval

/-- The field in the half disk minus the mean of the chord without forces. -/
def cen (q r : ℝ) (k : Fld (hCap r)) : Fld (hCap r) := k - regular (hCap r) (Word.bare.mean q)

theorem measurable_cen (q r : ℝ) : Measurable (cen q r) := by
  have : cen q r = fun k => k + -regular (hCap r) (Word.bare.mean q) := funext fun k => sub_eq_add_neg _ _
  rw [this]; exact N25_2.measurable_add_fld _

theorem bankChart_id {r : ℝ} (hr : 0 < r) : bankChart (points hWin) r fun z => z := by
  refine ⟨hr, differentiableOn_id, injOn_id _, fun w hw => ?_, fun x _ L hL hLc => ?_⟩
  · exact hw.1
  · refine (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[halfDisk r] (x : ℂ)) _).eventually
      (hLc.isClosed.isOpen_compl.mem_nhds fun h => ?_)
    have := hL h
    exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℂ)).im from this))

/-- **The field of a chord without forces.** -/
theorem bare_nice {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂paired q Word.bare, Nice r (cen q r (restrictField (hCap r) w.2)) := by
  set m := Word.bare.mean q with hm
  have hli : LocallyIntegrableOn m (points hWin) := N4_1.locInt_mean' q _
  have hG : GFF (gffLaw hWin m) id m := N25_2.gff_gffLaw N37_3.hWin_adm hli
  have hP := hG.1
  have hlaw : (paired q Word.bare).map Prod.snd = gffLaw hWin m := N4_1.paired_snd' hq N1_3.ordered_bare
  have hs : Measurable fun g : HField => g + -regular hWin m := N25_2.measurable_add_fld _
  set μ := (gffLaw hWin m).map fun g : HField => g + -regular hWin m with hμ
  have hμP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 hP
  have hchar : ∀ φ : Test hWin, ∫ k, cis (k φ) ∂μ = charGaussian 0 (greenCov (points hWin) φ φ) := fun φ => by
    have hc : Continuous cis := by unfold cis; fun_prop
    have hcm : AEStronglyMeasurable (fun k : HField => cis (k φ)) ((gffLaw hWin m).map fun g : HField => g + -regular hWin m) :=
      (hc.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable
    rw [hμ, integral_map hs.aemeasurable hcm]
    have h1 := N26_1Fin.gff_char N37_3.hWin_adm hG φ
    set v := greenCov (points hWin) φ φ
    set a := ∫ z, m z * φ z with ha
    have h2 : ∀ g : HField, cis ((g + -regular hWin m) φ) = cis (g φ) * cis (-a) := fun g => by
      have : (g + -regular hWin m) φ = g φ + -a := by
        rw [ha, ← N25_2.regular_apply hli φ]; rfl
      rw [this]; unfold cis
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [h2]
    rw [integral_mul_const]
    have h3 : ∫ g : HField, cis (g φ) ∂gffLaw hWin m = charGaussian a v := h1
    rw [h3]
    unfold charGaussian cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 := fibre_nice N37_3.hWin_adm le_rfl (bankChart_id hr) μ hchar
  have h2 := ae_of_ae_map hs.aemeasurable h1
  rw [← hlaw] at h2
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h2] with w hw
  have hle := N24_1Fin.hCap_le_hWin r
  rw [N27_3Fin.pullAdd_self hle] at hw
  convert hw using 1
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hle]
  show restrictField (hCap r) w.2 φ - regular (hCap r) m φ = w.2 (asTest hWin φ) + -(regular hWin m (asTest hWin φ))
  rw [N2_3R.restrictField_apply hle, N25_2.regular_apply hli, N25_2.regular_apply (hli.mono_set hle), sub_eq_add_neg]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; rw [N4_7.asTest_apply hle])

/-- The first piece in a cap is read from the piece in a larger cap. -/
theorem through_twice {S K : Set Sph} (hSK : S ⊆ K) (hK : IsClosed K) (hS : IsClosed S) (c : Curve) :
    (c.through S).through K = c.through K := by
  by_cases hc : Disjoint c.trace S
  · rw [N12_1Fin.through_eq_self hc]
  have hF := N4_1.firstTime_mem c S
  have h1 : c.run (c.firstTime S) ∈ S := N4_6ClosedHit.first_hits hS hc
  have h2 : ¬ Disjoint c.trace K := fun h => hc (h.mono_right hSK)
  exact N4_6ClosedHit.through_part hF (N4_1.firstTime_le hF (hSK h1)) (N4_6ClosedHit.first_hits hK h2)

theorem karc_im_nonneg {h d : ℝ} (hh : 0 < h) (hd : 0 < d) {t : ℝ} (ht : t ∈ I) : 0 ≤ (karc h d t).im := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, N27_1Fin.karc_zero hh hd]; simp
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1, N27_1Fin.karc_one hh hd]; simp
  · exact (N27_1Fin.karc_mem hh hd ⟨h0, h1⟩).le

/-- **The chord of a word without marks near the opening.** -/
theorem cho_field {q : ℝ} (hq : 0 < q) (hG : CapVersion q (capGraph q)) {u : Word} (hu : u.legal) {R c : ℝ} (hR : 0 < R)
    (hc : 3 * R < c) (hcl : N27_1Fin.Clear u c) :
    ∀ᵐ w ∂paired q u, capGraph q (u, R, ⟨hCap (2 * R), restrictField (hCap (2 * R)) w.2⟩) =
        capGraph q (.bare, R, ⟨hCap (2 * R), restrictField (hCap (2 * R)) w.2⟩) ∧
      Nice (2 * R) (cen q (2 * R) (restrictField (hCap (2 * R)) w.2)) := by
  have hc0 : 0 < c := by linarith
  have hready : u.ready := N27_1Fin.Clear.ready hu.1 hc0 hcl
  have hmk : ∀ s, ∀ x ∈ u.sites s, c ≤ |x| := by
    rintro s x ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
    cases s
    · have h1 : x = u.xL i := by show x = (u.left.get i).1; exact (congrArg Prod.fst hi).symm
      have h2 := hcl.1 i
      rw [h1, abs_of_nonpos (by linarith)]; linarith
    · have h1 : x = u.xR i := by show x = (u.right.get i).1; exact (congrArg Prod.fst hi).symm
      have h2 := hcl.2 i
      rw [h1, abs_of_nonneg (by linarith)]; exact h2
  have h0 : ∀ s, u.cum s 0 = 0 := (N4_6.ready_of_away hu.1 fun s p hp h => by
    have := hmk s p.1 ⟨p.2, hp⟩
    rw [h, abs_zero] at this; linarith).2
  have hN : (inest id id R (6 * R)).valid :=
    (N43_1Fin.chart_id (δ := 6 * R + 1) (by linarith)).inest_valid hR (by linarith) (by linarith)
  have hun : unobstructed (inest id id R (6 * R)) u := fun s x hx hx' => by
    have h2 : x ∈ Icc (N27_1Fin.hat id id ((-(6 * R / 2) : ℝ) : ℂ)).re (N27_1Fin.hat id id ((6 * R / 2 : ℝ) : ℂ)).re := hx'
    rw [N43_1Fin.hat_id, N43_1Fin.hat_id, Complex.ofReal_re, Complex.ofReal_re] at h2
    have h3 := hmk s x hx
    have h4 := abs_le.2 h2
    linarith
  have hmid : (inest id id R (6 * R)).middle.inside = mid R (6 * R) := by
    show win (id '' kcap (R + 1) (6 * R / 3)) = win (kcap (R + 1) (6 * R / 3))
    rw [image_id]
  have hcm : hCap (2 * R) ≤ mid R (6 * R) := fun w hw => by
    show w ∈ points (mid R (6 * R))
    rw [points_mid]
    have h1 : w ∈ halfDisk (2 * R) := by
      have : w ∈ ((hCap (2 * R) : Window) : Set ℂ) := hw
      rwa [N25_5Fin.coe_hCap] at this
    have h2 : 0 < w.im := h1.1
    have h3 := mem_ball_zero_iff.1 h1.2
    have h4 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    refine ⟨h2, ?_⟩
    have h5 : ‖w‖ ^ 2 < (2 * R) ^ 2 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
    rw [show 6 * R / 3 = 2 * R by ring]
    nlinarith
  have hmH : mid R (6 * R) ≤ hWin := fun w hw => N27_5Fin.mid_up hw
  have harc : pt '' (karc R (6 * R / 4) '' I) ⊆ outerCircle R := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨v, hv, hvt⟩
    rw [OnePoint.coe_injective hvt] at hv
    have h1 := N27_1Fin.karc_normSq hR (d := 6 * R / 4) (by linarith) t
    have h2 := mem_ball_zero_iff.1 hv
    have h3 : ‖karc R (6 * R / 4) t‖ ^ 2 = (karc R (6 * R / 4) t).re ^ 2 + (karc R (6 * R / 4) t).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h4 : 0 ≤ (karc R (6 * R / 4) t).im := karc_im_nonneg hR (by linarith) ht
    have h5 : ‖karc R (6 * R / 4) t‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
    nlinarith
  have hS : IsClosed (pt '' (karc R (6 * R / 4) '' I)) :=
    ((isCompact_Icc.image_of_continuousOn (N27_1Fin.contDiff_karc (n := 0)).continuous.continuousOn).image OnePoint.continuous_coe).isClosed
  have hbare := (hG.2 _ N36_2Fin.bare_legal R hR).and (bare_nice hq (r := 2 * R) (by linarith))
  have h1 := N43_1Fin.bare_transfer hq hN hready hun h0 hbare
  rw [N43_1Fin.edge_id hR (by linarith), hmid] at h1
  filter_upwards [h1, hG.2 _ hu R hR] with w' ⟨w, ⟨h2, h3⟩, h4, h5⟩ h6
  have h7 : restrictField (hCap (2 * R)) w.2 = restrictField (hCap (2 * R)) w'.2 := by
    rw [← N43_1Fin.restrict_restrict hcm hmH, ← N43_1Fin.restrict_restrict hcm hmH, h5]
  have hcl' := N24_1Fin.isClosed_outer R
  have h8 : w.1.through (outerCircle R) = w'.1.through (outerCircle R) := by
    rw [← through_twice harc hcl' hS, ← through_twice harc hcl' hS w'.1, h4]
  have h2 : capGraph q (.bare, R, ⟨hCap (2 * R), restrictField (hCap (2 * R)) w.2⟩) = w.1.through (outerCircle R) := h2
  rw [h7] at h2 h3
  exact ⟨h6.trans (h8.symm.trans h2.symm), h3⟩

end IGBlueprint.Lib.N37_2Fin
