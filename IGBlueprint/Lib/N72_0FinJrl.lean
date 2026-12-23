import IGBlueprint.Lib.N72_0FinJri
import IGBlueprint.Lib.N72_0FinJrk

/-!
# Node 72.0, JoinStep: from one word to another

`join_core`: let two words have the same start, total weight and `kap`, and let the marks of the second lie between the extreme marks of the first. A property of the
driver and of the field in an inner window which holds almost surely for the second word holds almost surely for the first word on the event that its marks never
meet the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N47_2Fin

variable {q b C C' : ℝ} {a a' : CircleWord}

theorem arcK_mono {α β e e' : ℝ} (h : e ≤ e') : arcK α β e ⊆ arcK α β e' := by
  refine image_mono (prod_mono (Icc_subset_Icc_left (by linarith)) (Icc_subset_Icc (by linarith) (by linarith)))

theorem arcN_mono {α β e e' : ℝ} (h : e ≤ e') : arcN α β e ⊆ arcN α β e' := by
  refine image_mono (prod_mono (Ioo_subset_Ioo_left (by linarith)) (Ioo_subset_Ioo (by linarith) (by linarith)))

/-- A shift which vanishes on a window is not seen there. -/
theorem restrict_shift {f : ℂ → ℝ} {O : Window} (hO : O ≤ dWin) (hf : LocallyIntegrableOn f (points dWin)) (h0 : ∀ z ∈ points O, f z = 0) (k : DiskField) :
    restrictField O (k + regular dWin f) = restrictField O k := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hO, N2_3R.restrictField_apply hO, add_apply, N25_2.regular_apply hf]
  have : ∫ z, f z * asTest dWin φ z = 0 := by
    rw [← integral_zero ℂ ℝ]
    congr 1
    funext z
    rw [N2_3.coe_asTest φ (φ.tsupport_subset.trans hO)]
    by_cases hz : z ∈ points O
    · rw [h0 z hz, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]
  rw [this, add_zero]

theorem locInt_harm (a : CircleWord) (q C : ℝ) : LocallyIntegrableOn (a.harmonic q C) (points dWin) := by
  rw [points_dWin']
  exact ((N21_1.harmonic_harmonic a q C).continuousOn).locallyIntegrableOn isOpen_ball.measurableSet

/-- The law of the shifted field. -/
theorem map_shift {m f : ℂ → ℝ} (hm : LocallyIntegrableOn m (points dWin)) (hf : LocallyIntegrableOn f (points dWin)) :
    (gffLaw dWin m).map (fun k => k + regular dWin f) = gffLaw dWin (m + f) := by
  have hreg : regular dWin (m + f) = regular dWin m + regular dWin f :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply (hm.add hf), add_apply, N25_2.regular_apply hm, N25_2.regular_apply hf, ← integral_add]
      · congr 1; funext z; simp only [Pi.add_apply]; ring
      · exact N37_3.integrable_mul_test_of_loc hm φ
      · exact N37_3.integrable_mul_test_of_loc hf φ
  rw [diskGffLaw_eq_map_add hm, diskGffLaw_eq_map_add (hm.add hf), Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _), hreg]
  congr 1
  funext T
  simp only [Function.comp_apply, add_assoc]

/-- The marks never meet the driver. -/
def Inner (a : CircleWord) (r : Radial) : Prop := ∀ i t, r.gap a i t ∈ Ioo 0 (2 * π)

theorem gap0 {μ ε : ℝ} {r : Radial} (h : Rg q μ a ε a r) (i : a.Idx) : r.gap a i 0 = a.gap i := N35_2Fin.gap_start h.start (N35_2Fin.sib_refl a) i

/-- **From one word to another.** -/
theorem join_core (hq : 0 < q) (b : ℝ) (ha : a.legal) (ha' : a'.legal) (hw : a.w = a'.w) (ht : a.total = a'.total) (hk : kap q C a = kap q C' a')
    {i₁ i₂ : a.Idx} (h₁ : ∀ i, a.gap i₁ ≤ a.gap i) (h₂ : ∀ i, a.gap i ≤ a.gap i₂) (hm : ∀ j, a'.gap j ∈ Icc (a.gap i₁) (a.gap i₂))
    {O : Window} {ρ : ℝ} (hρ : ρ < 1) (hO : ∀ z ∈ points O, ‖z‖ < ρ) {Q : Angle → Fld O → Prop}
    (hQ : ∀ᵐ x ∂diskK q b C' a', Q x.1.W (restrictField O x.2)) :
    ∀ᵐ x ∂diskK q b C a, Inner a x.1 → Tendsto x.1.tip atTop (𝓝 0) → Q x.1.W (restrictField O x.2) := by
  have hOD : O ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [points_dWin']; exact mem_ball_zero_iff.2 ((hO z hz).trans hρ)
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  obtain ⟨ε', hε', hcl'⟩ := N35_2Fin.exists_cls ha'
  have hL := N35_2Fin.diskK_spec q b C hq
  have hL' := N35_2Fin.diskK_spec q b C' hq
  have hp : IsProbabilityMeasure (diskK q b C a) := hL.1.2 a ha.1
  have hp' : IsProbabilityMeasure (diskK q b C' a') := hL'.1.2 a' ha'.1
  obtain ⟨g, hgl, hgr⟩ := readings hq b a.total (kap q C a)
  have hstr : a.strength q = a'.strength q := by unfold CircleWord.strength; rw [ht]
  set α := a.w + a.gap i₁ with hα
  set β := a.w + a.gap i₂ with hβ
  have hαβ : α ≤ β := by simp only [hα, hβ]; linarith [h₁ i₂]
  -- the good samples of the second word
  let good : Radial → DiskField → Prop := fun r k => Rg q (b / √q) a' ε' a' r ∧ Rds q b a.total g a' r k ∧ Q r.W (restrictField O k)
  obtain ⟨hGm, hGa⟩ := (IGBlueprint.Lib.jointDisk_spec (b := b) hq).2 C' a' ha'
  set G : DiskField → Radial := fun h => IGBlueprint.jointDisk q b ((C', a'), h)
  have h1 : ∀ᵐ x ∂diskK q b C' a', good (G x.2) x.2 := by
    filter_upwards [hGa, ae_pair (hL'.2 a' ha'.1).1.1 (ae_rg (μ := b / √q) hq hε' hcl'), hgr a' C' ha' ht.symm hk.symm, hQ] with x e0 e1 e2 e3
    rw [e0]; exact ⟨e1, e2, e3⟩
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  have hst : StdAe (diskK q b C' a') := stdAe_pair ((ae_pair (hL'.2 a' ha'.1).1.1 (ae_rg (μ := b / √q) hq hε' hcl')).mono fun x hx => hx.gp.cset)
  have h2 : ∀ᵐ k ∂gffLaw dWin (a'.harmonic q C'), good (G k) k := by
    rw [← (hL'.2 a' ha'.1).1.2]
    exact ae_map_of_ae' (p := fun k => good (G k) k) measurable_snd hst (stdAe_std _) h1
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη : ∀ n, 0 < η n := fun n => by positivity
  choose f V hfi hVD hVN hf0 hac using fun n => exists_shift (α := α) (β := β) hq hw ht hk hαβ
    (fun i => ⟨by simp only [hα]; linarith [h₁ i], by simp only [hβ]; linarith [h₂ i]⟩)
    (fun i => ⟨by rw [← hw]; simp only [hα]; linarith [(hm i).1], by rw [← hw]; simp only [hβ]; linarith [(hm i).2]⟩) (hη n)
  have h3 : ∀ᵐ x ∂diskK q b C a, ∀ n, good (G (x.2 + regular dWin (f n))) (x.2 + regular dWin (f n)) := by
    refine ae_all_iff.2 fun n => ?_
    have h4 := (hac n).ae_le h2
    rw [← map_shift (locInt_harm a q C) (hfi n), ← (hL.2 a ha.1).1.2] at h4
    exact ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h4)
  filter_upwards [h3, ae_pair (hL.2 a ha.1).1.1 (ae_rg (μ := b / √q) hq hε hcl), hgr a C ha rfl rfl,
    ae_pair (hL.2 a ha.1).1.1 (Vis.all_gen hq ha)] with x h3 hr hR hA hin hl
  obtain ⟨B, -, -, hrun, hWB⟩ := hr.good.run
  have hF := run_force hrun hWB
  have c₁ := force_char (hF i₁) (hin i₁)
  have c₂ := force_char (hF i₂) (hin i₂)
  have w0 : x.1.W 0 = a.w := hr.W_zero
  have e₁ : x.1.W (0 : ℝ).toNNReal + x.1.gap a i₁ (0 : ℝ).toNNReal = α := by rw [Real.toNNReal_zero, w0, gap0 hr]
  have e₂ : x.1.W (0 : ℝ).toNNReal + x.1.gap a i₂ (0 : ℝ).toNNReal = β := by rw [Real.toNNReal_zero, w0, gap0 hr]
  obtain ⟨e, he0, -, hoff, hdom⟩ := exists_collar hA hl c₁ c₂ (by rw [e₁, e₂]; exact hαβ)
  simp only [e₁, e₂] at hoff hdom
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min e (1 - ρ) from lt_min he0 (by linarith))
  have n1 : η n ≤ e := hn.le.trans (min_le_left _ _)
  have n2 : η n ≤ 1 - ρ := hn.le.trans (min_le_right _ _)
  obtain ⟨g1, g2, g3⟩ := h3 n
  set k' := x.2 + regular dWin (f n)
  have w0' : (G k').W 0 = a.w := g1.W_zero.trans hw.symm
  have key := joined hε hε' hr g1 hstr hw hgl hR g2 c₁ c₂
    (fun i => by simp only [e₁, e₂]; rw [gap0 hr, w0]; exact ⟨by simp only [hα]; linarith [h₁ i], by simp only [hβ]; linarith [h₂ i]⟩)
    (fun j => by simp only [e₁, e₂]; rw [gap0 g1, w0']; exact ⟨by simp only [hα]; linarith [(hm j).1], by simp only [hβ]; linarith [(hm j).2]⟩)
    hA (fun t h => hoff t (arcK_mono n1 h)) (fun t => (arcN_mono n1).trans (hdom t)) (hVD n) (hVN n) (restrict_shift (hVD n) (hfi n) (hf0 n) x.2).symm
  have hOV : ∀ z ∈ points O, f n z = 0 := fun z hz => hf0 n z (hVN n ⟨mem_ball_zero_iff.2 ((hO z hz).trans hρ), by
    rintro ⟨p, hp, rfl⟩
    have h5 := hO _ hz
    have h6 := hp.1.1
    rw [plr, norm_mul, ncis, mul_one, Complex.norm_real, Real.norm_eq_abs] at h5
    linarith [le_abs_self p.1]⟩)
  rw [restrict_shift hOD (hfi n) hOV, ← key] at g3
  exact g3

end IGBlueprint.Lib.N72_0Fin.Loj
