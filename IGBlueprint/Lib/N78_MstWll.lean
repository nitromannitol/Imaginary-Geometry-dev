import IGBlueprint.Lib.N78_MstWal

/-!
# Node 78.1, the Markov step: the harmonic part of a local record on the wall

`WallFix` is `WallStep` with a changed conclusion: the harmonic part can be CHOSEN with the values of the mean on the wall. For a given harmonic part
the words of `WallStep` say nothing on the event where it is not the density of a distribution, since `regular` has no meaning there.
`wallFix : WallFix`. On that event the harmonic part is replaced by `m + sg p` with a point `p` of the set, which has the same `regular`;
off the event it is kept, and 25.5 (`N43_5Fin.oddStep`) is used for the enlarged centred record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mst

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mct

/-- The harmonic part of a local record can be chosen with the values of the mean on the wall, off the set. -/
def WallFix : Prop :=
  ∀ (m : ℂ → ℝ), Harmonic H m →
    ∀ (K : Type) [MeasurableSpace K] (L : HField → K) (S : K → Set Sph), Measurable L → SetRec S → Loc m L S →
      ∃ g : K → ℂ → ℝ, LocalLines (gffLaw hWin m) id L (fun k => pt ⁻¹' S k) g ∧
        ∀ᵐ h ∂gffLaw hWin m, ∀ t : ℝ, (t : ℂ) ∉ closure (pt ⁻¹' S (L h)) →
          Tendsto (fun u => g (L h) u - m u) (𝓝[H] (t : ℂ)) (𝓝 0)

theorem mean_zero : N43_5Fin.Mean fun _ : ℂ => (0 : ℝ) :=
  ⟨fun _ _ => InnerProductSpace.harmonicAt_const 0, 0, fun _ _ => by simp⟩

/-- **The wall values from the kernel of the enlarged record.** -/
theorem odd_off {K : Type} [MeasurableSpace K] {S : K → Set Sph} {m : ℂ → ℝ} (hm : Harmonic H m) {L : HField → K} (hL : Measurable L)
    {N : K → HField} {E : Set K} (hE : MeasurableSet E)
    (k : N43_5Fin.Kern (gffLaw hWin fun _ => 0) (bigF E L (regular hWin m)) (bigS S E)
      fun u => bigN N E (regular hWin m) (bigF E L (regular hWin m) u)) :
    ∀ᵐ h ∂gffLaw hWin m, L h ∉ E → inheritsOn H (H \ pt ⁻¹' S (L h)) (regular hWin fun _ => 0) (N (L h) - regular hWin m) := by
  have hmi := N37_3Cy.locInt_harmH hm
  have hz : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points hWin) := locallyIntegrableOn_zero
  have hgff := N25_2.gff_gffLaw N37_3.hWin_adm hz
  have hP : IsProbabilityMeasure (gffLaw hWin fun _ => 0) := hgff.1
  have hc : ∀ φ : HTest, ∫ h : HField, cis (h φ) ∂gffLaw hWin (fun _ => 0) = charGaussian (∫ z, (0 : ℝ) * φ z) (greenCov H φ φ) := fun φ => by
    have h1 := N42_1Fin.char_gff hz φ 1
    simp only [one_mul, one_pow] at h1
    simpa only [zero_mul] using h1
  have hodd := N43_5Fin.oddStep _ _ _ _ _ _ _ _ mean_zero hgff (N43_5Fin.kern_triv mean_zero hc) k
    (N30_2Ker.readSigma_mono (f := fun _ => ()) measurable_const (ae_of_all _ fun _ => rfl)) (ae_of_all _ fun h => ⟨empty_subset _, by
      rw [sdiff_empty]; show IsConnected halfᶜ; exact N15_3Acc.isConnected_compl_half⟩)
  have h1 := N25_2.map_eq_gffLaw_zero N37_3.hWin_adm ((N25_2.gff_iff hmi).1 (N25_2.gff_gffLaw N37_3.hWin_adm hmi)).2.2
  have h2 : gffLaw hWin (fun _ => 0) = (gffLaw hWin m).map fun h : HField => h - regular hWin m := h1.symm
  rw [h2] at hodd
  filter_upwards [ae_of_ae_map (N25_2.measurable_sub_fld _).aemeasurable hodd] with h a hy
  rw [sdiff_empty] at a
  simpa only [bigF, bigS, bigN, sub_add_cancel, hy, ite_false] using a

/-- **`WallFix`.** -/
theorem wallFix : WallFix := by
  intro m hm K _ L S hL hS ⟨g, hg⟩
  have hQ : IsProbabilityMeasure (gffLaw hWin m) := N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N37_3Cy.locInt_harmH hm)
  obtain ⟨N, hN, hgN, hI⟩ := loc_int hS hL hg
  have hI0 : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  set J : HField := regular hWin fun z => m z + sg Complex.I z with hJ
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set E : Set K := {k | N k = J} ∩ {k | Disjoint (pt ⁻¹' S k) H}ᶜ with hEd
  have hE : MeasurableSet E := (hN (measurableSet_singleton J)).inter (meas_disj hS QuantumZipper.isOpen_H).compl
  have hp : ∀ k : K, ∃ p : ℂ, k ∈ E → p ∈ H ∧ pt p ∈ S k := fun k => by
    by_cases hk : k ∈ E
    · obtain ⟨p, h1, h2⟩ := Set.not_disjoint_iff.1 hk.2
      exact ⟨p, fun _ => ⟨h2, h1⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose p hp using hp
  -- off `E` the harmonic part is a density
  have hrep : ∀ᵐ h ∂gffLaw hWin m, L h ∉ E → Rep (g (L h)) := by
    filter_upwards [hgN, hg.1] with h h1 h2 hE'
    by_contra hn
    have h3 : N (L h) = J := h1.symm.trans (regular_junk hn (not_rep_sg hm hI0))
    refine hE' ⟨h3, fun hd => hn (rep_harm ?_)⟩
    have h4 : H \ pt ⁻¹' S (L h) = H := sdiff_eq_left.2 hd.symm
    have h5 : Harmonic (H \ pt ⁻¹' S (L h)) (g (L h)) := h2
    rwa [h4] at h5
  have hpart : ∀ᵐ h ∂gffLaw hWin m, L h ∉ E → Harmonic (H \ pt ⁻¹' S (L h)) (fun z => g (L h) z - m z) ∧
      Represents (N (L h) - regular hWin m) (H \ pt ⁻¹' S (L h)) fun z => g (L h) z - m z := by
    filter_upwards [hgN, hg.1, hrep] with h h1 h2 h3 hE'
    have h4 : Harmonic (H \ pt ⁻¹' S (L h)) (g (L h)) := h2
    refine ⟨fun z hz => (h4 z hz).sub (hm z hz.1), fun φ hφ => ?_⟩
    have c1 : ContinuousOn (g (L h)) (tsupport φ) := fun z hz => (h4 z (hφ hz)).1.continuousAt.continuousWithinAt
    have c2 : ContinuousOn m (tsupport φ) := fun z hz => (hm z (hφ hz).1).1.continuousAt.continuousWithinAt
    show N (L h) φ - regular hWin m φ = _
    rw [← h1, rep_spec (h3 hE'), rep_spec (rep_harm hm),
      ← integral_sub (N4_5ZM.integrable_mul_of_cont φ c1) (N4_5ZM.integrable_mul_of_cont φ c2)]
    exact integral_congr_ae (.of_forall fun z => (sub_mul _ _ _).symm)
  have hodd := odd_off hm hL hE (big_kern hS hm hL hN hI hE (hpart.mono fun h a hy => ⟨_, a hy⟩))
  refine ⟨fun k => if k ∈ E then fun z => m z + sg (p k) z else g k, ⟨?_, L, hL, .rfl, ?_⟩, ?_⟩
  · filter_upwards [hg.1] with h h1
    by_cases hy : L h ∈ E
    · simp only [hy, ite_true]
      have hpk := hp _ hy
      exact fun z hz => (hm z hz.1).add (sg_harm hpk.1 z ⟨hz.1, fun e => hz.2 (by rw [mem_singleton_iff.1 e]; exact hpk.2)⟩)
    · simp only [hy, ite_false]
      exact h1
  · refine green_of_int (A := fun k => H \ pt ⁻¹' S k) hL hN (cov_meas hS) (fun k φ => cov_nonneg (isOpen_off hS k) sdiff_subset φ) hI ?_
    filter_upwards [hgN] with h h1
    by_cases hy : L h ∈ E
    · simp only [hy, ite_true]
      exact (regular_junk (not_rep_sg hm (hp _ hy).1) (not_rep_sg hm hI0)).trans hy.1.symm
    · simp only [hy, ite_false]
      exact h1
  · filter_upwards [hodd, hpart] with h h1 h2 t ht
    by_cases hy : L h ∈ E
    · simp only [hy, ite_true, add_sub_cancel_left]
      exact sg_wall (hp _ hy).1 t
    · simp only [hy, ite_false]
      have h3 := N78_Mco.wall_of_inherits mean_zero (isOpen_off hS _) (h2 hy).1 (h2 hy).2 (h1 hy) t ht
      simpa only [sub_zero] using h3

end IGBlueprint.Lib.N78_Mst
