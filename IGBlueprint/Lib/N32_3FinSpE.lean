import IGBlueprint.Lib.N32_3FinSpD

/-!
# Node 32.3: `splitStep`

`approx`: a test is replaced by the sum of a test on each side, chosen from a countable list by the windows; the residual field does
not see the difference in the limit. `int_slices`: an integral vanishes if it does on the values of an index. `splitStep`: an event
which is read from the field and from a larger record, and depends on one side only, is known from the smaller record and the field
on that side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N32_3FinSp
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin LQGMetric N30_4FinFld N2_3 N25_4Fin
open IGBlueprint.Lib.N32_3Fin (Parts Seen Ker SplitStep)

/-- The two Laplacians with index `i`. -/
def lft (i : ℕ) : PlaneTest := lapT i.unpair.1
def rgt (i : ℕ) : PlaneTest := lapT i.unpair.2
/-- The test without the two Laplacians. -/
def res (χ : PlaneTest) (i : ℕ) : PlaneTest := χ - (lft i + rgt i)

section Approx
variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {H M : Ω → PlaneField} {O A B : Ω → Window} {Z : Ω → X}

theorem res_cov {O A B : Window} (hO : ZBAdmissible O) (hP : Parts O A B) (χ : PlaneTest) {i j : ℕ} {η : ℝ}
    (hi : kSet (ix i).1 ⊆ points A ∧ greenCov (points A) (rem χ i) (rem χ i) ≤ η)
    (hj : kSet (ix j).1 ⊆ points B ∧ greenCov (points B) (rem χ j) (rem χ j) ≤ η) :
    greenCov (points O) (res χ (Nat.pair i j)) (res χ (Nat.pair i j)) ≤ 2 * η := by
  obtain ⟨hA, hB⟩ := adm_parts hO hP
  have e : ∀ z, res χ (Nat.pair i j) z = χ z - (lapT i z + lapT j z) := fun z => by
    show χ z - (lapT (Nat.pair i j).unpair.1 z + lapT (Nat.pair i j).unpair.2 z) = _
    rw [Nat.unpair_pair]
  rw [gc_split hO hP, gc_loc hA (σ := rem χ i) fun z hz => ?_, gc_loc hB (σ := rem χ j) fun z hz => ?_]
  · linarith [hi.2, hj.2]
  · rw [e, off_of_supp (supp_lapT hi.1) hP.2 z hz, zero_add]; rfl
  · rw [e, off_of_supp (supp_lapT hj.1) hP.2.symm z hz, add_zero]; rfl

/-- **A test is approximated by a test on each side.** -/
theorem approx (hA : Recovers P Z A) (hB : Recovers P Z B) (hH : AEMeasurable H P)
    (hM : GreenGiven P (readSigma P Z) H M fun x => points (O x)) (hO : ∀ᵐ x ∂P, ZBAdmissible (O x))
    (hP : ∀ᵐ x ∂P, Parts (O x) (A x) (B x)) (χ : PlaneTest) :
    ∃ L : ℕ → Ω → ℕ, (∀ k, AEMeasurable (L k) P) ∧ (∀ k i, Known P (readSigma P Z) (L k ⁻¹' {i})) ∧
      (∀ k, ∀ᵐ x ∂P, tsupport (lft (L k x) : ℂ → ℝ) ⊆ points (A x) ∧ tsupport (rgt (L k x) : ℂ → ℝ) ⊆ points (B x)) ∧
      ∀ᵐ x ∂P, Tendsto (fun k => H x (res χ (L k x)) - M x (res χ (L k x))) atTop (𝓝 0) := by
  obtain ⟨hZ, a, ha, h1⟩ := hA
  obtain ⟨-, b, hb, h2⟩ := hB
  have hη : ∀ k : ℕ, (0 : ℝ) < (1/4) ^ k := fun k => by positivity
  choose J hJ hJs using fun k => exists_idx χ (hη k)
  let l : ℕ → X → ℕ := fun k z => Nat.pair (J k (a z)) (J k (b z))
  have hl : ∀ k, Measurable (l k) := fun k =>
    (Measurable.of_discrete (f := fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp (((hJ k).comp ha).prodMk ((hJ k).comp hb))
  let L : ℕ → Ω → ℕ := fun k x => Nat.pair (J k (A x)) (J k (B x))
  have hL : ∀ k, ∀ᵐ x ∂P, L k x = l k (Z x) := fun k => by
    filter_upwards [h1, h2] with x c1 c2
    show Nat.pair _ _ = Nat.pair _ _
    rw [c1, c2]
  have hLm : ∀ k, AEMeasurable (L k) P := fun k => ((hl k).comp_aemeasurable hZ).congr ((hL k).mono fun x hx => hx.symm)
  have hLk : ∀ k i, Known P (readSigma P Z) (L k ⁻¹' {i}) := fun k i =>
    known_of hZ (hl k (measurableSet_singleton i)) ((hL k).mono fun x hx => by
      show L k x = i ↔ l k (Z x) = i
      rw [hx])
  refine ⟨L, hLm, hLk, fun k => ?_, ?_⟩
  · filter_upwards [hO, hP] with x c1 c2
    obtain ⟨d1, d2⟩ := adm_parts c1 c2
    refine ⟨?_, ?_⟩
    · show tsupport (lapT (Nat.pair (J k (A x)) (J k (B x))).unpair.1 : ℂ → ℝ) ⊆ _
      rw [Nat.unpair_pair]; exact supp_lapT (hJs k _ d1).1
    · show tsupport (lapT (Nat.pair (J k (A x)) (J k (B x))).unpair.2 : ℂ → ℝ) ⊆ _
      rw [Nat.unpair_pair]; exact supp_lapT (hJs k _ d2).1
  · refine N30_2FinD.ae_zero (C := 16) (fun k => ?_) (by norm_num) fun k => ?_
    · have c1 : Measurable fun q : PlaneField × ℕ => q.1 (res χ q.2) :=
        measurable_from_prod_countable_left fun i => measurable_distOn_apply (res χ i)
      exact (c1.comp_aemeasurable (hH.prodMk (hLm k))).sub (c1.comp_aemeasurable (hM.1.prodMk (hLm k)))
    · refine N25_5Fin.lintegral_index_le (sig_le Z)
        (F := fun i x => ENNReal.ofReal ((H x (res χ i) - M x (res χ i)) ^ 2)) (J := L k) (hLk k) fun i S hS hSi => ?_
      have hC : (0 : ℝ) < 2 * (1/4) ^ k := by positivity
      refine (sq_on (sig_le Z) hH hM (hO.mono fun x hx => ⟨le_top, hx⟩) _ hS hC ?_).trans_eq ?_
      · filter_upwards [hSi, hO, hP] with x c1 c2 c3 c4
        obtain ⟨d1, d2⟩ := adm_parts c2 c3
        rw [← c1 c4]
        exact res_cov c2 c3 χ (hJs k _ d1) (hJs k _ d2)
      · congr 2; ring

end Approx

section Slices
variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem known_inter {S T : Set Ω} (h : Known P G S) (h' : Known P G T) : Known P G (S ∩ T) := by
  obtain ⟨C, hC, h1⟩ := h
  obtain ⟨D, hD, h2⟩ := h'
  exact ⟨C ∩ D, @MeasurableSet.inter _ G _ _ hC hD, by filter_upwards [h1, h2] with x a b using and_congr a b⟩

omit [IsProbabilityMeasure P] in
/-- **An integral which vanishes on the values of an index.** -/
theorem int_slices {L : Ω → ℕ} (hL : AEMeasurable L P) {f : Ω → ℂ} (hf : Integrable f P)
    (h : ∀ i, ∫ x, wt (L ⁻¹' {i}) x * f x ∂P = 0) : ∫ x, f x ∂P = 0 := by
  have hn : ∀ i, NullMeasurableSet (L ⁻¹' {i}) P := fun i => hL.nullMeasurable (measurableSet_singleton i)
  have hu : ⋃ i, L ⁻¹' {i} = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨L x, rfl⟩
  have h1 := integral_iUnion_ae (μ := P) (f := f) hn (fun i j hij => Disjoint.aedisjoint
    (disjoint_left.2 fun x hx hx' => hij (hx.symm.trans hx'))) hf.integrableOn
  rw [hu, Measure.restrict_univ] at h1
  rw [h1]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rw [← h i, ← integral_indicator₀ (hn i)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ L ⁻¹' {i}
  · show indicator _ f x = _ * f x
    rw [indicator_of_mem hx, wt_mem hx, one_mul]
  · show indicator _ f x = _ * f x
    rw [indicator_of_notMem hx, wt_not hx, zero_mul]

/-- **The limit in the approximation of a test.** -/
theorem lim_char {H M : Ω → PlaneField} (hH : AEMeasurable H P) (hM : AEMeasurable M P) {χ : PlaneTest} {L : ℕ → Ω → ℕ}
    (hL : ∀ k, AEMeasurable (L k) P)
    (hr : ∀ᵐ x ∂P, Tendsto (fun k => H x (res χ (L k x)) - M x (res χ (L k x))) atTop (𝓝 0)) {q : Ω → ℂ} (hq : Integrable q P)
    (h : ∀ k i, ∫ x, wt (L k ⁻¹' {i}) x * (q x * (cis (M x (res χ i)) * cis (H x (lft i + rgt i)))) ∂P = 0) :
    ∫ x, q x * cis (H x χ) ∂P = 0 := by
  have hm : ∀ (K : Ω → PlaneField) (f : ℕ → PlaneTest) (k : ℕ), AEMeasurable K P → Wgt P mΩ fun x => cis (K x (f (L k x))) :=
    fun K f k hK => by
      have c1 : Measurable fun q : PlaneField × ℕ => q.1 (f q.2) :=
        measurable_from_prod_countable_left fun i => measurable_distOn_apply (f i)
      exact Wgt.char (c1.comp_aemeasurable (hK.prodMk (hL k))).aestronglyMeasurable
  have hw : ∀ k, Wgt P mΩ fun x => cis (M x (res χ (L k x))) * cis (H x (lft (L k x) + rgt (L k x))) := fun k =>
    (hm M (res χ) k hM).mul (hm H (fun i => lft i + rgt i) k hH)
  have hi : ∀ k, Integrable (fun x => q x * (cis (M x (res χ (L k x))) * cis (H x (lft (L k x) + rgt (L k x))))) P := fun k =>
    ((hw k).int_mul hq).congr (ae_of_all _ fun x => mul_comm _ _)
  have h0 : ∀ k, ∫ x, q x * (cis (M x (res χ (L k x))) * cis (H x (lft (L k x) + rgt (L k x)))) ∂P = 0 := fun k => by
    refine int_slices (hL k) (hi k) fun i => (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h k i)
    by_cases hx : x ∈ L k ⁻¹' {i}
    · have e : L k x = i := hx
      show _ * (_ * (cis (M x (res χ (L k x))) * cis (H x (lft (L k x) + rgt (L k x))))) = _
      rw [e]
    · show _ * _ = _ * _
      rw [wt_not hx, zero_mul, zero_mul]
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun x => ‖q x‖) (fun k => (hi k).1) hq.norm
    (F := fun k x => q x * (cis (M x (res χ (L k x))) * cis (H x (lft (L k x) + rgt (L k x)))))
    (f := fun x => q x * cis (H x χ)) (fun k => ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ((hw k).2 x)) ?_
  · simp only [h0] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  · filter_upwards [hr] with x hx
    have e : ∀ k, q x * (cis (M x (res χ (L k x))) * cis (H x (lft (L k x) + rgt (L k x)))) =
        q x * (cis (H x χ) * cis (-(H x (res χ (L k x)) - M x (res χ (L k x))))) := fun k => by
      rw [← cis_add, ← cis_add]
      congr 2
      have : H x χ = H x (res χ (L k x)) + H x (lft (L k x) + rgt (L k x)) := by
        rw [← map_add]; congr 1; unfold res; abel
      rw [this]; ring
    simp only [e]
    have h1 := (continuous_cis.tendsto _).comp hx.neg
    rw [neg_zero, show cis 0 = 1 by simp [cis]] at h1
    have h2 := (h1.const_mul (cis (H x χ))).const_mul (q x)
    rwa [mul_one] at h2

end Slices

/-- **An event which depends on one side only.** -/
theorem splitStep : SplitStep := by
  intro Ω X Y _ _ _ P _ Z Q H M N O V A B E E₀ hH hQZ hA hB hK hK' hP hE hE' hE₀ hEE hBV
  have hZ := hA.1
  have hGQ := sig_mono hQZ
  have hGF := sig_mono (seen_fst hA hH)
  have hQ := sig_le (P := P) Q
  have hF := sig_le (P := P) (Seen Z A H)
  have hG := sig_le (P := P) Z
  obtain ⟨u, hu, hu1, huE⟩ := exists_prob hF (E := E) (by obtain ⟨C, hC, h⟩ := hE; exact ⟨C, hQ _ hC, h⟩)
  have hw : Wgt P (readSigma P (Seen Z A H)) fun x => (u x : ℂ) :=
    ⟨(Complex.measurable_ofReal.comp hu).stronglyMeasurable.aestronglyMeasurable, fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hu1 x).1]; exact (hu1 x).2⟩
  have wE : Wgt P (readSigma P Q) (wt E) := Wgt.event hE
  have hqi : Integrable (fun x => wt E x - (u x : ℂ)) P := (wE.mono hQ).int.sub (hw.mono hF).int
  -- the parts of the larger window
  have hPV : ∀ᵐ x ∂P, x ∈ E₀ → Parts (V x) (V x ⊓ A x) (B x) := by
    filter_upwards [hP, hBV] with x h1 h2 h3
    obtain ⟨h4, h5⟩ := h2 h3
    refine ⟨Subset.antisymm (fun z hz => ?_) (union_subset (fun z hz => hz.1) h4), h1.2.mono_left fun z hz => hz.2⟩
    rcases h1.1.subset (h5 hz) with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h
  -- all characters
  have key : ∀ (w : Ω → ℂ) (χ : PlaneTest), Wgt P (readSigma P Z) w →
      ∫ x, w x * (wt E x - (u x : ℂ)) * cis (H x χ) ∂P = 0 := fun w χ hw0 => by
    obtain ⟨L, hL, hLk, hLs, hr⟩ := approx hA hB hH hK.law hK.adm hP χ
    refine lim_char hH hK.law.1 hL hr ((hw0.mono hG).int_mul hqi) fun k i => ?_
    have hw1 : Wgt P (readSigma P Z) fun x => wt (L k ⁻¹' {i}) x * (w x * cis (M x (res χ i))) :=
      (Wgt.event (hLk k i)).mul (hw0.mul (Wgt.char (mean_aesm hK.law _)))
    have hs : ∀ᵐ x ∂P, wt (L k ⁻¹' {i}) x * (w x * cis (M x (res χ i))) ≠ 0 →
        tsupport (lft i : ℂ → ℝ) ⊆ points (A x) ∧ tsupport (rgt i : ℂ → ℝ) ⊆ points (B x) := by
      filter_upwards [hLs k] with x hx h
      have hxi : L k x = i := by
        by_contra h'
        exact left_ne_zero_of_mul h (wt_not h')
      rwa [hxi] at hx
    have hsame := same_mean hGQ hQ hH hK.law hK'.law hK.adm hK'.adm (known_inter hE₀ (known_win hB (rgt i))) (rgt i) (by
      filter_upwards [hK.adm, hK'.adm, hP, hPV] with x c1 c2 c3 c4 ⟨c5, c6⟩
      rw [gc_off c1 c3 (off_of_supp c6 c3.2.symm), gc_off c2 (c4 c5) (off_of_supp c6 (c4 c5).2.symm)])
    have := split_two hGQ hGF hQ hF hH hK'.law hK'.adm hE hw huE hK.law.1 (mean_aesm hK.law (rgt i)) (aesm_gc hB (rgt i))
      (rd_known hA hH (lft i)) hw1 (hs.mono fun x hx h => (hx h).1)
      (by
        filter_upwards [halfStep P Z H M O A B hH hA hB hK hP (rgt i), hs, hK.adm, hP] with x c1 c2 c3 c4 h
        rw [c1 (c2 h).2, char_ev _ (gc_nonneg (adm_parts c3 c4).2 _), show cis 0 = 1 by simp [cis], one_mul])
      (by
        filter_upwards [hsame, hs, hEE] with x c1 c2 c3 h1 h2
        exact c1 ⟨c3 h1, (c2 h2).2⟩)
      (by
        filter_upwards [hs, hEE, hPV, hK'.adm, hP] with x c1 c2 c3 c4 c5 h1 h2
        have d := c3 (c2 h1)
        exact ⟨gc_sum c4 d (off_of_supp (c1 h2).1 c5.2) (off_of_supp (c1 h2).2 d.2.symm), gc_nonneg (adm_parts c4 d).2 _⟩)
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ * (_ * (wt E x - (u x : ℂ)) * (_ * _)) = _
    ring
  -- the event is read from the record and the field
  obtain ⟨C, hC, hEC⟩ := N22_1Fin.known_read hE'
  let Z' := hZ.mk Z
  let H' := hH.mk H
  have hZ' : Measurable Z' := hZ.measurable_mk
  have hH' : Measurable H' := hH.measurable_mk
  have zero : ∀ D, MeasurableSet[observed fun x => (Z' x, H' x)] D → ∫ x in D, (wt E x - (u x : ℂ)) ∂P = 0 := fun D hD => by
    refine zeroC hZ' hH' (fun (χ : PlaneTest) g => cis (g χ)) (fun χ => measurable_cis.comp (measurable_distOn_apply χ))
      (fun χ g => (norm_cis _).le) (fun χ => ⟨-χ, fun g => ?_⟩) (fun μ ν _ _ h => N21_2Fin.finite_law_fld h) hqi
      (fun S hS χ => ?_) hD
    · show cis (g (-χ)) = _
      rw [map_neg]
      unfold cis
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    · rw [← key _ χ (Wgt.event (known_fun hZ hS))]
      refine integral_congr_ae ?_
      filter_upwards [hZ.ae_eq_mk, hH.ae_eq_mk] with x b1 b2
      show wt S (Z' x) * _ * cis (H' x χ) = wt S (Z x) * _ * cis (H x χ)
      rw [b1, b2]
  let D : Set Ω := (fun x => (Z' x, H' x)) ⁻¹' C
  have hDo : MeasurableSet[observed fun x => (Z' x, H' x)] D := ⟨C, hC, rfl⟩
  have hDm : MeasurableSet D := (hZ'.prodMk hH') hC
  have hED : ∀ᵐ x ∂P, x ∈ E ↔ x ∈ D := by
    filter_upwards [hEC, hZ.ae_eq_mk, hH.ae_eq_mk] with x b1 b2 b3
    refine b1.trans ?_
    show (Z x, H x) ∈ C ↔ (Z' x, H' x) ∈ C
    rw [b2, b3]
  have hui : Integrable u P := Integrable.of_bound (hu.mono hF le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hu1 x).1]; exact (hu1 x).2)
  have r1 : ∫ x in D, (1 - u x) ∂P = 0 := by
    have h1 := zero D hDo
    rw [setIntegral_congr_ae (g := fun x => ((1 - u x : ℝ) : ℂ)) hDm (hED.mono fun x hx hxD => by
      rw [wt_mem (hx.2 hxD)]; push_cast; rfl)] at h1
    exact Complex.ofReal_eq_zero.1 ((integral_ofReal (𝕜 := ℂ)).symm.trans h1)
  have r2 : ∫ x in Dᶜ, u x ∂P = 0 := by
    have h1 := zero Dᶜ (@MeasurableSet.compl _ _ (observed fun x => (Z' x, H' x)) hDo)
    rw [setIntegral_congr_ae (g := fun x => ((-u x : ℝ) : ℂ)) hDm.compl (hED.mono fun x hx hxD => by
      rw [wt_not fun h => hxD (hx.1 h)]; push_cast; ring)] at h1
    have h2 : ∫ x in Dᶜ, -u x ∂P = 0 := Complex.ofReal_eq_zero.1 ((integral_ofReal (𝕜 := ℂ)).symm.trans h1)
    rw [integral_neg, neg_eq_zero] at h2
    exact h2
  have s1 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sub_nonneg.2 (hu1 x).2)
    ((integrable_const (1 : ℝ)).sub hui).integrableOn).1 r1
  have s2 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hu1 x).1) hui.integrableOn).1 r2
  refine ⟨u ⁻¹' {1}, hu (measurableSet_singleton 1), ?_⟩
  filter_upwards [hED, (ae_restrict_iff' hDm).1 s1, (ae_restrict_iff' hDm.compl).1 s2] with x b1 b2 b3
  rw [b1]
  constructor
  · intro h
    have : 1 - u x = 0 := b2 h
    show u x = 1
    linarith
  · intro h
    by_contra h'
    have h1 : u x = 0 := b3 h'
    have h2 : u x = 1 := h
    linarith

end IGBlueprint.Lib.N32_3FinSp
