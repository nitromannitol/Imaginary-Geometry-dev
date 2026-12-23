import IGBlueprint.Lib.N80_4FinLnk
import IGBlueprint.Lib.N80_4FinGlu

/-!
# Node 80.4: the piece `FieldExtension`

`fieldExtension_of_law`: `FieldExtension p` from the law of the field code alone.  The chain of codes is the one of the other group
(`P37_fieldExtension.lean`); its step kernels are the link kernels of `N80_4FinLnk`, so `GrowthCode` is not needed.
-/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross

/-- A joint law of cuts and codes, with the code law of each cut, sits on the good codes. -/
theorem ae_goodF (p : PairParameters) (M : OuterObservation) (Q : Measure (ℕ → AnnularCut)) (n : ℕ)
    (hout : ∀ᵐ I ∂Q, (I n).outer = M) (P : Measure ((ℕ → AnnularCut) × (ℕ → Code)))
    (hP : ∀ f : AnnularCut × Code → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) :
    ∀ᵐ x ∂P, GoodF M (x.1 n) (x.2 n) := by
  set S : Set (AnnularCut × Code) := {z | GoodF M z.1 z.2} with hSd
  have hS : MeasurableSet S := measurableSet_goodF M
  have hind : Measurable (Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞)) := measurable_one.indicator hS.compl
  have h0 : ∫⁻ x, Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (x.1 n, x.2 n) ∂P = 0 := by
    refine (hP _ hind).trans ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hout] with I hI
    have hm : Measurable fun c : Code => Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (I n, c) :=
      Measurable.comp (g := Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞))
        (f := fun c : Code => ((I n, c) : AnnularCut × Code)) hind measurable_prodMk_left
    refine (lintegral_map hm (measurable_code _)).trans ((lintegral_congr fun h => ?_).trans lintegral_zero)
    have hmem : (I n, code (I n).window h) ∈ S := goodF_code hI h
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
  have hpm : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => (x.1 n, x.2 n) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  have h2 := (lintegral_eq_zero_iff (hind.comp hpm)).1 h0
  filter_upwards [h2] with x hx
  by_contra hne
  have hmem : (x.1 n, x.2 n) ∈ Sᶜ := hne
  have hx' : Sᶜ.indicator (1 : AnnularCut × Code → ℝ≥0∞) (x.1 n, x.2 n) = 0 := hx
  rw [Set.indicator_of_mem hmem] at hx'
  simp at hx'

/-- What holds at almost every cut of the chain holds at almost every grown cut. -/
theorem ae_growth_of_ae (p : PairParameters) (hp : p.good) (hN : N79_1) (Q : Measure (ℕ → AnnularCut)) (n : ℕ) (s' : ℝ)
    [SigmaFinite (Q.map fun I => I (n + 1))]
    (hgood : ∀ᵐ J ∂(Q.map fun I => I (n + 1)), GoodCut p J ∧ s' ∈ Ioo 0 J.modulus)
    (hmk : ∀ f : AnnularCut → ℝ≥0∞, Measurable f →
      ∫⁻ I, f (I n) ∂Q = ∫⁻ I, ∫⁻ J, f J ∂(I (n + 1)).growthLaw p s' ∂Q)
    {T : AnnularCut → Prop} (hT : ∀ᵐ J ∂(Q.map fun I => I n), T J) :
    ∀ᵐ I ∂Q, ∀ᵐ J ∂(I (n + 1)).growthLaw p s', T J := by
  have hn : ∀ k, Measurable fun I : ℕ → AnnularCut => I k := fun k => measurable_pi_apply k
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hT)
  have hind : Measurable (N.indicator (1 : AnnularCut → ℝ≥0∞)) := measurable_one.indicator hNm
  have h1 : ∫⁻ I, ∫⁻ J, N.indicator (1 : AnnularCut → ℝ≥0∞) J ∂(I (n + 1)).growthLaw p s' ∂Q = 0 := by
    rw [← hmk _ hind, ← lintegral_map hind (hn n), lintegral_indicator_one hNm]
    exact hN0
  have hKm : AEMeasurable (fun I : ℕ → AnnularCut => (I (n + 1)).growthLaw p s') Q :=
    (aemeasurable_growthLaw p hp hN _ s' hgood).comp_aemeasurable (hn (n + 1)).aemeasurable
  have h2 := (lintegral_eq_zero_iff' ((Measure.measurable_lintegral hind).comp_aemeasurable hKm)).1 h1
  filter_upwards [h2] with I hI
  have h3 : ∫⁻ J, N.indicator (1 : AnnularCut → ℝ≥0∞) J ∂(I (n + 1)).growthLaw p s' = 0 := hI
  rw [lintegral_indicator_one hNm] at h3
  exact measure_mono_null hsub h3

/-- The chain of codes, from the law of the field code alone. -/
theorem exists_chain_of_law (p : PairParameters) (hp : p.good) (hLaw : LawCode p)
    (hN : N79_1) (M : OuterObservation) (hm : M.matched p) (s : ℕ → ℝ)
    (hs0 : ∀ n, 0 < s n) (hsm : StrictMono s) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q]
    (hQn : ∀ n, SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I)
    (hmk : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) :
    ∃ P : Measure ((ℕ → AnnularCut) × (ℕ → Code)), P.map Prod.fst = Q ∧
      (∀ n (f : AnnularCut × Code → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) ∧
      ∀ᵐ x ∂P, ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) ∧ GoodF M (x.1 n) (x.2 n) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hneC : Nonempty AnnularCut := ⟨AnnularCut.mk M M.paths.1 0 0 0 0⟩
  have hn : ∀ k, Measurable fun I : ℕ → AnnularCut => I k := fun k => measurable_pi_apply k
  have hgood := good_of_chain p M hm s Q hae
  have hprob : ∀ n, ∀ᵐ J ∂(Q.map fun I => I n), IsProbabilityMeasure (J.gaussian p) := fun n =>
    @prob_of_good p hLaw _ (hQn n) ((hgood n).mono fun J hJ => hJ.1)
  choose κC hκCM hκC using fun k => @exists_codeKernel p hLaw _ (hQn k) ((hgood k).mono fun J hJ => hJ.1)
  have hgrowAE : ∀ n, ∀ᵐ J ∂(Q.map fun I => I (n + 1)), GoodCut p J ∧ s n ∈ Ioo 0 J.modulus := by
    intro n
    refine ae_map_of_ae Q (hn (n + 1)) ?_
    filter_upwards [hae] with I hI
    obtain ⟨hmk1, hsep, hout, hmod⟩ := hI.1 (n + 1)
    refine ⟨⟨hmk1, hsep, by rw [hout]; exact hm⟩, ⟨hs0 n, ?_⟩⟩
    rw [hmod]; exact hsm (Nat.lt_succ_self n)
  have hκg : ∀ n, ∀ᵐ J ∂(Q.map fun I => I (n + 1)), ∀ᵐ x ∂J.growthLaw p (s n),
      κC n x = (x.gaussian p).map (code x.window) := fun n =>
    ae_map_of_ae Q (hn (n + 1)) (@ae_growth_of_ae p hp hN Q n (s n) (hQn (n + 1)) (hgrowAE n)
      (fun f hf => hmk n (fun w => f w.2) (hf.comp measurable_snd)) _ (hκC n))
  choose Γ hΓM hΓ using fun n => @exists_linkKernel p hp hN M hneC _ (hQn (n + 1)) (s n) (κC n) (κC (n + 1))
    (hκCM n) (hκCM (n + 1)) (by
      filter_upwards [hgrowAE n, hgood (n + 1), hprob (n + 1)] with J h1 h2 h3
      exact ⟨h1, h2.2.1, h3⟩) (hκC (n + 1)) (hκg n)
  have hΓQ : ∀ n, ∀ᵐ I ∂Q, (Γ n (I (n + 1))).map Prod.fst = κC (n + 1) (I (n + 1)) ∧
      ∀ φ : AnnularCut × Code → ℝ≥0∞, Measurable φ →
        ∫⁻ z, φ (linkMap (fun z : AnnularCut × Code => maskF M z.1 z.2) z).1 ∂Γ n (I (n + 1)) =
          ∫⁻ x, ∫⁻ c, φ (x, c) ∂κC n x ∂(I (n + 1)).growthLaw p (s n) :=
    fun n => ae_of_ae_map (hn (n + 1)).aemeasurable (hΓ n)
  have hstep : ∀ n (φ : (ℕ → AnnularCut) × (AnnularCut × Code) → ℝ≥0∞), Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κC n (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap (fun z : AnnularCut × Code => maskF M z.1 z.2) z).1)
          ∂Γ n (I (n + 1)) ∂Q := by
    intro n φ hφ
    have hΦ1 : Measurable fun w : (ℕ → AnnularCut) × AnnularCut => ∫⁻ c, φ (w.1, (w.2, c)) ∂κC n w.2 :=
      Measurable.lintegral_kernel_prod_right' (κ := (κC n).comap Prod.snd measurable_snd)
        (f := fun q : ((ℕ → AnnularCut) × AnnularCut) × Code => φ (q.1.1, (q.1.2, q.2)))
        (hφ.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    refine (hmk n _ hΦ1).trans (lintegral_congr_ae ?_)
    filter_upwards [hΓQ n] with I hI
    exact (hI.2 (fun w => φ (fun k => I (n + 1 + k), w)) (hφ.comp measurable_prodMk_left)).symm
  have hmarg : ∀ n (ψ : (ℕ → AnnularCut) × Code → ℝ≥0∞), Measurable ψ →
      ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), z.1) ∂Γ n (I (n + 1)) ∂Q =
        ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), c) ∂κC (n + 1) (I (n + 1)) ∂Q := by
    intro n ψ hψ
    refine lintegral_congr_ae ?_
    filter_upwards [hΓQ n] with I hI
    have hm2 : Measurable fun c : Code => ψ (fun k => I (n + 1 + k), c) := hψ.comp measurable_prodMk_left
    exact (lintegral_map hm2 measurable_fst).symm.trans (by rw [hI.1])
  obtain ⟨P, hP1, hP2, hP3⟩ := chain_exists (fun z : AnnularCut × Code => maskF M z.1 z.2) (measurable_maskF M)
    κC Γ Q hstep hmarg
  have hP2' : ∀ n (f : AnnularCut × Code → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q :=
    fun n f hf => (hP2 n f hf).trans (lintegral_congr_ae ((ae_of_ae_map (hn n).aemeasurable (hκC n)).mono
      fun I h => congrArg (fun μ => ∫⁻ c, f (I n, c) ∂μ) h))
  refine ⟨P, hP1, hP2', ?_⟩
  filter_upwards [hP3, ae_all_iff.2 fun n => ae_goodF p M Q n (hae.mono fun I h => (h.1 n).2.2.1) P (hP2' n)]
    with x h1 h2 n
  exact ⟨h1 n, h2 n⟩

end Piece

/-- **`FieldExtension`** from the law of the field code alone. -/
theorem fieldExtension_of_law (p : PairParameters) (hp : p.good) (hLaw : LawCode p) : FieldExtension p := by
  intro hN M hM hm s hs0 hsm _ Q hQ hQn hae _ hmk
  have := hQ
  obtain ⟨P, hP1, hP2, hP3⟩ := Piece.exists_chain_of_law p hp hLaw hN M hm s hs0 hsm Q hQn hae hmk
  obtain ⟨R, hR1, hR2⟩ := Piece.exists_field M hM s Q hae P hP1 hP3
  refine ⟨R, hR1, fun n => Piece.conditional_of_lintegral p hLaw M hM hm s Q n (hQn n) hae R hR1 ?_⟩
  intro f hf
  rw [hR2 n f hf, hP2 n f hf]

end IGBlueprint.Root80_4

#print axioms IGBlueprint.Root80_4.fieldExtension_of_law
