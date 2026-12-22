import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N25_3FinHarm

/-!
# Node 25.1: the germ mean

`exists_germMean`: for a regular unseen set read from a record with local events, there is one mean
`M` such that `h = M + N`, given the germ of any record from which the unseen set is read, and given
that record and the pinned mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  LQGMetric.MarkovAsm N22_1Fin N25_2Pin

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E}
  {A : Ω → Window} {N : TestC → Ω → ℝ} {M : Ω → Fld b.U}

theorem compact_out {U V : Opens ℂ} (hV : V ≤ U) {K : Set ℂ} (hK : IsCompact K)
    (hKV : K ⊆ (V : Set ℂ)) : ∃ n₀, ∀ n ≥ n₀, K ⊆ (out U V n : Set ℂ) := by
  obtain ⟨n₀, h0⟩ := hK.elim_directed_cover (fun n => (out U V n : Set ℂ))
    (fun n => (out U V n).isOpen) (hKV.trans (out_sup hV)) fun n m =>
      ⟨max n m, out_mono U V (le_max_left n m), out_mono U V (le_max_right n m)⟩
  exact ⟨n₀, fun n hn => h0.trans (out_mono U V hn)⟩

/-- Laplacians supported in the unseen set belong to the residual field. -/
theorem resid_lap {F : Fd b P h r} (hN : Resid F Z A N) (hr : Reg b P A)
    (f : zsSub (b.U : Set ℂ)) {K : Set ℂ} (hK : IsCompact K) (hf : tsupport f.1 ⊆ K) :
    ∀ᵐ x ∂P, K ⊆ points (A x) → N (extC b.U (cmTestOn f)) x = h x (cmTestOn f) := by
  obtain ⟨k, hk, h1⟩ := hN.tendsto hr (extC b.U (cmTestOn f))
  filter_upwards [h1, hr.le, hr.adm, F.iso.lap f] with x h2 h3 h4 h5 hKA
  obtain ⟨n₀, hn₀⟩ := compact_out h3 hK hKA
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n₀] with j hj
  have h6 := hn₀ (k j) (hj.trans hk.le_apply)
  let f' : zsSub (out b.U (A x) (k j) : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, hf.trans h6⟩
  have h7 : rv (out b.U (A x) (k j)) (extC b.U (cmTestOn f)) = gd (up f) := by
    have e : extC b.U (cmTestOn f) = cmTest (zsTest f'.2) := by
      ext z; rw [coe_extC]; rfl
    rw [e]; exact rv_lap (adm_out h4 _) f'
  show _ = F.iso.L (rv (out b.U (A x) (k j)) (extC b.U (cmTestOn f))) x
  rw [h7]; exact h5.symm

theorem harmonic_M {F : Fd b P h r} (hN : Resid F Z A N) (hr : Reg b P A)
    (hM : ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x) :
    ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x)) := by
  have h1 : ∀ᵐ x ∂P, ∀ (s : Finset ℕ) (hs : N2_3.oWin s ≤ b.U) (j : ℕ × ℕ),
      N2_3.kSet s ⊆ points (A x) →
        M x (cmTestOn (N25_3Fin.incl hs (toZs (distGen (N2_3.oWin s) j)))) = 0 := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun hs => ae_all_iff.2 fun j => ?_
    let f := N25_3Fin.incl hs (toZs (distGen (N2_3.oWin s) j))
    have hf : tsupport f.1 ⊆ N2_3.kSet s :=
      (toZs (distGen (N2_3.oWin s) j)).2.2.2.trans (N2_3.oSet_subset_kSet s)
    filter_upwards [hM (cmTestOn f), resid_lap hN hr f (N2_3.isCompact_kSet s) hf] with x h2 h3 h4
    show M x (cmTestOn f) = 0
    rw [h2, h3 h4, sub_self]
  filter_upwards [h1, hr.le] with x h2 h3
  exact N25_3Fin.harmonic_of_count h3 (M x) h2

omit [IsProbabilityMeasure P] in
/-- The Green variance is read from the unseen set. -/
theorem known_var (hr : Reg b P A) (hG : G ≤ mΩ) (hA : Recorded P G A) (φ : TestC) :
    AEStronglyMeasurable[G] (fun x => greenCov (points (A x)) φ φ) P := by
  refine aesm_of_com hG (com_lim (Y := fun n x => ‖rv (out b.U (A x) n) φ‖ ^ 2) (fun n => ?_)
    (tendsto_var hr φ))
  exact com_glue (κ := fun x => pk (b.wall (A x)) n)
    (fun D => hA.2 _ (measurableSet_pk b.U n D))
    (f := fun D _ => ‖rv (offc b.U n D.1) φ‖ ^ 2) fun D => measurable_const

/-- **The splitting given a smaller σ-algebra.** -/
theorem splitMean_of {F : Fd b P h r} (hN : Resid F Z A N) (hr : Reg b P A)
    (hMm : AEMeasurable M P) (hM : ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x)
    (hG : G ≤ mΩ) (hGg : ∀ S, MeasurableSet[G] S → Known P (germ b P h Z A) S)
    (hA : Recorded P G A) (hp : Recorded P G (b.gauge.pin ∘ M)) : SplitMean b P G h A M := by
  refine ⟨hA, hMm, hp, harmonic_M hN hr hM, aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld b.U) ∈ B
    · exact known_congr (ae_of_all _ fun x => iff_of_true h0 trivial) known_univ
    · exact known_congr (ae_of_all _ fun x => iff_of_false h0 (notMem_empty x))
        ⟨∅, @MeasurableSet.empty _ G, ae_of_all _ fun _ => Iff.rfl⟩
  · have h1 := hN.cg (extC b.U φ)
    have hv := known_var hr hG hA (extC b.U φ)
    let e : Ω → ℂ := fun x => egau (greenCov (points (A x)) (extC b.U φ) (extC b.U φ))
    have he : AEStronglyMeasurable[G] e P := continuous_egau.comp_aestronglyMeasurable hv
    have hei : Integrable e P := by
      refine Integrable.of_bound (he.mono hG) 1 ?_
      filter_upwards [h1.nn] with x hx
      show ‖((Real.exp _ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith)
    have hres : (fun x => cis ((h x - M x) φ)) =ᵐ[P] fun x => cis (N (extC b.U φ) x) := by
      filter_upwards [hM φ] with x hx
      show cis (h x φ - M x φ) = _
      rw [hx, sub_sub_cancel]
    have h2 : Integrable (fun x => cis (N (extC b.U φ) x)) P := integrable_cis h1.meas
    have h3 : e =ᵐ[P] P[fun x => cis (N (extC b.U φ) x) | G] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hG h2 (fun _ _ _ => hei.integrableOn)
        (fun S hS _ => ?_) he
      obtain ⟨S', hS', hSS⟩ := hGg S hS
      have hSS' : S =ᵐ[P] S' := hSS.mono fun x hx => propext hx
      rw [setIntegral_congr_set hSS', setIntegral_congr_set hSS']
      have h4 := h1.char 1 S' hS'
      simp only [one_mul, one_pow] at h4
      exact h4.symm
    refine (condExp_congr_ae hres).trans (h3.symm.trans (ae_of_all _ fun x => ?_))
    show egau (greenCov (points (A x)) (extC b.U φ) (extC b.U φ)) =
      charGaussian 0 (greenCov (points (A x)) φ φ)
    rw [charGaussian_zero]
    congr 1
    rw [show ((extC b.U φ : TestC) : ℂ → ℝ) = φ from coe_extC φ]

/-! ### The two σ-algebras -/

variable {E' : Type} [MeasurableSpace E'] {Z' : Ω → E'}

omit [IsProbabilityMeasure P] in
theorem aem_recovers (hR : Recovers P Z A) : AEMeasurable A P := by
  obtain ⟨hZ, f, hf, hfA⟩ := hR
  exact (hf.comp_aemeasurable hZ).congr hfA

omit [IsProbabilityMeasure P] in
theorem recorded_germ (hR : Recovers P Z A) : Recorded P (germ b P h Z A) A := by
  refine ⟨aem_recovers hR, fun B hB => ?_⟩
  obtain ⟨-, f, hf, hfA⟩ := id hR
  exact known_congr (hfA.mono fun x hx => by show A x ∈ B ↔ f (Z x) ∈ B; rw [hx])
    (known_record hR (hf hB))

omit [IsProbabilityMeasure P] in
/-- The germ of a coarser record. -/
theorem known_coarser (F : Fd b P h r) (hR : Recovers P Z A)
    (hΨ : ∃ Ψ : E → E', Measurable Ψ ∧ ∀ᵐ x ∂P, Z' x = Ψ (Z x)) {S : Set Ω}
    (hS : Known P (germ b P h Z' A) S) : Known P (germ b P h Z A) S := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := hΨ
  refine known_germ_of_all fun m => ?_
  obtain ⟨S₁, hS₁, hSS⟩ := hS
  have h1 : MeasurableSet[Rm b P h Z' A m] S₁ := (iInf_le _ m : germ b P h Z' A ≤ _) _ hS₁
  unfold Rm at h1
  rw [readSigma_eq] at h1
  obtain ⟨-, _, ⟨B, hB, rfl⟩, hSB⟩ := h1
  have h2 : Measurable[Com (Rm b P h Z A m) P] fun x => (Z x, germPatch b (h x) (A x) m) :=
    measurable_com_readSigma (aem_obs F hR m)
  have h3 : MeasurableSet {q : E × Patch | (Ψ q.1, q.2) ∈ B} :=
    ((hΨm.comp measurable_fst).prodMk measurable_snd) hB
  refine known_congr ?_ (h2 h3)
  filter_upwards [hSS, hSB, hΨ] with x h4 h5 h6
  refine (h4.trans h5).trans ?_
  show (Z' x, _) ∈ B ↔ (Ψ (Z x), _) ∈ B
  rw [h6]

omit [IsProbabilityMeasure P] in
theorem measurable_com_record (hR : Recovers P Z A) : Measurable[Com (germ b P h Z A) P] Z :=
  fun _ hB => known_record hR hB

/-- The gauge belongs to the period. -/
def Fits (b : Background) (r : ℝ) : Prop :=
  (b.gauge = .absolute ∧ r = 0) ∨ (b.gauge = .turns r ∧ 0 < r ∧ (points b.U).Nonempty)

theorem known_pinM {F : Fd b P h r} (hb : Fits b r) (hN : Resid F Z A N) (hr : Reg b P A)
    (hR : Recovers P Z' A) (hM : ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x) :
    Measurable[Com (germ b P h Z' A) P] (b.gauge.pin ∘ M) := by
  rcases hb with ⟨hg, h0⟩ | ⟨hg, h0, hU⟩
  · rw [hg]; exact known_M_proper hN hr hR h0 hM
  · rw [hg]; exact known_M_plane hN hr hR hU h0 hM

omit [IsProbabilityMeasure P] in
theorem aem_pinM (hb : Fits b r) (hM : AEMeasurable M P) : AEMeasurable (b.gauge.pin ∘ M) P := by
  rcases hb with ⟨hg, h0⟩ | ⟨hg, h0, hU⟩
  · rw [hg]; exact hM
  · rw [hg]; exact (measurable_pin_turns hU h0).comp_aemeasurable hM

theorem germMean_of {F : Fd b P h r} (hb : Fits b r) (hN : Resid F Z A N) (hr : Reg b P A)
    (hR : Recovers P Z A) (hMm : AEMeasurable M P)
    (hM : ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x) (hR' : Recovers P Z' A)
    (hΨ : ∃ Ψ : E → E', Measurable Ψ ∧ ∀ᵐ x ∂P, Z' x = Ψ (Z x)) : GermMean b P h Z' A M := by
  have hp := known_pinM hb hN hr hR' hM
  have hpm := aem_pinM hb hMm
  have hF : AEMeasurable (fun x => (Z' x, b.gauge.pin (M x))) P := hR'.1.prodMk hpm
  have h1 := measurable_com_readSigma hF
  refine ⟨splitMean_of hN hr hMm hM germ_le (fun S hS => ?_) (recorded_germ hR')
    ⟨hpm, fun B hB => hp hB⟩, splitMean_of hN hr hMm hM ?_ (fun S hS => ?_)
    ⟨aem_recovers hR', fun B hB => ?_⟩ ⟨hpm, fun B hB => ?_⟩⟩
  · exact known_coarser F hR hΨ ⟨S, hS, ae_of_all _ fun _ => Iff.rfl⟩
  · rw [readSigma_eq]; exact cmp_le
  · rw [readSigma_eq] at hS
    obtain ⟨-, _, ⟨B, hB, rfl⟩, hSB⟩ := hS
    refine known_coarser F hR hΨ (known_congr hSB ?_)
    exact ((measurable_com_record hR').prodMk hp) hB
  · obtain ⟨-, f, hf, hfA⟩ := hR'
    refine known_congr (hfA.mono fun x hx => ?_) (h1 (measurable_fst (hf hB)))
    show A x ∈ B ↔ f (Z' x) ∈ B
    rw [hx]
  · exact h1 (measurable_snd hB)

/-- **The germ mean, for all coarser records.** -/
theorem exists_germMean (F : Fd b P h r) (hb : Fits b r) (sv : Srv b P h Z A) (hr : Reg b P A) :
    ∃ M : Ω → Fld b.U, ∀ {E' : Type} [MeasurableSpace E'] (Z' : Ω → E'), Recovers P Z' A →
      (∃ Ψ : E → E', Measurable Ψ ∧ ∀ᵐ x ∂P, Z' x = Ψ (Z x)) → GermMean b P h Z' A M := by
  obtain ⟨N, hN⟩ := exists_residual F sv hr
  obtain ⟨M, hMm, hM⟩ : ∃ M : Ω → Fld b.U, AEMeasurable M P ∧
      ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x := by
    rcases id hb with ⟨-, h0⟩ | ⟨-, -, hU⟩
    · exact exists_M_proper hN hr sv.red h0
    · exact exists_M_plane hN hr sv.red hU
  exact ⟨M, fun Z' hR' hΨ => germMean_of hb hN hr sv.red hMm hM hR' hΨ⟩

end IGBlueprint.Lib.N25_1Fin
