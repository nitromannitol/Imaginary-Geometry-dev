import IGBlueprint.Lib.N48_2FinPrjDefs
import IGBlueprint.Lib.N48_2FinPrjFib
import IGBlueprint.Lib.N48_2FinPrjIvd
import IGBlueprint.Lib.N48_2FinMrk
import IGBlueprint.Lib.N2_2Clause

/-!
# Node 48.2, step 14: the projection test in the slices

`prjStep`: for almost every value of the rays, the disk and the field off the disk, the projection test holds for the exterior of the piece, given the
piece and the field which it has swept. The tests may cross the boundary of the piece: the identity `cross` of the plane field compares the
characters of `χ + ψ` and of `ψ` for a test `χ` in the domain and an arbitrary test `ψ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin.Prj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ)
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin IGBlueprint.Lib.N32_3FinSp LQGMetric
open IGBlueprint.Lib.N32_3Fin (Seen Ker gfld ctr)
open IGBlueprint.Lib.N2_2Integrand (psiT remainder_eq coefficients_eq)
open IGBlueprint.Lib.N4_7Inv (fam)
open InteractingSLE (IsHarmonicDistOn)

theorem harm_mono {U : Window} {T : Fld U} {A B : Set ℂ} (h : HarmonicDist T A) (hB : B ⊆ A) : HarmonicDist T B := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g, fun z hz => h1 z (hB hz), fun φ hφ => h2 φ (hφ.trans hB)⟩

/-- The identity of `fib_core` for minus the pulled field. -/
theorem fib_neg {κ : Measure PlaneField} [IsProbabilityMeasure κ] {γ : ℂ → ℂ} {V : Window} (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ))
    {D : Window} (hD : ZBAdmissible D) (hDV : D ≤ V) {M : PlaneField}
    (h : ∀ i j, tsupport (fam i : ℂ → ℝ) ⊆ points D → ∫ T, Df D M T (fam i) (fam j) ∂κ = 0) {β : ℂ → ℝ} (hβ : Harmonic H β)
    (hM : HarmonicDist M (points D)) {m : ℂ → ℝ} (hmh : IsHarmonicDistOn (regular hWin m) H) {n : ℕ} {v : Fin n → HTest}
    (hv : OrthonormalTests v) (hs : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ {w | w ∈ H ∧ γ w ∈ points D}) (u : Fin n → ℝ) (φ : HTest) :
    ∫ T, Qf m v u (-pullAdd hWin γ β T) * cis ((-pullAdd hWin γ β T) (psiT v 0 φ)) ∂κ = 0 := by
  rw [← fib_core hγ hD hDV h (harm_cont hβ) (pull_harm hγ.1 hγ.2.injOn hβ D.isOpen hM).2.1 hmh hv hs (-u) (-φ)]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  have e1 : ∑ i, u i * coefficients v m (-pullAdd hWin γ β T) i = ∑ i, (-u) i * coefficients v m (pullAdd hWin γ β T) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coefficients_eq v m hmh, coefficients_eq v m hmh]
    show u i * -(pullAdd hWin γ β T (dirTest (v i))) = -(u i) * _
    ring
  have e2 : (-pullAdd hWin γ β T) (psiT v 0 φ) = pullAdd hWin γ β T (psiT v 0 (-φ)) := by
    rw [← remainder_eq v m hmh (pullAdd hWin γ β T) (-φ), map_neg, remainder_eq v m hmh]; rfl
  show Qf m v u _ * _ = Qf m v (-u) _ * _
  unfold Qf
  rw [e1, e2]
  simp only [Pi.neg_apply, neg_sq]

theorem cg_win : MeasurableSpace.CountablyGenerated Window := by
  have h1 : (inferInstance : MeasurableSpace Window) = MeasurableSpace.comap N2_3.wcode inferInstance := by
    refine le_antisymm (fun S hS => ⟨N2_3.wdec ⁻¹' S, N2_3.measurable_wdec hS, ?_⟩) N2_3.measurable_wcode.comap_le
    ext V
    show N2_3.wdec (N2_3.wcode V) ∈ S ↔ V ∈ S
    rw [N2_3.wdec_wcode]
  have h2 := MeasurableSpace.CountablyGenerated.comap N2_3.wcode
  rw [← h1] at h2
  exact h2

/-- The exterior of the piece is read from the piece. -/
theorem ex_known {μ : Measure HField} [IsFiniteMeasure μ] {A : HField → Curve} {T : Type} [MeasurableSpace T] {s : HField → T}
    (hZ : AEMeasurable (fun g => (A g, s g)) μ) (hc : ∀ᵐ g ∂μ, Cut (A g)) (v : HTest) :
    Known μ (readSigma μ fun g => (A g, s g)) {g | tsupport (v : ℂ → ℝ) ⊆ Ex (A g)} := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hA : AEMeasurable A μ := measurable_fst.comp_aemeasurable hZ
  have h1 : Recovers μ A fun g => win (Ex (A g)) :=
    N32_3Fin.recovers_inj N2_3.measurable_wcode N2_3.measurable_wdec N2_3.wdec_wcode (N26_1Fin.stdAe_std _) hA (ex_meas hA hc) (D := univ)
      (ae_of_all _ fun _ => mem_univ _) fun x _ y _ h => by
        show win (Ex (A x)) = win (Ex (A y))
        rw [h]
  obtain ⟨-, a, ha, h2⟩ := N30_4Fin.Recovers.trans (⟨hZ, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩ : Recovers μ (fun g => (A g, s g)) A) h1
  refine N30_4FinFld.known_of hZ (ha (N2_3.measurableSet_subset_window v.hasCompactSupport.isCompact)) ?_
  filter_upwards [h2, hc] with g h3 h4
  have ho : IsOpen (Ex (A g)) := by rw [h4.ex]; exact (N29_4Fin.hull h4.valid 1).isOpen
  show _ ↔ tsupport (v : ℂ → ℝ) ⊆ points (a (A g, s g))
  rw [h3, show points (win (Ex (A g))) = Ex (A g) from ho.interior_eq]

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- **The projection test in the slices.** -/
theorem prj_slice (E : Env K G F q L R) (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m,
    let A := Ap K G (lm K b q i m (bas (dual K) (q b) q L R i h))
    ProjectionTest (JJ K) (readSigma (JJ K) fun g => (A g, (A g).swept g)) id ((criticalPair K).mean K) fun g => (A g).halfCut.exterior 1 := by
  have := E.prob
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : MeasurableSpace.CountablyGenerated Patch := N30_4FinCap.countablyGenerated_patch
  have i4 := cg_win
  have i5 : Nonempty PlaneField := ⟨0⟩
  have i6 : Nonempty HField := ⟨0⟩
  have i7 : IsProbabilityMeasure (JJ K) := N7_1F.isProb_word K _
  have hk : 0 < dual K := div_pos (by norm_num) E.pos
  have hmh : IsHarmonicDistOn (regular hWin ((criticalPair K).mean K)) H := IGBlueprint.Lib.N2_2Integrand.isHarmonicDistOn_regular_mean (criticalPair K) K
  obtain ⟨Y, _, Q, M, hQ, hK, hharm⟩ := E.kern i m
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have rq := E.zr_q hQ b
  have hg := E.given_pe b i m
  have hstd := E.bas_std b i m
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := id hstd
  have hdc' := ae_of_ae_map hg.1 hdc
  -- the coarse record
  let r₀ : PlaneField → S × Curve × Patch := fun h => (c (bas (dual K) (q b) q L R i h), AA K G b q L R i m h, Sw K G b q L R i m h)
  let r : PlaneField → (S × Curve × Patch) × Window × PlaneField := fun h => (r₀ h, Dw K G b q L R i m h, M h)
  have r1 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (bas (dual K) (q b) q L R i) :=
    N30_4Fin.Recovers.pair (rec_ac (N30_4Fin.Recovers.trans rq (E.wal_i hQ)) hac) (N30_4Fin.Recovers.pair (E.rs_pst hQ b) (E.rs_off hQ b))
  have hcb : AEMeasurable (fun h => c (bas (dual K) (q b) q L R i h)) (PE K b q L R i m) := hc.comp_aemeasurable hg.1
  have hr : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) r :=
    N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair (N30_4Fin.Recovers.trans r1 ⟨hg.1, c, hc, ae_of_all _ fun _ => rfl⟩)
      (N30_4Fin.Recovers.pair (E.rs_aa hQ hq b) (E.rs_sw hQ hq b)))
      (N30_4Fin.Recovers.pair (rec_ac (N30_4Fin.Recovers.trans rq (E.dw_rec b hQ)) hac) (rec_ac (N30_4Fin.Recovers.trans rq hK.mean) hac))
  have hrm : AEMeasurable r (PE K b q L R i m) := by
    obtain ⟨hZ, a, ha, hae⟩ := hr
    exact (ha.comp_aemeasurable hZ).congr hae
  have hE : Known (plaw (sd (dual K))) (readSigma (plaw (sd (dual K))) (Zr K G b q L R i m Q)) (EE K b q L R i m) :=
    (N32_3Fin.known_iff_recovers (E.zr_meas hQ b)).2 (N30_4Fin.Recovers.trans rq (E.ee_rec b hQ))
  -- the conditional laws
  let κ := condDistrib (id : PlaneField → PlaneField) (bas (dual K) (q b) q L R i) (PE K b q L R i m)
  have hκ : Given (PE K b q L R i m) (bas (dual K) (q b) q L R i) id κ :=
    (N7_3Fin.cl_of_map_eq hg.1 aemeasurable_id (K := κ) (compProd_map_condDistrib hg.1 aemeasurable_id).symm).given
  have hH := (E.gf_meas i).mono_ac hac
  let K₁ := condDistrib (gfld (dual K) (L i)) r (PE K b q L R i m)
  have hG : Given (PE K b q L R i m) r (gfld (dual K) (L i)) K₁ :=
    (N7_3Fin.cl_of_map_eq hrm hH (K := K₁) (compProd_map_condDistrib hrm hH).symm).given
  have hf := fib_ae (E.gf_meas i) (E.dw_rec b hQ) hK (E.dw_side b i m) hE hr hG
  have s1 := slice_ker hκ hstd hG (⟨hrm, fun z => d z.1.1, hd.comp (measurable_fst.comp measurable_fst), hdc'⟩ :
    Recovers (PE K b q L R i m) r (bas (dual K) (q b) q L R i))
  have hg' : Given (PE K b q L R i m) (fun h => c (bas (dual K) (q b) q L R i h)) (gG K b q L R i) (Kernel.const S (JJ K)) :=
    ((N7_3Fin.cl_of_given hg (K := Kernel.const Dat (JJ K)) (ae_of_all _ fun _ => rfl)).coarsen hc (K' := Kernel.const S (JJ K)) (ae_of_all _ fun _ => rfl)).given
  have s2 := slice_ker hκ hstd hg' (⟨hcb, d, hd, hdc'⟩ :
    Recovers (PE K b q L R i m) (fun h => c (bas (dual K) (q b) q L R i h)) (bas (dual K) (q b) q L R i))
  let p : Dat → PlaneField → Prop := fun y h => bas (dual K) (q b) q L R i h = y ∧
    Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) ∧
    h ∈ EE K b q L R i m ∧ HarmonicDist (M h) (points (Dw K G b q L R i m h)) ∧ ZBAdmissible (Dw K G b q L R i m h) ∧
    ∀ j j', tsupport (fam j : ℂ → ℝ) ⊆ points (Dw K G b q L R i m h) →
      ∫ T, Df (Dw K G b q L R i m h) (M h) T (fam j) (fam j') ∂K₁ (r h) = 0
  have s3 := slk_ae hκ hstd (p := p) (by
    filter_upwards [E.pe_sc b i m, E.pe_mem b i m, hac.ae_le hharm, hac.ae_le hK.adm, hac.ae_le (E.dw_side b i m), hf] with h a1 a2 a3 a4 a5 a6
    exact ⟨rfl, a1, a2, harm_mono a3 a5.1, InteractingSLE.GFF.zbAdmissible_mono a5.1 a4, a6⟩)
  obtain ⟨ρ, -, -, s4⟩ := E.slice_mark hq b i m
  have s5 := E.slice_ae b i m (p := fun y g => Cut (Ap K G (lm K b q i m y) g)) (E.pe_cut b i m)
  filter_upwards [ae_of_ae_map hg.1 s1, ae_of_ae_map hg.1 s2, ae_of_ae_map hg.1 s3, s4, s5] with h₀ a1 a2 a3 a4 a5
  -- one slice
  set y := bas (dual K) (q b) q L R i h₀ with hy
  set A := Ap K G (lm K b q i m y) with hA
  have hZ : AEMeasurable (fun g => (A g, (A g).swept g)) (JJ K) := measurable_fst.comp_aemeasurable a4.1
  have hlaw : (κ y).map (gG K b q L R i) = JJ K := law_const a2
  obtain ⟨V, β, hV, hγ, hβ, hsg⟩ : ∃ (V : Window) (β : ℂ → ℝ), points V = points ((dk K b q i y).window (q i)) ∧
      IsConformalBijection (Iv (dk K b q i y) (q i)) (hWin : Set ℂ) (V : Set ℂ) ∧ Harmonic H β ∧
        ∀ T : PlaneField, signedIn (dual K) ((dk K b q i y).unsigned (dual K) (q i) T) = -pullAdd hWin (Iv (dk K b q i y) (q i)) β T := by
    obtain ⟨h, b1, S₁, -⟩ := a3.exists
    have e : lE K b q L R i h = dk K b q i y := by rw [← b1]; rfl
    rw [e] at S₁
    exact iv_data hk S₁.val (fun w hw v hv e => S₁.prj_inj hw hv (congrArg (· + q i) e)) (q i)
  let X : PlaneField → HField := fun T => -pullAdd hWin (Iv (dk K b q i y) (q i)) β T
  have hXm : ∀ φ : HTest, Measurable fun T => X T φ := fun φ => by
    have e : (fun T => X T φ) = fun T => -(T (psh hγ φ) + ∫ z, β z * φ z) := funext fun T => by
      show -(pullAdd hWin _ β T φ) = _
      rw [pull_apply hγ (harm_cont hβ)]
    rw [e]
    exact ((measurable_distOn_apply _).add_const _).neg
  have hE' : ∀ᵐ h ∂κ y, gG K b q L R i h = X (gfld (dual K) (L i) h) ∧ A (gG K b q L R i h) = AA K G b q L R i m h ∧
      (A (gG K b q L R i h)).swept (gG K b q L R i h) = Sw K G b q L R i m h ∧
      Ex (AA K G b q L R i m h) = {w | w ∈ H ∧ Iv (dk K b q i y) (q i) w ∈ points (Dw K G b q L R i m h)} ∧ Dw K G b q L R i m h ≤ V := by
    filter_upwards [a3] with h b0
    obtain ⟨b1, S₁, b2, -⟩ := b0
    have e : lE K b q L R i h = dk K b q i y := by rw [← b1]; rfl
    have e1 : A (gG K b q L R i h) = AA K G b q L R i m h := by rw [hA, ← b1]; rfl
    have e2 := dw_points S₁ b2
    refine ⟨?_, e1, by rw [e1]; rfl, ?_, ?_⟩
    · show signedIn (dual K) ((dk K b q i (bas (dual K) (q b) q L R i h)).unsigned (dual K) (q i) (gfld (dual K) (L i) h)) = _
      rw [b1, hsg]
    · rw [e2, ← e]; exact ex_iv S₁
    · intro x hx
      have h1 : x ∈ points (Dw K G b q L R i m h) := hx
      rw [e2] at h1
      have h2 := (S₁.dom_sub h1).1
      rw [e, ← hV] at h2
      exact h2
  refine proj_of hZ hmh (ex_known hZ a5) fun n v hv u φ B hB => ?_
  let S₀ : Set Window := {W | ∀ j, Iv (dk K b q i y) (q i) '' tsupport (v j : ℂ → ℝ) ⊆ points W}
  have hS₀ : MeasurableSet S₀ := by
    have e : S₀ = ⋂ j, {W : Window | Iv (dk K b q i y) (q i) '' tsupport (v j : ℂ → ℝ) ⊆ points W} := by ext W; simp [S₀]
    rw [e]
    exact MeasurableSet.iInter fun j => N2_3.measurableSet_subset_window
      ((v j).hasCompactSupport.isCompact.image_of_continuousOn (hγ.1.continuousOn.mono (v j).tsupport_subset))
  have hQm : ∀ {Ω' : Type} [MeasurableSpace Ω'] {g : Ω' → HField}, (∀ φ : HTest, Measurable fun ω => g ω φ) →
      Measurable fun ω => Qf ((criticalPair K).mean K) v u (g ω) * cis (g ω (psiT v 0 φ)) := fun {Ω'} _ {g} hg => by
    unfold Qf
    simp_rw [coefficients_eq v _ hmh]
    exact ((measurable_cis.comp (Finset.measurable_fun_sum _ fun i _ => (hg _).const_mul _)).sub_const _).mul (measurable_cis.comp (hg _))
  have hQb : ∀ g : HField, ‖Qf ((criticalPair K).mean K) v u g * cis (g (psiT v 0 φ))‖ ≤ 2 := fun g => by
    rw [norm_mul, norm_cis, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_cis]
    linarith [norm_ev (∑ i, u i ^ 2)]
  -- the integrand on the plane fields
  let f : ((S × Curve × Patch) × Window × PlaneField) × PlaneField → ℂ := fun z => wt B z.1.1.2 * wt S₀ z.1.2.1 *
    (Qf ((criticalPair K).mean K) v u (X z.2) * cis (X z.2 (psiT v 0 φ)))
  have hfm : Measurable f :=
    (((wt_meas hB).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
      ((wt_meas hS₀).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))).mul ((hQm hXm).comp measurable_snd)
  have hfb : ∀ z, ‖f z‖ ≤ 2 := fun z => by
    show ‖_ * _ * _‖ ≤ 2
    rw [norm_mul, norm_mul]
    calc _ ≤ 1 * 1 * 2 := mul_le_mul (mul_le_mul (norm_wt _ _) (norm_wt _ _) (norm_nonneg _) zero_le_one) (hQb _) (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have h1 := ker_int hfm hfb a1
  have h2 : ∫ h, ∫ T, f (r h, T) ∂K₁ (r h) ∂κ y = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [a3, hE'] with h b0 b1
    obtain ⟨-, -, -, b3, b4, b5⟩ := b0
    obtain ⟨-, -, -, b6, b7⟩ := b1
    show ∫ T, wt B (r₀ h).2 * wt S₀ (Dw K G b q L R i m h) * (Qf ((criticalPair K).mean K) v u (X T) * cis (X T (psiT v 0 φ))) ∂K₁ (r h) = 0
    rw [integral_const_mul]
    by_cases hS : Dw K G b q L R i m h ∈ S₀
    · rw [fib_neg hγ b4 b7 b5 hβ b3 hmh hv (fun j w hw => ⟨(v j).tsupport_subset hw, hS j ⟨w, hw, rfl⟩⟩) u φ, mul_zero]
    · rw [wt_not hS, mul_zero, zero_mul]
  let Φ : HField → ℂ := fun g => wt ((fun g => (A g, (A g).swept g)) ⁻¹' B) g * (wt (Sp (fun g => (A g).halfCut.exterior 1) v) g *
    Qf ((criticalPair K).mean K) v u g) * cis (g (psiT v 0 φ))
  have hΦ : AEStronglyMeasurable Φ (JJ K) := by
    have w1 := ((Wgt.event (known_fun hZ hB)).mono (sig_le (P := JJ K) _)).1
    have hSp : Known (JJ K) (readSigma (JJ K) fun g => (A g, (A g).swept g)) (Sp (fun g => (A g).halfCut.exterior 1) v) := by
      choose D hD h3 using fun j => ex_known hZ a5 (v j)
      refine ⟨⋂ j, D j, @MeasurableSet.iInter _ _ (readSigma (JJ K) fun g => (A g, (A g).swept g)) _ _ hD, ?_⟩
      filter_upwards [ae_all_iff.2 h3] with x a2
      rw [mem_iInter]; exact forall_congr' a2
    have w2 := ((Wgt.event hSp).mono (sig_le (P := JJ K) _)).1
    refine ((w1.mul w2).mul (hQm (g := id) fun φ => measurable_distOn_apply φ).aestronglyMeasurable).congr (ae_of_all _ fun g => ?_)
    simp only [Φ, id, Pi.mul_apply]
    ring
  show ∫ g, Φ g ∂JJ K = 0
  rw [← hlaw] at hΦ ⊢
  rw [integral_map a2.2.1 hΦ, ← h2, ← h1]
  refine integral_congr_ae ?_
  filter_upwards [hE'] with h b0
  obtain ⟨b1, b2, b3, b4, -⟩ := b0
  have e1 : wt ((fun g => (A g, (A g).swept g)) ⁻¹' B) (gG K b q L R i h) = wt B (r₀ h).2 := by
    show wt B (A (gG K b q L R i h), (A (gG K b q L R i h)).swept (gG K b q L R i h)) = wt B (AA K G b q L R i m h, Sw K G b q L R i m h)
    rw [b3, b2]
  have e2 : wt (Sp (fun g => (A g).halfCut.exterior 1) v) (gG K b q L R i h) = wt S₀ (Dw K G b q L R i m h) := by
    have h3 : gG K b q L R i h ∈ Sp (fun g => (A g).halfCut.exterior 1) v ↔ Dw K G b q L R i m h ∈ S₀ := by
      refine forall_congr' fun j => ?_
      show tsupport (v j : ℂ → ℝ) ⊆ Ex (A (gG K b q L R i h)) ↔ _
      rw [b2, b4]
      exact ⟨fun h => by rintro _ ⟨w, hw, rfl⟩; exact (h hw).2, fun h w hw => ⟨(v j).tsupport_subset hw, h ⟨w, hw, rfl⟩⟩⟩
    by_cases h4 : Dw K G b q L R i m h ∈ S₀
    · rw [wt_mem h4, wt_mem (h3.2 h4)]
    · rw [wt_not h4, wt_not fun h5 => h4 (h3.1 h5)]
  show wt ((fun g => (A g, (A g).swept g)) ⁻¹' B) (gG K b q L R i h) * (wt (Sp (fun g => (A g).halfCut.exterior 1) v) (gG K b q L R i h) *
    Qf ((criticalPair K).mean K) v u (gG K b q L R i h)) * cis (gG K b q L R i h (psiT v 0 φ)) =
      wt B (r₀ h).2 * wt S₀ (Dw K G b q L R i m h) *
        (Qf ((criticalPair K).mean K) v u (X (gfld (dual K) (L i) h)) * cis (X (gfld (dual K) (L i) h) (psiT v 0 φ)))
  rw [e1, e2, ← b1]
  ring

end IGBlueprint.Lib.N48_2Fin.Prj

namespace IGBlueprint.Lib.N48_2Fin

/-- **Step 14 of node 48.2.** -/
theorem prjStep : PrjStep := fun _ _ _ _ _ _ E hq b i m => Prj.prj_slice E hq b i m

end IGBlueprint.Lib.N48_2Fin
