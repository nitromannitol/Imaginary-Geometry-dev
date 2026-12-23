import IGBlueprint.Lib.N66_1FinLoc
import IGBlueprint.Lib.N43_5FinMovA
import IGBlueprint.Lib.N66_3FinChr
import IGBlueprint.Lib.N66_3FinUsdTrf

/-!
# Node 66.3: the kernel of the field given the banks

`green_aff`: a free field kernel under an affine change of the field. `kern_banks`: the kernel of 66.1 for the outward field, read for the field itself:
a record of the banks in the sense of 43.5, whose removed set are the banks in the frame of the path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N43_5Fin (Kern)
open IGBlueprint.Lib.N43_3Fin (conf_J)
open IGBlueprint.Lib.N66_1Fin (Around Arm Tame trc sh exists_pr exists_inv trc_sh)

section Aff
variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window}

theorem cis_two (a b : ℝ) : cis (a + b) = cis b * cis a := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **A kernel under an affine change of the field.** -/
theorem green_aff {h M : Ω → Fld U} {A A' : Ω → Set ℂ} (g : GreenGiven P 𝒢 h M A) {E : Fld U → HField} (hE : Measurable E) {T : HTest → Test U}
    {c : HTest → ℝ} (val : ∀ x φ, E x φ = x (T φ) + c φ) (cov : ∀ᵐ x ∂P, ∀ φ, greenCov (A x) (T φ) (T φ) = greenCov (A' x) φ φ) :
    GreenGiven P 𝒢 (fun x => E (h x)) (fun x => E (M x)) A' := by
  refine ⟨hE.comp_aemeasurable g.1, fun B hB => g.2.1 _ (hE hB), fun φ => ?_⟩
  have e1 : (fun x => cis (E (h x) φ)) = cis (c φ) • fun x => cis (h x (T φ)) := funext fun x => by
    rw [val, cis_two]; rfl
  rw [e1]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [g.2.2 (T φ), cov] with x a1 a2
  show cis (c φ) * _ = _
  rw [a1, a2, val]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

end Aff

/-- A harmonic mean under a chart. -/
theorem harm_pull {ρ : ℂ → ℂ} (hρ : Conf ρ) {b : ℂ → ℝ} (hb : Harmonic H b) {A : Set ℂ} (hA : IsOpen A) {M : HField} (hM : HarmonicDist M A) :
    HarmonicDist (pullAdd hWin ρ b M) (H ∩ ρ ⁻¹' A) := by
  obtain ⟨g, a1, a2⟩ := hM
  have hO : IsOpen (H ∩ ρ ⁻¹' A) := hρ.hol.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hA
  have hbc : ContinuousOn b H := fun z hz => (hb z hz).1.continuousAt.continuousWithinAt
  have b1 : Harmonic (H ∩ ρ ⁻¹' A) (g ∘ ρ) := fun z hz => N4_1.harmonicAt_comp (a1 _ hz.2) (hρ.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz.1))
  refine ⟨fun z => g (ρ z) + b z, b1.add fun z hz => hb z hz.1, fun φ hφ => ?_⟩
  have c1 : ContinuousOn (fun z => g (ρ z)) (H ∩ ρ ⁻¹' A) := fun z hz => (b1 z hz).1.continuousAt.continuousWithinAt
  have hs : tsupport (hρ.push φ : ℂ → ℝ) ⊆ A := by
    refine (InteractingSLE.Chart.IsConformal.tsupport_pushTest_subset_image (O := ⟨_, hO⟩) (hρ.chart fun _ => 0) inter_subset_left φ hφ).trans ?_
    rintro _ ⟨z, hz, rfl⟩; exact hz.2
  rw [hρ.pull hbc, a2 _ hs, hρ.push_int, ← integral_add (int_on hO hφ c1) (int_on hO hφ (hbc.mono inter_subset_left))]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-! ### The exchange with a sign -/

theorem inv_img {A : Set ℂ} (hA : A ⊆ H) : (fun z : ℂ => -z⁻¹) '' A = H ∩ (fun z : ℂ => -z⁻¹) ⁻¹' A :=
  (N43_5Fin.mov_exch 1).image_eq hA

theorem inv_inv_img (A : Set ℂ) : (fun z : ℂ => -z⁻¹) '' ((fun z : ℂ => -z⁻¹) '' A) = A := by
  rw [← image_comp]
  have : (fun z : ℂ => -z⁻¹) ∘ (fun z : ℂ => -z⁻¹) = id := funext fun z => N57_2Fin.neg_inv_inv z
  rw [this, image_id]

theorem sgn_cont (k : ℝ) : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) H :=
  continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul N57_2Fin.arg_contH))

theorem sgn_val (k : ℝ) (h : HField) (φ : HTest) : signedIn k h φ = h (-conf_J.push φ) + ∫ z : ℂ, chi k * (π - 2 * z.arg) * φ z := by
  show pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-h) φ = _
  rw [conf_J.pull (sgn_cont k)]
  congr 1
  rw [map_neg]; rfl

theorem sgn_harm (k : ℝ) : Harmonic H fun z : ℂ => chi k * (π - 2 * z.arg) := by
  have h1 : Harmonic H fun z : ℂ => (z - (0:ℝ)).arg := N11_1Rep.harm_arg 0
  have h2 : (fun z : ℂ => (z - (0:ℝ)).arg) = fun z : ℂ => z.arg := by funext z; simp
  rw [h2] at h1
  refine InteractingSLE.Impl.harmonicOnNhd_const_mul (chi k) ?_
  have h3 : Harmonic H fun _ : ℂ => π := fun z _ => InnerProductSpace.harmonicAt_const _
  exact h3.sub (InteractingSLE.Impl.harmonicOnNhd_const_mul 2 h1)

/-- **The kernel under the signed exchange.** -/
theorem green_sgn {Ω : Type} {𝒢 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} (k : ℝ) {h M : Ω → HField} {A : Ω → Set ℂ} (g : GreenGiven P 𝒢 h M A)
    (hA : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ H) :
    GreenGiven P 𝒢 (fun x => signedIn k (h x)) (fun x => signedIn k (M x)) fun x => (fun z : ℂ => -z⁻¹) '' A x := by
  refine green_aff g (N47_2FinLaw.meas_signed k) (sgn_val k) ?_
  filter_upwards [hA] with x hx φ
  have mv := N43_5Fin.mov_exch 1
  have h1 := conf_J.push_cov (mv.isOpen_image hx.1 hx.2) (mv.image_sub hx.2) φ φ
  rw [inv_inv_img] at h1
  exact (N21_2Fin.greenCov_neg _ _).trans h1

/-! ### The record of the banks -/

/-- The banks in the frame of the path. -/
def Sb (y : (Side → Curve) × HField) : Set ℂ := (fun z : ℂ => -z⁻¹) ⁻¹' sh y.1

theorem sb_off {u : ℂ} {Z : BankPair} {q : Curve → Curve} (hq : ∀ Z, Arm u Z → q Z = Z.map (coverOut u)) (h : Tame u Z) (T : HField) :
    H \ Sb (fun s => q (Z s), T) = (fun z : ℂ => -z⁻¹) '' (H \ trc u Z) := by
  have e : sh (fun s => q (Z s)) = trc u Z := by rw [trc_sh h]; congr 1; funext s; exact hq _ (h.arm s)
  rw [inv_img sdiff_subset]
  ext z
  show z ∈ H ∧ ¬ (-z⁻¹ ∈ sh fun s => q (Z s)) ↔ z ∈ H ∧ -z⁻¹ ∈ H ∧ -z⁻¹ ∉ trc u Z
  rw [e]
  exact ⟨fun hz => ⟨hz.1, N57_2Fin.neg_inv_mem hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩

theorem sb_meas {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) : MeasurableSet {y : (Side → Curve) × HField | Disjoint (Sb y) O} := by
  have h1 : IsOpen (pt '' ((fun z : ℂ => -z⁻¹) '' O)) := OnePoint.isOpenMap_coe _ ((N43_5Fin.mov_exch 1).isOpen_image hO hOH)
  have e : {y : (Side → Curve) × HField | Disjoint (Sb y) O} = ⋂ s : Side, (fun y => y.1 s) ⁻¹' {c | Disjoint c.trace (pt '' ((fun z : ℂ => -z⁻¹) '' O))} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    constructor
    · intro h s
      rw [Set.disjoint_left]
      rintro _ h2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine Set.disjoint_left.1 h (show -z⁻¹ ∈ sh y.1 from ?_) hz
      cases s
      exacts [Or.inl h2, Or.inr h2]
    · intro h
      rw [Set.disjoint_left]
      rintro z (h2 | h2) hz
      exacts [Set.disjoint_left.1 (h .left) h2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩, Set.disjoint_left.1 (h .right) h2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩]
  rw [e]
  exact MeasurableSet.iInter fun s => ((measurable_pi_apply s).comp measurable_fst) (N51_1Fin.meas_avoid h1)

/-- **The kernel given the banks.** -/
theorem kern_banks {K : ℝ} {w : Word} {u : ℂ} (hu : u ∈ H) {T₀ : HField → HField} (hZ : AEMeasurable (geometricBanks K w u) (w.field K))
    (hT : ∀ᵐ g ∂w.field K, Tame u (geometricBanks K w u g)) (ho : ∀ᵐ g ∂w.field K, IsOpen (H \ trc u (geometricBanks K w u g))) (h : Around K w u T₀) :
    ∃ q : Curve → Curve, Measurable q ∧ (∀ Z, Arm u Z → q Z = Z.map (coverOut u)) ∧
      (let F := fun g => (fun s => q (geometricBanks K w u g s), signedIn (dual K) (T₀ g))
      Kern (w.field K) F Sb fun g => signedIn (dual K) (T₀ g)) := by
  obtain ⟨q, hq, hq'⟩ := exists_pr hu
  obtain ⟨p, hp, hp'⟩ := exists_inv hu
  refine ⟨q, hq, hq', ?_⟩
  set P := w.field K
  set Z := geometricBanks K w u
  have hms := N47_2FinLaw.meas_signed (dual K)
  have hmF : AEMeasurable (fun g => (fun s => q (Z g s), signedIn (dual K) (T₀ g))) P := by
    refine (AEMeasurable.prodMk ?_ (hms.comp_aemeasurable h.green.1))
    have h1 : Measurable fun (z : BankPair) (s : Side) => q (z s) := Measurable.of_eval fun s => hq.comp (measurable_pi_apply s)
    exact h1.comp_aemeasurable hZ
  have hoff : ∀ᵐ g ∂P, H \ Sb (fun s => q (Z g s), signedIn (dual K) (T₀ g)) = (fun z : ℂ => -z⁻¹) '' (H \ trc u (Z g)) :=
    hT.mono fun g hg => sb_off hq' hg _
  have hσ : readSigma P (fun g => (Z g, T₀ g)) = readSigma P fun g => (fun s => q (Z g s), signedIn (dual K) (T₀ g)) := by
    refine le_antisymm ?_ ?_
    · refine N26_1Fin.readSigma_mono (f := fun y : (Side → Curve) × HField => ((fun s => p (y.1 s) : BankPair), centeredOut (dual K) y.2)) ?_ ?_
      · exact (Measurable.of_eval fun s => hp.comp ((measurable_pi_apply s).comp measurable_fst)).prodMk ((N56_9Fin.meas_out _).comp measurable_snd)
      · filter_upwards [hT] with g hg
        refine Prod.ext (funext fun s => ?_) ?_
        · show p (q (Z g s)) = Z g s
          rw [hq' _ (hg.arm s), hp' _ (hg.arm s)]
        · show centeredOut (dual K) (signedIn (dual K) (T₀ g)) = T₀ g
          rw [N42_3Fin.signedIn_eq]; exact N47_2Fin.out_ret _ _
    · refine N26_1Fin.readSigma_mono (f := fun y : BankPair × HField => ((fun s => q (y.1 s) : Side → Curve), signedIn (dual K) y.2)) ?_ (ae_of_all _ fun _ => rfl)
      exact (Measurable.of_eval fun s => hq.comp ((measurable_pi_apply s).comp measurable_fst)).prodMk (hms.comp measurable_snd)
  have mv := N43_5Fin.mov_exch 1
  refine ⟨hmF, fun O hO hOH => sb_meas hO hOH, ?_, ?_, ?_⟩
  · filter_upwards [hoff, ho] with g g1 g2
    rw [g1]; exact mv.isOpen_image g2 sdiff_subset
  · have g1 := green_sgn (dual K) h.green (ho.mono fun g hg => ⟨hg, sdiff_subset⟩)
    rw [hσ] at g1
    refine ⟨g1.1, g1.2.1, fun φ => ?_⟩
    have g2 := g1.2.2 φ
    have e : (fun g => cis (signedIn (dual K) (centeredOut (dual K) g) φ)) = fun g : HField => cis (g φ) := funext fun g => by
      rw [N42_3Fin.signedIn_eq, N47_2Fin.ret_out]
    rw [e] at g2
    filter_upwards [g2, hoff] with g a1 a2
    show _ = charGaussian _ (greenCov (H \ Sb _) φ φ)
    rw [a2]; exact a1
  · filter_upwards [hoff, h.harm, ho] with g g1 g2 g3
    rw [g1, inv_img sdiff_subset]
    obtain ⟨m, m1, m2⟩ := g2
    have hn : HarmonicDist (-(T₀ g)) (H \ trc u (Z g)) := by
      refine ⟨-m, m1.neg, fun φ hφ => ?_⟩
      show -(T₀ g φ) = _
      rw [m2 φ hφ, ← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by show -(m z * φ z) = -m z * φ z; ring)
    exact harm_pull conf_J (sgn_harm (dual K)) g3 hn

end IGBlueprint.Lib.N66_3Fin
