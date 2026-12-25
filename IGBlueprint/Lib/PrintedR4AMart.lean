import IGBlueprint.Lib.PrintedR4AWinExit

/-!
# The density times the characteristic functional of the singular line

For a test function `φ` the product of the density with the characteristic functional of the
singular field has equal integrals at all stopping times below the pasted time at which the hull
has not met the support of `φ`. Up to the exit time of a window and of a gauge for `φ` this is the
window identity; the gauge is removed by letting its level grow.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology Metric Complex InnerProductSpace
open QuantumZipper InteractingSLE InteractingSLE.GB7a InteractingSLE.Coupling InteractingSLE.Ito
  LQGMetric GFF
open scoped NNReal ENNReal ComplexConjugate Real ContDiff Laplacian

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {U : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {κ α β : ℝ} {z : ℂ} {a : ℝ≥0}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {B : ℝ}
  {T : Ω → ℝ≥0}

/-- Pasting over a non-empty finite family of stopping times. -/
theorem Opt.finset_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {Z : ℝ≥0 → Ω → E} {f : ι → Ω → ℝ≥0} {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, IsST 𝓕 (f i)) (h : ∀ i ∈ s, Opt P 𝓕 Z (f i)) :
    IsST 𝓕 (fun o => s.sup fun i => f i o) ∧ Opt P 𝓕 Z fun o => s.sup fun i => f i o := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.sup_singleton]
    exact ⟨hf i (Finset.mem_singleton_self i), h i (Finset.mem_singleton_self i)⟩
  | cons i s hi _ ih =>
    have h1 := hf i (Finset.mem_cons_self i s)
    have h2 := h i (Finset.mem_cons_self i s)
    have h3 := ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
      (fun j hj => h j (Finset.mem_cons_of_mem hj))
    simp only [Finset.sup_cons]
    exact ⟨IsST.max h1 h3.1, Opt.max h2 h3.2 h1 h3.1⟩

/-- The density times the characteristic functional of the singular field. -/
def cfZ (κ α β : ℝ) (z : ℂ) (a : ℝ≥0) (u₀ : ℂ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (U : Ω → ℝ≥0 → ℂ → ℝ) (φ : TestOn upperHalfPlaneOpens) (θ : ℝ) (r : ℝ≥0) (o : Ω) : ℂ :=
  (dens κ α β z a u₀ X VL VR ζ U r o : ℂ) *
    cfAt κ X (singUPath α β z X U) φ θ (fun _ => r) o

theorem dens_nonneg (r : ℝ≥0) (o : Ω) : 0 ≤ dens κ α β z a u₀ X VL VR ζ U r o := by
  rw [dens]
  split
  · exact (Real.exp_pos _).le
  · exact zero_le_one

/-- A test function off the hull has solutions of the flow on its support. -/
theorem alive_of_disjoint {o : Ω} {r : ℝ≥0}
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (hr : (r : ℝ≥0∞) < ζ o) (φ : TestOn upperHalfPlaneOpens)
    (hd : Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal o) r)) :
    ∀ y ∈ tsupport φ, ∃ u, IsForwardSol (fun s : ℝ => X s.toNNReal o) y r u := by
  intro y hy
  obtain ⟨v, hv, -, heq, hK1, -, -⟩ := exists_drive_eqOn hpath.1 hpath.2 hr
  have hyH : y ∈ QuantumZipper.H \ fwdHull v r :=
    ⟨φ.tsupport_subset hy, fun h => Set.disjoint_left.1 hd hy (hK1 ▸ h)⟩
  obtain ⟨-, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff r.coe_nonneg).1 hyH
  have hu' : IsForwardSol v y r u :=
    ⟨hu.1.mono (Icc_subset_Icc_right hT'.le), fun s hs => hu.2 s ⟨hs.1, hs.2.trans hT'.le⟩⟩
  exact ⟨u, (isForwardSol_congr_drive heq).1 hu'⟩

theorem norm_cfZ_le {o : Ω} {r : ℝ≥0}
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (hr : (r : ℝ≥0∞) < ζ o) (φ : TestOn upperHalfPlaneOpens) (θ : ℝ)
    (hd : Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal o) r)) :
    ‖cfZ κ α β z a u₀ X VL VR ζ U φ θ r o‖ ≤ dens κ α β z a u₀ X VL VR ζ U r o := by
  have h := norm_cfAt_le_one (κ := κ) (W := X) (singUPath α β z X U) θ φ (r := fun _ => r)
    (continuousOn_rpath hpath.1 hr) hpath.2
    (alive_of_disjoint hpath hr φ hd)
  rw [cfZ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dens_nonneg _ _)]
  exact mul_le_of_le_one_right (dens_nonneg _ _) h

theorem disjoint_hull_mono {W : ℝ → ℝ} {S : Set ℂ} {s r : ℝ} (hsr : s ≤ r)
    (h : Disjoint S (fwdHull W r)) : Disjoint S (fwdHull W s) := by
  refine Set.disjoint_left.2 fun y hy hys => ?_
  have hyH : y ∈ QuantumZipper.H := hys.1
  have h1 : y ∈ QuantumZipper.H \ fwdHull W r := ⟨hyH, Set.disjoint_left.1 h hy⟩
  exact (mem_compl_fwdHull_mono hsr h1).2 hys

/-! ### The gauge of a test function -/

/-- The exit time of the gauge of a set at the level `k`. -/
def phiExit (G : Set Ω) (T : Ω → ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (S : Set ℂ) (k : ℕ) (o : Ω) : ℝ≥0 :=
  exitT (fun t => stp G T X t o) (fun t => gpath G T X VL VR t o) S (winc k) k

theorem isST_phiExit (hD : CfDrive P 𝓕 X VL VR ζ) (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T)
    {S : Set ℂ} (hS : S ⊆ H) {k : ℕ} (hk : (a : ℝ) ≤ k) :
    IsST (usualAugmentation 𝓕 P)
      (phiExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR S k) := by
  have : (usualAugmentation 𝓕 P).IsRightContinuous := isRightContinuous_usualAugmentation _ _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := path_facts hD hX (k : ℝ≥0) (by simpa using hk)
  exact isStoppingTime_exitT (𝓖 := usualAugmentation 𝓕 P) h1 h2 h3 h4 h5 h6 hS winc_pos
    winc_le_one

theorem clear_of_le_phiExit (hD : CfDrive P 𝓕 X VL VR ζ)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) {S : Set ℂ} (hS : S ⊆ H) {k : ℕ}
    (hk : (a : ℝ) ≤ k) {o : Ω} (ho : o ∈ goodSet P X VL VR ζ vL₀ vR₀ T) {r : ℝ≥0}
    (hrT : r ≤ T o) (hr : r ≤ phiExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR S k o) :
    r ≤ k ∧ Clear (fun s : ℝ => X s.toNNReal o) S (winc k) r := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := path_facts hD hX (k : ℝ≥0) (by simpa using hk)
  have hg := (le_exitT_iff (h3 o) (h4 o) (h5 o) (h6 o) hS winc_pos winc_le_one).1 hr
  refine ⟨hg.1, clear_congr_eqOn (fun s hs => ?_) r.coe_nonneg hg.2.1⟩
  exact stp_of_le ho ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hrT)

/-- In a window, below the gauge of `φ`, both test functions are safe. -/
theorem AtWin.safeAt_phi (α β : ℝ) {q : Win z a} {o : Ω} {r : ℝ≥0} (h : AtWin X VL VR ζ q o r)
    (hpath : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ X 0 o = 0)
    (φ : TestOn upperHalfPlaneOpens) {k : ℕ} (hrk : r ≤ k)
    (hC : Clear (fun s : ℝ => X s.toNNReal o) (tsupport φ) (winc k) r) {m : ℝ} (hm : 0 < m)
    (hmφ : ∀ y ∈ tsupport φ, m ≤ y.im) :
    SafeAt X ζ (testOf (winK α β q)) φ (max (winN q.1.2) (2 / (winc k * m) ^ 2 * k)) o r ∧
      fwdHull (fun s : ℝ => X s.toNNReal o) r ⊆ winC z q.1.1 q.1.2 := by
  obtain ⟨v, hv, hv0, hb, heq, hCw, hK1, -, hK3, hsub⟩ := h.drive_facts hpath
  have hCv : Clear v (tsupport φ) (winc k) r := clear_congr_eqOn heq.symm r.coe_nonneg hC
  have hSH : tsupport φ ⊆ H := φ.tsupport_subset
  refine ⟨⟨h.life, ?_, ?_, fun y hy hne => ?_⟩, hK1 ▸ hsub⟩
  · rw [← hK1]
    exact disjoint_tsupport_hull (cutWindow_winK α β q) hsub
  · rw [← hK1]
    refine Set.disjoint_left.2 fun y hy hyh => ?_
    exact (notMem_hull_of_clear hCv hv hSH r.coe_nonneg winc_pos hy).2 hyh
  · rw [← hK3]
    rw [← hK1] at hy
    rcases hne with hne | hne
    · exact (abs_im_logDerivFwd_window (cutWindow_winK α β q) q.2.1 hv hv0 r.coe_nonneg h.level
        hb hCw hy hne).trans (le_max_left _ _)
    · have hys : y ∈ tsupport φ := subset_tsupport _ hne
      refine (abs_im_logDerivFwd_of_clear (mul_pos winc_pos hm) hCv hv hSH r.coe_nonneg
        (fun x hx => mul_le_mul_of_nonneg_left (hmφ x hx) winc_pos.le) hys).trans
        (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrk)
        (div_nonneg zero_le_two (sq_nonneg _))

theorem SafeAt.smul_right {ψ : ℂ → ℝ} {φ : TestOn upperHalfPlaneOpens} {N : ℝ} {o : Ω}
    {r : ℝ≥0} (h : SafeAt X ζ ψ φ N o r) (θ : ℝ) :
    SafeAt X ζ ψ (θ • φ : TestOn upperHalfPlaneOpens) N o r := by
  have hcoe : ⇑(θ • φ : TestOn upperHalfPlaneOpens) = fun y => θ * φ y := rfl
  refine ⟨h.life, h.disjψ, h.disjφ.mono_left ?_,
    fun y hy hne => h.arg y hy (hne.imp_right fun h1 h0 => h1 ?_)⟩
  · rw [hcoe]; exact tsupport_mul_subset_right
  · rw [hcoe]; simp [h0]

/-- The optional sampling property up to the exit time of a window and of the gauge of `φ`. -/
theorem opt_cfZ_win (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hD : CfDrive P 𝓕 X VL VR ζ) (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) (ha₀L : ∀ i, |vL₀ i| ≤ a)
    (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) (φ : TestOn upperHalfPlaneOpens) (θ : ℝ)
    (q : Win z a) {k : ℕ} (hk : (a : ℝ) ≤ k) :
    Opt P (usualAugmentation 𝓕 P) (cfZ κ α β z a u₀ X VL VR ζ U φ θ)
      fun o => min (winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o)
        (phiExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR (tsupport φ) k o) := by
  have := hF.prob
  obtain ⟨B₀, hB₀⟩ := hE.ext₀.2.1
  set C := Real.exp (winConst α β u₀ q) with hC
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hw := cutWindow_winK α β q
  have hψ : ContDiff ℝ ∞ (testOf (winK α β q)) := contDiff_testOf hw.smooth
  have hψc : HasCompactSupport (testOf (winK α β q)) := hasCompactSupport_testOf hw.supp
  obtain ⟨m, hm, hmφ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ tsupport φ, m ≤ y.im :=
    φ.hasCompactSupport.isCompact.exists_forall_le' continuous_im.continuousOn
      fun y hy => φ.tsupport_subset hy
  set N := max (winN q.1.2) (2 / (winc k * m) ^ 2 * k) with hN
  set A : Ω → ℝ≥0 := fun o => min (winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o)
    (phiExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR (tsupport φ) k o) with hA
  have hsafe : ∀ b : Ω → ℝ≥0, (∀ o, b o ≤ A o) →
      ∀ᵐ o ∂P, SafeAt X ζ (testOf (winK α β q)) φ N o (b o) ∧
        fwdHull (fun s : ℝ => X s.toNNReal o) (b o) ⊆ winC z q.1.1 q.1.2 := by
    intro b hb
    filter_upwards [goodSet_ae hD hX, hF.path] with o ho hp
    have h1 : b o ≤ winExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR q o :=
      (hb o).trans (min_le_left _ _)
    have h2 := clear_of_le_phiExit hD hX φ.tsupport_subset hk ho (h1.trans (min_le_right _ _))
      ((hb o).trans (min_le_right _ _))
    exact (atWin_of_le hD hX q ho h1).safeAt_phi α β hp φ h2.1 h2.2 hm hmφ
  have hval : ∀ b : Ω → ℝ≥0, (∀ o, b o ≤ A o) →
      (fun o => cfZ κ α β z a u₀ X VL VR ζ U φ θ (b o) o) =ᵐ[P]
        fun o => (densN κ X U (testOf (winK α β q)) b o : ℂ) *
          cfAt κ X (singUPath α β z X U) φ θ b o / C := by
    intro b hb
    filter_upwards [goodSet_ae hD hX, hF.path,
      dens_eq_ae (α := α) (β := β) (z := z) (a := a) hF hE ha₀L ha₀R hz] with o ho hp hd
    have hat := atWin_of_le hD hX q ho ((hb o).trans (min_le_left _ _))
    have e : dens κ α β z a u₀ X VL VR ζ U (b o) o =
        densN κ X U (testOf (winK α β q)) b o / C := by
      rw [hd q (b o) hat, densN_eq_exp hat hp (hF.harm o (b o)) (hE.bdd o (b o)) hF.harm₀ hB₀ hz,
        ← hC, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    show (dens κ α β z a u₀ X VL VR ζ U (b o) o : ℂ) *
      cfAt κ X (singUPath α β z X U) φ θ b o = _
    rw [e, Complex.ofReal_div, div_mul_eq_mul_div]
  have hint : ∀ b : Ω → ℝ≥0, IsST (usualAugmentation 𝓕 P) b → (∀ o, b o ≤ A o) →
      Integrable (fun o => (densN κ X U (testOf (winK α β q)) b o : ℂ) *
        cfAt κ X (singUPath α β z X U) φ θ b o) P := by
    intro b hb hle
    have hs := (hsafe b hle).mono fun o h => h.1.smul_right θ
    have h := (windowExp_facts hF hE.bdd hψ hψc (θ • φ : TestOn upperHalfPlaneOpens) hb hb
      (fun _ => le_rfl) hs hs MeasurableSet.univ).1.1
    rw [Measure.restrict_univ] at h
    set c : ℝ := ∫ y in H, φ y * (winK α β q y - mirrorPart α β z y) with hc
    refine (h.mul_const (cexp (I * θ * c))⁻¹).congr ?_
    filter_upwards [hF.path, hsafe b hle] with o hp hs'
    rw [windowExp_singular (α := α) (β := β) (z := z) hF hE.bdd hw φ (N := N) θ b o hp hs',
      ← hc, mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]
  constructor
  · intro b hb hle
    exact ((hint b hb hle).div_const (C : ℂ)).congr (hval b hle).symm
  · intro b c hc hb hcb hle S hS
    have hle' : ∀ o, c o ≤ A o := fun o => (hcb o).trans (hle o)
    rw [integral_congr_ae (ae_restrict_of_ae (hval b hle)),
      integral_congr_ae (ae_restrict_of_ae (hval c hle')), integral_div, integral_div,
      setIntegral_densN_cfAt_eq hF hE.bdd hw φ hc hb hcb (hsafe c hle') (hsafe b hle) hS θ]

/-- Almost surely, the level of the gauge of `φ` is eventually above a time at which the hull has
not met the support of `φ`. -/
theorem eventually_le_phiExit (hF : CfFacts κ P 𝓕 X ζ U u₀) (hD : CfDrive P 𝓕 X VL VR ζ)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) (φ : TestOn upperHalfPlaneOpens)
    {b : Ω → ℝ≥0} (hbT : ∀ o, b o ≤ T o)
    (hbφ : ∀ᵐ o ∂P, Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal o) (b o))) :
    ∀ᵐ o ∂P, ∀ᶠ j : ℕ in atTop, b o ≤ phiExit (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR
      (tsupport φ) (⌈(a : ℝ)⌉₊ + j) o := by
  filter_upwards [goodSet_ae hD hX, hF.path, hbφ] with o ho hp hd
  have hlife : (b o : ℝ≥0∞) < ζ o :=
    lt_of_le_of_lt (by exact_mod_cast hbT o) (goodPath_of_mem ho).2.2.2
  obtain ⟨v, hv, -, heq, hK1, -, -⟩ := exists_drive_eqOn hp.1 hp.2 hlife
  have hr : (0 : ℝ) ≤ b o := (b o).coe_nonneg
  have hSsub : tsupport φ ⊆ QuantumZipper.H \ fwdHull v (b o) := fun y hy =>
    ⟨φ.tsupport_subset hy, fun h => Set.disjoint_left.1 hd hy (hK1 ▸ h)⟩
  have hcont : ContinuousOn (fun y => (fwdMap v (b o) y).im / y.im) (tsupport φ) := by
    refine ContinuousOn.div ?_ continuous_im.continuousOn fun y hy =>
      (φ.tsupport_subset hy : 0 < y.im).ne'
    exact continuous_im.comp_continuousOn
      ((FwdHolo.differentiableOn_fwdMap hv hr).continuousOn.mono hSsub)
  obtain ⟨c0, hc0, hc0le⟩ := φ.hasCompactSupport.isCompact.exists_forall_le' (a := (0 : ℝ)) hcont
    fun y hy => div_pos (FwdHolo.mapsTo_fwdMap hv hr (hSsub hy)) (φ.tsupport_subset hy)
  obtain ⟨-, -, h3, h4, -, -⟩ := path_facts hD hX (⌈(a : ℝ)⌉₊ : ℝ≥0)
    (by simpa using Nat.le_ceil (a : ℝ))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := b o)).bddAbove_image
    (h4 o).continuousOn
  have hk : Tendsto (fun j : ℕ => ⌈(a : ℝ)⌉₊ + j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j _) tendsto_id
  have hkR : Tendsto (fun j : ℕ => ((⌈(a : ℝ)⌉₊ + j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hw0 : Tendsto (fun j : ℕ => winc (⌈(a : ℝ)⌉₊ + j)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hkR
  filter_upwards [hkR.eventually_ge_atTop (b o : ℝ), hkR.eventually_ge_atTop M,
    hw0.eventually_le_const hc0] with j h1 h2 h5
  have hak : (a : ℝ) ≤ ((⌈(a : ℝ)⌉₊ + j : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ _)
  obtain ⟨-, -, h3, h4, h5', h6⟩ := path_facts hD hX ((⌈(a : ℝ)⌉₊ + j : ℕ) : ℝ≥0)
    (by simpa only [NNReal.coe_natCast] using hak)
  refine (le_exitT_iff (h3 o) (h4 o) (h5' o) (h6 o) φ.tsupport_subset winc_pos winc_le_one).2
    ⟨by exact_mod_cast h1, ?_, fun s hs => ?_⟩
  · have hCv : Clear v (tsupport φ) (winc (⌈(a : ℝ)⌉₊ + j)) (b o) := by
      intro y hy
      obtain ⟨-, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff hr).1 (hSsub hy)
      refine ⟨⟨u, hu.1.mono (Icc_subset_Icc_right hT'.le),
        fun s hs => hu.2 s ⟨hs.1, hs.2.trans hT'.le⟩⟩, ?_⟩
      have hy0 : 0 < y.im := φ.tsupport_subset hy
      have := (le_div_iff₀ hy0).1 (hc0le y hy)
      exact (mul_le_mul_of_nonneg_right h5 hy0.le).trans this
    refine clear_congr_eqOn (fun s hs => ?_) hr hCv
    rw [heq hs]
    exact (stp_of_le ho ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans (hbT o))).symm
  · have := hM (mem_image_of_mem _ (show s ∈ Icc 0 (b o) from ⟨zero_le, hs⟩))
    exact this.trans (by simpa only [NNReal.coe_natCast] using h2)

/-- **The density times the characteristic functional** has equal integrals at the stopping times
below the pasted time at which the hull has not met the support of the test function. -/
theorem cfZ_identity (hF : CfFacts κ P 𝓕 X ζ U u₀)
    (hD : CfDrive P 𝓕 X VL VR ζ) (hE : ExtData κ ρL ρR P X VL VR ζ U u₀ vL₀ vR₀ B)
    (hX : ExitData P 𝓕 X VL VR ζ vL₀ vR₀ a T) (ha₀L : ∀ i, |vL₀ i| ≤ a)
    (ha₀R : ∀ i, |vR₀ i| ≤ a) (hz : 0 < z.im) (φ : TestOn upperHalfPlaneOpens) (θ : ℝ)
    {s : Finset (Win z a)} (hs : s.Nonempty) {b c : Ω → ℝ≥0}
    (hc : IsST (usualAugmentation 𝓕 P) c) (hb : IsST (usualAugmentation 𝓕 P) b)
    (hcb : ∀ o, c o ≤ b o)
    (hbs : ∀ o, b o ≤ winSup (goodSet P X VL VR ζ vL₀ vR₀ T) T X VL VR s o)
    (hbφ : ∀ᵐ o ∂P, Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal o) (b o)))
    {S : Set Ω} (hS : MeasurableSet[IsStoppingTime.measurableSpace hc] S) :
    (Integrable (fun o => cfZ κ α β z a u₀ X VL VR ζ U φ θ (b o) o) P ∧
      Integrable (fun o => cfZ κ α β z a u₀ X VL VR ζ U φ θ (c o) o) P) ∧
      ∫ o in S, cfZ κ α β z a u₀ X VL VR ζ U φ θ (b o) o ∂P =
        ∫ o in S, cfZ κ α β z a u₀ X VL VR ζ U φ θ (c o) o ∂P := by
  have := hF.prob
  set G := goodSet P X VL VR ζ vL₀ vR₀ T with hG
  set Z := cfZ κ α β z a u₀ X VL VR ζ U φ θ with hZ
  set D := dens κ α β z a u₀ X VL VR ζ U with hDdef
  set σ := winSup G T X VL VR s with hσ
  have hOD := (opt_dens_sup (α := α) (β := β) (z := z) hF hD hE hX ha₀L ha₀R hz s).2
  rw [← hG, ← hDdef, ← hσ] at hOD
  have hσT : ∀ o, σ o ≤ T o := fun o => Finset.sup_le fun q _ => min_le_right _ _
  set k : ℕ → ℕ := fun j => ⌈(a : ℝ)⌉₊ + j with hk
  have hak : ∀ j, (a : ℝ) ≤ k j := fun j =>
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ _)
  set ρ : ℕ → Ω → ℝ≥0 := fun j => phiExit G T X VL VR (tsupport φ) (k j) with hρ
  have hρst : ∀ j, IsST (usualAugmentation 𝓕 P) (ρ j) := fun j =>
    isST_phiExit hD hX φ.tsupport_subset (hak j)
  have hOZ : ∀ j, Opt P (usualAugmentation 𝓕 P) Z fun o => min (σ o) (ρ j o) := by
    intro j
    have h := (Opt.finset_sup (Z := Z) (𝓕 := usualAugmentation 𝓕 P) (P := P) hs
      (f := fun q o => min (winExit G T X VL VR q o) (ρ j o))
      (fun q _ => IsST.min (isST_winExit hD hX q) (hρst j))
      (fun q _ => opt_cfZ_win hF hD hE hX ha₀L ha₀R hz φ θ q (hak j))).2
    have e : (fun o => s.sup fun q => min (winExit G T X VL VR q o) (ρ j o)) =
        fun o => min (σ o) (ρ j o) :=
      funext fun o => (Finset.sup_inf_distrib_right s _ (ρ j o)).symm
    rwa [e] at h
  -- the times below `b` satisfy the hypotheses again
  have hmono : ∀ d : Ω → ℝ≥0, (∀ o, d o ≤ b o) →
      ∀ᵐ o ∂P, Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal o) (d o)) :=
    fun d hd => hbφ.mono fun o h => disjoint_hull_mono (by exact_mod_cast hd o) h
  have hbound : ∀ d : Ω → ℝ≥0, (∀ o, d o ≤ b o) →
      ∀ᵐ o ∂P, ‖Z (d o) o‖ ≤ D (d o) o := by
    intro d hd
    filter_upwards [goodSet_ae hD hX, hF.path, hmono d hd] with o ho hp h
    refine norm_cfZ_le hp ?_ φ θ h
    exact lt_of_le_of_lt (by exact_mod_cast ((hd o).trans (hbs o)).trans (hσT o))
      (goodPath_of_mem ho).2.2.2
  have hev : ∀ᵐ o ∂P, ∀ᶠ j in atTop, b o ≤ ρ j o :=
    eventually_le_phiExit hF hD hX φ (fun o => (hbs o).trans (hσT o)) hbφ
  have hZint : ∀ d : Ω → ℝ≥0, IsST (usualAugmentation 𝓕 P) d → (∀ o, d o ≤ b o) →
      Integrable (fun o => Z (d o) o) P := by
    intro d hd hdb
    have hj : ∀ j, Integrable (fun o => Z (min (d o) (ρ j o)) o) P := fun j =>
      (hOZ j).int _ (hd.min (hρst j)) fun o => min_le_min ((hdb o).trans (hbs o)) le_rfl
    refine Integrable.mono' (hOD.int d hd fun o => (hdb o).trans (hbs o)) ?_ (hbound d hdb)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hj j).aestronglyMeasurable) ?_
    filter_upwards [hev] with o ho
    refine tendsto_const_nhds.congr' (ho.mono fun j h => ?_)
    show Z (d o) o = Z (min (d o) (ρ j o)) o
    rw [min_eq_left ((hdb o).trans h)]
  have hib := hZint b hb fun _ => le_rfl
  have hic := hZint c hc hcb
  refine ⟨⟨hib, hic⟩, ?_⟩
  have hSm : MeasurableSet S := IsStoppingTime.measurableSpace_le hc _ hS
  set Sj : ℕ → Set Ω := fun j => S ∩ {o | c o ≤ ρ j o} with hSj
  have hSjF : ∀ j, MeasurableSet[IsStoppingTime.measurableSpace (hc.min (hρst j))] (Sj j) :=
    fun j => hc.measurableSet_inter_le (hρst j) hS
  have hSjm : ∀ j, MeasurableSet (Sj j) := fun j =>
    IsStoppingTime.measurableSpace_le (hc.min (hρst j)) _ (hSjF j)
  set A : ℕ → Set Ω := fun j => (univ ∩ {o | b o ≤ ρ j o})ᶜ with hAdef
  have hAF : ∀ j, MeasurableSet[IsStoppingTime.measurableSpace (hb.min (hρst j))] (A j) :=
    fun j => (hb.measurableSet_inter_le (hρst j) MeasurableSet.univ).compl
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    IsStoppingTime.measurableSpace_le (hb.min (hρst j)) _ (hAF j)
  have hbj : ∀ j o, min (b o) (ρ j o) ≤ b o := fun j o => min_le_left _ _
  have hZj : ∀ j, Integrable (fun o => Z (min (b o) (ρ j o)) o) P := fun j =>
    hZint _ (hb.min (hρst j)) (hbj j)
  have hDj : ∀ j, Integrable (fun o => D (min (b o) (ρ j o)) o) P := fun j =>
    hOD.int _ (hb.min (hρst j)) fun o => (hbj j o).trans (hbs o)
  have hDb : Integrable (fun o => D (b o) o) P := hOD.int b hb hbs
  -- the identity with the gauge
  have hid : ∀ j, ∫ o, (Sj j).indicator (fun o => Z (min (b o) (ρ j o)) o) o ∂P =
      ∫ o, (Sj j).indicator (fun o => Z (c o) o) o ∂P := by
    intro j
    rw [integral_indicator (hSjm j), integral_indicator (hSjm j)]
    refine ((hOZ j).eq _ _ (hc.min (hρst j)) (hb.min (hρst j))
      (fun o => min_le_min (hcb o) le_rfl) (fun o => min_le_min (hbs o) le_rfl) _
      (hSjF j)).trans (setIntegral_congr_fun (hSjm j) fun o ho => ?_)
    show Z (min (c o) (ρ j o)) o = Z (c o) o
    rw [min_eq_left (show c o ≤ ρ j o from ho.2)]
  have hmemSj : ∀ j o, b o ≤ ρ j o → (o ∈ Sj j ↔ o ∈ S) := fun j o h =>
    ⟨fun h' => h'.1, fun h' => ⟨h', (hcb o).trans h⟩⟩
  -- the right-hand side
  have hR : Tendsto (fun j => ∫ o, (Sj j).indicator (fun o => Z (c o) o) o ∂P) atTop
      (𝓝 (∫ o, S.indicator (fun o => Z (c o) o) o ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun o => ‖Z (c o) o‖)
      (fun j => (hic.indicator (hSjm j)).aestronglyMeasurable) hic.norm
      (fun j => Eventually.of_forall fun o => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [hev] with o ho
    refine tendsto_const_nhds.congr' (ho.mono fun j h => ?_)
    show S.indicator (fun o => Z (c o) o) o = (Sj j).indicator (fun o => Z (c o) o) o
    by_cases hoS : o ∈ S
    · rw [indicator_of_mem hoS, indicator_of_mem ((hmemSj j o h).2 hoS)]
    · rw [indicator_of_notMem hoS, indicator_of_notMem (mt (hmemSj j o h).1 hoS)]
  -- the left-hand side
  have hAlim : Tendsto (fun j => ∫ o, (A j).indicator (fun o => D (b o) o) o ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun o => ‖D (b o) o‖)
      (fun j => (hDb.indicator (hAm j)).aestronglyMeasurable) hDb.norm
      (fun j => Eventually.of_forall fun o => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [hev] with o ho
    refine tendsto_const_nhds.congr' (ho.mono fun j h => ?_)
    show 0 = (A j).indicator (fun o => D (b o) o) o
    rw [indicator_of_notMem]
    exact fun h' => h' ⟨mem_univ _, h⟩
  have hAeq : ∀ j, ∫ o, (A j).indicator (fun o => D (min (b o) (ρ j o)) o) o ∂P =
      ∫ o, (A j).indicator (fun o => D (b o) o) o ∂P := by
    intro j
    rw [integral_indicator (hAm j), integral_indicator (hAm j)]
    exact (hOD.eq b _ (hb.min (hρst j)) hb (hbj j) hbs _ (hAF j)).symm
  have hL : Tendsto (fun j => ∫ o, (Sj j).indicator (fun o => Z (min (b o) (ρ j o)) o) o ∂P) atTop
      (𝓝 (∫ o, S.indicator (fun o => Z (b o) o) o ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (by simpa using hAlim.add hAlim)
    rw [← integral_sub ((hZj j).indicator (hSjm j)) (hib.indicator hSm)]
    conv_rhs => enter [1]; rw [← hAeq j]
    rw [← integral_add ((hDj j).indicator (hAm j)) (hDb.indicator (hAm j))]
    refine norm_integral_le_of_norm_le
      (((hDj j).indicator (hAm j)).add (hDb.indicator (hAm j))) ?_
    filter_upwards [hbound b (fun _ => le_rfl), hbound _ (hbj j)] with o h1 h2
    by_cases h : b o ≤ ρ j o
    · have e : (Sj j).indicator (fun o => Z (min (b o) (ρ j o)) o) o =
          S.indicator (fun o => Z (b o) o) o := by
        by_cases hoS : o ∈ S
        · rw [indicator_of_mem hoS, indicator_of_mem ((hmemSj j o h).2 hoS), min_eq_left h]
        · rw [indicator_of_notMem hoS, indicator_of_notMem (mt (hmemSj j o h).1 hoS)]
      have hA' : o ∉ A j := fun h' => h' ⟨mem_univ _, h⟩
      simp [e, hA']
    · have hA' : o ∈ A j := fun h' => h h'.2
      rw [indicator_of_mem hA', indicator_of_mem hA']
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_indicator_le_norm_self _ _).trans h2) ((norm_indicator_le_norm_self _ _).trans h1))
  have h := tendsto_nhds_unique (hL.congr hid) hR
  rwa [integral_indicator hSm, integral_indicator hSm] at h

end IGBlueprint.PrintedIV.R4A
