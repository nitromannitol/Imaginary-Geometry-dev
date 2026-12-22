import IGBlueprint.Lib.N5_3FinFactor

/-! **The character of the field given both curves**, for a fixed first curve. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K

variable {σ : Side} {c y : Curve} {p q : Pocket} {k e b : ℝ} {w w₁ w₂ v : Word} {μ : Measure HField}

/-- Glueing from the paths of all the disks. -/
def glueBoth (k : ℝ) (w₂ : Word) (b : ℝ) (σ : Side) (hc : Good c) (Y : Both σ c → Curve) : Curve :=
  glue (σ := σ) hc fun i => chartMap k (armWord w₂ b i) (representative i) (Y (Sum.inl i))

theorem measurable_glueBoth (k : ℝ) (w₂ : Word) (b : ℝ) (σ : Side) (hc : Good c) :
    Measurable (glueBoth k w₂ b σ hc) :=
  (measurable_glue hc).comp (measurable_pi_iff.2 fun i =>
    (measurable_chartMap _ _ _).comp (measurable_pi_apply (Sum.inl i)))

/-- Reading of the path of a disk; nothing is read on the other side. -/
def armRead (k : ℝ) (w₂ : Word) (b : ℝ) : Both σ c → HField → Curve :=
  Sum.elim (fun i => graphPath k (armWord w₂ b i)) fun _ _ => default

namespace Fiber

theorem measurable_armRead (h : Fiber k w₁ w₂ b e σ c μ) (x : Both σ c) :
    Measurable (armRead k w₂ b x) := by
  cases x with
  | inl i => exact (N15_6.fieldGraph_graphPath h.hk.1 (h.word i).1.1).1
  | inr j => exact measurable_const

/-- **The character identity on events of the second curve.** -/
theorem setIntegral_char (h : Fiber k w₁ w₂ b e σ c μ) {M₁ : ℂ → ℝ}
    (hP₁ : ∀ p : Pocket, p.ofChord c → PointMean k w₁ p M₁)
    (hχ : ∀ Φ : HTest, tsupport (Φ : ℂ → ℝ) ⊆ offTr c →
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ = gCF (offTr c) M₁ Φ)
    {m : Curve → ℂ → ℝ}
    (hJ : ∀ᵐ u ∂μ, Duo c (draw k w₂ b e σ h.good u) σ ∧
      Joint k w₁ w₂ e c (draw k w₂ b e σ h.good u) σ (m (draw k w₂ b e σ h.good u)))
    (Φ : HTest) {A : Set Curve} (hA : MeasurableSet A)
    (hAΦ : ∀ y ∈ A, tsupport (Φ : ℂ → ℝ) ⊆ off2 (c, y)) :
    ∫ u in draw k w₂ b e σ h.good ⁻¹' A, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ =
      ∫ u in draw k w₂ b e σ h.good ⁻¹' A,
        gCF (off2 (c, draw k w₂ b e σ h.good u)) (m (draw k w₂ b e σ h.good u)) Φ ∂μ := by
  have := h.prob
  have hD := h.measurable_draw
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hΦc : tsupport (Φ : ℂ → ℝ) ⊆ offTr c := fun z hz =>
    ⟨(hAΦ y₀ hy₀ hz).1, fun a => (hAΦ y₀ hy₀ hz).2 (Or.inl a)⟩
  obtain ⟨T, Ψ, hΨ, hsum⟩ := exists_parts (σ := σ) h.good Φ hΦc
  have hex (x : Both σ c) : ∃ φ : HTest,
      InteractingSLE.Chart.pushTest (pc_conformal (rep_chord x)) φ = Ψ x := by
    refine InteractingSLE.Chart.exists_pushTest_eq (pc_conformal (rep_chord x)) (Ψ x) ?_
    rw [coe_pc_dom (rep_chord x)]
    exact fun z hz => (hΨ x hz).2
  choose φ hφ using hex
  have hfin (i : Disks σ c) : IsProbabilityMeasure (paired k (armWord w₂ b i)) :=
    isProb_paired h.hk (N5_2.ready_of_legal (h.word i).1)
  let κ : Both σ c → ℂ := fun x => Complex.exp (Complex.I * (pocketConst k e (rep x) (φ x) : ℂ))
  have hκ : ∀ x, ‖κ x‖ = 1 := fun x => Complex.norm_exp_I_mul_ofReal _
  let W : Both σ c → HField → HField := fun x u => (rep x).inPocket k (shift u e)
  have hW : ∀ x, Measurable (W x) := fun x => measurable_shifted (rep_chord x) k e
  let g : Both σ c → HField → ℂ := fun x Z => Complex.exp (Complex.I * (Z (φ x) : ℂ)) * κ x
  let f : Both σ c → Curve → ℂ := Sum.elim
    (fun i Y => condChar k (armWord w₂ b i) (φ (Sum.inl i)) Y * κ (Sum.inl i))
    fun j _ => ∫ u, g (Sum.inr j) (W (Sum.inr j) u) ∂μ
  have hg : ∀ x, Measurable (g x) := fun x => (measurable_cexp (φ x)).mul_const _
  have hg1 : ∀ x Z, ‖g x Z‖ ≤ 1 := fun x Z => by
    show ‖_ * κ x‖ ≤ 1
    rw [norm_mul, hκ, mul_one]
    exact (Complex.norm_exp_I_mul_ofReal _).le
  have hf : ∀ x, Measurable (f x) := fun x => by
    cases x with
    | inl i => exact (measurable_condChar _ _ _).mul_const _
    | inr j => exact measurable_const
  have hf1 : ∀ x Y, ‖f x Y‖ ≤ 1 := fun x Y => by
    cases x with
    | inl i =>
      show ‖_ * κ (Sum.inl i)‖ ≤ 1
      rw [norm_mul, hκ, mul_one]
      exact norm_condChar_le _ _ _ _
    | inr j =>
      exact (norm_integral_le_of_norm_le_const (C := 1)
        (Eventually.of_forall fun u => hg1 _ _)).trans (by simp)
  have hind : iIndepFun W μ := by
    have h1 := indep_rep (σ := σ) (c := c) h.fields.2 fun p hp => ⟨hp, Or.inr (Or.inl h.legal₁)⟩
    refine (h1.comp (fun _ u => shift u e) fun _ => N25_2.measurable_add_fld _).congr
      fun x => Eventually.of_forall fun u => ?_
    exact (N14_1.inPocket_shift (rep_chord x) k e u).symm
  have hgW : ∀ x u, g x (W x u) = Complex.exp (Complex.I * (u (Ψ x) : ℂ)) := fun x u => by
    show Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add, ← hφ x, pocket_pairing (rep_chord x) k e (φ x) u]
    congr 1
    push_cast
    ring
  have hcond : ∀ x ∈ T, ∀ B : Set Curve, MeasurableSet B →
      ∫ u in (fun u => armRead k w₂ b x (W x u)) ⁻¹' B, g x (W x u) ∂μ =
        ∫ u in (fun u => armRead k w₂ b x (W x u)) ⁻¹' B, f x (armRead k w₂ b x (W x u)) ∂μ := by
    intro x _ B hB
    cases x with
    | inl i =>
      exact setIntegral_condChar (hW (Sum.inl i)) (h.measurable_armPath i) (h.path_arm i)
        (φ (Sum.inl i)) (κ (Sum.inl i)) hB
    | inr j =>
      show ∫ u in (fun _ => (default : Curve)) ⁻¹' B, g (Sum.inr j) (W (Sum.inr j) u) ∂μ =
        ∫ _ in (fun _ => (default : Curve)) ⁻¹' B, (∫ u, g (Sum.inr j) (W (Sum.inr j) u) ∂μ) ∂μ
      by_cases hd : (default : Curve) ∈ B
      · rw [preimage_const_of_mem hd]; simp
      · rw [preimage_const_of_notMem hd]; simp
  have key := setIntegral_prod_indep hW hind h.measurable_armRead T hg hf hg1 hf1 hcond
    ((measurable_glueBoth k w₂ b σ h.good) hA)
  have hpre : (fun (u : HField) (x : Both σ c) => armRead k w₂ b x (W x u)) ⁻¹'
      (glueBoth k w₂ b σ h.good ⁻¹' A) = draw k w₂ b e σ h.good ⁻¹' A := rfl
  rw [hpre] at key
  have happ : ∀ u : HField, (u Φ : ℂ) = ∑ x ∈ T, (u (Ψ x) : ℂ) := fun u => by
    conv_lhs => rw [hsum, map_sum]
    push_cast; rfl
  have hL : ∀ u : HField, ∏ x ∈ T, g x (W x u) = Complex.exp (Complex.I * (u Φ : ℂ)) := fun u => by
    rw [happ u, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun x _ => hgW x u
  have := countable_disks (σ := σ) h.good
  choose M hMm hM using fun i : Disks σ c => single_char h.hk (h.word i).1
  have hchar : ∀ᵐ u ∂μ, ∀ i : Disks σ c, _ := ae_all_iff.2 fun i : Disks σ c => h.ae_arm i (hM i)
  have hR : ∀ᵐ u ∂μ, u ∈ draw k w₂ b e σ h.good ⁻¹' A → ∏ x ∈ T, f x (armRead k w₂ b x (W x u)) =
      gCF (off2 (c, draw k w₂ b e σ h.good u)) (m (draw k w₂ b e σ h.good u)) Φ := by
    filter_upwards [hchar, hJ, h.ae_draw] with u hu hJu hdu huA
    set y := draw k w₂ b e σ h.good u with hy
    have hoff : tsupport (Φ : ℂ → ℝ) ⊆ off2 (c, y) := hAΦ y huA
    have hloc : LocallyIntegrableOn (m y) (off2 (c, y)) :=
      (joint_continuous hJu.2 hJu.1 h.legal₂ h.hb h.eq).locallyIntegrableOn
        (off2 (c, y)).isOpen.measurableSet
    have hsplit := gCF_sum (off2_sub (c, y)) T
      (D := fun x => (off2 (c, y) : Set ℂ) ∩ points (rep x).dom)
      (fun x _ => (off2 (c, y)).isOpen.inter (rep x).dom.isOpen) (fun x _ => inter_subset_left)
      (fun x _ => by
        rw [show (off2 (c, y) : Set ℂ) \ ((off2 (c, y) : Set ℂ) ∩ points (rep x).dom) =
          (off2 (c, y) : Set ℂ) \ points (rep x).dom from sdiff_self_inter]
        exact isOpen_off2_diff (rep_chord x))
      (fun x _ x' _ hne => (rep_disjoint hne).mono inter_subset_right inter_subset_right) hloc
      (Φ := Ψ) (fun x _ z hz => ⟨hoff (hΨ x hz).1, (hΨ x hz).2⟩)
    rw [← hsum] at hsplit
    rw [hsplit]
    refine Finset.prod_congr rfl fun x _ => ?_
    cases x with
    | inl i =>
      obtain ⟨hp, hs, -⟩ := rep_info i
      obtain ⟨hMl, hMp, -, hMc⟩ := hu i
      have hbr := hdu.2 i
      have h2 : InteractingSLE.Chart.pushTest (pc_conformal hp) (φ (Sum.inl i)) = Ψ (Sum.inl i) :=
        hφ (Sum.inl i)
      have hsup : tsupport (φ (Sum.inl i) : ℂ → ℝ) ⊆ offTr ((representative i).branch y) := by
        rw [← chartPre_off h.good hdu.1 hp hs]
        refine tsupport_pull (pc_conformal hp) ?_
        rw [h2]
        exact fun z hz => hoff (hΨ _ hz).1
      rw [← hbr] at hMl hMp hMc
      have h1 := gCF_pocket h.good hdu.1 hp hs (m := m y) (e := e) (k := k) hMl
        (branch_mean hJu.2 hJu.1 h.legal₂.1 h.eq hp hs (h.word i).2 hMp) (φ (Sum.inl i)) hsup
      rw [← hMc _ hsup] at h1
      rw [h2] at h1
      rw [h1, hbr]
      rfl
    | inr j =>
      obtain ⟨hp, hs, -⟩ := rep_info j
      have h1 : f (Sum.inr j) (armRead k w₂ b (Sum.inr j) (W (Sum.inr j) u)) =
          ∫ u, g (Sum.inr j) (W (Sum.inr j) u) ∂μ := rfl
      have hΨj : tsupport (Ψ (Sum.inr j) : ℂ → ℝ) ⊆ points (representative j).dom :=
        fun z hz => (hΨ (Sum.inr j) hz).2
      rw [h1, gCF_other hdu.1 hp hs (pointMean_unique hp (hJu.2.near _ hp hs) (hP₁ _ hp)) hΨj,
        ← hχ _ (hΨj.trans (dom_offTr hp))]
      exact integral_congr_ae (Eventually.of_forall fun u => hgW _ u)
  have hms : MeasurableSet (draw k w₂ b e σ h.good ⁻¹' A) := hD hA
  calc ∫ u in draw k w₂ b e σ h.good ⁻¹' A, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ
      = ∫ u in draw k w₂ b e σ h.good ⁻¹' A, ∏ x ∈ T, g x (W x u) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun u => (hL u).symm)
    _ = _ := key
    _ = _ := setIntegral_congr_ae hms hR

end Fiber
end IGBlueprint.Lib.N5_3Fin
