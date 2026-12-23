import IGBlueprint.Lib.N25_1FinGerm
import IGBlueprint.Lib.N28_2FinJoint

/-!
# Node 66.1: the mean given a set which touches the real line

The banks touch the real line, so that their part in a window of the half-plane is read only from the field in the window together with a strip at the
line. A smooth function of compact support in the half-plane does not see a thin strip, so the germ is still independent of the field off the
squares (`star_of_strip`). From this on the proof of 25.1 is the same: `cg_count'` to `exists_germMean'` are the proofs of `N25_1Fin` with `Star`
in place of the local events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm N22_1Fin N25_1Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E}
  {A : Ω → Window}

/-- **Independence of the germ and the field off the selected squares.** -/
def Star (F : Fd b P h r) (Z : Ω → E) (A : Ω → Window) : Prop := ∀ S : Set Ω, Known P (germ b P h Z A) S → ∀ (n : ℕ) (D : Fam) {v : HH},
  v ∈ rg (offc b.U n D.1) → ∫ x in {x | pk (b.wall (A x)) n = D ∧ x ∈ S}, cis (F.iso.L v x) ∂P =
      P.real {x | pk (b.wall (A x)) n = D ∧ x ∈ S} • egau (‖v‖ ^ 2)

/-! ### A strip at the real line -/

section Strip

variable {μ : ℂ → ℝ} {g : Ω → Fld (Background.proper hWin μ).U}

theorem sees_mono {O O' : Window} (hO : O ≤ O') (hO' : O' ≤ hWin) : sees (.proper hWin μ) g O ≤ sees (.proper hWin μ) g O' := by
  have e : (fun x => (Background.proper hWin μ).gauge.localize O (g x)) =
      (restrictField O) ∘ fun x => (Background.proper hWin μ).gauge.localize O' (g x) := by
    funext x
    exact (N28_2Fin.restrict_restrict (U := hWin) hO hO' (g x)).symm
  refine measurable_iff_comap_le.1 ?_
  rw [e]
  exact (N2_3R.measurable_restrictField hO).comp (comap_measurable _)

/-- **The events of the germ are read from the field on the squares and on a strip.** -/
theorem strip_piece (rd : Recovers P Z A) {O : Window} (hO : O ≤ hWin) {n : ℕ} {D : Fam} (hcw : cw (.proper hWin μ) n D.1 ≤ O)
    (hLk : ∀ B : Set E, MeasurableSet B → Known P (sees (.proper hWin μ) g O) {x | (Background.proper hWin μ).wall (A x) ⊆ points O ∧ Z x ∈ B})
    {S : Set Ω} (hS : Known P (germ (.proper hWin μ) P g Z A) S) :
    Known P (sees (.proper hWin μ) g O) {x | pk ((Background.proper hWin μ).wall (A x)) n = D ∧ x ∈ S} := by
  obtain ⟨S₁, hS₁, hSS⟩ := hS
  have h1 : MeasurableSet[readSigma P fun x => (Z x, germPatch (Background.proper hWin μ) (g x) (A x) n)] S₁ := (iInf_le _ n : germ (Background.proper hWin μ) P g Z A ≤ _) _ hS₁
  rw [readSigma_eq] at h1
  obtain ⟨-, _, ⟨B, hB, rfl⟩, hSB⟩ := h1
  obtain ⟨C, hC, hCA⟩ := known_pk (b := Background.proper hWin μ) rd n D
  have hY : Measurable[Com (sees (Background.proper hWin μ) g O) P] fun x => (⟨cw (Background.proper hWin μ) n D.1, (Background.proper hWin μ).gauge.localize (cw (Background.proper hWin μ) n D.1) (g x)⟩ : Patch) := by
    have h2 : Measurable[sees (Background.proper hWin μ) g (cw (Background.proper hWin μ) n D.1)] fun x => (⟨cw (Background.proper hWin μ) n D.1, (Background.proper hWin μ).gauge.localize (cw (Background.proper hWin μ) n D.1) (g x)⟩ : Patch) :=
      (N30_2PatchReplay.measurable_patch_mk _).comp (comap_measurable _)
    exact h2.mono ((sees_mono hcw hO).trans le_com) le_rfl
  have h3 := known_pair (P := P) (L := sees (Background.proper hWin μ) g O) (D := {x | (Background.proper hWin μ).wall (A x) ⊆ points O}) (Z := Z) hLk hY ((hC.prod MeasurableSet.univ).inter hB)
  refine known_congr ?_ h3
  filter_upwards [hSS, hSB, hCA] with x h4 h5 h6
  show (pk ((Background.proper hWin μ).wall (A x)) n = D ∧ x ∈ S) ↔ (Background.proper hWin μ).wall (A x) ⊆ points O ∧ (Z x ∈ C ∧ True) ∧ _ ∈ B
  constructor
  · rintro ⟨h7, h8⟩
    refine ⟨(wall_sub_cw h7).trans hcw, ⟨h6.1 h7, trivial⟩, ?_⟩
    have h9 : (Z x, germPatch (Background.proper hWin μ) (g x) (A x) n) ∈ B := h5.1 (h4.1 h8)
    rwa [germPatch_eq h7] at h9
  · rintro ⟨-, ⟨h7, -⟩, h8⟩
    have h7' := h6.2 h7
    refine ⟨h7', h4.2 (h5.2 ?_)⟩
    show (Z x, germPatch (Background.proper hWin μ) (g x) (A x) n) ∈ B
    rw [germPatch_eq h7']; exact h8

/-- **Locality with a strip gives the independence.** -/
theorem star_of_strip (F : Fd (.proper hWin μ) P g r) (rd : Recovers P Z A)
    (loc : ∀ (m : ℕ) (O : Window), O ≤ hWin → (∀ z : ℂ, 0 < z.im → z.im < 1 / ((m : ℝ) + 1) → z ∈ points O) → ∀ B : Set E, MeasurableSet B →
      Known P (sees (.proper hWin μ) g O) {x | (Background.proper hWin μ).wall (A x) ⊆ points O ∧ Z x ∈ B}) : Star F Z A := by
  intro S hS n D v hv
  refine decor_of_dense F.iso.L (fun f => ?_) hv
  have hK : IsCompact (tsupport f.1) := f.2.2.1
  have hKs : tsupport f.1 ⊆ (offc hWin n D.1 : Set ℂ) := f.2.2.2
  -- a strip which the function does not see
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ z ∈ tsupport f.1, 1 / ((m : ℝ) + 1) < z.im := by
    rcases (tsupport f.1).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, by rw [h0]; exact fun _ h => absurd h (notMem_empty _)⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h0 Complex.continuous_im.continuousOn
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0:ℝ) < z.im from (hKs hz).1)
      exact ⟨m, fun w hw => hm.trans_le (hmin hw)⟩
  set T : Set ℂ := cells n D.1 ∪ {z | z.im ≤ 1 / ((m : ℝ) + 1)} with hT
  have hTc : IsClosed T := (isClosed_cells n D.1).union (isClosed_le Complex.continuous_im continuous_const)
  have hf : tsupport f.1 ⊆ (off hWin T hTc : Set ℂ) := fun z hz =>
    ⟨(hKs hz).1, fun h => h.elim (hKs hz).2 fun h' => absurd (hm z hz) (not_lt.2 h')⟩
  have h1 := F.iso.decor T hTc (gd (up f)) (by
    show gd (up (W := (off hWin T hTc : Set ℂ)) ⟨f.1, f.2.1, f.2.2.1, hf⟩) ∈ _
    exact gd_mem _)
  set O : Window := win (points hWin ∩ T) with hOd
  have hO : O ≤ hWin := fun z hz => (interior_subset hz).1
  have hcw : cw (.proper hWin μ) n D.1 ≤ O := interior_mono (inter_subset_inter_right _ subset_union_left)
  obtain ⟨S', hS', hSS⟩ := strip_piece rd hO hcw (loc m O hO fun z h0 h1 => by
    refine mem_interior.2 ⟨{z : ℂ | 0 < z.im} ∩ {z | z.im < 1 / ((m : ℝ) + 1)}, fun w hw => ⟨hw.1, Or.inr (show w.im ≤ 1 / ((m : ℝ) + 1) from le_of_lt hw.2)⟩,
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const), h0, h1⟩) hS
  have h2 : {x | pk ((Background.proper hWin μ).wall (A x)) n = D ∧ x ∈ S} =ᵐ[P] S' := hSS.mono fun x hx => propext hx
  rw [setIntegral_congr_set h2, measureReal_congr h2]
  exact h1 S' hS'

end Strip

/-! ### The replay of 25.1 -/

/-- **Vectors chosen from the germ.** -/
theorem cg_count' (F : Fd b P h r) (rd : Recovers P Z A) (sv : Star F Z A) {I : Type}
    [Countable I] {κ : Ω → I} (hκ : ∀ i, Known P (germ b P h Z A) {x | κ x = i}) (V : I → HH)
    (m : ℕ) (hV : ∀ᵐ x ∂P, V (κ x) ∈ rg (out b.U (A x) m)) :
    CG P (germ b P h Z A) (fun x => F.iso.L (V (κ x)) x) fun x => ‖V (κ x)‖ ^ 2 := by
  have hG : germ b P h Z A ≤ mΩ := germ_le
  have hmeas : AEMeasurable (fun x => F.iso.L (V (κ x)) x) P := by
    refine aem_of_com (L := mΩ) le_rfl (com_glue (L := mΩ)
      (fun i => com_mono hG _ (hκ i)) (f := fun i x => F.iso.L (V i) x) fun i => ?_)
    exact measurable_com_of_aesm (aemeasurable_Lp _).aestronglyMeasurable
  have hvm : AEStronglyMeasurable[germ b P h Z A] (fun x => ‖V (κ x)‖ ^ 2) P :=
    aesm_of_com hG (com_glue hκ (f := fun i _ => ‖V i‖ ^ 2) fun i => measurable_const)
  refine ⟨hmeas, hvm, ae_of_all _ fun x => sq_nonneg _, fun s S hS => ?_⟩
  -- the pieces
  let T : I × Fam → Set Ω := fun j => {x | pk (b.wall (A x)) m = j.2 ∧ x ∈ S ∩ {x | κ x = j.1}}
  have hSi : ∀ i, Known P (germ b P h Z A) (S ∩ {x | κ x = i}) := fun i =>
    known_inter ⟨S, hS, ae_of_all _ fun _ => Iff.rfl⟩ (hκ i)
  have hT : ∀ j, NullMeasurableSet (T j) P := fun j =>
    nullMeasurable_of_known hG (known_inter (known_pk_germ rd m j.2) (hSi j.1))
  have hU : S = ⋃ j, T j := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => ⟨(κ x, pk (b.wall (A x)) m), rfl, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hd : Pairwise (Function.onFun (AEDisjoint P) T) := fun i j hij => by
    refine Disjoint.aedisjoint (disjoint_left.2 fun x hx hx' => hij (Prod.ext ?_ ?_))
    · exact hx.2.2.symm.trans hx'.2.2
    · exact hx.1.symm.trans hx'.1
  have hi1 : Integrable (fun x => cis (s * F.iso.L (V (κ x)) x)) P :=
    integrable_cis (hmeas.const_mul s)
  have hi2 : Integrable (fun x => ((Real.exp (-(s ^ 2 * ‖V (κ x)‖ ^ 2 / 2)) : ℝ) : ℂ)) P := by
    have hc : Continuous fun y : ℝ => ((Real.exp (-(s ^ 2 * y / 2)) : ℝ) : ℂ) := by fun_prop
    refine Integrable.of_bound (hc.comp_aestronglyMeasurable (hvm.mono hG)) 1
      (ae_of_all _ fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by have : 0 ≤ s ^ 2 * ‖V (κ x)‖ ^ 2 := by positivity
                                    linarith)
  rw [hU, integral_iUnion_ae hT hd hi1.integrableOn, integral_iUnion_ae hT hd hi2.integrableOn]
  refine tsum_congr fun j => ?_
  by_cases hj : V j.1 ∈ rg (offc b.U m j.2.1)
  · have h1 : ∫ x in T j, cis (s * F.iso.L (V (κ x)) x) ∂P =
        ∫ x in T j, cis (F.iso.L (s • V j.1) x) ∂P := by
      refine setIntegral_congr_ae₀ (hT j) ?_
      filter_upwards [cis_smul_L F.iso.L s (V j.1)] with x hx hxT
      have h2 : κ x = j.1 := hxT.2.2
      rw [h2, hx]
    have h3 : ∫ x in T j, ((Real.exp (-(s ^ 2 * ‖V (κ x)‖ ^ 2 / 2)) : ℝ) : ℂ) ∂P =
        ∫ x in T j, egau (‖s • V j.1‖ ^ 2) ∂P := by
      refine setIntegral_congr_ae₀ (hT j) (ae_of_all _ fun x hxT => ?_)
      have h2 : κ x = j.1 := hxT.2.2
      rw [h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; rfl
    rw [h1, h3, setIntegral_const]
    exact sv _ (hSi j.1) m j.2 (Submodule.smul_mem _ s hj)
  · have h0 : P (T j) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hV)
      show ¬ V (κ x) ∈ rg (out b.U (A x) m)
      have h2 : κ x = j.1 := hx.2.2
      rw [h2, out_eq hx.1]; exact hj
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, integral_zero_measure]

theorem cg_res' (F : Fd b P h r) (rd : Recovers P Z A) (sv : Star F Z A) (φ : TestC) (n : ℕ) :
    CG P (germ b P h Z A) (res F A φ n) fun x => ‖rv (out b.U (A x) n) φ‖ ^ 2 :=
  cg_count' F rd sv (κ := fun x => pk (b.wall (A x)) n) (known_pk_germ rd n)
    (fun D => rv (offc b.U n D.1) φ) n (ae_of_all _ fun x => rv_mem (out b.U (A x) n) φ)

theorem cg_res_sub' (F : Fd b P h r) (rd : Recovers P Z A) (sv : Star F Z A) (hr : Reg b P A) (φ : TestC) {n m : ℕ}
    (hnm : n ≤ m) : CG P (germ b P h Z A) (fun x => res F A φ m x - res F A φ n x) fun x =>
      ‖rv (out b.U (A x) m) φ‖ ^ 2 - ‖rv (out b.U (A x) n) φ‖ ^ 2 := by
  have h1 := cg_count' F rd sv (κ := fun x => (pk (b.wall (A x)) n, pk (b.wall (A x)) m))
    (fun i => by
      refine known_congr (ae_of_all _ fun x => ?_)
        (known_inter (known_pk_germ rd n i.1) (known_pk_germ rd m i.2))
      exact Prod.ext_iff)
    (fun i => rv (offc b.U m i.2.1) φ - rv (offc b.U n i.1.1) φ) m
    (ae_of_all _ fun x => sub_mem (rv_mem (out b.U (A x) m) φ)
      (rg_mono (out_mono b.U (A x) hnm) (rv_mem (out b.U (A x) n) φ)))
  refine h1.congr ?_ ?_
  · have h2 : ∀ᵐ x ∂P, ∀ i : Fam × Fam,
        F.iso.L (rv (offc b.U m i.2.1) φ - rv (offc b.U n i.1.1) φ) x =
          F.iso.L (rv (offc b.U m i.2.1) φ) x - F.iso.L (rv (offc b.U n i.1.1) φ) x :=
      ae_all_iff.2 fun i => by rw [map_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [h2] with x hx
    exact hx (pk (b.wall (A x)) n, pk (b.wall (A x)) m)
  · filter_upwards [hr.adm] with x hx
    exact norm_rv_sub_sq (out_mono b.U (A x) hnm) (adm_out hx m) φ

/-- **The residual field.** -/
theorem exists_residual' (F : Fd b P h r) (rd : Recovers P Z A) (sv : Star F Z A) (hr : Reg b P A) :
    ∃ N : TestC → Ω → ℝ, Resid F Z A N := by
  have hG : germ b P h Z A ≤ mΩ := germ_le
  choose N hN hNd using fun φ => CG.exists_limit hG (cg_res' F rd sv φ)
    (fun n m hnm => cg_res_sub' F rd sv hr φ hnm) (tendsto_var hr φ) (mono_var hr φ)
  refine ⟨N, hN, hNd, fun c φ ψ => ?_⟩
  have ht : ∀ φ : TestC, ∀ᵐ x ∂P, Tendsto (fun n => greenCov (points (A x)) φ φ -
      ‖rv (out b.U (A x) n) φ‖ ^ 2) atTop (𝓝 0) := fun φ => by
    filter_upwards [tendsto_var hr φ] with x hx
    simpa using (tendsto_const_nhds (x := greenCov (points (A x)) φ φ)).sub hx
  obtain ⟨k, -, hk⟩ := CG.common hG (ι := Fin 3)
    (R := fun i n x => N (![φ, ψ, c • φ + ψ] i) x - res F A (![φ, ψ, c • φ + ψ] i) n x)
    (fun i n => hNd _ n) fun i => ht _
  filter_upwards [hk, ae_all_iff.2 fun n => res_lin F hr c φ ψ n] with x h1 h2
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  have h6 : Tendsto (fun j => c * (N φ x - res F A φ (k j) x) + (N ψ x - res F A ψ (k j) x) -
      (N (c • φ + ψ) x - res F A (c • φ + ψ) (k j) x)) atTop (𝓝 (c * 0 + 0 - 0)) :=
    ((h3.const_mul c).add h4).sub h5
  have h7 : ∀ j, c * (N φ x - res F A φ (k j) x) + (N ψ x - res F A ψ (k j) x) -
      (N (c • φ + ψ) x - res F A (c • φ + ψ) (k j) x) = c * N φ x + N ψ x - N (c • φ + ψ) x :=
    fun j => by rw [h2]; ring
  simp only [h7] at h6
  have h8 := tendsto_nhds_unique tendsto_const_nhds h6
  linarith

/-- **The germ mean.** -/
theorem exists_germMean' (F : Fd b P h r) (hb : N25_1Fin.Fits b r) (rd : Recovers P Z A) (sv : Star F Z A) (hr : Reg b P A) :
    ∃ M : Ω → Fld b.U, GermMean b P h Z A M := by
  obtain ⟨N, hN⟩ := exists_residual' F rd sv hr
  obtain ⟨M, hMm, hM⟩ : ∃ M : Ω → Fld b.U, AEMeasurable M P ∧
      ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x := by
    rcases id hb with ⟨-, h0⟩ | ⟨-, -, hU⟩
    · exact exists_M_proper hN hr rd h0
    · exact exists_M_plane hN hr rd hU
  exact ⟨M, germMean_of hb hN hr rd hMm hM rd ⟨id, measurable_id, ae_of_all _ fun _ => rfl⟩⟩

end IGBlueprint.Lib.N66_1Fin
