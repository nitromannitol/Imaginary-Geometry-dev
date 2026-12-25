import MoT.S11ZGA
import MoT.S11GA

/-!
# 11.Zg, part B: the half-plane, insertions, finite products

The field on `ℍ` is the even part of the field on `ℂ`, and the even part on radius `δ` is read from the field
on radius `δ`. An insertion adds a fixed field. Products: `QuantumZipper.GermZeroOne.isTrivialSigma_iInf_biSup`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZG

open MoT.S03F1 MoT.Anc

/-- A map which reads radius `δ` from radius `δ` keeps the triviality of the germ. -/
theorem trivial_map {U V : Window} {μ : Measure (Fld U)} (h : IsTrivialSigma (germ U) μ)
    {F : Fld U → Fld V} (hF : Measurable F)
    (hloc : ∀ δ : ℝ, 0 < δ → ∃ f : Fld (ballWin U δ) → Fld (ballWin V δ), Measurable f ∧
      ∀ g, near δ (F g) = f (near δ g)) : IsTrivialSigma (germ V) (μ.map F) := by
  intro A hA
  rw [Measure.map_apply hF (germ_meas hA)]
  refine h _ (MeasurableSpace.measurableSet_iInf.2 fun δ => ?_)
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_iInf.1 hA δ
  obtain ⟨f, hf, e⟩ := hloc δ.1 δ.2
  refine ⟨f ⁻¹' B, hf hB, ?_⟩
  ext g
  simp only [mem_preimage, e]

theorem near_add {U : Window} (δ : ℝ) (g f : Fld U) : near δ (g + f) = near δ g + near δ f := by
  refine DFunLike.ext _ _ fun ψ => ?_
  change _ = near δ g ψ + near δ f ψ
  rw [near_eval, near_eval, near_eval]; rfl

theorem measurable_add_fld {U : Window} (f : Fld U) : Measurable fun g : Fld U => g + f :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => (measurable_eval φ).add_const (f φ)

/-- Adding a fixed field keeps the triviality of the germ. -/
theorem trivial_add {U : Window} {μ : Measure (Fld U)} (h : IsTrivialSigma (germ U) μ) (f : Fld U) :
    IsTrivialSigma (germ U) (μ.map fun g => g + f) :=
  trivial_map h (measurable_add_fld f) fun δ _ =>
    ⟨fun k => k + near δ f, measurable_add_fld _, fun g => near_add δ g f⟩

/-! ## The half-plane -/

theorem mem_ballWin_top {r : ℝ} {z : ℂ} : z ∈ points (ballWin ⊤ r) ↔ ‖z‖ < r := by
  have : IsOpen (Metric.ball (0 : ℂ) r ∩ points ⊤) := Metric.isOpen_ball.inter isOpen_univ
  change z ∈ interior (Metric.ball (0 : ℂ) r ∩ points ⊤) ↔ _
  rw [this.interior_eq]
  constructor
  · intro h; simpa using h.1
  · intro h; exact ⟨by simpa using h, mem_univ z⟩

theorem ball_star (r : ℝ) : MapsTo star (points (ballWin ⊤ r)) (points (ballWin ⊤ r)) := fun z hz => by
  rw [mem_ballWin_top] at hz ⊢; rwa [norm_star]

theorem ball_half (r : ℝ) : ballWin hWin r ≤ ballWin ⊤ r := fun _ hz =>
  mem_ballWin_top.2 (by simpa using (interior_subset hz).1)

theorem near_even (δ : ℝ) (g : PlaneField) :
    near δ (evenFld hWin g) = evenFld (ballWin hWin δ) (near δ g) := by
  refine DFunLike.ext _ _ fun ψ => ?_
  rw [near_eval, evenFld_eval S03F2.top_star le_top, evenFld_eval (ball_star δ) (ball_half δ), near_eval]
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  rw [asTest_apply (ballWin_le ⊤ δ)]
  change (√2)⁻¹ * (asTest ⊤ (asTest hWin ψ) z + asTest ⊤ (fun z => asTest hWin ψ (star z)) z) =
    (√2)⁻¹ * (asTest (ballWin ⊤ δ) ψ z + asTest (ballWin ⊤ δ) (fun z => ψ (star z)) z)
  rw [exists_flip S03F2.top_star le_top, exists_flip (ball_star δ) (ball_half δ), asTest_apply le_top,
    asTest_apply (ballWin_le hWin δ), asTest_apply (ballWin_le hWin δ), asTest_apply (ball_half δ)]

/-- the half-plane field pinned on the unit semicircle is the even part of the whole-plane field -/
theorem half_eq : gaussField hWin (pinKer kerH semi) = plane0.map (evenFld hWin) := by
  have h := plane0_gauss.even (V := hWin) S03F2.top_star le_top (S03F2.ker_pin circ_isPin) fun z w => by
    rw [pinKer_circ, pinKer_circ, norm_star, norm_star]
    unfold kerC; rw [norm_star_sub]
  have e : (fun z w => pinKer kerC circ z w + pinKer kerC circ z (star w)) = pinKer kerH semi := by
    funext z w
    rw [pinKer_circ, pinKer_circ, pinKer_semi, norm_star, kerH_eq]; ring
  rw [e] at h
  exact h.map_eq.symm

/-- **The germ of `G - θ log|z|` on `ℂ` is trivial.** -/
theorem germ_plane (θ : ℝ) : IsTrivialSigma (germ ⊤) (modelC θ) := trivial_add germ_plane0 _

/-- **The germ of `G - θ log|z|` on `ℍ` is trivial.** -/
theorem germ_half (θ : ℝ) : IsTrivialSigma (germ hWin) (modelH θ) := by
  refine trivial_add ?_ _
  rw [half_eq]
  exact trivial_map germ_plane0 (measurable_evenFld S03F2.top_star le_top) fun δ _ =>
    ⟨evenFld (ballWin hWin δ), measurable_evenFld (ball_star δ) (ball_half δ), near_even δ⟩

instance (θ : ℝ) : IsProbabilityMeasure (modelC θ) := by unfold modelC; infer_instance
instance (θ : ℝ) : IsProbabilityMeasure (modelH θ) := by unfold modelH; infer_instance

/-! ## Finite products -/

/-- the field on a smaller radius is read from the field on a larger one -/
theorem comap_near_mono (U : Window) : Monotone fun δ : ℝ =>
    MeasurableSpace.comap (near δ : Fld U → Fld (ballWin U δ)) inferInstance := by
  intro a b hab
  have hW : ballWin U a ≤ ballWin U b := interior_mono fun z hz =>
    ⟨Metric.ball_subset_ball hab hz.1, hz.2⟩
  have e : (near a : Fld U → Fld (ballWin U a)) = restrictField (ballWin U a) ∘ near b := by
    funext g
    refine DFunLike.ext _ _ fun ψ => ?_
    rw [Function.comp_apply, near_eval, restrict_eval hW, near_eval]
    congr 1
    refine DFunLike.ext _ _ fun z => ?_
    rw [asTest_apply (ballWin_le U a), asTest_apply (ballWin_le U b), asTest_apply hW]
  change MeasurableSpace.comap (near a : Fld U → Fld (ballWin U a)) inferInstance ≤ _
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Lib.N2_3R.measurable_restrictField hW).comap_le

/-- the field on radius `1/(n+1)` -/
abbrev nearN (U : Window) (n : ℕ) : MeasurableSpace (Fld U) :=
  MeasurableSpace.comap (near (1 / ((n : ℝ) + 1)) : Fld U → _) inferInstance

theorem nearN_le (U : Window) (n : ℕ) :
    nearN U n ≤ (inferInstance : MeasurableSpace (Fld U)) := (measurable_near _).comap_le

theorem nearN_anti (U : Window) : Antitone (nearN U) := fun _ _ h =>
  comap_near_mono U (Nat.one_div_le_one_div h)

theorem nearN_trivial {U : Window} {μ : Measure (Fld U)} (h : IsTrivialSigma (germ U) μ) :
    IsTrivialSigma (⨅ n, nearN U n) μ := by
  refine h.mono (le_iInf fun δ => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ.2
  exact (iInf_le _ n).trans (comap_near_mono U hn.le)

section Prod
variable {ι : Type} [Fintype ι]

/-- the fields of a finite family on radius `1/(n+1)` -/
abbrev famN (ι : Type) [Fintype ι] (U : Window) (n : ℕ) : MeasurableSpace (ι → Fld U) :=
  ⨆ i ∈ (Finset.univ : Finset ι), (nearN U n).comap fun p : ι → Fld U => p i

theorem famN_le (U : Window) (n : ℕ) :
    famN ι U n ≤ (inferInstance : MeasurableSpace (ι → Fld U)) :=
  iSup₂_le fun i _ => (MeasurableSpace.comap_mono (nearN_le U n)).trans (measurable_pi_apply i).comap_le

theorem famN_anti (U : Window) : Antitone (famN ι U) := fun _ _ h =>
  iSup₂_mono fun _ _ => MeasurableSpace.comap_mono (nearN_anti U h)

/-- finite products of one kind of field -/
theorem fam_trivial {U : Window} (μ : ι → Measure (Fld U)) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, IsTrivialSigma (germ U) (μ i)) : IsTrivialSigma (⨅ n, famN ι U n) (Measure.pi μ) := by
  refine isTrivialSigma_iInf_biSup (fun i n => (nearN U n).comap fun p : ι → Fld U => p i)
    (fun i n => (MeasurableSpace.comap_mono (nearN_le U n)).trans (measurable_pi_apply i).comap_le)
    (fun i _ _ h => MeasurableSpace.comap_mono (nearN_anti U h)) ?_ (fun i => ?_) Finset.univ
  · have hi : iIndepFun (fun i (p : ι → Fld U) => p i) (Measure.pi μ) :=
      iIndepFun_pi (X := fun _ g => g) fun _ => aemeasurable_id
    rw [iIndepFun_iff_iIndep] at hi
    exact iIndep_of_iIndep_of_le hi fun i => MeasurableSpace.comap_mono (nearN_le U 0)
  · exact S11G.trivial_iInf_comap (Function.surjective_eval i) (measurePreserving_eval μ i)
      (nearN_le U) (nearN_trivial (h i))

end Prod

/-- finite products of both kinds of fields -/
theorem prod_trivial {ι κ : Type} [Fintype ι] [Fintype κ] (θ : ι → ℝ) (θ' : κ → ℝ) :
    IsTrivialSigma
      (⨅ n, (famN ι hWin n).comap (Prod.fst : (ι → HField) × (κ → PlaneField) → _) ⊔
        (famN κ ⊤ n).comap (Prod.snd : (ι → HField) × (κ → PlaneField) → _))
      ((Measure.pi fun i => modelH (θ i)).prod (Measure.pi fun j => modelC (θ' j))) := by
  refine isTrivialSigma_iInf_sup
    (fun n => (MeasurableSpace.comap_mono (famN_le hWin n)).trans measurable_fst.comap_le)
    (fun n => (MeasurableSpace.comap_mono (famN_le ⊤ n)).trans measurable_snd.comap_le)
    (fun _ _ h => MeasurableSpace.comap_mono (famN_anti hWin h))
    (fun _ _ h => MeasurableSpace.comap_mono (famN_anti ⊤ h)) ?_ ?_ ?_
  · have hi := indepFun_prod (μ := Measure.pi fun i => modelH (θ i))
      (ν := Measure.pi fun j => modelC (θ' j)) (X := fun p => p) (Y := fun p => p)
      measurable_id measurable_id
    rw [IndepFun_iff_Indep] at hi
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hi (MeasurableSpace.comap_mono (famN_le hWin 0)))
      (MeasurableSpace.comap_mono (famN_le ⊤ 0))
  · exact S11G.trivial_iInf_comap Prod.fst_surjective measurePreserving_fst (famN_le hWin)
      (fam_trivial _ fun i => germ_half (θ i))
  · exact S11G.trivial_iInf_comap Prod.snd_surjective measurePreserving_snd (famN_le ⊤)
      (fam_trivial _ fun j => germ_plane (θ' j))

end MoT.S11ZG
