import IGBlueprint.CommonGate
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N26_2Base

/-! Pulling a sheet field of the whole plane into a chart: the unexplained field
is pulled by the shifted chart, and everything else is an explicit function. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

theorem continuousOn_insertion {l : Sheet} {O : Window} (hover : l.over O) (p : Seed) :
    ContinuousOn (l.insertion p) (points O) := by
  have h := hover.1.continuousOn
  unfold Sheet.insertion
  exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h)).sub
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h))

theorem pull_sheet_identity {U V : Window} {h : Fld U} {H Y : Fld V}
    {O : Window} {l : Sheet} (hover : l.over O) (hOU : O ≤ U) (p : Seed) (c : ℝ)
    (hV : ∀ v ∈ points V, v + l.z ∈ points U) (hH : H = moveField V l.z c h)
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1)) (hfi : InjOn f (halfDisk 1))
    (hfO : MapsTo f (halfDisk 1) (points O))
    {A : Set ℂ} (hfA : MapsTo (fun w => f w - l.z) (halfDisk 1) A) (hAV : A ⊆ points V)
    {M : ℂ → ℝ} (hM : ContinuousOn M A) (hrep : Represents (H - Y) A M)
    (φ : Test (hCap 1)) :
    pullAdd (hCap 1) f (fun _ => 0) (l.field O p h) φ =
      pullAdd (hCap 1) (fun w => f w - l.z) (fun _ => 0) Y φ +
      ∫ w, (M (f w - l.z) + l.insertion p (f w) - c) * φ w := by
  have hpt : points (hCap 1) = halfDisk 1 := (N26_2.isOpen_halfDisk 1).interior_eq
  have hVo : IsOpen (points (hCap 1)) := (hCap 1).isOpen
  set g : ℂ → ℂ := fun w => f w - l.z with hg
  have hfd' : DifferentiableOn ℂ f (points (hCap 1)) := hpt ▸ hfd
  have hfi' : InjOn f (points (hCap 1)) := hpt ▸ hfi
  have hgd : DifferentiableOn ℂ g (points (hCap 1)) := hfd'.sub_const l.z
  have hgi : InjOn g (points (hCap 1)) := fun a ha b hb hab => hfi' ha hb (sub_left_inj.1 hab)
  obtain ⟨PO, hPOs, hPO, hPOa, hPOj⟩ := N4_6FieldCompose.pullAdd_rule (U := O) (V := hCap 1)
    (f := f) (b := fun _ => 0) hfd' hfi' (hpt ▸ hfO) continuousOn_const
  have hgV : MapsTo g (points (hCap 1)) (points V) := fun w hw => hAV (hfA (hpt ▸ hw))
  obtain ⟨PY, hPYs, hPY, hPYa, hPYj⟩ := N4_6FieldCompose.pullAdd_rule (U := V)
    (V := hCap 1) (f := g) (b := fun _ => 0) hgd hgi hgV continuousOn_const
  obtain ⟨PT, hPTs, hPT, hPTa, hPTj⟩ := N4_6FieldCompose.pullAdd_rule (U := U)
    (V := V) (f := fun w => w + l.z) (b := fun _ => c)
    (differentiableOn_id.add_const l.z) (fun a _ b _ hab => add_right_cancel hab)
    hV continuousOn_const
  beta_reduce at hPO hPY hPT hPTj
  have hPO0 : ∀ (k : Fld O) (ψ : Test (hCap 1)),
      pullAdd (hCap 1) f (fun _ => 0) k ψ = k (PO ψ) := fun k ψ => by
    rw [hPO]; simp
  have hPY0 : ∀ (k : Fld V) (ψ : Test (hCap 1)),
      pullAdd (hCap 1) g (fun _ => 0) k ψ = k (PY ψ) := fun k ψ => by
    rw [hPY]; simp
  -- the test functions agree
  have htest : PT (PY φ) = asTest U (PO φ) := by
    refine DFunLike.ext _ _ fun v => ?_
    rw [N4_7.asTest_apply hOU (PO φ) v]
    have hPTv : v - l.z ∈ points V → PT (PY φ) v = PY φ (v - l.z) := by
      intro hv
      have h1 := hPTj (PY φ) (v - l.z) hv
      have h2 : deriv (fun w : ℂ => w + l.z) (v - l.z) = 1 := by
        rw [deriv_add_const, deriv_id'']
      rw [h2, sub_add_cancel] at h1
      simpa using h1
    by_cases hv : v ∈ f '' points (hCap 1)
    · obtain ⟨w, hw, rfl⟩ := hv
      rw [hPTv (hgV hw)]
      have hd0 : deriv f w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hVo hfd' hfi' hw
      have hdg : deriv g w = deriv f w := by rw [hg]; exact deriv_sub_const l.z
      have h1 := hPYj φ w hw
      have h2 := hPOj φ w hw
      rw [hdg] at h1
      have h3 : ‖deriv f w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd0)
      exact mul_right_cancel₀ h3 (h1.trans h2.symm)
    · have h1 : PO φ v = 0 := by
        by_contra hne
        exact hv (hPOs φ (subset_tsupport _ hne))
      have h2 : PT (PY φ) v = 0 := by
        by_contra hne
        obtain ⟨a, ha, hav⟩ := hPTs (PY φ) (subset_tsupport _ hne)
        have ha' : v - l.z = a := by rw [← hav]; exact add_sub_cancel_right a l.z
        have h3 : PY φ (v - l.z) ≠ 0 := by
          rw [← hPTv (ha' ▸ ha)]
          exact hne
        obtain ⟨w, hw, hwv⟩ := hPYs φ (subset_tsupport _ h3)
        exact hv ⟨w, hw, sub_left_inj.1 hwv⟩
      rw [h1, h2]
  -- the three rules
  have hins : LocallyIntegrableOn (l.insertion p) (points O) :=
    (continuousOn_insertion hover p).locallyIntegrableOn O.isOpen.measurableSet
  have e1 : pullAdd (hCap 1) f (fun _ => 0) (l.field O p h) φ =
      h (asTest U (PO φ)) + ∫ w, l.insertion p (f w) * φ w := by
    rw [hPO0]
    show (restrictField O h) (PO φ) + (regular O (l.insertion p)) (PO φ) = _
    rw [N4_7.restrictField_apply hOU h (PO φ), N25_2.regular_apply hins (PO φ), hPOa]
  have e2 : H (PY φ) = h (asTest U (PO φ)) + ∫ w, c * φ w := by
    rw [hH]
    show pullAdd V (fun w => w + l.z) (fun _ => c) h (PY φ) = _
    rw [hPT, htest, hPYa (fun _ => c) φ]
  have e3 : Y (PY φ) = pullAdd (hCap 1) g (fun _ => 0) Y φ := by
    rw [hPY0]
  have e4 : H (PY φ) - Y (PY φ) = ∫ w, M (g w) * φ w := by
    have hs : tsupport (PY φ : ℂ → ℝ) ⊆ A := by
      refine (hPYs φ).trans ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hfA (hpt ▸ hw)
    have h1 := hrep (PY φ) hs
    rw [hPYa M φ] at h1
    exact h1
  -- integrability
  have i1 : Integrable fun w => M (g w) * φ w := by
    refine N25_2.integrable_mul_test (W := hCap 1) (g := fun w => M (g w)) ?_ φ
    exact hM.comp hgd.continuousOn fun w hw => hfA (hpt ▸ hw)
  have i2 : Integrable fun w => l.insertion p (f w) * φ w := by
    refine N25_2.integrable_mul_test (W := hCap 1) (g := fun w => l.insertion p (f w)) ?_ φ
    exact (continuousOn_insertion hover p).comp hfd'.continuousOn fun w hw => hfO (hpt ▸ hw)
  have i3 : Integrable fun w => c * φ w :=
    N25_2.integrable_mul_test (W := hCap 1) (g := fun _ => c) continuousOn_const φ
  have hsplit : ∫ w, (M (g w) + l.insertion p (f w) - c) * φ w =
      (∫ w, M (g w) * φ w) + (∫ w, l.insertion p (f w) * φ w) - ∫ w, c * φ w := by
    have h1 : (fun w => (M (g w) + l.insertion p (f w) - c) * φ w) =
        fun w => (M (g w) * φ w + l.insertion p (f w) * φ w) - c * φ w := by
      funext w
      ring
    have i12 : Integrable fun w => M (g w) * φ w + l.insertion p (f w) * φ w := i1.add i2
    rw [h1, integral_sub i12 i3, integral_add i1 i2]
  show _ = _ + ∫ w, (M (g w) + l.insertion p (f w) - c) * φ w
  rw [e1, ← e3, hsplit]
  linarith [e2, e4]

end IGBlueprint.Lib.N27_5
