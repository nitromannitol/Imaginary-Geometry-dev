import IGBlueprint.Lib.N40_4FinCel
import IGBlueprint.Lib.N29_8FibFree

/-!
# Node 40.4, one fibre: the free boundary and the growth for a general mean

The text of `Lib/N29_8FibFree.lean` for a cell (`Cell`) with an obstacle `K`, where the field in the chart is a free field with
any bounded harmonic mean `m`. `Slit.free`: at a point of the line which the obstacle does not reach the conditional mean has
the values of `m`. `Slit.growth`: read through every bank chart the conditional mean grows at most logarithmically.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Fib
  IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N26_2 (chartBound)
open IGBlueprint.Lib.N29_8Fib (isOpen_H')

variable {p : Seed} {φ : ℝ} {S : Set ℂ} {Λ : ℂ → ℂ} {A : ℂ → ℝ} {m : ℂ → ℝ}

/-- A bounded harmonic mean on the half plane. -/
structure Mean (m : ℂ → ℝ) : Prop where
  harm : Harmonic (points hWin) m
  bound : ∃ B, ∀ z ∈ H, |m z| ≤ B

theorem Mean.locInt (h : Mean m) : LocallyIntegrableOn m (points hWin) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (h.harm z hz).1.continuousAt.continuousWithinAt)
    hWin.isOpen.measurableSet

/-- The centered field. -/
theorem Mean.center {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} {f : Ω → HField} (hm : Mean m) (h : GFF κ f m) :
    GreenGiven κ ⊥ (fun x => f x - regular hWin m) (fun _ => 0) (points ∘ fun _ => hWin) := by
  have h1 : GFF κ (fun x => f x - regular hWin m) (fun _ => 0) := by
    refine ⟨h.1, N25_2.measurable_fld_iff.2 fun ψ =>
      ((LQGMetric.measurable_distOn_apply ψ).comp h.2.1).sub measurable_const, ?_⟩
    have h2 : (fun (φ : Test hWin) ω => (f ω - regular hWin m) φ - ∫ z, (0 : ℝ) * φ z) =
        fun φ ω => f ω φ - ∫ z, m z * φ z := by
      funext φ ω
      simp only [zero_mul, integral_zero, sub_zero]
      show f ω φ - regular hWin _ φ = _
      rw [N25_2.regular_apply hm.locInt]
    rw [h2]; exact h.2.2
  have h3 := N26_1Fin.gff_green N4_1.hWin_adm' (locallyIntegrableOn_const (0 : ℝ)) h1
  rw [N25_2.regular_zero] at h3
  exact h3

section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {X : Type} [MeasurableSpace X]
    {K : Ω → Set ℂ} {g D : Ω → PlaneField} {c : Ω → X}

/-- The data at one time: the obstacle `K`, the residual field `D`, the record `c`. -/
structure Slit (κ : Measure Ω) (p : Seed) (φ : ℝ) (S : Set ℂ) (Λ : ℂ → ℂ) (A : ℂ → ℝ) (m : ℂ → ℝ) (K : Ω → Set ℂ)
    (g D : Ω → PlaneField) (c : Ω → X) : Prop where
  cell : Cell S Λ A
  mean : Mean m
  cls : ∀ x, IsClosed (K x)
  mg : AEMeasurable g κ
  mD : AEMeasurable D κ
  mc : Measurable c
  gff : GFF κ (fun x => fd p Λ A φ (g x)) m
  green : GreenGiven κ (readSigma κ fun x => (c x, g x - D x)) D (fun _ => 0) fun x => S \ K x
  harm : ∀ᵐ x ∂κ, HarmonicDist (g x - D x) (S \ K x)

variable (T : Slit κ p φ S Λ A m K g D c)
include T

/-- The conditional field. -/
theorem Slit.cond : IGBlueprint.ConditionalField (readSigma κ fun x => (c x, g x - D x)) κ
    (fun x => fd p Λ A φ (g x)) fun x => fd p Λ A φ (g x - D x) :=
  cond_field (N42_1Fin.readSigma_le _) T.cell T.cls N4_1.hWin_adm' T.gff
    (mean_recorded T.cell T.mg T.mD) (mean_known T.mc T.mg T.mD) T.green

omit [IsProbabilityMeasure κ] in
theorem Slit.rep : ∀ᵐ x ∂κ, Harmonic (rg Λ (K x)) (mn p Λ A φ (hvalue (g x - D x))) ∧
    Represents (fd p Λ A φ (g x - D x)) (rg Λ (K x)) (mn p Λ A φ (hvalue (g x - D x))) := by
  filter_upwards [T.harm] with x hx
  exact mean_rep_on T.cell (T.cls x) (rg_open T.cell (T.cls x)) (fun _ hz => hz.1)
    (rg_off T.cell) hx φ

/-- **The free boundary.** -/
theorem Slit.free : ∀ᵐ x ∂κ, ∀ u ρ : ℝ, 0 < ρ → H ∩ ball (u : ℂ) ρ ⊆ rg Λ (K x) →
    Tendsto (fun v => mn p Λ A φ (hvalue (g x - D x)) v - m v) (𝓝[H] (u : ℂ)) (𝓝 0) := by
  let B : Ω → Window := fun x => ⟨rg Λ (K x), rg_open T.cell (T.cls x)⟩
  have hd : ∀ᵐ x ∂κ, HarmonicDist ((fd p Λ A φ (g x) - regular hWin m) - (fd p Λ A φ (g x) - fd p Λ A φ (g x - D x)))
      (rg Λ (K x)) ∧ ∀ v ∈ rg Λ (K x), hvalue ((fd p Λ A φ (g x) - regular hWin m) -
        (fd p Λ A φ (g x) - fd p Λ A φ (g x - D x))) v = mn p Λ A φ (hvalue (g x - D x)) v - m v := by
    filter_upwards [T.rep] with x hx
    have h1 : (fd p Λ A φ (g x) - regular hWin m) - (fd p Λ A φ (g x) - fd p Λ A φ (g x - D x)) =
        fd p Λ A φ (g x - D x) - regular hWin m := by abel
    have h2 : Harmonic (rg Λ (K x)) m := fun z hz => T.mean.harm z hz.1
    have h3 : Represents (regular hWin m) (rg Λ (K x)) m := fun ψ _ => N25_2.regular_apply T.mean.locInt ψ
    rw [h1]
    have hv : ∀ v ∈ rg Λ (K x), hvalue (fd p Λ A φ (g x - D x) - regular hWin m) v =
        mn p Λ A φ (hvalue (g x - D x)) v - m v := fun v hv =>
      N27_3K1.hvalue_sub (U := hWin) (B x).isOpen (fun z hz => hz.1) hx.1 h2 hx.2 h3 hv
    refine ⟨⟨fun z => mn p Λ A φ (hvalue (g x - D x)) z - m z, fun z hz => (hx.1 z hz).sub (h2 z hz), fun ψ hψ => ?_⟩, hv⟩
    show fd p Λ A φ (g x - D x) ψ - regular hWin m ψ = _
    rw [hx.2 ψ hψ, h3 ψ hψ, ← integral_sub]
    · exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
    · exact N26_1Fin.integrable_mul_test ψ fun z hz => (hx.1 z (hψ hz)).1.continuousAt
    · exact N26_1Fin.integrable_mul_test ψ fun z hz => (h2 z (hψ hz)).1.continuousAt
  have hodd : ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → ∀ᵐ x ∂κ, MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((fd p Λ A φ (g x) - regular hWin m) -
        (fd p Λ A φ (g x) - fd p Λ A φ (g x - D x))) ∘ fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := fun q hq =>
    odd_of (G₁ := ⊥) (G := readSigma κ fun x => (c x, g x - D x)) (mΩ := mΩ) (P := κ)
      (D₁ := fun x => fd p Λ A φ (g x) - regular hWin m)
      (D := fun x => fd p Λ A φ (g x) - fd p Λ A φ (g x - D x)) (A := fun _ => hWin) (B := B)
      (f := fun _ w => ((q.1 : ℝ) : ℂ) + w) (r := (q.2 : ℝ))
      ⟨bot_le, N42_1Fin.readSigma_le _, ae_of_all _ fun x => ⟨fun z hz => hz.1, le_rfl⟩, T.mean.center T.gff,
        res_green T.cell T.cls T.green, hd.mono fun x hx => hx.1,
        ⟨aemeasurable_const, fun A hA => ⟨(fun _ => fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) ⁻¹' A,
          @measurable_const _ _ _ ⊥ _ A hA, ae_of_all _ fun x => Iff.rfl⟩⟩,
        ae_of_all _ fun _ => shift_chart _ hq⟩
  have hall : ∀ᵐ x ∂κ, ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((fd p Λ A φ (g x) - regular hWin m) -
        (fd p Λ A φ (g x) - fd p Λ A φ (g x - D x))) ∘ fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q.2 : ℝ)
    · filter_upwards [hodd q hq] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hq
  filter_upwards [hall, hd] with x h1 h2 u ρ hρ hsub
  obtain ⟨x₀, hx₀⟩ := exists_rat_btwn (show u < u + ρ / 4 by linarith)
  obtain ⟨r, hr⟩ := exists_rat_btwn (show ρ / 4 < ρ / 2 by linarith)
  have hr0 : 0 < (r : ℝ) := by linarith [hr.1]
  have hux : |u - x₀| < ρ / 4 := by rw [abs_lt]; constructor <;> linarith [hx₀.1, hx₀.2]
  have hmaps : MapsTo (fun w : ℂ => (((x₀ : ℝ)) : ℂ) + w) (halfDisk (r : ℝ)) (points (B x)) := fun w hw => by
    refine hsub ⟨(shift_chart (x₀ : ℝ) hr0).2.2.2.1 hw, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have h3 : ((x₀ : ℝ) : ℂ) + w - u = w - ((u - x₀ : ℝ) : ℂ) := by push_cast; ring
    rw [h3]
    have h4 : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    have h5 : ‖((u - x₀ : ℝ) : ℂ)‖ = |u - x₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le w ((u - x₀ : ℝ) : ℂ), hr.2]
  have h3 := odd_lim (h1 (x₀, r) hr0 hmaps ((|u - x₀| + r) / 2) ⟨by positivity, by simp only; linarith [hr.1]⟩)
    (x := u - x₀) (by linarith [hr.1])
  have h4 : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝[H] (u : ℂ)) (𝓝[H] ((u - x₀ : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝 (u : ℂ)) (𝓝 ((u : ℂ) - ((x₀ : ℝ) : ℂ))) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [Complex.ofReal_sub]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < y.im := hy
      show 0 < (y - ((x₀ : ℝ) : ℂ)).im
      simpa using this
  refine (h3.comp h4).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)] with y hy hy2
  simp only [Function.comp_apply, add_sub_cancel]
  exact h2.2 y (hsub ⟨hy, hy2⟩)

/-- **The growth.** -/
theorem Slit.growth {E : Ω → Set ℂ} (hE : ∀ x, IsOpen (E x) ∧ E x ⊆ H) :
    ∀ᵐ x ∂κ, E x ⊆ rg Λ (K x) → ∀ f r, bankChart (E x) r f → chartBound (mn p Λ A φ (hvalue (g x - D x)) ∘ f) r := by
  classical
  let Q : Ω → Set ℂ := fun x => if E x ⊆ rg Λ (K x) then (E x)ᶜ else univ
  have hK : ∀ᵐ x ∂κ, IsClosed (Q x) ∧ HarmonicDist (fd p Λ A φ (g x - D x)) (points hWin \ Q x) := by
    filter_upwards [T.rep] with x hx
    by_cases h : E x ⊆ rg Λ (K x)
    · have h1 : Q x = (E x)ᶜ := ite_eq_left h
      rw [h1]
      refine ⟨(hE x).1.isClosed_compl, mn p Λ A φ (hvalue (g x - D x)), fun z hz => hx.1 z (h (not_not.1 hz.2)),
        fun ψ hψ => hx.2 ψ (hψ.trans fun z hz => h (not_not.1 hz.2))⟩
    · have h1 : Q x = univ := ite_eq_right h
      rw [h1, sdiff_univ]
      refine ⟨isClosed_univ, fun _ => 0, fun z hz => absurd hz (notMem_empty z), fun ψ hψ => ?_⟩
      have h2 : ψ = 0 := by
        ext z
        exact image_eq_zero_of_notMem_tsupport fun h => hψ h
      rw [h2, map_zero]; simp
  filter_upwards [chart_log _ ⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩, N4_1.hWin_adm'⟩ T.mean.harm T.gff T.cond hK T.mean.bound, T.rep] with x h1 h2 h f r hf
  have h3 : H \ Q x = E x := by
    rw [show Q x = (E x)ᶜ from ite_eq_left h, Set.sdiff_compl]; exact inter_eq_right.2 (hE x).2
  have h4 := h1 f r (by rw [h3]; exact hf)
  intro u hu
  obtain ⟨C, hC, h5⟩ := h4 u hu
  refine ⟨C, hC, fun w hw => ?_⟩
  have h6 : f w ∈ E x := hf.2.2.2.1 ⟨hw.1, ball_subset_ball hu.2.le hw.2⟩
  have h7 := h5 w hw
  have h8 : hvalue (fd p Λ A φ (g x - D x)) (f w) = mn p Λ A φ (hvalue (g x - D x)) (f w) :=
    N26_2.hvalue_eq (U := hWin) (rg_open T.cell (T.cls x)) (fun z hz => hz.1) h2.1 h2.2 (h h6)
  simp only [Function.comp_apply] at h7 ⊢
  rwa [h8] at h7

end

/-- **The clause `Fib.law`.** -/
theorem fib_law {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {K : Ω → Set ℂ} {g D : Ω → PlaneField} (hG : G ≤ mΩ) (hC : Cell S Λ A)
    (hK : ∀ x, IsClosed (K x))
    (hD : AEMeasurable D κ) (hm : ∀ χ : LQGMetric.TestC, AEStronglyMeasurable[G] (fun x => (g x - D x) χ) κ)
    (hgr : GreenGiven κ G D (fun _ => 0) fun x => (S \ K x)) (ψ : HTest) :
    ∀ᵐ x ∂κ, condExp G κ (fun x => cis (fd p Λ A φ (g x) ψ)) x =
      charGaussian (fd p Λ A φ (g x - D x) ψ) (greenCov (rg Λ (K x)) ψ ψ) := by
  obtain ⟨P, h1, h2, h3, -⟩ := hC.rule p φ
  have e1 : (fun x => cis (fd p Λ A φ (g x) ψ)) = fun x => cis (((g x - D x) (P ψ) + ∫ z, cor p Λ A φ z * ψ z) + D x (P ψ)) := by
    funext x
    rw [h3]
    congr 1
    show _ = g x (P ψ) - D x (P ψ) + _ + _
    ring
  have h4 := law_step hG ((hm (P ψ)).add (aestronglyMeasurable_const (b := ∫ z, cor p Λ A φ z * ψ z)))
    ((LQGMetric.measurable_distOn_apply (P ψ)).comp_aemeasurable hD) (hgr.2.2 (P ψ))
  rw [e1]
  filter_upwards [h4] with x h5
  refine h5.trans ?_
  rw [h3, rg_energy hC (hK x) (h1 ψ) (h2 ψ)]
  rfl

end IGBlueprint.Lib.N40_4Fin
