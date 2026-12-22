import IGBlueprint.Lib.N29_8FibReg
import IGBlueprint.Lib.N29_8FibCone
import IGBlueprint.Lib.N29_8FinBkc
import IGBlueprint.Lib.N29_8FinGro
import IGBlueprint.Lib.N29_4FinTail
import IGBlueprint.Lib.N27_3K1

/-!
# Node 29.8, one fibre: the pulled mean at the free boundary and its growth

`free_lim`: at a point of the line which the past has not reached, the pulled mean has the boundary value of the
cone. `mean_growth`: read through every bank chart, the pulled mean grows at most logarithmically.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Geo
  IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N26_2 (chartBound)

variable {p : Seed} {θ φ d : ℝ} {l : Lens} {a e : PlaneRay} {t : ℝ}

theorem reg_off (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) :
    ∀ z ∈ reg l e t, l.project z ∈ off a e t := fun z hz => by
  obtain ⟨-, h1, h2, -⟩ := ha.chart hb
  exact ⟨h2 (h1.mapsTo hz.1), hz.2⟩

/-- The translated half disk is a bank chart of the half plane. -/
theorem shift_chart (x₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : bankChart (points hWin) ρ fun w => (x₀ : ℂ) + w := by
  refine ⟨hρ, by fun_prop, fun u _ v _ h => add_left_cancel h, fun w hw => ?_, fun x _ L hL hLc => ?_⟩
  · show 0 < ((x₀ : ℂ) + w).im
    have : 0 < w.im := hw.1
    simpa using this
  · have h1 : Tendsto (fun w : ℂ => (x₀ : ℂ) + w) (𝓝[halfDisk ρ] (x : ℂ)) (𝓝 ((x₀ : ℂ) + x)) :=
      ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    have h2 : (x₀ : ℂ) + x ∉ L := fun h => by
      have : 0 < ((x₀ : ℂ) + x).im := hL h
      simp at this
    exact h1 (hLc.isClosed.isOpen_compl.mem_nhds h2)

section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {X : Type} [MeasurableSpace X]
    {b : Ω → PlaneRay} {g D : Ω → PlaneField} {c : Ω → X}

/-- The data at one rational time. -/
structure Slice (κ : Measure Ω) (p : Seed) (θ φ d : ℝ) (l : Lens) (a : PlaneRay) (b : Ω → PlaneRay)
    (g D : Ω → PlaneField) (c : Ω → X) (t : ℝ) : Prop where
  clean : Clean a
  inc : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)
  fine : ∀ x, Fine (b x)
  mg : AEMeasurable g κ
  mD : AEMeasurable D κ
  mc : Measurable c
  gff : GFF κ (fun x => l.field p φ (g x)) (coneHeights p d).mean
  green : GreenGiven κ (readSigma κ fun x => (c x, g x - D x)) D (fun _ => 0) fun x => off a (b x) t
  harm : ∀ᵐ x ∂κ, HarmonicDist (g x - D x) (off a (b x) t)

variable (S : Slice κ p θ φ d l a b g D c t)
include S

/-- The conditional field. -/
theorem Slice.cond : IGBlueprint.ConditionalField (readSigma κ fun x => (c x, g x - D x)) κ
    (fun x => l.field p φ (g x)) fun x => l.field p φ (g x - D x) :=
  cond_field (N42_1Fin.readSigma_le _) S.clean S.inc S.fine N4_1.hWin_adm' S.gff
    (mean_recorded S.clean S.inc S.mg S.mD) (mean_known S.mc S.mg S.mD) S.green

omit [IsProbabilityMeasure κ] in
theorem Slice.rep : ∀ᵐ x ∂κ, Harmonic (reg l (b x) t) (lmean l p φ (hvalue (g x - D x))) ∧
    Represents (l.field p φ (g x - D x)) (reg l (b x) t) (lmean l p φ (hvalue (g x - D x))) := by
  filter_upwards [S.harm] with x hx
  exact mean_rep_on S.clean S.inc (S.fine x) (reg_open (p := p) S.clean S.inc (S.fine x) t) (fun _ hz => hz.1)
    (reg_off S.clean S.inc) hx φ

/-- **The free boundary.** -/
theorem Slice.free : ∀ᵐ x ∂κ, ∀ u ρ : ℝ, 0 < ρ → H ∩ ball (u : ℂ) ρ ⊆ reg l (b x) t →
    Tendsto (fun v => lmean l p φ (hvalue (g x - D x)) v - (coneHeights p d).mean v) (𝓝[H] (u : ℂ)) (𝓝 0) := by
  set m := (coneHeights p d).mean with hm
  let B : Ω → Window := fun x => ⟨reg l (b x) t, reg_open (p := p) S.clean S.inc (S.fine x) t⟩
  have hd : ∀ᵐ x ∂κ, HarmonicDist ((l.field p φ (g x) - regular hWin m) - (l.field p φ (g x) - l.field p φ (g x - D x)))
      (reg l (b x) t) ∧ ∀ v ∈ reg l (b x) t, hvalue ((l.field p φ (g x) - regular hWin m) -
        (l.field p φ (g x) - l.field p φ (g x - D x))) v = lmean l p φ (hvalue (g x - D x)) v - m v := by
    filter_upwards [S.rep] with x hx
    have h1 : (l.field p φ (g x) - regular hWin m) - (l.field p φ (g x) - l.field p φ (g x - D x)) =
        l.field p φ (g x - D x) - regular hWin m := by abel
    have h2 : Harmonic (reg l (b x) t) m := fun z hz => cone_harm z hz.1
    have h3 : Represents (regular hWin m) (reg l (b x) t) m := fun ψ _ => N25_2.regular_apply cone_locInt ψ
    rw [h1]
    have hv : ∀ v ∈ reg l (b x) t, hvalue (l.field p φ (g x - D x) - regular hWin m) v =
        lmean l p φ (hvalue (g x - D x)) v - m v := fun v hv =>
      N27_3K1.hvalue_sub (U := hWin) (B x).isOpen (fun z hz => hz.1) hx.1 h2 hx.2 h3 hv
    refine ⟨⟨fun z => lmean l p φ (hvalue (g x - D x)) z - m z, fun z hz => (hx.1 z hz).sub (h2 z hz), fun ψ hψ => ?_⟩, hv⟩
    show l.field p φ (g x - D x) ψ - regular hWin m ψ = _
    rw [hx.2 ψ hψ, h3 ψ hψ, ← integral_sub]
    · exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
    · exact N26_1Fin.integrable_mul_test ψ fun z hz => (hx.1 z (hψ hz)).1.continuousAt
    · exact N26_1Fin.integrable_mul_test ψ fun z hz => (h2 z (hψ hz)).1.continuousAt
  have hodd : ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → ∀ᵐ x ∂κ, MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((l.field p φ (g x) - regular hWin m) -
        (l.field p φ (g x) - l.field p φ (g x - D x))) ∘ fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := fun q hq =>
    odd_of (G₁ := ⊥) (G := readSigma κ fun x => (c x, g x - D x)) (mΩ := mΩ) (P := κ)
      (D₁ := fun x => l.field p φ (g x) - regular hWin m)
      (D := fun x => l.field p φ (g x) - l.field p φ (g x - D x)) (A := fun _ => hWin) (B := B)
      (f := fun _ w => ((q.1 : ℝ) : ℂ) + w) (r := (q.2 : ℝ))
      ⟨bot_le, N42_1Fin.readSigma_le _, ae_of_all _ fun x => ⟨fun z hz => hz.1, le_rfl⟩, cone_center S.gff,
        res_green S.clean S.inc S.fine S.green, hd.mono fun x hx => hx.1,
        ⟨aemeasurable_const, fun A hA => ⟨(fun _ => fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) ⁻¹' A,
          @measurable_const _ _ _ ⊥ _ A hA, ae_of_all _ fun x => Iff.rfl⟩⟩,
        ae_of_all _ fun _ => shift_chart _ hq⟩
  have hall : ∀ᵐ x ∂κ, ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((l.field p φ (g x) - regular hWin m) -
        (l.field p φ (g x) - l.field p φ (g x - D x))) ∘ fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := by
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
theorem Slice.growth {E : Ω → Set ℂ} (hE : ∀ x, IsOpen (E x) ∧ E x ⊆ H) :
    ∀ᵐ x ∂κ, E x ⊆ reg l (b x) t → ∀ f r, bankChart (E x) r f → chartBound (lmean l p φ (hvalue (g x - D x)) ∘ f) r := by
  classical
  let K : Ω → Set ℂ := fun x => if E x ⊆ reg l (b x) t then (E x)ᶜ else univ
  have hK : ∀ᵐ x ∂κ, IsClosed (K x) ∧ HarmonicDist (l.field p φ (g x - D x)) (points hWin \ K x) := by
    filter_upwards [S.rep] with x hx
    by_cases h : E x ⊆ reg l (b x) t
    · have h1 : K x = (E x)ᶜ := ite_eq_left h
      rw [h1]
      refine ⟨(hE x).1.isClosed_compl, lmean l p φ (hvalue (g x - D x)), fun z hz => hx.1 z (h (not_not.1 hz.2)),
        fun ψ hψ => hx.2 ψ (hψ.trans fun z hz => h (not_not.1 hz.2))⟩
    · have h1 : K x = univ := ite_eq_right h
      rw [h1, sdiff_univ]
      refine ⟨isClosed_univ, fun _ => 0, fun z hz => absurd hz (notMem_empty z), fun ψ hψ => ?_⟩
      have h2 : ψ = 0 := by
        ext z
        exact image_eq_zero_of_notMem_tsupport fun h => hψ h
      rw [h2, map_zero]; simp
  filter_upwards [chart_log _ ⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩, N4_1.hWin_adm'⟩ cone_harm S.gff S.cond hK cone_bound, S.rep] with x h1 h2 h f r hf
  have h3 : H \ K x = E x := by
    rw [show K x = (E x)ᶜ from ite_eq_left h, Set.sdiff_compl]; exact inter_eq_right.2 (hE x).2
  have h4 := h1 f r (by rw [h3]; exact hf)
  intro u hu
  obtain ⟨C, hC, h5⟩ := h4 u hu
  refine ⟨C, hC, fun w hw => ?_⟩
  have h6 : f w ∈ E x := hf.2.2.2.1 ⟨hw.1, ball_subset_ball hu.2.le hw.2⟩
  have h7 := h5 w hw
  have h8 : hvalue (l.field p φ (g x - D x)) (f w) = lmean l p φ (hvalue (g x - D x)) (f w) :=
    N26_2.hvalue_eq (U := hWin) (reg_open (p := p) S.clean S.inc (S.fine x) t) (fun z hz => hz.1) h2.1 h2.2 (h h6)
  simp only [Function.comp_apply] at h7 ⊢
  rwa [h8] at h7

end

end IGBlueprint.Lib.N29_8Fib
