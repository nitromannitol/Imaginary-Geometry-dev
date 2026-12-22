import IGBlueprint.Lib.N25_1FinCutK
import IGBlueprint.Lib.N25_1FinFd
import IGBlueprint.Lib.N25_3FinAdm

/-!
# Node 25.1: the germ of the field at finitely many points

`seed_proper`, `seed_plane`: an event which is read from the field on every grid neighbourhood of a
finite set has probability zero or one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
open N21_2Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {r : ℝ}

/-- The windows shrinking to `K`. -/
def seedWin (U : Window) (K : Set ℂ) (n : ℕ) : Window := win (points U ∩ gset K n)

omit [IsProbabilityMeasure P] in
theorem setIntegral_known {S S' : Set Ω} (hS : ∀ᵐ x ∂P, x ∈ S ↔ x ∈ S') (g : Ω → ℂ) :
    ∫ x in S, g x ∂P = ∫ x in S', g x ∂P :=
  setIntegral_congr_set (hS.mono fun _ hx => propext hx)

/-- Seen events are independent of the Gaussian vectors. -/
theorem seed_decor (F : Fd b P h r) {K : Set ℂ} (hK : K.Finite) {S : Set Ω}
    (hS : ∀ n, Known P (sees b h (seedWin b.U K n)) S) {v : HH} (hv : v ∈ rg b.U) :
    ∫ x in S, cis (F.iso.L v x) ∂P = P.real S • egau (‖v‖ ^ 2) := by
  refine decor_of_dense F.iso.L (fun f => ?_) hv
  choose n f' h1 _ using fun k : ℕ => exists_cutK (0 : TestC) hK f (Nat.one_div_pos_of_nat
    (α := ℝ) (n := k))
  have hlim : Tendsto (fun k => gd (up (f' k))) atTop (𝓝 (gd (up f))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [norm_sub_rev]; exact h1 k
  have h2 : ∀ k, ∫ x in S, cis (F.iso.L (gd (up (f' k))) x) ∂P =
      P.real S • egau (‖gd (up (f' k))‖ ^ 2) := fun k => by
    obtain ⟨S', hS', hSS⟩ := hS (n k)
    rw [setIntegral_known hSS, measureReal_congr (hSS.mono fun _ hx => propext hx)]
    exact F.iso.decor _ (isClosed_gset K (n k)) _ (gd_mem (f' k)) S' hS'
  refine tendsto_nhds_unique (tendsto_integral_cis ((F.iso.L.continuous.tendsto _).comp hlim) S)
    (Tendsto.congr (fun k => (h2 k).symm) ?_)
  exact ((continuous_egau.tendsto _).comp (hlim.norm.pow 2)).const_smul _

theorem seedWin_le (U : Window) (K : Set ℂ) (n : ℕ) : seedWin U K n ≤ U := fun _ hz =>
  (interior_subset hz).1

/-- **The zero-one law**, from the characters. -/
theorem seed_core (F : Fd b P h r) {K : Set ℂ} (hK : K.Finite) {S : Set Ω}
    (hS : ∀ n, Known P (sees b h (seedWin b.U K n)) S)
    (hc : ∀ χ : Test b.U, resonant r χ →
      (∃ u ∈ rg b.U, ∃ c : ℝ, (F.iso.L u : Ω → ℝ) =ᵐ[P] fun x => h x χ - c) ∨
      ((∫ x in S, cis (h x χ) ∂P = 0) ∧ ∫ x, cis (h x χ) ∂P = 0)) : P S = 0 ∨ P Sᶜ = 0 := by
  obtain ⟨S', hS', hSS⟩ := hS 0
  have hO := F.le _ (seedWin_le b.U K 0)
  have hSo : MeasurableSet[observed h] S' := hO _ hS'
  have hSm : MeasurableSet S' := F.meas.comap_le _ hSo
  set p := P.real S' with hp
  have hSp : P.real S = p := measureReal_congr (hSS.mono fun _ hx => propext hx)
  let u : Ω → ℝ := fun x => S'.indicator (fun _ => (1 : ℝ)) x - p
  have hum : StronglyMeasurable[observed h] u :=
    ((@measurable_const _ _ _ (observed h) (1 : ℝ)).indicator hSo).stronglyMeasurable.sub
      stronglyMeasurable_const
  have hui : Integrable u P := ((integrable_const (1 : ℝ)).indicator hSm).sub (integrable_const p)
  have hcm : ∀ χ : Test b.U, Integrable (fun x => cis (h x χ)) P := fun χ =>
    integrable_cis ((InteractingSLE.Sobolev.measurable_distOn_apply χ).comp F.meas).aemeasurable
  have h1 : ∀ χ : Test b.U, resonant r χ → ∫ x, (u x : ℂ) * cis (h x χ) ∂P = 0 := fun χ hχ => by
    have e : (fun x => (u x : ℂ) * cis (h x χ)) =
        fun x => S'.indicator (fun x => cis (h x χ)) x - (p : ℂ) * cis (h x χ) := funext fun x => by
      show ((S'.indicator (fun _ => (1 : ℝ)) x - p : ℝ) : ℂ) * _ = _
      by_cases hx : x ∈ S'
      · rw [indicator_of_mem hx, indicator_of_mem hx]; push_cast; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]; push_cast; ring
    rw [e, integral_sub ((hcm χ).indicator hSm) ((hcm χ).const_mul _), integral_indicator hSm,
      integral_const_mul, ← setIntegral_known hSS]
    rcases hc χ hχ with ⟨v, hv, c, hvc⟩ | ⟨h2, h3⟩
    · have e2 : (fun x => cis (h x χ)) =ᵐ[P] fun x => cis c * cis (F.iso.L v x) := by
        filter_upwards [hvc] with x hx
        rw [hx, ← cis_add]; congr 1; ring
      rw [integral_congr_ae (ae_restrict_of_ae e2), integral_congr_ae e2, integral_const_mul,
        integral_const_mul, seed_decor F hK hS hv, F.iso.char hv, hSp, Complex.real_smul]
      ring
    · rw [h2, h3, mul_zero, sub_zero]
  have h2 := F.det u hui h1
  have h2' : P[u | observed h] = u := condExp_of_stronglyMeasurable F.meas.comap_le hum hui
  rw [h2'] at h2
  -- the indicator is constant
  by_cases hp1 : p = 1
  · right
    refine (measure_mono_null (t := {x | ¬ (u x = 0 ∧ (x ∈ S ↔ x ∈ S'))}) (fun x hx hx' => ?_)
      (ae_iff.1 (h2.and hSS)))
    have h3 : S'.indicator (fun _ => (1 : ℝ)) x - p = 0 := hx'.1
    rw [indicator_of_notMem (fun hx2 => hx (hx'.2.2 hx2)), hp1] at h3
    norm_num at h3
  · left
    refine (measure_mono_null (t := {x | ¬ (u x = 0 ∧ (x ∈ S ↔ x ∈ S'))}) (fun x hx hx' => ?_)
      (ae_iff.1 (h2.and hSS)))
    have h3 : S'.indicator (fun _ => (1 : ℝ)) x - p = 0 := hx'.1
    rw [indicator_of_mem (hx'.2.1 hx)] at h3
    exact hp1 (by linarith)

/-- The proper case. -/
theorem seed_proper {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U} (hU : Greenian U)
    (hm : Harmonic (points U) m) (hh : GFF P h m) {K : Set ℂ} (hK : K.Finite) {S : Set Ω}
    (hS : ∀ n, Known P (sees (Background.proper U m) h (seedWin U K n)) S) :
    P S = 0 ∨ P Sᶜ = 0 :=
  seed_core (fdProper hU hm hh) hK hS fun χ _ =>
    Or.inl ⟨_, rv_mem _ _, _, isoProper_affine hU hm hh χ⟩

/-! ### The plane -/

section
variable {h : Ω → PlaneField}

/-- Completeness of the characters of tests supported in `O`. -/
theorem plane_complete_re (hr : 0 < r) (hh : Measurable h) {O : Window}
    (hne : (points O).Nonempty) {u : Ω → ℝ} (hu : Integrable u P)
    (h0 : ∀ φ : TestC, resonant r φ → tsupport (φ : ℂ → ℝ) ⊆ points O →
      ∫ x, (u x : ℂ) * cis (h x φ) ∂P = 0) {S : Set Ω}
    (hS : MeasurableSet[sees (Background.plane r) h O] S) : ∫ x in S, u x ∂P = 0 := by
  have : Fact (points O).Nonempty := ⟨hne⟩
  let X : Ω → ModField O r := fun x => reduceField r (restrictField O (h x))
  have hX : Measurable X := (measurable_reduce r).comp
    ((N2_3R.measurable_restrictField le_top).comp hh)
  have h1 := condExp_zero_of_char hX (fun (φ : {φ : Test O // resonant r φ}) g => g.character φ.1)
    (fun φ => measurable_character hr φ.2) (fun φ g => (N22_1Fin.norm_character _ _).le)
    (fun μ ν _ _ he => finite_law hr fun φ hφ => he ⟨φ, hφ⟩) hu fun φ => by
      have hs : tsupport (extC O φ.1 : ℂ → ℝ) ⊆ points O := by
        rw [coe_extC]; exact φ.1.tsupport_subset
      have hφ : resonant r (extC O φ.1) := by
        obtain ⟨k, hk⟩ := φ.2
        refine ⟨k, ?_⟩
        rw [← hk]; congr 1
        show ∫ z, extC O φ.1 z = ∫ z, φ.1 z
        rw [coe_extC]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h0 _ hφ hs)
      refine congrArg ((u x : ℂ) * ·) ((character_reduce hr φ.2 _).trans (congrArg cis ?_))
      rw [← fld_apply_cut (le_top : O ≤ ⊤) (h x) (extC O φ.1) hs]
      congr 1
      ext z
      show φ.1 z = extC O φ.1 z
      rw [coe_extC]
  have hle : sees (Background.plane r) h O ≤ observed X := by
    refine measurable_iff_comap_le.1 ?_
    exact (measurable_rep hr).comp (comap_measurable X)
  have h2 := setIntegral_condExp hX.comap_le hu (hle _ hS)
  rw [← h2]
  exact (integral_congr_ae (ae_restrict_of_ae h1)).trans (by simp)

theorem plane_complete (hr : 0 < r) (hh : Measurable h) {O : Window}
    (hne : (points O).Nonempty) {g : Ω → ℂ} (hg : Integrable g P)
    (h0 : ∀ φ : TestC, resonant r φ → tsupport (φ : ℂ → ℝ) ⊆ points O →
      ∫ x, g x * cis (h x φ) ∂P = 0) {S : Set Ω}
    (hS : MeasurableSet[sees (Background.plane r) h O] S) : ∫ x in S, g x ∂P = 0 := by
  have hcm : ∀ φ : TestC, Measurable fun x => cis (h x φ) := fun φ =>
    measurable_cis.comp ((InteractingSLE.Sobolev.measurable_distOn_apply φ).comp hh)
  -- the real part
  have key : ∀ g : Ω → ℂ, Integrable g P → (∀ φ : TestC, resonant r φ →
      tsupport (φ : ℂ → ℝ) ⊆ points O → ∫ x, g x * cis (h x φ) ∂P = 0) →
      ∫ x in S, (g x).re ∂P = 0 := fun g hg h0 => by
    refine plane_complete_re hr hh hne hg.re (fun φ hφ hs => ?_) hS
    have h1 := h0 φ hφ hs
    have h2 := h0 (-φ) (N22_1Fin.resonant_neg hφ) (by
      have e : ((-φ : TestC) : ℂ → ℝ) = -(φ : ℂ → ℝ) := rfl
      rw [e]; exact (tsupport_neg _).subset.trans hs)
    have h3 : ∫ x, (starRingEnd ℂ) (g x) * cis (h x φ) ∂P = 0 := by
      have h4 := congrArg (starRingEnd ℂ) h2
      rw [map_zero, ← integral_conj] at h4
      rw [← h4]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show _ = (starRingEnd ℂ) (g x * cis (h x (-φ)))
      rw [map_mul, ← N22_1Fin.cis_neg', map_neg, neg_neg]
    have i1 : Integrable (fun x => g x * cis (h x φ)) P :=
      hg.mul_bdd (hcm φ).aestronglyMeasurable (ae_of_all _ fun x => (norm_cis _).le)
    have i2 : Integrable (fun x => (starRingEnd ℂ) (g x) * cis (h x φ)) P :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hg).mul_bdd (hcm φ).aestronglyMeasurable
        (ae_of_all _ fun x => (norm_cis _).le)
    have e : (fun x => (((g x).re : ℝ) : ℂ) * cis (h x φ)) = fun x =>
        (2 : ℂ)⁻¹ * (g x * cis (h x φ) + (starRingEnd ℂ) (g x) * cis (h x φ)) := funext fun x => by
      rw [← add_mul, Complex.add_conj]; push_cast; ring
    show ∫ x, (((g x).re : ℝ) : ℂ) * cis (h x φ) ∂P = 0
    rw [e, integral_const_mul, integral_add i1 i2, h1, h3, add_zero, mul_zero]
  have h1 := key g hg h0
  have h2 := key (fun x => -Complex.I * g x) (hg.const_mul _) fun φ hφ hs => by
    have := h0 φ hφ hs
    simp only [mul_assoc]
    rw [integral_const_mul, this, mul_zero]
  have h3 : ∫ x in S, (g x).im ∂P = 0 := by
    rw [← h2]; exact integral_congr_ae (ae_of_all _ fun x => by simp)
  have h4 := integral_re_add_im (𝕜 := ℂ) hg.integrableOn (μ := P.restrict S) (f := g)
  rw [← h4]
  have h5 : ∫ x in S, RCLike.re (g x) ∂P = 0 := h1
  have h6 : ∫ x in S, RCLike.im (g x) ∂P = 0 := h3
  rw [h5, h6]; simp

end

end IGBlueprint.Lib.N25_1Fin
