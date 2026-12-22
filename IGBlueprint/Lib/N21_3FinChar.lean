import IGBlueprint.Lib.N21_3FinMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: characters of tests off the origin against products of phases -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

variable {p : Seed}

theorem center_phv (hp : p.good) {e : PlaneRay} (he : e.admissible) (t : ℝ) :
    centerValue e p t = dco p * phv p t e + (p.b * t + p.C - π * p.σ) := by
  have hg := goodRay_of_admissible he
  have h2 : p.ρ + 2 ≠ 0 := by have := hp.2; linarith
  have hu : uco p = p.ρ / (p.ρ + 2) * dco p := by
    have := Real.sqrt_pos.2 hp.1
    unfold uco dco; field_simp
  rw [centerValue_eq, hu]
  unfold phv
  rw [rU_eq hg, rX_eq hg]
  ring

theorem Sh.congr {β : Type*} [MeasurableSpace β] {J J' : Measure (PlanePair p)}
    {F F' : PlaneRay → β} (h : Sh J J' F) (h1 : ∀ᵐ x ∂J, F' x.1 = F x.1)
    (h2 : ∀ᵐ x ∂J', F' x.1 = F x.1) : Sh J J' F' := by
  obtain ⟨G, mG, a, b⟩ := h
  exact ⟨G, mG, by filter_upwards [a, h1] with x c d; rw [d, c],
    by filter_upwards [b, h2] with x c d; rw [d, c]⟩

/-- Tests off a disk are stable under linear combinations. -/
theorem OffZero.lin {ρ : ℝ} {φ ψ : PlaneTest} (hφ : OffZero ρ φ) (hψ : OffZero ρ ψ) (a b : ℝ) :
    OffZero ρ ⇑(a • φ + b • ψ) := fun z hz => by
  by_contra hc
  have h3 : z ∉ tsupport (φ : ℂ → ℝ) := fun h => hc (hφ z h)
  have h4 : z ∉ tsupport (ψ : ℂ → ℝ) := fun h => hc (hψ z h)
  rw [notMem_tsupport_iff_eventuallyEq] at h3 h4
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
  filter_upwards [h3, h4] with w h5 h6
  show a * φ w + b * ψ w = 0
  rw [h5, h6]; simp

section Cond

variable (hp : p.good) {K : Measure (PlanePair p)} (hK : PlanePrescription p K)
include hp hK

/-- Integrate the conditional character against a bounded function of the past. -/
theorem int_char {f : PlaneTest} (hf : resonant p.r f) {T : ℝ} {Z : PlanePair p → ℂ}
    (hZ : AEStronglyMeasurable[recFilt K p.ρ T] Z K) (hB : ∀ x, ‖Z x‖ = 1)
    {c : PlanePair p → ℂ} (hc : K[fun x : PlanePair p => x.2.character f | recFilt K p.ρ T] =ᵐ[K] c) :
    ∫ x, Z x * x.2.character f ∂K = ∫ x, Z x * c x ∂K := by
  have : IsProbabilityMeasure K := hK.1
  have hle := (recFilt K p.ρ).le T
  have hχm : Measurable fun x : PlanePair p => x.2.character f :=
    (N21_2.measurable_character (r_pos hp) hf).comp measurable_snd
  have hχ : Integrable (fun x : PlanePair p => x.2.character f) K :=
    Integrable.of_bound hχm.aestronglyMeasurable 1 (.of_forall fun x => (norm_cis _).le)
  have hi : Integrable (fun x : PlanePair p => Z x * x.2.character f) K :=
    hχ.bdd_mul (hZ.mono hle) (.of_forall fun x => (hB x).le)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := recFilt K p.ρ T) (.mul ℝ ℂ) hZ hi hχ
  rw [← integral_condExp hle]
  refine integral_congr_ae ?_
  filter_upwards [hpull, hc] with x h1 h2
  refine h1.trans ?_
  show Z x * _ = _
  rw [h2]

end Cond

section Two

variable (hp : p.good) {J J' : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  (hJ' : PlanePrescription p J') (hc : ∀ᵐ x ∂J', kapR x.1 = x.1)
include hp hJ hJ' hc

/-- **Characters of tests off the origin pair equally with products of phases.** -/
theorem char_adm {f : PlaneTest} (hf : resonant p.r f) {ρ : ℝ} (hρ : 0 < ρ) (hfρ : OffZero ρ f)
    {T : ℝ} {Z : PlaneRay → ℂ} (hZ : Adm p T Z) :
    ∫ x : PlanePair p, Z x.1 * x.2.character f ∂J = ∫ x : PlanePair p, Z x.1 * x.2.character f ∂J' := by
  obtain ⟨ψ, hψ⟩ := exists_center p T
  set ρ' := min ρ (160 * Real.exp T) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (by positivity)
  have hψρ : OffZero ρ' ψ := fun z hz => (min_le_right _ _).trans_lt (hψ.off z hz)
  have hfρ' : OffZero ρ' f := fun z hz => (min_le_left _ _).trans_lt (hfρ z hz)
  set ω := mass f with hω
  set φ : PlaneTest := (1 : ℝ) • f + (-ω) • ψ with hφ
  have hφ0 : mass φ = 0 := by rw [hφ, mass_lin, hψ.mass_one]; ring
  have hφρ : OffZero ρ' φ := hfρ'.lin hψρ _ _
  have hfe : f = (1 : ℝ) • φ + ω • ψ := by rw [hφ]; module
  obtain ⟨k, hk⟩ := hf
  obtain ⟨m, hm⟩ := exists_jointData hJ hρ'0 hφ0 hφρ hψ hψρ
  obtain ⟨m', hm'⟩ := exists_jointData hJ' hρ'0 hφ0 hφρ hψ hψρ
  obtain ⟨Φ, mΦ, h1, h2⟩ := mean_read hp hJ hJ' hρ'0 hφ0 hφρ hψ hψρ hm hm' hc
  let F : PlaneRay → ℂ := fun e => charGaussian (1 * Φ (kapR e) + ω *
      (dco p * phv p T e + (p.b * T + p.C - π * p.σ)))
    (1 ^ 2 * gq e T φ + 2 * 1 * ω * hq e T φ ψ + ω ^ 2 * gq e T ψ)
  have key : ∀ {K : Measure (PlanePair p)} (_ : PlanePrescription p K)
      {n : ℝ → PlanePair p → ℝ} (_ : JointData p K T ρ' φ ψ n)
      (_ : ∀ᵐ x ∂K, n T x = Φ (kapR x.1)),
      ∫ x : PlanePair p, Z x.1 * x.2.character f ∂K = ∫ x : PlanePair p, Z x.1 * F x.1 ∂K := by
    intro K hK n hn hΦ
    refine int_char hp hK ⟨k, hk⟩ (hZ.aesm hK) (fun x => hZ.norm x.1) (c := fun x => F x.1) ?_
    have h := hn.char T le_rfl 1 ω ⟨k, hk⟩
    rw [← hfe] at h
    refine h.trans ?_
    filter_upwards [hΦ, hK.2.2.1] with x a he
    simp only [F]
    rw [a, center_phv hp he]
  rw [key hJ hm h1, key hJ' hm' h2]
  have hsF : Sh J J' F := by
    have s1 : Sh J J' fun e => Φ (kapR e) :=
      ⟨Φ, mΦ, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩
    have s2 := (s1.prod (Sh.phv hp hJ hJ' T)).prod
      ((Sh.gq hJ hJ' T φ).prod ((Sh.hq hJ hJ' T φ ψ).prod (Sh.gq hJ hJ' T ψ)))
    refine s2.comp (g := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => charGaussian (1 * z.1.1 + ω *
      (dco p * z.1.2 + (p.b * T + p.C - π * p.σ)))
      (1 ^ 2 * z.2.1 + 2 * 1 * ω * z.2.2.1 + ω ^ 2 * z.2.2.2)) ?_
    unfold charGaussian
    fun_prop
  exact ((hZ.sh hp hJ hJ').mul hsF).integral hp hJ hJ'

end Two

end IGBlueprint.Lib.N21_3Fin
