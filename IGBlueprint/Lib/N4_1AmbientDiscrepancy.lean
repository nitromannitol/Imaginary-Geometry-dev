import IGBlueprint.Lib.N4_1AmbientSpatialPull
import IGBlueprint.Lib.N4_1AmbientCoefficientClip

/-! The actual old-minus-image Poisson coefficient, with domain and
capacity cutoffs, has jointly adapted spatial and time observations. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Ito Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

def ambientDiscrepancy (W V D : ℝ≥0 → Ω → ℝ) (s : ℝ≥0 → Ω → ℝ≥0)
    (σ : Ω → ℝ≥0) (J : Set ℂ) (ψ : ℂ → ℂ) (ω : Ω) (z : ℂ) (u : ℝ) : ℝ :=
  if z∈J then
    -ambientProtectedCoeff W (fun _ => ⊤) σ univ z ω u+
    ambientProtectedCoeff V (fun _ => ⊤) (fun ω => s (σ ω) ω) univ (ψ z) ω (s u.toNNReal ω)*D u.toNNReal ω
  else 0

variable {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
  {a s : ℝ≥0 → Ω → ℝ≥0} {W V D : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {J : Set ℂ} {ψ : ℂ → ℂ}

theorem ambient_discrepancy_slab
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hs0 : ∀ ω, s 0 ω=0)
    (hsm : ∀ t, Measurable[F t] (s t)) (hsc : ∀ ω, Continuous (s · ω))
    (hW : ∀ t, Measurable[F t] (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hV : ∀ t, Measurable[samplingFiltration ha ham t] (V t)) (hVc : ∀ ω, Continuous (V · ω))
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hJ : MeasurableSet J) (hψ : Measurable ψ) (t : ℝ≥0) :
    @Measurable (ℝ × (Ω × ℂ)) ℝ ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ)) t)) _
      (fun p => ambientDiscrepancy W V D s σ J ψ p.2.1 p.2.2 (min p.1 (t:ℝ))) := by
  have hWa : AdaptedBefore F (fun _ => ⊤) W := by
    intro u A hA
    have h : MeasurableSet[F u] {ω : Ω | (u:ℝ≥0∞)<⊤} := by
      convert (MeasurableSet.univ : MeasurableSet[F u] (univ:Set Ω)) using 1
      ext ω
      simp
    exact h.inter (hW u hA)
  letI : MeasurableSpace Ω := F t
  have hm := ambient_protected_coeff_spatial_slab (G:=univ) hWa (fun ω _ => (hWc ω).continuousOn)
    MeasurableSet.univ hσ t
  have hn := ambient_spatial_pull_slab ha ham hs hInv hs0 hsm hsc hV hVc hσ t
  have hd : Measurable (fun p : ℝ × Ω => D (min p.1 (t:ℝ)).toNNReal p.2) := by
    refine @N2_2Green.measurable_uncurry_of_rightCont Ω (F t)
      (fun u ω => D (min u (t:ℝ)).toNNReal ω) (fun u => ?_) (fun ω u => ?_)
    · exact (hDm _).mono (F.mono (Real.toNNReal_le_iff_le_coe.2 (min_le_right _ _))) le_rfl
    · exact ((hDc ω).comp (continuous_real_toNNReal.comp (continuous_id.min continuous_const))).continuousWithinAt
  have hswap : Measurable (fun p : ℝ × (Ω × ℂ) => (p.1,p.2.2,p.2.1)) :=
    measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have hswap' : Measurable (fun p : ℝ × (Ω × ℂ) => (p.1,ψ p.2.2,p.2.1)) :=
    measurable_fst.prodMk ((hψ.comp measurable_snd.snd).prodMk measurable_snd.fst)
  have hp := (hm.comp hswap).neg.add ((hn.comp hswap').mul (hd.comp (measurable_fst.prodMk measurable_snd.fst)))
  exact Measurable.ite (hJ.preimage measurable_snd.snd) hp measurable_const

theorem ambient_discrepancy_cut {T : ℝ≥0} (hT : ∀ ω, σ ω≤T)
    (hs : ∀ ω, StrictMono (s · ω)) (ω : Ω) (z : ℂ) (u : ℝ) (hu : (T:ℝ)<u) :
    ambientDiscrepancy W V D s σ J ψ ω z u=0 := by
  have hsu : σ ω≤u.toNNReal := (hT ω).trans (NNReal.le_toNNReal_of_coe_le hu.le)
  have h1 : ¬ ENNReal.ofReal u<(σ ω:ℝ≥0∞) := by
    rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
    exact not_lt_of_ge hsu
  have h2 : ¬ ENNReal.ofReal (s u.toNNReal ω:ℝ)<(s (σ ω) ω:ℝ≥0∞) := by
    rw [ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe]
    exact not_lt_of_ge ((hs ω).monotone hsu)
  simp [ambientDiscrepancy,ambientProtectedCoeff,h1,h2,not_lt_of_ge ((hs ω).monotone hsu)]

end IGBlueprint.Lib.N4_1
