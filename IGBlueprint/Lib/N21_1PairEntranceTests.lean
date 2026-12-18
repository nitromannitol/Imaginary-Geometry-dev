import IGBlueprint.Lib.N21_1PairMarkedCompactness
import IGBlueprint.Lib.N21_1PairCornerUnique

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open LP.LP4HB IGBlueprint.Lib.StrongW

/-- Geometrically spaced positive-width initial states for an arbitrary
finite marked corner. Only the two singular gaps are displaced. -/
def entranceStart {ι : Type*} [Fintype ι] (z : ℝ × (ι → ℝ)) (n : ℕ) : MarkedPairState ι :=
  ((1/2:ℝ)^n,((1/2:ℝ)^n,z))

/-- The weighted mesh estimate gives summable consecutive differences
of every bounded-width Lipschitz test of the entrance approximations. -/
theorem entrance_test_cauchy {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {ψ : MarkedPairState ι → ℝ} {Lip : ℝ≥0} (hψ : LipschitzWith Lip ψ)
    {Mb A : ℝ} (hMb : 0 ≤ Mb) (hA : 1 ≤ A)
    (hψb : ∀ v, |ψ v| ≤ Mb) (hψsupp : ∀ v : MarkedPairState ι, A < v.1+v.2.1 → ψ v=0)
    {z : ℝ × (ι → ℝ)} (U : ∀ n : ℕ, IterPaths F (fun _ => entranceStart z n))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    {T t : ℝ≥0} (ht : t ≤ T)
    (hU : ∀ n, ∀ᵐ ω ∂P, MarkedPairPath q μ l r R dr (B · ω) ((U n).1 · ω) T) :
    ∀ᵐ ω ∂P, CauchySeq (fun n => ψ ((U n).1 t ω)) := by
  obtain ⟨w⟩ := exists_wts hr hl
  obtain ⟨K,hK,hgen⟩ := w.exists_genBound hr hl (markedK_nonneg q μ l r dr)
  obtain ⟨C,hC,hcompare⟩ := marked_subdivision_expectation (Ω := Ω) (P := P)
    hq hl hr w dr hR hRb hRp hK hgen hψ hMb hA hψb hψsupp
  let s (n : ℕ) : ℝ := (1/2:ℝ)^n
  let A₀ := max 1 ‖z‖
  have hs (n : ℕ) : 0 < s n := pow_pos (by norm_num) _
  have hs₁ (n : ℕ) : s n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnext (n : ℕ) : s (n+1)=s n/2 := by simp only [s,pow_succ]; ring
  have hnorm (n : ℕ) : ‖entranceStart z n‖ ≤ A₀ := by
    change max ‖s n‖ (max ‖s n‖ ‖z‖) ≤ A₀
    simp only [Real.norm_eq_abs,max_le_iff,abs_of_nonneg (hs n).le]
    exact ⟨(hs₁ n).trans (le_max_left _ _),(hs₁ n).trans (le_max_left _ _),le_max_right _ _⟩
  have hweight : 0 < 1-w.α := sub_pos.2 w.hα1
  have hC' : 0 ≤ C*Real.exp (K*T)/(1-w.α) := by positivity
  have hest (n : ℕ) :
      (∫ ω, |ψ ((U n).1 t ω)-ψ ((U (n+1)).1 t ω)| ∂P) ≤
        (C*Real.exp (K*T)/(1-w.α)) * ((1/2:ℝ)^(1-w.α))^n := by
    have hbound := hcompare (F := F) (m := s (n+1)) (A₀ := A₀) (hs (n+1))
      ((norm_nonneg z).trans (le_max_right _ _))
      (z₀ := fun _ => entranceStart z n) (z₁ := fun _ => entranceStart z (n+1))
      measurable_const measurable_const
      (fun _ => ⟨(hs n).le,(hs n).le⟩) (fun _ => ⟨(hs (n+1)).le,(hs (n+1)).le⟩)
      (fun _ => by change s (n+1) ≤ s n+s n; rw [hnext]; linarith [(hs n).le])
      (fun _ => by change s (n+1) ≤ s (n+1)+s (n+1); linarith [(hs (n+1)).le])
      (fun _ => hnorm n) (fun _ => hnorm (n+1)) hnull hB hBc hB₀
      (scaled_filteredBrownian_martingale hB (Real.sqrt q)) (T := T)
      (ξ := fun _ => t) (isStoppingTime_const F t) (fun _ => ht) (U n) (U (n+1)) (hU n) (hU (n+1))
    have hdiff : ‖entranceStart z n-entranceStart z (n+1)‖=s n/2 := by
      simp only [entranceStart,Prod.norm_def,Prod.sub_def,Real.norm_eq_abs,
        show (1/2:ℝ)^n=s n from rfl,show (1/2:ℝ)^(n+1)=s (n+1) from rfl,sub_self,norm_zero,max_self]
      rw [hnext,abs_of_nonneg (show 0 ≤ s n-s n/2 by linarith [(hs n).le])]
      rw [show s n-s n/2=s n/2 by ring]
      simp [max_eq_left (show 0 ≤ s n/2 by linarith [(hs n).le])]
    have hwidth : max (s n+s n) (s (n+1)+s (n+1))/2=s n := by
      rw [hnext,max_eq_left (by linarith [(hs n).le])]
      ring
    have hcost :
        ‖entranceStart z n-entranceStart z (n+1)‖*
          ((max (s n+s n) (s (n+1)+s (n+1))/2)^(-w.α)*(2/(1-w.α))) =
        (1-w.α)⁻¹ * ((1/2:ℝ)^(1-w.α))^n := by
      rw [hdiff,hwidth]
      have he : s n*(s n)^(-w.α)=(s n)^(1-w.α) := by
        calc
          _ = (s n)^(1:ℝ)*(s n)^(-w.α) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (hs n)]; ring_nf
      rw [show s n/2*((s n)^(-w.α)*(2/(1-w.α))) =
          (1-w.α)⁻¹*(s n*(s n)^(-w.α)) by ring,he]
      dsimp [s]
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    change _ ≤ C*Real.exp (K*T)*∫ _ : Ω, ‖entranceStart z n-entranceStart z (n+1)‖*
      ((max (s n+s n) (s (n+1)+s (n+1))/2)^(-w.α)*(2/(1-w.α))) ∂P at hbound
    rw [integral_const,probReal_univ,one_smul,hcost] at hbound
    refine hbound.trans_eq ?_
    ring
  have hIntegrable (n : ℕ) : Integrable (fun ω => ψ ((U n).1 t ω)-ψ ((U (n+1)).1 t ω)) P := by
    apply (integrable_const (2*Mb)).mono'
    · exact (((hψ.continuous.measurable.comp ((U n).2.1 t)).mono (F.le t) le_rfl).sub
        ((hψ.continuous.measurable.comp ((U (n+1)).2.1 t)).mono (F.le t) le_rfl)).aestronglyMeasurable
    · exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hψb ((U n).1 t ω),hψb ((U (n+1)).1 t ω)])
  apply ae_cauchy_of_summable_integral_dist hIntegrable
  refine Summable.of_nonneg_of_le
    (f := fun n => (C*Real.exp (K*T)/(1-w.α))*((1/2:ℝ)^(1-w.α))^n)
    (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) ?_
  · simpa only [Real.norm_eq_abs] using hest n
  · exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) (Real.rpow_lt_one (by norm_num) (by norm_num) hweight)).mul_left _

end IGBlueprint.Lib.N21_1Pair
