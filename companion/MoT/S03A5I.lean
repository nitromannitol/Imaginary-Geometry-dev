import MoT.S03A5H
import MoT.S03A1AH
import MoT.S03A2D
import MoT.S03A2Def
import MoT.S03A5C

/-!
# A5, part I: area and length are kits

`kit_area`, `kit_edge`: the data of the abstract theorems for `areaDens` and `edgeDens`; `lim_area`, `lim_edge`: the limits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S03A2

variable {φ ψ : ℂ → ℝ}

/-! ## The energies -/

theorem logEnergy_eq (φ : ℂ → ℝ) : logEnergy φ = -Lam φ φ 0 := by
  unfold logEnergy Lam S03A1B.lp
  rw [← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [zero_add]
  rw [← integral_const_mul, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

theorem int_conj (F : ℂ → ℝ) : ∫ z, F (star z) = ∫ z, F z :=
  (Complex.conjLIE.measurePreserving).integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding F

theorem lp_conj (ψ : ℂ → ℝ) (x : ℂ) : S03A1B.lp (fun z => ψ (star z)) (star x) = S03A1B.lp ψ x := by
  unfold S03A1B.lp
  rw [← int_conj fun w => Real.log ‖x - w‖ * ψ w]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [← norm_star (star x - w), star_sub, star_star]

theorem Lam_conj (φ ψ : ℂ → ℝ) : Lam (fun z => φ (star z)) (fun z => ψ (star z)) 0 = Lam φ ψ 0 := by
  unfold Lam
  rw [← int_conj fun z => φ z * S03A1B.lp ψ (0 + z)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [zero_add]
  rw [← lp_conj ψ (star z), star_star]

theorem Dns.even (H : Dns φ) : Dns (evenPart φ) := by
  have h2 := H.star
  refine ⟨(H.cont.add h2.cont).div_const 2, fun z => div_nonneg (add_nonneg (H.nonneg _) (H.nonneg _)) two_pos.le, ?_, fun z hz => ?_⟩
  · unfold evenPart
    rw [integral_div, integral_add H.int h2.int, H.mass, h2.mass]; norm_num
  · by_contra hc
    have a1 : φ z = 0 := by by_contra h; exact hc (H.supp z h)
    have a2 : φ (star z) = 0 := by by_contra h; exact hc (h2.supp z h)
    exact hz (by unfold evenPart; rw [a1, a2]; norm_num)

theorem lp_even (H : Dns φ) (x : ℂ) : S03A1B.lp (evenPart φ) x = (S03A1B.lp φ x + S03A1B.lp (fun z => φ (star z)) x) / 2 := by
  unfold S03A1B.lp evenPart
  rw [← integral_add (H.int_log x) (H.star.int_log x), ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only; ring)

theorem energy_even (H : Dns φ) : Es 1 φ = -2 * logEnergy (evenPart φ) := by
  have h2 := H.star
  have c1 := Lam_conj φ φ
  have c2 := Lam_conj φ fun z => φ (star z)
  simp only [star_star] at c2
  have i := fun (a b : ℂ → ℝ) (ha : Dns a) (hb : Dns b) => ha.int_lam hb 0
  have e : Lam (evenPart φ) (evenPart φ) 0 = (Lam φ φ 0 + Lam φ (fun z => φ (star z)) 0 + Lam (fun z => φ (star z)) φ 0 +
      Lam (fun z => φ (star z)) (fun z => φ (star z)) 0) / 4 := by
    unfold Lam
    have k1 := integral_add (i _ _ H H) (i _ _ H h2)
    have k2 := integral_add ((i _ _ H H).add (i _ _ H h2)) (i _ _ h2 H)
    have k3 := integral_add (((i _ _ H H).add (i _ _ H h2)).add (i _ _ h2 H)) (i _ _ h2 h2)
    simp only [Pi.add_apply] at k1 k2 k3
    rw [← k1, ← k2, ← k3, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [lp_even H]
    unfold evenPart; ring
  rw [logEnergy_eq, e, c1, c2]
  unfold Es; ring

/-! ## The profiles -/

theorem dns_bulk : Dns bulkBump := by
  have H := S03A1A.isMoll_bulkBump
  refine ⟨H.smooth.continuous, H.nonneg, H.mass, fun z hz => ?_⟩
  by_contra h
  exact hz (H.supp z (by linarith))

theorem edge_supp {z : ℂ} (hz : edgeBump z ≠ 0) : ‖z - Complex.I / 2‖ ≤ 1 / 4 := by
  by_contra h; exact hz (S10.edgeBump_zero (not_le.1 h).le)

theorem edge_tsupp {z : ℂ} (hz : z ∈ tsupport edgeBump) : ‖z - Complex.I / 2‖ ≤ 1 / 4 :=
  closure_minimal (t := {z : ℂ | ‖z - Complex.I / 2‖ ≤ 1 / 4}) (fun _ hw => edge_supp hw) (isClosed_le (by fun_prop) continuous_const) hz

theorem dns_edge : Dns edgeBump := by
  refine ⟨S10.edgeBump_smooth.continuous, S10.edgeBump_nonneg, S10.edgeBump_integral, fun z hz => ?_⟩
  have h1 := edge_supp hz
  have h2 := norm_add_le (z - Complex.I / 2) (Complex.I / 2)
  have h3 : ‖Complex.I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
  rw [sub_add_cancel, h3] at h2
  linarith

/-! ## Area -/

variable {γ : ℝ} {U : Window} {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)} {J : Set ℝ}

theorem kit_area (hγ : γ ∈ Ioo 0 2) (hg : Cont2 g (points U)) (H : IsGaussField U (bulkKer g) μ) :
    Kit μ (fun h s z => areaDens γ h s z) (points U) volume (fun z => Real.exp (γ ^ 2 * g z z / 2)) (γ ^ 2) 2 := by
  refine ⟨H.1, U.isOpen, sq_nonneg _, two_pos, by nlinarith [hγ.1, hγ.2], ⟨π, Real.pi_pos.le, fun x r hr => ?_⟩, fun K hKU hK => ?_⟩
  · rw [Complex.volume_closedBall, mul_comm π, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hr |>.symm]
    refine le_of_eq (congrArg₂ _ (by simp) ?_)
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  · obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((areaS_fits γ U).2 K hK hKU)
    have fit : ∀ s ≥ s₀, ∀ t ∈ K, Metric.closedBall t (Real.exp (-s)) ⊆ points U := fun s hs t ht => by
      have := hs₀ s hs t ht
      change Metric.closedBall t (Real.exp (-(s + 0))) ⊆ points U at this
      rwa [add_zero] at this
    have hφ : Adm U (id : ℂ → ℂ) K s₀ bulkBump := by
      refine ⟨S03A1A.isMoll_bulkBump.smooth, dns_bulk.comp, fun t ht s hs z hz => fit s hs t ht ?_⟩
      have h1 : ‖z‖ ≤ 1 := closure_minimal (t := {z : ℂ | ‖z‖ ≤ 1}) (fun w hw => by
        by_contra h; exact hw (S03A1A.isMoll_bulkBump.supp w (not_le.1 h).le)) (isClosed_le (by fun_prop) continuous_const) hz
      rw [mem_closedBall_iff_norm, id, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le h1
    have HG : IsGauss U (lk 0 g) μ id := by rw [lk_zero]; exact isGauss_id.2 H
    obtain ⟨Y, m, s₁, C, a1, a2, a3, a4, a5⟩ := loc_log (lam := γ) isometry_id (Or.inl rfl) le_rfl zero_le_one Subset.rfl hg HG
      measurable_id hK (fun t ht => hKU ht) hφ dns_bulk
    refine ⟨Y, m, s₁, C, by simpa using a1, a2, a3, fun s hs t ht h => ?_, a5⟩
    obtain ⟨b1, b2⟩ := a4 s hs
    rw [← b2 t ht h]
    congr 1
    unfold areaDens nd tst Es
    rw [ite_eq_left (fit s b1 t ht), ite_eq_left ht, logEnergy_eq]
    simp only [id]
    congr 2; ring

theorem dens_area_meas (h : Fld U) (t : ℂ) : Measurable fun s => areaDens γ h s t := by
  have := ((areaS γ).meas_D h).comp (measurable_prodMk_right (y := t))
  simpa only [Function.comp_def, areaS_D] using this

theorem dens_area_nonneg (h : Fld U) (s : ℝ) (t : ℂ) : 0 ≤ areaDens γ h s t := by rw [← areaS_D]; exact (areaS γ).D_nonneg h s t

theorem lim_area (hl : ∀ᵐ h ∂μ, AreaGood γ h) : Lim μ (fun h s z => areaDens γ h s z) (points U) volume (qArea γ) := by
  refine ⟨fun h => areaSeq γ h, fun h j B hB hBm => ?_, hl.mono fun h H => H.lim⟩
  unfold areaSeq areaApp
  rw [restrict_withDensity hBm, Measure.restrict_restrict hBm, inter_eq_left.2 hB]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-! ## Length -/

theorem fit_edge (hJ : FlatEdge U J) {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) : ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ∈ K,
    Metric.closedBall ((t : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) ⊆ points U := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((edgeS_fits 1 hJ).2 K hK hKJ)
  refine ⟨s₀, fun s hs t ht => ?_⟩
  have := hs₀ s hs t ht
  change Metric.closedBall (up s t) (Real.exp (-(s + Real.log 3))) ⊆ points U at this
  rwa [exp_log3] at this

theorem kit_edge (hγ : γ ∈ Ioo 0 2) (hJ : FlatEdge U J) (hg : Cont2 g (points U ∪ onLine J)) (H : IsGaussField U (edgeKer g) μ) :
    Kit μ (fun h s x => edgeDens γ h s x) J volume (fun x => Real.exp ((γ / 2) ^ 2 * g x x / 2)) (γ ^ 2 / 2) 1 := by
  refine ⟨H.1, hJ.1, by positivity, one_pos, by nlinarith [hγ.1, hγ.2], ⟨2, two_pos.le, fun x r hr => ?_⟩, fun K hKJ hK => ?_⟩
  · rw [Real.volume_closedBall, Real.rpow_one]
  · obtain ⟨s₀, fit⟩ := fit_edge hJ hK hKJ
    have hφ : Adm U Complex.ofReal K s₀ edgeBump := by
      refine ⟨S10.edgeBump_smooth, dns_edge.comp, fun t ht s hs z hz => fit s hs t ht ?_⟩
      have h1 := edge_tsupp hz
      have e : (t : ℂ) + Real.exp (-s) • z - (t + (Real.exp (-s) / 2 : ℝ) * Complex.I) = Real.exp (-s) • (z - Complex.I / 2) := by
        rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [mem_closedBall_iff_norm, e, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_pos (-s)]
    have HG : IsGauss U (lk 1 g) μ id := by rw [lk_one]; exact isGauss_id.2 H
    obtain ⟨Y, m, s₁, C, a1, a2, a3, a4, a5⟩ := loc_log (lam := γ / 2) (ι := Complex.ofReal) Complex.isometry_ofReal
      (Or.inr fun t => Complex.conj_ofReal t) zero_le_one le_rfl subset_union_left hg HG
      measurable_id hK (fun t ht => Or.inr (mem_image_of_mem _ (hKJ ht))) hφ dns_edge
    rw [show (γ / 2) ^ 2 * (1 + 1) = γ ^ 2 / 2 by ring] at a1
    refine ⟨Y, m, s₁, C, a1, a2, a3, fun s hs t ht h => ?_, a5⟩
    obtain ⟨b1, b2⟩ := a4 s hs
    rw [← b2 t ht h]
    congr 1
    unfold edgeDens nd tst
    rw [ite_eq_left (fit s b1 t ht), ite_eq_left ht, energy_even dns_edge]
    simp only [id]
    congr 2; ring

theorem dens_edge_meas (h : Fld U) (t : ℝ) : Measurable fun s => edgeDens γ h s t := by
  have := ((edgeS γ).meas_D h).comp (measurable_prodMk_right (y := t))
  simpa only [Function.comp_def, edgeS_D] using this

theorem dens_edge_nonneg (h : Fld U) (s : ℝ) (t : ℝ) : 0 ≤ edgeDens γ h s t := by rw [← edgeS_D]; exact (edgeS γ).D_nonneg h s t

theorem lim_edge (hl : ∀ᵐ h ∂μ, EdgeEvent γ J h) : Lim μ (fun h s x => edgeDens γ h s x) J volume (edgeLen γ J) := by
  refine ⟨fun h => edgeSeq γ h, fun h j B hB hBm => ?_, hl.mono fun h H => H.lim⟩
  unfold edgeSeq edgeApp
  rw [restrict_withDensity hBm]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

end MoT.S03A5
