import IGBlueprint.Lib.N11_1FinCapCon

/-! # Node 11.1, `CapDensity`: the density of the gates suffices

If the laws of the observations in the gates differ by a density, then the laws of the pairs of the reading and
the observations differ by the same density (`pair_density`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function Metric
open QuantumZipper.Thm11Asm (covVec)
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

theorem prob_field (P : Partition n) (k : ℝ) : IsProbabilityMeasure (P.d.w.field k) := isProb_field _ _

/-- **The density of the observations is the density of the pairs.** -/
theorem pair_density (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m) {D : Row n → ℝ≥0∞} (hD : Measurable D)
    (hD' : ∀ y, D y ≠ ⊤)
    (hBD : ((C.A true).d.w.field k).map (obs k (C.A true)) =
      (((C.A false).d.w.field k).map (obs k (C.A false))).withDensity D) :
    ((C.A true).d.w.field k).map (fun u => (s.read k true u, obs k (C.A true) u)) =
      (((C.A false).d.w.field k).map fun u => (s.read k false u, obs k (C.A false) u)).withDensity
        fun p => D p.2 := by
  have hv := hC.2.2.2.1
  have P1 := prob_field (C.A true) k
  have P0 := prob_field (C.A false) k
  refine weight_of_split reads_field (reads_row n) (measurable_read h false) (measurable_read h true)
    (measurable_obs (hv false)) (measurable_obs (hv true)) hD hD' hBD fun φ₀ => ?_
  -- the test in the plane and its remainder
  obtain ⟨φ, hφ⟩ := mv_exists QuantumZipper.isOpen_H (ph_diff hC h hS) (ph_inj hC h hS)
    (fun ζ hζ => ph_up hC h hS hζ) (φ := φ₀) φ₀.tsupport_subset
  have hφU : tsupport φ ⊆ Us C s := hφ.to_
  obtain ⟨r, r₁, ψ, kk, hspl⟩ := exists_rem (shape hC h hS false) (shape hC h hS true)
    (cht hC false).sub (cht hC true).sub φ hφU
  choose c hc using fun j => exists_dic' hC (hspl.supp j)
  have hsub : ∀ t, Us C s ⊆ dm (C.A t).d := fun t => (shape hC h hS t).sub
  choose φt hφt using fun t => (cht hC t).exists (hφU.trans (hsub t))
  have hVd : ∀ t, Vs n (rw' (C.A false)) ⊆ dm (C.A t).d := fun t z hz => by
    obtain ⟨i, hi⟩ := Vs_iff.1 hz
    exact gs_dm hC t i hi
  choose ψt hψt using fun t j => (cht hC t).exists ((hspl.supp j).trans (hVd t))
  have hmv : ∀ t j, Mv (nc (C.A t).d) (dm (C.A t).d) (φ - ψ j) (φt t - ψt t j) := fun t j => (hφt t).sub (hψt t j)
  -- the constants
  set κ : Bool → ℕ → ℝ := fun t j => (∫ z, mc s k t z * φ₀ z) -
    ∑ i, ∫ w, mn (chi k) (gp (C.A t) i) ((C.A t).d.w.mean k) (lf (C.A t) i) w * c j i w with hκ
  have hκd : Tendsto (fun j => κ true j - κ false j) atTop (𝓝 0) := by
    refine (rem_func (shape hC h hS false) (cht hC false).sub (dies hC h hS) hφU hspl).congr fun j => ?_
    rw [const_diff hC h hS hφ (hc j), hκ]
    ring
  have hdec : ∀ t j (u : HField), s.read k t u φ₀ - cen (C.A t).d.w k (φt t - ψt t j) u -
      ∑ i, obs k (C.A t) u i (c j i) = κ t j := fun t j u => by
    have e1 := read_mean hC h hS t hφ (hφt t)
    have e2 := (hc j).mean hC (k := k) t (hψt t j)
    rw [read_mv hC h hS t hφ (hφt t), (hc j).obs_eq hC t (hψt t j), cen_sub, cen, cen, hκ]
    simp only
    linarith
  -- the limits of the centered pairings, along one sequence
  obtain ⟨Z₀, hZ₀, l₀⟩ := (cht hC false).lim (w := (C.A false).d.w) (k := k) (hmv false) hspl.vec
  obtain ⟨Z₁, hZ₁, l₁⟩ := (cht hC true).lim (w := (C.A true).d.w) (k := k) (hmv true) hspl.vec'
  obtain ⟨n₀, hn₀, a₀⟩ := l₀.exists_seq_tendsto_ae
  obtain ⟨n₁, hn₁, a₁⟩ := (l₁.comp hn₀.tendsto_atTop).exists_seq_tendsto_ae
  have hns : Tendsto (n₀ ∘ n₁) atTop atTop := hn₀.tendsto_atTop.comp hn₁.tendsto_atTop
  have hsplit : ∀ t {rt : QuantumZipper.K3.GradSpace (dm (C.A t).d)},
      Tendsto (fun j => covVec (dm (C.A t).d) ⇑(φ - ψ j)) atTop (𝓝 rt) →
      (∀ ψ' : HTest, tsupport ψ' ⊆ Vs n (rw' (C.A false)) → inner ℝ rt (covVec (dm (C.A t).d) ψ') = 0) →
      ∀ (a : ℝ) (e : Fin n → Test slab), Tendsto (fun j => ∫ u, Complex.exp (Complex.I *
        ((a * cen (C.A t).d.w k (φt t - ψt t j) u + ∑ i, obs k (C.A t) u i (e i) : ℝ) : ℂ)) ∂(C.A t).d.w.field k)
        atTop (𝓝 (Complex.exp (-(a ^ 2 * ‖rt‖ ^ 2 / 2 : ℝ)) *
          ∫ u, Complex.exp (Complex.I * ((∑ i, obs k (C.A t) u i (e i) : ℝ) : ℂ)) ∂(C.A t).d.w.field k)) := by
    intro t rt hrt hp a e
    obtain ⟨χ, hχ⟩ := exists_dic hC e
    obtain ⟨χ', hχ'⟩ := (cht hC t).exists ((hχ.supp hC).trans (hVd t))
    simp_rw [hχ.obs_eq hC (k := k) t hχ']
    exact (cht hC t).split (hmv t) hrt hχ' (hp χ (hχ.supp hC)) a _
  have hRo : IsOpen (Rr n (Us C s) (rw' (C.A false))) := (shape hC h hS false).open_Rg (by norm_num)
  have hq : ‖r₁‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact hspl.inner_eq hspl hRo ((shape hC h hS false).Rg_sub (by norm_num))
      ((shape hC h hS true).Rg_sub (by norm_num)) (cht hC false).op (cht hC false).sub (cht hC true).op
      (cht hC true).sub
  refine ⟨‖r‖ ^ 2, fun j y => (∑ i, y i (c (n₀ (n₁ j)) i)) + κ false (n₀ (n₁ j)),
    fun j => cen (C.A false).d.w k (φt false - ψt false (n₀ (n₁ j))),
    fun j => cen (C.A true).d.w k (φt true - ψt true (n₀ (n₁ j))), Z₀, Z₁,
    fun j => ((reads_row n).meas _).add_const _, fun j => measurable_cen _, fun j => measurable_cen _, hZ₀, hZ₁,
    ?_, ?_, fun u => ?_, fun u => ?_, fun a e => ?_, fun a e => ?_⟩
  · filter_upwards [a₀] with u hu using hu.comp hn₁.tendsto_atTop
  · exact a₁
  · refine tendsto_const_nhds.congr fun j => ?_
    have := hdec false (n₀ (n₁ j)) u
    show (0 : ℝ) = s.read k false u φ₀ - _ - _
    linarith
  · refine (hκd.comp hns).congr fun j => ?_
    have := hdec true (n₀ (n₁ j)) u
    show κ true (n₀ (n₁ j)) - κ false (n₀ (n₁ j)) = s.read k true u φ₀ - _ - _
    linarith
  · exact (hsplit false hspl.vec hspl.perp a e).comp hns
  · rw [← hq]
    exact (hsplit true hspl.vec' hspl.perp' a e).comp hns

end IGBlueprint.Lib.N11_1FinCap
