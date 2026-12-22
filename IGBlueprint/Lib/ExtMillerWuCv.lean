import IGBlueprint.Lib.ExtMillerWuBi
import IGBlueprint.Lib.ExtMillerWuLt
import IGBlueprint.Lib.ExtMillerWuEv

/-!
# Miller–Wu, intersection dimension: the covering families in the chart of a pocket
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.Sec5.Aux61TwoS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- A family of intervals of finite weight such that a subset hit by a family of small weight has a small image. -/
def Cvr (F : ℂ → ℂ) (α a : ℝ) (J : Set ℝ) : Prop :=
  ∃ (M : ℕ) (l r : GI M → ℝ) (d : GI M → ℝ≥0∞), (∀ p, l p < r p) ∧ ∑' p, d p * ENNReal.ofReal ((r p - l p) ^ α) ≠ ∞ ∧
    ∀ A ⊆ J, ∀ δ > 0, ∑' p, {p | r p - l p ≤ δ ∧ (A ∩ Icc (l p) (r p)).Nonempty}.indicator d p ≠ ∞ →
      dimH ((fun s : ℝ => F s) '' A) ≤ ENNReal.ofReal a

theorem dimH_image_hol {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f QuantumZipper.H) {A : Set ℂ} (hA : A ⊆ QuantumZipper.H) :
    dimH (f '' A) ≤ dimH A := by
  refine dimH_image_le_of_locally_lipschitzOn fun z hz => ?_
  have h1 : ContDiffAt ℂ 1 f z :=
    ((hf.analyticOnNhd QuantumZipper.isOpen_H) z (hA hz)).contDiffAt
  obtain ⟨C, t, ht, hC⟩ := h1.exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {F : ℂ → ℂ} {D : Set ℂ}

/-- The boundary values after `q` of the inverse map. -/
theorem Smp.comp_facts (S : Smp W η) {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) {x t₀ : ℝ} (hF : Fb W (q + u) x = η t₀)
    (hH : η t₀ ∈ QuantumZipper.H) (ht : q < t₀) :
    ContinuousOn (Fb (shiftDrive W q) u) Hbar ∧ (∀ x' : ℝ, Fb W (q + u) x' = Fb W q (Fb (shiftDrive W q) u x')) ∧
      0 < (Fb (shiftDrive W q) u x).im := by
  have hc := QuantumZipper.RS.continuous_shiftDrive S.c q
  have h0 := QuantumZipper.RS.shiftDrive_zero W q
  have h1 := fun x' : ℝ => CfNoReturn.extendFrom_add_eq S.tr S.c S.z hq hu (of_mem_Hbar x')
  refine ⟨((S.tp_tr hq).hasBdryLimits hc h0 hu).continuousOn, fun x' => (h1 x').1, ?_⟩
  have h2 : (0:ℝ) ≤ (Fb (shiftDrive W q) u x).im := (h1 x).2
  refine lt_of_le_of_ne h2 fun h3 => ?_
  have h4 : Fb (shiftDrive W q) u x = (((Fb (shiftDrive W q) u x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h3])
  have h5 : Fb W q (((Fb (shiftDrive W q) u x).re : ℝ) : ℂ) = η t₀ := by rw [← h4, ← hF]; exact (h1 x).1.symm
  rcases Theorem14.WalkNorm.extendFrom_real_cases S.tr S.c S.z hq (Fb (shiftDrive W q) u x).re with h6 | ⟨s, hs, h6⟩
  · have h7 : (Fb W q (((Fb (shiftDrive W q) u x).re : ℝ) : ℂ)).im = 0 := h6
    rw [h5] at h7
    exact (show 0 < (η t₀).im from hH).ne' h7
  · have h7 : η s = η t₀ := h6.trans h5
    have := S.inj hs.1 (show (0:ℝ) ≤ t₀ by linarith) h7
    linarith [hs.2]

/-- **Covering families near a point of the arc.** -/
theorem Pk.cover (K : Pk η F D) (S : Smp W η) {w : ℝ≥0 → ℝ} (hw : Continuous w) (hWw : ∀ t : ℝ≥0, W t = w t) {α a : ℝ}
    (hα : 0 ≤ α) (ha : 0 < a) {y : ℝ} (hy : F y ∈ QuantumZipper.H)
    (hsum : ∀ t₀ : ℝ, 0 < t₀ → η t₀ ∈ QuantumZipper.H → ∃ ε > 0, ∀ q u : ℚ, 0 ≤ q → 0 < u → t₀ - ε < q → (q : ℝ) < t₀ → t₀ < q + u →
      (q : ℝ) + u < t₀ + ε → ∀ M : ℕ, 0 < M → ∑' p : GI M, ENNReal.ofReal (gw M a (qt u) (drA w (qt q)) p.1 p.2) *
        ENNReal.ofReal ((gR M p - gL M p) ^ α) ≠ ∞) : ∃ J ∈ 𝓝 y, Cvr F α a J := by
  obtain ⟨t₀, ht₀, he⟩ := K.on_trace S.closed hy
  have hpos : 0 < t₀ := lt_of_le_of_ne ht₀ fun h => by
    rw [← he, ← h, S.tr.1] at hy
    exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hy)
  obtain ⟨ε, hε, hS⟩ := hsum t₀ hpos (he ▸ hy)
  obtain ⟨t₁, ht₁, hH₁, hcl₁⟩ := K.exists_later S hy ht₀ he
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (t₀ - ε) 0 < t₀ from max_lt (by linarith) hpos)
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show t₀ - q < min t₁ (t₀ + ε) - q by
    have := lt_min ht₁ (by linarith : t₀ < t₀ + ε); linarith)
  have hq0 : (0:ℝ) ≤ q := ((le_max_right _ _).trans_lt hq1).le
  have hu0 : (0:ℝ) < u := by linarith
  have k1 := min_le_left t₁ (t₀ + ε)
  have k2 := min_le_right t₁ (t₀ + ε)
  have k3 := le_max_left (t₀ - ε) 0
  have hsumM := hS q u (by exact_mod_cast hq0) (by exact_mod_cast hu0) (by linarith) hq2 (by linarith) (by linarith)
  set τ : ℝ := q + u with hτd
  have hτ : 0 ≤ τ := by linarith
  have hfree := K.free S hτ (t := t₁) (by linarith) hH₁ hcl₁
  obtain ⟨x, hx0, hFx, δ, hδ, hD, him⟩ := K.up_point S hτ hy ht₀ he (by linarith) hfree
  obtain ⟨G, hG, hFG⟩ := K.chart S hτ hδ hD him
  obtain ⟨g, c, C, hc, hC, hg, hgG⟩ := exists_bil_of_reflect hG
  obtain ⟨hφc, hφe, hφx⟩ := S.comp_facts hq0 hu0.le (hFx.trans he.symm) (he ▸ hy) hq2
  set φ := Fb (shiftDrive W q) u with hφ
  have hqt : (qt q : ℝ) = q := Real.coe_toNNReal _ hq0
  have hut : (qt u : ℝ) = u := Real.coe_toNNReal _ hu0.le
  have hdr : EqOn (shiftDrive W q) (drA w (qt q)) (Icc 0 (u : ℝ)) := fun t ht => by
    have e1 : W ((q : ℝ) + t) = w (qt q + t.toNNReal) := by
      rw [← hWw]; congr 1; push_cast; rw [hqt, Real.coe_toNNReal _ ht.1]
    have e2 : W (q : ℝ) = w (qt q) := by rw [← hWw, hqt]
    show W (q + t) - W q = w (qt q + t.toNNReal) - w (qt q)
    rw [e1, e2]
  have hmaps : ∀ z ∈ QuantumZipper.H, fwdMapInv (shiftDrive W q) u z = fwdMapInv (drA w (qt q)) (qt u) z := fun z hz => by
    rw [hut]
    exact ExtBeffara.fwdMapInv_congr (QuantumZipper.RS.continuous_shiftDrive S.c q) (QuantumZipper.RS.shiftDrive_zero W q)
      (drA_cont hw _) (drA_zero _ _) hu0.le hdr hz
  have hlim : ∀ x' : ℝ, Tendsto (fwdMapInv (drA w (qt q)) (qt u)) (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝 (φ x')) := fun x' => by
    have h1 := (S.tp_tr hq0).hasBdryLimits (QuantumZipper.RS.continuous_shiftDrive S.c q) (QuantumZipper.RS.shiftDrive_zero W q)
      hu0.le x' (of_mem_Hbar x')
    exact (tendsto_extendFrom h1).congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => hmaps z hz)
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, |x| < M ∧ 1 / (M : ℝ) < (φ x).im := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max |x| (1 / (φ x).im))
    have h1 : 1 / (φ x).im < M := (le_max_right _ _).trans_lt hM
    refine ⟨M, (le_max_left _ _).trans_lt hM, ?_⟩
    have h2 : (0:ℝ) < M := (by positivity : (0:ℝ) < 1 / (φ x).im).trans h1
    rw [div_lt_iff₀ h2]; rw [div_lt_iff₀ hφx] at h1; linarith
  have hM0 : 0 < M := by
    have : (0:ℝ) < M := (abs_nonneg x).trans_lt hM1
    exact_mod_cast this
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ > 0, ∀ x' ∈ ball x ρ, x' ∈ Icc (x - δ / 2) (x + δ / 2) ∧ |x'| < M ∧ 1 / (M : ℝ) < (φ x').im := by
    have c1 : ContinuousAt (fun s : ℝ => (φ s).im) x := Complex.continuous_im.continuousAt.comp
      ((hφc x (of_mem_Hbar x)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨Complex.continuous_ofReal.continuousAt, Eventually.of_forall fun s => of_mem_Hbar s⟩))
    have h1 := (Icc_mem_nhds (by linarith : x - δ / 2 < x) (by linarith : x < x + δ / 2))
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (inter_mem
      (continuous_abs.continuousAt.eventually_lt_const hM1) (c1.eventually_const_lt hM2)))
    exact ⟨ρ, hρ, fun x' h => hb h⟩
  have hgx : g x = y := by
    have h1 := hgG x ⟨by linarith, by linarith⟩
    have h2 := (hFG x h1.1).trans hFx
    have h3 : (G x) = (y : ℂ) := K.inj (by rw [h1.2]; exact of_mem_Hbar _) (of_mem_Hbar y) h2
    rw [h1.2] at h3
    exact_mod_cast h3
  have hgs := hg.strictMono hc
  have hinc : ∀ p : GI M, g (gR M p) - g (gL M p) ≤ C * (gR M p - gL M p) := fun p =>
    (hg _ _ (by have := gRL_sub p; have : (0:ℝ) < (1 / 2) ^ p.1 := by positivity
                linarith)).2
  have hlt : ∀ p : GI M, gL M p < gR M p := fun p => by
    have := gRL_sub p; have : (0:ℝ) < (1 / 2) ^ p.1 := by positivity
    linarith
  refine ⟨g '' ball x ρ, ?_, M, fun p => g (gL M p), fun p => g (gR M p),
    fun p => ENNReal.ofReal (gw M a (qt u) (drA w (qt q)) p.1 p.2), fun p => hgs (hlt p), ?_, fun A hA δ' hδ' hfin => ?_⟩
  · have h1 : IsOpenMap g := (hgs.orderIsoOfSurjective g (hg.surjective hc)).toHomeomorph.isOpenMap
    rw [← hgx]; exact h1.image_mem_nhds (ball_mem_nhds x hρ)
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C ^ α)) (hsumM M hM0)) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC.le α)]
    simp only
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [← Real.mul_rpow hC.le (sub_nonneg.2 (hlt p).le)]
    exact Real.rpow_le_rpow (sub_nonneg.2 (hgs (hlt p)).le) (hinc p) hα
  · set A' := {x' | x' ∈ ball x ρ ∧ g x' ∈ A} with hA'
    have himg : (fun s : ℝ => F s) '' A = Fb W q '' ((fun s : ℝ => φ s) '' A') := by
      have e : A = g '' A' := by
        ext s; constructor
        · intro hs
          obtain ⟨x', h1, h2⟩ := hA hs
          exact ⟨x', ⟨h1, h2 ▸ hs⟩, h2⟩
        · rintro ⟨x', h1, rfl⟩; exact h1.2
      rw [e, image_image, image_image]
      refine image_congr fun x' h1 => ?_
      have h2 := hgG x' (hρb x' h1.1).1
      rw [← h2.2, hFG x' h2.1, hφe]
    have hAH : (fun s : ℝ => φ s) '' A' ⊆ QuantumZipper.H := by
      rintro _ ⟨x', h1, rfl⟩
      have h2 := (hρb x' h1.1).2.2
      exact (by positivity : (0:ℝ) ≤ 1 / (M:ℝ)).trans_lt h2
    have hdq : DifferentiableOn ℂ (Fb W q) QuantumZipper.H :=
      (QuantumZipper.RS.differentiableOn_fwdMapInv S.c S.z hq0).congr fun z hz => Fb_H S.c S.z hq0 hz
    rw [himg]
    refine (dimH_image_hol hdq hAH).trans (cov_dim (δ := δ' / C) (drA_cont hw _) (drA_zero _ _) (qt u).coe_nonneg ha
      (by positivity) (fun x' h1 => ⟨(hρb x' h1.1).2.1, (hρb x' h1.1).2.2, hlim x'⟩) ?_)
    refine ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun p => ?_)
    refine indicator_le_indicator_of_subset ?_ (fun _ => zero_le) p
    rintro p ⟨h1, x', h2, h3⟩
    refine ⟨(hinc p).trans ?_, g x', h2.2, hgs.monotone h3.1, hgs.monotone h3.2⟩
    rw [le_div_iff₀ hC] at h1; linarith

end IGBlueprint.Lib.ExtMillerWu
