import IGBlueprint.Lib.PrintedR4ACover
import InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import InteractingSLE.Spec.Ito.Loewner
import QuantumZipper.Proofs.Thm18.G4CMeas4Side

/-!
# The state of an ordinary drive at stopping times which exhaust its life

For a path of an integrated `SLE_κ(ρ)` drive, the force points are monotone, so the whole state
has a limit at the lifetime as soon as the force points have one along a sequence. Hence at times
which exhaust the times before the cutting of a target, and at which the target keeps a height,
the state stays away from every compact set of states which are not at the threshold.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric InteractingSLE QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

variable {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {br : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {z : ℂ}

/-- A function which decreases before `T` and has a limit along times tending to `T`. -/
theorem tendsto_of_antitone_seq {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : ∀ a b : ℝ≥0, a ≤ b → b < T → f b ≤ f a) {s : ℕ → ℝ≥0} (hs : ∀ k, s k < T)
    (hsT : Tendsto s atTop (𝓝 T)) {l : ℝ} (hl : Tendsto (fun k => f (s k)) atTop (𝓝 l)) :
    Tendsto f (𝓝[<] T) (𝓝 l) := by
  have hlow : ∀ t < T, l ≤ f t := fun t ht =>
    le_of_tendsto hl ((hsT.eventually_const_le ht).mono fun k hk => hf t (s k) hk (hs k))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := (hl.eventually_lt_const (show l < l + ε by linarith)).exists
  filter_upwards [Ioo_mem_nhdsLT (hs k)] with t ht
  have h1 := hf (s k) t ht.1.le ht.2
  have h2 := hlow t ht.2
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- A force point on the left decreases, and gives the integral of its reciprocal gap. -/
theorem left_facts (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR br ζ) (i : Fin nL) :
    (∀ a b : ℝ≥0, a ≤ b → (b : ℝ≥0∞) < ζ → vL i b ≤ vL i a) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
        (∫ s in (0 : ℝ)..t, ρL i / (w s.toNNReal - vL i s.toNNReal))
          = ρL i * (xL i - vL i t) / 2 := by
  obtain ⟨-, -, -, -, -, -, -, hLw, -, -, hiL, -, -, hLeq, -⟩ := h
  have e : (fun s : ℝ => 2 / (vL i s.toNNReal - w s.toNNReal))
      = fun s : ℝ => (-2) * (w s.toNNReal - vL i s.toNNReal)⁻¹ := by
    funext s
    rw [div_eq_mul_inv, ← neg_sub (w s.toNNReal), inv_neg]
    ring
  have hint : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      IntervalIntegrable (fun s : ℝ => 2 / (vL i s.toNNReal - w s.toNNReal)) volume 0 t := by
    intro t ht
    rw [e]
    exact (hiL t ht i).const_mul _
  refine ⟨fun a b hab hb => ?_, fun t ht => ?_⟩
  · have ha : (a : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hab) hb
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint a ha)
      ((hint a ha).symm.trans (hint b hb))
    have h0 : 0 ≤ ∫ s in (a : ℝ)..b, -(2 / (vL i s.toNNReal - w s.toNNReal)) := by
      refine intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hab) fun s hs => ?_
      have hsb : (s.toNNReal : ℝ≥0∞) < ζ :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hb
      have := hLw _ hsb i
      exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos zero_le_two (by linarith))
    rw [intervalIntegral.integral_neg] at h0
    rw [hLeq a ha i, hLeq b hb i]
    linarith
  · have h1 : (∫ s in (0 : ℝ)..t, ρL i / (w s.toNNReal - vL i s.toNNReal))
        = ρL i * ∫ s in (0 : ℝ)..t, (w s.toNNReal - vL i s.toNNReal)⁻¹ := by
      simp only [div_eq_mul_inv]
      exact intervalIntegral.integral_const_mul _ _
    have h2 := hLeq t ht i
    rw [e, intervalIntegral.integral_const_mul] at h2
    rw [h1, h2]
    ring

/-- A force point on the right increases, and gives the integral of its reciprocal gap. -/
theorem right_facts (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR br ζ) (i : Fin nR) :
    (∀ a b : ℝ≥0, a ≤ b → (b : ℝ≥0∞) < ζ → vR i a ≤ vR i b) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
        (∫ s in (0 : ℝ)..t, ρR i / (w s.toNNReal - vR i s.toNNReal))
          = ρR i * (xR i - vR i t) / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, hwR, -, -, hiR, -, -, hReq, -⟩ := h
  have e : (fun s : ℝ => 2 / (vR i s.toNNReal - w s.toNNReal))
      = fun s : ℝ => (-2) * (w s.toNNReal - vR i s.toNNReal)⁻¹ := by
    funext s
    rw [div_eq_mul_inv, ← neg_sub (w s.toNNReal), inv_neg]
    ring
  have hint : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      IntervalIntegrable (fun s : ℝ => 2 / (vR i s.toNNReal - w s.toNNReal)) volume 0 t := by
    intro t ht
    rw [e]
    exact (hiR t ht i).const_mul _
  refine ⟨fun a b hab hb => ?_, fun t ht => ?_⟩
  · have ha : (a : ℝ≥0∞) < ζ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hab) hb
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint a ha)
      ((hint a ha).symm.trans (hint b hb))
    have h0 : 0 ≤ ∫ s in (a : ℝ)..b, 2 / (vR i s.toNNReal - w s.toNNReal) := by
      refine intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hab) fun s hs => ?_
      have hsb : (s.toNNReal : ℝ≥0∞) < ζ :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hb
      have := hwR _ hsb i
      exact div_nonneg zero_le_two (by linarith)
    rw [hReq a ha i, hReq b hb i]
    linarith
  · have h1 : (∫ s in (0 : ℝ)..t, ρR i / (w s.toNNReal - vR i s.toNNReal))
        = ρR i * ∫ s in (0 : ℝ)..t, (w s.toNNReal - vR i s.toNNReal)⁻¹ := by
      simp only [div_eq_mul_inv]
      exact intervalIntegral.integral_const_mul _ _
    have h2 := hReq t ht i
    rw [e, intervalIntegral.integral_const_mul] at h2
    rw [h1, h2]
    ring

/-- The drive in terms of the force points. -/
theorem drive_eq (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR br ζ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < ζ) :
    w t = Real.sqrt κ * br t + (∑ i, ρL i * (xL i - vL i t) / 2)
      + ∑ i, ρR i * (xR i - vR i t) / 2 := by
  have e1 : (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (w s.toNNReal - vL i s.toNNReal))
      = ∑ i, ρL i * (xL i - vL i t) / 2 :=
    Finset.sum_congr rfl fun i _ => (left_facts h i).2 t ht
  have e2 : (∑ i, ∫ s in (0 : ℝ)..t, ρR i / (w s.toNNReal - vR i s.toNNReal))
      = ∑ i, ρR i * (xR i - vR i t) / 2 :=
    Finset.sum_congr rfl fun i _ => (right_facts h i).2 t ht
  rw [← e1, ← e2]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hweq, -⟩ := h
  exact hweq t ht

/-- A limit of the state along times tending to the lifetime is at the threshold. -/
theorem threshold_of_seq (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR br ζ)
    (hbr : Continuous br) {T : ℝ≥0} (hT0 : 0 < T) (hT : (T : ℝ≥0∞) = ζ) {s : ℕ → ℝ≥0}
    (hs : ∀ k, s k < T) (hsT : Tendsto s atTop (𝓝 T))
    {L : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)}
    (hL : Tendsto (fun k => (w (s k), (fun i => vL i (s k)), fun i => vR i (s k))) atTop (𝓝 L)) :
    ForceWord.ThresholdCondition ρL ρR L.1 L.2.1 L.2.2 := by
  have hlt : ∀ t : ℝ≥0, t < T → (t : ℝ≥0∞) < ζ := fun t ht => hT ▸ ENNReal.coe_lt_coe.2 ht
  have hLl : ∀ i, Tendsto (vL i) (𝓝[<] T) (𝓝 (L.2.1 i)) := fun i =>
    tendsto_of_antitone_seq (fun a b hab hb => (left_facts h i).1 a b hab (hlt b hb)) hs hsT
      (tendsto_pi_nhds.1 hL.snd_nhds.fst_nhds i)
  have hRl : ∀ i, Tendsto (vR i) (𝓝[<] T) (𝓝 (L.2.2 i)) := by
    intro i
    have h1 := tendsto_of_antitone_seq (f := fun t => -vR i t) (l := -L.2.2 i)
      (fun a b hab hb => neg_le_neg ((right_facts h i).1 a b hab (hlt b hb))) hs hsT
      (tendsto_pi_nhds.1 hL.snd_nhds.snd_nhds i).neg
    have h2 := h1.neg
    simp only [neg_neg] at h2
    exact h2
  set W₀ : ℝ := Real.sqrt κ * br T + (∑ i, ρL i * (xL i - L.2.1 i) / 2)
    + ∑ i, ρR i * (xR i - L.2.2 i) / 2 with hW₀
  have hwl : Tendsto w (𝓝[<] T) (𝓝 W₀) := by
    have h1 : Tendsto (fun t => Real.sqrt κ * br t + (∑ i, ρL i * (xL i - vL i t) / 2)
        + ∑ i, ρR i * (xR i - vR i t) / 2) (𝓝[<] T) (𝓝 W₀) := by
      refine ((((hbr.tendsto T).mono_left nhdsWithin_le_nhds).const_mul _).add
        (tendsto_finsetSum _ fun i _ => ?_)).add (tendsto_finsetSum _ fun i _ => ?_)
      · exact (((hLl i).const_sub _).const_mul _).div_const _
      · exact (((hRl i).const_sub _).const_mul _).div_const _
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (drive_eq h (hlt t ht)).symm
  have hstate : Tendsto (fun t => (w t, (fun i => vL i t), fun i => vR i t)) (𝓝[<] T)
      (𝓝 (W₀, L.2.1, L.2.2)) :=
    hwl.prodMk_nhds ((tendsto_pi_nhds.2 hLl).prodMk_nhds (tendsto_pi_nhds.2 hRl))
  have hs' : Tendsto s atTop (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.2 ⟨hsT, Eventually.of_forall hs⟩
  have e : L = (W₀, L.2.1, L.2.2) := tendsto_nhds_unique hL (hstate.comp hs')
  have e1 : L.1 = W₀ := (Prod.mk.inj e).1
  rw [e1]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htl⟩ := h
  exact htl T hT0 hT _ _ _ hstate

/-- **The state stays away from the states which are not at the threshold**, at exhausting times
where the target keeps a height. -/
theorem eventually_away (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR br ζ)
    (hbr : Continuous br) (hz : 0 < z.im) {σ : ℕ → ℝ≥0} (hmono : Monotone σ)
    (hlt : ∀ J, (σ J : ℝ≥0∞) < ζ)
    (hsol : ∀ J, ∃ u, IsForwardSol (fun s : ℝ => w s.toNNReal) z (σ J) u)
    (hex : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → z ∉ fwdHull (fun s : ℝ => w s.toNNReal) t → ∃ J, t ≤ σ J)
    {K : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKN : ∀ p ∈ K, ¬ ForceWord.ThresholdCondition ρL ρR p.1 p.2.1 p.2.2) (n : ℝ≥0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ J in atTop, σ J ≤ n →
      δ ≤ (fwdMap (fun s : ℝ => w s.toNNReal) (σ J) z).im →
        ε < infDist (w (σ J), (fun i => vL i (σ J)), fun i => vR i (σ J)) K := by
  set state : ℝ≥0 → ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) :=
    fun t => (w t, (fun i => vL i t), fun i => vR i t) with hstate
  by_contra hcon
  have hfreq : ∀ k : ℕ, ∃ᶠ J in atTop, σ J ≤ n ∧
      δ ≤ (fwdMap (fun s : ℝ => w s.toNNReal) (σ J) z).im ∧
        infDist (state (σ J)) K ≤ 1 / ((k : ℝ) + 1) := by
    intro k hk
    refine hcon ⟨1 / ((k : ℝ) + 1), by positivity, hk.mono fun J hJ h1 h2 => ?_⟩
    exact not_le.1 fun h3 => hJ ⟨h1, h2, h3⟩
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hfreq
  -- the times increase to a limit
  have hbound : ∀ J, σ J ≤ n := fun J => (hmono (hφ.id_le J)).trans (hP J).1
  have hbdd : BddAbove (range σ) := ⟨n, by rintro _ ⟨J, rfl⟩; exact hbound J⟩
  set S : ℝ≥0 := ⨆ J, σ J with hS
  have hσS : Tendsto σ atTop (𝓝 S) := tendsto_atTop_ciSup hmono hbdd
  have hleS : ∀ J, σ J ≤ S := fun J => le_ciSup hbdd J
  have hsS : Tendsto (fun k => σ (φ k)) atTop (𝓝 S) := hσS.comp hφ.tendsto_atTop
  have hSζ : (S : ℝ≥0∞) ≤ ζ := by
    refine le_of_tendsto' (ENNReal.tendsto_coe.2 hσS) fun J => (hlt J).le
  have hζS : ζ ≤ (S : ℝ≥0∞) := by
    by_contra hc
    obtain ⟨T', hST', hT'ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hc)
    have hST : S < T' := by exact_mod_cast hST'
    set A : ℝ → ℝ := fun s => w (min s.toNNReal T') with hA
    have hcw : ContinuousOn w {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} := h.2.2.2.1
    have hAc : Continuous A := by
      have : Continuous fun t : ℝ≥0 => w (min t T') :=
        hcw.comp_continuous (continuous_id.min continuous_const) fun t =>
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right t T')) hT'ζ
      exact this.comp continuous_real_toNNReal
    have hAw : ∀ s : ℝ, s ≤ T' → A s = w s.toNNReal := fun s hs => by
      show w (min s.toNNReal T') = _
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs)]
    have hsolA : ∀ r : ℝ, r ≤ T' → ∀ u : ℝ → ℂ,
        IsForwardSol (fun s : ℝ => w s.toNNReal) z r u → IsForwardSol A z r u := fun r hr u hu =>
      (InteractingSLE.Ito.isForwardSol_iff_of_eqOn
        (fun s hs => (hAw s (hs.2.trans hr)).symm) u).1 hu
    have hbeyond : ∃ S' > (S : ℝ), ∃ u, IsForwardSol A z S' u := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ S) with h0 | hpos
      · obtain ⟨u, hu⟩ := hsol 0
        have h1 : σ 0 = S := le_antisymm (hleS 0) (h0 ▸ zero_le)
        rw [h1] at hu
        exact QuantumZipper.Thm18Asm.G4Core.exists_isForwardSol_gt hAc hz S.coe_nonneg
          (hsolA S (by exact_mod_cast hST.le) u hu)
      · have hJ : ∀ s ∈ Ico (0 : ℝ) S, ∃ k, s < (σ (φ k) : ℝ) := fun s hs =>
          ((NNReal.tendsto_coe.2 hsS).eventually_const_lt hs.2).exists
        have hSpos : (0 : ℝ) < S := by exact_mod_cast hpos
        have hsub : ∀ k, (σ (φ k) : ℝ) ≤ T' := fun k => by
          exact_mod_cast (hleS _).trans hST.le
        refine QuantumZipper.CoreArc.exists_isForwardSol_beyond hAc hz hSpos hδ
          (fun s hs => ?_) fun s hs => ?_
        · obtain ⟨k, hk⟩ := hJ s hs
          obtain ⟨u, hu⟩ := hsol (φ k)
          have hu' := hsolA _ (hsub k) u hu
          exact ⟨u, hu'.1.mono (Icc_subset_Icc_right hk.le),
            fun r hr => hu'.2 r ⟨hr.1, hr.2.trans hk.le⟩⟩
        · obtain ⟨k, hk⟩ := hJ s hs
          obtain ⟨u, hu⟩ := hsol (φ k)
          have hu' := hsolA _ (hsub k) u hu
          have hmem : s ∈ Icc (0 : ℝ) (σ (φ k)) := ⟨hs.1, hk.le⟩
          have hend : ((σ (φ k) : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) (σ (φ k)) :=
            right_mem_Icc.2 (NNReal.coe_nonneg _)
          have hanti := (im_isForwardSol_le hAc hz hu').1 hmem hend hk.le
          have heq : fwdMap (fun s : ℝ => w s.toNNReal) (σ (φ k)) z = u (σ (φ k)) := by
            rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn (W' := A)
              (fun r hr => (hAw r (hr.2.trans (hsub k))).symm)]
            exact fwdMap_eq hAc hz hu' hend
          have h1 := (hP k).2.1
          rw [heq] at h1
          rw [fwdMap_eq hAc hz hu' hmem]
          exact (h1.trans hanti).trans (Complex.im_le_norm _)
    obtain ⟨S', hS', u, hu⟩ := hbeyond
    obtain ⟨t, hSt, htm⟩ : ∃ t : ℝ≥0, S < t ∧ (t : ℝ) < min S' T' := by
      obtain ⟨t, h1, h2⟩ := exists_between (lt_min hS' (show (S : ℝ) < T' by exact_mod_cast hST))
      exact ⟨⟨t, S.coe_nonneg.trans h1.le⟩, by exact_mod_cast h1, h2⟩
    have htT : t < T' := by exact_mod_cast htm.trans_le (min_le_right _ _)
    have htζ : (t : ℝ≥0∞) < ζ := lt_trans (ENNReal.coe_lt_coe.2 htT) hT'ζ
    obtain ⟨r, htr, hrm⟩ := exists_between htm
    have hur : IsForwardSol (fun s : ℝ => w s.toNNReal) z r u := by
      have h1 : IsForwardSol A z r u :=
        ⟨hu.1.mono (Icc_subset_Icc_right (hrm.le.trans (min_le_left _ _))),
          fun s hs => hu.2 s ⟨hs.1, hs.2.trans (hrm.le.trans (min_le_left _ _))⟩⟩
      exact (InteractingSLE.Ito.isForwardSol_iff_of_eqOn
        (fun s hs => hAw s (hs.2.trans (hrm.le.trans (min_le_right _ _)))) u).1 h1
    have hmem := (FwdHolo.mem_compl_fwdHull_iff (W := fun s : ℝ => w s.toNNReal) (z := z)
      t.coe_nonneg).2 ⟨hz, r, htr, u, hur⟩
    obtain ⟨J, hJ⟩ := hex t htζ hmem.2
    exact absurd (hJ.trans (hleS J)) (not_le.2 hSt)
  have hζ : (S : ℝ≥0∞) = ζ := le_antisymm hSζ hζS
  have hsT : ∀ J, σ J < S := fun J => ENNReal.coe_lt_coe.1 (hζ ▸ hlt J)
  have hS0 : 0 < S := lt_of_le_of_lt zero_le (hsT 0)
  -- a limit of the states in the compact set
  have hnear : ∀ k, ∃ y ∈ K, dist (state (σ (φ k))) y ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨y, hy, hd⟩ := hK.exists_infDist_eq_dist hKne (state (σ (φ k)))
    exact ⟨y, hy, hd ▸ (hP k).2.2⟩
  choose y hyK hyd using hnear
  obtain ⟨L, hLK, ψ, hψ, hLt⟩ := hK.tendsto_subseq hyK
  have hstate_lim : Tendsto (fun k => state (σ (φ (ψ k)))) atTop (𝓝 L) := by
    refine (tendsto_iff_of_dist (f₁ := y ∘ ψ) ?_).1 hLt
    have h1 : Tendsto (fun k => 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h1
    rw [dist_comm]
    exact hyd (ψ k)
  exact hKN L hLK (threshold_of_seq h hbr hS0 hζ (s := fun k => σ (φ (ψ k)))
    (fun k => hsT _) (hsS.comp hψ.tendsto_atTop) hstate_lim)

end IGBlueprint.PrintedIV.R4A
