import IGBlueprint.Lib.N21_1SurvivorPath

/-!
# Node 21.1, Fact 4: the explicit survivor mean is continuous in time

`survivorMean_tested_continuousOn`: along a continuous radial path, the explicit mean at time `u`
tested against `φ` is continuous in `u ∈ [0, T]` when the support of `φ` survives to time `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Sealed

open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Survivor

variable {T : ℝ≥0} {K : Set ℂ} {q b C : ℝ} {a : CircleWord} {r : Radial}

theorem jcont_angF {W : Angle} (hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T:ℝ)))
    (hK : K ⊆ radialDomain W T) (q ρ : ℝ) : JCont (T:ℝ) (angF (K := K) W q ρ) := by
  have h1 (p : K × ℝ × ℝ) (hp : p ∈ (univ : Set K) ×ˢ Icc 0 (T:ℝ) ×ˢ (univ : Set ℝ)) :
      1 - gz W p.1 p.2.1 * cis (-p.2.2) ∈ Complex.slitPlane := by
    have h : ‖gz W p.1 p.2.1 * cis (-p.2.2)‖ < 1 := by
      rw [norm_mul_cis]; exact gz_mem hK p.1.2 hp.2.1
    refine Or.inl ?_
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (gz W p.1 p.2.1 * cis (-p.2.2))]
  have h2 : ContinuousOn (fun p : K × ℝ × ℝ => 1 - gz W p.1 p.2.1 * cis (-p.2.2))
      (univ ×ˢ Icc 0 (T:ℝ) ×ˢ univ) := continuousOn_const.sub (x3 hW hK)
  have h3 : Continuous fun p : K × ℝ × ℝ => -Complex.I * ((ρ/(2*Real.sqrt q):ℝ):ℂ) * (p.2.2:ℂ) := by
    fun_prop
  exact Complex.continuous_im.comp_continuousOn
    (h3.continuousOn.sub (continuousOn_const.mul (h2.clog h1)))

theorem jcont_logDens (hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)))
    (hK : K ⊆ radialDomain r.W T) :
    JCont (T:ℝ) (fun (z : K) (u _ : ℝ) => logDens r a q b z u) := by
  have hm : MapsTo (fun p : K × ℝ × ℝ => gz r.W p.1 p.2.1 * cis (-r.W p.2.1.toNNReal))
      (univ ×ˢ Icc 0 (T:ℝ) ×ˢ univ) D := fun p hp => by
    rw [mem_D_iff, norm_mul_cis]; exact gz_mem hK p.1.2 hp.2.1
  exact Complex.continuous_im.comp_continuousOn
    ((continuousOn_const.mul (continuousOn_radialQ.comp (xW3 hW hK) hm)).sub
      (continuousOn_const.mul (continuousOn_radialDerivFactor.comp (xW3 hW hK) hm)))

/-- The tested explicit mean is continuous in time while the test survives. -/
theorem survivorMean_tested_continuousOn (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (φ : DiskTest) (hφ : tsupport φ ⊆ r.dom T) :
    ContinuousOn (fun u : ℝ => against (r.survivorMean a q b C u.toNNReal) φ) (Icc 0 (T:ℝ)) := by
  set K := tsupport φ with hKdef
  have hKc : IsCompact K := φ.hasCompactSupport
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hK : K ⊆ radialDomain r.W T := hφ
  have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (T:ℝ)) :=
    (hc.1.comp continuous_real_toNNReal).continuousOn
  have hV (i : a.Idx) : ContinuousOn (fun u : ℝ => r.V i.val u.toNNReal) (Icc 0 (T:ℝ)) :=
    ((hc.2 i.val).comp continuous_real_toNNReal).continuousOn
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hM' : ∀ z ∈ K, |φ z| ≤ |M| := fun z hz => (hM z hz).trans (le_abs_self M)
  obtain ⟨L0, hL0, hb0⟩ := (jcont_angF hW hK q 2).bdd hW
  have hbi (i : a.Idx) := (jcont_angF hW hK q (a.ρ i)).bdd (hV i)
  choose Li hLi hbi using hbi
  obtain ⟨L1, hL1, hb1⟩ := (jcont_logDens (a := a) (q := q) (b := b) hW hK).bdd
    (W := fun _ => 0) continuousOn_const
  set L : ℝ := |C| + (L0 + ∑ i, Li i + L1 * T) with hL
  have hbound : ∀ z : K, ∀ u ∈ Icc 0 (T:ℝ), |r.survivorMean a q b C u.toNNReal z| ≤ L := by
    intro z u hu
    rw [survivorMean_expr hW hK z hu]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hb0 z u hu) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hbi i z u hu)))) ?_)))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
      (f := logDens r a q b z) (C := L1) fun s hs => by
        rw [uIoc_of_le hu.1] at hs
        exact hb1 z s ⟨hs.1.le, hs.2.trans hu.2⟩
    rw [sub_zero, abs_of_nonneg hu.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu.2 hL1)
  have hpt : ∀ z : K, ContinuousOn (fun u : ℝ => r.survivorMean a q b C u.toNNReal z)
      (Icc 0 (T:ℝ)) := by
    intro z
    refine ContinuousOn.congr (f := fun u : ℝ => C + (angF r.W q 2 z u (r.W u.toNNReal) +
      ∑ i : a.Idx, angF r.W q (a.ρ i) z u (r.V i.val u.toNNReal) +
        ∫ s in (0:ℝ)..u, logDens r a q b z s)) ?_ fun u hu => survivorMean_expr hW hK z hu
    refine continuousOn_const.add ((((jcont_angF hW hK q 2).along hW z).add
      (continuousOn_finsetSum _ fun i _ => (jcont_angF hW hK q (a.ρ i)).along (hV i) z)).add ?_)
    have hI := (logDens_continuousOn (a := a) (q := q) (b := b) hW
      (hK z.2)).intervalIntegrable_of_Icc (μ := volume) T.2
    have := intervalIntegral.continuousOn_primitive_interval' hI (left_mem_uIcc)
    rwa [uIcc_of_le T.2] at this
  refine ContinuousOn.congr (f := fun u : ℝ => ∫ z in K, r.survivorMean a q b C u.toNNReal z * φ z)
    ?_ fun u _ => against_eq_setIntegral _ φ
  refine continuousOn_of_dominated (bound := fun _ => L * |M|) (fun u hu => ?_) (fun u hu => ?_)
    (integrableOn_const hKc.measure_lt_top.ne) ?_
  · exact (((survivorMean_continuousOn hc.1 hK hu).mul
      φ.continuous.continuousOn).integrableOn_compact hKc).aestronglyMeasurable
  · refine (ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbound ⟨z, hz⟩ u hu) (hM' z hz) (abs_nonneg _)
      ((abs_nonneg _).trans (hbound ⟨z, hz⟩ u hu))
  · exact (ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun z hz =>
      (hpt ⟨z, hz⟩).mul continuousOn_const)

end IGBlueprint.Lib.N21_1Sealed
