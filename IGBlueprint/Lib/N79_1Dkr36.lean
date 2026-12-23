import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr35

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 36712 to 36949. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefDepth.lean -/
section
set_option autoImplicit false

/-! CutRef, part `depth`: a cut of modulus `s` grown from `I` stays a distance `c > 0` away from the outer edge of the
strip of `I`, where `c` depends only on `I` and on how deep one reads. Proof: the map of the strips, Harnack, and the mean
of the real part of the map over a period. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.RefRoot IGBlueprint.Root79Transport
open IGBlueprint.Lib.N79_2

namespace IGBlueprint.CutRefDepth

/-- **The depth bound.** A point of the strip of `I` whose physical point is not in the outer part
`s - δ/2 < re` of the cut `J` stays a fixed distance away from the outer edge of `I`. -/
theorem depth (I : AnnularCut) (hI : I.marked) {s δ : ℝ} (hδ : 0 < δ) (hδs : δ < s) :
    ∃ c > 0, ∀ (J : AnnularCut) (A : Curve) (Φ : ℂ → ℂ), J.marked → J.outer = I.outer → J.modulus = s →
      Reads I A J Φ → ∀ y ∈ I.openStrip,
        (∀ w ∈ J.openStrip, s - δ / 2 < w.re → I.logPoint y ≠ J.logPoint w) → y.re ≤ I.modulus - c := by
  set r := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  set N := ⌈4 * π / r⌉₊ with hN
  refine ⟨r / 3 ^ (N + 1), by positivity, fun J A Φ hJ hout hJs hRe y hy hfar => ?_⟩
  obtain ⟨hΦc, hΦ, -⟩ := hRe
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs0 : 0 < s := hJs ▸ hJ.2.2.2.1
  set m := I.modulus with hmdef
  set σ := s - r with hσdef
  have hσ : σ ∈ Ioo 0 s := ⟨by rw [hσdef, hr]; linarith, by rw [hσdef]; linarith⟩
  have hJS : J.openStrip = S 0 s := by rw [strip_eq, hJs]
  have hΦd : DifferentiableOn ℂ Φ (S 0 s) := hJS ▸ holo hI hJ hΦc hΦ
  obtain ⟨k, hk⟩ := turning hI hJ hΦc hΦ
  have hlt : ∀ w ∈ S 0 s, (Φ w).re < m := fun w hw => (hΦ w (hJS ▸ hw)).1.2
  -- the outer edge of `J` goes to the outer edge of `I`
  have hbd : ∀ ε > 0, ∃ x < s, ∀ w ∈ S 0 s, x < w.re → m - ε < (Φ w).re := by
    intro ε hε
    set σ' := max (m - ε) 0 with hσ'
    have hσ'm : σ' < m := max_lt (by linarith) hm
    obtain ⟨K, hK, hKO, hKm⟩ := inner_compact I hI hσ'm
    obtain ⟨x, hx, hxa⟩ := away J hJ hK (by rw [hout]; exact hKO)
    refine ⟨x, hJs ▸ hx, fun w hw hxw => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hwJ : w ∈ J.openStrip := hJS ▸ hw
    have h1 : J.logPoint w ∈ K := by
      rw [← (hΦ w hwJ).2]
      exact hKm _ ⟨(hΦ w hwJ).1.1.le, hcon.trans (le_max_left _ _)⟩
    have h2 := hxa w ⟨hw.1.le, hJs.symm ▸ hw.2.le⟩ h1
    linarith
  -- the crossing point on the line `re = σ`
  set d := m - y.re with hd
  have hd0 : 0 < d := by rw [hd]; linarith [hy.2]
  have hcross : ∃ w ∈ J.openStrip, w.re = σ ∧ m - (Φ w).re ≤ d := by
    set Y : ℝ → ℂ := fun t => y + t with hY
    have hYre : ∀ t : ℝ, (Y t).re = y.re + t := fun t => by simp [hY]
    set U : Set ℂ := S σ s with hU
    have hUs : U ⊆ J.openStrip := fun w hw => hJS ▸ ⟨lt_trans hσ.1 hw.1, hw.2⟩
    set V : Set ℂ := (fun w => value (J.logPoint w)) '' U with hV
    have hVo : IsOpen V := open_image J hJ (isOpen_S σ s) hUs
    set h : ℝ → ℂ := fun t => value (I.logPoint (Y t)) with hh
    have hYmem : ∀ t ∈ Ico 0 d, Y t ∈ I.openStrip := by
      intro t ht
      show (Y t).re ∈ Ioo 0 m
      rw [hYre]
      exact ⟨by linarith [hy.1, ht.1], by rw [hd] at ht; linarith [ht.2]⟩
    have hhc : ContinuousOn h (Ico 0 d) :=
      sI.diff.continuousOn.comp (by fun_prop) hYmem
    -- membership in `V` is being a point of the outer part of `J`
    have hgood : ∀ t ∈ Ico 0 d, h t ∈ V → ∃ w ∈ U, I.logPoint (Y t) = J.logPoint w := by
      rintro t ht ⟨w, hw, hwv⟩
      refine ⟨w, hw, ?_⟩
      have h1 : pt (value (I.logPoint (Y t))) = I.logPoint (Y t) :=
        fin_value I hI ⟨(hYmem t ht).1.le, (hYmem t ht).2⟩
      have h2 : pt (value (J.logPoint w)) = J.logPoint w := by
        have := hUs hw
        exact fin_value J hJ ⟨this.1.le, this.2⟩
      rw [← h1, ← h2]
      exact congrArg _ hwv.symm
    have hback : ∀ t : ℝ, ∀ w ∈ U, I.logPoint (Y t) = J.logPoint w → h t ∈ V := by
      intro t w hw he
      exact ⟨w, hw, by simp only [hh, he]⟩
    -- near the end all points are good
    obtain ⟨t1, ht1, hgood1⟩ : ∃ t1 ∈ Ico 0 d, ∀ t ∈ Ioo t1 d, h t ∈ V := by
      obtain ⟨K, hK, hKO, hKm⟩ := inner_compact J hJ (show σ < J.modulus by rw [hJs]; exact hσ.2)
      have hFc : IsCompact J.fill := by exact hJ.2.2.1
      have hKK : IsCompact (K ∪ J.fill) := hK.union hFc
      have hKKO : K ∪ J.fill ⊆ I.outer.region := by
        rw [← hout]; exact union_subset hKO hJ.2.1
      obtain ⟨x, hx, hxa⟩ := away I hI hKK hKKO
      set t1 := max (x - y.re) 0 with ht1d
      have ht1d' : t1 < d := max_lt (by rw [hd]; linarith) hd0
      refine ⟨t1, ⟨le_max_right _ _, ht1d'⟩, fun t ht => ?_⟩
      have htI : t ∈ Ico 0 d := ⟨le_trans (le_max_right _ _) ht.1.le, ht.2⟩
      have hyt := hYmem t htI
      have hnot : I.logPoint (Y t) ∉ K ∪ J.fill := by
        intro hmem
        have h1 := hxa (Y t) ⟨hyt.1.le, hyt.2.le⟩ hmem
        rw [hYre] at h1
        have h2 : x - y.re < t := lt_of_le_of_lt (le_max_left _ _) ht.1
        linarith
      have hreg : I.logPoint (Y t) ∈ J.region := by
        refine ⟨?_, fun h => hnot (Or.inr h)⟩
        rw [hout]
        exact (sI.mem _ hyt).1
      obtain ⟨w, hw, hwe⟩ := sJ.surj _ hreg
      have hwre : σ < w.re := by
        by_contra hc
        rw [not_lt] at hc
        refine hnot (Or.inl ?_)
        rw [← hwe]
        exact hKm w ⟨hw.1.le, hc⟩
      exact hback t w ⟨hwre, hJs ▸ hw.2⟩ hwe.symm
    -- the last bad point
    set B : Set ℝ := Icc 0 t1 ∩ h ⁻¹' Vᶜ with hB
    have hsub1 : Icc 0 t1 ⊆ Ico 0 d := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht1.2⟩
    have hBc : IsCompact B :=
      isCompact_Icc.of_isClosed_subset
        ((hhc.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc hVo.isClosed_compl) inter_subset_left
    have hB0 : (0 : ℝ) ∈ B := by
      refine ⟨⟨le_rfl, ht1.1⟩, fun hc => ?_⟩
      obtain ⟨w, hw, he⟩ := hgood 0 ⟨le_rfl, hd0⟩ hc
      have e0 : Y 0 = y := by simp [hY]
      rw [e0] at he
      refine hfar w (hUs hw) ?_ he
      have := hw.1
      rw [hσdef, hr] at this
      exact this
    obtain ⟨t0, ht0, hmax⟩ := hBc.exists_isGreatest ⟨0, hB0⟩
    |>.imp fun t h => (⟨h.1, h.2⟩ : t ∈ B ∧ t ∈ upperBounds B)
    have ht0I : t0 ∈ Ico 0 d := hsub1 ht0.1
    have hafter : ∀ t ∈ Ioo t0 d, h t ∈ V := by
      intro t ht
      by_cases htt : t ≤ t1
      · by_contra hc
        have : t ≤ t0 := hmax ⟨⟨ht0I.1.trans ht.1.le, htt⟩, hc⟩
        exact absurd ht.1 (not_lt.2 this)
      · exact hgood1 t ⟨lt_of_not_ge htt, ht.2⟩
    set T : ℕ → ℝ := fun n => t0 + (d - t0) / (n + 2) with hT
    have hTm : ∀ n, T n ∈ Ioo t0 d := by
      intro n
      have h0 : 0 < d - t0 := by linarith [ht0I.2]
      have h1 : 0 < (d - t0) / ((n : ℝ) + 2) := by positivity
      have h2 : (d - t0) / ((n : ℝ) + 2) < d - t0 := by
        rw [div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        nlinarith
      simp only [hT]
      exact ⟨by linarith, by linarith⟩
    have hTlim : Tendsto T atTop (𝓝 t0) := by
      have h1 : Tendsto (fun n : ℕ => (d - t0) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _
      have h2 := h1.const_add t0
      rwa [add_zero] at h2
    have hTI : ∀ n, T n ∈ Ico 0 d := fun n => ⟨ht0I.1.trans (hTm n).1.le, (hTm n).2⟩
    have hex : ∀ n, ∃ w : ℂ, w.re ∈ Icc σ s ∧ w.im ∈ Icc 0 (2 * π) ∧ J.logPoint w = I.logPoint (Y (T n)) := by
      intro n
      obtain ⟨w, hw, he⟩ := hgood (T n) (hTI n) (hafter _ (hTm n))
      obtain ⟨j, hj, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos w.im 0
      rw [zsmul_eq_mul] at hj
      refine ⟨w + (j : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ, ?_, ?_, (sJ.per w j).trans he.symm⟩
      all_goals
        have e : w + (j : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ = w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I := by
          unfold IGBlueprint.Lib.N79_1RingEdge.τ; push_cast; ring
        rw [e]
      · have h1 : (w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I).re = w.re := by simp
        rw [h1]; exact ⟨hw.1.le, hw.2.le⟩
      · have h1 : (w + ((j * (2 * π) : ℝ) : ℂ) * Complex.I).im = w.im + j * (2 * π) := by simp
        rw [h1]; exact ⟨hj.1, by linarith [hj.2]⟩
    choose W hWre hWim hWe using hex
    set R : Set ℂ := Icc σ s ×ℂ Icc 0 (2 * π) with hR
    have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨w, hwR, φ, hφ, hlim⟩ := hRc.tendsto_subseq (x := W) fun n => ⟨hWre n, hWim n⟩
    have hcl : {w : ℂ | w.re ∈ Icc 0 J.modulus} ∈ 𝓟 {w : ℂ | w.re ∈ Icc 0 J.modulus} := mem_principal_self _
    have hwre : w.re ∈ Icc σ s := hwR.1
    have hwJ : w.re ∈ Icc 0 J.modulus := ⟨hσ.1.le.trans hwre.1, hJs.symm ▸ hwre.2⟩
    have h1 : Tendsto (fun n => J.logPoint (W (φ n))) atTop (𝓝 (J.logPoint w)) := by
      refine (sJ.cont w hwJ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => ?_⟩)
      exact ⟨hσ.1.le.trans (hWre (φ n)).1, hJs.symm ▸ (hWre (φ n)).2⟩
    have h2 : Tendsto (fun n => J.logPoint (W (φ n))) atTop (𝓝 (I.logPoint (Y t0))) := by
      have hy0 := hYmem t0 ht0I
      have hy0' : (Y t0).re ∈ Icc 0 m := ⟨hy0.1.le, hy0.2.le⟩
      have hc := (sI.cont (Y t0) hy0').tendsto
      have h3 : Tendsto (fun n => Y (T (φ n))) atTop (𝓝[{w : ℂ | w.re ∈ Icc 0 m}] (Y t0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have hYc : Continuous Y := by rw [hY]; fun_prop
          exact (hYc.tendsto t0).comp (hTlim.comp hφ.tendsto_atTop)
        · have := hYmem _ (hTI (φ n))
          exact ⟨this.1.le, this.2.le⟩
      exact (hc.comp h3).congr fun n => (hWe (φ n)).symm
    have he : J.logPoint w = I.logPoint (Y t0) := tendsto_nhds_unique h1 h2
    have hy0 := hYmem t0 ht0I
    have hws : w.re ≠ s := by
      intro hc
      obtain ⟨x, hx, hxa⟩ := away J hJ (K := {J.logPoint w}) isCompact_singleton (by
        rw [he, singleton_subset_iff, hout]; exact (sI.mem _ hy0).1)
      have := hxa w hwJ rfl
      rw [hc, ← hJs] at this
      linarith
    have hwσ : w.re = σ := by
      by_contra hc
      have hwU : w ∈ U := ⟨lt_of_le_of_ne hwre.1 (Ne.symm hc), lt_of_le_of_ne hwre.2 hws⟩
      exact ht0.2 (hback t0 w hwU he.symm)
    have hwJo : w ∈ J.openStrip := by
      refine hJS ▸ ⟨?_, ?_⟩
      · rw [hwσ]; exact hσ.1
      · rw [hwσ]; exact hσ.2
    obtain ⟨n, hn⟩ := inj_shift I hI (hΦ w hwJo).1 hy0 (by rw [(hΦ w hwJo).2, he])
    refine ⟨w, hwJo, hwσ, ?_⟩
    have h4 : (Y t0).re = (Φ w).re := by rw [hn]; simp
    rw [hYre] at h4
    rw [hd]; linarith [ht0I.1]
  -- Harnack and the mean
  obtain ⟨w, hwJ, hwre, hwd⟩ := hcross
  set F : ℂ → ℂ := fun w => (m : ℂ) - Φ w with hF
  have hFre : ∀ w, (F w).re = m - (Φ w).re := fun w => by simp [hF]
  have hFd : DifferentiableOn ℂ F (S 0 s) := hΦd.const_sub _
  have hFpos : ∀ w ∈ S 0 s, 0 < (F w).re := fun w hw => by rw [hFre]; exact sub_pos.2 (hlt w hw)
  have hFper : ∀ w ∈ S 0 s, (F (w + (2 * π : ℝ) * Complex.I)).re = (F w).re := by
    intro w hw
    rw [hFre, hFre, hk w (hJS ▸ hw)]
    simp
  have hline : ∀ y' : ℝ, m - (Φ (σ + y' * Complex.I)).re ≤ 3 ^ (N + 1) * d := by
    intro y'
    have h := harnack_line hFd hFpos hr0 (σ := σ) (by rw [hσdef, hr]; linarith) (by rw [hσdef]; linarith)
      hFper w.im y'
    have e : (σ : ℂ) + w.im * Complex.I = w := by rw [← hwre]; exact Complex.re_add_im w
    rw [e, hFre, hFre] at h
    exact h.trans (mul_le_mul_of_nonneg_left hwd (by positivity))
  have hmean := mean_depth (m := m) (σ := σ) hΦd hlt (fun w hw => hk w (hJS ▸ hw)) hbd hσ
  have hπ := Real.two_pi_pos
  have hup : (∫ y' in (0 : ℝ)..2 * π, (m - (Φ (σ + y' * Complex.I)).re)) ≤ 2 * π * (3 ^ (N + 1) * d) := by
    have hc : Continuous fun y' : ℝ => m - (Φ (σ + y' * Complex.I)).re := by
      refine continuous_const.sub (Complex.continuous_re.comp (hΦd.continuousOn.comp_continuous (by fun_prop) fun y' => ?_))
      show ((σ : ℂ) + y' * Complex.I).re ∈ Ioo 0 s
      simpa using hσ
    have := intervalIntegral.integral_mono_on (μ := volume) hπ.le (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := 3 ^ (N + 1) * d)) (fun y' _ => hline y')
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  have h1 : r ≤ 3 ^ (N + 1) * d := by
    have h2 : 2 * π * (s - σ) ≤ 2 * π * (3 ^ (N + 1) * d) := hmean.trans hup
    have h3 := le_of_mul_le_mul_left h2 hπ
    have e : s - σ = r := by rw [hσdef]; ring
    rwa [e] at h3
  have h2 : r / 3 ^ (N + 1) ≤ d := by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact h1
  rw [hd] at h2
  linarith

end IGBlueprint.CutRefDepth

end

end
