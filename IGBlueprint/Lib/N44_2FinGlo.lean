import IGBlueprint.Lib.N44_2FinCor

/-!
# Node 44.2, step `EdgeStep`: the capacity clock

`Law.glob`: the path with its driver satisfies the final package `Glob` of node 29.4, at the observed times the driver takes the
observed values.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {q b : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {S : Ω → ℝ≥0}

/-- A bump which the path up to `t` sees only from far away. -/
def Far (a : HalfPath) (t : ℝ≥0) (φ : HTest) : Prop :=
  ∃ z : ℂ, ∃ hb : closedBall z 1 ⊆ (hWin : Set ℂ), φ = tst z hb ∧ 100 ≤ z.im ∧ ∀ s ≤ t, ‖a.η s‖ ≤ z.im / 100

open scoped Classical in
/-- The mean process: the driven mean for far bumps, the conditional mean otherwise. -/
def Mp (h : Lab P 𝒢 B τ X) (q b : ℝ) (w : Word) (f : Ω → HField) (Wb : Ω → ℝ≥0 → ℝ) : ChordMeans Ω := fun ω t φ =>
  if Far (X ω) t φ then Fm (X ω) q w b t (Wb ω t) φ else condExp (labF h t) P (fun ω => f ω φ) ω

section
variable (h : Law P 𝒢 B τ X q w b f W)
include h

theorem Law.mp_mean [IsProbabilityMeasure P] (hw : w.legal) {Wb : Ω → ℝ≥0 → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (Wb ω))
    (he : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω) : IsMeanProcess P (labF h.lab) X f (Mp h.lab q b w f Wb) := fun t φ => by
  classical
  by_cases hφ : ∃ z : ℂ, ∃ hb : closedBall z 1 ⊆ (hWin : Set ℂ), φ = tst z hb ∧ 100 ≤ z.im
  swap
  · refine ae_of_all _ fun ω _ => ?_
    unfold Mp
    rw [ite_eq_right]
    rintro ⟨z, hb, h1, h2, -⟩; exact hφ ⟨z, hb, h1, h2⟩
  obtain ⟨z, hb, rfl, hz⟩ := hφ
  have hA := h.lab.live_disc (z.im / 99)
  have hS := h.lab.const t
  have hR : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ < z.im / 99) →
      condExp (𝒢 i) P (fun ω => f ω (tst z hb)) ω = Fm (X ω) q w b (τ i ω) (W i ω) (tst z hb) := fun i => by
    have h1 := ((h.kn i (tst z hb)).mean (h.lab.le i) (h.lab.surv i (tst z hb).hasCompactSupport.isCompact) (h.two _)
      fun ω hω => gr_nonneg (h.lab.val ω) hω.2).1
    refine h1.mono fun ω h2 h3 h4 => h2 ⟨h3, tst_survives hb ?_⟩
    exact ball_ext (h.lab.val ω) (M := z.im / 99) (by linarith) (fun s hs => (h4 s hs).le) (by linarith)
  have h1 := h.lab.levy_lim hS hA (h.two (tst z hb)) hR (r := fun ω => Nz (X ω) q w b t (Wb ω t) 0 z * N29_4Fin.mass) (by
    filter_upwards [hc, he] with ω h2 h3 h4
    have ha := h.lab.val ω
    have hn := hA.right ω t h4
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 hn
    obtain ⟨v, hv1, hv2⟩ := exists_between (show t < u from hu)
    have hb1 : ∀ s ≤ v, ‖(X ω).η s‖ ≤ z.im / 99 := fun s hs => (hu' ⟨hv1, hv2⟩ s hs).le
    have h5 := (Nz_cont (q := q) (b := b) ha hw (M := z.im / 99) (by linarith) hb1 (z := z) (by linarith) h2 0).mul_const N29_4Fin.mass
    have h6 : Tendsto (fun s => Nz (X ω) q w b s (Wb ω s) 0 z * N29_4Fin.mass) (𝓝[>] t) (𝓝 (Nz (X ω) q w b t (Wb ω t) 0 z * N29_4Fin.mass)) :=
      ((h5 t hv1.le).tendsto).mono_left (nhdsWithin_le_iff.2 (by
        filter_upwards [Ioo_mem_nhdsGT hv1] with s hs using hs.2.le))
    refine (h6.comp (nx_right (B := B) (τ := τ) (fun _ => t) ω)).congr' ?_
    filter_upwards [nx_mem (B := B) (τ := τ) (fun _ => t) ω, (nx_right (B := B) (τ := τ) (fun _ => t) ω).eventually hn] with i hi hi'
    simp only [Function.comp_apply]
    rw [h3 i hi]
    exact (fm_tst ha hb (ball_ext ha (M := z.im / 99) (by linarith) (fun s hs => (hi' s hs).le) (by linarith))).symm)
  filter_upwards [h1] with ω h2 _
  unfold Mp
  by_cases hF : Far (X ω) t (tst z hb)
  · rw [ite_eq_left hF]
    obtain ⟨z', hb', h3, h4, h5⟩ := hF
    have hzz : z'.im / 100 < z.im / 99 := by
      -- the two bumps have the same centre up to one unit
      by_contra hc'
      have h6 : z.im + 1 < z'.im := by linarith
      have h7 : (1 : ℝ) ≤ dist z' z := by
        rw [dist_eq_norm]
        have := Complex.abs_im_le_norm (z' - z)
        rw [Complex.sub_im] at this
        linarith [le_abs_self (z'.im - z.im)]
      have h8 : GFF.bumpFun z 1 z' = GFF.bumpFun z' 1 z' := congrArg (fun φ : HTest => φ z') h3
      rw [GFF.bumpFun_eq_zero one_pos h7] at h8
      exact (bump_mid z').ne h8
    have h6 : ∀ s ≤ t, ‖(X ω).η s‖ < z.im / 99 := fun s hs => (h5 s hs).trans_lt hzz
    refine Eq.trans ?_ (h2 h6).symm
    exact fm_tst (h.lab.val ω) hb (ball_ext (h.lab.val ω) (M := z.im / 99) (by linarith) (fun s hs => (h6 s hs).le) (by linarith))
  · rw [ite_eq_right hF]

theorem Law.mp_high {Wb : Ω → ℝ≥0 → ℝ} : High P X q w b Wb (fun _ => 0) (Mp h.lab q b w f Wb) := fun z => ae_of_all _ fun ω t M hM0 hM hz => by
  have hb := ball_win (z := z) (by linarith)
  have hF : Far (X ω) t (tst z hb) := ⟨z, hb, rfl, by linarith, fun s hs => (hM s hs).trans (by linarith)⟩
  simp only [Mb, dite_eq_left hb, Mp, ite_eq_left hF]
  rw [fm_tst (h.lab.val ω) hb (ball_ext (h.lab.val ω) hM0 hM (by linarith)), mul_div_cancel_right₀ _ GFF.bumpMass_pos.ne']

theorem Law.mp_cov [IsProbabilityMeasure P] {Mf : ChordMeans Ω} (hm : IsMeanProcess P (labF h.lab) X f Mf) :
    ExteriorCovariance P (labF h.lab) X f Mf := fun t φ ψ => by
  filter_upwards [h.cov (h.lab.const t) φ ψ, hm t φ, hm t ψ] with ω h1 h2 h3 h4 h5
  rw [h2 h4, h3 h5]; exact h1 h4 h5

/-- The driver is known in the clock filtration. -/
theorem Law.ver {Wb : Ω → ℝ≥0 → ℝ} (hc : ∀ᵐ ω ∂P, Continuous (Wb ω)) (he : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω) (t : ℝ≥0) :
    Ver P (labF h.lab) t fun ω => Wb ω t := by
  obtain ⟨r, h1, h2⟩ := lim_meas h.lab (h.lab.const t) h.wm
  refine ⟨r, h1.mono (le_nullAugmented (labF h.lab) P t) le_rfl, ?_⟩
  filter_upwards [hc, he] with ω h3 h4
  refine (h2 ω _ ?_).symm
  refine ((((h3.tendsto t).mono_left nhdsWithin_le_nhds).comp (nx_right (B := B) (τ := τ) (fun _ => t) ω))).congr' ?_
  filter_upwards [nx_mem (B := B) (τ := τ) (fun _ => t) ω] with i hi using h4 i hi

/-- **The path in its capacity clock.** -/
theorem Law.glob [IsProbabilityMeasure P] (hw : w.legal) (hq : 0 < q) : ∃ G Wb, Glob P (labF h.lab) X q w b G Wb ∧
    (∀ ω ∈ G, Continuous (Wb ω)) ∧ ∀ ω ∈ G, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω := by
  obtain ⟨D, hD⟩ := h.driver hw hq
  set Wb : Ω → ℝ≥0 → ℝ := fun ω => (D ω).2.2 with hWb
  have hc : ∀ᵐ ω ∂P, Continuous (Wb ω) := hD.mono fun ω h1 => h1.1.c
  have he : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → Wb ω (τ i ω) = W i ω := hD.mono fun ω h1 => h1.2.1
  have hX : ∀ᵐ ω ∂P, (X ω).valid := ae_of_all _ h.lab.val
  have hV := h.ver hc he
  have hAl : ∀ t, Ver P (labF h.lab) t fun ω => Al X w Wb (fun _ => 0) ω t := fun t => by
    have h1 : Ver P (labF h.lab) t fun ω => ∑ i, rr w i * VV (X ω) w t i := by
      choose g h2 h3 using ver_VV hX h.adapted hw t
      refine ⟨fun ω => ∑ i, rr w i * g i ω, Finset.measurable_sum (m := nullAugmented (labF h.lab) P t) _
        fun i _ => (h2 i).const_mul _, ?_⟩
      filter_upwards [ae_all_iff.2 h3] with ω h4
      exact Finset.sum_congr rfl fun i _ => by rw [h4 i]
    obtain ⟨g, h2, h3⟩ := h1
    obtain ⟨g', h4, h5⟩ := hV t
    refine ⟨fun ω => g' ω + g ω / 2, h4.add (h2.div_const _), ?_⟩
    filter_upwards [h3, h5] with ω h6 h7
    rw [← h6, ← h7]; unfold Al Ap AA; ring
  obtain ⟨G, hP, hG⟩ := pre_of hX h.adapted hw hc (hD.mono fun ω h1 => h1.2.2) hV hAl hD
  have hm := h.mp_mean hw hc he
  obtain ⟨μ, hμ⟩ := h.gff
  have hC : Core P (labF h.lab) X q w b G Wb fun _ => 0 := core_of_cov hμ hP hw hq hm (h.mp_cov hm) h.mp_high
  have hfl : ∀ᵐ ω ∂P, ∀ s t, (X ω).cap s = (X ω).cap t → Wb ω s = Wb ω t := by
    filter_upwards [hC.ae, flatA hC hw hq] with ω hω h1 s t hst
    have h5 := h1 s t hst
    have h7 : ∀ i, VV (X ω) w s i = VV (X ω) w t i := fun i => by
      obtain ⟨c, -, hc⟩ := (((n29_3 _ (hC.val ω hω)).2.2.2.2.2.1 (sd w i)).2.2.2 _ (sign_xx hw i)).2.1
      unfold VV; rw [hc, Function.comp_apply, Function.comp_apply, hst]
    simp only [Al, Ap, AA, h7] at h5
    linarith
  obtain ⟨G', hs', hC', hG'⟩ := hC.refine hw hfl
  obtain ⟨G'', hs'', hg, -⟩ := exists_glob (Mf := fun ω => (D ω).1) (S := fun ω => {t | ∃ i, ω ∈ B i ∧ τ i ω = t}) (W := fun ω => (D ω).2.1)
    (n := fun _ _ => 0) (p := 0) hC' hG' (fun ω hω => (hG ω (hs' hω)).1) hw hq (lab_rc h.lab) (Or.inl ⟨rfl, ae_of_all _ fun _ _ _ => rfl⟩)
  exact ⟨G'', Wb, hg, fun ω hω => (hG ω (hs' (hs'' hω))).1.c, fun ω hω => (hG ω (hs' (hs'' hω))).2.1⟩

end

end IGBlueprint.Lib.N44_2Fin
