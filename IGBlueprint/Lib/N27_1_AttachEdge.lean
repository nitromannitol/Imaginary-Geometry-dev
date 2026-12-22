import IGBlueprint.Lib.N27_1_NormPairs
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
namespace Items

variable {U : Window} {b : PlaneRay} {T q : ℝ}

open N4_2

/-- IG 27.1 piece 7.14: the normalised lift of pairs extends to the nonzero boundary values. -/
theorem attachEdge {ψ : ℂ → ℂ} (h : ExitReg U b T) (hq : q ≤ T)
    (hl : LogExterior b q ψ) :
    ∃ A, NormPairs ψ (alpha b q) A ∧
      ∀ u : ℂ, u.re = 0 → diskLogPt b q u ≠ 0 →
        EdgeLift ψ A u ∧
        ∀ v : ℂ, v.re = 0 → diskLogPt b q v ≠ 0 → ψ u ≠ ψ v →
          Tendsto (fun z : ℂ × ℂ => A z) (𝓝[rightHP ×ˢ rightHP] (u,v)) (𝓝 (A (u,v))) ∧
          Tendsto (fun z => A (u,z)) (𝓝[rightHP] v) (𝓝 (A (u,v))) := by
  obtain ⟨A0, hA0c, hA0a, hA0d⟩ := normPairs h hq hl
  obtain ⟨hd, hinj, -, -, hbd, -⟩ := hl
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  set S : Set (ℂ × ℂ) := rightHP ×ˢ rightHP with hS
  set B : ℂ × ℂ → ℝ := fun z => if z ∈ S then A0 z else limUnder (𝓝[S] z) A0 with hB
  have hBS : ∀ z ∈ S, B z = A0 z := fun z hz => if_pos hz
  have hcl : ∀ p : ℂ, 0 ≤ p.re → p ∈ closure rightHP := by
    intro p hp
    rw [show rightHP = {z : ℂ | 0 < z.re} from rfl, Complex.closure_setOf_lt_re]
    exact hp
  have hcont : ∀ u : ℂ, u.re = 0 → diskLogPt b q u ≠ 0 →
      Tendsto ψ (𝓝[rightHP] u) (𝓝 (ψ u)) := fun u hu hne =>
    (hbd u hne hu).1.mono (subset_insert _ _)
  have hint : ∀ w ∈ rightHP, Tendsto ψ (𝓝[rightHP] w) (𝓝 (ψ w)) := fun w hw =>
    ((hd w hw).differentiableAt (hopen.mem_nhds hw)).continuousAt.continuousWithinAt
  have hsep : ∀ u : ℂ, u.re = 0 → Tendsto ψ (𝓝[rightHP] u) (𝓝 (ψ u)) →
      ∀ w ∈ rightHP, ψ u ≠ ψ w := by
    intro u hu htu w hw heq
    have hpre : IsPreconnected rightHP := (convex_halfSpace_re_gt 0).isPreconnected
    have hw0 : 0 < w.re := hw
    have hsub : ball w (w.re/2) ⊆ rightHP := by
      intro z hz
      have h1 := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.1 hz)
      rw [sub_re, abs_lt] at h1
      show 0 < z.re
      linarith
    have hop : IsOpen (ψ '' ball w (w.re/2)) := by
      rcases (hd.analyticOnNhd hopen).is_constant_or_isOpen hpre with ⟨c, hc⟩ | ho
      · have h1 : (1:ℂ) ∈ rightHP := by
          show (0:ℝ) < (1:ℂ).re
          norm_num
        have h2 : (2:ℂ) ∈ rightHP := by
          show (0:ℝ) < (2:ℂ).re
          norm_num
        have := hinj h1 h2 ((hc _ h1).trans (hc _ h2).symm)
        norm_num at this
      · exact ho _ hsub isOpen_ball
    have hmem : ψ u ∈ ψ '' ball w (w.re/2) :=
      ⟨w, mem_ball_self (half_pos hw0), heq.symm⟩
    have h1 : ∀ᶠ z in 𝓝[rightHP] u, ψ z ∈ ψ '' ball w (w.re/2) :=
      htu.eventually (hop.mem_nhds hmem)
    have h2 : ∀ᶠ z in 𝓝[rightHP] u, z.re < w.re/2 := by
      refine nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.eventually
        (gt_mem_nhds ?_))
      rw [hu]
      exact half_pos hw0
    have hnb : (𝓝[rightHP] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl u hu.ge)
    obtain ⟨z, ⟨⟨z', hz', hzz⟩, hzre⟩, hzm⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have h3 : z' = z := hinj (hsub hz') hzm hzz
    rw [h3] at hz'
    have h4 := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.1 hz')
    rw [sub_re, abs_lt] at h4
    linarith
  have key : ∀ u v : ℂ, u.re = 0 → 0 ≤ v.re → Tendsto ψ (𝓝[rightHP] u) (𝓝 (ψ u)) →
      Tendsto ψ (𝓝[rightHP] v) (𝓝 (ψ v)) → ψ u ≠ ψ v →
      Tendsto B (𝓝[S] (u,v)) (𝓝 (B (u,v))) ∧
      Tendsto (fun w => B (u,w)) (𝓝[rightHP] v) (𝓝 (B (u,v))) := by
    intro u v hu hv htu htv hne
    have huv : u ≠ v := fun hh => hne (hh ▸ rfl)
    have huS : ∀ w, (u, w) ∉ S := by
      intro w hw
      have h1 : 0 < u.re := hw.1
      linarith
    set Q : ℂ × ℂ → ℂ := fun p => (ψ p.1 - ψ p.2) / (p.1 - p.2) with hQ
    set L : ℂ := Q (u,v) with hL
    have hL0 : L ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 huv)
    have hQt : ∀ w : ℂ, Tendsto ψ (𝓝[rightHP] w) (𝓝 (ψ w)) → u ≠ w →
        Tendsto Q (𝓝[S] (u,w)) (𝓝 (Q (u,w))) := by
      intro w htw huw
      rw [hS, nhdsWithin_prod_eq]
      have h1 : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝[rightHP] u ×ˢ 𝓝[rightHP] w) (𝓝 u) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have h2 : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝[rightHP] u ×ˢ 𝓝[rightHP] w) (𝓝 w) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      exact ((htu.comp tendsto_fst).sub (htw.comp tendsto_snd)).div (h1.sub h2)
        (sub_ne_zero.2 huw)
    have hev : ∀ᶠ p in 𝓝[S] (u,v), ‖Q p / L - 1‖ < 1/2 ∧ p.1 ≠ p.2 := by
      have h1 : Tendsto (fun p => Q p / L) (𝓝[S] (u,v)) (𝓝 1) := by
        have := (hQt v htv huv).div_const L
        rwa [← hL, div_self hL0] at this
      have h2 : ∀ᶠ p in 𝓝[S] (u,v), p.1 ≠ p.2 := by
        refine nhdsWithin_le_nhds ?_
        exact (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds huv
      refine Filter.Eventually.and ?_ h2
      have h3 := Metric.tendsto_nhds.1 h1 (1/2) (by norm_num)
      simpa [dist_eq_norm] using h3
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set P : Set (ℂ × ℂ) := (ball u ε ∩ rightHP) ×ˢ (ball v ε ∩ rightHP) with hP
    have hPb : P = ball (u,v) ε ∩ S := by
      rw [hP, hS, ← ball_prod_same, prod_inter_prod]
    have hPS : P ⊆ S := hPb ▸ inter_subset_right
    have hPg : ∀ p ∈ P, ‖Q p / L - 1‖ < 1/2 ∧ p.1 ≠ p.2 := fun p hp => hεs (hPb ▸ hp)
    have hPpre : IsPreconnected P :=
      (((convex_ball u ε).inter (convex_halfSpace_re_gt 0)).prod
        ((convex_ball v ε).inter (convex_halfSpace_re_gt 0))).isPreconnected
    have hhalf : ∀ p : ℂ, 0 ≤ p.re → p + ((ε/2 : ℝ) : ℂ) ∈ ball p ε ∩ rightHP := by
      intro p hp
      refine ⟨?_, ?_⟩
      · rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · show 0 < (p + ((ε/2 : ℝ) : ℂ)).re
        rw [add_re, ofReal_re]
        linarith [half_pos hε]
    have hsl : ∀ x : ℂ, ‖x - 1‖ ≤ 1/2 → x ∈ slitPlane := by
      intro x hx
      refine Or.inl ?_
      have h1 := (Complex.abs_re_le_norm (x - 1)).trans hx
      rw [sub_re, one_re, abs_le] at h1
      linarith
    have hQc : ContinuousOn Q P := by
      intro p hp
      have hψc : ∀ z ∈ rightHP, ContinuousAt ψ z := fun z hz =>
        ((hd z hz).differentiableAt (hopen.mem_nhds hz)).continuousAt
      refine ContinuousAt.continuousWithinAt ?_
      exact (((hψc _ (hPS hp).1).comp continuousAt_fst).sub
        ((hψc _ (hPS hp).2).comp continuousAt_snd)).div
        (continuousAt_fst.sub continuousAt_snd) (sub_ne_zero.2 (hPg p hp).2)
    set g : ℂ × ℂ → ℝ := fun p => A0 p - (Q p / L).arg with hg
    have hgc : ContinuousOn g P := by
      refine (hA0c.mono hPS).sub fun p hp => ?_
      have h1 : ContinuousWithinAt (fun x => Q x / L) P p := (hQc p hp).div_const L
      exact (Complex.continuousAt_arg (hsl _ (hPg p hp).1.le)).comp_continuousWithinAt
        (f := fun x => Q x / L) h1
    have hgn : ∀ p ∈ P, ∃ n : ℤ, g p - L.arg = n * (2*π) := by
      intro p hp
      have h1 : ArgOf (A0 p) (Q p) := by
        have := hA0a p.1 (hPS hp).1 p.2 (hPS hp).2
        rwa [dd, if_neg (hPg p hp).2] at this
      have hQn : (‖Q p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h1.1
      have h2 : cis (A0 p) = cis ((Q p / L).arg + L.arg) := by
        refine mul_left_cancel₀ hQn (h1.2.symm.trans ?_)
        have h3 := Complex.norm_mul_exp_arg_mul_I (Q p / L)
        have h4 := Complex.norm_mul_exp_arg_mul_I L
        have h5 : (‖Q p‖ : ℂ) = (‖Q p / L‖ : ℂ) * (‖L‖ : ℂ) := by
          rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ hL0]
        show Q p = (‖Q p‖ : ℂ) * Complex.exp ((((Q p / L).arg + L.arg : ℝ) : ℂ) * I)
        rw [h5, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm, h3, h4,
          div_mul_cancel₀ _ hL0]
      have h6 : Complex.exp (((g p - L.arg : ℝ) : ℂ) * I) = 1 := by
        have h7 : g p - L.arg = A0 p - ((Q p / L).arg + L.arg) := by rw [hg]; ring
        rw [h7, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        show cis (A0 p) / cis ((Q p / L).arg + L.arg) = 1
        rw [h2, div_self (show cis ((Q p / L).arg + L.arg) ≠ 0 from Complex.exp_ne_zero _)]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
      refine ⟨n, ?_⟩
      have h8 := congrArg Complex.im hn
      simpa using h8
    set p0 : ℂ × ℂ := (u + ((ε/2 : ℝ) : ℂ), v + ((ε/2 : ℝ) : ℂ)) with hp0
    have hp0P : p0 ∈ P := ⟨hhalf u hu.ge, hhalf v hv⟩
    set c : ℝ := g p0 with hc
    have hrep : ∀ p ∈ P, A0 p = c + (Q p / L).arg := by
      intro p hp
      have h1 : g p - L.arg = g p0 - L.arg :=
        const_of_turns hPpre (hgc.sub continuousOn_const) hgn hp hp0P
      have h2 : g p = c := by linarith
      rw [hg] at h2
      simp only at h2
      linarith
    have hlim : ∀ w : ℂ, w ∈ ball v ε → 0 ≤ w.re → Tendsto ψ (𝓝[rightHP] w) (𝓝 (ψ w)) →
        u ≠ w → B (u,w) = c + (Q (u,w) / L).arg ∧
          Tendsto A0 (𝓝[S] (u,w)) (𝓝 (B (u,w))) := by
      intro w hwv hw htw huw
      have hnb : (𝓝[S] (u,w)).NeBot := by
        apply mem_closure_iff_nhdsWithin_neBot.1
        rw [hS, closure_prod_eq]
        exact ⟨hcl u hu.ge, hcl w hw⟩
      have hPev : ∀ᶠ p in 𝓝[S] (u,w), p ∈ P := by
        rw [hPb]
        refine inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_)) self_mem_nhdsWithin
        rw [← ball_prod_same]
        exact ⟨mem_ball_self hε, hwv⟩
      have h1 := (hQt w htw huw).div_const L
      have h2 : ‖Q (u,w) / L - 1‖ ≤ 1/2 := by
        refine le_of_tendsto (h1.sub_const 1).norm ?_
        filter_upwards [hPev] with p hp
        exact (hPg p hp).1.le
      have h3 : Tendsto A0 (𝓝[S] (u,w)) (𝓝 (c + (Q (u,w) / L).arg)) := by
        have h4 := ((Complex.continuousAt_arg (hsl _ h2)).tendsto.comp h1).const_add c
        refine h4.congr' ?_
        filter_upwards [hPev] with p hp
        exact (hrep p hp).symm
      have h5 : B (u,w) = c + (Q (u,w) / L).arg := by
        rw [hB]
        simp only [if_neg (huS w)]
        exact h3.limUnder_eq
      exact ⟨h5, h5.symm ▸ h3⟩
    have hvv := hlim v (mem_ball_self hε) hv htv huv
    have hBv : B (u,v) = c := by
      rw [hvv.1, ← hL, div_self hL0, Complex.arg_one, add_zero]
    refine ⟨?_, ?_⟩
    · refine hvv.2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (hBS p hp).symm
    · have h1 : Tendsto (fun w => Q (u,w) / L) (𝓝[rightHP] v) (𝓝 1) := by
        have h2 : Tendsto (fun w => Q (u,w)) (𝓝[rightHP] v) (𝓝 L) := by
          have h3 : Tendsto (fun w : ℂ => w) (𝓝[rightHP] v) (𝓝 v) := nhdsWithin_le_nhds
          exact (tendsto_const_nhds.sub htv).div (tendsto_const_nhds.sub h3)
            (sub_ne_zero.2 huv)
        have := h2.div_const L
        rwa [div_self hL0] at this
      have h4 := ((Complex.continuousAt_arg (hsl 1 (by norm_num))).tendsto.comp h1).const_add c
      rw [Complex.arg_one, add_zero, ← hBv] at h4
      refine h4.congr' ?_
      have h5 : ∀ᶠ w in 𝓝[rightHP] v, w ∈ ball v ε :=
        nhdsWithin_le_nhds (ball_mem_nhds v hε)
      have h6 : ∀ᶠ w in 𝓝[rightHP] v, u ≠ w := by
        refine nhdsWithin_le_nhds ?_
        exact (isOpen_ne_fun continuous_const continuous_id).mem_nhds huv
      filter_upwards [h5, h6, self_mem_nhdsWithin] with w hwv huw hwR
      have hwre : 0 < w.re := hwR
      simp only [Function.comp_apply, hBv]
      exact ((hlim w hwv hwre.le (hint w hwR) huw).1).symm
  refine ⟨B, ⟨hA0c.congr hBS, fun z hz w hw => ?_, fun z hz => ?_⟩, fun u hu hne => ?_⟩
  · rw [hBS (z,w) ⟨hz, hw⟩]
    exact hA0a z hz w hw
  · rw [hBS (z,z) ⟨hz, hz⟩]
    exact hA0d z hz
  have htu := hcont u hu hne
  have hkey : ∀ w ∈ rightHP,
      Tendsto B (𝓝[S] (u,w)) (𝓝 (B (u,w))) ∧
      Tendsto (fun z => B (u,z)) (𝓝[rightHP] w) (𝓝 (B (u,w))) := by
    intro w hw
    have hwre : 0 < w.re := hw
    exact key u w hu hwre.le htu (hint w hw) (hsep u hu htu w hw)
  refine ⟨⟨fun w hw => (hkey w hw).2, fun w hw => ?_⟩, fun v hv hnv huv => ?_⟩
  · have h1 : Tendsto (fun z : ℂ => (z, w)) (𝓝[rightHP] u) (𝓝[S] (u,w)) := by
      rw [hS, nhdsWithin_prod_eq]
      refine Tendsto.prodMk tendsto_id (tendsto_const_pure.mono_right ?_)
      exact pure_le_nhdsWithin hw
    exact (hkey w hw).1.comp h1
  · exact key u v hu hv.ge htu (hcont v hv hnv) huv

end Items
end IGBlueprint.Lib.N27_1.Q025
