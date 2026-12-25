import IGBlueprint.Lib.N29_12FinUniq
import IGBlueprint.Lib.N29_12FinPath

/-!
# The covering step

A path `exp ∘ Λ` which at each of its times is locally one of the regular lines of a countable
family, at the same logarithm, is piece by piece a piece of one of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- The line predicate passes along a germ at equal logarithms. -/
theorem fl_of_germ {x y : ℝ → ℂ} {t t' : ℝ} (H : Fl hk hG F φ w p h y t')
    (hg : Germ (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) t t')
    (he : x t = y t') : Fl hk hG F φ w p h x t := by
  obtain ⟨L, g, j, s, s', hL, hgd, hf, hx, hlog, hss, hwin, hgm⟩ := H
  refine ⟨L, g, j, s, s', hL, hgd, hf, ?_, ?_, hss, hwin, hg.trans hgm⟩
  · rw [he]; exact hx
  · rw [he]; exact hlog

/-- **A path which is locally a line at every time is covered by the lines.** -/
theorem covered_of_germs (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {ι : Type*}
    (a : ι → OffRay) (u : ι → ℂ) (ha : ∀ i, (a i).continuation p (u i) v h)
    {Λ : ℝ → ℂ} {a₀ s₁ b : ℝ} (ha₀ : a₀ < s₁) (hb : s₁ < b) (hΛ : ContinuousOn Λ (Ioo a₀ b))
    (H : ∀ r ∈ Ico s₁ b, ∃ i, ∃ q : ℝ, 0 < q ∧
      Germ (fun m => Complex.exp (Λ m)) (a i).pos r q ∧ (a i).u q = Λ r)
    {s t : ℝ} (hs : s₁ ≤ s) (hst : s < t) (htb : t < b) :
    ∃ i s' t', 0 < s' ∧ s' < t' ∧
      (a i).piece s' t' = arc (fun m => Complex.exp (Λ m)) s t := by
  obtain ⟨i, q₁, hq₁, hgm, hlog⟩ := H s₁ ⟨le_rfl, hb⟩
  set y : ℝ → ℂ := (a i).u with hy
  have hR := reg_of_cont (hk := hk) (hG := hG) hv hh (ha i)
  rw [← hy] at hR
  have hpos : (a i).pos = fun m => Complex.exp (y m) := rfl
  rw [hpos] at hgm
  obtain ⟨ε, hε, σ, hσ0, hσ⟩ := hgm
  -- the logarithms agree near the first time
  have hJ : Icc (s₁ - ε) (s₁ + ε) ∈ 𝓝 s₁ := Icc_mem_nhds (by linarith) (by linarith)
  have hcσ : ContinuousAt σ s₁ := hσ.cont.continuousAt hJ
  have hyσ : ContinuousAt (fun m => y (σ m)) s₁ := hR.cont.continuousAt.comp hcσ
  have hΛ1 : ContinuousAt Λ s₁ := hΛ.continuousAt (Ioo_mem_nhds ha₀ hb)
  have hnear : ∀ᶠ m in 𝓝 s₁, y (σ m) = Λ m := by
    have h2 : ∀ᶠ m in 𝓝 s₁, y (σ m) - Λ m ∈ Metric.ball (0 : ℂ) 1 := by
      refine (hyσ.sub hΛ1).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
      show y (σ s₁) - Λ s₁ ∈ Metric.ball (0 : ℂ) 1
      rw [hσ0, hlog, sub_self]
      exact Metric.mem_ball_self one_pos
    filter_upwards [h2, hJ] with m hm hmJ
    have he : Complex.exp (y (σ m)) = Complex.exp (Λ m) := hσ.pos m hmJ
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h3 : ‖y (σ m) - Λ m‖ < 1 := mem_ball_zero_iff.1 hm
      have h4 : y (σ m) - Λ m = n * (2 * π * Complex.I) := by rw [hn]; ring
      rw [h4, norm_mul, Complex.norm_intCast] at h3
      have h5 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
        simp [abs_of_pos Real.pi_pos]
      rw [h5] at h3
      nlinarith [Real.pi_gt_three]
    rw [hn, hn0]; simp
  obtain ⟨δ, hδ, hδn⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  rw [Real.closedBall_eq_Icc] at hδn
  -- the path: the first line, then the given path
  obtain ⟨t', htt', ht'b⟩ := exists_between htb
  set B : ℝ := q₁ + (t' - s₁) with hB
  set x : ℝ → ℂ := fun q => if q ≤ q₁ then y q else Λ (s₁ + (q - q₁)) with hx
  have hxl : ∀ q ≤ q₁, x q = y q := fun q hq => ite_eq_left hq
  have hxr : ∀ q, q₁ ≤ q → x q = Λ (s₁ + (q - q₁)) := fun q hq => by
    rcases hq.eq_or_lt with rfl | hlt
    · rw [hxl q₁ le_rfl, sub_self, add_zero]; exact hlog
    · exact ite_eq_right (not_le.2 hlt)
  have hst' : s₁ < t' := lt_of_le_of_lt hs (hst.trans htt')
  have hq₁B : q₁ < B := by rw [hB]; linarith
  have hmemI : ∀ q ∈ Icc q₁ B, s₁ + (q - q₁) ∈ Ioo a₀ b := fun q hq => by
    rw [hB] at hq
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hxc : ContinuousOn x (Icc 0 B) := by
    have h1 : ContinuousOn x (Icc 0 q₁) :=
      hR.cont.continuousOn.congr fun q hq => hxl q hq.2
    have h2 : ContinuousOn x (Icc q₁ B) := by
      refine (hΛ.comp (Continuous.continuousOn (by fun_prop)) hmemI).congr fun q hq => ?_
      exact hxr q hq.1
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hq₁.le hq₁B.le] at h3
  have hGl : ∀ q < q₁, Germ (fun m => Complex.exp (x m)) (fun m => Complex.exp (y m)) q q := by
    intro q hq
    refine ⟨(q₁ - q) / 2, by linarith, id, rfl, continuousOn_id, strictMonoOn_id, fun m hm => ?_⟩
    show Complex.exp (y m) = Complex.exp (x m)
    rw [hxl m (by linarith [hm.2])]
  have hfx : ∀ q ∈ Ioo 0 B, Fl hk hG F φ w p h x q := by
    intro q hq
    rcases lt_trichotomy q q₁ with hlt | heq | hgt
    · exact fl_of_germ (hR.fl q hq.1) (hGl q hlt) (hxl q hlt.le)
    · rw [heq]
      refine fl_of_germ (hR.fl q₁ hq₁) ?_ (hxl q₁ le_rfl)
      set τ : ℝ → ℝ := fun m => if m ≤ q₁ then m else σ (s₁ + (m - q₁)) with hτ
      have hτl : ∀ m ≤ q₁, τ m = m := fun m hm => ite_eq_left hm
      have hτr : ∀ m, q₁ ≤ m → τ m = σ (s₁ + (m - q₁)) := fun m hm => by
        rcases hm.eq_or_lt with rfl | hlt
        · rw [hτl q₁ le_rfl, sub_self, add_zero, hσ0]
        · exact ite_eq_right (not_le.2 hlt)
      set d : ℝ := min δ ε with hd
      have hd0 : 0 < d := lt_min hδ hε
      have hdδ : d ≤ δ := min_le_left _ _
      have hdε : d ≤ ε := min_le_right _ _
      have hin : ∀ m ∈ Icc q₁ (q₁ + d), s₁ + (m - q₁) ∈ Icc (s₁ - ε) (s₁ + ε) := fun m hm =>
        ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hτc : ContinuousOn τ (Icc (q₁ - d) (q₁ + d)) := by
        have h1 : ContinuousOn τ (Icc (q₁ - d) q₁) :=
          continuousOn_id.congr fun m hm => hτl m hm.2
        have h2 : ContinuousOn τ (Icc q₁ (q₁ + d)) := by
          refine (hσ.cont.comp (Continuous.continuousOn (by fun_prop)) hin).congr fun m hm => ?_
          exact hτr m hm.1
        have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h3
      have hτm : StrictMonoOn τ (Icc (q₁ - d) (q₁ + d)) := by
        have h1 : StrictMonoOn τ (Icc (q₁ - d) q₁) := fun m hm n hn hmn => by
          rw [hτl m hm.2, hτl n hn.2]; exact hmn
        have h2 : StrictMonoOn τ (Icc q₁ (q₁ + d)) := fun m hm n hn hmn => by
          rw [hτr m hm.1, hτr n hn.1]
          exact hσ.mono (hin m hm) (hin n hn) (by linarith)
        have h3 := h1.union h2 (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
        rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h3
      refine ⟨d, hd0, τ, hτl q₁ le_rfl, hτc, hτm, fun m hm => ?_⟩
      show Complex.exp (y (τ m)) = Complex.exp (x m)
      rcases le_total m q₁ with hm1 | hm1
      · rw [hτl m hm1, hxl m hm1]
      · have h6 : s₁ + (m - q₁) ∈ Icc (s₁ - δ) (s₁ + δ) :=
          ⟨by linarith, by linarith [hm.2]⟩
        rw [hτr m hm1, hxr m hm1, hδn h6]
    · have hr : s₁ + (q - q₁) ∈ Ico s₁ b :=
        ⟨by linarith, (hmemI q ⟨hgt.le, hq.2.le⟩).2⟩
      obtain ⟨j, q', hq', hgj, hlj⟩ := H _ hr
      have hRj := reg_of_cont (hk := hk) (hG := hG) hv hh (ha j)
      have h1 : Germ (fun m => Complex.exp (x m)) (fun m => Complex.exp (Λ m)) q
          (s₁ + (q - q₁)) := by
        refine ⟨(q - q₁) / 2, by linarith, fun m => s₁ + (m - q₁), rfl,
          Continuous.continuousOn (by fun_prop), fun m _ n _ hmn => by
            show s₁ + (m - q₁) < s₁ + (n - q₁)
            linarith, fun m hm => ?_⟩
        show Complex.exp (Λ (s₁ + (m - q₁))) = Complex.exp (x m)
        rw [hxr m (by linarith [hm.1])]
      exact fl_of_germ (hRj.fl q' hq') (h1.trans hgj) ((hxr q hgt.le).trans hlj.symm)
  have hnl : ∀ r ∈ Icc 0 B, ¬Tendsto (fun r => Complex.exp (y r)) atTop
      (𝓝 (Complex.exp (x r))) := by
    intro r hr
    refine hR.nolim _ ⟨?_, Complex.exp_ne_zero _⟩
    rcases le_or_gt r q₁ with hle | hgt
    · rw [hxl r hle]; exact hR.mem r
    · have hr' : s₁ + (r - q₁) ∈ Ico s₁ b :=
        ⟨by linarith, (hmemI r ⟨hgt.le, hr.2⟩).2⟩
      obtain ⟨j, q', hq', -, hlj⟩ := H _ hr'
      have hRj := reg_of_cont (hk := hk) (hG := hG) hv hh (ha j)
      rw [hxr r hgt.le, ← hlj]
      exact hRj.mem q'
  have hσ₀ : Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) 0 q₁ id :=
    ⟨continuousOn_id, strictMonoOn_id, fun r hr => by
      show Complex.exp (y r) = Complex.exp (x r)
      rw [hxl r hr.2]⟩
  obtain ⟨ψ, hψ0, hψ⟩ := follow_all (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) (p := p)
    (h := h) hxc hR.cont (hxl 0 hq₁.le) hfx hR.fl hnl hq₁ hq₁B.le (σ₀ := id) rfl hσ₀
  -- the piece
  set m₁ : ℝ := q₁ + (s - s₁) with hm₁
  set m₂ : ℝ := q₁ + (t - s₁) with hm₂
  have h12 : m₁ < m₂ := by rw [hm₁, hm₂]; linarith
  have hq1m : q₁ ≤ m₁ := by rw [hm₁]; linarith
  have h2B : m₂ ≤ B := by rw [hm₂, hB]; linarith
  have h1mem : m₁ ∈ Icc 0 B := ⟨hq₁.le.trans hq1m, h12.le.trans h2B⟩
  have h2mem : m₂ ∈ Icc 0 B := ⟨h1mem.1.trans h12.le, h2B⟩
  have hsub : Icc m₁ m₂ ⊆ Icc 0 B := Icc_subset_Icc h1mem.1 h2B
  have h0mem : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, (hq₁.trans hq₁B).le⟩
  have hψ1 : 0 < ψ m₁ := by
    have := hψ.mono h0mem h1mem (hq₁.trans_le hq1m)
    rwa [hψ0] at this
  have hψ12 : ψ m₁ < ψ m₂ := hψ.mono h1mem h2mem h12
  have hcX : Continuous fun r => Complex.exp (y r) := Complex.continuous_exp.comp hR.cont
  have hcx : ContinuousOn (fun r => Complex.exp (x r)) (Icc m₁ m₂) :=
    Complex.continuous_exp.comp_continuousOn (hxc.mono hsub)
  have e1 : arc (fun r => Complex.exp (x r)) m₁ m₂ =
      arc (fun r => Complex.exp (y r)) (ψ m₁) (ψ m₂) :=
    arc_of_fol h12 hcx hcX.continuousOn
      ⟨hψ.cont.mono hsub, hψ.mono.mono hsub, fun r hr => hψ.pos r (hsub hr)⟩
  have hsm : s₁ + (m₁ - q₁) = s := by rw [hm₁]; ring
  have htm : s₁ + (m₂ - q₁) = t := by rw [hm₂]; ring
  have e2 : arc (fun r => Complex.exp (x r)) m₁ m₂ = arc (fun r => Complex.exp (Λ r)) s t := by
    have hcL : ContinuousOn (fun r => Complex.exp (Λ r)) (Icc s t) :=
      Complex.continuous_exp.comp_continuousOn
        (hΛ.mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    have h5 := arc_of_fol (α := fun r => Complex.exp (x r)) (β := fun r => Complex.exp (Λ r))
      (σ := fun m => s₁ + (m - q₁)) h12 hcx (by
        show ContinuousOn _ (Icc (s₁ + (m₁ - q₁)) (s₁ + (m₂ - q₁)))
        rw [hsm, htm]; exact hcL)
      ⟨Continuous.continuousOn (by fun_prop), fun m _ n _ hmn => by
        show s₁ + (m - q₁) < s₁ + (n - q₁)
        linarith, fun r hr => by
        show Complex.exp (Λ (s₁ + (r - q₁))) = Complex.exp (x r)
        rw [hxr r (hq1m.trans hr.1)]⟩
    rw [h5]
    show arc _ (s₁ + (m₁ - q₁)) (s₁ + (m₂ - q₁)) = _
    rw [hsm, htm]
  exact ⟨i, ψ m₁, ψ m₂, hψ1, hψ12, e1.symm.trans e2⟩

end IGBlueprint.PrintedIV.R4A
