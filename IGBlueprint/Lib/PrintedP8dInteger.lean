import IGBlueprint.Lib.PrintedP8dPair
import IGBlueprint.Lib.PrintedP8dArg
import IGBlueprint.Lib.N27_5_FreshBuffer
import IGBlueprint.Lib.N29_12FinTest

/-!
# The two contact rules for the conic lines: one integer for the line off the singularity

One integer `j` fixes the heights of the line from `exp u` in such a way that, around every positive
time, it has the heights of a seed flow of a disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.PrintedP8d

/-- A rational disc around a point of the domain, with the number of a given logarithm. -/
theorem exists_lab_log {U : Window} {w : ℂ} (hx : Complex.exp w ∈ points U \ {0}) :
    ∃ L : Lab, L.ok U ∧ Complex.exp w ∈ points L.win ∧ L.sh.log (Complex.exp w) = w := by
  set x := Complex.exp w with hxd
  have hO : IsOpen (points U \ {0}) := U.isOpen.sdiff isClosed_singleton
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
  have h0 : (0 : ℂ) ∉ Metric.ball x ε := fun h => (hball h).2 rfl
  have hN : ballWin x ε ≤ U := fun v hv => by
    have hv' : v ∈ points (ballWin x ε) := hv
    rw [points_ball] at hv'; exact (hball hv').1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp w = Complex.exp (Complex.log x) by rw [Complex.exp_log hx.2])
  have hl := discSheet_over hε h0 n
  have hmem : x ∈ points (ballWin x ε) := by rw [points_ball]; exact Metric.mem_ball_self hε
  obtain ⟨L, hL, hxL, hEq⟩ := IGBlueprint.Lib.N29_12Fin.exists_lab (N := ballWin x ε)
    (l := discSheet 0 x n) rfl hl hmem hx.2
  refine ⟨L, hL.mono hN, hxL, (hEq hxL).symm.trans ?_⟩
  show Complex.log (x - 0) + Complex.log ((x - 0) / (x - 0)) + fullTurn * (n : ℂ) * Complex.I = w
  rw [sub_zero, div_self hx.2, Complex.log_one, add_zero, hn]
  unfold fullTurn; push_cast; ring

/-- The times around a fresh time are fresh. -/
theorem eventually_fresh {a : Passage} {t : ℝ} (hf : a.fresh t) : ∀ᶠ r in 𝓝 t, a.fresh r := by
  obtain ⟨u, v, hut, htv, hI, hc, hinj, hiso⟩ := IGBlueprint.Lib.N27_5.fresh_buffer hf
  filter_upwards [Ioo_mem_nhds hut htv] with r hr
  obtain ⟨hloc, hmem, hN⟩ := hiso r (Ioo_subset_Icc_self hr)
  refine ⟨hloc, ⟨hmem.1, mem_Iic.2 le_rfl⟩, fun N hNr hc => hN N hNr (closure_mono ?_ hc)⟩
  exact image_mono fun y hy => ⟨⟨hy.1.1, mem_Iic.2 (le_trans (mem_Iic.1 hy.1.2) hr.2.le)⟩, hy.2⟩

theorem off_integer {W : Type} [MeasurableSpace W] {J : Measure W} {b : Background} {p : Seed}
    (u : ℂ) (v : ℝ) {h : W → Fld b.U} {V : Lab → Window} {z : Lab → ℕ → ℂ}
    {Λ : ∀ L, Measure (Std (V L))} {Y : ∀ L, W → Std (V L)} (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    (H : DiskSeeds J b p (v / (sd p.q).σ) h V z Λ Y) :
    ∀ᵐ w ∂J, ∃ j : ℤ,
      let F := offGraph b p u v (h w)
      let B : Passage := { F.passage with offset := -v + j * period p.q }
      IsPath B ∧ ∀ t > 0, ∃ L : Lab, L.ok b.U ∧ Complex.exp (F.u t) ∈ points L.win ∧
        L.sh.log (Complex.exp (F.u t)) = F.u t ∧
        ∃ (i : ℕ) (t' : ℝ), SeedChart F p.q (v / (sd p.q).σ) (z L i) (Y L w) i t t' ∧
          Arg.Near B (seedLine p.q (v / (sd p.q).σ) (z L i) (Y L w) i 0) p.q t t' := by
  classical
  have := H.prob
  have hf := flowing_of hp hk
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := frozen27_5
  obtain ⟨hG, ⟨F₀, hF₀⟩, -⟩ := graph28_3 h27 h28 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  have hχ : chi p.q ≠ 0 := hσ
  set φ := v / (sd p.q).σ with hφ
  have hφσ : -φ * (sd p.q).σ = -v := by
    rw [neg_mul, hφ, div_mul_cancel₀ v hσ]
  have h1 := off_flow b p u v hp hk hb h₀ hu hf hG F₀ hF₀
  rw [← H.law.2] at h1
  have h2 := ae_of_ae_map H.law.1 h1
  filter_upwards [h2, off_chart u v hp hk hb h₀ hu H, diskSeeds_isPath hp hk H,
    diskSeeds_rule hp hk hb H H] with w hw hch hpath hrule
  set F := offGraph b p u v (h w) with hF
  -- a disc and a chart around every positive time
  have hex : ∀ t > 0, ∃ L : Lab, L.ok b.U ∧ Complex.exp (F.u t) ∈ points L.win ∧
      L.sh.log (Complex.exp (F.u t)) = F.u t ∧
      ∃ (i : ℕ) (t' : ℝ), SeedChart F p.q φ (z L i) (Y L w) i t t' := by
    intro t ht
    have hx : Complex.exp (F.u t) ∈ points b.U \ {0} := hw.2.1 ⟨t, rfl⟩
    obtain ⟨L, hL, hxL, hlog⟩ := exists_lab_log hx
    exact ⟨L, hL, hxL, hlog, hch L hL t ht hxL hlog⟩
  -- the charts
  let I := { d : Lab × ℕ × ℝ × ℝ × (ℝ → ℝ) // d.1.ok b.U ∧
    Arg.Chart F.passage p.q (-v) (seedLine p.q φ (z d.1 d.2.1) (Y d.1 w) d.2.1 0)
      d.2.2.1 d.2.2.2.1 d.2.2.2.2 ∧
    ∀ r ∈ Ioo d.2.2.1 d.2.2.2.1,
      Complex.exp (F.u r) ∈ points d.1.win ∧ d.1.sh.log (Complex.exp (F.u r)) = F.u r ∧
      (seedLine p.q φ (z d.1 d.2.1) (Y d.1 w) d.2.1 0).fresh (d.2.2.2.2 r) }
  have hchart : ∀ t > 0, ∀ L : Lab, L.ok b.U → Complex.exp (F.u t) ∈ points L.win →
      L.sh.log (Complex.exp (F.u t)) = F.u t → ∀ (i : ℕ) (t' : ℝ),
      SeedChart F p.q φ (z L i) (Y L w) i t t' →
      ∃ d : I, d.1.1 = L ∧ d.1.2.1 = i ∧ t ∈ Ioo d.1.2.2.1 d.1.2.2.2.1 ∧ d.1.2.2.2.2 t = t' := by
    intro t ht L hL hxL hlog i t' hS
    set c := seedLine p.q φ (z L i) (Y L w) i 0 with hc
    have pc : IsPath c := hpath L hL i 0
    have ho : c.offset = -v + (0 : ℤ) * period p.q := by
      show -φ * (sd p.q).σ - ((0 : ℤ) : ℝ) * (sd p.q).r = _
      rw [hφσ]; simp
    obtain ⟨x, y, σ, hC, htm, hσt⟩ := Arg.chart_of_germ (F := F.passage) ht pc hS.time hS.germ ho
    have hopen : ∀ᶠ r in 𝓝 t, r ∈ Ioo x y ∧ Complex.exp (F.u r) ∈ points L.win ∧
        L.sh.log (Complex.exp (F.u r)) = F.u r ∧ c.fresh (σ r) := by
      have hcu : ContinuousAt F.u t := hw.1.continuousAt
      have hce : ContinuousAt (fun r => Complex.exp (F.u r)) t :=
        Complex.continuous_exp.continuousAt.comp hcu
      have e1 : ∀ᶠ r in 𝓝 t, Complex.exp (F.u r) ∈ points L.win :=
        hce.preimage_mem_nhds (L.win.isOpen.mem_nhds hxL)
      have e2 : ∀ᶠ r in 𝓝 t, L.sh.log (Complex.exp (F.u r)) = F.u r := by
        have hlc : ContinuousAt L.sh.log (Complex.exp (F.u t)) :=
          (hL.over.1.differentiableAt (L.win.isOpen.mem_nhds hxL)).continuousAt
        have hd : ContinuousAt (fun r => L.sh.log (Complex.exp (F.u r)) - F.u r) t :=
          (show ContinuousAt (fun r => L.sh.log (Complex.exp (F.u r))) t from
            Filter.Tendsto.comp hlc hce).sub hcu
        have hsmall : ∀ᶠ r in 𝓝 t, ‖L.sh.log (Complex.exp (F.u r)) - F.u r‖ < π := by
          have := hd.norm
          refine this.eventually (Iio_mem_nhds ?_)
          show ‖L.sh.log (Complex.exp (F.u t)) - F.u t‖ < π
          rw [hlog, sub_self, norm_zero]; exact Real.pi_pos
        filter_upwards [e1, hsmall] with r hr hs
        have he : Complex.exp (L.sh.log (Complex.exp (F.u r)) - F.u r) = 1 := by
          rw [Complex.exp_sub, hL.over.2 _ hr]
          show (Complex.exp (F.u r) - 0) / _ = 1
          rw [sub_zero, div_self (Complex.exp_ne_zero _)]
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
        have hn0 : n = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h3 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
            rw [norm_mul, Complex.norm_intCast]
            simp [abs_of_pos Real.pi_pos]
          rw [hn, h3] at hs
          nlinarith [Real.pi_pos]
        rw [hn0] at hn
        simpa [sub_eq_zero] using hn
      have e3 : ∀ᶠ r in 𝓝 t, c.fresh (σ r) := by
        have hcσ : ContinuousAt σ t :=
          hC.cont.continuousAt (Ioo_mem_nhds htm.1 htm.2)
        have hfr : c.fresh t' := hS.fresh
        have := eventually_fresh hfr
        rw [← hσt] at this
        exact hcσ.tendsto.eventually this
      filter_upwards [Ioo_mem_nhds htm.1 htm.2, e1, e2, e3] with r a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4⟩
    obtain ⟨x', y', hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hopen
    have hx0 : max x x' < t := max_lt htm.1 hmem.1
    have hy0 : t < min y y' := lt_min htm.2 hmem.2
    have hI : Ioo (max x x') (min y y') ⊆ Ioo x y :=
      Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    refine ⟨⟨(L, i, max x x', min y y', σ), hL, ⟨hC.start.trans (le_max_left _ _), pc,
      hC.cont.mono hI, hC.mono.mono hI, hC.maps.mono_left hI, fun r hr => hC.pos r (hI hr),
      hC.whole⟩, fun r hr => ?_⟩, rfl, rfl, ⟨hx0, hy0⟩, hσt⟩
    exact (hsub (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hr)).2
  have hcov : ∀ t, 0 < t → ∃ d : I, t ∈ Ioo d.1.2.2.1 d.1.2.2.2.1 := by
    intro t ht
    obtain ⟨L, hL, hxL, hlog, i, t', hS⟩ := hex t ht
    obtain ⟨d, -, -, hd, -⟩ := hchart t ht L hL hxL hlog i t' hS
    exact ⟨d, hd⟩
  have hag : ∀ d e : I, ∀ r, r ∈ Ioo d.1.2.2.1 d.1.2.2.2.1 → r ∈ Ioo e.1.2.2.1 e.1.2.2.2.1 →
      (seedLine p.q φ (z d.1.1 d.1.2.1) (Y d.1.1 w) d.1.2.1 0).sameIn
        (seedLine p.q φ (z e.1.1 e.1.2.1) (Y e.1.1 w) e.1.2.1 0)
        (d.1.2.2.2.2 r) (e.1.2.2.2.2 r) →
      (seedLine p.q φ (z d.1.1 d.1.2.1) (Y d.1.1 w) d.1.2.1 0).matchedIn
        (seedLine p.q φ (z e.1.1 e.1.2.1) (Y e.1.1 w) e.1.2.1 0) p.q
        (d.1.2.2.2.2 r) (e.1.2.2.2.2 r) := by
    intro d e r hr hr' hsame
    obtain ⟨hL, hC, hd⟩ := d.2
    obtain ⟨hL', hC', he⟩ := e.2
    obtain ⟨a1, a2, a3⟩ := hd r hr
    obtain ⟨b1, b2, b3⟩ := he r hr'
    set c := seedLine p.q φ (z d.1.1 d.1.2.1) (Y d.1.1 w) d.1.2.1 0 with hc
    set c' := seedLine p.q φ (z e.1.1 e.1.2.1) (Y e.1.1 w) e.1.2.1 0 with hc'
    have p1 : c.pos (d.1.2.2.2.2 r) = Complex.exp (F.u r) := hC.pos r hr
    have p2 : c'.pos (e.1.2.2.2.2 r) = Complex.exp (F.u r) := hC'.pos r hr'
    have hfr : c.freshAt c' (d.1.2.2.2.2 r) (e.1.2.2.2.2 r) := ⟨a3, b3, p1.trans p2.symm⟩
    have hlog : e.1.1.sh.log (c.pos (d.1.2.2.2.2 r))
        = deck 0 (d.1.1.sh.log (c.pos (d.1.2.2.2.2 r))) := by
      rw [p1, a2, b2]; simp [deck]
    have M := hrule d.1.1 e.1.1 hL hL' d.1.2.1 e.1.2.1 0 _ _ hfr (p1 ▸ a1) (p1 ▸ b1) hlog
    have e0 : ({ c with offset := c.offset - ((0 : ℤ) : ℝ) * (p.r - period p.q) } : Passage) = c := by
      obtain ⟨I, pos, arg, off⟩ := c
      simp
    rw [e0] at M
    exact (M.1 hsame).1
  obtain ⟨hP, j, hj⟩ := Arg.off_align F hχ (ι := I) (k := p.q) (h0 := -v)
    (fun d => seedLine p.q φ (z d.1.1 d.1.2.1) (Y d.1.1 w) d.1.2.1 0)
    (fun d => d.1.2.2.1) (fun d => d.1.2.2.2.1) (fun d => d.1.2.2.2.2)
    (fun d => d.2.2.1) hcov hag
  refine ⟨j, ⟨hP.ord, hP.arc⟩, fun t ht => ?_⟩
  obtain ⟨L, hL, hxL, hlog, i, t', hS⟩ := hex t ht
  obtain ⟨d, e1, e2, hd, e3⟩ := hchart t ht L hL hxL hlog i t' hS
  refine ⟨L, hL, hxL, hlog, i, t', hS, ?_⟩
  have := hj d t hd
  rwa [e1, e2, e3] at this

end IGBlueprint.PrintedIV.P8d
