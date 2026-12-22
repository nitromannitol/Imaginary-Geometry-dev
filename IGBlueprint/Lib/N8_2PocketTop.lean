import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N5_2RayGeometry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Updates

/-!
# Node 8.2: top geometry of the incident left pocket, generic part (C1 board draft, not compiled)

PLAN.md R2 and R4.
* `strictMonoOn_Iio_or`: a continuous injective real function on `Iio 0` is strictly monotone or
  strictly antitone there (`Continuous.strictMono_of_inj` after `t ↦ -exp t`).
* `pocketTop_of_boundary`: if a pocket chart of a chord sends every `realPt u`, `u < 0`, to
  `realPt (φ u)` with `φ` strictly increasing from `Iio 0` onto `Iio 0`, then `r ↦ |realInv (-r)|` is
  strictly increasing and positive on `Ioi 0` and tends to `∞`. This is the conclusion of
  `N8_2Root.PocketTop`.
* `boundary_of_middle` (R1, R3): for a middle arc `M` and a witness `q` of `ispec M (-1)`, the chart
  of `q` maps the negative axis onto itself by a strictly increasing `φ`. The ends of the base are
  ends of `M` off the open half, hence `pt 0` and `pole`. The orientation is forced by simplicity,
  and surjectivity follows from the intermediate value theorem.
* `pocketTop_of_middle`: the conclusion of `N8_2Root.PocketTop` for every such witness.
All imports are S08-free; no extraction is needed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N8_2PocketTop
open IGBlueprint IGBlueprint.Lib

theorem strictMonoOn_Iio_or {f : ℝ → ℝ} (hc : ContinuousOn f (Iio 0)) (hi : InjOn f (Iio 0)) :
    StrictMonoOn f (Iio 0) ∨ StrictAntiOn f (Iio 0) := by
  have hmem : ∀ t : ℝ, -Real.exp t ∈ Iio (0 : ℝ) := fun t => by
    simp only [mem_Iio, neg_lt_zero]; exact Real.exp_pos t
  set ψ : ℝ → ℝ := fun t => f (-Real.exp t)
  have hψc : Continuous ψ := hc.comp_continuous Real.continuous_exp.neg hmem
  have hψi : Function.Injective ψ := fun a b h =>
    Real.exp_injective (neg_injective (hi (hmem a) (hmem b) h))
  have hrep : ∀ x ∈ Iio (0 : ℝ), f x = ψ (Real.log (-x)) := fun x hx => by
    simp only [ψ, Real.exp_log (neg_pos.2 hx), neg_neg]
  have hlog : ∀ x ∈ Iio (0 : ℝ), ∀ y ∈ Iio (0 : ℝ), x < y → Real.log (-y) < Real.log (-x) :=
    fun x hx y hy hxy => Real.log_lt_log (neg_pos.2 hy) (neg_lt_neg hxy)
  rcases Continuous.strictMono_of_inj hψc hψi with hm | ha
  · right
    intro x hx y hy hxy
    rw [hrep x hx, hrep y hy]
    exact hm (hlog x hx y hy hxy)
  · left
    intro x hx y hy hxy
    rw [hrep x hx, hrep y hy]
    exact ha (hlog x hx y hy hxy)

/-- **The top geometry from an increasing boundary correspondence on the negative axis.** -/
theorem pocketTop_of_boundary {c : Curve} {p : Pocket} (hp : p.ofChord c) {φ : ℝ → ℝ}
    (hφ : ∀ u < 0, p.chart (realPt u) = realPt (φ u)) (hmono : StrictMonoOn φ (Iio 0))
    (hsurj : SurjOn φ (Iio 0) (Iio 0)) :
    StrictMonoOn (fun r : ℝ => |p.realInv (-r)|) (Ioi 0) ∧
      (∀ r, 0 < r → 0 < |p.realInv (-r)|) ∧
      Tendsto (fun r : ℝ => |p.realInv (-r)|) atTop atTop := by
  -- the preimage of `-r` on the negative axis
  have hpre : ∀ r, 0 < r → ∃ u < 0, φ u = -r ∧ p.realInv (-r) = u := by
    intro r hr
    obtain ⟨u, hu, hφu⟩ := hsurj (show -r ∈ Iio (0 : ℝ) by simpa using hr)
    refine ⟨u, hu, hφu, N6_6.realInv_of_chart hp ?_⟩
    rw [hφ u hu, hφu]
  refine ⟨fun r hr r' hr' hrr' => ?_, fun r hr => ?_, ?_⟩
  · obtain ⟨u, hu, hφu, hinv⟩ := hpre r hr
    obtain ⟨u', hu', hφu', hinv'⟩ := hpre r' hr'
    simp only [hinv, hinv', abs_of_neg hu, abs_of_neg hu']
    -- `φ u' = -r' < -r = φ u`, so `u' < u`
    have : u' < u := by
      by_contra hle
      have := hmono.monotoneOn hu hu' (not_lt.1 hle)
      linarith
    linarith
  · obtain ⟨u, hu, -, hinv⟩ := hpre r hr
    rw [hinv, abs_of_neg hu]; linarith
  · refine tendsto_atTop.2 fun K => ?_
    -- beyond `max 1 (-φ (-(|K| + 1)))`, the preimage lies below `-(|K| + 1)`
    have hK1 : -(|K| + 1) < 0 := by have := abs_nonneg K; linarith
    filter_upwards [eventually_gt_atTop (max 1 (-φ (-(|K| + 1))))] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_max_left _ _) |>.trans hr
    obtain ⟨u, hu, hφu, hinv⟩ := hpre r hr0
    rw [hinv, abs_of_neg hu]
    have hlt : u < -(|K| + 1) := by
      by_contra hle
      have := hmono.monotoneOn hK1 hu (not_lt.1 hle)
      have : -φ (-(|K| + 1)) < r := lt_of_le_of_lt (le_max_right _ _) hr
      linarith
    have := le_abs_self K
    linarith

theorem realPt_notMem_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, he⟩
  have e : z = (x : ℂ) := OnePoint.coe_injective he
  have h : (0 : ℝ) < z.im := hz
  rw [e, Complex.ofReal_im] at h
  exact lt_irrefl _ h

theorem realPt_zero : realPt 0 = pt 0 := by
  show pt ((0 : ℝ) : ℂ) = pt 0
  rw [Complex.ofReal_zero]

/-- A point of a middle arc off the open upper half is one of its two ends. -/
theorem eq_end_of_mem_trace {M : Curve} (hm : Middle M) {z : Sph} (hz : z ∈ M.trace)
    (hh : z ∉ half) : z = pt 0 ∨ z = pole := by
  rcases N5_2.trace_open_or_endpoint M hz with ho | he
  · exact absurd (hm.2.2 ho) hh
  · rcases he with h0 | h1
    · exact Or.inl (h0.trans hm.1.1)
    · exact Or.inr ((show z = M.finish from h1).trans hm.1.2.1)

/-- **The boundary correspondence of the incident left pocket of a middle arc.** -/
theorem boundary_of_middle {M : Curve} (hm : Middle M) {q : Pocket} (hq : N9_8.ispec M (-1) q) :
    ∃ φ : ℝ → ℝ, (∀ u < 0, q.chart (realPt u) = realPt (φ u)) ∧ StrictMonoOn φ (Iio 0) ∧
      SurjOn φ (Iio 0) (Iio 0) := by
  have hside := N9_8.side_left hq
  obtain ⟨⟨h0, h01, h1, -, hchart, hbase, -, -, -, -⟩, -, hm1, -, -⟩ := hq
  have hcont : ContinuousOn q.chart (closure half) := hchart.1.1.2
  have hinj : InjOn q.chart (closure half) := hchart.2
  have hcl : ∀ u : ℝ, realPt u ∈ closure half := N9_8.realPt_mem_closure_half
  have hcr : Continuous realPt := N19_2.continuous_realPt
  have hpt0 : pt 0 ∈ closure half := by rw [← realPt_zero]; exact hcl 0
  have hpole : pole ∈ closure half := N17_2Chart.pole_mem
  have hne : pt 0 ≠ pole := OnePoint.coe_ne_infty _
  have hm1' : q.chart (realPt (-1)) = realPt (-1) := by rw [hside] at hm1; exact hm1
  -- R1: the chart maps the negative axis into itself
  have hB : ∀ u < 0, ∃ x < 0, q.chart (realPt u) = realPt x := by
    intro u hu
    have hr : realPt u ∈ q.side.physicalRay := by
      rw [hside]
      exact ⟨u, show (0 : ℝ) < -1 * u by linarith, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hbase (show q.chart (realPt u) ∈ q.chart '' q.side.physicalRay from
      ⟨realPt u, hr, rfl⟩)
    rw [hside] at hx
    have hx' : (0 : ℝ) < -1 * x := hx
    exact ⟨x, by linarith, hxe.symm⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun u => (value (q.chart (realPt u))).re := ⟨_, rfl⟩
  have hφx : ∀ u x : ℝ, q.chart (realPt u) = realPt x → φ u = x := by
    intro u x h
    rw [hφdef]
    show (value (q.chart (realPt u))).re = x
    rw [h]
    rfl
  have hφ : ∀ u < 0, q.chart (realPt u) = realPt (φ u) := by
    intro u hu
    obtain ⟨x, -, hx⟩ := hB u hu
    rw [hx, hφx u x hx]
  have hφneg : ∀ u < 0, φ u < 0 := by
    intro u hu
    obtain ⟨x, hx, he⟩ := hB u hu
    rw [hφx u x he]
    exact hx
  have hφc : ContinuousOn φ (Iio 0) := by
    intro u hu
    obtain ⟨x, -, hx⟩ := hB u hu
    have h1 : ContinuousWithinAt (fun v : ℝ => q.chart (realPt v)) (Iio 0) u :=
      (hcont (realPt u) (hcl u)).comp hcr.continuousWithinAt (fun v _ => hcl v)
    have h2 : ContinuousAt (fun p : Sph => (value p).re) (q.chart (realPt u)) := by
      rw [hx]
      exact Complex.continuous_re.continuousAt.comp
        (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))
    rw [hφdef]
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => q.chart (realPt v)) (x := u) h2 h1
  have hφi : InjOn φ (Iio 0) := by
    intro u hu v hv he
    have h : q.chart (realPt u) = q.chart (realPt v) := by rw [hφ u hu, hφ v hv, he]
    exact Complex.ofReal_injective (OnePoint.coe_injective (hinj (hcl u) (hcl v) h))
  -- R3: the two ends of the base
  have ht0 : Tendsto (fun u : ℝ => q.chart (realPt u)) (𝓝[<] 0) (𝓝 (q.chart (pt 0))) := by
    have h : Tendsto realPt (𝓝[<] (0 : ℝ)) (𝓝[closure half] (pt 0)) := by
      rw [← realPt_zero]
      exact tendsto_nhdsWithin_iff.2 ⟨(hcr.tendsto 0).mono_left nhdsWithin_le_nhds,
        Eventually.of_forall hcl⟩
    exact (hcont (pt 0) hpt0).tendsto.comp h
  have htb : Tendsto (fun u : ℝ => q.chart (realPt u)) atBot (𝓝 (q.chart pole)) := by
    have ht1 : Tendsto realPt atBot (𝓝 pole) := by
      show Tendsto (fun x : ℝ => pt (x : ℂ)) atBot (𝓝 pole)
      apply N1_1.tendsto_pole_of_norm
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop
    exact (hcont pole hpole).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht1, Eventually.of_forall hcl⟩)
  have hoff : ∀ {l : Filter ℝ} {z : Sph}, l.NeBot →
      Tendsto (fun u : ℝ => q.chart (realPt u)) l (𝓝 z) → (∀ᶠ u in l, u < 0) → z ∉ half := by
    intro l z hl ht hneg hz
    haveI := hl
    obtain ⟨u, hu, hzu⟩ := (hneg.and (ht.eventually (N1_1.isOpen_half.mem_nhds hz))).exists
    obtain ⟨x, -, hx⟩ := hB u hu
    refine realPt_notMem_half x ?_
    rw [← hx]
    exact hzu
  have hneg0 : ∀ᶠ u in 𝓝[<] (0 : ℝ), u < 0 := eventually_mem_nhdsWithin
  have hz0 : q.chart (pt 0) ∉ half := hoff (l := 𝓝[<] (0 : ℝ)) inferInstance ht0 hneg0
  have hzp : q.chart pole ∉ half := hoff (l := atBot) inferInstance htb (eventually_lt_atBot 0)
  have hmem0 : q.chart (pt 0) ∈ M.trace := by
    rw [hchart.1.2.1]; exact N9_8.run_mem_trace M q.first
  have hmemp : q.chart pole ∈ M.trace := by
    rw [hchart.1.2.2]; exact N9_8.run_mem_trace M q.last
  have hc0 : q.chart (pt 0) = pt 0 := by
    rcases eq_end_of_mem_trace hm hmem0 hz0 with h | h
    · exact h
    · exfalso
      -- `M.run q.first = pole = M.run 1`, so `q.first = 1 < q.last ≤ 1`
      have e : M.run q.first = M.run 1 := by
        rw [← hchart.1.2.1, h]
        exact hm.1.2.1.symm
      have := hm.2.1 ⟨h0, by linarith⟩ ⟨zero_le_one, le_rfl⟩ e
      linarith
  have hcp : q.chart pole = pole := by
    rcases eq_end_of_mem_trace hm hmemp hzp with h | h
    · exact absurd (hinj hpole hpt0 (h.trans hc0.symm)) (Ne.symm hne)
    · exact h
  -- the boundary function at the two ends
  have hφ0 : Tendsto φ (𝓝[<] 0) (𝓝 0) := by
    rw [hc0] at ht0
    have h : Tendsto (fun u : ℝ => (value (q.chart (realPt u))).re) (𝓝[<] 0)
        (𝓝 (value (pt 0)).re) :=
      (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hne)).tendsto.comp ht0
    rw [hφdef]
    exact h
  have hφb : Tendsto φ atBot atBot := by
    rw [hcp] at htb
    have h1 : Tendsto (fun u : ℝ => pt ((φ u : ℝ) : ℂ)) atBot (𝓝 pole) := by
      refine htb.congr' ?_
      filter_upwards [eventually_lt_atBot 0] with u hu
      exact hφ u hu
    have h2 : Tendsto (fun u : ℝ => ((φ u : ℝ) : ℂ)) atBot
        (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 h1
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    have h3 : Tendsto (fun u => |φ u|) atBot atTop := by
      refine (tendsto_norm_cocompact_atTop.comp h2).congr fun u => ?_
      simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
    refine tendsto_atBot.2 fun K => ?_
    filter_upwards [h3.eventually_ge_atTop (-K), eventually_lt_atBot 0] with u hu hu0
    rw [abs_of_neg (hφneg u hu0)] at hu
    linarith
  have hsurj : SurjOn φ (Iio 0) (Iio 0) := by
    intro v hv
    have hv' : v < 0 := hv
    obtain ⟨a, ha, ha0⟩ := ((hφb.eventually_lt_atBot v).and (eventually_lt_atBot 0)).exists
    obtain ⟨b, hb, hb0⟩ := ((hφ0.eventually (lt_mem_nhds hv')).and hneg0).exists
    exact (isPreconnected_Iio.image φ hφc).Icc_subset ⟨a, ha0, rfl⟩ ⟨b, hb0, rfl⟩ ⟨ha.le, hb.le⟩
  -- orientation: `φ (-1) = -1` and `φ → 0` at `0⁻`
  have hφm1 : φ (-1) = -1 := hφx (-1) (-1) hm1'
  rcases strictMonoOn_Iio_or hφc hφi with hmono | hanti
  · exact ⟨φ, hφ, hmono, hsurj⟩
  · exfalso
    have hI : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Ioo (-1) 0 := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨u, hu, hu1⟩ :=
      ((hφ0.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).and hI).exists
    have := hanti (show (-1 : ℝ) ∈ Iio 0 by norm_num) hu1.2 hu1.1
    linarith

/-- **`PocketTop` for every witness of the incident left pocket of a middle arc.** -/
theorem pocketTop_of_middle {M : Curve} (hm : Middle M) {q : Pocket} (hq : N9_8.ispec M (-1) q) :
    StrictMonoOn (fun r : ℝ => |q.realInv (-r)|) (Ioi 0) ∧
      (∀ r, 0 < r → 0 < |q.realInv (-r)|) ∧
      Tendsto (fun r : ℝ => |q.realInv (-r)|) atTop atTop := by
  obtain ⟨φ, hφ, hmono, hsurj⟩ := boundary_of_middle hm hq
  exact pocketTop_of_boundary hq.1 hφ hmono hsurj

end IGBlueprint.Lib.N8_2PocketTop
