import IGBlueprint.Lib.N11_4Rdd2Can
import IGBlueprint.Lib.N11_4Rdd2Mid
import IGBlueprint.Lib.N11_3FinVer

/-! # Node 11.4, the arrival of the redrawn chord: the measure part

`dens`: one Borel function which is a logarithmic density of `κ z` to `ν z` at every `z` where the two are comparable.
`pack`: a kernel `κ`, a reference `e` which sees a key only, an ANALYTIC set of good points where the two are comparable, and countably many
analytic relations which keep the key and make `κ` close. Then there are a density and a BOREL set of good points for all of it at once. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdd2

section
variable {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X] [CountablyGenerated X]

/-- **One Borel density** for all points where the two kernels are comparable. -/
theorem dens (κ ν : Kernel Z X) [IsFiniteKernel κ] [IsFiniteKernel ν] {M : ℝ} (hM : 0 ≤ M) :
    ∃ g : Z × X → ℝ, Measurable g ∧ (∀ z, |g z| ≤ M) ∧ ∀ z, Near M (κ z) (ν z) →
      (κ z = weight (ν z) fun x => Real.exp (g (z, x))) ∧ ∀ᵐ x ∂ν z, g (z, x) = lg (κ z) (ν z) x := by
  have mf : Measurable fun q : Z × X => Kernel.rnDeriv κ ν q.1 q.2 := Kernel.measurable_rnDeriv κ ν
  refine ⟨fun q => max (-M) (min M (Real.log (Kernel.rnDeriv κ ν q.1 q.2).toReal)),
    measurable_const.max (measurable_const.min (Real.measurable_log.comp mf.ennreal_toReal)),
    fun q => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun z hz => ?_⟩
  obtain ⟨⟨mg, -, hg⟩, h2, h3⟩ := lg_spec hz
  have me : Measurable fun x => ENNReal.ofReal ((Real.exp ∘ lg (κ z) (ν z)) x) :=
    (Real.measurable_exp.comp mg).ennreal_ofReal
  have e1 : ∀ᵐ x ∂ν z, max (-M) (min M (Real.log (Kernel.rnDeriv κ ν z x).toReal)) = lg (κ z) (ν z) x := by
    have a1 : (κ z).rnDeriv (ν z) =ᵐ[ν z] fun x => ENNReal.ofReal ((Real.exp ∘ lg (κ z) (ν z)) x) := by
      have a2 := Measure.rnDeriv_withDensity (ν z) me
      rwa [show (ν z).withDensity (fun x => ENNReal.ofReal ((Real.exp ∘ lg (κ z) (ν z)) x)) = κ z from hg.symm] at a2
    filter_upwards [a1, Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := ν) (a := z), h2] with x b1 b2 b3
    have b4 := abs_le.1 (h3 x b3)
    rw [b2, b1, Function.comp_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, min_eq_right b4.2, max_eq_right b4.1]
  refine ⟨hg.trans ?_, e1⟩
  unfold weight
  refine withDensity_congr_ae ?_
  filter_upwards [e1] with x hx
  show ENNReal.ofReal (Real.exp _) = ENNReal.ofReal (Real.exp _)
  rw [hx]

end

section
variable {Z K X : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace K] [StandardBorelSpace K]
  [MeasurableSpace X] [StandardBorelSpace X]

/-- A function which is the same at related good points is the same at related points of a Borel set. -/
theorem hull_eq {key : Z → K} (hkey : Measurable key) {G : Set Z} (hG : Ana G) {r : ℕ → Set (Z × Z)} (hr : ∀ j, Ana (r j))
    (h : ∀ j, ∀ x ∈ G, ∀ y ∈ G, (x, y) ∈ r j → key x = key y) :
    ∃ T : Set Z, MeasurableSet T ∧ G ⊆ T ∧ ∀ j, ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ r j → key x = key y := by
  have E := measurableEmbedding_embeddingReal K
  choose T m1 m2 m3 using fun n : ℕ => exists_hull_ana hG (E.measurable.comp hkey) hr
    (ε := fun _ => 1 / ((n : ℝ) + 1)) (fun _ => by positivity) (fun j x hx y hy hxy => by
      show |embeddingReal K (key x) - embeddingReal K (key y)| ≤ _
      rw [h j x hx y hy hxy, sub_self, abs_zero]; positivity)
  refine ⟨⋂ n, T n, MeasurableSet.iInter m1, subset_iInter m2, fun j x hx y hy hxy => E.injective ?_⟩
  have h1 : ∀ n : ℕ, |embeddingReal K (key x) - embeddingReal K (key y)| ≤ 3 * (1 / ((n : ℝ) + 1)) := fun n =>
    m3 n j x (mem_iInter.1 hx n) y (mem_iInter.1 hy n) hxy
  have h2 : Tendsto (fun n : ℕ => 3 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (3 * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3
  rw [mul_zero] at h2
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' h2 h1))

/-- **The density and the good set.** -/
theorem pack {key : Z → K} (hkey : Measurable key) (e : Kernel K X) [IsFiniteKernel e] (κ : Kernel Z X) [IsFiniteKernel κ]
    {M : ℝ} (hM : 0 < M) {G : Set Z} (hG : Ana G) (hn : ∀ z ∈ G, Near M (κ z) (e (key z))) {r : ℕ → Set (Z × Z)}
    (hr : ∀ j, Ana (r j)) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    (h1 : ∀ j, ∀ x ∈ G, ∀ y ∈ G, (x, y) ∈ r j → key x = key y)
    (h2 : ∀ j, ∀ x ∈ G, ∀ y ∈ G, (x, y) ∈ r j → Near (ε j) (κ x) (κ y)) :
    ∃ (g : Z × X → ℝ) (T : Set Z), Measurable g ∧ (∀ z, |g z| ≤ M) ∧ MeasurableSet T ∧ G ⊆ T ∧
      (∀ z ∈ G, κ z = weight (e (key z)) fun x => Real.exp (g (z, x))) ∧
      ∀ j, ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ r j → key x = key y ∧ ∀ᵐ c ∂e (key x), |g (x, c) - g (y, c)| ≤ 3 * ε j := by
  let ν : Kernel Z X := e.comap key hkey
  have νz : ∀ z, ν z = e (key z) := fun z => rfl
  obtain ⟨g₀, m₀, b₀, d₀⟩ := dens κ ν hM.le
  obtain ⟨g, mg, bg, ag, cg⟩ := canon ν g₀ m₀ hM b₀
  -- the values at related good points
  have hc : ∀ j, ∀ x ∈ G, ∀ y ∈ G, (x, y) ∈ r j → ∀ c, |g (x, c) - g (y, c)| ≤ ε j := by
    intro j x hx y hy hxy
    have ek := h1 j x hx y hy hxy
    have ev : ν x = ν y := by rw [νz, νz, ek]
    refine cg x y (ε j) (hε j).le ev ?_
    have n1 : Near M (κ x) (ν x) := hn x hx
    have n2 : Near M (κ y) (ν x) := by rw [ev]; exact hn y hy
    have a2 := (d₀ y (hn y hy)).2
    rw [← ev] at a2
    filter_upwards [(d₀ x (hn x hx)).2, a2, (lg_spec n1).2.1, (lg_spec n2).2.1] with c c1 c2 c3 c4
    rw [c1, c2]
    exact lg_close n2 (h2 j x hx y hy hxy) c ⟨c3, c4⟩
  obtain ⟨T₁, t1, t2, t3⟩ := hull_eq hkey hG hr h1
  -- the hull of the good points together with all arguments of the density
  obtain ⟨T₂, s1, s2, s3⟩ := exists_hull_ana (Z := Z × X) (G := Prod.fst ⁻¹' G) (hG.preimage measurable_fst) mg
    (r := fun j => (fun q : (Z × X) × (Z × X) => (q.1.1, q.2.1)) ⁻¹' r j ∩ {q | q.1.2 = q.2.2})
    (fun j => ((hr j).preimage ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)).ana) hε
    (by
      rintro j ⟨x, c⟩ hx ⟨y, c'⟩ hy ⟨hxy, hcc⟩
      obtain rfl : c = c' := hcc
      exact hc j x hx y hy hxy c)
  refine ⟨g, T₁ ∩ {z | ν z (Prod.mk z ⁻¹' T₂ᶜ) = 0}, mg, bg,
    t1.inter (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left s1.compl) measurable_const), fun z hz => ⟨t2 hz, ?_⟩,
    fun z hz => ?_, fun j x hx y hy hxy => ?_⟩
  · have : Prod.mk z ⁻¹' T₂ᶜ = ∅ := eq_empty_of_forall_notMem fun c hc => hc (s2 hz)
    show ν z _ = 0
    rw [this, measure_empty]
  · refine (d₀ z (hn z hz)).1.trans ?_
    unfold weight
    refine withDensity_congr_ae ?_
    filter_upwards [ag z] with c hc
    show ENNReal.ofReal (Real.exp _) = ENNReal.ofReal (Real.exp _)
    rw [hc]
  · have ek := t3 j x hx.1 y hy.1 hxy
    have ex : ∀ᵐ c ∂ν x, (x, c) ∈ T₂ := ae_iff.2 hx.2
    have ey : ∀ᵐ c ∂ν y, (y, c) ∈ T₂ := ae_iff.2 hy.2
    rw [show ν y = ν x by rw [νz, νz, ek]] at ey
    refine ⟨ek, ?_⟩
    filter_upwards [ex, ey] with c c1 c2
    exact s3 j _ c1 _ c2 ⟨hxy, rfl⟩

end

end IGBlueprint.Lib.N11_4Rdr
