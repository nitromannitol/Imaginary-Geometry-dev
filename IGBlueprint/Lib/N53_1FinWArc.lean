import IGBlueprint.Lib.N53_1FinWNom

/-!
# Node 53.1, landing of the arms: arcs in arcs, and following for ever

`arc_in`: an arc inside another arc runs along it, forwards or backwards. `fol_all`: matched arcs of all lengths give one clock. `frontier_off`,
`strand_out`, `near_loop`: the outside of a simple loop near one of its points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N28_2FinPer (outer)

variable {x y z : ℝ → ℂ} {s u p v : ℝ}

/-- **An arc inside an arc.** -/
theorem arc_in (hsu : s < u) (hx : ContinuousOn x (Icc s u)) (xi : InjOn x (Icc s u)) (hy : ContinuousOn y (Icc p v))
    (yi : InjOn y (Icc p v)) (h : x '' Icc s u ⊆ y '' Icc p v) :
    ∃ σ : ℝ → ℝ, MapsTo σ (Icc s u) (Icc p v) ∧ (Fol x y s u σ ∨ Fol x (neg y) s u fun r => -σ r) := by
  have h1 : ∀ r : Icc s u, ∃ q : Icc p v, y q = x r := fun r => by
    obtain ⟨q, hq, h2⟩ := h ⟨r, r.2, rfl⟩
    exact ⟨⟨q, hq⟩, h2⟩
  choose τ hτ using h1
  have hY : IsClosedEmbedding (fun q : Icc p v => y q) :=
    (continuousOn_iff_continuous_domRestrict.1 hy).isClosedEmbedding fun a b hab => Subtype.ext (yi a.2 b.2 hab)
  have hτc : Continuous τ := hY.isEmbedding.continuous_iff.2 (by
    have : (fun q : Icc p v => y q) ∘ τ = fun r : Icc s u => x r := funext hτ
    rw [this]; exact continuousOn_iff_continuous_domRestrict.1 hx)
  let σ : ℝ → ℝ := fun r => τ (projIcc s u hsu.le r)
  have hσ : ∀ r (hr : r ∈ Icc s u), σ r = τ ⟨r, hr⟩ := fun r hr => by simp only [σ]; rw [projIcc_of_mem hsu.le hr]
  have hc : Continuous σ := continuous_subtype_val.comp (hτc.comp continuous_projIcc)
  have hp : ∀ r ∈ Icc s u, y (σ r) = x r := fun r hr => by rw [hσ r hr]; exact hτ _
  have hi : InjOn σ (Icc s u) := fun a ha b hb hab => xi ha hb (by rw [← hp a ha, ← hp b hb, hab])
  refine ⟨σ, fun r hr => by rw [hσ r hr]; exact (τ _).2, ?_⟩
  rcases hc.continuousOn.strictMonoOn_of_injOn_Icc' hsu.le hi with h2 | h2
  · exact Or.inl ⟨hc.continuousOn, h2, hp⟩
  · refine Or.inr ⟨hc.neg.continuousOn, fun a ha b hb hab => neg_lt_neg (h2 ha hb hab), fun r hr => ?_⟩
    show y (- -σ r) = x r
    rw [neg_neg]; exact hp r hr

/-- Matched arcs of all lengths have one clock. -/
theorem fol_all {t : ℝ} (hy : ∀ b, LocArc y b) (h : ∀ B, ∃ σ, σ s = t ∧ Fol x y s B σ) : ∃ σ, σ s = t ∧ ∀ B, Fol x y s B σ := by
  choose G hG0 hG using h
  let R : ℝ → ℝ := fun q => G q q
  have hR : ∀ q, EqOn R (G q) (Icc s q) := fun q r hr =>
    fol_eqOn (fun b _ => hy b) (hG r) ((hG q).mono' le_rfl hr.2) ((hG0 r).trans (hG0 q).symm) ⟨hr.1, le_rfl⟩
  refine ⟨R, hG0 s, fun q => ⟨(hG q).cont.congr (hR q), (hG q).mono.congr (hR q).symm, fun r hr => ?_⟩⟩
  rw [hR q hr]; exact (hG q).pos r hr

theorem frontier_off {C : Set ℂ} (hC : IsClosed C) {q : ℂ} (h : q ∈ closure (outer C)) (h' : q ∉ outer C) : q ∈ C := by
  by_contra hq
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hC.isOpen_compl q hq
  obtain ⟨w, h2, h3⟩ := Metric.mem_closure_iff.1 h ε hε
  exact h' (outer_conn (convex_ball q ε).isPreconnected h1 (by rw [mem_ball, dist_comm]; exact h3) h2 (mem_ball_self hε))

theorem locArc_of_ex (hz : Continuous z) (h : ∀ s, LocArc (ex z) s) (s : ℝ) : LocArc z s :=
  locArc_log (Eventually.of_forall fun _ => hz.continuousAt) (h s)

/-- A simple loop near an inner point is one strand. -/
theorem near_loop (hz : Continuous z) {b c v : ℝ} (hinj : InjOn z (Ico b c)) (he : z b = z c) (hv : v ∈ Ioo b c) {O : Set ℝ} (hO : O ∈ 𝓝 v) :
    ∀ᶠ w in 𝓝 (z v), w ∈ z '' Icc b c → ∃ r ∈ O ∩ Ioo b c, z r = w := by
  obtain ⟨O', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 (inter_mem hO (Ioo_mem_nhds hv.1 hv.2))
  have hcpt : IsCompact (Icc b c \ O') := isCompact_Icc.diff h2
  have h4 : z v ∉ z '' (Icc b c \ O') := by
    rintro ⟨r, ⟨hr, hr'⟩, h⟩
    rcases hr.2.lt_or_eq with h5 | h5
    · rw [hinj ⟨hr.1, h5⟩ ⟨hv.1.le, hv.2⟩ h] at hr'; exact hr' h3
    · rw [h5, ← he] at h
      exact absurd (hinj ⟨le_rfl, hv.1.trans hv.2⟩ ⟨hv.1.le, hv.2⟩ h) hv.1.ne
  filter_upwards [(hcpt.image hz).isClosed.isOpen_compl.mem_nhds h4] with w hw
  rintro ⟨r, hr, rfl⟩
  have h5 : r ∈ O' := by_contra fun h => hw ⟨r, ⟨hr, h⟩, rfl⟩
  exact ⟨r, h1 h5, rfl⟩

/-- **Data at an inner point of a simple loop.** The loop is straight near the point, and each short real piece is on its strand. -/
theorem strand_chart (hz : Continuous z) {b c v : ℝ} (hinj : InjOn z (Ico b c)) (he : z b = z c) (hv : v ∈ Ioo b c) {f : Flattening}
    (hf : f.straight (pass (ex z)) v) {O : Set ℝ} (hO : O ∈ 𝓝 v) :
    ∃ ρ > 0, ∃ κ : ℂ → ℂ, ContinuousOn κ (ball 0 ρ) ∧ (∀ ζ ∈ ball (0 : ℂ) ρ, κ ζ ∈ z '' Icc b c → ζ.im = 0) ∧
      (∀ᶠ w in 𝓝 (z v), f.F (Complex.exp w) ∈ ball (0 : ℂ) ρ ∧ κ (f.F (Complex.exp w)) = w) ∧
      ∀ ζ ∈ ball (0 : ℂ) ρ, ζ.im = 0 → ∃ r ∈ O ∩ Ioo b c, z r = κ ζ := by
  obtain ⟨-, h0, M, hM, hmono, him⟩ := hf
  have h0' : f.F (Complex.exp (z v)) = 0 := h0
  have h1 := near_loop hz hinj he hv hM
  -- a real interval on the strand
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hO (Ioo_mem_nhds hv.1 hv.2)) hM)
  have hI : Icc (v - ε / 2) (v + ε / 2) ⊆ (O ∩ Ioo b c) ∩ M := fun r hr => h2 (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  let g : ℝ → ℝ := fun r => (f.F (ex z r)).re
  have hg : Continuous g := Complex.continuous_re.comp (f.F.continuous.comp (Complex.continuous_exp.comp hz))
  have m0 : v ∈ Icc (v - ε / 2) (v + ε / 2) := ⟨by linarith, by linarith⟩
  have hg0 : g v = 0 := by show (f.F (Complex.exp (z v))).re = 0; rw [h0']; rfl
  obtain ⟨ρ, hρ, κ, k1, k2, k3, k4⟩ := exists_inv h0' h1
  -- the strand is where the local inverse is defined
  have h7 : ∀ᶠ r in 𝓝 v, f.F (Complex.exp (z r)) ∈ ball (0 : ℂ) ρ ∧ κ (f.F (Complex.exp (z r))) = z r := hz.continuousAt.eventually k4
  obtain ⟨δ, hδ, h8⟩ := Metric.eventually_nhds_iff.1 h7
  set δ' := min (δ / 2) (ε / 2) with hδ'
  have hδ0 : 0 < δ' := lt_min (by linarith) (by linarith)
  have d1 : δ' ≤ δ / 2 := min_le_left _ _
  have d2 : δ' ≤ ε / 2 := min_le_right _ _
  have hJ : ∀ r ∈ Icc (v - δ') (v + δ'), r ∈ Icc (v - ε / 2) (v + ε / 2) := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have n1 : v - δ' ∈ Icc (v - δ') (v + δ') := ⟨le_rfl, by linarith⟩
  have n2 : v + δ' ∈ Icc (v - δ') (v + δ') := ⟨by linarith, le_rfl⟩
  have hlo' : g (v - δ') < 0 := hg0 ▸ hmono (hI (hJ _ n1)).2 (hI m0).2 (by linarith)
  have hhi' : 0 < g (v + δ') := hg0 ▸ hmono (hI m0).2 (hI (hJ _ n2)).2 (by linarith)
  obtain ⟨ρ₁, hρ₁, e1, e2, e3⟩ : ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ρ₁ ≤ -g (v - δ') ∧ ρ₁ ≤ g (v + δ') :=
    ⟨min ρ (min (-g (v - δ')) (g (v + δ'))), lt_min hρ (lt_min (by linarith) hhi'), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ₁, hρ₁, κ, k1.mono (ball_subset_ball e1), fun ζ hζ h => ?_, ?_, fun ζ hζ h => ?_⟩
  · have hζ' := ball_subset_ball e1 hζ
    obtain ⟨r, hr, h9⟩ := (k3 ζ hζ').1 h
    have h10 := him r hr.1
    have h11 : f.F (Complex.exp (z r)) = ζ := by rw [h9]; exact (k3 ζ hζ').2
    have h12 : (f.F (Complex.exp (z r))).im = 0 := h10
    rwa [h11] at h12
  · have hG : ContinuousAt (fun w => f.F (Complex.exp w)) (z v) := (f.F.continuous.comp Complex.continuous_exp).continuousAt
    have h9 : ball (0 : ℂ) ρ₁ ∈ 𝓝 (f.F (Complex.exp (z v))) :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by rw [h0', norm_zero]; exact hρ₁))
    filter_upwards [k4, hG.eventually_mem h9] with w h9 h10
    exact ⟨h10, h9.2⟩
  · have h6 := mem_ball_zero_iff.1 hζ
    have h9 : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
    rw [abs_le] at h9
    have h10 : ζ.re ∈ Icc (g (v - δ')) (g (v + δ')) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr, h11⟩ := intermediate_value_Icc (by linarith) hg.continuousOn h10
    have hrI := hI (hJ r hr)
    have h12 : f.F (Complex.exp (z r)) = ζ := Complex.ext h11 ((him r hrI.2).trans h.symm)
    refine ⟨r, hrI.1, ?_⟩
    have h13 := (h8 (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])).2
    rw [h12] at h13; exact h13.symm

end IGBlueprint.Lib.N53_1Fin
