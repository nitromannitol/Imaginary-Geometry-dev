import IGBlueprint.Lib.N46_3FinRdXLbk

/-!
# Node 46.3, `ReadStep`: the arms have their heights in the logarithmic plane

`ae_sea`: the rays of one angle from the rational seeds have heights and side charts at every visit. `arm_lbk`: a path of the logarithmic plane whose
image follows such rays has the heights `Lbk` at every time, up to a multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N66_1Fin (reoff reoff_chart Sided Seat ray_seat pair_ball pair_ball' carries_ex sided_carry cont_inv)

/-- Heights and side charts at every visit of the rays of angle `φ` from the rational seeds. -/
def Sea (k : ℝ) (F : WPField (sd k).r → PlaneRay) (φ : ℝ) (g : PlaneField) : Prop :=
  ∀ i, ∃ l : Passage, IsPath l ∧ l.I = univ ∧ l.pos = ln F φ (rs i) g ∧ l.offset = -φ * (sd k).σ ∧ ∀ s, Seat k g l s

theorem ae_sea {k : ℝ} {F : WPField (sd k).r → PlaneRay} (hk : flowing k) (hF : PlaneVersion (sd k) F) (φ : ℝ) : ∀ᵐ g ∂plaw (sd k), Sea k F φ g := by
  have hprob := isProb_plaw (good hk)
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF φ (rs i)
  have hf : SameField (.plane (sd k).r) k (plaw (sd k)) rs (fun _ => φ) id (fun h i => S i h) :=
    ⟨hk, fits_plane hk, hprob, ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
  filter_upwards [ray_seat hf, ae_all_iff.2 hS', ae_all_iff.2 fun i => ae_ray hk hF φ (rs i)] with h h1 h3 h4 i
  obtain ⟨j, hj⟩ := h3 i
  have h5 := (h1 i).2
  change ∀ s ∈ (Passage.fromRay ⊤ (rs i) (S i h) (sd k) φ 0).I, Seat k h (Passage.fromRay ⊤ (rs i) (S i h) (sd k) φ 0) s at h5
  rw [hj] at h5
  refine ⟨_, (h4 i).isPath, (h4 i).dom, funext (h4 i).pos_eq, ?_, fun s => h5 s (by rw [(h4 i).dom]; trivial)⟩
  show -φ * (sd k).σ - ((0 : ℤ) : ℝ) * (sd k).r = _
  rw [Int.cast_zero, zero_mul, sub_zero]

/-- The derivative argument of the exponential map. -/
theorem lift_im (S : Set ℂ) : Lift S Complex.exp Complex.im := by
  refine ⟨Complex.continuous_im.continuousOn, fun z _ => ?_⟩
  rw [Complex.deriv_exp]
  refine ⟨Complex.exp_ne_zero z, ?_⟩
  unfold cis
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- The sheet gives back the logarithm near a point. -/
theorem sheet_near {L : Lab} (hL : L.ok ⊤) {z₀ : ℂ} (h0 : Complex.exp z₀ ∈ points L.win) (he : L.sh.log (Complex.exp z₀) = z₀) :
    ∃ R > 0, ∀ z ∈ ball z₀ R, Complex.exp z ∈ points L.win ∧ L.sh.log (Complex.exp z) = z := by
  have h1 : ∀ᶠ z in 𝓝 z₀, Complex.exp z ∈ points L.win := Complex.continuous_exp.continuousAt (L.win.isOpen.mem_nhds h0)
  have h2 : ContinuousAt (fun z => L.sh.log (Complex.exp z) - z) z₀ :=
    (ContinuousAt.comp (g := L.sh.log) (hL.over.1.differentiableAt (L.win.isOpen.mem_nhds h0)).continuousAt Complex.continuous_exp.continuousAt).sub continuousAt_id
  have h3 : ∀ᶠ z in 𝓝 z₀, L.sh.log (Complex.exp z) - z ∈ ball (0 : ℂ) 1 := h2 (by
    show ball (0 : ℂ) 1 ∈ 𝓝 (L.sh.log (Complex.exp z₀) - z₀)
    rw [he, sub_self]; exact ball_mem_nhds _ one_pos)
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h3)
  refine ⟨R, hR, fun z hz => ?_⟩
  obtain ⟨r1, r2⟩ := h (mem_ball.1 hz)
  refine ⟨r1, ?_⟩
  have h4 : Complex.exp (L.sh.log (Complex.exp z)) = Complex.exp z := by
    rw [hL.over.2 _ r1]; exact sub_zero _
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
  have h5 : L.sh.log (Complex.exp z) - z = n * (2 * π * Complex.I) := by rw [hn]; ring
  rw [h5, mem_ball_zero_iff] at r2
  have h6 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_two,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
  rw [h6] at r2
  have hn0 : n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_gt_three]
  rw [hn0] at h5
  simpa [sub_eq_zero] using h5

theorem Carries.reoff {k c : ℝ} {V : Set ℂ} {f : ℂ → ℂ} {D : ℂ → ℂ → ℝ} {a v : Passage} {I : Set ℝ} {t : ℝ → ℝ} (C : Carries k c V f D a v I t)
    (d : ℝ) : Carries k c V f D (reoff a (a.offset + d)) (reoff v (v.offset + d)) I t :=
  ⟨C.sub, C.maps, C.mono, C.cont, C.pos, fun r hr w hw hrw => by
    have := C.arg r hr w hw hrw
    show a.offset + d + c + chi k * a.arg r w = v.offset + d + chi k * (v.arg (t r) (t w) + D (v.pos (t r)) (v.pos (t w)))
    linarith⟩

variable {p : Seed} {T : PlaneField} {b : Passage} {t φ : ℝ} {w : ℂ} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}

/-- Every disc carries a good plane field with heights. -/
def Gs (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ) (T : PlaneField) : Prop :=
  ∀ L : Lab, L.ok ⊤ → ∃ g, (Gd hk hG F φ w g ∧ Sea p.q F φ g) ∧ Fits p.q p T L g

/-- **The heights of an arm in the logarithmic plane.** -/
theorem arm_lbk (hh : Fl (U := ⊤) hk hG F φ w p T b.pos t) (hQ : Gs hk hG F φ w T) (hb : b.localArc t) :
    ∃ n : ℤ, ∀ᶠ r in 𝓝 t, Lbk p T (reoff b (-φ * (sd p.q).σ + n * (2 * π * chi p.q))) r ∧ Sided univ b r := by
  obtain ⟨L, -, -, -, -, hL, -, -, hx, hlog, -, -, -⟩ := id hh
  obtain ⟨g, ⟨hg, hs⟩, m, hf⟩ := hQ L hL
  obtain ⟨j, v, v', -, -, G, -⟩ := hh.chart hL hg ⟨m, hf⟩ hx hlog one_pos
  obtain ⟨l, hl, lI, lp, lo, S⟩ := hs j
  rw [← lp] at G
  replace S := S v
  obtain ⟨R, hR, hB⟩ := sheet_near hL hx hlog
  have bi : InjOn Complex.exp (ball (b.pos t) R) := fun z hz z' hz' e => by rw [← (hB z hz).2, ← (hB z' hz').2, e]
  obtain ⟨D, hT, hTd⟩ := pair_ball' hR Complex.differentiable_exp.differentiableOn bi (lift_im _)
  set V := ball (b.pos t) (R / 2) with hV
  have hVB : V ⊆ ball (b.pos t) R := ball_subset_ball (by linarith)
  obtain ⟨ε, hε, σ, hσt, F'⟩ := G
  obtain ⟨d, hd, d1, d2, d3, d4⟩ := hb
  obtain ⟨d', hd', e1, e2, e3, e4⟩ := hl.arc v (by rw [lI]; trivial)
  have hσc : ContinuousAt σ t := F'.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hpc : ContinuousAt b.pos t := d2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have h0 : ∀ᶠ r in 𝓝 t, (b.pos r ∈ V ∧ r ∈ Icc (t - d) (t + d)) ∧ r ∈ Icc (t - ε) (t + ε) ∧ σ r ∈ Icc (v - d') (v + d') ∧ Banked p.q g l (σ r) ∧
      Sided univ l (σ r) := by
    have h1 : ∀ᶠ r in 𝓝 t, Banked p.q g l (σ r) ∧ Sided univ l (σ r) := by
      have S' : ∀ᶠ r in 𝓝 v, Banked p.q g l r ∧ Sided univ l r := Filter.Eventually.mono S fun r hr => ⟨hr.1, hr.2.up (subset_univ _)⟩
      rw [← hσt] at S'
      exact hσc.eventually S'
    have h2 : ∀ᶠ r in 𝓝 t, σ r ∈ Icc (v - d') (v + d') := hσc.eventually (by rw [hσt]; exact Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, h2, hpc.eventually (ball_mem_nhds _ (half_pos hR)), Icc_mem_nhds (show t - d < t by linarith) (show t < t + d by linarith),
      Icc_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)] with r a1 a2 a3 a4 a5 using ⟨⟨a3, a4⟩, a5, a2, a1.1, a1.2⟩
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 h0
  set J := Icc (t - η / 2) (t + η / 2) with hJ
  have hJ' : ∀ r ∈ J, (b.pos r ∈ V ∧ r ∈ Icc (t - d) (t + d)) ∧ r ∈ Icc (t - ε) (t + ε) ∧ σ r ∈ Icc (v - d') (v + d') ∧ Banked p.q g l (σ r) ∧
      Sided univ l (σ r) := fun r hr => hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hle : t - η / 2 ≤ t + η / 2 := by linarith
  have σc : ContinuousOn σ J := F'.cont.mono fun r hr => (hJ' r hr).2.1
  have σm : StrictMonoOn σ J := F'.mono.mono fun r hr => (hJ' r hr).2.1
  have hI : σ '' J = Icc (σ (t - η / 2)) (σ (t + η / 2)) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hle σc)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨σm.monotoneOn (left_mem_Icc.2 hle) hx hx.1, σm.monotoneOn hx (right_mem_Icc.2 hle) hx.2⟩
  set κ := Function.invFunOn σ J with hκ
  have k1 : ∀ y ∈ σ '' J, κ y ∈ J ∧ σ (κ y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have k2 : ∀ r ∈ J, κ (σ r) = r := fun r hr => σm.injOn (k1 _ ⟨r, hr, rfl⟩).1 hr (k1 _ ⟨r, hr, rfl⟩).2
  have k3 : StrictMonoOn κ (σ '' J) := fun y hy y' hy' h => (σm.lt_iff_lt (k1 y hy).1 (k1 y' hy').1).1 (by rwa [(k1 y hy).2, (k1 y' hy').2])
  have hpos : ∀ r ∈ J, Complex.exp (b.pos r) = l.pos (σ r) := fun r hr => (F'.pos r (hJ' r hr).2.1).symm
  have pV : ∀ y ∈ σ '' J, b.pos (κ y) ∈ V ∧ Complex.exp (b.pos (κ y)) = l.pos y := fun y hy =>
    ⟨(hJ' _ (k1 y hy).1).1.1, by rw [hpos _ (k1 y hy).1, (k1 y hy).2]⟩
  have hl' : ∀ y ∈ σ '' J, y ∈ Icc (v - d') (v + d') := by rintro _ ⟨r, hr, rfl⟩; exact (hJ' r hr).2.2.1
  have mono_sec : ∀ {A B : Set ℝ} {f : ℝ → ℂ} {a : ℝ → ℝ → ℝ}, A ⊆ B → liftedSecants B f a → liftedSecants A f a := fun hAB hs =>
    ⟨hs.1.mono fun q hq => ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩, fun q hq => hs.2 q ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩⟩
  obtain ⟨n, C⟩ := carries_ex (k := p.q) (pairLift_mono hT subset_rfl) (hI ▸ convex_Icc _ _ : Convex ℝ (σ '' J)) (fun y hy => e1 (hl' y hy)) (κ := κ) (p := b)
    (J := Icc (t - d) (t + d)) (fun y hy => d1 (hJ' _ (k1 y hy).1).1.2) (fun y hy => (hJ' _ (k1 y hy).1).1.2) k3 (cont_inv isCompact_Icc σc σm.injOn) pV d2 d3
    (mono_sec hl' e4) d4
  refine ⟨n - m, ?_⟩
  filter_upwards [Ioo_mem_nhds (show t - η / 2 < t by linarith) (show t < t + η / 2 by linarith)] with r hr
  have hrJ : r ∈ J := Ioo_subset_Icc_self hr
  have hIr : σ '' J ∈ 𝓝 (σ r) := by
    rw [hI]; exact Icc_mem_nhds (σm (left_mem_Icc.2 hle) hrJ hr.1) (σm hrJ (right_mem_Icc.2 hle) hr.2)
  have hrV := (hJ' r hrJ).1.1
  refine ⟨?_, ?_⟩
  · have h7 := lbk_of isOpen_ball (bi.mono hVB) hT hTd hL (fun z hz => hB z (hVB hz)) hf C hIr (k2 r hrJ) (hJ' r hrJ).2.2.2.1
    have hper : (sd p.q).r = 2 * π * chi p.q := by
      have h1 : period p.q = (4 - p.q) * lam p.q := N27_1Fin.period_eq hk.1
      have h2 : period p.q = 2 * π * chi p.q := rfl
      rw [← h2, h1]
      show ((sd p.q).ρ + 2) * lam p.q = _
      rw [rho_flow]; ring
    have e : (reoff b (l.offset + ↑n * (2 * π * chi p.q))).offset - ↑m * (sd p.q).r = -φ * (sd p.q).σ + ((n - m : ℤ) : ℝ) * (2 * π * chi p.q) := by
      show l.offset + ↑n * (2 * π * chi p.q) - ↑m * (sd p.q).r = _
      rw [lo, hper]; push_cast; ring
    rw [e] at h7
    exact h7
  · -- the side charts: the logarithm
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 L.win.isOpen _ (hB _ (hVB hrV)).1
    set f := L.sh.log with hf'
    have g2 : DifferentiableOn ℂ f (points L.win) := hL.over.1
    have g1 : ∀ w ∈ points L.win, Complex.exp (f w) = w := fun w hw => by rw [hL.over.2 w hw]; exact sub_zero w
    have g3 : InjOn f (points L.win) := fun w hw w' hw' e => by rw [← g1 w hw, ← g1 w' hw', e]
    obtain ⟨L', a, m1, -, m3⟩ := pair_ball hδ (g2.mono hδV) (g3.mono hδV)
    have hsub : ball (Complex.exp (b.pos r)) (δ / 2) ⊆ points L.win := (ball_subset_ball (by linarith)).trans hδV
    have hN : ∀ᶠ y in 𝓝 r, y ∈ J ∧ Complex.exp (b.pos y) ∈ ball (Complex.exp (b.pos r)) (δ / 2) := by
      have c1 : ContinuousAt b.pos r := by
        have hr2 := (hJ' r hrJ).1.2
        have : J ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
        exact (d2.mono fun y hy => (hJ' y hy).1.2).continuousAt this
      filter_upwards [Icc_mem_nhds hr.1 hr.2, (Complex.continuous_exp.continuousAt.comp c1).eventually (ball_mem_nhds _ (half_pos hδ))] with y a1 a2 using ⟨a1, a2⟩
    have h4 : chi 4 = 0 := by
      unfold chi QuantumZipper.chiC
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    refine sided_carry (k := 4) (V := ball (Complex.exp (b.pos r)) (δ / 2)) (f := f) (T := L') (β := a) (v := l) (c := l.offset - b.offset)
      (I := {y | y ∈ J ∧ Complex.exp (b.pos y) ∈ ball (Complex.exp (b.pos r)) (δ / 2)}) (t := σ) isOpen_ball (g2.mono hsub) (g3.mono hsub)
      (mapsTo_univ _ _) m1 m3 ⟨fun y hy => d1 (hJ' y hy.1).1.2, fun y hy => e1 (hJ' y hy.1).2.2.1, σm.mono fun y hy => hy.1,
        σc.mono fun y hy => hy.1, fun y hy => ⟨by rw [← hpos y hy.1]; exact hy.2, ?_⟩, fun y hy w hw hyw => by rw [h4]; ring⟩ hN rfl (hJ' r hrJ).2.2.2.2
    rw [← hpos y hy.1]
    exact (hB _ (hVB (hJ' y hy.1).1.1)).2

end IGBlueprint.Lib.N46_3Fin.RdX
