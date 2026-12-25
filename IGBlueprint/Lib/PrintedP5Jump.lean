import IGBlueprint.Lib.PrintedP5ArcAt
import IGBlueprint.Lib.PrintedP5A4Def
import IGBlueprint.Lib.PrintedP5S6aDefs
import IGBlueprint.Lib.N26_1FinMain

/-!
# IG IV, Theorem 1.7: the jump between two samples with one line

Two samples `h`, `h'` have the same line over a stretch, up to the clock. At each time of the stretch a stopped ordinary ray
of each sample covers the line. The means of the two rays differ near the line by a multiple `N P` of the period, and the
integer `N` is the same for all times of the stretch and for all rays which cover the line there (`jump`).

One planar statement is a named hypothesis, `CommonArc`: the means of two canonical rays which run through one arc differ
near an inner point of the arc by one multiple of the period, on both sides.

`Sample` lists what is used of one sample: the banks of each ray, and that two rays of the same sample have the same values
at their common banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

/-- **Two rays with a common arc**: one integer for both sides of the arc. -/
def CommonArc (k : ℝ) : Prop :=
  ∀ arc : ℝ → ℂ, ContinuousOn arc (Icc 0 1) → InjOn arc (Icc 0 1) →
    ∀ τ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
    arc 0 ∉ Metric.closedBall (arc τ₀) ρ → arc 1 ∉ Metric.closedBall (arc τ₀) ρ →
    ∀ (e₁ e₂ : PlaneRay) (T₁ T₂ : ℝ) (q₁ q₂ : ℂ),
    ArcRay e₁ T₁ q₁ arc (arc τ₀) ρ → ArcRay e₂ T₂ q₂ arc (arc τ₀) ρ →
    ∃ n : ℤ, ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ Metric.ball (arc τ₀) δ,
      Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) - e₂.mean (Seed.flow k 0 0) T₂ (z - q₂))
        (𝓝[Metric.ball (arc τ₀) δ \ arc '' Icc 0 1] y) (𝓝 (n * period k))

/-- The function `V` has at the banks of `K` in `U` the values of `E`. -/
def BankOf (U K : Set ℂ) (V E : ℂ → ℝ) : Prop :=
  ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K) → MapsTo f (halfDisk R) (U \ K) →
    ∀ y ∈ Ioo (-R) R, Tendsto (fun x => V (f x) - E (f x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

theorem off_congr {A B : Set ℂ} {x : ℂ} (h : ∀ᶠ y in 𝓝 x, (y ∈ A ↔ y ∈ B)) : 𝓝[Aᶜ] x = 𝓝[Bᶜ] x :=
  nhdsWithin_eq_iff_eventuallyEqSet.2 (h.mono fun _ hy => propext (not_congr hy))

/-- Two functions which agree at the common banks of two sets agree in the limit at a common arc of the two sets. -/
theorem common_at {U K K' : Set ℂ} {V V' : ℂ → ℝ} {x : ℝ → ℂ} {t : ℝ} (hU : U ∈ 𝓝 (x t)) (h : ArcAt K x t)
    (h' : ArcAt K' x t)
    (hb : ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K ∩ K') →
      MapsTo f (halfDisk R) ((U \ K) ∩ (U \ K')) → ∀ y ∈ Ioo (-R) R,
        Tendsto (fun x => V (f x) - V' (f x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)) :
    Tendsto (fun z => V z - V' z) (𝓝[Kᶜ] (x t)) (𝓝 0) := by
  obtain ⟨a, b, ht, hc, hi, hK⟩ := h
  have hK' := (ArcAt.same ⟨a, b, ht, hc, hi, hK⟩ h')
  rw [off_congr hK]
  refine tendsto_off_arc hc hi ht (inter_mem hU (inter_mem hK hK')) fun f R hf h1 h2 => ?_
  have h3 := hb f R hf (fun y hy => ?_) (fun z hz => ?_) 0 ⟨neg_lt_zero.2 hf.pos, hf.pos⟩
  · rwa [Complex.ofReal_zero] at h3
  · have h4 := h1 y hy
    have h5 := h4.1.2.1.2 (image_mono Ioo_subset_Icc_self h4.2)
    exact ⟨h5, h4.1.2.2.1 h5⟩
  · have h4 := h2 hz
    have h5 : f z ∉ K := fun h6 => h4.2 (h4.1.2.1.1 h6)
    exact ⟨⟨h4.1.1, h5⟩, h4.1.1, fun h6 => h5 (h4.1.2.2.2 h6)⟩

theorem arc_image (x : ℝ → ℂ) {t ε : ℝ} (hε : 0 < ε) :
    (fun τ : ℝ => x (t - ε + 2 * ε * τ)) '' Icc 0 1 = x '' Icc (t - ε) (t + ε) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨_, ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨(m - (t - ε)) / (2 * ε), ⟨div_nonneg (by linarith [hm.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hm.2])⟩, ?_⟩
    show x (t - ε + 2 * ε * ((m - (t - ε)) / (2 * ε))) = x m
    rw [mul_div_cancel₀ _ (by linarith : (2 * ε) ≠ 0), add_sub_cancel]

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h h' : Fld U} {u u' : ℝ → ℂ} {t : ℝ}

section Two

variable {i i' : ℕ} {q q' : ℚ × ℚ} {ρ ρ' : ℚ} {n n' : ℤ} {o o' : ℚ} {g g' : PlaneField} {v v' : ℝ}

/-- A ray which covers the line runs through each short arc of the line round the time. -/
theorem Seen.arcRay (H : Seen hk hG F φ w h u t i q ρ n o g v) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      ArcRay (ray F φ (sk w i) g) o (sk w i) (fun τ => Complex.exp (u (t - ε + 2 * ε * τ))) (Complex.exp (u t)) r := by
  set x : ℝ → ℂ := fun m => Complex.exp (u m) with hx
  set e := ray F φ (sk w i) g with he
  obtain ⟨ε₁, hε₁, σ, hσt, hσ, hsm⟩ := germ_small H.germ univ_mem (Iio_mem_nhds H.clock)
  obtain ⟨ε₂, hε₂, -, hi, hK⟩ := H.arc.short
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
  have m1 := hε.2.trans (min_le_left _ _)
  have m2 := hε.2.trans (min_le_right _ _)
  have h0 := hε.1
  have hsub : Icc (t - ε) (t + ε) ⊆ Icc (t - ε₁) (t + ε₁) := Icc_subset_Icc (by linarith) (by linarith)
  have hsub' : Icc (t - ε) (t + ε) ⊆ Icc (t - ε₂) (t + ε₂) := Icc_subset_Icc (by linarith) (by linarith)
  have hf := hσ.mono' (s' := t - ε) (u' := t + ε) (by linarith) (by linarith)
  have hl : t - ε ∈ Icc (t - ε) (t + ε) := ⟨le_rfl, by linarith⟩
  have hr : t + ε ∈ Icc (t - ε) (t + ε) := ⟨by linarith, le_rfl⟩
  have hpos : ∀ m ∈ Icc (t - ε) (t + ε), e.η (σ m) + sk w i = x m := fun m hm => hf.pos m hm
  have himg : ∀ c ∈ Icc (σ (t - ε)) (σ (t + ε)), ∃ m ∈ Icc (t - ε) (t + ε), σ m = c := fun c hc =>
    intermediate_value_Icc hl.2 hf.cont hc
  have hset : (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace = insert (sk w i) (ln F φ (sk w i) g '' Iic (o : ℝ)) := by
    unfold rayCut
    rw [H.stop, trace_cut H.gd]
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hK (t - ε) (t + ε) (by linarith) (by linarith) ⟨by linarith, by linarith⟩).and H.ext)
  refine ⟨r₁ / 2, half_pos hr₁, fun r hr' => ⟨(H.gd.rd i).nice.full.can.2 o, ⟨σ (t - ε), σ (t + ε),
    hf.mono hl hr (by linarith), (hsm _ (hsub hr)).2.le, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro c hc d hd hcd
    obtain ⟨m, hm, rfl⟩ := himg c hc
    obtain ⟨m', hm', rfl⟩ := himg d hd
    have h1 : x m = x m' := by rw [← hpos m hm, ← hpos m' hm', hcd]
    rw [hi (hsub' hm) (hsub' hm') h1]
  · rw [hpos _ hl]
    show x (t - ε) = x (t - ε + 2 * ε * 0)
    rw [mul_zero, add_zero]
  · rw [hpos _ hr]
    show x (t + ε) = x (t - ε + 2 * ε * 1)
    rw [mul_one, show t - ε + 2 * ε = t + ε by ring]
  · rw [arc_image x h0]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨m, hm, rfl⟩ := himg c hc
      exact ⟨m, hm, (hpos m hm).symm⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨σ m, ⟨hf.mono.monotoneOn hl hm hm.1, hf.mono.monotoneOn hm hr hm.2⟩, hpos m hm⟩
  · intro z hz hzt
    rw [arc_image x h0]
    refine (hball z (Metric.closedBall_subset_ball (by linarith [hr'.2]) hz)).1.1 ?_
    rw [hset]
    rcases hzt with hz0 | ⟨m, hm, hmz⟩
    · exact Or.inl (sub_eq_zero.1 hz0)
    · exact Or.inr ⟨m, hm, by
        show e.η m + sk w i = z
        rw [hmz, sub_add_cancel]⟩
  · intro z hz
    rw [arc_image x h0] at hz
    have h1 := hball z (Metric.ball_subset_ball (by linarith [hr'.2]) hz.1)
    exact h1.2 fun h2 => hz.2 (h1.1.1 h2)

/-- The values at the banks of the stopped ray, in the sample. -/
def rayVal (p : Seed) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (n : ℤ) (T : ℝ)
    (g : PlaneField) (j : ℤ) (z : ℂ) : ℝ :=
  (ray F φ (sk w i) g).mean (sd p.q) T (z - sk w i) - φ * (sd p.q).σ - (cl q ρ n).sh.insertion p z + j * (sd p.q).r

/-- **The jump at one time**, for one ray of each sample; it is the same at all near times. -/
theorem jump_at (hS : CommonArc p.q) (hU : points U ∈ 𝓝 (Complex.exp (u t)))
    (H : Seen hk hG F φ w h u t i q ρ n o g v) (H' : Seen hk hG F φ w h' u t i' q' ρ' n' o' g' v') {K K' : Set ℂ}
    (hK : K = (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace)
    (hK' : K' = (rayCut F φ (sk w i') g' q' ρ' (some (o' : ℝ))).finiteTrace) {V V' : ℂ → ℝ} {j j' : ℤ}
    (B : BankOf (points U) K V (rayVal p F φ w i q ρ n o g j))
    (B' : BankOf (points U) K' V' (rayVal p F φ w i' q' ρ' n' o' g' j')) :
    ∃ N : ℤ, ∀ᶠ m in 𝓝 t, Tendsto (fun z => V z - V' z) (𝓝[Kᶜ] (Complex.exp (u m))) (𝓝 (N * (sd p.q).r)) := by
  set x : ℝ → ℂ := fun m => Complex.exp (u m) with hx
  have harc : ArcAt K x t := hK ▸ H.arc
  have harc' : ArcAt K' x t := hK' ▸ H'.arc
  obtain ⟨ε₁, hε₁, h1⟩ := H.arcRay
  obtain ⟨ε₂, hε₂, h2⟩ := H'.arcRay
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.eventually_nhds_iff_ball.1 (H.log.and H'.log)
  obtain ⟨ε₄, hε₄, hc, hi, h4⟩ := harc.short
  obtain ⟨ε, hε, l1, l2, l3, l4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε < ε₃ ∧ ε ≤ ε₄ := by
    have h5 : 0 < min (min ε₁ ε₂) (min (ε₃ / 2) ε₄) := lt_min (lt_min hε₁ hε₂) (lt_min (half_pos hε₃) hε₄)
    refine ⟨_, h5, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε₃),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsub : Icc (t - ε) (t + ε) ⊆ Icc (t - ε₄) (t + ε₄) := Icc_subset_Icc (by linarith) (by linarith)
  replace hc := hc.mono hsub
  replace hi := hi.mono hsub
  have ht : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨r₁, hr₁, A⟩ := h1 ε ⟨hε, l1⟩
  obtain ⟨r₂, hr₂, A'⟩ := h2 ε ⟨hε, l2⟩
  -- a neighbourhood in which both sets are the arc
  have hKx := h4 (t - ε) (t + ε) (by linarith) (by linarith) ht
  have hO := (hKx.and (harc.same harc')).and hU
  obtain ⟨r₃, hr₃, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ends_nhds hi ht)
  obtain ⟨r, hr, k1, k2, k3⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ :=
    ⟨_, lt_min (lt_min hr₁ hr₂) hr₃, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  set γ : ℝ → ℂ := fun τ => x (t - ε + 2 * ε * τ) with hγ
  have himg : γ '' Icc 0 1 = x '' Icc (t - ε) (t + ε) := arc_image x hε
  have hmap : MapsTo (fun τ : ℝ => t - ε + 2 * ε * τ) (Icc 0 1) (Icc (t - ε) (t + ε)) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have e0 : γ 0 = x (t - ε) := by rw [hγ]; simp
  have e1 : γ 1 = x (t + ε) := by
    show x (t - ε + 2 * ε * 1) = _
    rw [mul_one, show t - ε + 2 * ε = t + ε by ring]
  have eh : γ (1 / 2) = x t := by
    show x (t - ε + 2 * ε * (1 / 2)) = _
    rw [show t - ε + 2 * ε * (1 / 2) = t by ring]
  have hends : ∀ y ∈ Metric.closedBall (x t) r, y ≠ x (t - ε) ∧ y ≠ x (t + ε) := fun y hy =>
    not_or.1 (hball (Metric.closedBall_subset_closedBall k3 hy))
  obtain ⟨N, δ, hδ, lim⟩ := hS γ (hc.comp (by fun_prop) hmap)
    (fun a ha b hb hab => by
      have h5 := hi (hmap ha) (hmap hb) hab
      exact mul_left_cancel₀ (by linarith : (2 * ε) ≠ 0) (add_left_cancel h5))
    (1 / 2) ⟨by norm_num, by norm_num⟩ r hr (by rw [e0, eh]; exact fun h5 => (hends _ h5).1 rfl)
    (by rw [e1, eh]; exact fun h5 => (hends _ h5).2 rfl) _ _ _ _ _ _
    (by rw [eh]; exact A r ⟨hr, k1⟩) (by rw [eh]; exact A' r ⟨hr, k2⟩)
  rw [eh, himg] at lim
  let Z : Set ℂ := {y | ((y ∈ K ↔ y ∈ x '' Icc (t - ε) (t + ε)) ∧ (y ∈ K ↔ y ∈ K')) ∧ y ∈ points U}
  have hZ : Z ∈ 𝓝 (x t) := hO
  set W : Set ℂ := Metric.ball (x t) δ ∩ interior Z with hW
  have hWo : IsOpen W := Metric.isOpen_ball.inter isOpen_interior
  have hWt : W ∈ 𝓝 (x t) := inter_mem (Metric.ball_mem_nhds _ hδ.1) (interior_mem_nhds.2 hZ)
  have hW' : ∀ y ∈ W, ((y ∈ K ↔ y ∈ x '' Icc (t - ε) (t + ε)) ∧ (y ∈ K ↔ y ∈ K')) ∧ y ∈ points U := fun y hy =>
    interior_subset (s := Z) hy.2
  have hxt : ContinuousAt x t := hc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨N + j - j', ?_⟩
  filter_upwards [hxt.eventually hWt, Ioo_mem_nhds ht.1 ht.2] with m hmW hm
  have hWm : W ∈ 𝓝 (x m) := hWo.mem_nhds hmW
  show Tendsto (fun z => V z - V' z) (𝓝[Kᶜ] (x m)) _
  rw [off_congr (Filter.mem_of_superset hWm fun y hy => (hW' y hy).1.1)]
  refine tendsto_off_arc hc hi hm hWm fun f R hf f1 f2 => ?_
  have y0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.2 hf.pos, hf.pos⟩
  have g1 : ∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K := fun y hy =>
    (hW' _ (f1 y hy).1).1.1.2 (image_mono Ioo_subset_Icc_self (f1 y hy).2)
  have g2 : MapsTo f (halfDisk R) (points U \ K) := fun z hz =>
    ⟨(hW' _ (f2 hz).1).2, fun h5 => (f2 hz).2 ((hW' _ (f2 hz).1).1.1.1 h5)⟩
  have L1 := B f R hf g1 g2 0 y0
  have L2 := B' f R hf (fun y hy => (hW' _ (f1 y hy).1).1.2.1 (g1 y hy))
    (fun z hz => ⟨(g2 hz).1, fun h5 => (g2 hz).2 ((hW' _ (f2 hz).1).1.2.2 h5)⟩) 0 y0
  have T0 := hf.tendsto y0
  have L3 := (lim (f ((0 : ℝ) : ℂ)) ⟨image_mono Ioo_subset_Icc_self (f1 0 y0).2, (f1 0 y0).1.1⟩).comp
    (tendsto_nhdsWithin_iff.2 ⟨T0, by
      filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin y0] with z hz
      exact ⟨(f2 hz).1.1, (f2 hz).2⟩⟩)
  -- the two insertions agree on the line
  obtain ⟨m₀, hm₀, he₀⟩ := (f1 0 y0).2
  have hlog := h3 m₀ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm₀.1, hm₀.2])
  have ins : ∀ {q : ℚ × ℚ} {ρ : ℚ} {n : ℤ}, (cl q ρ n).ok U → x m₀ ∈ points (cl q ρ n).win →
      (cl q ρ n).sh.log (x m₀) = u m₀ → Tendsto (fun z => (cl q ρ n).sh.insertion p (f z)) (𝓝[IGBlueprint.H] ((0 : ℝ) : ℂ))
        (𝓝 (-p.A * (u m₀).im - p.b * (u m₀).re)) := fun {q ρ n} hok hin hl => by
    have h5 := (continuousOn_insertion hok.over p).continuousAt ((cl q ρ n).win.isOpen.mem_nhds hin)
    have h6 : (cl q ρ n).sh.insertion p (x m₀) = -p.A * (u m₀).im - p.b * (u m₀).re := by
      unfold Sheet.insertion
      rw [hl]
    rw [← h6]
    rw [he₀] at h5 ⊢
    exact h5.tendsto.comp T0
  have L4 := ins H.ok hlog.1.1 hlog.1.2
  have L5 := ins H'.ok hlog.2.1 hlog.2.2
  have key := (((L1.sub L2).add L3).sub (L4.sub L5)).add_const (((j : ℝ) - j') * (sd p.q).r)
  have hr' : (sd p.q).r = period p.q := N26_1Fin.flow_r p.q hk
  have e2 : 0 - 0 + (N : ℝ) * period p.q - (-p.A * (u m₀).im - p.b * (u m₀).re - (-p.A * (u m₀).im - p.b * (u m₀).re)) +
      ((j : ℝ) - j') * (sd p.q).r = ((N + j - j' : ℤ) : ℝ) * (sd p.q).r := by
    rw [hr']; push_cast; ring
  rw [e2, Complex.ofReal_zero] at key
  refine key.congr fun z => ?_
  simp only [rayVal, Function.comp_apply]
  ring

end Two

/-- A stopped ordinary ray, read in one disk: the seed, the disk, the logarithm and the clock. -/
structure Lbl where
  i : ℕ
  q : ℚ × ℚ
  ρ : ℚ
  n : ℤ
  o : ℚ

instance : Countable Lbl :=
  Function.Injective.countable (f := fun L : Lbl => (L.i, L.q, L.ρ, L.n, L.o)) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

/-- The disk lies in `U` and the seed in the inner disk. -/
def Lbl.good (α : Lbl) (w : ℂ) (U : Window) : Prop :=
  (cl α.q α.ρ α.n).ok U ∧ sk w α.i ∈ points (TravelDisk.inside ⟨ratC α.q, α.ρ⟩)

/-- The stopped ray `α` of the sample covers the line `exp ∘ u` at the time `t`. -/
def Sees (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : Fld U) (u : ℝ → ℂ) (t : ℝ) (α : Lbl) : Prop :=
  ∃ g v, Seen hk hG F φ w h u t α.i α.q α.ρ α.n α.o g v

/-- What is used of one sample: the sets `K α` of its stopped rays, and functions `V α` with the values of the rays at
their banks and with the same limits at common banks. -/
structure Sample (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : Fld U) (K : Lbl → Set ℂ) (V : Lbl → ℂ → ℝ) : Prop where
  set : ∀ α : Lbl, α.good w U → ∀ g, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl α.q α.ρ α.n) g →
    K α = (rayCut F φ (sk w α.i) g α.q α.ρ (some (α.o : ℝ))).finiteTrace
  bank : ∀ α : Lbl, α.good w U → ∀ g, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl α.q α.ρ α.n) g →
    ∃ j : ℤ, BankOf (points U) (K α) (V α) (rayVal p F φ w α.i α.q α.ρ α.n
      (seedStop α.q α.ρ (sk w α.i) (some (α.o : ℝ)) (ray F φ (sk w α.i) g)) g j)
  common : ∀ α β : Lbl, α.good w U → β.good w U → ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
    (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ K α ∩ K β) → MapsTo f (halfDisk R) ((points U \ K α) ∩ (points U \ K β)) →
      ∀ y ∈ Ioo (-R) R, Tendsto (fun x => V α (f x) - V β (f x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

variable {K K' : Lbl → Set ℂ} {V V' : Lbl → ℂ → ℝ}

theorem Sees.good {α : Lbl} (H : Sees hk hG F φ w h u t α) : α.good w U := by
  obtain ⟨g, v, H⟩ := H
  exact ⟨H.ok, H.seed⟩

theorem Sample.arc (s : Sample hk hG F φ w h K V) {α : Lbl} (H : Sees hk hG F φ w h u t α) :
    ArcAt (K α) (fun m => Complex.exp (u m)) t := by
  obtain ⟨g, v, H⟩ := H
  rw [s.set α ⟨H.ok, H.seed⟩ g H.gd H.gr H.fits]
  exact H.arc

/-- **The jump between two samples.** Two samples have the same line over `(0, S)`, up to the clock `θ`. The functions of any
two rays which cover the line at one time differ there in the limit by `N P`, with one integer `N`. -/
theorem jump (hS : CommonArc p.q) (s : Sample hk hG F φ w h K V) (s' : Sample hk hG F φ w h' K' V') {S : ℝ} {θ : ℝ → ℝ}
    (hθ : Fol u u' 0 S θ) (hU : ∀ t ∈ Ioo 0 S, Complex.exp (u t) ∈ points U)
    (hr : ∀ t ∈ Ioo 0 S, ∃ α, Sees hk hG F φ w h u t α) (hr' : ∀ t ∈ Ioo 0 S, ∃ α, Sees hk hG F φ w h' u' (θ t) α) :
    ∃ N : ℤ, ∀ t ∈ Ioo 0 S, ∀ α α', Sees hk hG F φ w h u t α → Sees hk hG F φ w h' u' (θ t) α' →
      Tendsto (fun z => V α z - V' α' z) (𝓝[(K α)ᶜ] (Complex.exp (u t))) (𝓝 (N * (sd p.q).r)) := by
  set x : ℝ → ℂ := fun m => Complex.exp (u m) with hx
  have mv : ∀ t ∈ Ioo 0 S, ∀ α, Sees hk hG F φ w h' u' (θ t) α → Sees hk hG F φ w h' u t α := by
    rintro t ht α ⟨g, v, H⟩
    exact ⟨g, v, H.move hθ ht⟩
  let Q : ℤ → ℝ → Prop := fun N t => ∀ α α', Sees hk hG F φ w h u t α → Sees hk hG F φ w h' u t α' →
    Tendsto (fun z => V α z - V' α' z) (𝓝[(K α)ᶜ] (x t)) (𝓝 (N * (sd p.q).r))
  -- near each time there is one integer
  have loc : ∀ t ∈ Ioo 0 S, ∃ N, ∀ᶠ m in 𝓝 t, Q N m := fun t ht => by
    obtain ⟨α₀, a₀⟩ := hr t ht
    obtain ⟨β₀, b₀⟩ := hr' t ht
    replace b₀ := mv t ht β₀ b₀
    have ha := s.arc a₀
    have hb := s'.arc b₀
    have ga := a₀.good
    have gb := b₀.good
    obtain ⟨g, v, H⟩ := a₀
    obtain ⟨g', v', H'⟩ := b₀
    obtain ⟨j, B⟩ := s.bank α₀ ga g H.gd H.gr H.fits
    obtain ⟨j', B'⟩ := s'.bank β₀ gb g' H'.gd H'.gr H'.fits
    have e1 : seedStop α₀.q α₀.ρ (sk w α₀.i) (some (α₀.o : ℝ)) (ray F φ (sk w α₀.i) g) = α₀.o := H.stop
    have e2 : seedStop β₀.q β₀.ρ (sk w β₀.i) (some (β₀.o : ℝ)) (ray F φ (sk w β₀.i) g') = β₀.o := H'.stop
    rw [e1] at B
    rw [e2] at B'
    obtain ⟨N, hN⟩ := jump_at hS (U.isOpen.mem_nhds (hU t ht)) H H' (s.set α₀ ga g H.gd H.gr H.fits)
      (s'.set β₀ gb g' H'.gd H'.gr H'.fits) B B'
    refine ⟨N, ?_⟩
    filter_upwards [hN, ha.near, hb.near, Ioo_mem_nhds ht.1 ht.2] with m m1 m2 m3 m4 α β hα hβ
    have hUm : points U ∈ 𝓝 (x m) := U.isOpen.mem_nhds (hU m m4)
    have c1 := s.arc hα
    have c2 := s'.arc hβ
    have T1 := common_at hUm c1 m2 (s.common α α₀ hα.good ga)
    have T2 := common_at hUm c2 m3 (s'.common β β₀ hβ.good gb)
    have hab : ∀ᶠ y in 𝓝 (x m), (y ∈ K' β ↔ y ∈ K α) := c2.same c1
    rw [off_congr hab] at T2
    have m1' : Tendsto (fun z => V α₀ z - V' β₀ z) (𝓝[(K α₀)ᶜ] (x m)) (𝓝 (N * (sd p.q).r)) := m1
    rw [off_congr (m2.same c1)] at m1'
    have T3 := (T1.add m1').sub T2
    rw [zero_add, sub_zero] at T3
    exact T3.congr fun z => by ring
  -- the integer at a time is unique
  have uniq : ∀ t ∈ Ioo 0 S, ∀ N N', Q N t → Q N' t → N = N' := fun t ht N N' h1 h2 => by
    obtain ⟨α, a⟩ := hr t ht
    obtain ⟨β, b⟩ := hr' t ht
    have := (s.arc a).neBot
    have h3 := tendsto_nhds_unique (h1 α β a (mv t ht β b)) (h2 α β a (mv t ht β b))
    have h4 : (sd p.q).r ≠ 0 := (N21_2.seed_r_pos (good hk)).ne'
    exact_mod_cast mul_right_cancel₀ h4 h3
  rcases (Ioo 0 S).eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => absurd ht (h0 ▸ notMem_empty t)⟩
  choose! J hJ using loc
  have hc : ContinuousOn J (Ioo 0 S) := fun t ht => by
    refine (continuousWithinAt_const (b := J t)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ t ht), self_mem_nhdsWithin] with m h1 h2
    exact uniq m h2 _ _ (hJ m h2).self_of_nhds h1
  refine ⟨J t₀, fun t ht α β a b => ?_⟩
  rw [isPreconnected_Ioo.constant hc ht₀ ht]
  exact (hJ t ht).self_of_nhds α β a (mv t ht β b)

end IGBlueprint.PrintedP5
