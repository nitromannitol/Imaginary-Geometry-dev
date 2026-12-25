import IGBlueprint.Lib.PrintedP5CanonArc
import IGBlueprint.Lib.PrintedP5Stand

/-!
# IG IV, Theorem 1.7: one ray of an arc and the rays which cover the line

`E` is a canonical ray whose path up to `T` is the simple arc of the line `a` over `[s, r]`, moved to the origin. The
functions of the ordinary rays which cover the line differ near the arc from the mean of `E` by the winding, read with the
logarithm along the line, and by one multiple `N P` of the period (`LineReads`, `line_reads`).

If two samples have the same line up to a size past the arc, and their functions differ at the line by `D P`, then the two
integers of the arc differ by `D` (`LineReads.compare`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)

/-- The ray `e`, moved by `q`, runs through each short piece of the path `x` round `t`. -/
def Runs (e : PlaneRay) (T : ℝ) (q : ℂ) (x : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
    ArcRay e T q (fun τ => x (t - ε + 2 * ε * τ)) (x t) r

/-- **Two rays which run through one simple arc.** Near the arc their means differ by one multiple of the period. -/
theorem rays_at {k : ℝ} (hS : CommonArc k) {x : ℝ → ℂ} {K O : Set ℂ} {t : ℝ} (harc : ArcAt K x t) (hO : O ∈ 𝓝 (x t))
    {e₁ e₂ : PlaneRay} {T₁ T₂ : ℝ} {q₁ q₂ : ℂ} (A₁ : Runs e₁ T₁ q₁ x t) (A₂ : Runs e₂ T₂ q₂ x t) :
    ∃ (N : ℤ) (a b : ℝ), t ∈ Ioo a b ∧ ContinuousOn x (Icc a b) ∧ InjOn x (Icc a b) ∧
      ∃ W : Set ℂ, IsOpen W ∧ x t ∈ W ∧ W ⊆ O ∧ (∀ y ∈ W, (y ∈ K ↔ y ∈ x '' Icc a b)) ∧
        ∀ y ∈ W, y ∈ x '' Icc a b →
          Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) - e₂.mean (Seed.flow k 0 0) T₂ (z - q₂))
            (𝓝[(x '' Icc a b)ᶜ] y) (𝓝 (N * period k)) := by
  obtain ⟨ε₁, hε₁, h1⟩ := A₁
  obtain ⟨ε₂, hε₂, h2⟩ := A₂
  obtain ⟨ε₄, hε₄, hc, hi, h4⟩ := harc.short
  obtain ⟨ε, hε, l1, l2, l4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₄ :=
    ⟨_, lt_min (lt_min hε₁ hε₂) hε₄, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hsub : Icc (t - ε) (t + ε) ⊆ Icc (t - ε₄) (t + ε₄) := Icc_subset_Icc (by linarith) (by linarith)
  replace hc := hc.mono hsub
  replace hi := hi.mono hsub
  have ht : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨r₁, hr₁, A⟩ := h1 ε ⟨hε, l1⟩
  obtain ⟨r₂, hr₂, A'⟩ := h2 ε ⟨hε, l2⟩
  have hKx := h4 (t - ε) (t + ε) (by linarith) (by linarith) ht
  obtain ⟨r₃, hr₃, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ends_nhds hi ht)
  obtain ⟨r, hr, k1, k2, k3⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ :=
    ⟨_, lt_min (lt_min hr₁ hr₂) hr₃, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  set γ : ℝ → ℂ := fun τ => x (t - ε + 2 * ε * τ) with hγ
  have himg : γ '' Icc 0 1 = x '' Icc (t - ε) (t + ε) := arc_image x hε
  have hmap : MapsTo (fun τ : ℝ => t - ε + 2 * ε * τ) (Icc 0 1) (Icc (t - ε) (t + ε)) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have e0 : γ 0 = x (t - ε) := by
    show x (t - ε + 2 * ε * 0) = _
    rw [mul_zero, add_zero]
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
  let Z : Set ℂ := {y | (y ∈ K ↔ y ∈ x '' Icc (t - ε) (t + ε)) ∧ y ∈ O}
  have hZ : Z ∈ 𝓝 (x t) := hKx.and hO
  have hW : ∀ y ∈ Metric.ball (x t) δ ∩ interior Z, y ∈ Z := fun y hy => interior_subset (s := Z) hy.2
  refine ⟨N, t - ε, t + ε, ht, hc, hi, Metric.ball (x t) δ ∩ interior Z, Metric.isOpen_ball.inter isOpen_interior,
    ⟨Metric.mem_ball_self hδ.1, mem_interior_iff_mem_nhds.2 hZ⟩, fun y hy => (hW y hy).2, fun y hy => (hW y hy).1,
    fun y hy hyx => (lim y ⟨hyx, hy.1⟩).mono_left (nhdsWithin_le_iff.2 ?_)⟩
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy.1)) self_mem_nhdsWithin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h h' : Fld U}

/-- The winding at the point with the logarithm `z`, with the angle and with `N` periods. -/
def lineVal (p : Seed) (φ : ℝ) (N : ℤ) (z : ℂ) : ℝ :=
  N * (sd p.q).r + p.A * z.im + p.b * z.re - φ * (sd p.q).σ

/-- **The function of a covering ray and the mean of `E`**, at all times near one time. -/
theorem read_near (hS : CommonArc p.q) {u : ℝ → ℂ} (hu : Continuous u) {t : ℝ} (hU : points U ∈ 𝓝 (Complex.exp (u t)))
    {i : ℕ} {q : ℚ × ℚ} {ρ : ℚ} {n : ℤ} {o : ℚ} {g : PlaneField} {v : ℝ} (H : Seen hk hG F φ w h u t i q ρ n o g v)
    {K : Set ℂ} (hK : K = (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace) {V : ℂ → ℝ} {j : ℤ}
    (B : BankOf (points U) K V (rayVal p F φ w i q ρ n o g j)) {E : PlaneRay} {T : ℝ} {q₀ : ℂ}
    (A : Runs E T q₀ (fun m => Complex.exp (u m)) t) :
    ∃ N : ℤ, ∀ᶠ m in 𝓝 t, Tendsto (fun z => V z - E.mean (sd p.q) T (z - q₀)) (𝓝[Kᶜ] (Complex.exp (u m)))
      (𝓝 (lineVal p φ N (u m))) := by
  set x : ℝ → ℂ := fun m => Complex.exp (u m) with hx
  have hxc : Continuous x := Complex.continuous_exp.comp hu
  have harc : ArcAt K x t := hK ▸ H.arc
  have A₁ : Runs (ray F φ (sk w i) g) o (sk w i) x t := H.arcRay
  obtain ⟨N, a, b, ht, hc, hi, W, hWo, hWt, hWU, hKW, lim⟩ := rays_at hS harc hU A₁ A
  refine ⟨N + j, ?_⟩
  filter_upwards [hxc.continuousAt.eventually (hWo.mem_nhds hWt), Ioo_mem_nhds ht.1 ht.2, H.log] with m hmW hm hlog
  have hWm : W ∈ 𝓝 (x m) := hWo.mem_nhds hmW
  have key : Tendsto (fun z => V z - E.mean (sd p.q) T (z - q₀) + (cl q ρ n).sh.insertion p z) (𝓝[Kᶜ] (x m))
      (𝓝 (N * period p.q + (j * (sd p.q).r - φ * (sd p.q).σ))) := by
    rw [off_congr (Filter.mem_of_superset hWm fun y hy => hKW y hy)]
    refine tendsto_off_arc hc hi hm hWm fun f R hf f1 f2 => ?_
    have y0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.2 hf.pos, hf.pos⟩
    have L1 := B f R hf (fun y hy => (hKW _ (f1 y hy).1).2 (image_mono Ioo_subset_Icc_self (f1 y hy).2))
      (fun z hz => ⟨hWU (f2 hz).1, fun h5 => (f2 hz).2 ((hKW _ (f2 hz).1).1 h5)⟩) 0 y0
    have L3 := (lim (f ((0 : ℝ) : ℂ)) (f1 0 y0).1 (image_mono Ioo_subset_Icc_self (f1 0 y0).2)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hf.tendsto y0, by
        filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin y0] with z hz
        exact (f2 hz).2⟩)
    have L4 := (L1.add L3).add_const (j * (sd p.q).r - φ * (sd p.q).σ)
    rw [Complex.ofReal_zero, zero_add] at L4
    refine L4.congr fun z => ?_
    simp only [rayVal, Function.comp_apply]
    show _ - (_ - _ - _ + _) + ((ray F φ (sk w i) g).mean (sd p.q) o _ - E.mean (sd p.q) T _) + _ = _
    ring
  have h5 := (continuousOn_insertion H.ok.over p).continuousAt ((cl q ρ n).win.isOpen.mem_nhds hlog.1)
  have h6 : (cl q ρ n).sh.insertion p (x m) = -p.A * (u m).im - p.b * (u m).re := by
    unfold Sheet.insertion
    rw [hlog.2]
  have h7 : Tendsto (fun z => (cl q ρ n).sh.insertion p z) (𝓝[Kᶜ] (x m)) (𝓝 (-p.A * (u m).im - p.b * (u m).re)) :=
    h6 ▸ h5.tendsto.mono_left nhdsWithin_le_nhds
  have h8 := key.sub h7
  have hr' : (sd p.q).r = period p.q := N26_1Fin.flow_r p.q hk
  have e : N * period p.q + (j * (sd p.q).r - φ * (sd p.q).σ) - (-p.A * (u m).im - p.b * (u m).re) =
      lineVal p φ (N + j) (u m) := by
    unfold lineVal
    rw [← hr']; push_cast; ring
  rw [e] at h8
  exact h8.congr fun z => by ring

/-- The functions of the rays which cover the line `a` over `(s, r)` differ there from the mean of `E` by the winding and
`N` periods. -/
def LineReads (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : Fld U) (a : OffRay) (K : Lbl → Set ℂ) (V : Lbl → ℂ → ℝ) (s r : ℝ) (E : PlaneRay) (T : ℝ) (N : ℤ) : Prop :=
  ∀ t ∈ Ioo s r, ∀ α, Sees hk hG F φ w h a.u t α →
    Tendsto (fun z => V α z - E.mean (sd p.q) T (z - a.pos s)) (𝓝[(K α)ᶜ] (Complex.exp (a.u t)))
      (𝓝 (lineVal p φ N (a.u t)))

variable {a a' : OffRay} {K K' : Lbl → Set ℂ} {V V' : Lbl → ℂ → ℝ} {s r s' r' T S : ℝ} {E : PlaneRay}

theorem lineVal_sub (N N' : ℤ) (z : ℂ) : lineVal p φ N z - lineVal p φ N' z = ((N - N' : ℤ) : ℝ) * (sd p.q).r := by
  unfold lineVal; push_cast; ring

/-- **One integer for the whole arc.** -/
theorem line_reads (hS : CommonArc p.q) (s₀ : Sample hk hG F φ w h K V) (c : ClearLine hk hG F φ w h a) (hs : 0 ≤ s)
    (hsr : s < r) (hi : InjOn a.pos (Icc s r)) (hE : E.canonicalTo T)
    (hp : E.prefixTo T = (a.piece s r).map (translate (-a.pos s))) :
    ∃ N : ℤ, LineReads hk hG F φ w h a K V s r E T N := by
  have hxc : Continuous a.pos := Complex.continuous_exp.comp c.arcy.1
  have hp' := hp.trans (piece_moved hsr.le hxc.continuousOn (a.pos s))
  let Q : ℤ → ℝ → Prop := fun N t => ∀ α, Sees hk hG F φ w h a.u t α →
    Tendsto (fun z => V α z - E.mean (sd p.q) T (z - a.pos s)) (𝓝[(K α)ᶜ] (a.pos t)) (𝓝 (lineVal p φ N (a.u t)))
  have loc : ∀ t ∈ Ioo s r, ∃ N, ∀ᶠ m in 𝓝 t, Q N m := fun t ht => by
    obtain ⟨α₀, a₀⟩ := c.sees t (hs.trans_lt ht.1)
    have ha := s₀.arc a₀
    have ga := a₀.good
    obtain ⟨g, v, H⟩ := a₀
    obtain ⟨j, B⟩ := s₀.bank α₀ ga g H.gd H.gr H.fits
    have e1 : seedStop α₀.q α₀.ρ (sk w α₀.i) (some (α₀.o : ℝ)) (ray F φ (sk w α₀.i) g) = α₀.o := H.stop
    rw [e1] at B
    have A : Runs E T (a.pos s) (fun m => Complex.exp (a.u m)) t := canon_arcRay hE hxc.continuousOn hi hp' ht
    obtain ⟨N, hN⟩ := read_near hS c.arcy.1 (U.isOpen.mem_nhds (c.inU t)) H (s₀.set α₀ ga g H.gd H.gr H.fits) B A
    refine ⟨N, ?_⟩
    filter_upwards [hN, ha.near] with m m1 m2 α hα
    have c1 := s₀.arc hα
    have T1 := common_at (U.isOpen.mem_nhds (c.inU m)) c1 m2 (s₀.common α α₀ hα.good ga)
    rw [off_congr (m2.same c1)] at m1
    have T3 := T1.add m1
    rw [zero_add] at T3
    exact T3.congr fun z => by ring
  have uniq : ∀ t ∈ Ioo s r, ∀ N N', Q N t → Q N' t → N = N' := fun t ht N N' h1 h2 => by
    obtain ⟨α, b⟩ := c.sees t (hs.trans_lt ht.1)
    have : (𝓝[(K α)ᶜ] (a.pos t)).NeBot := (s₀.arc b).neBot
    have h3 := sub_eq_zero.2 (tendsto_nhds_unique (h1 α b) (h2 α b))
    rw [lineVal_sub] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_right (N21_2.seed_r_pos (good hk)).ne'
    exact sub_eq_zero.1 (Int.cast_eq_zero.1 h4)
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hsr
  choose! J hJ using loc
  have hc : ContinuousOn J (Ioo s r) := fun t ht => by
    refine (continuousWithinAt_const (b := J t)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ t ht), self_mem_nhdsWithin] with m h1 h2
    exact uniq m h2 _ _ (hJ m h2).self_of_nhds h1
  refine ⟨J t₀, fun t ht α hα => ?_⟩
  rw [isPreconnected_Ioo.constant hc ht₀ ht]
  exact (hJ t ht).self_of_nhds α hα

/-- A time at which the size is at most `S` lies before the time of `S`. -/
theorem le_offTime (ha : Arcy a) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) {t : ℝ} (h : a.size t ≤ S) : t ≤ offTime a S := by
  have h1 := (offTime_least ha.1 hs).1
  by_contra hn
  exact ((size_lt ha h1.1 (not_le.1 hn)).trans_le h).ne h1.2

/-- **The integers of one arc in two samples.** -/
theorem LineReads.compare (c : ClearLine hk hG F φ w h a) (c' : ClearLine hk hG F φ w h' a')
    (s₀ : Sample hk hG F φ w h K V) (s₀' : Sample hk hG F φ w h' K' V') (hS : 0 < S)
    (hr : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S) (he : offStopped a S = offStopped a' S) {D N N' : ℤ}
    (J : Jumps hk hG F φ w h h' a a' K V V' S D) (hs : 0 ≤ s) (hsr : s < r) (hrS : a.size r ≤ S) (hs' : 0 ≤ s')
    (hr' : 0 ≤ r') (es : a'.size s' = a.size s) (er : a'.size r' = a.size r)
    (H : LineReads hk hG F φ w h a K V s r E T N) (H' : LineReads hk hG F φ w h' a' K' V' s' r' E T N') :
    N - N' = D := by
  have ha := c.arcy
  have ha' := c'.arcy
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hsr
  have h0 : 0 < t := hs.trans_lt ht.1
  have hrT := le_offTime ha hr hrS
  have htS : t ∈ Ioo 0 (offTime a S) := ⟨h0, ht.2.trans_le hrT⟩
  have hθ := clock_mem ha ha' hS hr he htS
  have hsS : a.size s ≤ S := (size_mono ha hs hsr.le).trans hrS
  have hps : a.pos s = a'.pos s' := congrArg Complex.exp
    (point_eq ha.1 ha'.1 hS hr he ⟨hs, le_offTime ha hr hsS⟩
      ⟨hs', le_offTime ha' (reached_of_eq ha.1 hS hr he) (es.trans_le hsS)⟩ es.symm)
  have ht' : offTime a' (a.size t) ∈ Ioo s' r' := by
    constructor <;> by_contra hn
    · have h1 := size_mono ha' hθ.1.1.le (not_lt.1 hn)
      rw [hθ.2, es] at h1
      exact absurd (size_lt ha hs ht.1) (not_lt.2 h1)
    · have h1 := size_mono ha' hr' (not_lt.1 hn)
      rw [hθ.2, er] at h1
      exact absurd (size_lt ha h0.le ht.2) (not_lt.2 h1)
  obtain ⟨α, hα⟩ := c.sees t h0
  obtain ⟨α', hα'⟩ := c'.sees _ hθ.1.1
  have hut : a'.u (offTime a' (a.size t)) = a.u t := (follow ha ha' hS hr he).pos t (Ioo_subset_Icc_self htS)
  have h1 := H t ht α hα
  have h2 := H' _ ht' α' hα'
  have h3 := J t htS α α' hα hα'
  have hsame : ∀ᶠ y in 𝓝 (Complex.exp (a.u t)), (y ∈ K' α' ↔ y ∈ K α) :=
    (s₀'.arc (sees_move ha ha' hS hr he htS hα')).same (s₀.arc hα)
  rw [hut, ← hps, off_congr hsame] at h2
  have := (s₀.arc hα).neBot
  have h4 : Tendsto (fun z => V α z - V' α' z) (𝓝[(K α)ᶜ] (Complex.exp (a.u t)))
      (𝓝 (lineVal p φ N (a.u t) - lineVal p φ N' (a.u t))) := (h1.sub h2).congr fun z => by ring
  have h5 := tendsto_nhds_unique h4 h3
  rw [lineVal_sub] at h5
  exact Int.cast_injective (mul_right_cancel₀ (N21_2.seed_r_pos (good hk)).ne' h5)

end IGBlueprint.PrintedP5
