import IGBlueprint.Lib.PrintedP5Exterior
import IGBlueprint.Lib.PrintedP5Collar

/-!
# IG IV, Theorem 1.7: what a short fresh ray shows near one point of the line

`ArcAt K x t`: near the point `x t` the set `K` is one simple arc of the path `x` round the time `t`. This is all that is
used of the set of a stopped ray near the line; it holds then at all times near `t` with the same arc.

`Seen` collects what is used of a short fresh ray (`Short`): the ray follows the line at the time, its stopped trace is one
arc there, and both sides of this arc are exterior at the clock. In contrast to `Short` this passes to another path with
the same points (`Seen.move`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

section Arc

variable {x x' : ℝ → ℂ} {K K' : Set ℂ} {t a b a' b' : ℝ}

/-- Near `x t` the set `K` is a simple arc of the path `x` round `t`. -/
def ArcAt (K : Set ℂ) (x : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ a b, t ∈ Ioo a b ∧ ContinuousOn x (Icc a b) ∧ InjOn x (Icc a b) ∧
    ∀ᶠ y in 𝓝 (x t), (y ∈ K ↔ y ∈ x '' Icc a b)

/-- Two arcs of one simple arc round a time are the same near its point. -/
theorem arc_near (hc : ContinuousOn x (Icc a b)) (hi : InjOn x (Icc a b)) (ha : a ≤ a') (hb : b' ≤ b)
    (ht : t ∈ Ioo a' b') : ∀ᶠ y in 𝓝 (x t), (y ∈ x '' Icc a b ↔ y ∈ x '' Icc a' b') := by
  have h1 : IsCompact (x '' (Icc a b \ Ioo a' b')) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hc.mono sdiff_subset)
  have h2 : x t ∉ x '' (Icc a b \ Ioo a' b') := by
    rintro ⟨m, hm, he⟩
    rw [hi hm.1 ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩ he] at hm
    exact hm.2 ht
  filter_upwards [h1.isClosed.isOpen_compl.mem_nhds h2] with y hy
  refine ⟨?_, fun h => image_mono (Icc_subset_Icc ha hb) h⟩
  rintro ⟨m, hm, rfl⟩
  by_contra hn
  exact hy ⟨m, ⟨hm, fun h => hn ⟨m, Ioo_subset_Icc_self h, rfl⟩⟩, rfl⟩

/-- The arc can be taken as short as one likes. -/
theorem ArcAt.short (h : ArcAt K x t) : ∃ ε > 0, ContinuousOn x (Icc (t - ε) (t + ε)) ∧
    InjOn x (Icc (t - ε) (t + ε)) ∧ ∀ a b, t - ε ≤ a → b ≤ t + ε → t ∈ Ioo a b →
      ∀ᶠ y in 𝓝 (x t), (y ∈ K ↔ y ∈ x '' Icc a b) := by
  obtain ⟨c, d, ht, hc, hi, hK⟩ := h
  have hε : 0 < min (t - c) (d - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have h1 := min_le_left (t - c) (d - t)
  have h2 := min_le_right (t - c) (d - t)
  have hsub : Icc (t - min (t - c) (d - t)) (t + min (t - c) (d - t)) ⊆ Icc c d :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨_, hε, hc.mono hsub, hi.mono hsub, fun a b ha hb hab => ?_⟩
  filter_upwards [hK, arc_near hc hi (a' := a) (b' := b) (by linarith) (by linarith) hab] with y h3 h4
  exact h3.trans h4

/-- The same holds at all near times. -/
theorem ArcAt.near (h : ArcAt K x t) : ∀ᶠ m in 𝓝 t, ArcAt K x m := by
  obtain ⟨a, b, ht, hc, hi, hK⟩ := h
  have h1 : ContinuousAt x t := hc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  filter_upwards [h1.eventually hK.eventually_nhds, Ioo_mem_nhds ht.1 ht.2] with m h2 h3
  exact ⟨a, b, h3, hc, hi, h2⟩

/-- Two sets which are the arc are the same near the point. -/
theorem ArcAt.same (h : ArcAt K x t) (h' : ArcAt K' x t) : ∀ᶠ y in 𝓝 (x t), (y ∈ K ↔ y ∈ K') := by
  obtain ⟨ε, hε, -, -, h1⟩ := h.short
  obtain ⟨ε', hε', -, -, h2⟩ := h'.short
  have hm := lt_min hε hε'
  have m1 := min_le_left ε ε'
  have m2 := min_le_right ε ε'
  have ht : t ∈ Ioo (t - min ε ε') (t + min ε ε') := ⟨by linarith, by linarith⟩
  filter_upwards [h1 _ _ (by linarith) (by linarith) ht, h2 _ _ (by linarith) (by linarith) ht] with y h3 h4
  exact h3.trans h4.symm

/-- There are points off the arc near its point. -/
theorem ArcAt.neBot (h : ArcAt K x t) : (𝓝[Kᶜ] (x t)).NeBot := by
  obtain ⟨a, b, ht, hc, hi, hK⟩ := h
  have := neBot_off_arc hc hi ht
  rwa [show 𝓝[Kᶜ] (x t) = 𝓝[(x '' Icc a b)ᶜ] (x t) from
    nhdsWithin_eq_iff_eventuallyEq.2 (hK.mono fun y hy => propext (not_congr hy))]

/-- The arc in another clock. -/
theorem ArcAt.move {θ : ℝ → ℝ} {s r : ℝ} (hθ : Fol x x' s r θ) (ht : t ∈ Ioo s r) (h : ArcAt K x' (θ t)) :
    ArcAt K x t := by
  obtain ⟨ε, hε, hc, hi, hK⟩ := h.short
  have htI := Ioo_subset_Icc_self ht
  have h1 : ContinuousAt θ t := hθ.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 (inter_mem (Icc_mem_nhds ht.1 ht.2)
    (h1.preimage_mem_nhds (Icc_mem_nhds (show θ t - ε < θ t by linarith) (show θ t < θ t + ε by linarith))))
  have hsub : ∀ m ∈ Icc (t - δ / 2) (t + δ / 2), m ∈ Icc s r ∧ θ m ∈ Icc (θ t - ε) (θ t + ε) := fun m hm => hd (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm.1, hm.2])
  have hl : t - δ / 2 ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨le_rfl, by linarith⟩
  have hr : t + δ / 2 ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨by linarith, le_rfl⟩
  have hm : t ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨by linarith, by linarith⟩
  have hθc : ContinuousOn θ (Icc (t - δ / 2) (t + δ / 2)) := hθ.cont.mono fun m hm => (hsub m hm).1
  have himg : x '' Icc (t - δ / 2) (t + δ / 2) = x' '' Icc (θ (t - δ / 2)) (θ (t + δ / 2)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨m, hm', rfl⟩
      exact ⟨θ m, ⟨hθ.mono.monotoneOn (hsub _ hl).1 (hsub m hm').1 hm'.1,
        hθ.mono.monotoneOn (hsub m hm').1 (hsub _ hr).1 hm'.2⟩, hθ.pos m (hsub m hm').1⟩
    · rintro _ ⟨n, hn, rfl⟩
      obtain ⟨m, hm', rfl⟩ := intermediate_value_Icc (hl.2) hθc hn
      exact ⟨m, hm', (hθ.pos m (hsub m hm').1).symm⟩
  refine ⟨t - δ / 2, t + δ / 2, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · exact (hc.comp hθc fun m hm => (hsub m hm).2).congr fun m hm => (hθ.pos m (hsub m hm).1).symm
  · intro m hm' n hn he
    rw [← hθ.pos m (hsub m hm').1, ← hθ.pos n (hsub n hn).1] at he
    exact hθ.mono.injOn (hsub m hm').1 (hsub n hn).1 (hi (hsub m hm').2 (hsub n hn).2 he)
  · rw [himg, ← hθ.pos t htI]
    exact hK _ _ (hsub _ hl).2.1 (hsub _ hr).2.2
      ⟨hθ.mono (hsub _ hl).1 htI (by linarith), hθ.mono htI (hsub _ hr).1 (by linarith)⟩

end Arc

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- What is used of a short fresh ray at the time `t` of the line `exp ∘ u`. -/
structure Seen (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : Fld U) (u : ℝ → ℂ) (t : ℝ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (n : ℤ) (o : ℚ) (g : PlaneField) (v : ℝ) : Prop where
  ok : (cl q ρ n).ok U
  seed : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)
  gd : Gd hk hG F φ w g
  gr : Gr F φ w g
  fits : Fits p.q p h (cl q ρ n) g
  germ : Germ (fun m => Complex.exp (u m)) (ln F φ (sk w i) g) t v
  clock : v < o
  stop : N30_2Fin.stp (some (o : ℝ)) (around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w i)) (ray F φ (sk w i) g) = o
  log : ∀ᶠ m in 𝓝 t, Complex.exp (u m) ∈ points (cl q ρ n).win ∧ (cl q ρ n).sh.log (Complex.exp (u m)) = u m
  arc : ArcAt (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace (fun m => Complex.exp (u m)) t
  ext : ∀ᶠ y in 𝓝 (Complex.exp (u t)), y ∉ (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace →
    pt (y - sk w i) ∈ (ray F φ (sk w i) g).domain o

theorem Short.seen {u : ℝ → ℂ} (hu : Continuous u) {t : ℝ} {i : ℕ} {q : ℚ × ℚ} {ρ : ℚ} {n : ℤ} {o : ℚ}
    {g : PlaneField} {v s r : ℝ} {B : Set ℂ} (H : Short hk hG F φ w h u t i q ρ n o g v s r B)
    (hi : InjOn (fun m => Complex.exp (u m)) (Icc s r)) : Seen hk hG F φ w h u t i q ρ n o g v := by
  have hρ : 0 < (ρ : ℝ) := by
    have h1 := H.ok.pos
    change 0 < ((2 * ρ : ℚ) : ℝ) at h1
    push_cast at h1
    linarith
  refine ⟨H.ok, H.seed, H.gd, H.gr, H.fits, H.germ, H.clock, H.stop, ?_, ?_, H.exterior⟩
  · filter_upwards [Icc_mem_nhds H.left H.right] with m hm
    refine ⟨?_, H.log m hm⟩
    rw [cl_win]
    exact inside_sub_collar _ hρ (subset_closure (H.inside m hm))
  · refine ⟨s, r, ⟨H.left, H.right⟩, (Complex.continuous_exp.comp hu).continuousOn, hi, ?_⟩
    filter_upwards [H.isOpen.mem_nhds H.mem] with y hy
    exact ⟨fun h1 => H.only ⟨h1, hy⟩, fun h1 => H.covers h1⟩

/-- The same at a path with the same points and logarithms. -/
theorem Seen.move {u u' : ℝ → ℂ} {θ : ℝ → ℝ} {s r t : ℝ} (hθ : Fol u u' s r θ) (ht : t ∈ Ioo s r) {i : ℕ} {q : ℚ × ℚ}
    {ρ : ℚ} {n : ℤ} {o : ℚ} {g : PlaneField} {v : ℝ} (H : Seen hk hG F φ w h u' (θ t) i q ρ n o g v) :
    Seen hk hG F φ w h u t i q ρ n o g v := by
  have hθ' : Fol (fun m => Complex.exp (u m)) (fun m => Complex.exp (u' m)) s r θ :=
    ⟨hθ.cont, hθ.mono, fun m hm => congrArg Complex.exp (hθ.pos m hm)⟩
  have hN := Icc_mem_nhds ht.1 ht.2
  have he := hθ.pos t (Ioo_subset_Icc_self ht)
  have hgerm : Germ (fun m => Complex.exp (u m)) (fun m => Complex.exp (u' m)) t (θ t) := by
    have hε : 0 < min (t - s) (r - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    exact ⟨_, hε, θ, rfl, hθ'.mono' (by linarith [min_le_left (t - s) (r - t)])
      (by linarith [min_le_right (t - s) (r - t)])⟩
  refine ⟨H.ok, H.seed, H.gd, H.gr, H.fits, hgerm.trans H.germ, H.clock, H.stop, ?_, H.arc.move hθ' ht, he ▸ H.ext⟩
  filter_upwards [(hθ.cont.continuousAt hN).eventually H.log, hN] with m h1 h2
  rwa [hθ.pos m h2] at h1

end IGBlueprint.PrintedP5
