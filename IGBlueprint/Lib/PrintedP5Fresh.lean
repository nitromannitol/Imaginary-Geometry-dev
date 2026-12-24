import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N25_1Replay

/-!
# IG IV, Theorem 1.7: short fresh rays along a line

Near any positive time `t` the line is covered by an ordinary ray from a rational seed, read in one disk away from `0`,
with a short past, and stopped at a rational clock before its exit from the inner disk. Near the point at time `t` the
stopped ray has no other points than those of one piece of the line round `t`, and it contains this piece (`Short`).

`short_ray`: for one field; `ae_short_ray`: almost surely at all positive times of the line at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background} {φ : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- The curve of the ray from `z`, run to the clock `o` or to its exit from the disk `(q, ρ)`. -/
def rayCut (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (z : ℂ) (g : PlaneField) (q : ℚ × ℚ) (ρ : ℚ) (o : Option ℝ) :
    Curve :=
  ((ray F φ z g).prefixTo (N30_2Fin.stp o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (ray F φ z g))).map (translate z)

/-- The ray from the seed `sk w i`, in the disk `(q, ρ)` with the logarithm number `n` and stopped at the clock `o`,
follows the path `exp ∘ u` over the times `[s, r]` round `t`, and has near the point at time `t` no other points.
After the time `v` of this point it stays in the neighbourhood `B`, and it visits every point of `B` once (`ahead`, `once`):
so it closes no pocket at the point before it is stopped. -/
structure Short (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : Fld U) (u : ℝ → ℂ) (t : ℝ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (n : ℤ) (o : ℚ) (g : PlaneField) (v s r : ℝ)
    (B : Set ℂ) : Prop where
  ok : (cl q ρ n).ok U
  seed : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)
  gd : Gd hk hG F φ w g
  gr : Gr F φ w g
  fits : Fits p.q p h (cl q ρ n) g
  germ : Germ (fun m => Complex.exp (u m)) (ln F φ (sk w i) g) t v
  fresh : Fr (ln F φ (sk w i) g) v
  clock : v < o
  stop : N30_2Fin.stp (some (o : ℝ)) (around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w i)) (ray F φ (sk w i) g) = o
  left : s < t
  right : t < r
  isOpen : IsOpen B
  mem : Complex.exp (u t) ∈ B
  inside : ∀ m ∈ Icc s r, Complex.exp (u m) ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)
  log : ∀ m ∈ Icc s r, (cl q ρ n).sh.log (Complex.exp (u m)) = u m
  covers : (fun m => Complex.exp (u m)) '' Icc s r ⊆ (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace
  only : (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace ∩ B ⊆ (fun m => Complex.exp (u m)) '' Icc s r
  away : sk w i ∉ B
  ahead : ∀ m ∈ Icc v (o : ℝ), ln F φ (sk w i) g m ∈ B
  once : ∀ m ≤ (o : ℝ), ∀ m' ≤ (o : ℝ), ln F φ (sk w i) g m ∈ B → ln F φ (sk w i) g m' = ln F φ (sk w i) g m → m' = m

/-- The points of a stopped ray: its seed and its positions. -/
theorem trace_cut {g : PlaneField} {i : ℕ} (hg : Gd hk hG F φ w g) (o : ℝ) :
    (((ray F φ (sk w i) g).prefixTo o).map (translate (sk w i))).finiteTrace =
      insert (sk w i) (ln F φ (sk w i) g '' Iic o) := by
  have he := (hg.rd i).nice
  rw [N25_1.finiteTrace_map_eq he.cont (N22_1Fin.Starts.tendsto he.full.st)]
  show (fun y => y + sk w i) '' insert 0 ((ray F φ (sk w i) g).η '' Iic o) = _
  rw [image_insert_eq, zero_add, image_image]
  rfl

/-- **A short fresh ray at one time.** -/
theorem short_ray (hh : Gh hk hG F φ w h) {u : ℝ → ℂ} (hu : Continuous u) {t : ℝ}
    (hU : Complex.exp (u t) ∈ points U) (H : Fl hk hG F φ w p h u t) {ε : ℝ} (hε : 0 < ε) {N : Set ℝ}
    (hN : N ∈ 𝓝 t) :
    ∃ i q ρ n o g v s r B, Short hk hG F φ w h u t i q ρ n o g v s r B ∧ Icc s r ⊆ N ∧
      (rayCut F φ (sk w i) g q ρ (some (o : ℝ))).finiteTrace ⊆ Metric.ball (Complex.exp (u t)) ε := by
  set x := Complex.exp (u t) with hx
  obtain ⟨d, l, hall, hxd, hl0, hover, hlx, -⟩ := exists_travel hU (c := u t) rfl
  obtain ⟨q, ρ, rfl, hρ, hok⟩ := allowed_cases hall
  -- the label
  have h2 : ((2 * ρ : ℚ) : ℝ) = 2 * (ρ : ℝ) := by push_cast; rfl
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    have := (hok 0).notMem
    change (0 : ℂ) ∉ Metric.ball (ratC q) ((2 * ρ : ℚ) : ℝ) at this
    rwa [h2] at this
  obtain ⟨n, hn⟩ := exists_label (q := ratC q) (ρ := 2 * (ρ : ℝ)) (by linarith) h0 hl0 hover
  have hwin := cl_win q ρ n
  have hxc : x ∈ points (TravelDisk.collar ⟨ratC q, ρ⟩) := inside_sub_collar _ hρ (subset_closure hxd)
  obtain ⟨g, ⟨hg, hgr⟩, hf⟩ := hh _ (hok n)
  have hlog : (cl q ρ n).sh.log x = u t := (hn hxc).symm.trans hlx
  -- a seed so near that the whole past is in a small ball
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (TravelDisk.inside ⟨ratC q, ρ⟩).isOpen _ hxd
  have hm : 0 < min ε δ / 2 := by have := lt_min hε hδ; linarith
  obtain ⟨j, v, v', hv, hfr, hgm, hpast⟩ := H.chart (hok n) hg hf (by rw [hwin]; exact hxc) hlog hm
  have hR : Ridge (ln F φ (rs j) g) (rs j) := (hg.rd (j + 1)).ridge
  have hzb : rs j ∈ Metric.ball x (min ε δ) :=
    Metric.closedBall_subset_ball (by linarith)
      (Metric.closure_ball_subset_closedBall (seed_mem hR hpast))
  have hpast' : ∀ m ≤ v', ln F φ (rs j) g m ∈ Metric.ball x (min ε δ) := fun m hm' =>
    Metric.ball_subset_ball (by linarith) (hpast m hm')
  have hin : Metric.ball x (min ε δ) ⊆ points (TravelDisk.inside ⟨ratC q, ρ⟩) :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball
  -- the times
  obtain ⟨d₁, hd₁, -, hinj⟩ := H.locArc
  have hnear : ∀ᶠ m in 𝓝 t, (m ∈ N ∧ m ∈ Icc (t - d₁) (t + d₁)) ∧ Complex.exp (u m) ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩) ∧
      (cl q ρ n).sh.log (Complex.exp (u m)) = u m := by
    filter_upwards [hN, Icc_mem_nhds (show t - d₁ < t by linarith) (show t < t + d₁ by linarith), log_near hu.continuousAt hl0 hover hxc hlx,
      (Complex.continuous_exp.comp hu).continuousAt
        ((TravelDisk.inside ⟨ratC q, ρ⟩).isOpen.mem_nhds hxd)] with m m1 m0 m2 m3
    exact ⟨⟨m1, m0⟩, m3, (hn m2.1).symm.trans m2.2⟩
  obtain ⟨η, hη, σ, hσt, hσ, hsm⟩ := germ_small hgm hnear (Iio_mem_nhds hv)
  have ml : t - η ∈ Icc (t - η) (t + η) := ⟨le_rfl, by linarith⟩
  have mt : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
  have mr : t + η ∈ Icc (t - η) (t + η) := ⟨by linarith, le_rfl⟩
  have hσl : σ (t - η) < v := hσt ▸ hσ.mono ml mt (by linarith)
  have hσr : v < σ (t + η) := hσt ▸ hσ.mono mt mr (by linarith)
  -- the earlier past, with the seed, is a closed set without the point
  set K := closure (ln F φ (rs j) g '' (Iic v \ Ioo (σ (t - η)) (σ (t + η)))) with hK
  have hlow : ∀ m ≤ σ (t - η), ln F φ (rs j) g m ∈ ln F φ (rs j) g '' (Iic v \ Ioo (σ (t - η)) (σ (t + η))) :=
    fun m hm' => ⟨m, ⟨hm'.trans hσl.le, fun h' => absurd h'.1 (not_lt.2 hm')⟩, rfl⟩
  have hzK : rs j ∈ K := seed_mem hR hlow
  have hxK : x ∉ K := by
    have := hfr _ (Ioo_mem_nhds hσl hσr)
    rwa [hgm.pos] at this
  -- the clock is so near that the ray does not come back to the earlier past
  obtain ⟨c, hvc, hc⟩ : ∃ c > v, ∀ m ∈ Icc v c, ln F φ (rs j) g m ∈ Kᶜ := by
    have hx' : ln F φ (rs j) g v ∈ Kᶜ := by rw [hgm.pos]; exact hxK
    obtain ⟨δ', hδ', hd⟩ := Metric.mem_nhds_iff.1
      (hR.cont.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx'))
    refine ⟨v + δ' / 2, by linarith, fun m hm' => hd ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm'.1, hm'.2]
  obtain ⟨o, ho1, ho⟩ := exists_rat_btwn (lt_min hσr hvc)
  have ho2 : (o : ℝ) < σ (t + η) := ho.trans_le (min_le_left _ _)
  have hoc : (o : ℝ) < c := ho.trans_le (min_le_right _ _)
  have hov : (o : ℝ) < v' := ho2.trans (hsm _ mr).2
  obtain ⟨r, hr, hro⟩ : (o : ℝ) ∈ σ '' Icc t (t + η) :=
    intermediate_value_Icc (by linarith) (hσ.cont.mono (Icc_subset_Icc (by linarith) le_rfl))
      ⟨hσt.le.trans ho1.le, ho2.le⟩
  have htr : t < r := lt_of_le_of_ne hr.1 fun he => by rw [← he, hσt] at hro; exact ho1.ne hro
  have hsub : Icc (t - η) r ⊆ Icc (t - η) (t + η) := Icc_subset_Icc le_rfl hr.2
  have mr' : r ∈ Icc (t - η) (t + η) := ⟨by linarith, hr.2⟩
  -- the exit is later
  have hexit : (o : ℝ) ≤ (ray F φ (rs j) g).exitTime (around (TravelDisk.inside ⟨ratC q, ρ⟩) (rs j)) := by
    by_contra hcon
    have hbd : Bornology.IsBounded (points (TravelDisk.inside ⟨ratC q, ρ⟩)) := by
      show Bornology.IsBounded (points (ballWin _ _))
      rw [points_ball]; exact Metric.isBounded_ball
    exact (exit_facts (hg.rd (j + 1)).nice (hin hzb) hbd).2
      (hin (hpast' _ ((not_le.1 hcon).le.trans hov.le)))
  have hstop : N30_2Fin.stp (some (o : ℝ)) (around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w (j + 1)))
      (ray F φ (sk w (j + 1)) g) = o := min_eq_left hexit
  have htrace : (rayCut F φ (sk w (j + 1)) g q ρ (some (o : ℝ))).finiteTrace =
      insert (rs j) (ln F φ (rs j) g '' Iic (o : ℝ)) := by
    unfold rayCut
    rw [hstop]
    exact trace_cut (i := j + 1) hg o
  refine ⟨j + 1, q, ρ, n, o, g, v, t - η, r, Kᶜ, ?_, fun m hm' => (hsm m (hsub hm')).1.1.1, ?_⟩
  · refine ⟨hok n, hin hzb, hg, hgr, hf, hgm, hfr, ho1, hstop, by linarith, htr, isClosed_closure.isOpen_compl,
      hxK, fun m hm' => (hsm m (hsub hm')).1.2.1, fun m hm' => (hsm m (hsub hm')).1.2.2, ?_, ?_, fun h' => h' hzK,
      fun m hm' => hc m ⟨hm'.1, hm'.2.trans hoc.le⟩, ?_⟩
    · rw [htrace]
      rintro _ ⟨m, hm', rfl⟩
      refine Or.inr ⟨σ m, ?_, hσ.pos m (hsub hm')⟩
      show σ m ≤ o
      rw [← hro]
      exact hσ.mono.monotoneOn (hsub hm') mr' hm'.2
    · rw [htrace]
      rintro y ⟨rfl | ⟨m, hm', rfl⟩, hy⟩
      · exact absurd hzK hy
      · have hm1 : σ (t - η) < m := by
          by_contra hcon
          exact hy (subset_closure (hlow m (not_lt.1 hcon)))
        obtain ⟨m', h1, h2⟩ : m ∈ σ '' Icc (t - η) r :=
          intermediate_value_Icc (by linarith) (hσ.cont.mono hsub) ⟨hm1.le, hro ▸ hm'⟩
        exact ⟨m', h1, by rw [← h2]; exact (hσ.pos m' (hsub h1)).symm⟩
    · -- both times are times of the line, which is an arc near `t`
      have key : ∀ m ≤ (o : ℝ), ln F φ (rs j) g m ∈ Kᶜ → ∃ m' ∈ Icc (t - η) r, σ m' = m := fun m hm' hy => by
        have hm1 : σ (t - η) < m := by
          by_contra hcon
          exact hy (subset_closure (hlow m (not_lt.1 hcon)))
        exact intermediate_value_Icc (by linarith) (hσ.cont.mono hsub) ⟨hm1.le, hro ▸ hm'⟩
      intro m hm' m' hm'' hy he
      obtain ⟨a, ha, rfl⟩ := key m hm' hy
      obtain ⟨a', ha', rfl⟩ := key m' hm'' (by
        have hy' : ln F φ (rs j) g (σ a) ∈ Kᶜ := hy
        have he' : ln F φ (rs j) g m' = ln F φ (rs j) g (σ a) := he
        rwa [he'])
      have h1 : Complex.exp (u a') = Complex.exp (u a) :=
        (hσ.pos a' (hsub ha')).symm.trans (he.trans (hσ.pos a (hsub ha)))
      rw [hinj (hsm a' (hsub ha')).1.1.2 (hsm a (hsub ha)).1.1.2 h1]
  · rw [htrace]
    have hεb : Metric.ball x (min ε δ) ⊆ Metric.ball x ε := Metric.ball_subset_ball (min_le_left _ _)
    rintro y (rfl | ⟨m, hm', rfl⟩)
    · exact hεb hzb
    · exact hεb (hpast' m (le_trans hm' hov.le))

/-- **Short fresh rays at all positive times of the line.** -/
theorem ae_short_ray (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) {u : ℂ} {v : ℝ} (hv : φ * (sd p.q).σ = v) (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, (∀ t > 0, LocArc (offGraph b p u v h).pos t) ∧
      ∀ t > 0, ∀ ε > 0, ∀ N ∈ 𝓝 t, ∃ i q ρ n o g c s r B,
        Short hk hG F φ (Complex.exp u) h (offGraph b p u v h).u t i q ρ n o g c s r B ∧ Icc s r ⊆ N ∧
          (rayCut F φ (sk (Complex.exp u) i) g q ρ (some (o : ℝ))).finiteTrace ⊆
            Metric.ball ((offGraph b p u v h).pos t) ε := by
  filter_upwards [(hb.offGraph hp hk v hu).2, hb.lift hp hk (ae_gst hk hG hF φ (Complex.exp u))] with h h1 h2
  have hh : Gh hk hG F φ (Complex.exp u) h := fun L hL => by
    obtain ⟨g, h3, h4⟩ := h2 L hL
    exact ⟨g, h3.1, h4⟩
  have hc := h1.1
  have hfl : ∀ t > 0, Fl hk hG F φ (Complex.exp u) p h (offGraph b p u v h).u t := fun t ht =>
    fl_of_cont hv hh hc ht
  refine ⟨fun t ht => (hfl t ht).locArc, fun t ht ε hε N hN => ?_⟩
  exact short_ray hh hc.1.1 (hc.1.2.2.1 (mem_range_self t)).1 (hfl t ht) hε hN

end IGBlueprint.PrintedP5
