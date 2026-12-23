import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Pockets

/-!
# Node 47.3: the limit of the continued paths

Let `Z d` be simple curves in the closed disc which miss `0`, with tips `τ d`. Suppose that two of them agree after beginnings in any
neighbourhood `V` of `0` as soon as both tips are close to `0`, and that tips come arbitrarily close to `0`. Then there is one simple curve
`X` from `0` which agrees with all `Z d` in this sense (`exists_limit`), and only one (`limit_unique`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_2Fin (part_of aff_mem no_rest run_mem)

local notation "𝕀" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem small_nhd (z : Sph) {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 z, ∀ x ∈ V, ∀ y ∈ V, sdist x y ≤ ε := by
  refine ⟨Metric.ball z (ε / Real.pi), Metric.ball_mem_nhds z (div_pos hε Real.pi_pos), fun x hx y hy => ?_⟩
  have h1 : dist x y ≤ 2 * (ε / Real.pi) := by
    have h2 := dist_triangle_right x y z
    rw [Metric.mem_ball] at hx hy; linarith
  refine (sdist_le_dist x y).trans ?_
  calc Real.pi / 2 * dist x y ≤ Real.pi / 2 * (2 * (ε / Real.pi)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ε := by field_simp

theorem trace_zero_part (c : Curve) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : (c.part 0 s).trace = c.run '' Icc 0 s :=
  trace_part c le_rfl hs.1.le hs.2.le

theorem image_glue (c : Curve) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : c.run '' Icc 0 b = c.run '' Icc 0 a ∪ c.run '' Icc a b := by
  rw [← image_union, Icc_union_Icc_eq_Icc ha hab]

theorem tendsto_parts (c : Curve) {ι : Type} {l : Filter ι} {a b : ι → ℝ} {a' b' : ℝ} (ha : Tendsto a l (𝓝 a')) (hb : Tendsto b l (𝓝 b')) :
    Tendsto (fun i => c.part (a i) (b i)) l (𝓝 (c.part a' b')) := by
  simp only [CurveMeas.part_eq_partOf]
  exact ((continuous_ofRaw.comp CurveMeas.continuous_partOf).tendsto (c.rep, a', b')).comp
    (tendsto_const_nhds.prodMk_nhds (ha.prodMk_nhds hb))

/-- A curve whose tail is a tail of a simple curve does not come back in this tail. -/
theorem tail_inj {X Y : Curve} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (h : X.part s 1 = Y.part t 1) (hY : Y.Simple)
    (hX : X.start ≠ X.finish) : InjOn X.run (Icc s 1) := by
  set P := X.part s 1 with hP
  set F : ℝ → Sph := fun x => X.run (s + (1 - s) * x) with hF
  set G : ℝ → Sph := fun x => Y.run (t + (1 - t) * x) with hG
  have cF : ContinuousOn F 𝕀 := ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  have cG : ContinuousOn G 𝕀 := ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have ds : 0 < 1 - s := by linarith [hs.2]
  have dt : 0 < 1 - t := by linarith [ht.2]
  have iG : InjOn G 𝕀 := fun x hx y hy e => by
    have hx' := aff_mem ht.2.le hx
    have hy' := aff_mem ht.2.le hy
    have := hY ⟨ht.1.trans hx'.1, hx'.2⟩ ⟨ht.1.trans hy'.1, hy'.2⟩ e
    exact mul_left_cancel₀ dt.ne' (by linarith)
  obtain ⟨ψ, hψ⟩ := exists_clock_inj cG iG
  have hPs : P.Simple := by rw [h]; exact hψ.simple iG
  have hne : ∃ x ∈ 𝕀, ∃ y ∈ 𝕀, F x ≠ F y := by
    refine ⟨0, mem0, 1, mem1, fun e => ?_⟩
    have a0 : P.start = F 0 := (run_part_zero X s 1).trans (by simp [hF])
    have a1 : P.finish = F 1 := (run_part_one X s 1).trans (by simp [hF])
    exact zero_ne_one (hPs mem0 mem1 (a0.trans (e.trans a1.symm)))
  obtain ⟨φ, hφ⟩ := exists_clock cF hne
  have hφ : Clock P F φ := hφ
  have key : ∀ x ∈ Icc s 1, ∀ y ∈ Icc s 1, x < y → X.run x ≠ X.run y := fun x hx y hy hxy e => by
    have back : ∀ z ∈ Icc s 1, (z - s) / (1 - s) ∈ 𝕀 ∧ F ((z - s) / (1 - s)) = X.run z := fun z hz =>
      ⟨⟨div_nonneg (by linarith [hz.1]) ds.le, (div_le_one ds).2 (by linarith [hz.2])⟩, by
        simp only [hF]; rw [mul_div_cancel₀ _ ds.ne', add_sub_cancel]⟩
    obtain ⟨mx, ex⟩ := back x hx
    obtain ⟨my, ey⟩ := back y hy
    have h1 : φ ((x - s) / (1 - s)) = φ ((y - s) / (1 - s)) :=
      hPs (hφ.mem mx) (hφ.mem my) (by rw [hφ.run _ mx, hφ.run _ my, ex, ey, e])
    have h2 := no_rest X (a := x) (b := y) ⟨hs.1.trans hx.1, hx.2⟩ ⟨hs.1.trans hy.1, hy.2⟩ hxy fun z hz => by
      have hz' : z ∈ Icc s 1 := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
      obtain ⟨mz, ez⟩ := back z hz'
      have h3 : φ ((z - s) / (1 - s)) = φ ((x - s) / (1 - s)) := le_antisymm
        ((hφ.mono (div_le_div_of_nonneg_right (by linarith [hz.2]) ds.le)).trans h1.ge)
        (hφ.mono (div_le_div_of_nonneg_right (by linarith [hz.1]) ds.le))
      rw [← ez, ← ex, ← hφ.run _ mz, ← hφ.run _ mx, h3]
    exact hX (h2 1 mem1).symm
  intro x hx y hy e
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd e (key x hx y hy h1)
  · exact h1
  · exact absurd e.symm (key y hy x hx h1)

variable {ι : Type} {Z : ι → Curve} {τ : ι → Sph} {A : Set Sph} {B B₀ : Set ι}

/-- The curve `X` agrees with the curves from late tips. -/
def Late (A : Set Sph) (B : Set ι) (τ : ι → Sph) (Z : ι → Curve) (X : Curve) : Prop :=
  ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, τ d ∈ N → Joined A V X (Z d)

/-- **There is at most one limit.** -/
theorem limit_unique (hL : ∀ N ∈ 𝓝 (pt 0), ∃ d ∈ B₀, τ d ∈ N) {X Y : Curve} (hX : Late A B₀ τ Z X) (hY : Late A B₀ τ Z Y) : X = Y := by
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨V, hV, h1⟩ := small_nhd (pt 0) (half_pos hε)
  obtain ⟨N, hN, h2⟩ := hX V hV
  obtain ⟨N', hN', h3⟩ := hY V hV
  obtain ⟨d, hd, hd'⟩ := hL _ (inter_mem hN hN')
  have h4 := dist_le_of_joined h1 (h2 d hd hd'.1)
  have h5 := dist_le_of_joined h1 (h3 d hd hd'.2)
  have h6 := dist_triangle_right X Y (Z d)
  linarith

/-- The family of the paths from the tips. -/
structure Family (A : Set Sph) (B B₀ : Set ι) (τ : ι → Sph) (Z : ι → Curve) : Prop where
  sub : B₀ ⊆ B
  closed : IsClosed A
  off : pt 0 ∉ A
  simple : ∀ d ∈ B, (Z d).Nontrivial → (Z d).Simple
  miss : ∀ d ∈ B, pt 0 ∉ (Z d).trace
  late : ∀ N ∈ 𝓝 (pt 0), ∃ d ∈ B₀, τ d ∈ N
  agree : ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, ∀ d' ∈ B, τ d ∈ N → τ d' ∈ N → Joined A V (Z d) (Z d')

/-- **The limit curve, before its regularity**: its ends and the common tails. -/
theorem Family.exists_raw (h : Family A B B₀ τ Z) : ∃ X : Curve, X.start = pt 0 ∧ X.finish ≠ pt 0 ∧ Late A B τ Z X := by
  have hV : ∀ n : ℕ, Metric.ball (pt 0) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (pt 0) := fun n => Metric.ball_mem_nhds _ (by positivity)
  choose N hN hNJ using fun n => h.agree _ (hV n)
  have hsel : ∀ n : ℕ, ∃ d ∈ B₀, τ d ∈ Metric.ball (pt 0) (1 / ((n : ℝ) + 1)) ∩ ⋂ m ∈ Finset.range (n + 1), N m := fun n =>
    h.late _ (inter_mem (hV n) ((Filter.biInter_finset_mem _).2 fun m _ => hN m))
  choose e he heN using hsel
  have hin : ∀ m n, m ≤ n → τ (e n) ∈ N m := fun m n hmn =>
    mem_iInter₂.1 (heN n).2 m (Finset.mem_range.2 (Nat.lt_succ_of_le hmn))
  have hJ : ∀ k n m : ℕ, k ≤ n → k ≤ m → Joined A (Metric.ball (pt 0) (1 / ((k : ℝ) + 1))) (Z (e n)) (Z (e m)) := fun k n m hn hm =>
    hNJ k _ (h.sub (he n)) _ (h.sub (he m)) (hin k n hn) (hin k m hm)
  have hτ : Tendsto (fun n => τ (e n)) atTop (𝓝 (pt 0)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg (x := τ (e n)) (y := pt 0)) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    exact (Metric.mem_ball.1 (heN n).1).le
  -- the sequence converges
  have hC : CauchySeq fun n => Z (e n) := by
    refine cauchySeq_of_le_tendsto_0 (fun k : ℕ => Real.pi * (1 / ((k : ℝ) + 1))) (fun n m k hn hm => ?_) ?_
    · refine dist_le_of_joined (fun x hx y hy => ?_) (hJ k n m hn hm)
      have h1 := dist_triangle_right x y (pt 0)
      rw [Metric.mem_ball] at hx hy
      refine (sdist_le_dist x y).trans ?_
      nlinarith [Real.pi_pos]
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Real.pi
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete hC
  set f := (Z (e 0)).finish with hf
  have hfin : ∀ n, (Z (e n)).finish = f := fun n => (hJ 0 n 0 (Nat.zero_le _) le_rfl).finish
  have f0 : f ≠ pt 0 := fun hh => h.miss _ (h.sub (he 0)) (hh ▸ run_mem _ mem1)
  have hXf : X.finish = f := by
    have h1 := (N17_2Ends.continuous_finish.tendsto X).comp hX
    exact tendsto_nhds_unique (h1.congr fun n => hfin n) tendsto_const_nhds
  have hXs : X.start = pt 0 := by
    have h1 := (N4_3Start.continuous_start.tendsto X).comp hX
    refine tendsto_nhds_unique h1 (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
      (fun n => dist_nonneg (x := (Z (e n)).start) (y := pt 0)) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat))
    obtain ⟨s, hs, t, ht, h2, -⟩ := hJ n n n le_rfl le_rfl
    have h3 : (Z (e n)).start ∈ (Z (e n)).run '' Icc 0 s := ⟨0, ⟨le_rfl, hs.1.le⟩, rfl⟩
    rw [← trace_zero_part _ hs] at h3
    exact (Metric.mem_ball.1 (h2 (Or.inl h3)).1).le
  refine ⟨X, hXs, hXf ▸ f0, fun V hV => ?_⟩
  have hV' : interior V ∩ (Aᶜ ∩ {f}ᶜ) ∈ 𝓝 (pt 0) :=
    inter_mem (interior_mem_nhds.2 hV) (inter_mem (h.closed.isOpen_compl.mem_nhds h.off) (isOpen_compl_singleton.mem_nhds f0.symm))
  have hVo : IsOpen (interior V ∩ (Aᶜ ∩ {f}ᶜ)) := isOpen_interior.inter (h.closed.isOpen_compl.inter isOpen_compl_singleton)
  obtain ⟨W, hW, hWc, hWV⟩ := exists_mem_nhds_isClosed_subset hV'
  obtain ⟨M, hM, hMJ⟩ := h.agree W hW
  refine ⟨M ∩ N 0, inter_mem hM (hN 0), fun d hd hdN => ?_⟩
  have hdf : (Z d).finish = f := (hNJ 0 d hd (e 0) (h.sub (he 0)) hdN.2 (hin 0 0 le_rfl)).finish
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hτ.eventually_mem hM)
  obtain ⟨s, hs, t, ht, a1, a2, a3⟩ := limit_tails (X := X) (Y := Z d) (G := fun n => Z (e (n + n₀)))
    (hX.comp (tendsto_add_atTop_nat n₀)) (by rw [hXs, hXf]; exact f0.symm) hWc fun n => by
      obtain ⟨s, hs, t, ht, b1, b2⟩ := hMJ _ (h.sub (he (n + n₀))) d hd (hn₀ _ (Nat.le_add_left _ _)) hdN.1
      refine ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, ?_, ?_, b2⟩
      · rw [← trace_zero_part _ hs]; exact fun x hx => (b1 (Or.inl hx)).1
      · rw [← trace_zero_part _ ht]; exact fun x hx => (b1 (Or.inr hx)).1
  have fW : f ∉ W := fun hh => (hWV hh).2.2 rfl
  have hY1 : (Z d).run 1 = f := hdf
  have ht1 : t < 1 := ht.2.lt_of_ne fun e1 => fW (a2 ⟨1, ⟨zero_le_one, e1.ge⟩, hY1⟩)
  -- a little later
  have hYc := N17_2Window.continuous_run (Z d)
  have htV : (Z d).run t ∈ interior V ∩ (Aᶜ ∩ {f}ᶜ) := hWV (a2 ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 (hVo.preimage hYc) t htV
  obtain ⟨t', htt, ht'⟩ := exists_between (lt_min ht1 (show t < t + δ by linarith))
  have ht'1 := ht'.trans_le (min_le_left _ _)
  have ht'2 := ht'.trans_le (min_le_right _ _)
  have hYV : (Z d).run '' Icc 0 t' ⊆ interior V ∩ (Aᶜ ∩ {f}ᶜ) := by
    rw [image_glue _ ht.1 htt.le]
    refine union_subset (a2.trans hWV) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hδV (show x ∈ Metric.ball t δ by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hnt : ((Z d).part t 1).Nontrivial := by
    rw [Curve.Nontrivial, trace_part _ ht.1 ht.2 le_rfl]
    exact ⟨_, ⟨t, ⟨le_rfl, ht.2⟩, rfl⟩, _, ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩, fun e1 => fW (hY1 ▸ e1 ▸ a2 ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)⟩
  obtain ⟨c, hc, c1, c2, c3⟩ := cut_common ht.2 hs.2 a3 hnt ⟨htt.le, ht'1.le⟩
  have hXV : X.run '' Icc 0 c ⊆ interior V ∩ (Aᶜ ∩ {f}ᶜ) := by
    rw [image_glue _ hs.1 hc.1]
    refine union_subset (a1.trans hWV) ?_
    rw [← trace_part X hs.1 hc.1 hc.2, c1, trace_part _ ht.1 htt.le ht'1.le]
    exact (image_mono (Icc_subset_Icc_left ht.1)).trans hYV
  have hc1 : c < 1 := hc.2.lt_of_ne fun e1 => by
    have h1 := hXV ⟨c, ⟨hs.1.trans hc.1, le_rfl⟩, rfl⟩
    refine h1.2.2 ?_
    rw [e1]; exact hXf
  have hc0 : 0 < c := (hs.1.trans hc.1).lt_of_ne fun e1 => by
    rw [← e1] at c3
    have h1 : (Z d).run t' = pt 0 := c3.symm.trans hXs
    exact h.miss d hd (h1 ▸ run_mem _ ⟨ht.1.trans htt.le, ht'1.le⟩)
  refine ⟨c, ⟨hc0, hc1⟩, t', ⟨ht.1.trans_lt htt, ht'1⟩, ?_, c2⟩
  rw [trace_zero_part _ ⟨hc0, hc1⟩, trace_zero_part _ ⟨ht.1.trans_lt htt, ht'1⟩]
  exact (union_subset hXV hYV).trans fun x hx => ⟨interior_subset hx.1, hx.2.1⟩

end IGBlueprint.Lib.N47_3Fin
