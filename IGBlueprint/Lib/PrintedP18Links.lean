import IGBlueprint.Lib.PrintedP4PathSame

/-!
# Two paths which are linked near their common starting point have a common start

Two continuous paths `β` and `γ` start at time `s` at the same point `p` and rest nowhere.
Arbitrarily close to `s` a third path, which stays near `p`, runs along a piece of each of them
(`Linked`), and any two of the three go on together from a common piece (`HelperFollow`). Then `β`
and `γ` are the same curve from `s` on, for a short time (`common_start_of_linked`).

The third path carries a piece of `γ` to a piece of `β` (`shared_near`), so the two agree from times
close to `s` on. The matching times stay in a compact interval, and the limit is a common piece
from `s`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.PrintedIV

theorem moves_mono {f : ℝ → ℂ} {s u s' u' : ℝ} (h : Moves f s u) (hs : s ≤ s') (hu : u' ≤ u) :
    Moves f s' u' :=
  fun a b h1 h2 h3 => h a b (hs.trans h1) h2 (h3.trans hu)

/-- The roles of the two paths can be exchanged. -/
theorem helperFollow_symm {β γ : ℝ → ℂ} {t t₁ u v : ℝ} (h : HelperFollow β γ t t₁ u v) :
    HelperFollow γ β t₁ t v u := by
  obtain ⟨A, B, z, a, b, a', b', T, T', φ, χ, α₁, α₂, α₁', α₂', βl, γl, hA, hB, h1, h2, h3, h4,
    hβl, hγl, hφ, hχ, eβ, eγ, αT, αT', H⟩ := h
  refine ⟨B, A, z, a', b', a, b, T', T, χ, φ, α₁', α₂', α₁, α₂, γl, βl, hB, hA, h3, h4, h1, h2,
    hγl, hβl, hχ, hφ, eγ, eβ, αT', αT, fun s₀ t₀ u₀ v₀ k1 k2 k3 k4 e => ?_⟩
  obtain ⟨u, v, a1, a2, a3, a4, a5, a6, a7⟩ := H t₀ s₀ v₀ u₀ k3 k4 k1 k2 e.symm
  exact ⟨v, u, a2, a1, a4, a3, a5.symm, a6.symm, a7.symm⟩

/-- A change of clock after a shift of the first path. -/
theorem clk2_shift {f g : ℝ → ℂ} {s u t v : ℝ} {ψ : ℝ → ℝ} (h : Clk2 f g s u t v ψ) (d : ℝ) :
    Clk2 (fun y => f (y + d)) g (s - d) (u - d) t v fun y => ψ (y + d) := by
  have m : ∀ x ∈ Icc (s - d) (u - d), x + d ∈ Icc s u := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun x hx y hy hxy => h.mono (m x hx) (m y hy) (by linarith), ?_, ?_, ?_,
    fun x hx => h.pos (m x hx)⟩
  · exact ContinuousOn.comp (g := ψ) (f := fun y => y + d) h.cont
      (Continuous.continuousOn (by fun_prop)) m
  · show ψ (s - d + d) = t
    rw [sub_add_cancel]; exact h.left
  · show ψ (u - d + d) = v
    rw [sub_add_cancel]; exact h.right

/-- The second path may be shifted. -/
theorem helperFollow_shift {β γ : ℝ → ℂ} {t t₁ u v : ℝ} (d : ℝ)
    (h : HelperFollow β γ t t₁ u (v + d)) :
    HelperFollow β (fun y => γ (y + d)) (t - d) t₁ u v := by
  obtain ⟨A, B, z, a, b, a', b', T, T', φ, χ, α₁, α₂, α₁', α₂', βl, γl, hA, hB, h1, h2, h3, h4,
    hβl, hγl, hφ, hχ, eβ, eγ, αT, αT', H⟩ := h
  refine ⟨A, B, z, a, b, a' - d, b' - d, T, T', φ, fun y => χ (y + d), α₁, α₂, α₁', α₂', βl,
    fun y => γl (y + d), hA, hB, h1, h2, by linarith, by linarith, hβl,
    hγl.comp (continuous_id.add continuous_const), hφ, clk2_shift hχ d, eβ,
    fun y hy => eγ (y + d) (le_min ?_ ?_), αT, αT', H⟩
  · linarith [hy.trans (min_le_left _ _)]
  · linarith [hy.trans (min_le_right _ _)]

/-- Equal pieces of two paths which rest nowhere give a change of clock. -/
theorem clk_of_piece {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {s u t v : ℝ}
    (su : s < u) (tv : t < v) (mf : Moves f s u) (mg : Moves g t v)
    (e : (bare f).piece s u = (bare g).piece t v) : ∃ ψ, Clk2 f g s u t v ψ :=
  clk_of_cost hf hg su tv mf mg
    (cost_of_eq (by rw [← piece_rawSeg, ← piece_rawSeg]; exact e))

/-- Every point of the second path is a point of the first one. -/
theorem clk2_hit {f g : ℝ → ℂ} {s u t v : ℝ} {ψ : ℝ → ℝ} (h : Clk2 f g s u t v ψ) (su : s ≤ u)
    {y : ℝ} (hy : y ∈ Icc t v) : ∃ x ∈ Icc s u, f x = g y := by
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc su h.cont (by rw [h.left, h.right]; exact hy)
  exact ⟨x, hx, by rw [← h.pos hx, ← e]; rfl⟩

/-- **The path theorem for two starting times**: from a common piece on, the two paths are the same
curve up to the end of one of the two. -/
theorem path_same_from {β γ : ℝ → ℂ} (hβ : Continuous β) (hγ : Continuous γ) {s s' t t₁ : ℝ}
    (st : s' < t) (st₁ : s < t₁) (mβ : Moves β s t₁) (mγ : Moves γ s' t)
    (germ : ∃ g ∈ Ioc s t₁, ∃ g' ∈ Ioc s' t, (bare β).piece s g = (bare γ).piece s' g')
    (follow : ∀ u v, s < u → u < t₁ → s' < v → v < t → HelperFollow β γ t t₁ u v) :
    ∃ u ∈ Ioc s t₁, ∃ v ∈ Ioc s' t, (bare β).piece s u = (bare γ).piece s' v ∧
      (u = t₁ ∨ v = t) := by
  obtain ⟨g, hg, g', hg', e⟩ := germ
  obtain ⟨d, hd⟩ : ∃ d, d = s' - s := ⟨_, rfl⟩
  have hδ : Continuous fun y => γ (y + d) := hγ.comp (continuous_id.add continuous_const)
  have pδ : ∀ v, (bare fun y => γ (y + d)).piece s v = (bare γ).piece s' (v + d) := fun v => by
    refine congrArg Curve.ofFun (funext fun y => congrArg (fun x => pt (γ x)) ?_)
    rw [hd]; ring
  have mδ : Moves (fun y => γ (y + d)) s (t - d) := fun a b h1 h2 h3 hc =>
    mγ (a + d) (b + d) (by linarith) (by linarith) (by linarith) fun x hx => by
      have := hc (x - d) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa using this
  have key := path_same hβ hδ (s := s) (t := t - d) (t₁ := t₁) (by linarith) st₁
    ⟨g' - d, g, by linarith [hg'.1], hg.1, by rwa [max_eq_left hg.2],
      by rwa [max_eq_left (by linarith [hg'.2] : g' - d ≤ t - d)],
      by rw [pδ, sub_add_cancel]; exact e.symm⟩
    fun u v _ h1 h2 h3 h4 _ =>
      helperFollow_shift d (follow u (v + d) h1 h2 (by linarith) (by linarith))
  rcases key with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
  · refine ⟨u, hu, t, ⟨st, le_rfl⟩, ?_, Or.inr rfl⟩
    rw [h, pδ, sub_add_cancel]
  · refine ⟨t₁, ⟨st₁, le_rfl⟩, u + d, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_, Or.inl rfl⟩
    rw [← h, pδ]

/-- A path which rests nowhere is away from its starting point at times close to the start. -/
theorem exists_off {f : ℝ → ℂ} {s t : ℝ} (st : s < t) (m : Moves f s t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x, s < x ∧ x < s + δ ∧ x < t ∧ f x ≠ f s := by
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min st (by linarith : s < s + δ))
  have h := m s b le_rfl hb (hb'.le.trans (min_le_left _ _))
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  refine ⟨x, hx.1.lt_of_ne fun e => hne (by rw [← e]), ?_, ?_, hne⟩
  · exact hx.2.trans_lt (hb'.trans_le (min_le_right _ _))
  · exact hx.2.trans_lt (hb'.trans_le (min_le_left _ _))

/-- **The third path carries a piece of `γ` on.** It runs along `γ` first and stays off the point
`γ x` until `M`, so `γ` runs along all of it, before the time `x`. -/
theorem near_piece {α γ : ℝ → ℂ} (hα : Continuous α) (hγ : Continuous γ)
    {s t a c u₀ u₁ v₀ v₁ M x : ℝ} (mα : Moves α u₀ M) (mγ : Moves γ s t) (sa : s < a) (ac : a < c)
    (cx : c < x) (xt : x < t) (h0 : u₀ < u₁) (h1 : u₁ ≤ M) (h2 : u₀ ≤ v₀) (h3 : v₀ < v₁)
    (h4 : v₁ ≤ M) (e : (bare α).piece u₀ u₁ = (bare γ).piece a c) (off : ∀ u ∈ Icc u₀ M, α u ≠ γ x)
    (follow : ∀ u v, u₀ < u → u < M → s < v → v < t → HelperFollow α γ t M u v) :
    ∃ y₀ y₁, s < y₀ ∧ y₀ < y₁ ∧ y₁ < x ∧ (bare α).piece v₀ v₁ = (bare γ).piece y₀ y₁ := by
  obtain ⟨u, hu, v, hv, e', hend⟩ := path_same_from hα hγ (s := u₀) (s' := a) (t := t) (t₁ := M)
    ((ac.trans cx).trans xt) (h0.trans_le h1) mα (moves_mono mγ sa.le le_rfl)
    ⟨u₁, ⟨h0, h1⟩, c, ⟨ac, (cx.trans xt).le⟩, e⟩
    fun u v k1 k2 k3 k4 => follow u v k1 k2 (sa.trans k3) k4
  obtain ⟨ψ, hψ⟩ := clk_of_piece hα hγ hu.1 hv.1 (moves_mono mα le_rfl hu.2)
    (moves_mono mγ sa.le hv.2) e'
  have vx : v < x := by
    by_contra hcon
    obtain ⟨r, hr, er⟩ := clk2_hit hψ hu.1.le ⟨(ac.trans cx).le, not_lt.1 hcon⟩
    exact off r ⟨hr.1, hr.2.trans hu.2⟩ er
  have uM : u = M := hend.resolve_right (vx.trans xt).ne
  subst uM
  have i0 : v₀ ∈ Icc u₀ u := ⟨h2, h3.le.trans h4⟩
  have i1 : v₁ ∈ Icc u₀ u := ⟨h2.trans h3.le, h4⟩
  exact ⟨ψ v₀, ψ v₁, sa.trans_le (hψ.maps hu.1.le i0).1, hψ.mono i0 i1 h3,
    (hψ.maps hu.1.le i1).2.trans_lt vx, (hψ.restrict h2 h4).piece hα hγ h3⟩

/-- Arbitrarily close to `s` a third path, which stays near `β s`, runs along a piece of `γ` and
along a piece of `β`, and goes on with each of them from every common piece. -/
def Linked (β γ : ℝ → ℂ) (s t t₁ : ℝ) : Prop :=
  ∀ ε > 0, ∃ (α : ℝ → ℂ) (a c a' c' u₀ u₁ v₀ v₁ m M : ℝ),
    Continuous α ∧ Moves α m M ∧ s < a ∧ a < c ∧ c < s + ε ∧ s < a' ∧ a' < c' ∧ c' < s + ε ∧
    m ≤ u₀ ∧ u₀ < u₁ ∧ u₁ ≤ M ∧ m ≤ v₀ ∧ v₀ < v₁ ∧ v₁ ≤ M ∧
    (bare α).piece u₀ u₁ = (bare γ).piece a c ∧ (bare α).piece v₀ v₁ = (bare β).piece a' c' ∧
    (∀ u ∈ Icc m M, dist (α u) (β s) < ε) ∧
    (∀ u v, m < u → u < M → s < v → v < t → HelperFollow α γ t M u v) ∧
    ∀ u v, m < u → u < M → s < v → v < t₁ → HelperFollow α β t₁ M u v

/-- **Linked paths share a piece at times close to `s`.** -/
theorem shared_near {β γ : ℝ → ℂ} (hβ : Continuous β) (hγ : Continuous γ) {s t t₁ : ℝ}
    (st : s < t) (st₁ : s < t₁) (mβ : Moves β s t₁) (mγ : Moves γ s t) (e0 : γ s = β s)
    (link : Linked β γ s t t₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y₀ y₁ a c, s < y₀ ∧ y₀ < y₁ ∧ y₁ < s + δ ∧ y₁ < t ∧ s < a ∧ a < c ∧ c < s + δ ∧ c < t₁ ∧
      (bare γ).piece y₀ y₁ = (bare β).piece a c := by
  obtain ⟨x, sx, xδ, xt, hx⟩ := exists_off st mγ hδ
  obtain ⟨x', sx', xδ', xt', hx'⟩ := exists_off st₁ mβ hδ
  rw [e0] at hx
  obtain ⟨ε, hε, h1, h2, h3, h4⟩ : ∃ ε > 0, ε ≤ dist (γ x) (β s) ∧ ε ≤ dist (β x') (β s) ∧
      ε ≤ x - s ∧ ε ≤ x' - s :=
    ⟨min (min (dist (γ x) (β s)) (dist (β x') (β s))) (min (x - s) (x' - s)),
      lt_min (lt_min (dist_pos.2 hx) (dist_pos.2 hx')) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨α, a, c, a', c', u₀, u₁, v₀, v₁, m, M, hα, mα, sa, ac, hc, sa', ac', hc', mu, hu, uM,
    mv, hv, vM, eγ, eβ, hball, fγ, fβ⟩ := link ε hε
  rcases le_total u₀ v₀ with h | h
  · obtain ⟨y₀, y₁, k1, k2, k3, k4⟩ := near_piece hα hγ (moves_mono mα mu le_rfl) mγ sa ac
      (by linarith) xt hu uM h hv vM eγ
      (fun u hu' he => by
        have := hball u ⟨mu.trans hu'.1, hu'.2⟩
        rw [he] at this; linarith)
      fun u v k1 k2 k3 k4 => fγ u v (mu.trans_lt k1) k2 k3 k4
    exact ⟨y₀, y₁, a', c', k1, k2, k3.trans xδ, k3.trans xt, sa', ac', by linarith, by linarith,
      k4.symm.trans eβ⟩
  · obtain ⟨y₀, y₁, k1, k2, k3, k4⟩ := near_piece hα hβ (moves_mono mα mv le_rfl) mβ sa' ac'
      (by linarith) xt' hv vM h hu uM eβ
      (fun u hu' he => by
        have := hball u ⟨mv.trans hu'.1, hu'.2⟩
        rw [he] at this; linarith)
      fun u v k1 k2 k3 k4 => fβ u v (mv.trans_lt k1) k2 k3 k4
    exact ⟨a, c, y₀, y₁, sa, ac, by linarith, by linarith, k1, k2, k3.trans xδ', k3.trans xt',
      eγ.symm.trans k4⟩

/-- The segment of a path depends continuously on both of its end times. -/
theorem cont_rawSeg_both {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous fun q : ℝ × ℝ => rawSeg f hf q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact OnePoint.continuous_coe.comp (hf.comp (by fun_prop))

/-- **Linked paths have a common start.** -/
theorem common_start_of_linked {β γ : ℝ → ℂ} (hβ : Continuous β) (hγ : Continuous γ) {s t t₁ : ℝ}
    (st : s < t) (st₁ : s < t₁) (mβ : Moves β s t₁) (mγ : Moves γ s t) (e0 : γ s = β s)
    (link : Linked β γ s t t₁)
    (follow : ∀ u v, s < u → u < t₁ → s < v → v < t → HelperFollow β γ t t₁ u v) {b₀ : ℝ}
    (hb₀ : s < b₀) :
    ∃ g ∈ Ioo s b₀, ∃ g' ∈ Ioo s b₀, (bare γ).piece s g = (bare β).piece s g' := by
  -- a point of `β` away from the start, and a start of `γ` which does not see it
  obtain ⟨x₁, sx₁, -, xt₁, hx₁⟩ := exists_off st₁ mβ one_pos
  obtain ⟨y, sy, yt, hy⟩ : ∃ y, s < y ∧ y < t ∧ ∀ r ∈ Icc s y, γ r ≠ β x₁ := by
    have h : ∀ᶠ r in 𝓝 s, γ r ≠ β x₁ :=
      hγ.continuousAt.eventually_ne (by rw [e0]; exact hx₁.symm)
    obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨min (s + ε / 2) ((s + t) / 2), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun r hr => h' ?_⟩
    have := hr.2.trans (min_le_left _ _)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith
  obtain ⟨x₂, sx₂, -, xy₂, hx₂⟩ := exists_off sy (moves_mono mγ le_rfl yt.le) one_pos
  have step : ∀ k : ℕ, ∃ a a' b c : ℝ, s < a ∧ a < s + 1 / ((k : ℝ) + 1) ∧ s < a' ∧
      a' < s + 1 / ((k : ℝ) + 1) ∧ a' ≤ c ∧ c ≤ b ∧ b ≤ t₁ ∧ β c = γ x₂ ∧
      matchCost (rawSeg γ hγ a y) (rawSeg β hβ a' b) = 0 := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨y₀, y₁, a, c, h1, h2, h3, h4, h5, h6, h7, h8, e⟩ :=
      shared_near hβ hγ st st₁ mβ mγ e0 link
        (δ := min (1 / ((k : ℝ) + 1)) (min (x₂ - s) (x₁ - s)))
        (lt_min hk (lt_min (by linarith) (by linarith)))
    have d1 := min_le_left (1 / ((k : ℝ) + 1)) (min (x₂ - s) (x₁ - s))
    have d2 := (min_le_right (1 / ((k : ℝ) + 1)) (min (x₂ - s) (x₁ - s))).trans (min_le_left _ _)
    have d3 := (min_le_right (1 / ((k : ℝ) + 1)) (min (x₂ - s) (x₁ - s))).trans (min_le_right _ _)
    obtain ⟨v, hv, u, hu, e', hend⟩ := path_same_from hγ hβ (s := y₀) (s' := a) (t := t₁) (t₁ := t)
      (h6.trans h8) (h2.trans h4) (moves_mono mγ h1.le le_rfl) (moves_mono mβ h5.le le_rfl)
      ⟨y₁, ⟨h2, h4.le⟩, c, ⟨h6, h8.le⟩, e⟩
      fun u v k1 k2 k3 k4 => helperFollow_symm (follow v u (h5.trans k3) k4 (h1.trans k1) k2)
    obtain ⟨ψ, hψ⟩ := clk_of_piece hγ hβ hv.1 hu.1 (moves_mono mγ h1.le hv.2)
      (moves_mono mβ h5.le hu.2) e'
    have yv : y ≤ v := by
      rcases hend with rfl | rfl
      · exact yt.le
      · by_contra hcon
        obtain ⟨r, hr, er⟩ := clk2_hit hψ hv.1.le (y := x₁) ⟨by linarith, xt₁.le⟩
        exact hy r ⟨h1.le.trans hr.1, hr.2.trans (not_le.1 hcon).le⟩ er
    have i2 : x₂ ∈ Icc y₀ v := ⟨by linarith, xy₂.le.trans yv⟩
    have iy : y ∈ Icc y₀ v := ⟨by linarith, yv⟩
    have hy₀ : y₀ < y := by linarith
    have p := (hψ.restrict le_rfl yv).piece hγ hβ hy₀
    rw [hψ.left, piece_rawSeg _ hγ, piece_rawSeg _ hβ] at p
    exact ⟨y₀, a, ψ y, ψ x₂, h1, by linarith, h5, by linarith, (hψ.maps hv.1.le i2).1,
      hψ.mono.monotoneOn i2 iy xy₂.le, (hψ.maps hv.1.le iy).2.trans hu.2, hψ.pos i2, cost_of_eq p⟩
  choose a a' b c h1 h2 h3 h4 h5 h6 h7 h8 h9 using step
  have small : Tendsto (fun k : ℕ => s + 1 / ((k : ℝ) + 1)) atTop (𝓝 s) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add s
  have la : Tendsto a atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds small (fun k => (h1 k).le) fun k => (h2 k).le
  have la' : Tendsto a' atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds small (fun k => (h3 k).le) fun k => (h4 k).le
  obtain ⟨g, hg, φ, hφ, lb⟩ := (isCompact_Icc (a := s) (b := t₁)).tendsto_subseq
    (x := b) fun k => ⟨((h3 k).le.trans (h5 k)).trans (h6 k), h7 k⟩
  have hcost : matchCost (rawSeg γ hγ s y) (rawSeg β hβ s g) = 0 := by
    have hc : Continuous fun q : ℝ × ℝ × ℝ =>
        matchCost (rawSeg γ hγ q.1 y) (rawSeg β hβ q.2.1 q.2.2) :=
      cont_cost ((cont_rawSeg_both hγ).comp (continuous_fst.prodMk continuous_const))
        ((cont_rawSeg_both hβ).comp continuous_snd)
    have hl : Tendsto (fun k => (a (φ k), a' (φ k), b (φ k))) atTop (𝓝 (s, s, g)) :=
      (la.comp hφ.tendsto_atTop).prodMk_nhds ((la'.comp hφ.tendsto_atTop).prodMk_nhds lb)
    refine tendsto_nhds_unique ((hc.tendsto (s, s, g)).comp hl) ?_
    exact tendsto_const_nhds.congr fun k => (h9 (φ k)).symm
  have sg : s < g := by
    refine hg.1.lt_of_ne fun e => ?_
    have lb' : Tendsto (b ∘ φ) atTop (𝓝 s) := by rw [e]; exact lb
    have lc : Tendsto (fun k => c (φ k)) atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds lb' (fun k => (h3 (φ k)).le.trans (h5 (φ k))) fun k => h6 (φ k)
    have l1 := (hβ.tendsto s).comp lc
    have l2 : Tendsto (fun _ : ℕ => γ x₂) atTop (𝓝 (β s)) := l1.congr fun k => h8 (φ k)
    exact hx₂ ((tendsto_nhds_unique tendsto_const_nhds l2).trans e0.symm)
  obtain ⟨ψ, hψ⟩ := clk_of_cost hγ hβ sy sg (moves_mono mγ le_rfl yt.le)
    (moves_mono mβ le_rfl hg.2) hcost
  obtain ⟨r, hr, hr'⟩ : ∃ r, ψ r < b₀ ∧ r ∈ Ioo s (min y b₀) := by
    have k2 : ContinuousWithinAt ψ (Ioi s) s := by
      refine (hψ.cont s (left_mem_Icc.2 sy.le)).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ioo_mem_nhdsGT sy) Ioo_subset_Icc_self
    have k1 : ∀ᶠ y in 𝓝[>] s, ψ y < b₀ := k2.eventually (gt_mem_nhds (hψ.left.symm ▸ hb₀))
    have k3 : ∀ᶠ r in 𝓝[>] s, r ∈ Ioo s (min y b₀) := Ioo_mem_nhdsGT (lt_min sy hb₀)
    exact (k1.and k3).exists
  have ry : r ≤ y := hr'.2.le.trans (min_le_left _ _)
  have p := (hψ.restrict le_rfl ry).piece hγ hβ hr'.1
  have sψ := hψ.mono (left_mem_Icc.2 sy.le) ⟨hr'.1.le, ry⟩ hr'.1
  rw [hψ.left] at p sψ
  exact ⟨r, ⟨hr'.1, hr'.2.trans_le (min_le_right _ _)⟩, ψ r, ⟨sψ, hr⟩, p⟩

end IGBlueprint.PrintedIV.P18
