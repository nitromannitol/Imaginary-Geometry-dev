import IGBlueprint.Lib.MathlibAll

/-! The logarithm of a nonvanishing holomorphic function on a strip, normalized at the right edge, and its values on
that edge. The edge value is a limit of finite sums of logarithms of values of the function, so it depends
measurably on the function. -/

noncomputable section

open Set Metric Filter Complex
open scoped Topology Real

namespace IGBlueprint.Lib.N79_1Edge

def strip (s : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 s}

/-- The logarithm of `F` on the strip which tends to 0 at `s`. -/
def lift (F : ℂ → ℂ) (s : ℝ) : ℂ → ℂ :=
  Classical.epsilon fun ζ => DifferentiableOn ℂ ζ (strip s) ∧ (∀ w ∈ strip s, exp (ζ w) = F w) ∧
    Tendsto ζ (𝓝[strip s] (s : ℂ)) (𝓝 0)

/-- The argument of `F` at the height `y` of the right edge. -/
def edge (F : ℂ → ℂ) (s y : ℝ) : ℝ :=
  (limUnder (𝓝[strip s] ((s : ℂ) + y * I)) (lift F s)).im

/-- The base point number `m`, which tends to `s`. -/
def base (s : ℝ) (m : ℕ) : ℝ := s * (1 - 1 / (m + 2))

/-- The sum of the increments of the logarithm along `m` equal steps from the base point to `w`. -/
def Lsum (F : ℂ → ℂ) (s : ℝ) (w : ℂ) (m : ℕ) : ℂ :=
  log (F (base s m)) + ∑ j ∈ Finset.range m,
    log (F ((base s m : ℂ) + (((j + 1 : ℕ) : ℝ) / m : ℝ) * (w - base s m)) /
      F ((base s m : ℂ) + (((j : ℕ) : ℝ) / m : ℝ) * (w - base s m)))

def edgeApprox (F : ℂ → ℂ) (s y : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => (limUnder atTop fun m : ℕ => Lsum F s ((base s n : ℂ) + y * I) m).im

theorem isOpen_strip (s : ℝ) : IsOpen (strip s) := isOpen_Ioo.preimage continuous_re

theorem convex_strip (s : ℝ) : Convex ℝ (strip s) := (convex_Ioo 0 s).linear_preimage reLm

theorem base_mem {s : ℝ} (hs : 0 < s) (m : ℕ) : base s m ∈ Ioo 0 s := by
  have h1 : (0 : ℝ) < 1 / (m + 2) := by positivity
  have h2 : 1 / ((m : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  refine ⟨mul_pos hs (by linarith), ?_⟩
  exact (mul_lt_mul_of_pos_left (show 1 - 1 / ((m : ℝ) + 2) < 1 by linarith) hs).trans_eq (mul_one s)

theorem tendsto_base (s : ℝ) : Tendsto (base s) atTop (𝓝 s) := by
  have h : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun m => ?_
    push_cast
    ring_nf
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h |>.const_mul s
  rw [sub_zero, mul_one] at this
  exact this

theorem ofReal_base_mem {s : ℝ} (hs : 0 < s) (m : ℕ) : (base s m : ℂ) ∈ strip s := by
  show (base s m : ℂ).re ∈ Ioo 0 s
  rw [ofReal_re]
  exact base_mem hs m

theorem neBot_edge {s : ℝ} (hs : 0 < s) (y : ℝ) : (𝓝[strip s] ((s : ℂ) + y * I)).NeBot := by
  have ht : Tendsto (fun m : ℕ => (base s m : ℂ) + y * I) atTop (𝓝[strip s] ((s : ℂ) + y * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · exact ((continuous_ofReal.tendsto s).comp (tendsto_base s)).add_const _
    · have : ((base s m : ℂ) + y * I).re = base s m := by simp
      show _ ∈ Ioo 0 s
      rw [this]
      exact base_mem hs m
  exact ht.neBot

/-- A continuous function on a preconnected set whose exponential is constant is constant. -/
theorem eqOn_of_exp_const {S : Set ℂ} (hS : IsPreconnected S) {g : ℂ → ℂ} (hg : ContinuousOn g S) {c : ℂ}
    (he : ∀ w ∈ S, exp (g w) = c) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : g a = g b := by
  have key : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) < 1 → g x = g y := by
    intro x hx y hy hd
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((he x hx).trans (he y hy).symm)
    rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul] at hd
    have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [Real.norm_of_nonneg Real.pi_pos.le]
    rw [h2] at hd
    have hn0 : n = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [norm_intCast]
        exact_mod_cast Int.one_le_abs h
      have : (1 : ℝ) * (2 * π) ≤ ‖(n : ℂ)‖ * (2 * π) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith [Real.pi_gt_three]
    rw [hn, hn0]
    simp
  have : IsPreconnected (g '' S) := hS.image g hg
  by_contra hne
  have ho : IsOpen (ball (g a) 1) := isOpen_ball
  have hsub : g '' S ⊆ ball (g a) 1 ∪ (closedBall (g a) (1 / 2))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_ge (dist (g x) (g a)) 1 with h | h
    · exact Or.inl h
    · exact Or.inr fun h' => by
        rw [mem_closedBall] at h'
        linarith
  have hd : g '' S ∩ (ball (g a) 1 ∩ (closedBall (g a) (1 / 2))ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨x, hx, rfl⟩, h1, h2⟩
    have := key x hx a ha h1
    apply h2
    rw [this]
    exact mem_closedBall_self (by norm_num)
  have h1 : (g '' S ∩ ball (g a) 1).Nonempty := ⟨g a, mem_image_of_mem g ha, mem_ball_self one_pos⟩
  have h2 : (g '' S ∩ (closedBall (g a) (1 / 2))ᶜ).Nonempty := by
    refine ⟨g b, mem_image_of_mem g hb, fun h => hne ?_⟩
    rw [mem_closedBall] at h
    exact (key b hb a ha (by linarith)).symm
  have := this _ _ ho isClosed_closedBall.isOpen_compl hsub h1 h2
  rw [hd] at this
  exact this.ne_empty rfl

/-- The logarithm exists. -/
theorem lift_spec {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hF : DifferentiableOn ℂ F (strip s))
    (h0 : ∀ w ∈ strip s, F w ≠ 0) (h1 : Tendsto F (𝓝[strip s] (s : ℂ)) (𝓝 1)) :
    DifferentiableOn ℂ (lift F s) (strip s) ∧ (∀ w ∈ strip s, exp (lift F s w) = F w) ∧
      Tendsto (lift F s) (𝓝[strip s] (s : ℂ)) (𝓝 0) := by
  refine Classical.epsilon_spec (p := fun ζ => DifferentiableOn ℂ ζ (strip s) ∧ (∀ w ∈ strip s, exp (ζ w) = F w) ∧
    Tendsto ζ (𝓝[strip s] (s : ℂ)) (𝓝 0)) ?_
  have hne : (strip s).Nonempty := ⟨_, ofReal_base_mem hs 0⟩
  have : ContractibleSpace (strip s) := (convex_strip s).contractibleSpace hne
  have : LocallyPathConnectedSpace (strip s) := (isOpen_strip s).locallyPathConnectedSpace
  set a0 : strip s := ⟨_, ofReal_base_mem hs 0⟩ with ha0
  set f : C(strip s, {z : ℂ // z ≠ 0}) := ⟨fun w => ⟨F w, h0 w w.2⟩,
    (continuousOn_iff_continuous_restrict.1 hF.continuousOn).subtype_mk _⟩ with hf
  obtain ⟨G, ⟨-, hG⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts f a0 (log (F a0))
    (Subtype.ext (exp_log (h0 _ a0.2)))
  classical
  set ζ : ℂ → ℂ := fun w => if h : w ∈ strip s then G ⟨w, h⟩ else 0 with hζ
  have hζc : ContinuousOn ζ (strip s) := by
    rw [continuousOn_iff_continuous_restrict]
    refine G.continuous.congr fun w => ?_
    simp [ζ, w.2]
  have hζe : ∀ w ∈ strip s, exp (ζ w) = F w := by
    intro w hw
    have := congrArg Subtype.val (congrFun hG ⟨w, hw⟩)
    rw [show ζ w = G ⟨w, hw⟩ from dif_pos hw]
    exact this
  have hζd : DifferentiableOn ℂ ζ (strip s) := by
    intro w hw
    have hFw := h0 w hw
    have hn : strip s ∈ 𝓝 w := (isOpen_strip s).mem_nhds hw
    have hcF : ContinuousAt F w := (hF.differentiableAt hn).continuousAt
    have hev : ∀ᶠ z in 𝓝 w, ζ z = ζ w + log (F z / F w) := by
      have hc : ContinuousAt (fun z => ζ z - ζ w) w := (hζc.continuousAt hn).sub continuousAt_const
      have him : ∀ᶠ z in 𝓝 w, ζ z - ζ w ∈ {u : ℂ | u.im ∈ Ioo (-π) π} := by
        refine hc ((isOpen_Ioo.preimage continuous_im).mem_nhds ?_)
        simpa using Real.pi_pos
      filter_upwards [him, hn] with z hz hzs
      have : exp (ζ z - ζ w) = F z / F w := by rw [exp_sub, hζe z hzs, hζe w hw]
      rw [← this, log_exp hz.1 hz.2.le]
      ring
    have hd : DifferentiableAt ℂ (fun z => ζ w + log (F z / F w)) w := by
      refine (((hF.differentiableAt hn).div_const _).clog ?_).const_add _
      rw [div_self hFw]
      exact one_mem_slitPlane
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  -- normalize at `s`
  have hslit : ∀ᶠ w in 𝓝[strip s] (s : ℂ), F w ∈ slitPlane :=
    h1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hslit
  set S := ball (s : ℂ) ε ∩ strip s with hS
  have hSc : IsPreconnected S := ((convex_ball _ _).inter (convex_strip s)).isPreconnected
  have hsn : (𝓝[strip s] (s : ℂ)).NeBot := by simpa using neBot_edge hs 0
  have hSn : S ∈ 𝓝[strip s] (s : ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
  obtain ⟨a, ha⟩ := hsn.nonempty_of_mem hSn
  have hlog : ContinuousOn (fun w => ζ w - log (F w)) S :=
    (hζc.mono inter_subset_right).sub ((hF.continuousOn.mono inter_subset_right).clog fun w hw => hb hw)
  set d := ζ a - log (F a) with hd
  have hconst : ∀ w ∈ S, ζ w - log (F w) = d := fun w hw =>
    eqOn_of_exp_const hSc hlog (c := 1) (fun z hz => by
      rw [exp_sub, hζe z hz.2, exp_log (h0 z hz.2), div_self (h0 z hz.2)]) hw ha
  have hed : exp d = 1 := by
    rw [hd, exp_sub, hζe a ha.2, exp_log (h0 a ha.2), div_self (h0 a ha.2)]
  refine ⟨fun w => ζ w - d, hζd.sub_const d, fun w hw => ?_, ?_⟩
  · rw [exp_sub, hζe w hw, hed, div_one]
  · have hl : Tendsto (fun w => log (F w)) (𝓝[strip s] (s : ℂ)) (𝓝 0) := by
      have := h1.clog one_mem_slitPlane
      rwa [log_one] at this
    refine hl.congr' (mem_of_superset hSn fun w hw => ?_)
    show log (F w) = ζ w - d
    rw [← hconst w hw]
    ring

/-- The logarithm has a limit at each point of the right edge where `F` has a nonzero limit. -/
theorem exists_edge_limit {F ζ : ℂ → ℂ} {s y : ℝ} (hs : 0 < s) (hF : DifferentiableOn ℂ F (strip s))
    (h0 : ∀ w ∈ strip s, F w ≠ 0) (hζ : ContinuousOn ζ (strip s)) (hζe : ∀ w ∈ strip s, exp (ζ w) = F w)
    {c : ℂ} (hc : c ≠ 0) (hl : Tendsto F (𝓝[strip s] ((s : ℂ) + y * I)) (𝓝 c)) :
    ∃ L, Tendsto ζ (𝓝[strip s] ((s : ℂ) + y * I)) (𝓝 L) := by
  set p : ℂ := (s : ℂ) + y * I with hp
  have hq : Tendsto (fun w => F w / c) (𝓝[strip s] p) (𝓝 1) := by
    have := hl.div_const c
    rwa [div_self hc] at this
  have hslit : ∀ᶠ w in 𝓝[strip s] p, F w / c ∈ slitPlane :=
    hq.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hslit
  set S := ball p ε ∩ strip s with hS
  have hSc : IsPreconnected S := ((convex_ball _ _).inter (convex_strip s)).isPreconnected
  have hsn : (𝓝[strip s] p).NeBot := neBot_edge hs y
  have hSn : S ∈ 𝓝[strip s] p :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
  obtain ⟨a, ha⟩ := hsn.nonempty_of_mem hSn
  have hlog : ContinuousOn (fun w => ζ w - log (F w / c)) S :=
    (hζ.mono inter_subset_right).sub
      (((hF.continuousOn.mono inter_subset_right).div_const c).clog fun w hw => hb hw)
  set d := ζ a - log (F a / c) with hd
  have hconst : ∀ w ∈ S, ζ w - log (F w / c) = d := fun w hw =>
    eqOn_of_exp_const hSc hlog (c := c) (fun z hz => by
      rw [exp_sub, hζe z hz.2, exp_log (div_ne_zero (h0 z hz.2) hc), div_div_cancel₀ (h0 z hz.2)]) hw ha
  have h3 : Tendsto (fun w => log (F w / c) + d) (𝓝[strip s] p) (𝓝 d) := by
    have := (hq.clog one_mem_slitPlane).add_const d
    rwa [log_one, zero_add] at this
  refine ⟨d, h3.congr' (mem_of_superset hSn fun w hw => ?_)⟩
  show log (F w / c) + d = ζ w
  rw [← hconst w hw]
  ring

/-- The finite sums give the logarithm once the steps are fine. -/
theorem eventually_Lsum {F ζ : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (h0 : ∀ w ∈ strip s, F w ≠ 0)
    (hζ : ContinuousOn ζ (strip s)) (hζe : ∀ w ∈ strip s, exp (ζ w) = F w)
    (hζ0 : Tendsto ζ (𝓝[strip s] (s : ℂ)) (𝓝 0)) {w : ℂ} (hw : w ∈ strip s) :
    ∀ᶠ m in atTop, Lsum F s w m = ζ w := by
  classical
  set ξ : ℂ → ℂ := fun z => if z = (s : ℂ) then 0 else ζ z with hξ
  have hsS : (s : ℂ) ∉ strip s := fun h => by
    have : (s : ℂ).re < s := h.2
    rw [ofReal_re] at this
    exact lt_irrefl s this
  have hξζ : ∀ z ∈ strip s, ξ z = ζ z := fun z hz => if_neg fun h => hsS (by rw [h] at hz; exact hz)
  -- `ξ` is continuous on the strip with the point `s`
  have hξc : ContinuousOn ξ (insert (s : ℂ) (strip s)) := by
    intro z hz
    rcases hz with rfl | hz
    · rw [continuousWithinAt_insert_self]
      have : ξ (s : ℂ) = 0 := if_pos rfl
      show Tendsto ξ (𝓝[strip s] (s : ℂ)) (𝓝 (ξ s))
      rw [this]
      exact hζ0.congr' (mem_of_superset self_mem_nhdsWithin fun z hz => (hξζ z hz).symm)
    · have h : ContinuousAt ξ z := by
        refine (hζ.continuousAt ((isOpen_strip s).mem_nhds hz)).congr ?_
        exact mem_of_superset ((isOpen_strip s).mem_nhds hz) fun x hx => (hξζ x hx).symm
      exact h.continuousWithinAt
  -- the triangle with corners `s`, the first base point and `w`
  set T : Set ℂ := convexHull ℝ {(s : ℂ), (base s 0 : ℂ), w} with hT
  have hTc : IsCompact T := (((finite_singleton w).insert _).insert _).isCompact_convexHull ℝ
  have hTs : T ⊆ insert (s : ℂ) (strip s) := by
    refine convexHull_min ?_ ?_
    · rintro z (rfl | rfl | rfl)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (ofReal_base_mem hs 0)
      · exact mem_insert_of_mem _ hw
    · have hsc : (s : ℂ) ∈ closure (strip s) := by
        have := neBot_edge hs 0
        rw [mem_closure_iff_nhdsWithin_neBot]
        simpa using this
      refine convex_iff_openSegment_subset.2 fun a ha b hb z hz => ?_
      by_cases hab : a = b
      · subst hab
        rw [openSegment_same] at hz
        rw [mem_singleton_iff.1 hz]
        exact ha
      refine mem_insert_of_mem _ ?_
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
      have hre : ∀ x ∈ insert (s : ℂ) (strip s), 0 < x.re ∧ x.re ≤ s ∧ (x.re = s → x = s) := by
        rintro x (rfl | hx)
        · simp [hs]
        · exact ⟨hx.1, hx.2.le, fun h => absurd h hx.2.ne⟩
      obtain ⟨ha1, ha2, ha3⟩ := hre a ha
      obtain ⟨hb1, hb2, hb3⟩ := hre b hb
      have h : (u • a + v • b).re = u * a.re + v * b.re := by simp
      show _ ∈ Ioo 0 s
      rw [h]
      refine ⟨add_pos (mul_pos hu ha1) (mul_pos hv hb1), ?_⟩
      have hs' : s = u * s + v * s := by rw [← add_mul, huv, one_mul]
      have hlt : a.re < s ∨ b.re < s := by
        by_contra hc
        rw [not_or, not_lt, not_lt] at hc
        exact hab ((ha3 (le_antisymm ha2 hc.1)).trans (hb3 (le_antisymm hb2 hc.2)).symm)
      rw [hs']
      rcases hlt with h1 | h1
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hu) (mul_le_mul_of_nonneg_left hb2 hv.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha2 hu.le) (mul_lt_mul_of_pos_left h1 hv)
  have huc := hTc.uniformContinuousOn_of_continuous (hξc.mono hTs)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hu⟩ := huc 1 one_pos
  -- the base points lie on the side of the triangle
  have hbT : ∀ m : ℕ, (base s m : ℂ) ∈ T := by
    intro m
    have h1 : (base s m : ℂ) ∈ segment ℝ (base s 0 : ℂ) (s : ℂ) := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      refine ⟨2 / (m + 2), (m : ℝ) / (m + 2), by positivity, by positivity, by field_simp; ring, ?_⟩
      simp only [base, Complex.real_smul]
      have h2 : (m : ℂ) + 2 ≠ 0 := by
        have : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      push_cast
      field_simp
      ring
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _)))
      (subset_convexHull ℝ _ (mem_insert _ _)) h1
  have hwT : w ∈ T := subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
  have hbase : Tendsto (fun m => (base s m : ℂ)) atTop (𝓝[strip s] (s : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto s).comp (tendsto_base s),
      Eventually.of_forall fun m => ofReal_base_mem hs m⟩
  have hstart : ∀ᶠ m in atTop, ‖ζ (base s m)‖ < 1 := by
    have := (hζ0.comp hbase).norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  have hstep : ∀ᶠ m : ℕ in atTop, ‖w - base s m‖ / m < δ := by
    have h1 : Tendsto (fun m : ℕ => ‖w - base s m‖) atTop (𝓝 ‖w - s‖) :=
      (tendsto_const_nhds.sub ((continuous_ofReal.tendsto s).comp (tendsto_base s))).norm
    exact (h1.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hδ)
  have hlog : ∀ u : ℂ, ‖u‖ < 1 → log (exp u) = u := by
    intro u hu
    have h1 := abs_lt.1 ((abs_im_le_norm u).trans_lt hu)
    have := Real.pi_gt_three
    exact log_exp (by linarith [h1.1]) (by linarith [h1.2])
  filter_upwards [hstart, hstep, eventually_gt_atTop 0] with m hm1 hm2 hm0
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set p : ℕ → ℂ := fun j => (base s m : ℂ) + (((j : ℕ) : ℝ) / m : ℝ) * (w - base s m) with hp
  have hpseg : ∀ j ≤ m, p j ∈ T ∧ p j ∈ strip s := by
    intro j hj
    have hj1 : (j : ℝ) / m ≤ 1 := by
      rw [div_le_one hmr]
      exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / m := by positivity
    have hcomb : p j = (1 - (j : ℝ) / m) • (base s m : ℂ) + ((j : ℝ) / m) • w := by
      simp only [hp, Complex.real_smul]
      push_cast
      ring
    rw [hcomb]
    exact ⟨(convex_convexHull ℝ _) (hbT m) hwT (by linarith) hj0 (by ring),
      (convex_strip s) (ofReal_base_mem hs m) hw (by linarith) hj0 (by ring)⟩
  have hterm : ∀ j ∈ Finset.range m, log (F (p (j + 1)) / F (p j)) = ζ (p (j + 1)) - ζ (p j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨h1T, h1s⟩ := hpseg (j + 1) hj
    obtain ⟨h2T, h2s⟩ := hpseg j hj.le
    have hd : dist (p (j + 1)) (p j) < δ := by
      have : p (j + 1) - p j = ((1 / m : ℝ) : ℂ) * (w - base s m) := by
        simp only [hp]
        push_cast
        ring
      rw [dist_eq_norm, this, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
      exact hm2
    have := hu _ h1T _ h2T hd
    rw [dist_eq_norm, hξζ _ h1s, hξζ _ h2s] at this
    rw [← hζe _ h1s, ← hζe _ h2s, ← exp_sub, hlog _ this]
  have hsum : Lsum F s w m = log (F (base s m)) + ∑ j ∈ Finset.range m, (ζ (p (j + 1)) - ζ (p j)) := by
    unfold Lsum
    congr 1
    exact Finset.sum_congr rfl fun j hj => hterm j hj
  have hp0 : p 0 = base s m := by simp [hp]
  have hpm : p m = w := by
    simp only [hp]
    rw [div_self hmr.ne']
    push_cast
    ring
  rw [hsum, Finset.sum_range_sub (fun j => ζ (p j)), hp0, hpm, ← hζe _ (ofReal_base_mem hs m), hlog _ hm1]
  ring

/-- The edge value is the limit of the finite sums. -/
theorem edge_eq_approx {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hF : DifferentiableOn ℂ F (strip s))
    (h0 : ∀ w ∈ strip s, F w ≠ 0) (h1 : Tendsto F (𝓝[strip s] (s : ℂ)) (𝓝 1))
    (hl : ∀ y : ℝ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto F (𝓝[strip s] ((s : ℂ) + y * I)) (𝓝 c)) (y : ℝ) :
    edge F s y = edgeApprox F s y := by
  obtain ⟨hζd, hζe, hζ0⟩ := lift_spec hs hF h0 h1
  obtain ⟨c, hc, hcl⟩ := hl y
  obtain ⟨L, hL⟩ := exists_edge_limit hs hF h0 hζd.continuousOn hζe hc hcl
  have := neBot_edge hs y
  unfold edge edgeApprox
  rw [hL.limUnder_eq]
  have ht : Tendsto (fun n : ℕ => (base s n : ℂ) + y * I) atTop (𝓝[strip s] ((s : ℂ) + y * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_ofReal.tendsto s).comp (tendsto_base s)).add_const _,
      Eventually.of_forall fun n => ?_⟩
    have : ((base s n : ℂ) + y * I).re = base s n := by simp
    show _ ∈ Ioo 0 s
    rw [this]
    exact base_mem hs n
  have he : ∀ n : ℕ, (limUnder atTop fun m : ℕ => Lsum F s ((base s n : ℂ) + y * I) m)
      = lift F s ((base s n : ℂ) + y * I) := by
    intro n
    have hmem : (base s n : ℂ) + y * I ∈ strip s := by
      have : ((base s n : ℂ) + y * I).re = base s n := by simp
      show _ ∈ Ioo 0 s
      rw [this]
      exact base_mem hs n
    have := eventually_Lsum hs h0 hζd.continuousOn hζe hζ0 hmem
    exact (tendsto_const_nhds.congr' (this.mono fun m hm => hm.symm)).limUnder_eq
  simp only [he]
  exact (((continuous_im.tendsto L).comp (hL.comp ht)).limUnder_eq).symm

end IGBlueprint.Lib.N79_1Edge
