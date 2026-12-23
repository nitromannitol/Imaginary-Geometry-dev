import IGBlueprint.Lib.N46_3FinCut
import IGBlueprint.Lib.N46_3FinDefs

/-!
# Node 46.3: the projection of a curve with cuts is a valid inward traversal

`Prj E`: the map `E` takes the closed half-plane without `0` and the pole to the plane without zero, is large at `0`, small at the pole, open
in the half-plane, and a value at a point of the half-plane is taken nowhere else. `Run c E d θ`: the path `d.X` is `E` on the curve `c`
in the clock `θ`. `Run.valid`: if `c` has cuts, then the traversal is valid.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (cont near)

local notation "I" => unitInterval

/-- The closed half-plane without the two ends. -/
def Aa : Region := closure half \ {pt 0, pole}

structure Prj (E : Sph → ℂ) : Prop where
  cont : ContinuousOn E Aa
  ne : ∀ x ∈ Aa, E x ≠ 0
  big : Tendsto (pt ∘ E) (𝓝[Aa] pt 0) (𝓝 pole)
  small : Tendsto E (𝓝[Aa] pole) (𝓝 0)
  one : ∀ x ∈ half, ∀ y ∈ Aa, E x = E y → x = y
  opn : ∀ O ⊆ half, IsOpen O → IsOpen (E '' O)

/-- A clock of the open interval. -/
structure Clk (θ : ℝ → ℝ) : Prop where
  mono : StrictMono θ
  cont : Continuous θ
  mem : ∀ t, θ t ∈ Ioo (0 : ℝ) 1
  surj : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, θ t = s

structure Run (c : Curve) (E : Sph → ℂ) (d : InwardLift) (θ : ℝ → ℝ) : Prop where
  cut : Cut c
  prj : Prj E
  clk : Clk θ
  X : ∀ t, d.X t = E (c.run (θ t))
  L : Continuous d.L
  exp : ∀ t, Complex.exp (d.L t) = d.X t

theorem half_Aa : half ⊆ Aa := fun x hx => by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨subset_closure ⟨v, hv, rfl⟩, ?_⟩
  rintro (h | h)
  · have h : v = 0 := OnePoint.coe_injective h
    have h1 : (0:ℝ) < v.im := hv
    rw [h] at h1; simp at h1
  · exact OnePoint.coe_ne_infty _ h

theorem Clk.bot {θ : ℝ → ℝ} (h : Clk θ) : Tendsto θ atBot (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans (h.mem t).1, fun a ha => ?_⟩,
    Eventually.of_forall fun t => (h.mem t).1⟩
  obtain ⟨t, ht⟩ := h.surj (min a 1 / 2) ⟨by positivity, by linarith [min_le_right a 1]⟩
  filter_upwards [Iic_mem_atBot t] with s hs
  have h1 := h.mono.monotone (mem_Iic.1 hs)
  rw [ht] at h1
  have h2 : 0 < min a 1 := lt_min ha one_pos
  linarith [min_le_left a 1]

theorem Clk.top {θ : ℝ → ℝ} (h : Clk θ) : Tendsto θ atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun t => (h.mem t).2.trans ha⟩,
    Eventually.of_forall fun t => (h.mem t).2⟩
  have h2 : max a 0 < 1 := max_lt ha one_pos
  obtain ⟨t, ht⟩ := h.surj ((max a 0 + 1) / 2) ⟨by linarith [le_max_right a 0], by linarith⟩
  filter_upwards [Ici_mem_atTop t] with s hs
  have h1 := h.mono.monotone (mem_Ici.1 hs)
  rw [ht] at h1
  linarith [le_max_left a 0]

theorem Cut.mem {c : Curve} (h : Cut c) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : c.run s ∈ Aa := by
  have hI : s ∈ I := Ioo_subset_Icc_self hs
  refine ⟨h.full ▸ mem_image_of_mem _ hI, ?_⟩
  rintro (h1 | h1)
  · have h2 : s ∈ c.times (pt 0) := ⟨hI, h1⟩
    rw [h.zero] at h2; exact hs.1.ne' h2
  · have h2 : s ∈ c.times pole := ⟨hI, h1⟩
    rw [h.one] at h2; exact hs.2.ne h2

/-- The past of a path from infinity is closed. -/
theorem past_cl {X : ℝ → ℂ} (hX : Continuous X) (hb : Tendsto (pt ∘ X) atBot (𝓝 pole)) (t : ℝ) : IsClosed (X '' Iic t) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have h1 : ∀ᶠ r in atBot, ‖z‖ + 1 < ‖X r‖ := by
    have h2 : Tendsto (fun r => ‖X r‖) atBot atTop := by
      have h3 : Tendsto X atBot (cocompact ℂ) := by
        rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap_iff.2 hb
      exact tendsto_norm_cocompact_atTop.comp h3
    exact h2.eventually_gt_atTop _
  obtain ⟨r, hr⟩ := eventually_atBot.1 h1
  have h2 : X '' Iic t ⊆ {w | ‖z‖ + 1 ≤ ‖w‖} ∪ X '' Icc r t := by
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total s r with h | h
    · exact .inl (hr s h).le
    · exact .inr ⟨s, ⟨h, hs⟩, rfl⟩
  have hcl : IsClosed ({w : ℂ | ‖z‖ + 1 ≤ ‖w‖} ∪ X '' Icc r t) :=
    (isClosed_le continuous_const continuous_norm).union (isCompact_Icc.image hX).isClosed
  rcases closure_minimal h2 hcl hz with h | ⟨s, hs, h⟩
  · have h : ‖z‖ + 1 ≤ ‖z‖ := h
    linarith
  · exact ⟨s, hs.2, h⟩

namespace Run

variable {c : Curve} {E : Sph → ℂ} {d : InwardLift} {θ : ℝ → ℝ} (R : Run c E d θ)
include R

theorem X_ne (t : ℝ) : d.X t ≠ 0 := R.X t ▸ R.prj.ne _ (R.cut.mem (R.clk.mem t))

theorem X_cont : Continuous d.X := by
  rw [show d.X = fun t => E (c.run (θ t)) from funext R.X]
  exact R.prj.cont.comp_continuous ((cont c).comp R.clk.cont) fun t => R.cut.mem (R.clk.mem t)

theorem X_bot : Tendsto (pt ∘ d.X) atBot (𝓝 pole) := by
  rw [show pt ∘ d.X = (pt ∘ E) ∘ fun t => c.run (θ t) from funext fun t => congrArg pt (R.X t)]
  refine R.prj.big.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => R.cut.mem (R.clk.mem t)⟩)
  have h1 : Tendsto c.run (𝓝 0) (𝓝 (pt 0)) := by
    have := (cont c).tendsto 0; rwa [show c.run 0 = pt 0 from R.cut.start] at this
  exact h1.comp (R.clk.bot.mono_right nhdsWithin_le_nhds)

theorem X_top : Tendsto d.X atTop (𝓝 0) := by
  rw [show d.X = E ∘ fun t => c.run (θ t) from funext R.X]
  refine R.prj.small.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => R.cut.mem (R.clk.mem t)⟩)
  have h1 : Tendsto c.run (𝓝 1) (𝓝 pole) := by
    have := (cont c).tendsto 1; rwa [show c.run 1 = pole from R.cut.finish] at this
  exact h1.comp (R.clk.top.mono_right nhdsWithin_le_nhds)

theorem past_open (t : ℝ) : IsOpen (d.X '' Iic t)ᶜ := (past_cl R.X_cont R.X_bot t).isOpen_compl

theorem zero_mem (t : ℝ) : (0 : ℂ) ∈ (d.X '' Iic t)ᶜ := by rintro ⟨s, -, h⟩; exact R.X_ne s h

omit R in
theorem dom_mono {s t : ℝ} (hst : s ≤ t) : d.dom t ⊆ d.dom s :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 hst)))

/-- A point of the future disc is not on the closed past. -/
theorem fut_off {t : ℝ} {y : ℂ} {P F : Region} (V : Vis c (θ t) y P F) {x : Sph} (hx : x ∈ F) : E x ∉ d.X '' Iic t := by
  rintro ⟨s, hs, e⟩
  rw [R.X] at e
  have h1 := R.prj.one x (V.fh hx) _ (R.cut.mem (R.clk.mem s)) e.symm
  have h2 : x ∈ closure P := V.past ▸ ⟨θ s, ⟨(R.clk.mem s).1.le, R.clk.mono.monotone hs⟩, h1.symm⟩
  exact disjoint_left.1 (V.dis.closure_left V.fj.1) h2 hx

/-- **The future disc lies in the domain of zero.** -/
theorem fut_dom {t : ℝ} {y : ℂ} {P F : Region} (V : Vis c (θ t) y P F) : E '' F ⊆ d.dom t := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (R.past_open t) 0 (R.zero_mem t)
  have hF : F ⊆ Aa := V.fh.trans half_Aa
  have hFc : IsPreconnected F := by
    obtain ⟨g, h1, -, h2, -⟩ := V.fj.2
    rw [← h2]
    exact (convex_ball 0 1).isPreconnected.image _ (h1.mono ball_subset_closedBall)
  have hp : pole ∈ closure F := by
    rw [← V.fut]
    exact ⟨1, ⟨(R.clk.mem t).2.le, le_rfl⟩, R.cut.finish⟩
  have h1 : ∃ x ∈ F, E x ∈ ball (0:ℂ) δ := by
    have h2 : Tendsto E (𝓝[F] pole) (𝓝 0) := R.prj.small.mono_left (nhdsWithin_mono _ hF)
    have h3 : (𝓝[F] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
    exact ((h2.eventually (ball_mem_nhds 0 hδ)).and self_mem_nhdsWithin).exists.imp fun x hx => ⟨hx.2, hx.1⟩
  obtain ⟨x, hx, hxb⟩ := h1
  have h4 : IsPreconnected (E '' F ∪ ball (0:ℂ) δ) :=
    (hFc.image _ (R.prj.cont.mono hF)).union (E x) (mem_image_of_mem _ hx) hxb (convex_ball 0 δ).isPreconnected
  refine subset_union_left.trans (h4.subset_connectedComponentIn (.inr (mem_ball_self hδ)) (union_subset ?_ hb))
  rintro _ ⟨z, hz, rfl⟩
  exact R.fut_off V hz

/-- **The visits are dense.** -/
theorem visit {s t : ℝ} (hst : s < t) : ∃ r ∈ Ioo s t, ∃ y P F, Vis c (θ r) y P F := by
  obtain ⟨u, hu, y, P, F, h⟩ := R.cut.vis (θ s) (θ t) (R.clk.mem s).1.le (R.clk.mono hst) (R.clk.mem t).2.le
  obtain ⟨r, rfl⟩ := R.clk.surj u ⟨(R.clk.mem s).1.trans hu.1, hu.2.trans (R.clk.mem t).2⟩
  exact ⟨r, ⟨R.clk.mono.lt_iff_lt.1 hu.1, R.clk.mono.lt_iff_lt.1 hu.2⟩, y, P, F, h⟩

/-- **The domains decrease strictly.** -/
theorem dom_strict {s t : ℝ} (hst : s < t) : d.dom t ⊂ d.dom s := by
  refine ⟨dom_mono hst.le, fun h => ?_⟩
  obtain ⟨a, ha, y, P, F, V⟩ := R.visit hst
  obtain ⟨b, hb, y', P', F', V'⟩ := R.visit ha.2
  have hbt := R.clk.mono hb.1
  obtain ⟨O, hO, hyO, -, hn⟩ := near (A := c) V'.inH V'.time (lt_min (sub_pos.2 hbt) (sub_pos.2 (R.clk.mono hb.2)))
  have h1 : pt y' ∈ closure F := by
    rw [← V.fut]
    have : θ b ∈ c.times (pt y') := V'.time ▸ mem_singleton _
    exact ⟨θ b, ⟨hbt.le, (R.clk.mem b).2.le⟩, this.2⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hwF⟩ := mem_closure_iff.1 h1 (pt '' O) (OnePoint.isOpenEmbedding_coe.isOpenMap O hO) ⟨y', hyO, rfl⟩
  have h2 : pt w ∈ c.trace := R.cut.full ▸ subset_closure (V.fh hwF)
  obtain ⟨u, hu, e⟩ := h2
  obtain ⟨h3, h4⟩ := abs_lt.1 (hn w hw u ⟨hu, e⟩)
  have h5 := min_le_right (θ b - θ a) (θ t - θ b)
  have h6 := min_le_left (θ b - θ a) (θ t - θ b)
  obtain ⟨r, rfl⟩ := R.clk.surj u ⟨(R.clk.mem a).1.trans (by linarith), lt_trans (by linarith) (R.clk.mem t).2⟩
  have h7 : E (pt w) ∈ d.dom t := h (dom_mono ha.1.le (R.fut_dom V (mem_image_of_mem _ hwF)))
  refine connectedComponentIn_subset _ _ h7 ⟨r, (R.clk.mono.lt_iff_lt.1 (by linarith : θ r < θ t)).le, ?_⟩
  rw [R.X, e]

/-- **At a visit the future is a limit of paths in the domain of zero.** -/
theorem near_fut {t : ℝ} {y : ℂ} {P F : Region} (V : Vis c (θ t) y P F) : d.nearFuture t := by
  intro u hu ε hε
  obtain ⟨-, g, g1, g2, g3, g4⟩ := V.fj
  -- the inverse of the map of the disc
  have hq : ∃ w : ℝ → ℂ, ContinuousOn w (Icc t u) ∧ ∀ r ∈ Icc t u, w r ∈ closedBall (0:ℂ) 1 ∧ g (w r) = c.run (θ r) := by
    let f : closedBall (0:ℂ) 1 → Sph := fun x => g x
    have hf : IsClosedEmbedding f := by
      have : CompactSpace (closedBall (0:ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact (continuousOn_iff_continuous_domRestrict.1 g1).isClosedEmbedding (injOn_iff_injective.1 g2)
    have h1 : ∀ r : Icc t u, c.run (θ r) ∈ range f := fun r => by
      have h2 : c.run (θ r) ∈ g '' closedBall 0 1 := by
        rw [g4, ← V.fut]
        exact ⟨θ r, ⟨R.clk.mono.monotone r.2.1, (R.clk.mem _).2.le⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := h2
      exact ⟨⟨x, hx⟩, e⟩
    choose w hw using h1
    have hwc : Continuous w := hf.isEmbedding.continuous_iff.2 (by
      rw [show f ∘ w = fun r : Icc t u => c.run (θ r) from funext hw]
      exact (cont c).comp (R.clk.cont.comp continuous_subtype_val))
    refine ⟨fun r => if h : r ∈ Icc t u then w ⟨r, h⟩ else 0, ?_, fun r hr => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : (Icc t u).domRestrict (fun r => if h : r ∈ Icc t u then (w ⟨r, h⟩ : ℂ) else 0) = Subtype.val ∘ w := funext fun r => by
        show (if h : (r : ℝ) ∈ Icc t u then (w ⟨r, h⟩ : ℂ) else 0) = _
        rw [dite_eq_left r.2]; rfl
      rw [e]; exact continuous_subtype_val.comp hwc
    · simp only [hr, dite_true]
      exact ⟨(w ⟨r, hr⟩).2, hw ⟨r, hr⟩⟩
  obtain ⟨w, w1, w2⟩ := hq
  have hF : F ⊆ Aa := V.fh.trans half_Aa
  have hin : ∀ ρ ∈ Ico (0:ℝ) 1, ∀ r ∈ Icc t u, g (ρ * w r) ∈ F := fun ρ hρ r hr => by
    rw [← g3]
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1]
    have := mem_closedBall_zero_iff.1 (w2 r hr).1
    nlinarith [hρ.2, hρ.1, norm_nonneg (w r)]
  have hcl : ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Icc t u, (x.1 : ℂ) * w x.2 ∈ closedBall (0:ℂ) 1 := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.1]
    have := mem_closedBall_zero_iff.1 (w2 _ hx.2).1
    nlinarith [hx.1.1, hx.1.2, norm_nonneg (w x.2)]
  have hA : ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Icc t u, g (x.1 * w x.2) ∈ Aa := fun x hx => by
    rcases hx.1.2.eq_or_lt with h | h
    · rw [h, Complex.ofReal_one, one_mul, (w2 _ hx.2).2]; exact R.cut.mem (R.clk.mem _)
    · exact hF (hin _ ⟨hx.1.1, h⟩ _ hx.2)
  have hΦ : ContinuousOn (fun x : ℝ × ℝ => E (g (x.1 * w x.2))) (Icc (0:ℝ) 1 ×ˢ Icc t u) := by
    refine R.prj.cont.comp (g1.comp ?_ hcl) hA
    exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul (w1.comp continuous_snd.continuousOn fun x hx => hx.2)
  have hU := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hU ε hε
  set ρ := max 0 (1 - δ / 2) with hρ
  have hρ1 : ρ ∈ Ico (0:ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
  refine ⟨fun r => E (g (ρ * w r)), ?_, fun r hr => R.fut_dom V (mem_image_of_mem _ (hin ρ hρ1 r hr)), fun r hr => ?_⟩
  · exact hΦ.comp (f := fun r => (ρ, r)) (by fun_prop) fun r hr => ⟨⟨hρ1.1, hρ1.2.le⟩, hr⟩
  · have h1 := hd (ρ, r) ⟨⟨hρ1.1, hρ1.2.le⟩, hr⟩ (1, r) ⟨⟨zero_le_one, le_rfl⟩, hr⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (1 - δ/2), hρ1.2])
    simp only [Complex.ofReal_one, one_mul] at h1
    rwa [(w2 r hr).2, ← R.X] at h1

/-- **The projection is a valid traversal.** -/
theorem valid : d.valid := by
  refine ⟨R.X_cont, R.X_bot, R.X_top, R.L, fun t => ⟨R.exp t, R.X_ne t⟩, fun s t => R.dom_strict, dense_iff_exists_between.2 fun {s t} hst => ?_⟩
  obtain ⟨r, hr, y, P, F, V⟩ := R.visit hst
  exact ⟨r, R.near_fut V, hr⟩

end Run

end IGBlueprint.Lib.N46_3Fin
