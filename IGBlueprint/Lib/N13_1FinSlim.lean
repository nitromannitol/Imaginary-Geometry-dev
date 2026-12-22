import IGBlueprint.Lib.N13_1FinSem
import IGBlueprint.Lib.N9_4FinRdr

/-!
# Node 13.1: convergence of slit charts

`slit_lim`: if stubs converge, then their slit charts converge continuously on the closed half-plane, after
suitable dilations.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem aff aff_pt)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- A normalized conformal map of the disk, continuous on the closed disk. -/
structure UMap (Φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φ (closedBall 0 1)
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  inj : InjOn Φ (ball 0 1)
  zero : Φ 0 = 0
  pos : 0 < deriv Φ 0

theorem SForm.toUMap {f : SphereMap} {w ζ β : ℂ} {Φ : ℂ → ℂ} (h : SForm f w ζ β Φ) : UMap Φ :=
  ⟨h.cont, h.diff, h.inj, h.zero, h.pos⟩

theorem norm_kap_zero {w : ℂ} (hw : 0 < w.im) : ‖kap w (pt 0)‖ = 1 := by
  have h0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [kap_pt, zero_sub, zero_sub, norm_div, norm_neg, norm_neg, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 h0)]

section Arc

variable {α : ℕ → C(unitInterval, ℂ)} {g : C(unitInterval, ℂ)} {Φ : ℕ → ℂ → ℂ} {Ψ : ℂ → ℂ}

/-- **Uniform convergence of the maps onto slit disks.** -/
theorem slim_core (hlim : Tendsto α atTop (𝓝 g)) (hi : ∀ n, Function.Injective (α n))
    (hg : Function.Injective g) (h0 : ∀ n, ‖α n 0‖ = 1) (h1 : ∀ n t, t ≠ 0 → ‖α n t‖ < 1)
    (h2 : ∀ t, t ≠ 0 → ‖g t‖ < 1) (hz : ∀ n t, α n t ≠ 0) (hz' : ∀ t, g t ≠ 0)
    (hΦ : ∀ n, UMap (Φ n)) (hΨ : UMap Ψ) (him : ∀ n, Φ n '' ball 0 1 = ball 0 1 \ range (α n))
    (him' : Ψ '' ball 0 1 = ball 0 1 \ range g) : TendstoUniformlyOn Φ Ψ atTop (closedBall 0 1) := by
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  set G : ℕ → Set ℂ := fun n => ball 0 1 \ range (α n) with hGd
  have hopen : ∀ f : C(unitInterval, ℂ), IsOpen (ball (0 : ℂ) 1 \ range f) := fun f =>
    isOpen_ball.sdiff (isCompact_range f.continuous).isClosed
  have hGo : ∀ n, IsOpen (G n) := fun n => hopen _
  have hGc : ∀ n, IsConnected (G n) := fun n => by
    show IsConnected (ball 0 1 \ range (α n))
    rw [← him n]
    exact (isConnected_ball one_pos).image _ ((hΦ n).cont.mono ball_subset_closedBall)
  have hG0 : ∀ n, (0 : ℂ) ∈ G n := fun n => ⟨b0, fun ⟨t, ht⟩ => hz n t ht⟩
  have hG : ∀ n, (G n)ᶜ = {z | 1 ≤ ‖z‖} ∪ range (α n) := fun n => by
    ext z
    simp only [hGd, mem_compl_iff, Set.mem_sdiff, mem_ball_zero_iff, not_and, not_not, mem_union,
      mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_or_ge ‖z‖ 1 with h3 | h3
      · exact .inr (h h3)
      · exact .inl h3
    · rintro (h | h) h3
      · linarith
      · exact h
  have hdist : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, dist (α n t) (g t) < ε := fun ε hε => by
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn t
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hn
  obtain ⟨r, hr0, hrn⟩ : ∃ r > 0, ∀ n t, r ≤ ‖α n t‖ := by
    have hK : IsCompact ((insert g (range α)) ×ˢ (univ : Set unitInterval)) :=
      hlim.isCompact_insert_range.prod isCompact_univ
    have hc : Continuous fun q : C(unitInterval, ℂ) × unitInterval => ‖q.1 q.2‖ := by fun_prop
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨(g, 1), Or.inl rfl, mem_univ _⟩ hc.continuousOn
    refine ⟨_, ?_, fun n u => hmin (show (α n, u) ∈ _ from ⟨Or.inr ⟨n, rfl⟩, mem_univ _⟩)⟩
    obtain ⟨f, v⟩ := q
    rcases hq.1 with e | ⟨n, e⟩
    · have : f = g := e
      subst this
      exact norm_pos_iff.2 (hz' v)
    · have : α n = f := e
      subst this
      exact norm_pos_iff.2 (hz n v)
  have hker : QuantumZipper.CA.Kernel.KernelConvergesTo G (ball 0 1 \ range g) 0 := by
    refine ⟨Or.inr ⟨hopen g, ?_, ?_, ⟨b0, fun ⟨t, ht⟩ => hz' t ht⟩, ?_⟩, ?_⟩
    · rw [← him']
      exact (isConnected_ball one_pos).image _ (hΨ.cont.mono ball_subset_closedBall)
    · intro h
      have h3 : (1 : ℂ) ∈ ball (0 : ℂ) 1 \ range g := h ▸ mem_univ _
      simpa using h3.1
    · intro w hw
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hopen g) w hw
      refine ⟨ball w (δ / 2), ball_mem_nhds _ (half_pos hδ), ?_⟩
      filter_upwards [hdist (δ / 2) (half_pos hδ)] with n hn y hy
      refine ⟨(hb (ball_subset_ball (by linarith) hy)).1, ?_⟩
      rintro ⟨t, rfl⟩
      refine (hb (show g t ∈ ball w δ from ?_)).2 ⟨t, rfl⟩
      rw [mem_ball] at hy ⊢
      have := hn t
      rw [dist_comm] at this
      linarith [dist_triangle (g t) (α n t) w]
    · intro w hw
      have hne : ∀ n, (frontier (G n)).Nonempty := fun n => by
        rw [nonempty_frontier_iff]
        refine ⟨⟨0, hG0 n⟩, fun h => ?_⟩
        have h3 : (1 : ℂ) ∈ G n := h ▸ mem_univ _
        simpa using h3.1
      choose u hu1 hu2 using fun n => isClosed_frontier.exists_infDist_eq_dist (hne n) w
      refine ⟨u, hu1, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
      have hwD : w ∉ ball (0 : ℂ) 1 \ range g := by
        have := hw.2
        rwa [(hopen g).interior_eq] at this
      obtain ⟨d, hdb, hdD⟩ := Metric.mem_closure_iff.1 hw.1 ε hε
      have e1 : ∀ᶠ n in atTop, d ∈ G n := by
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hopen g) d hdb
        filter_upwards [hdist δ hδ] with n hn
        refine ⟨hdb.1, ?_⟩
        rintro ⟨t, ht⟩
        refine (hb (show g t ∈ ball d δ from ?_)).2 ⟨t, rfl⟩
        rw [mem_ball, ← ht, dist_comm]
        exact hn t
      have e2 : ∀ᶠ n in atTop, ∃ x ∈ ball w ε, x ∉ G n := by
        by_cases h3 : w ∈ range g
        · obtain ⟨t, rfl⟩ := h3
          filter_upwards [hdist ε hε] with n hn
          exact ⟨α n t, hn t, fun h => h.2 ⟨t, rfl⟩⟩
        · exact .of_forall fun n => ⟨w, mem_ball_self hε, fun h => hwD ⟨h.1, h3⟩⟩
      filter_upwards [e1, e2] with n h3 h4
      obtain ⟨x, hx, hxG⟩ := h4
      have h5 : (ball w ε ∩ frontier (G n)).Nonempty := by
        by_contra h
        have h6 := sub_of_frontier (hGo n) (convex_ball w ε).isPreconnected
          ⟨d, by rw [mem_ball, dist_comm]; exact hdD, h3⟩
          (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h))
        exact hxG (h6 hx)
      obtain ⟨y, hy1, hy2⟩ := h5
      rw [dist_comm, ← hu2 n]
      refine (Metric.infDist_le_dist_of_mem hy2).trans_lt ?_
      rw [dist_comm]; exact hy1
  have hloc := QuantumZipper.CA.Kernel.caratheodory_kernel_theorem (fun n => (hΦ n).diff)
    (fun n => (hΦ n).inj) him (fun n => (hΦ n).zero) (fun n => (hΦ n).pos) hΨ.diff hΨ.inj him' hΨ.zero
    hΨ.pos hker
  have hmin : 0 < min r 1 := by positivity
  have key := IGBlueprint.Lib.ExtPommerenke.cor_2_4 G Φ Ψ (min r 1) 2 hmin
    (lt_of_le_of_lt (min_le_right r 1) one_lt_two)
    (fun n => ⟨hGo n, hGc n, isBounded_ball.subset sdiff_subset⟩)
    (fun n => ⟨fun z hz => ⟨ball_subset_ball (min_le_right _ _) hz, by
        rintro ⟨t, rfl⟩
        rw [mem_ball_zero_iff] at hz
        linarith [hrn n t, min_le_left r 1]⟩,
      sdiff_subset.trans (ball_subset_ball one_le_two)⟩)
    (ulc_arc hlim hi hg h0 h1 h2 hG)
    (fun n => ⟨(hΦ n).diff, (hΦ n).inj, him n, (hΦ n).zero⟩)
    (fun z hz => hloc.tendsto_at hz)
  rw [Metric.tendstoUniformlyOn_iff] at key ⊢
  intro ε hε
  filter_upwards [key (ε / 2) (half_pos hε)] with n hn x hx
  have h1 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hc : ContinuousOn (fun y => dist (Ψ y) (Φ n y)) (closure (ball 0 1)) := by
    rw [h1]; exact continuous_dist.comp_continuousOn (hΨ.cont.prodMk (hΦ n).cont)
  have h2 : dist (Ψ x) (Φ n x) ≤ ε / 2 := by
    have h3 := hc.image_closure ⟨x, by rwa [h1], rfl⟩
    refine closure_minimal ?_ isClosed_Iic h3
    rintro _ ⟨y, hy, rfl⟩
    exact (hn y hy).le
  linarith

end Arc

theorem kap_im_half {w : ℂ} (hw : 0 < w.im) : kap w '' half = ball 0 1 := by
  ext u; constructor
  · rintro ⟨p, hp, rfl⟩; exact kap_half hw hp
  · intro hu
    exact ⟨kin w u, kin_half hw hu, kap_kin hw⟩

theorem Stub.rep_mem {a : Curve} (ha : Stub a) (t : unitInterval) : a.rep t ∈ closure half :=
  ha.trace_shut (N17_2Chart.rep_mem_trace a t)

theorem Stub.rep_half {a : Curve} (ha : Stub a) {t : unitInterval} (ht : t ≠ 0) : a.rep t ∈ half := by
  rw [← N17_2Chart.run_coe]
  exact ha.sub ⟨t, ⟨lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm), t.2.2⟩, rfl⟩

theorem Stub.rep_zero {a : Curve} (ha : Stub a) : a.rep 0 = pt 0 := by
  rw [← ha.start, ← N17_2Chart.run_coe]; rfl

theorem Stub.rep_inj {a : Curve} (ha : Stub a) : Function.Injective a.rep := fun _ _ e => by
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at e
  exact Subtype.ext (ha.simple (Subtype.prop _) (Subtype.prop _) e)

/-- The arc in disk coordinates. -/
def arc (w : ℂ) (hw : 0 < w.im) {a : Curve} (ha : Stub a) (e : unitInterval ≃o unitInterval) :
    C(unitInterval, ℂ) :=
  ⟨fun t => kap w (a.rep (e t)), (kap_continuousOn hw).comp_continuous
    (a.rep.continuous.comp e.continuous) fun t => ha.rep_mem _⟩

section arc

variable {w : ℂ} (hw : 0 < w.im) {a : Curve} (ha : Stub a) (e : unitInterval ≃o unitInterval)

theorem arc_inj : Function.Injective (arc w hw ha e) := fun _ _ h =>
  e.injective (ha.rep_inj (kap_inj hw (ha.rep_mem _) (ha.rep_mem _) h))

theorem arc_zero : ‖arc w hw ha e 0‖ = 1 := by
  show ‖kap w (a.rep (e 0))‖ = 1
  rw [show e 0 = 0 from e.map_bot, ha.rep_zero, norm_kap_zero hw]

theorem arc_lt {t : unitInterval} (ht : t ≠ 0) : ‖arc w hw ha e t‖ < 1 := by
  have h : e t ≠ 0 := fun h => ht (e.injective (h.trans (show e 0 = 0 from e.map_bot).symm))
  exact mem_ball_zero_iff.1 (kap_half hw (ha.rep_half h))

theorem arc_range : range (arc w hw ha e) = kap w '' a.trace := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, N17_2Chart.rep_mem_trace a _, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨e.symm ⟨t, ht⟩, ?_⟩
    show kap w (a.rep (e (e.symm _))) = _
    rw [e.apply_symm_apply, ← N17_2Chart.run_coe]

theorem arc_ne (h : pt w ∉ a.trace) (t : unitInterval) : arc w hw ha e t ≠ 0 := fun h0 => h <| by
  have h1 : kap w (a.rep (e t)) = kap w (pt w) := by rw [kap_pt, sub_self, zero_div]; exact h0
  rw [← kap_inj hw (ha.rep_mem _) (subset_closure (mem_half.2 hw)) h1]
  exact N17_2Chart.rep_mem_trace a _

theorem arc_image : kap w '' (half \ a.trace) = ball 0 1 \ range (arc w hw ha e) := by
  rw [arc_range hw ha e, ← kap_im_half hw]
  ext z; constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨p, h1, rfl⟩, ?_⟩
    rintro ⟨q, h3, h4⟩
    rw [kap_inj hw (ha.trace_shut h3) (subset_closure h1) h4] at h3
    exact h2 h3
  · rintro ⟨⟨p, h1, rfl⟩, h2⟩
    exact ⟨p, ⟨h1, fun h => h2 ⟨p, h, rfl⟩⟩, rfl⟩

end arc

/-- **Convergence of slit charts**, when a common interior point is available. -/
theorem slit_lim_at {a : ℕ → Curve} {a₀ : Curve} (hs : ∀ n, Stub (a n)) (hs₀ : Stub a₀)
    (ht : Tendsto a atTop (𝓝 a₀)) {f : ℕ → SphereMap} {h : SphereMap} {r : ℕ → Side → ℝ → ℝ}
    {r₀ : Side → ℝ → ℝ} (hf : ∀ n, Slit (a n) (f n) (r n)) (hh : Slit a₀ h r₀) {w : ℂ} (hw : 0 < w.im)
    (hwn : ∀ n, pt w ∉ (a n).trace) (hw₀ : pt w ∉ a₀.trace) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ N8_1Fin.CC (fun n => f n ∘ aff (c n) 0) h := by
  have him : ∀ n, f n '' half = half \ (a n).trace := fun n => (hf n).chart.1.1.2.2.1.image_eq
  have him₀ : h '' half = half \ a₀.trace := hh.chart.1.1.2.2.1.image_eq
  choose c hc ζ β Φ hD using fun n => sem_form (hf n).sem hw (by rw [him n]; exact ⟨mem_half.2 hw, hwn n⟩)
  obtain ⟨c', hc', ζ', β', Ψ, hD'⟩ := sem_form hh.sem hw (by rw [him₀]; exact ⟨mem_half.2 hw, hw₀⟩)
  have haff : ∀ {c : ℝ}, 0 < c → aff c 0 '' half = half := fun {c} hc => by
    refine subset_antisymm (N17_2Chart.mapsTo_aff_half hc 0).image_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨pt ((c⁻¹ : ℝ) * z), mem_half.2 (by
      rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 hc) hz), ?_⟩
    rw [aff_pt]
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    congr 1
    push_cast
    field_simp
    simp
  obtain ⟨e, he⟩ := rep_close ht
  set α : ℕ → C(unitInterval, ℂ) := fun n => arc w hw (hs n) (e n) with hα
  set g : C(unitInterval, ℂ) := arc w hw hs₀ (OrderIso.refl _) with hg
  have hlim : Tendsto α atTop (𝓝 g) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    have hu := (isClosed_closure (s := half)).isCompact.uniformContinuousOn_of_continuous (kap_continuousOn hw)
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    filter_upwards [he δ hδ] with n hn t
    exact h1 _ (hs₀.rep_mem _) _ ((hs n).rep_mem _) (by rw [dist_comm]; exact hn t)
  have key : TendstoUniformlyOn Φ Ψ atTop (closedBall 0 1) :=
    slim_core hlim (fun n => arc_inj hw (hs n) _) (arc_inj hw hs₀ _) (fun n => arc_zero hw (hs n) _)
      (fun n t ht => arc_lt hw (hs n) _ ht) (fun t ht => arc_lt hw hs₀ _ ht)
      (fun n t => arc_ne hw (hs n) _ (hwn n) t) (fun t => arc_ne hw hs₀ _ hw₀ t)
      (fun n => (hD n).toUMap) hD'.toUMap
      (fun n => by rw [(hD n).im_ball, image_comp, haff (hc n), him n]; exact arc_image hw (hs n) _)
      (by rw [hD'.im_ball, image_comp, haff hc', him₀]; exact arc_image hw hs₀ _)
  have hz : ∀ c : ℝ, aff c 0 (pt 0) = pt 0 := fun c => by rw [aff_pt]; simp
  have hi : ∀ c : ℝ, aff c 0 pole = pole := fun c => rfl
  have hback : ∀ p ∈ closure half, aff c' 0 p ∈ closure half := fun p hp => N17_2Chart.mapsTo_aff hc' 0 hp
  have hinj := (N7_3Fin.Emb.aff hc' 0).inj
  have hCC : N8_1Fin.CC (fun n => f n ∘ aff (c n) 0) (h ∘ aff c' 0) := by
    refine sem_lim (fun n => (hf n).sem.dil (hc n)) (hh.sem.dil hc') (fun n => ?_) ?_ ?_ ?_ ?_ hw hD hD' key
    · exact (hf n).chart.2.2
    · exact hh.chart.2.2
    · have h1 : ∀ n, (f n ∘ aff (c n) 0) (pt 0) = (a n).finish := fun n => by
        rw [Function.comp_apply, hz, (hf n).chart.2.1]
      have h2 : (h ∘ aff c' 0) (pt 0) = a₀.finish := by rw [Function.comp_apply, hz, hh.chart.2.1]
      simp only [h1, h2]
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [he ε hε] with n hn
      have := hn 1
      rw [show (e n) 1 = 1 from (e n).map_top, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
      exact this
    · intro p hp h1
      exact hinj hp pole_mem ((hh.pol _ (hback p hp) h1).trans (hi c').symm)
    · intro p hp h1
      rw [Function.comp_apply, Function.comp_apply, hz, hh.chart.2.1] at h1
      exact hinj hp pt_zero_mem ((hh.tip _ (hback p hp) h1).trans (hz c').symm)
  refine ⟨fun n => c n * c'⁻¹, fun n => mul_pos (hc n) (inv_pos.2 hc'), ?_⟩
  have h1 := hCC.comp (N8_1Fin.CC.const (N7_3Fin.Emb.aff (inv_pos.2 hc') 0).cont)
    (fun _ => N17_2Chart.mapsTo_aff (inv_pos.2 hc') 0) (N17_2Chart.mapsTo_aff (inv_pos.2 hc') 0)
  have hcomp : ∀ x y : ℝ, aff x 0 ∘ aff y 0 = aff (x * y) 0 := fun x y => by
    funext p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt _ = pt _
      congr 1; push_cast; ring
  refine h1.congr (.of_forall fun n p _ => ?_) fun p _ => ?_
  · show f n (aff _ 0 p) = f n ((aff (c n) 0 ∘ aff c'⁻¹ 0) p)
    rw [hcomp]
  · show h p = h ((aff c' 0 ∘ aff c'⁻¹ 0) p)
    rw [hcomp, mul_inv_cancel₀ hc'.ne']
    congr 1
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => show pt z = pt _; congr 1; simp

/-- **Convergence of slit charts.** -/
theorem slit_lim {a : ℕ → Curve} {a₀ : Curve} (hs : ∀ n, Stub (a n)) (hs₀ : Stub a₀)
    (ht : Tendsto a atTop (𝓝 a₀)) {f : ℕ → SphereMap} {h : SphereMap} {r : ℕ → Side → ℝ → ℝ}
    {r₀ : Side → ℝ → ℝ} (hf : ∀ n, Slit (a n) (f n) (r n)) (hh : Slit a₀ h r₀) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ N8_1Fin.CC (fun n => f n ∘ aff (c n) 0) h := by
  obtain ⟨p, ⟨w, hw, rfl⟩, hw₀⟩ := hh.chart.1.1.2.1.2.nonempty
  have hev : ∀ᶠ n in atTop, pt w ∉ (a n).trace := by
    obtain ⟨e, he⟩ := rep_close ht
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (Stub.closed a₀).isOpen_compl _ hw₀
    filter_upwards [he δ hδ] with n hn
    rintro ⟨t, ht, e1⟩
    have h1 := hn ((e n).symm ⟨t, ht⟩)
    rw [(e n).apply_symm_apply, ← N17_2Chart.run_coe] at h1
    change dist ((a n).run t) _ < δ at h1
    rw [e1, dist_comm] at h1
    exact hb h1 (N17_2Chart.rep_mem_trace a₀ _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨c, hc, hCC⟩ := slit_lim_at (a := fun n => a (n + N)) (fun n => hs _) hs₀
    (ht.comp (tendsto_add_atTop_nat N)) (fun n => hf _) hh hw (fun n => hN _ (Nat.le_add_left _ _)) hw₀
  refine ⟨fun n => c (n - N), fun n => hc _, fun q hq => ?_⟩
  have h1 := hCC q hq
  have h2 : (atTop : Filter ℕ) ×ˢ 𝓝[closure half] q =
      map (fun y : ℕ × Sph => (y.1 + N, y.2)) (atTop ×ˢ 𝓝[closure half] q) := by
    have h3 := prod_map_map_eq (f₁ := (atTop : Filter ℕ)) (f₂ := 𝓝[closure half] q) (m₁ := (· + N))
      (m₂ := (id : Sph → Sph))
    rw [Filter.map_add_atTop_eq_nat, map_id] at h3
    exact h3
  rw [h2, tendsto_map'_iff]
  refine h1.congr fun y => ?_
  show f (y.1 + N) (aff (c y.1) 0 y.2) = f (y.1 + N) (aff (c (y.1 + N - N)) 0 y.2)
  rw [Nat.add_sub_cancel]

end IGBlueprint.Lib.N13_1Fin
