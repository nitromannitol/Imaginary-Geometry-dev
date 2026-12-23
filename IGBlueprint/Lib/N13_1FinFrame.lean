import IGBlueprint.Lib.N13_1FinScale

/-!
# Node 13.1: the frame of a channel

`fr G`: the chart of the region of a channel by the half-plane (the identity for the whole half-plane, the
chart between the shields otherwise). `fr_spec`: it is an embedding onto the region that keeps both ends.
`fr_lim`: the frames of converging channels converge, after suitable dilations.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The chart between a usable pair. -/
theorem btw_of_usable {s : Shields} (h : usable s) : Btw s.1 s.2 (betweenChart s.1 s.2) := by
  obtain ⟨hL, hR, sL, sR, U, hU, f, hf⟩ := h
  obtain ⟨V, hV⟩ := Classical.epsilon_spec (p := fun f => ∃ U, IsBetween s.1 s.2 U f) ⟨f, U, hf⟩
  change IsBetween s.1 s.2 V (betweenChart s.1 s.2) at hV
  set g := betweenChart s.1 s.2
  have h1 := hf.1
  have h2 := hV.1
  rw [hL.1, hL.2.1] at h1 h2
  have e : V = U := region_unique h2 h1 fun σ => by
    cases σ
    · rw [hV.2.2.2.1, hf.2.2.2.1]
    · rw [hV.2.2.2.2, hf.2.2.2.2]
  subst e
  have hup : MapsTo g half half := fun p hp => hU (h2.1.1.1.2.2.1.mapsTo hp)
  refine ⟨⟨h2.1.1.2, h2.2, h2.1.2.2, hup, fun z hz => ?_⟩, h2.1.2.1, hV.2.2.2.1, hV.2.2.2.2⟩
  refine (h2.1.1.1.2.2.2.2 z (N17_2Chart.mem_half.2 hz) fun e => ?_).differentiableWithinAt
  obtain ⟨w, -, hw⟩ := hup (N17_2Chart.mem_half.2 hz)
  rw [e] at hw
  exact OnePoint.coe_ne_infty w hw

/-- The two shields of a usable pair meet only at the ends. -/
theorem pr_of_usable {s : Shields} (h : usable s) : Pr s.1 s.2 := by
  have hB := btw_of_usable h
  obtain ⟨hL, hR, sL, sR, -⟩ := h
  refine ⟨hL, sL, hR, sR, fun p h1 h2 => ?_⟩
  rcases trace_split _ h1 with h3 | h3 | h3
  · rcases trace_split _ h2 with h4 | h4 | h4
    · rw [← hB.left] at h3
      rw [← hB.right] at h4
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h3
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h4
      have := realPt_inj (hB.emb.inj (realPt_mem _) (realPt_mem _) e)
      subst this
      have hx' : 0 < Side.left.sign * y := hx
      have hy' : 0 < Side.right.sign * y := hy
      simp only [Side.sign] at hx' hy'
      linarith
    · exact .inl (h4.trans hR.1)
    · exact .inr (h4.trans hR.2.1)
  · exact .inl (h3.trans hL.1)
  · exact .inr (h3.trans hL.2.1)

/-- The frame of a channel. -/
def fr : Channel → SphereMap
  | none => id
  | some s => betweenChart s.1 s.2

/-- An embedding of the half-plane onto a region, keeping both ends. -/
structure Fr (F : SphereMap) (Ω : Region) : Prop where
  emb : Emb F
  zero : F (pt 0) = pt 0
  img : F '' half = Ω

theorem fr_spec {G : Channel} (hG : G.good) : Fr (fr G) G.region := by
  match G with
  | none => exact ⟨Emb.id, rfl, image_id _⟩
  | some s =>
    have h := btw_of_usable (hG s rfl)
    exact ⟨h.emb, h.zero, rfl⟩

theorem cc_shift {f : ℕ → SphereMap} {h : SphereMap} (N : ℕ) (hC : N8_1Fin.CC (fun n => f (n + N)) h) :
    N8_1Fin.CC f h := by
  intro q hq
  have h2 : (atTop : Filter ℕ) ×ˢ 𝓝[closure half] q =
      map (fun y : ℕ × Sph => (y.1 + N, y.2)) (atTop ×ˢ 𝓝[closure half] q) := by
    have h3 := prod_map_map_eq (f₁ := (atTop : Filter ℕ)) (f₂ := 𝓝[closure half] q) (m₁ := (· + N))
      (m₂ := (id : Sph → Sph))
    rw [Filter.map_add_atTop_eq_nat, map_id] at h3
    exact h3
  rw [h2, tendsto_map'_iff]
  exact hC q hq

/-- Dilations of the limit can be moved to the sequence. -/
theorem cc_unscale {f : ℕ → SphereMap} {g : SphereMap} {a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, 0 < a n) (hb : 0 < b)
    (hC : N8_1Fin.CC (fun n => f n ∘ aff (a n) 0) (g ∘ aff b 0)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ N8_1Fin.CC (fun n => f n ∘ aff (c n) 0) g := by
  refine ⟨fun n => a n * b⁻¹, fun n => mul_pos (ha n) (inv_pos.2 hb), ?_⟩
  have h1 := hC.comp (N8_1Fin.CC.const (Emb.aff (inv_pos.2 hb) 0).cont)
    (fun _ => N17_2Chart.mapsTo_aff (inv_pos.2 hb) 0) (N17_2Chart.mapsTo_aff (inv_pos.2 hb) 0)
  refine h1.congr (.of_forall fun n p _ => ?_) fun p _ => ?_
  · show f n (aff _ 0 p) = f n ((aff (a n) 0 ∘ aff b⁻¹ 0) p)
    rw [aff_comp]
  · show g p = g ((aff b 0 ∘ aff b⁻¹ 0) p)
    rw [aff_inv' hb.ne']; rfl

/-- **The frames of converging channels converge.** -/
theorem fr_lim {G : Channel} {U : ℕ → Channel} (hG : G.good) (hU : ∀ i, (U i).good) (hA : G.approaches U)
    {y : ℕ → Curve} {x : Curve} (hy : ∀ i, Middle (y i)) (hx : Middle x)
    (hyU : ∀ i, (y i).openTrace ⊆ (U i).region) (hxG : x.openTrace ⊆ G.region)
    (hl : Tendsto y atTop (𝓝 x)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ (∀ n, U n = none → c n = 1) ∧
      N8_1Fin.CC (fun n => fr (U n) ∘ aff (c n) 0) (fr G) := by
  classical
  match G with
  | none =>
    refine ⟨fun _ => 1, fun _ => one_pos, fun _ _ => rfl, ?_⟩
    have h1 : ∀ᶠ i in atTop, U i = none := hA
    refine (N8_1Fin.CC.const (g := id) continuousOn_id).congr ?_ fun _ _ => rfl
    filter_upwards [h1] with i hi p _
    show fr (U i) (aff 1 0 p) = p
    rw [hi, aff_one]; rfl
  | some s =>
    obtain ⟨t, h1, h2, h3⟩ := hA
    rw [CurveMeas.directedLimit_iff] at h2 h3
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    obtain ⟨e, he⟩ := rep_close hl
    set t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with ht0
    have ht₀ : t₀ ≠ 0 ∧ t₀ ≠ 1 := by
      constructor <;> intro h <;> have := congrArg Subtype.val h <;> norm_num [t₀] at this
    have hmid : ∀ {c : Curve} (_ : Middle c) (e : unitInterval ≃o unitInterval), c.rep (e t₀) ∈ c.openTrace := by
      intro c hc e
      rw [openTrace_simple hc.2.1]
      refine ⟨N17_2Chart.rep_mem_trace c _, ?_⟩
      have hinj : ∀ u v : unitInterval, c.rep u = c.rep v → u = v := fun u v h => by
        rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
        exact Subtype.ext (hc.2.1 u.2 v.2 h)
      rintro (h | h)
      · have h' : c.rep (e t₀) = c.rep 0 := by rw [h, ← N17_2Chart.run_coe]; rfl
        exact ht₀.1 (e.injective ((hinj _ _ h').trans e.map_bot.symm))
      · have h' : c.rep (e t₀) = c.rep 1 := by rw [h, ← N17_2Chart.run_coe]; rfl
        exact ht₀.2 (e.injective ((hinj _ _ h').trans e.map_top.symm))
    have hnp : ∀ {c : Curve} (_ : Middle c) (e : unitInterval ≃o unitInterval),
        pt (value (c.rep (e t₀))) = c.rep (e t₀) ∧ 0 < (value (c.rep (e t₀))).im := fun {c} hc e => by
      obtain ⟨z, hz, h⟩ := hc.2.2 (hmid hc e)
      rw [← h]; exact ⟨rfl, hz⟩
    set w' : ℂ := value (x.rep t₀) with hw'
    obtain ⟨p1, p2⟩ := hnp hx (OrderIso.refl _)
    change pt w' = x.rep t₀ at p1
    have hwl : Tendsto (fun n => value ((y (n + N)).rep (e (n + N) t₀))) atTop (𝓝 w') := by
      have h4 : Tendsto (fun n => (y (n + N)).rep (e (n + N) t₀)) atTop (𝓝 (x.rep t₀)) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [(tendsto_add_atTop_nat N).eventually (he ε hε)] with n hn using hn t₀
      have h5 : ContinuousAt value (x.rep t₀) := N4_5.continuousAt_value (by
        rw [← p1]; exact OnePoint.coe_ne_infty w')
      exact h5.tendsto.comp h4
    have hUs : ∀ n, U (n + N) = some (t (n + N)) := fun n => hN _ (Nat.le_add_left _ _)
    have hus : ∀ n, usable (t (n + N)) := fun n => hU (n + N) _ (hUs n)
    obtain ⟨a, ha, b, hb, hC⟩ := pair_lim (h2.comp (tendsto_add_atTop_nat N)) (h3.comp (tendsto_add_atTop_nat N))
      (fun n => pr_of_usable (hus n)) (pr_of_usable (hG s rfl)) (fun n => btw_of_usable (hus n))
      (btw_of_usable (hG s rfl)) (fun n => (hnp (hy (n + N)) (e (n + N))).2) p2 hwl
      (fun n => by
        rw [(hnp (hy (n + N)) (e (n + N))).1]
        have h6 := hyU (n + N) (hmid (hy (n + N)) (e (n + N)))
        rw [hUs n] at h6
        exact h6)
      (by
        change pt w' ∈ _
        rw [p1]
        exact hxG (hmid hx (OrderIso.refl _)))
    obtain ⟨c, hc, hCC⟩ := cc_unscale ha hb hC
    refine ⟨fun n => if U n = none then 1 else c (n - N), fun n => ?_, fun n h => ite_eq_left h,
      cc_shift N (hCC.congr (.of_forall fun n p _ => ?_) fun _ _ => rfl)⟩
    · show 0 < if U n = none then (1 : ℝ) else c (n - N)
      split_ifs
      · exact one_pos
      · exact hc _
    · have h1 : (if U (n + N) = none then (1 : ℝ) else c (n + N - N)) = c n := by
        rw [Nat.add_sub_cancel, hUs n]; simp
      show fr (U (n + N)) (aff (if U (n + N) = none then (1 : ℝ) else c (n + N - N)) 0 p) =
        betweenChart _ _ (aff (c n) 0 p)
      rw [h1, hUs n]
      rfl

end IGBlueprint.Lib.N13_1Fin
