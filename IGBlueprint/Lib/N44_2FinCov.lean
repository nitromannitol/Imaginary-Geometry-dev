import IGBlueprint.Lib.N44_1FinGro
import IGBlueprint.Lib.N44_1FinBac
import IGBlueprint.Lib.N44_1FinStem

/-!
# Node 44.2, step `EdgeStep`: the arms are covered by first arcs

`Fills.cover_arc`: after each point `b₀` of the arm of a seed `i` in the half-plane, a piece of the arm lies on the first arc of a seed `d`
which is visited before `i`. The seed `d` is visited just after the first visit of `b₀`; its arm goes to `b₀` through the points which are
visited in between, and then it follows the arm of `i`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N44_1Fin (Legs Fills Stem vis vis_spec vis_between)
open IGBlueprint.Lib.N17_2Window (continuous_run)

local notation "I" => unitInterval

variable {z : SeedList} {a : Side → ℕ → Curve} {c : Curve}

theorem isClosed_run (c : Curve) (u v : ℝ) : IsClosed (c.run '' Icc u v) := (isCompact_Icc.image (continuous_run c)).isClosed

/-- The arms of a seed are visited before the seed, and they are in the frontier of the past. -/
theorem arm_past (hL : Legs z a) (h : Fills z a c) (s : Side) (i : ℕ) :
    (a s i).trace ⊆ c.run '' Icc 0 (vis c z i) ∧ (a s i).trace ⊆ closure (c.run '' Icc 0 (vis c z i))ᶜ := by
  have h1 : half ∩ (a s i).trace ⊆ frontier (c.run '' Icc 0 (vis c z i)) := fun q hq => by
    have h2 : q ∈ half ∩ ((a .left i).trace ∪ (a .right i).trace) := ⟨hq.1, by cases s; exacts [.inl hq.2, .inr hq.2]⟩
    rw [← h.past_front i] at h2; exact h2.2
  have h3 := N44_1Fin.BacAux.arm_closure (hL.simple s i) (hL.rough s i) (hL.inside s i)
  rw [frontier_eq_closure_inter_closure] at h1
  constructor
  · rw [← h3]
    exact closure_minimal (fun q hq => (isClosed_run c _ _).closure_subset (h1 hq).1) (isClosed_run c _ _)
  · rw [← h3]
    exact closure_minimal (fun q hq => (h1 hq).2) isClosed_closure

/-- A point of an arm which is visited by the past of an earlier seed is on its arm. -/
theorem arm_early (hL : Legs z a) (h : Fills z a c) {s : Side} {i d : ℕ} (hd : vis c z d < vis c z i) {q : Sph} (hq : q ∈ half)
    (h1 : q ∈ (a s i).trace) (h2 : q ∈ c.run '' Icc 0 (vis c z d)) : q ∈ (a s d).trace := by
  have h3 : q ∈ frontier (c.run '' Icc 0 (vis c z d)) := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure h2, closure_mono (compl_subset_compl.2 (image_mono (Icc_subset_Icc_right hd.le))) ((arm_past hL h s i).2 h1)⟩
  have h4 : q ∈ half ∩ ((a .left d).trace ∪ (a .right d).trace) := by rw [← h.past_front d]; exact ⟨hq, h3⟩
  have hne : i ≠ d := fun e => by rw [e] at hd; exact lt_irrefl _ hd
  have h5 : q ∉ (a s.opp d).trace := fun h' => by
    have h6 : q ∈ (a s i).trace ∩ (a s.opp d).trace := ⟨h1, h'⟩
    rw [hL.cross, ite_eq_right hne] at h6; exact h6
  cases s
  · exact h4.2.resolve_right h5
  · exact h4.2.resolve_left h5

/-- The first visit of a point of an arm. -/
theorem first_visit (hL : Legs z a) (h : Fills z a c) (s : Side) (i : ℕ) {q : Sph} (h1 : q ∈ (a s i).trace) :
    ∃ σ ∈ Icc 0 (vis c z i), c.run σ = q ∧ ∀ t ∈ Ico 0 σ, c.run t ≠ q := by
  obtain ⟨t, ht, e⟩ := (arm_past hL h s i).1 h1
  have hc : IsClosed (Icc 0 (vis c z i) ∩ c.run ⁻¹' {q}) := isClosed_Icc.inter (isClosed_singleton.preimage (continuous_run c))
  have hne : (Icc 0 (vis c z i) ∩ c.run ⁻¹' {q}).Nonempty := ⟨t, ht, e⟩
  have hb : BddBelow (Icc 0 (vis c z i) ∩ c.run ⁻¹' {q}) := ⟨0, fun x hx => hx.1.1⟩
  have h2 := hc.csInf_mem hne hb
  exact ⟨_, h2.1, h2.2, fun u hu e => absurd (csInf_le hb ⟨⟨hu.1, hu.2.le.trans h2.1.2⟩, e⟩) (not_le.2 hu.2)⟩

/-- **After each point of an arm** there is a piece of the first arc of an earlier seed. -/
theorem cover_arc (hL : Legs z a) (h : Fills z a c) {f : Side → ℕ → Curve} (hf : ∀ s i, Stem (f s i) (a s i)) (s : Side) (i : ℕ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hb : (a s i).run t₀ ∈ half) :
    ∃ d t₁, vis c z d < vis c z i ∧ t₀ < t₁ ∧ t₁ ≤ 1 ∧ ∀ t ∈ Icc t₀ t₁, (a s i).run t ∈ (f s d).trace ∧ (a s i).run t ∈ half := by
  set b := (a s i).run t₀ with hbd
  have hbm : b ∈ (a s i).trace := ⟨t₀, Ioo_subset_Icc_self ht₀, rfl⟩
  obtain ⟨σ, hσ, e1, h1⟩ := first_visit hL h s i hbm
  have hvi := vis_spec h.visits i
  have hbz : b ≠ pt (z i) := fun e => by
    have h2 : (a s i).run 0 = b := (hL.start s i).trans e.symm
    exact ht₀.1.ne (hL.simple s i ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht₀) h2)
  have hσi : σ < vis c z i := lt_of_le_of_ne hσ.2 fun e => hbz (by rw [← e1, e, hvi.2.1])
  have hO : c.run ⁻¹' half ∈ 𝓝 σ := (continuous_run c).continuousAt.preimage_mem_nhds (by rw [e1]; exact N17_2Far.isOpen_half.mem_nhds hb)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 hO
  have h3 : σ < min (σ + δ) (vis c z i) := lt_min (by linarith) hσi
  obtain ⟨d, hd⟩ := vis_between h.visits hσ.1 h3 ((min_le_right _ _).trans hvi.1.2)
  have hdi : vis c z d < vis c z i := hd.2.trans_le (min_le_right _ _)
  have hvd := vis_spec h.visits d
  have hin : ∀ t ∈ Icc σ (vis c z d), c.run t ∈ half := fun t ht => h2 (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := ht.2.trans_lt (hd.2.trans_le (min_le_left _ _))
    constructor <;> linarith [ht.1])
  -- the point on the arm of `d`
  obtain ⟨r₀, hr₀, e2⟩ := arm_early hL h hdi hb hbm ⟨σ, ⟨hσ.1, hd.1.le⟩, e1⟩
  have hbz' : b ≠ pt (z d) := fun e => hd.1.ne (hvd.2.2 σ ⟨hσ.1, hd.1.le.trans hvd.1.2⟩ (e1.trans e))
  have hr₀0 : 0 < r₀ := lt_of_le_of_ne hr₀.1 fun e => hbz' (by rw [← e2, ← e]; exact hL.start s d)
  -- before this point the arm of `d` is visited between
  have key : ∀ r ∈ Ioo 0 r₀, (a s d).run r ∈ half → (a s d).run r ∈ c.run '' Icc σ (vis c z d) := fun r hr hrh => by
    have hrI : r ∈ I := ⟨hr.1.le, hr.2.le.trans hr₀.2⟩
    obtain ⟨σ', hσ', e3, h4⟩ := first_visit hL h s d (q := (a s d).run r) ⟨r, hrI, rfl⟩
    refine ⟨σ', ⟨?_, hσ'.2⟩, e3⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := vis_between h.visits hσ'.1 hlt (hσi.le.trans hvi.1.2)
    have hkd : vis c z k < vis c z d := hk.2.trans hd.1
    obtain ⟨r', hr', e4⟩ := arm_early hL h hkd hrh ⟨r, hrI, rfl⟩ ⟨σ', ⟨hσ'.1, hk.1.le⟩, e3⟩
    have h5 := (hL.tree s d k r hrI r' hr' e4.symm).1 hrh
    have h6 : b ∈ ((a s d).part r 1).trace := by
      rw [N15_1.trace_part _ hrI.1 hrI.2 le_rfl]; exact ⟨r₀, ⟨hr.2.le, hr₀.2⟩, e2⟩
    rw [h5, N15_1.trace_part _ hr'.1 hr'.2 le_rfl] at h6
    have h7 : b ∈ (a s k).trace := image_mono (Icc_subset_Icc_left hr'.1) h6
    obtain ⟨x, hx, e5⟩ := (arm_past hL h s k).1 h7
    exact h1 x ⟨hx.1, hx.2.trans_lt hk.2⟩ e5
  have key2 : ∀ r ∈ Icc 0 r₀, (a s d).run r ∈ half := fun r hr => by
    have h4 : (a s d).run r ∈ c.run '' Icc σ (vis c z d) := by
      have h5 : closure (Ioo 0 r₀ ∩ (a s d).run ⁻¹' half) ⊆ (a s d).run ⁻¹' (c.run '' Icc σ (vis c z d)) :=
        closure_minimal (fun x hx => key x hx.1 hx.2) ((isClosed_run c _ _).preimage (continuous_run _))
      refine h5 (Metric.mem_closure_iff.2 fun ε hε => ?_)
      have h6 : max 0 (r - ε) < min r₀ (r + ε) := by
        refine max_lt (lt_min hr₀0 (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
      obtain ⟨x, hx, h7⟩ := N44_1Fin.BacAux.no_interval (hL.simple s d) (hL.rough s d) (hL.inside s d) (le_max_left _ _) h6
        ((min_le_left _ _).trans hr₀.2)
      refine ⟨x, ⟨⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩, h7⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h8 := (le_max_right _ _).trans_lt hx.1
      have h9 := hx.2.trans_le (min_le_right _ _)
      constructor <;> linarith
    obtain ⟨t, ht, e⟩ := h4
    rw [← e]; exact hin t ht
  -- a little more of the arm of `d` is on its first arc
  obtain ⟨-, -, τ, hτ, f1, -, -, f3⟩ := hf s d
  have hτr : r₀ < τ := by
    by_contra h'
    exact f3 (key2 τ ⟨hτ.1, not_lt.1 h'⟩)
  have h8 := (hL.tree s i d t₀ (Ioo_subset_Icc_self ht₀) r₀ hr₀ e2.symm).1 hb
  have hF : IsClosed ((a s d).run '' Icc τ 1) := isClosed_run _ _ _
  have h9 : b ∉ (a s d).run '' Icc τ 1 := by
    rintro ⟨x, hx, e⟩
    exact absurd (hL.simple s d ⟨hτ.1.trans hx.1, hx.2⟩ hr₀ (e.trans e2.symm)) (hτr.trans_le hx.1).ne'
  have h10a : ∀ᶠ t in 𝓝 t₀, (a s i).run t ∈ half :=
    (continuous_run (a s i)).continuousAt.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hb)
  have h10b : ∀ᶠ t in 𝓝 t₀, (a s i).run t ∉ (a s d).run '' Icc τ 1 :=
    (continuous_run (a s i)).continuousAt.preimage_mem_nhds (hF.isOpen_compl.mem_nhds h9)
  have h10 := h10a.and h10b
  obtain ⟨ε, hε, h11⟩ := Metric.mem_nhds_iff.1 h10
  refine ⟨d, min 1 (t₀ + ε / 2), hdi, lt_min ht₀.2 (by linarith), min_le_left _ _, fun t ht => ?_⟩
  have h12 := h11 (show t ∈ Metric.ball t₀ ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := ht.2.trans (min_le_right _ _)
    constructor <;> linarith [ht.1])
  refine ⟨?_, h12.1⟩
  have h13 : (a s i).run t ∈ ((a s i).part t₀ 1).trace := by
    rw [N15_1.trace_part _ ht₀.1.le ht₀.2.le le_rfl]; exact ⟨t, ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, rfl⟩
  rw [h8, N15_1.trace_part _ hr₀.1 hr₀.2 le_rfl] at h13
  obtain ⟨x, hx, e⟩ := h13
  rw [f1]
  refine ⟨x, ⟨hr₀.1.trans hx.1, ?_⟩, e⟩
  by_contra h'
  exact h12.2 ⟨x, ⟨(not_le.1 h').le, hx.2⟩, e⟩

/-- **The same for a chart**: an interval on which the chart runs along an arm contains a point near which it runs along the first arc of
an earlier seed. -/
theorem cover_chart (hL : Legs z a) (h : Fills z a c) {f : Side → ℕ → Curve} (hf : ∀ s i, Stem (f s i) (a s i)) (s : Side) (i : ℕ)
    {F : ℂ → ℂ} {α β : ℝ} (hc : ContinuousOn (fun y : ℝ => F y) (Ioo α β)) (hαβ : α < β) (hne : ∀ v, ∃ u ∈ Ioo α β, F (u : ℝ) ≠ v)
    (hF : ∀ u ∈ Ioo α β, pt (F u) ∈ half ∧ pt (F u) ∈ (a s i).trace) :
    ∃ u ∈ Ioo α β, ∃ d, vis c z d < vis c z i ∧ ∀ᶠ y : ℝ in 𝓝 u, pt (F y) ∈ (f s d).trace ∧ pt (F y) ∈ half := by
  have hinj := hL.simple s i
  have hem : Topology.IsClosedEmbedding fun t : I => (a s i).run t :=
    ((continuous_run (a s i)).comp continuous_subtype_val).isClosedEmbedding fun x y h => Subtype.ext (hinj x.2 y.2 h)
  choose! θ hθ using fun u (hu : u ∈ Ioo α β) => (hF u hu).2
  let θ' : Ioo α β → I := fun u => ⟨θ u, (hθ u u.2).1⟩
  have hFc : Continuous fun u : Ioo α β => F (u : ℝ) :=
    continuousOn_iff_continuous_domRestrict.1 hc
  have hθc' : Continuous θ' := by
    rw [hem.isInducing.continuous_iff]
    have e : (fun t : I => (a s i).run t) ∘ θ' = fun u : Ioo α β => pt (F (u : ℝ)) := funext fun u => (hθ u u.2).2
    rw [e]; exact OnePoint.continuous_coe.comp hFc
  have hθc : ContinuousOn θ (Ioo α β) := continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hθc')
  obtain ⟨u₁, hu₁⟩ := nonempty_Ioo.2 hαβ
  obtain ⟨u₂, hu₂, hne⟩ := hne (F u₁)
  have hθne : θ u₁ ≠ θ u₂ := fun e => hne (OnePoint.coe_injective (by
    show pt (F u₂) = pt (F u₁)
    rw [← (hθ u₁ hu₁).2, ← (hθ u₂ hu₂).2, e]))
  -- two points with increasing parameters
  obtain ⟨v₁, hv₁, v₂, hv₂, hlt⟩ : ∃ v₁ ∈ Ioo α β, ∃ v₂ ∈ Ioo α β, θ v₁ < θ v₂ := by
    rcases lt_or_gt_of_ne hθne with h | h
    exacts [⟨u₁, hu₁, u₂, hu₂, h⟩, ⟨u₂, hu₂, u₁, hu₁, h⟩]
  have ivt : ∀ t ∈ Ioo (θ v₁) (θ v₂), ∃ u ∈ Ioo α β, θ u = t := fun t ht => by
    have hsub : uIcc v₁ v₂ ⊆ Ioo α β := (ordConnected_Ioo.uIcc_subset hv₁ hv₂)
    obtain ⟨u, hu, e⟩ := intermediate_value_uIcc (hθc.mono hsub) (Icc_subset_uIcc (Ioo_subset_Icc_self ht))
    exact ⟨u, hsub hu, e⟩
  obtain ⟨t₀, ht₀⟩ := exists_between hlt
  obtain ⟨u₀, hu₀, e₀⟩ := ivt t₀ ht₀
  have hI₀ : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨(hθ v₁ hv₁).1.1.trans_lt ht₀.1, ht₀.2.trans_le (hθ v₂ hv₂).1.2⟩
  obtain ⟨d, t₁, h1, h2, -, h3⟩ := cover_arc hL h hf s i hI₀ (by rw [← e₀, (hθ u₀ hu₀).2]; exact (hF u₀ hu₀).1)
  obtain ⟨t, ht⟩ := exists_between (lt_min h2 ht₀.2)
  obtain ⟨u, hu, e⟩ := ivt t ⟨ht₀.1.trans ht.1, ht.2.trans_le (min_le_right _ _)⟩
  refine ⟨u, hu, d, h1, ?_⟩
  have h4 : ∀ᶠ y in 𝓝 u, θ y ∈ Ioo t₀ t₁ := (hθc.continuousAt (isOpen_Ioo.mem_nhds hu)).eventually_mem
    (by rw [e]; exact isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  filter_upwards [h4, isOpen_Ioo.mem_nhds hu] with y hy hyI
  have h5 := h3 (θ y) (Ioo_subset_Icc_self hy)
  rwa [(hθ y hyI).2] at h5

end IGBlueprint.Lib.N44_2Fin
