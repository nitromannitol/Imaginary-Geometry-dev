import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_1FinCorrB

/-!
# Node 27.1: caps bounded by a smooth arc

`capW` is the cap with a given smooth edge and a given region inside; `capW_valid` checks the
conditions of `Cap.valid` from facts in the plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

local notation "I" => unitInterval

/-- An arc in the closed half-plane with its ends on the real line. -/
structure SmoothArc (γ : ℝ → ℂ) (l r : ℝ) : Prop where
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ I
  inj : InjOn γ I
  zero : γ 0 = l
  one : γ 1 = r
  up : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im
  d0 : (derivWithin γ I 0).im ≠ 0
  d1 : (derivWithin γ I 1).im ≠ 0

section Arc

variable {γ : ℝ → ℂ} {l r : ℝ} (h : SmoothArc γ l r)
include h

theorem SmoothArc.cont : ContinuousOn γ I := h.smooth.continuousOn

def rawOf (γ : ℝ → ℂ) (hc : ContinuousOn γ I) : RawCurve :=
  ⟨fun u => pt (γ u), OnePoint.continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 hc)⟩

omit h in
theorem edge_eq (hc : ContinuousOn γ I) : Curve.ofFun (pt ∘ γ) = Curve.ofRaw (rawOf γ hc) :=
  N17_2Chart.ofFun_eq fun _ => rfl

theorem SmoothArc.raw_inj : Function.Injective (rawOf γ h.cont) :=
  fun a b hab => Subtype.ext (h.inj a.2 b.2 (OnePoint.coe_injective hab))

omit h in
theorem edge_trace (hc : ContinuousOn γ I) : (Curve.ofFun (pt ∘ γ)).trace = pt '' (γ '' I) := by
  rw [edge_eq hc, N15_3G1Cut.trace_ofRaw]
  ext x
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨γ u, ⟨u, u.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩

/-- Times of the representative and raw times. -/
theorem SmoothArc.rep (s : I) :
    ∃ t : I, (Curve.ofFun (pt ∘ γ)).rep s = pt (γ t) ∧ (t = 0 → s = 0) ∧ (t = 1 → s = 1) := by
  set p := rawOf γ h.cont
  have hL : 0 < Curve.clock p 1 :=
    N6_3.clock_pos_of_ne (u := 1) fun e => one_ne_zero (h.raw_inj e)
  obtain ⟨t, rfl⟩ := N4_3Rep.Phi_surj p hL s
  have hrep : (Curve.ofFun (pt ∘ γ)).rep = N4_3Rep.q p hL := by
    rw [edge_eq h.cont]; exact N6_3.rep_ofRaw p hL
  refine ⟨t, by rw [hrep, N4_3Rep.q_Phi]; rfl, fun e => ?_, fun e => ?_⟩
  · rw [e]; exact N4_3Rep.Phi_zero p hL
  · rw [e]; exact N4_3Rep.Phi_one p hL

theorem SmoothArc.simple : (Curve.ofFun (pt ∘ γ)).Simple := by
  intro a ha b hb hab
  set p := rawOf γ h.cont
  have hL : 0 < Curve.clock p 1 :=
    N6_3.clock_pos_of_ne (u := 1) fun e => one_ne_zero (h.raw_inj e)
  have hrep : (Curve.ofFun (pt ∘ γ)).rep = N4_3Rep.q p hL := by
    rw [edge_eq h.cont]; exact N6_3.rep_ofRaw _ hL
  have h' : (Curve.ofFun (pt ∘ γ)).rep ⟨a, ha⟩ = (Curve.ofFun (pt ∘ γ)).rep ⟨b, hb⟩ := by
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact hab
  obtain ⟨ua, hua⟩ := N4_3Rep.Phi_surj p hL ⟨a, ha⟩
  obtain ⟨ub, hub⟩ := N4_3Rep.Phi_surj p hL ⟨b, hb⟩
  rw [← hua, ← hub, hrep, N4_3Rep.q_Phi, N4_3Rep.q_Phi] at h'
  have e := h.raw_inj h'
  have e2 : (⟨a, ha⟩ : I) = ⟨b, hb⟩ := by rw [← hua, ← hub, e]
  exact congrArg Subtype.val e2

theorem SmoothArc.start : (Curve.ofFun (pt ∘ γ)).start = realPt l := by
  rw [edge_eq h.cont, N4_3Rep.start_ofRaw]
  show pt (γ 0) = pt (l : ℂ)
  rw [h.zero]

theorem SmoothArc.finish : (Curve.ofFun (pt ∘ γ)).finish = realPt r := by
  rw [edge_eq h.cont, N4_3Rep.finish_ofRaw]
  show pt (γ 1) = pt (r : ℂ)
  rw [h.one]

theorem SmoothArc.psc : PieceSmoothCrosscut (Curve.ofFun (pt ∘ γ)) := by
  refine ⟨⟨h.simple, ?_, ?_, ?_⟩, γ, h.cont, h.inj, rfl, ⟨1, fun i => (i : ℝ),
    Nat.strictMono_cast, Nat.cast_zero, Nat.cast_one, fun i hi => ?_⟩, h.d0, h.d1⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
    rw [show s = ((⟨s, hsI⟩ : I) : ℝ) from rfl, N17_2Chart.run_coe]
    obtain ⟨t, ht, h0, h1⟩ := h.rep ⟨s, hsI⟩
    rw [ht]
    have ht0 : (t : ℝ) ≠ 0 := fun e => by
      have := congrArg Subtype.val (h0 (Subtype.ext e)); simp at this; linarith [hs.1]
    have ht1 : (t : ℝ) ≠ 1 := fun e => by
      have := congrArg Subtype.val (h1 (Subtype.ext e)); simp at this; linarith [hs.2]
    exact ⟨γ t, h.up t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
  · rw [h.start]; exact N17_2Far.pt_real_mem _
  · rw [h.finish]; exact N17_2Far.pt_real_mem _
  · have : i = 0 := by omega
    subst this
    simpa using h.smooth

end Arc

/-- The cap with edge `γ` around the region `S`. -/
def capW (l r : ℝ) (γ : ℝ → ℂ) (S : Set ℂ) : Cap := ⟨l, r, Curve.ofFun (pt ∘ γ), win S⟩

theorem points_win {S : Set ℂ} (hS : IsOpen S) : points (win S) = S := hS.interior_eq

/-- The planar facts behind a valid cap. -/
structure CapRegion (l r : ℝ) (γ : ℝ → ℂ) (S : Set ℂ) : Prop where
  arc : SmoothArc γ l r
  l0 : l < 0
  r0 : 0 < r
  op : IsOpen S
  conn : IsConnected S
  up : S ⊆ H
  cpt : IsCompact (closure S)
  bd : closure S = S ∪ γ '' I ∪ Complex.ofReal '' Icc l r
  off : Disjoint S (γ '' I)

section Region

variable {l r : ℝ} {γ : ℝ → ℂ} {S : Set ℂ} (h : CapRegion l r γ S)
include h

theorem CapRegion.onS : onSphere (capW l r γ S).inside = pt '' S := by
  show pt '' (interior S) = pt '' S
  rw [h.op.interior_eq]

theorem CapRegion.closure_pt : closure (pt '' S) = pt '' closure S :=
  Subset.antisymm (closure_minimal (image_mono subset_closure)
    (h.cpt.image OnePoint.continuous_coe).isClosed)
    (image_closure_subset_closure_image OnePoint.continuous_coe)

theorem capW_valid : (capW l r γ S).valid := by
  have htr : (capW l r γ S).edge.trace = pt '' (γ '' I) := edge_trace h.arc.cont
  have ho : IsOpen (pt '' S) := N6_3Nest.isOpen_pt_image h.op
  refine ⟨h.l0, h.r0, h.arc.psc, h.arc.start, h.arc.finish, ?_, ?_, ?_⟩
  · rw [h.onS, htr]
    obtain ⟨z₀, hz₀⟩ := h.conn.nonempty
    have hSA : pt '' S ⊆ half \ pt '' (γ '' I) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨z, h.up hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, he⟩
      rw [OnePoint.coe_injective he] at hw
      exact Set.disjoint_left.1 h.off hz hw
    have hx0A := hSA ⟨z₀, hz₀, rfl⟩
    have hSc : IsPreconnected (pt '' S) :=
      h.conn.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    refine ⟨pt z₀, hx0A, Subset.antisymm
      (hSc.subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ hSA) ?_⟩
    have hTo : IsOpen (closure (pt '' S))ᶜ := isClosed_closure.isOpen_compl
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union ho hTo
      (disjoint_compl_right.mono_left subset_closure)
      ((connectedComponentIn_subset _ _).trans ?_)
      ⟨pt z₀, mem_connectedComponentIn hx0A, ⟨z₀, hz₀, rfl⟩⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzt⟩
    by_cases hc : pt z ∈ closure (pt '' S)
    · rw [h.closure_pt] at hc
      obtain ⟨w, hw, he⟩ := hc
      rw [OnePoint.coe_injective he] at hw
      rw [h.bd] at hw
      rcases hw with (hw | hw) | ⟨x, -, hx⟩
      · exact Or.inl ⟨z, hw, rfl⟩
      · exact absurd ⟨z, hw, rfl⟩ hzt
      · have : 0 < z.im := hz
        rw [← hx] at this; simp at this
    · exact Or.inr hc
  · rw [h.onS, htr, frontier, h.closure_pt, ho.interior_eq, h.bd]
    ext x
    constructor
    · rintro ⟨⟨z, (hz | hz) | ⟨y, hy, rfl⟩, rfl⟩, hn⟩
      · exact absurd ⟨z, hz, rfl⟩ hn
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨⟨z, Or.inl (Or.inr hz), rfl⟩, ?_⟩
        rintro ⟨w, hw, he⟩
        rw [OnePoint.coe_injective he] at hw
        exact Set.disjoint_left.1 h.off hw hz
      · refine ⟨⟨(y : ℂ), Or.inr ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
        rintro ⟨w, hw, he⟩
        rw [OnePoint.coe_injective he] at hw
        have : 0 < ((y : ℝ) : ℂ).im := h.up hw
        simp at this
  · rw [h.onS, h.closure_pt]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz

theorem capW_within {l' r' : ℝ} {γ' : ℝ → ℂ} {S' : Set ℂ} (h' : CapRegion l' r' γ' S')
    (hl : l' < l) (hr : r < r') (hs : closure S ⊆ S' ∪ Complex.ofReal '' Ioo l' r') :
    (capW l r γ S).within (capW l' r' γ' S') := by
  refine ⟨hl, hr, ?_, ?_⟩
  · rw [h.onS, h'.onS]
    refine image_mono fun z hz => ?_
    rcases hs (subset_closure hz) with h1 | ⟨x, -, hx⟩
    · exact h1
    · have : 0 < z.im := h.up hz
      rw [← hx] at this; simp at this
  · rw [h.onS, h.closure_pt, show (capW l' r' γ' S').edge.trace = _ from edge_trace h'.arc.cont,
      Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    rw [OnePoint.coe_injective he] at hw
    rcases hs hz with h1 | ⟨x, hx, hxz⟩
    · exact Set.disjoint_left.1 h'.off h1 hw
    · obtain ⟨t, ht, htz⟩ := hw
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0, h'.arc.zero, ← hxz] at htz
        exact hx.1.ne (Complex.ofReal_injective htz)
      · rcases eq_or_lt_of_le ht.2 with h1 | h1
        · rw [h1, h'.arc.one, ← hxz] at htz
          exact hx.2.ne' (Complex.ofReal_injective htz)
        · have := h'.arc.up t ⟨h0, h1⟩
          rw [htz, ← hxz] at this; simp at this

end Region

/-! ### Images of caps under charts that are flat at the base -/

/-- A chart on the closed cap: holomorphic and injective inside `H`, flat across the base. -/
structure CapChart (g : ℂ → ℂ) (δ : ℝ) (k : ℂ → ℂ) : Prop where
  pos : 0 < δ
  diff : DifferentiableOn ℂ g H
  inj : InjOn g H
  maps : MapsTo g H H
  flat : FlatAt k 0 δ
  zero : k 0 = 0
  eq : EqOn g k (H ∩ Metric.ball 0 δ)

open scoped Classical in
/-- The chart with its real boundary values. -/
def hat (g k : ℂ → ℂ) (z : ℂ) : ℂ := if 0 < z.im then g z else k z

theorem hat_up {g k : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im) : hat g k z = g z := ite_eq_left hz

section Chart

variable {g k : ℂ → ℂ} {δ : ℝ} (h : CapChart g δ k)
include h

theorem CapChart.hat_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) δ) : hat g k z = k z := by
  unfold hat
  split_ifs with h1
  · exact h.eq ⟨h1, hz⟩
  · rfl

/-- The domain on which the extended chart is analytic. -/
theorem CapChart.nhds {z : ℂ} (hz : 0 < z.im ∨ z ∈ Metric.ball (0 : ℂ) δ) :
    ∃ G : ℂ → ℂ, DifferentiableAt ℂ G z ∧ AnalyticAt ℂ G z ∧ hat g k =ᶠ[𝓝 z] G := by
  rcases hz with h1 | h1
  · have h2 : H ∈ 𝓝 z := isOpen_H.mem_nhds h1
    exact ⟨g, h.diff.differentiableAt h2, h.diff.analyticAt h2,
      eventuallyEq_of_mem h2 fun w hw => hat_up hw⟩
  · have h2 : Metric.ball (0 : ℂ) δ ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds h1
    have hd : DifferentiableOn ℂ k (Metric.ball 0 δ) := by simpa using h.flat.diff
    exact ⟨k, hd.differentiableAt h2, hd.analyticAt h2,
      eventuallyEq_of_mem h2 fun w hw => h.hat_ball hw⟩

theorem CapChart.analyticAt {z : ℂ} (hz : 0 < z.im ∨ z ∈ Metric.ball (0 : ℂ) δ) :
    AnalyticAt ℂ (hat g k) z := by
  obtain ⟨G, -, h1, h2⟩ := h.nhds hz
  exact h1.congr h2.symm

theorem CapChart.hat_injOn {T : Set ℂ} (hT : ∀ z ∈ T, 0 < z.im ∨ (z.im = 0 ∧ z ∈ Metric.ball (0 : ℂ) δ)) :
    InjOn (hat g k) T := by
  have hball : Metric.ball ((0 : ℝ) : ℂ) δ = Metric.ball (0 : ℂ) δ := by rw [Complex.ofReal_zero]
  intro z hz w hw he
  rcases hT z hz with h1 | ⟨h1, h1'⟩ <;> rcases hT w hw with h2 | ⟨h2, h2'⟩
  · rw [hat_up h1, hat_up h2] at he; exact h.inj h1 h2 he
  · have h3 : 0 < (hat g k z).im := by rw [hat_up h1]; exact h.maps h1
    rw [he, h.hat_ball h2', h.flat.real w (hball ▸ h2') h2] at h3
    exact absurd h3 (lt_irrefl _)
  · have h3 : 0 < (hat g k w).im := by rw [hat_up h2]; exact h.maps h2
    rw [← he, h.hat_ball h1', h.flat.real z (hball ▸ h1') h1] at h3
    exact absurd h3 (lt_irrefl _)
  · rw [h.hat_ball h1', h.hat_ball h2'] at he
    exact h.flat.inj (hball ▸ h1') (hball ▸ h2') he

end Chart

end IGBlueprint.Lib.N27_1Fin
