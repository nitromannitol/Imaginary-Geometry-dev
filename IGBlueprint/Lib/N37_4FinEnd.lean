import IGBlueprint.Lib.N37_4FinDom
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.N29_7FinCov

/-!
# Node 37.4: the last face

`Out U a`: the points of the domain which are never swallowed. `Rays.tail`: if there is such a point, then the late part of the ray is simple
and stays away from the past and from a given compact set. The winding number of a later loop is not zero around the seed and is zero around
the point. `Rays.comp_out`: the set `Out U a` is one component of the domain off the ray, by Janiszewski's theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T s : ℝ} {z : ℂ} {U : Window} {a : Ray}

/-! ### The exterior in the plane -/

theorem ext_sub (e : PlaneRay) (s : ℝ) : e.exterior s ⊆ (e.trace s)ᶜ := fun _ hz hzt =>
  connectedComponentIn_subset _ _ (show pt _ ∈ e.domain s from hz) (mem_image_of_mem _ hzt)

theorem ext_absorb {S : Set ℂ} (hS : IsPreconnected S) (hd : Disjoint S (e.trace s)) (hm : (S ∩ e.exterior s).Nonempty) :
    S ⊆ e.exterior s := by
  obtain ⟨w, hw, hwe⟩ := hm
  have h1 : IsPreconnected (pt '' S) := hS.image _ OnePoint.continuous_coe.continuousOn
  have h2 : pt '' S ⊆ (pt '' e.trace s)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
    exact disjoint_left.1 hd hy (OnePoint.coe_injective he ▸ hy')
  have h3 := h1.subset_connectedComponentIn (mem_image_of_mem _ hw) h2
  have h4 : connectedComponentIn (pt '' e.trace s)ᶜ (pt w) = e.domain s := (connectedComponentIn_eq hwe).symm
  intro y hy
  show pt y ∈ e.domain s
  rw [← h4]; exact h3 (mem_image_of_mem _ hy)

theorem ext_conn (h : Ln e) (s : ℝ) : IsPreconnected (e.exterior s) := by
  have hg := h.fine.gen
  have h1 : e.exterior s = (fun y => cexp (Psi e s y)) '' H := by
    ext w
    constructor
    · intro hw
      have h0 : w ≠ 0 := fun h0 => ext_sub e s hw (h0 ▸ Or.inl rfl)
      obtain ⟨y, hy, he⟩ := Psi_surj hg s (w := Complex.log w) (by rw [Complex.exp_log h0]; exact hw)
      exact ⟨y, hy, by show cexp (Psi e s y) = w; rw [he, Complex.exp_log h0]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, -, hw⟩ := vis_val hg (vis_of_pos hg s hy)
      show pt (cexp (Psi e s y)) ∈ e.domain s
      rw [exp_Psi hg (vis_of_pos hg s hy) hw, ← hw]
      exact (ext_inv hg s).1.2.2.1.mapsTo (mem_image_of_mem _ (exp_mem_D hy))
  rw [h1]
  exact convex_H.isPreconnected.image _ (Complex.continuous_exp.comp_continuousOn (Psi_diff hg s).continuousOn)

theorem ext_unbdd (h : Ln e) (s : ℝ) : ¬ Bornology.IsBounded (e.exterior s) := by
  intro hb
  have hO : IsOpen (e.domain s) := ((isClosed_pt_trace h.fine.gen s).isOpen_compl).connectedComponentIn
  have hp : pole ∈ e.domain s := mem_connectedComponentIn fun ⟨w, _, he⟩ => OnePoint.coe_ne_infty w he
  have h1 : ∀ᶠ w in cocompact ℂ, pt w ∈ e.domain s := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty.eventually (hO.mem_nhds hp)
  have h2 : ∀ᶠ w in cocompact ℂ, w ∉ closure (e.exterior s) := hb.isCompact_closure.compl_mem_cocompact
  obtain ⟨w, hw1, hw2⟩ := (h1.and h2).exists
  exact hw2 (subset_closure hw1)

/-! ### Never swallowed points -/

/-- The points of the domain which are never swallowed. -/
def Out (U : Window) (a : Ray) : Set ℂ := {z ∈ points U | ∀ s, Ray.live U a s → z ∈ (Ray.atClock U a s).exterior s}

namespace Rays
variable (r : Rays U a)
include r

theorem clock_ext (m : Mate U a T e) (hs : s ≤ T) : (Ray.atClock U a s).exterior s = e.exterior s := by
  have hsA := N28_2Fin.low_alive m.live hs
  have h1 : (Ray.atClock U a s).trace s = e.trace s := by
    have h2 : (Ray.atClock U a s).η '' Iic s = e.η '' Iic s := by
      refine image_congr fun u hu => ?_
      have hu : u ≤ s := hu
      rw [← m.eta r.fine (hu.trans hs)]
      set n := sInf {n | s ≤ Ray.endTime U a n}
      have hn : s ≤ Ray.endTime U a n := Nat.sInf_mem hsA
      show (a n).η (min s u) = _
      rw [min_eq_right hu, (r.fine.walks.read (hu.trans hn)).2]
    show insert 0 _ = insert 0 _
    rw [h2]
  show pt ⁻¹' unboundedComp _ = pt ⁻¹' unboundedComp _
  rw [h1]

theorem out_iff (m : Mate U a T e) (hz : z ∈ Out U a) (hs : s ≤ T) : z ∈ e.exterior s := by
  rw [← r.clock_ext m hs]; exact hz.2 s (N28_2Fin.low_alive m.live hs)

theorem out_off (hz : z ∈ Out U a) : z ∉ Ray.rangeAt U 0 a := by
  have hA := N25_6Fin.endTime_alive (V := U) (γ := a) 0
  intro h
  rcases r.range_iff.1 h with rfl | ⟨t, ht, rfl⟩
  · obtain ⟨e, m⟩ := r.mate _ hA
    exact ext_sub e _ (r.out_iff m hz le_rfl) (Or.inl rfl)
  · obtain ⟨e, m⟩ := r.mate _ ht
    refine ext_sub e _ (r.out_iff m hz le_rfl) ?_
    rw [m.eta r.fine le_rfl]; exact mem_trace_of le_rfl

/-- A compact connected set in the domain with two given points. -/
theorem join {x y : ℂ} (hx : x ∈ points U) (hy : y ∈ points U) :
    ∃ K ⊆ points U, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ y ∈ K := by
  have hc : IsPathConnected (points U) := (U.isOpen.isConnected_iff_isPathConnected).1 ⟨⟨x, hx⟩, r.conn⟩
  obtain ⟨c, hc⟩ := hc.joinedIn x hx y hy
  exact ⟨range c, range_subset_iff.2 hc, isCompact_range c.continuous, isPreconnected_range c.continuous, ⟨0, c.source⟩, ⟨1, c.target⟩⟩

theorem later {T : ℝ} (hT : T ∈ Alive U a) : ∃ T' ∈ Alive U a, T < T' := by
  obtain ⟨n, hn⟩ := r.fine.walks.level hT
  exact ⟨_, N25_6Fin.endTime_alive n, hn⟩

/-- **The late part of the ray is simple**, if one point is never swallowed. -/
theorem tail (hz : z ∈ Out U a) {K₀ : Set ℂ} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ points U) : ∃ T₁ ∈ Alive U a,
    (∀ t ∈ Alive U a, T₁ ≤ t → posAt U a t ∉ K₀) ∧ ∀ t ∈ Alive U a, T₁ < t → ∀ u < t, posAt U a u ≠ posAt U a t := by
  obtain ⟨K, hKU, hKc, hKp, h0K, hzK⟩ := r.join r.zero hz.1
  obtain ⟨T₀, hT₀, h1⟩ := r.esc K hKU hKc
  obtain ⟨e₀, m₀⟩ := r.mate T₀ hT₀
  obtain ⟨T₂, hT₂, h2⟩ := r.esc (K₀ ∪ e₀.trace T₀) (union_subset hK₀U (r.trace_sub m₀)) (hK₀.union m₀.trace_compact)
  have hm : max T₀ T₂ ∈ Alive U a := by rcases max_choice T₀ T₂ with h | h <;> rw [h] <;> assumption
  obtain ⟨T₁, hT₁, h3⟩ := r.later hm
  have h4 := (le_max_left T₀ T₂).trans_lt h3
  have h5 := (le_max_right T₀ T₂).trans_lt h3
  refine ⟨T₁, hT₁, fun t ht htT hc => h2 t ht (h5.trans_le htT) (Or.inl hc), fun t ht htT u hut he => ?_⟩
  rcases le_or_gt u T₀ with hu | hu
  · refine h2 t ht (h5.trans htT) (Or.inr ?_)
    rw [← he, m₀.eta r.fine hu]; exact mem_trace_of hu
  obtain ⟨e, m⟩ := r.mate t ht
  have hfl := m.ln.fine
  have hηc : Continuous e.η := by
    have : e.η = fun t => cexp (e.tipLog t) := funext fun t => (hfl.exp t).symm
    rw [this]; exact Complex.continuous_exp.comp hfl.cont
  have heq : e.η u = e.η t := by rw [← m.eta r.fine hut.le, ← m.eta r.fine le_rfl]; exact he
  have hoff : ∀ v ∈ Icc u t, e.η v ∉ K := fun v hv => by
    rw [← m.eta r.fine hv.2]
    exact h1 v (N28_2Fin.low_alive ht hv.2) (hu.trans_le hv.1)
  have hcst : ∀ v ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => e.η u) v ∉ K := fun _ _ => hoff u (left_mem_Icc.2 hut.le)
  have k0 : turn (fun _ : ℝ => e.η u) 0 1 z = 0 := by
    have : LiftOn (fun _ : ℝ => e.η u) 0 1 z fun _ => Complex.log (e.η u - z) :=
      ⟨continuousOn_const, fun _ _ => Complex.exp_log (sub_ne_zero.2 fun h => hoff u (left_mem_Icc.2 hut.le) (h ▸ hzK))⟩
    rw [this.turn_eq zero_le_one, sub_self]
  have k1 : turn (fun _ : ℝ => e.η u) 0 1 0 = 0 := by
    have : LiftOn (fun _ : ℝ => e.η u) 0 1 0 fun _ => Complex.log (e.η u - 0) :=
      ⟨continuousOn_const, fun _ _ => Complex.exp_log (by rw [sub_zero]; exact hfl.ne u)⟩
    rw [this.turn_eq zero_le_one, sub_self]
  have k2 : turn e.η u t 0 = e.tipLog t - e.tipLog u := by
    have : LiftOn e.η u t 0 e.tipLog := ⟨hfl.cont.continuousOn, fun v _ => by rw [hfl.exp, sub_zero]⟩
    exact this.turn_eq hut.le
  have hzx := r.out_iff m hz le_rfl
  have k3 : turn e.η u t z = turn (fun _ : ℝ => e.η u) 0 1 z :=
    turn_eq_of_unbounded hut.le zero_le_one hηc.continuousOn continuousOn_const rfl heq.symm (ext_conn m.ln t)
      (fun v hv h => ext_sub e t h (mem_trace_of hv.2)) (fun _ _ h => ext_sub e t h (mem_trace_of hut.le)) (ext_unbdd m.ln t) hzx
  have k4 := turn_sub_const hut.le zero_le_one hηc.continuousOn continuousOn_const rfl heq.symm hKp hoff hcst hzK h0K
  rw [k3, k0, k1, k2, sub_zero, sub_zero] at k4
  exact hut.ne (hfl.line.inj (sub_eq_zero.1 k4.symm)).symm

/-! ### The component -/

theorem closed_tail (T : ℝ) : IsClosed ((points U)ᶜ ∪ posAt U a '' {t | t ∈ Alive U a ∧ T ≤ t}) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  rw [compl_union, compl_compl] at hy
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hy.1)
  obtain ⟨T₂, hT₂, h2⟩ := r.esc _ hball (isCompact_closedBall y ε)
  have hK : IsCompact (posAt U a '' Icc T T₂) := isCompact_Icc.image_of_continuousOn fun t ht =>
    (r.fine.walks.continuousAt_pos (N28_2Fin.low_alive hT₂ ht.2)).continuousWithinAt
  have hyK : y ∉ posAt U a '' Icc T T₂ := by
    rintro ⟨t, ht, he⟩; exact hy.2 ⟨t, ⟨N28_2Fin.low_alive hT₂ ht.2, ht.1⟩, he⟩
  filter_upwards [closedBall_mem_nhds y hε, hK.isClosed.isOpen_compl.mem_nhds hyK] with w hw1 hw2
  rw [compl_union, compl_compl]
  refine ⟨hball hw1, ?_⟩
  rintro ⟨t, ⟨ht, hTt⟩, rfl⟩
  exact hw2 ⟨t, ⟨hTt, not_lt.1 fun h => h2 t ht h hw1⟩, rfl⟩

theorem closed_range : IsClosed ((points U)ᶜ ∪ Ray.rangeAt U 0 a) := by
  have hA := N25_6Fin.endTime_alive (V := U) (γ := a) 0
  obtain ⟨e, m⟩ := r.mate _ hA
  have h1 : (points U)ᶜ ∪ Ray.rangeAt U 0 a =
      ((points U)ᶜ ∪ posAt U a '' {t | t ∈ Alive U a ∧ Ray.endTime U a 0 ≤ t}) ∪ e.trace (Ray.endTime U a 0) := by
    ext w
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · rcases r.range_iff.1 h with rfl | ⟨t, ht, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · rcases le_total t (Ray.endTime U a 0) with h | h
          · rw [m.eta r.fine h]; exact Or.inr (mem_trace_of h)
          · exact Or.inl (Or.inr ⟨t, ⟨ht, h⟩, rfl⟩)
    · rintro ((h | ⟨t, ⟨ht, -⟩, rfl⟩) | h)
      · exact Or.inl h
      · exact Or.inr (r.range_iff.2 (Or.inr ⟨t, ht, rfl⟩))
      · exact Or.inr (r.trace_range m h)
  rw [h1]
  exact (r.closed_tail _).union m.trace_compact.isClosed

theorem open_off : IsOpen (points U \ Ray.rangeAt U 0 a) := by
  have h1 := r.closed_range.isOpen_compl
  rwa [compl_union, compl_compl] at h1

/-- **The never swallowed points form one component.** -/
theorem comp_out (hz : z ∈ Out U a) : connectedComponentIn (points U \ Ray.rangeAt U 0 a) z = Out U a := by
  have hzA : z ∈ points U \ Ray.rangeAt U 0 a := ⟨hz.1, r.out_off hz⟩
  refine Subset.antisymm (fun w hw => ?_) fun w hw => ?_
  · refine ⟨(connectedComponentIn_subset _ _ hw).1, fun s hs => ?_⟩
    obtain ⟨e, m⟩ := r.mate s hs
    rw [r.clock_ext m le_rfl]
    refine ext_absorb isPreconnected_connectedComponentIn (disjoint_left.2 fun y hy hyt => ?_)
      ⟨z, mem_connectedComponentIn hzA, r.out_iff m hz le_rfl⟩ hw
    exact (connectedComponentIn_subset _ _ hy).2 (r.trace_range m hyt)
  · obtain ⟨K, hKU, hKc, hKp, hzK, hwK⟩ := r.join hz.1 hw.1
    obtain ⟨T₁, hT₁, h1, h2⟩ := r.tail hz hKc hKU
    obtain ⟨e, m⟩ := r.mate T₁ hT₁
    set Z := posAt U a '' {t | t ∈ Alive U a ∧ T₁ ≤ t} with hZ
    have hXZ : e.trace T₁ ∩ Z = {posAt U a T₁} := by
      ext y
      constructor
      · rintro ⟨hy, t, ⟨ht, htT⟩, rfl⟩
        rcases htT.eq_or_lt with rfl | htT
        · rfl
        · rw [m.trace r.fine] at hy
          rcases hy with hy | ⟨u, hu, hy⟩
          · exact absurd hy (r.fine.ne_zero ht)
          · exact absurd hy (h2 t ht htT u (lt_of_le_of_lt hu htT))
      · rintro rfl
        exact ⟨by rw [m.eta r.fine le_rfl]; exact mem_trace_of le_rfl, T₁, ⟨hT₁, le_rfl⟩, rfl⟩
    have hKZ : K ⊆ points U \ Z := fun y hy => ⟨hKU hy, by
      rintro ⟨t, ⟨ht, htT⟩, rfl⟩; exact h1 t ht htT hy⟩
    have h3 := sep m.trace_compact (r.trace_sub m) (r.closed_tail T₁) (by rw [hXZ]; exact isPreconnected_singleton)
      ((ext_conn m.ln T₁).subset_connectedComponentIn (r.out_iff m hz le_rfl) (ext_sub e T₁) (r.out_iff m hw le_rfl))
      (hKp.subset_connectedComponentIn hzK hKZ hwK)
    refine connectedComponentIn_mono _ ?_ h3
    rintro y ⟨hy, hyn⟩
    refine ⟨hy, fun h => hyn ?_⟩
    rcases r.range_iff.1 h with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · rcases le_total t T₁ with h | h
      · rw [m.eta r.fine h]; exact Or.inl (mem_trace_of h)
      · exact Or.inr ⟨t, ⟨ht, h⟩, rfl⟩

end Rays
end IGBlueprint.Lib.N37_4Fin
