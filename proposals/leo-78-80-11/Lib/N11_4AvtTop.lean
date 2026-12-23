import IGBlueprint.Lib.N11_4ArvCov
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N77_4Narrow

/-!
# Node 11.4, the arrival: the topology of the cut (`TopStep`, without the joining set)

The cut is the outside of the half disc with the slit. It is connected and locally connected, and stays connected without a
point of the line, without a corner, and without the tip. Its complement is connected: Janiszewski's theorem, since the slit
meets the outside of the half disc in one point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Avt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv

local notation "I" => unitInterval

variable {J : Junction} {k : Key}

theorem far_isClosed (J : Junction) : IsClosed (far J) := N11_4FrD.far_closed J.e _

theorem pole_far (J : Junction) : J.e.turn pole ∈ far J := goal_out J.e _

theorem slit_closed (c : Curve) : IsClosed c.trace := (N37_3.isCompact_trace c).isClosed

theorem slit_conn (c : Curve) : IsPreconnected c.trace :=
  isPreconnected_Icc.image _ (N11_3Fin.run_cont c)

/-- The slit meets the outside of the half disc at its end only. -/
theorem slit_meets (hk : SlitKey J k) : (halfᶜ ∪ far J) ∩ k.2.trace = {k.2.finish} := by
  ext p
  constructor
  · rintro ⟨h1, t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h | rfl
    · rcases h1 with h1 | h1
      · exact absurd (hk.half (mem_image_of_mem _ ht)) h1
      · exact absurd (hk.before t ⟨ht.1, h⟩) h1
    · rfl
  · rintro rfl
    exact ⟨Or.inr hk.finish, finish_mem _⟩

theorem acut_conn (hk : SlitKey J k) : IsConnected (acut J k) := by
  have h1 : IsConnected (halfᶜ ∪ far J) :=
    N15_3Acc.isConnected_compl_half.union ⟨_, turn_pole_notMem J.e, pole_far J⟩ (N11_4FrD.far_conn J.e _)
  exact h1.union ⟨_, Or.inr hk.finish, finish_mem _⟩ ⟨⟨_, finish_mem _⟩, slit_conn _⟩

theorem acut_loc (J : Junction) (k : Key) : SphereRiemann.LocConn (acut J k) := by
  have h1 : SphereRiemann.LocConn (halfᶜ ∪ far J) := HydroTrack.locConn_union N15_3Acc.isClosed_compl_half (far_isClosed J)
    N15_3Acc.locConn_compl_half (N11_4FrD.far_loc J.e _)
  exact HydroTrack.locConn_union (N15_3Acc.isClosed_compl_half.union (far_isClosed J)) (slit_closed _) h1
    (N77_4Narrow.locConn_image (N11_3Fin.run_cont k.2))

/-- Without a point which is off the open lower half plane: it is enough that each of the two parts reaches the line. -/
theorem punct {p : Sph} (hp : p ∈ closure half) {T : Set Sph} (hT : Reach p T) :
    IsPreconnected ((halfᶜ ∪ T) \ {p}) := by
  have hlow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨z, hz, rfl⟩
    exact absurd (N9_3.im_nonneg_of_mem_closure_half hp) (not_le.2 hz)
  have h := punctured_preconnected hlow (fun _ : Unit => T) fun _ => hT
  rwa [iUnion_const] at h

theorem acut_eq (J : Junction) (k : Key) : acut J k = halfᶜ ∪ (far J ∪ k.2.trace) := union_assoc _ _ _

theorem acut_line (hk : SlitKey J k) {p : Sph} (hp : p ∈ closure half) (hph : p ∉ half) (hpf : p ∉ far J) :
    IsPreconnected (acut J k \ {p}) := by
  rw [acut_eq]
  refine punct hp fun y hy _ => ⟨far J ∪ k.2.trace, ?_, ?_, hy, _, Or.inl (pole_far J), turn_pole_notMem J.e⟩
  · rintro z hz
    refine ⟨hz, ?_⟩
    rintro rfl
    exact hz.elim hpf fun h => hph (hk.half h)
  · exact (N11_4FrD.far_conn J.e _).isPreconnected.union _ hk.finish (finish_mem _) (slit_conn _)

theorem turn_inj (e : End) : Function.Injective e.turn := (turnHomeo e).injective

/-- The closed disc around the far end without a point of its circle is connected. -/
theorem far_punct (J : Junction) (t : Side) : IsPreconnected (far J \ {corner J t}) := by
  set v : ℝ := (departSide J.e t).sign * Real.exp (20 * J.L) with hv
  have hav : |v| = Real.exp (20 * J.L) := by
    rw [hv, abs_mul, abs_of_pos (Real.exp_pos _)]
    cases departSide J.e t <;> simp [Side.sign]
  have hv0 : (v : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, ← abs_pos, hav]; exact Real.exp_pos _
  set g : ℂ → Sph := fun z => J.e.turn (exchange (pt z)) with hg
  have hgc : Continuous g := (turnHomeo J.e).continuous.comp
    (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe)
  set z₀ : ℂ := -(v : ℂ)⁻¹ with hz₀
  have hz00 : z₀ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hv0)
  have hgz : g z₀ = corner J t := by
    show J.e.turn (exchange (pt z₀)) = J.e.turn (realPt v)
    rw [exchange_pt hz00, hz₀, inv_neg, inv_inv, neg_neg]
    rfl
  have hn : ‖z₀‖ = Real.exp (-(20 * J.L)) := by
    rw [hz₀, norm_neg, norm_inv, norm_real, Real.norm_eq_abs, hav, Real.exp_neg]
  have ex_inj : ∀ z w : ℂ, exchange (pt z) = exchange (pt w) → z = w := by
    have ex0 : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      rw [show invert (pt 0) = pole from ite_eq_left rfl]
      rfl
    intro z w h
    by_cases hz : z = 0 <;> by_cases hw : w = 0
    · rw [hz, hw]
    · rw [hz, ex0, exchange_pt hw] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [hw, ex0, exchange_pt hz] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · rw [exchange_pt hz, exchange_pt hw] at h
      exact inv_injective (neg_injective (OnePoint.coe_injective h))
  have e1 : far J \ {corner J t} = g '' (closedBall 0 (Real.exp (-(20 * J.L))) \ {z₀}) := by
    have : Function.Injective g := fun z w h => ex_inj z w (turn_inj J.e h)
    rw [image_sdiff this, image_singleton, hgz]
    exact congrArg (· \ {corner J t}) (N11_4Rba.far_map J.e _)
  rw [e1]
  refine IsPreconnected.image ?_ _ hgc.continuousOn
  refine (convex_ball (0 : ℂ) (Real.exp (-(20 * J.L)))).isPreconnected.subset_closure ?_ ?_
  · intro z hz
    refine ⟨ball_subset_closedBall hz, ?_⟩
    rintro rfl
    rw [mem_ball_zero_iff, hn] at hz
    exact lt_irrefl _ hz
  · rw [closure_ball _ (Real.exp_pos _).ne']
    exact sdiff_subset

theorem corner_line (J : Junction) (t : Side) : corner J t ∈ closure half ∧ corner J t ∉ half := by
  have h : realPt ((departSide J.e t).sign * Real.exp (20 * J.L)) ∉ half := by
    rintro ⟨w, hw, e⟩
    have : w.im = 0 := by rw [OnePoint.coe_injective e, ofReal_im]
    exact absurd (show 0 < w.im from hw) (by rw [this]; exact lt_irrefl _)
  refine ⟨?_, fun k => h ((turn_mem_half J.e _).1 k)⟩
  have h1 : (turnHomeo J.e) '' closure half = closure half := by
    rw [(turnHomeo J.e).image_closure]
    congr 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact (turn_mem_half J.e q).2 hq
    · intro hp
      exact ⟨J.e.turn p, (turn_mem_half J.e p).2 hp, (turnHomeo J.e).symm_apply_apply p⟩
  rw [← h1]
  exact mem_image_of_mem _ (N2_9.realPt_mem_closure_half _)

theorem acut_corner (hk : SlitKey J k) (t : Side) : IsPreconnected (acut J k \ {corner J t}) := by
  rw [acut_eq]
  obtain ⟨h1, h2⟩ := corner_line J t
  have hS : ∀ p ∈ k.2.trace, p ≠ corner J t := fun p hp e => h2 (e ▸ hk.half hp)
  have hpole : J.e.turn pole ≠ corner J t := fun e => OnePoint.coe_ne_infty _ (turn_inj J.e e).symm
  refine punct h1 fun y hy hne => ⟨(far J \ {corner J t}) ∪ k.2.trace, ?_, ?_, ?_, _,
    Or.inl ⟨pole_far J, hpole⟩, turn_pole_notMem J.e⟩
  · rintro z (hz | hz)
    · exact ⟨Or.inl hz.1, hz.2⟩
    · exact ⟨Or.inr hz, hS z hz⟩
  · exact (far_punct J t).union _ ⟨hk.finish, hS _ (finish_mem _)⟩ (finish_mem _) (slit_conn _)
  · exact hy.imp (fun h => ⟨h, hne⟩) id

theorem acut_tip (hk : SlitKey J k) : IsPreconnected (acut J k \ {k.2.start}) := by
  have h0 : k.2.start ∈ half := hk.half (start_mem _)
  have h1 : k.2.start ∉ far J := fun h => h (hk.before 0 ⟨le_rfl, one_pos⟩)
  have hrun := N11_3Fin.run_cont k.2
  have e : k.2.trace \ {k.2.start} = k.2.run '' Ioc 0 1 := by
    ext p
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h' => h (by rw [← h']; rfl), ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩, fun h => ht.1.ne' (hk.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ h)⟩
  rw [acut_eq]
  refine punct (subset_closure h0) fun y hy hne => ⟨far J ∪ k.2.run '' Ioc 0 1, ?_, ?_, ?_, _,
    Or.inl (pole_far J), turn_pole_notMem J.e⟩
  · rw [← e]
    rintro z (hz | hz)
    · exact ⟨Or.inl hz, fun h => h1 (mem_singleton_iff.1 h ▸ hz)⟩
    · exact ⟨Or.inr hz.1, hz.2⟩
  · exact (N11_4FrD.far_conn J.e _).isPreconnected.union _ hk.finish (mem_image_of_mem _ ⟨one_pos, le_rfl⟩)
      (isPreconnected_Ioc.image _ (hrun.mono Ioc_subset_Icc_self))
  · rw [← e]
    exact hy.imp id fun h => ⟨h, hne⟩

/-- The half disc is connected. -/
theorem half_disc (e : End) (D : ℝ) : IsPreconnected (half ∩ e.near (-D)) := by
  have e1 : half ∩ e.near (-D) = (turnHomeo e) '' (pt '' ({z : ℂ | 0 < z.im} ∩ ball 0 (Real.exp (- -D)))) := by
    rw [near_eq_preimage]
    ext p
    constructor
    · rintro ⟨h1, z, hz, h2⟩
      refine ⟨pt z, mem_image_of_mem _ ⟨?_, hz⟩, by rw [h2]; exact (turnHomeo e).symm_apply_apply p⟩
      exact (N11_4FrD.half_eq z).1 (h2 ▸ (turn_mem_half e p).2 h1)
    · rintro ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
      exact ⟨(turn_mem_half e _).2 ⟨z, h1, rfl⟩, z, h2, ((turnHomeo e).symm_apply_apply (pt z)).symm⟩
  rw [e1]
  exact ((((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected).image _
    OnePoint.continuous_coe.continuousOn).image _ (turnHomeo e).continuous.continuousOn

/-- A simple arc in the half plane does not separate the sphere. -/
theorem slit_compl {c : Curve} (hs : c.Simple) (hh : c.trace ⊆ half) : IsConnected c.traceᶜ := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, pt z = c.run t := fun t ht => by
    obtain ⟨z, -, e⟩ := hh (mem_image_of_mem _ ht)
    exact ⟨z, e⟩
  choose! w hw using h
  have h1 : ContinuousOn w (Icc 0 1) :=
    OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ((N11_3Fin.run_cont c).congr hw)
  have h2 : InjOn w (Icc 0 1) := fun s hs' t ht e => hs hs' ht (by rw [← hw s hs', ← hw t ht, e])
  have h3 : IsConnected (pt '' (w '' Icc 0 1))ᶜ := N30_1ArcSphereChart.isConnected_sphere_compl_arc h1 h2
  have e : pt '' (w '' Icc 0 1) = c.trace := by
    rw [image_image]
    exact image_congr hw
  rwa [e] at h3

/-- **The complement of the cut is connected.** -/
theorem acut_compl (hk : SlitKey J k) : IsPreconnected (acut J k)ᶜ := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hA : IsClosed (halfᶜ ∪ far J) := N15_3Acc.isClosed_compl_half.union (far_isClosed J)
  have hP : ∀ p ∈ (acut J k)ᶜ, p ∈ half ∩ J.e.near (-(20 * J.L)) ∧ p ∈ k.2.traceᶜ := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := mem_dom.1 hp
    exact ⟨⟨h1, not_not.1 h2⟩, h3⟩
  obtain ⟨E, e1, e2, e3, e4⟩ := N11_4Rba.jan_join hA (slit_closed k.2)
    (by rw [slit_meets hk]; exact isPreconnected_singleton) (half_disc J.e (20 * J.L))
    (slit_compl hk.simple hk.half).isPreconnected
    (disjoint_left.2 fun p hp h => h.elim (fun h => h hp.1) fun h => h hp.2) disjoint_compl_left
    (hP a ha).1 (hP b hb).1 (hP a ha).2 (hP b hb).2
  exact ⟨E, fun p hp h => disjoint_left.1 e4 hp h, e2, e3, e1⟩

end Lib.N11_4Avt
end IGBlueprint
