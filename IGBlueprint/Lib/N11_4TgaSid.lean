import IGBlueprint.Lib.N11_4SqoGat
import IGBlueprint.Lib.N11_4SqnFce
import IGBlueprint.Lib.N11_4AwcChd
import IGBlueprint.Lib.N11_4SqiCor

/-! # Node 11.4, `TrimGateStmt`: one side of a chord, near a point of the chord

The chord may run along the line and touch it. A point of the chord off its ends has one preimage only in a chart of a component beside it (`once`): the chord without that
point is connected with the lower half plane (`N11_4Sqo.unlinked_pole`). So two connected sets beside the chord which come to such a point, and which lie in one
component, meet near that point (`near_in`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)
open IGBlueprint.Lib.N77_3Fin
open IGBlueprint.Lib.SphereRiemann (locallyConnectedSpace_of_locConn)
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half holoAt_T mem_H_ne extended_comp isRegion_half')

/-- The chord with the lower half plane. -/
def wl (X : Curve) : Set Sph := halfᶜ ∪ X.trace

theorem wl_compl (X : Curve) : (wl X)ᶜ = half \ X.trace := by
  ext p; simp [wl]

theorem tr_cl (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem wl_closed (X : Curve) : IsClosed (wl X) := N15_3Acc.isClosed_compl_half.union (tr_cl X)

theorem wl_good {X : Curve} (h : halfChord X) : IsConnected (wl X) ∧ (wl X).Nontrivial ∧ SphereRiemann.LocConn (wl X) := by
  have h0 : pt 0 ∈ (halfᶜ : Set Sph) := N11_4Tfs.zero_off
  refine ⟨⟨⟨_, Or.inl h0⟩, N15_3Acc.isConnected_compl_half.isPreconnected.union (pt 0) h0 ⟨0, ⟨le_rfl, zero_le_one⟩, h.1⟩
    (isPreconnected_Icc.image _ (N11_3Fin.run_cont X))⟩, ⟨pt 0, Or.inl h0, pole, Or.inl N15_3Acc.pole_mem_compl_half, OnePoint.coe_ne_infty _⟩,
    HydroTrack.locConn_union N15_3Acc.isClosed_compl_half (tr_cl X) N15_3Acc.locConn_compl_half (N77_4Narrow.locConn_image (N11_3Fin.run_cont X))⟩

/-- The chord without an inner point, with the lower half plane. -/
theorem wl_cut {X : Curve} (h : halfChord X) (hs : X.Simple) {b : Sph} (hb : b ∈ X.trace) (h0 : b ≠ pt 0) (h1 : b ≠ pole) : IsPreconnected (wl X \ {b}) := by
  obtain ⟨τ, hτ, rfl⟩ := hb
  have hc := N11_3Fin.run_cont X
  have bcl : X.run τ ∈ closure half := h.2.2 ⟨τ, hτ, rfl⟩
  have t0 : 0 < τ := lt_of_le_of_ne hτ.1 fun e => h0 (by rw [← e]; exact h.1)
  have t1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e => h1 (by rw [e]; exact h.2.1)
  have c1 : IsPreconnected (halfᶜ \ {X.run τ}) := by
    have lc : IsPreconnected N11_4Awc.Low := ((convex_halfSpace_im_lt 0).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
    exact lc.subset_closure (fun p hp => ⟨N11_4Awc.low_sub hp, fun e => disjoint_left.1 N11_4Awc.low_off hp (by rw [mem_singleton_iff.1 e]; exact bcl)⟩)
      fun p hp => N11_4Awc.low_dense hp.1
  have c2 : IsPreconnected (X.run '' Ico 0 τ) := isPreconnected_Ico.image _ (hc.mono fun t ht => ⟨ht.1, ht.2.le.trans hτ.2⟩)
  have c3 : IsPreconnected (X.run '' Ioc τ 1) := isPreconnected_Ioc.image _ (hc.mono fun t ht => ⟨hτ.1.trans ht.1.le, ht.2⟩)
  have e : wl X \ {X.run τ} = halfᶜ \ {X.run τ} ∪ X.run '' Ico 0 τ ∪ X.run '' Ioc τ 1 := by
    ext p
    constructor
    · rintro ⟨hp | ⟨t, ht, rfl⟩, hn⟩
      · exact Or.inl (Or.inl ⟨hp, hn⟩)
      · rcases lt_trichotomy t τ with k | k | k
        · exact Or.inl (Or.inr ⟨t, ⟨ht.1, k⟩, rfl⟩)
        · exact absurd (by rw [k]; rfl) hn
        · exact Or.inr ⟨t, ⟨k, ht.2⟩, rfl⟩
    · rintro ((hp | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact ⟨Or.inl hp.1, hp.2⟩
      · have m : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hτ.2⟩
        exact ⟨Or.inr ⟨t, m, rfl⟩, fun e => ht.2.ne (hs m hτ e)⟩
      · have m : t ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans ht.1.le, ht.2⟩
        exact ⟨Or.inr ⟨t, m, rfl⟩, fun e => ht.1.ne' (hs m hτ e)⟩
  rw [e]
  have q0 : pt 0 ∈ halfᶜ \ {X.run τ} := ⟨N11_4Tfs.zero_off, fun e => h0 (mem_singleton_iff.1 e).symm⟩
  have q1 : pole ∈ halfᶜ \ {X.run τ} := ⟨N15_3Acc.pole_mem_compl_half, fun e => h1 (mem_singleton_iff.1 e).symm⟩
  have q2 : pt 0 ∈ X.run '' Ico 0 τ := ⟨0, ⟨le_rfl, t0⟩, h.1⟩
  have q3 : pole ∈ X.run '' Ioc τ 1 := ⟨1, ⟨t1, le_rfl⟩, h.2.1⟩
  exact (c1.union (pt 0) q0 q2 c2).union pole (Or.inl q1) q3 c3

/-- **A point of the chord has one preimage** in some chart of a component beside the chord. -/
theorem once {X : Curve} (h : halfChord X) (hs : X.Simple) {V : Region} (hV : IsComp (half \ X.trace) V) {b : Sph} (hb : b ∈ X.trace) (h0 : b ≠ pt 0) (h1 : b ≠ pole)
    (hcl : b ∈ closure V) : ∃ φ, Extended φ half V ∧ ∃ u ∈ closure half, φ u = b ∧ ∀ v ∈ closure half, φ v = b → v = u := by
  obtain ⟨g1, g2, g3⟩ := wl_good h
  have hV' : IsComp (wl X)ᶜ V := by rw [wl_compl]; exact hV
  have Voff : ∀ p ∈ V, p ∉ wl X := by
    obtain ⟨z, -, e⟩ := hV'
    intro p hp
    rw [e] at hp
    exact connectedComponentIn_subset _ _ hp
  have bV : b ∈ closure V \ V := ⟨hcl, fun k => Voff _ k (Or.inr hb)⟩
  obtain ⟨g, hg⟩ := SphereRiemann.exists_extended (wl_closed X).isCompact g1 g2 (locallyConnectedSpace_of_locConn g3) hV'
  have hf : ∃ f, Extended f half V := ⟨_, extended_comp hg T_image_half isRegion_half' fun z hz => by
    have hz' : z ∈ H := N6_6.mem_of_pt_mem_half hz
    exact ⟨_, T_pt (mem_H_ne hz'), holoAt_T (mem_H_ne hz')⟩⟩
  obtain ⟨f, hf⟩ := hf
  -- the pole goes elsewhere
  obtain ⟨m, hm⟩ : ∃ m : ℝ, f (realPt m) ≠ b := by
    by_contra k
    push Not at k
    exact Sup.ext_const hf zero_lt_one b fun t _ => k t
  obtain ⟨φ, hφ, hp, -⟩ := N11_4Sqi.piv hf m
  have hp : φ pole ≠ b := by rw [hp]; exact hm
  have onW : ∀ p ∈ closure half, p ∉ half → φ p ∈ wl X := fun p hp hn => by
    by_contra k
    have c1 : φ p ∈ closure V := ((hφ.2 _ hp).mono subset_closure).mem_closure hp hφ.1.2.2.1.mapsTo
    have k' : φ p ∈ half \ X.trace := by rw [← wl_compl]; exact k
    have hVe := hV
    obtain ⟨z, -, e⟩ := hVe
    rw [e] at c1
    have n1 := N11_4Tff.comp_nhds (tr_cl X) c1 k'.2
    rw [← e] at n1
    have : φ p ∈ V := mem_of_mem_nhdsWithin k'.1 n1
    exact Sup.ext_out hφ hp hn this
  obtain ⟨u, hu, hub⟩ : ∃ u ∈ closure half, φ u = b := by
    have c1 : IsClosed (φ '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hφ.2).isClosed
    exact closure_minimal (fun p hp => by rw [← hφ.1.2.2.1.image_eq] at hp; exact image_mono subset_closure hp) c1 hcl
  have rl : ∀ v ∈ closure half, φ v = b → ∃ r : ℝ, v = realPt r := fun v hv e => by
    have k : v ∉ half := fun k => Voff _ (hφ.1.2.2.1.mapsTo k) (e ▸ Or.inr hb)
    rcases N11_4Sqq.two_cases hv k with rfl | k
    · exact absurd e hp
    · exact k
  refine ⟨φ, hφ, u, hu, hub, fun v hv e => ?_⟩
  obtain ⟨r, rfl⟩ := rl u hu hub
  obtain ⟨r', rfl⟩ := rl v hv e
  have key : ∀ x y : ℝ, x < y → φ (realPt x) = b → φ (realPt y) = b → False := fun x y hxy ex ey => by
    obtain ⟨z, hz, ez⟩ : ∃ z ∈ Ioo x y, φ (realPt z) ≠ b := by
      by_contra k
      push Not at k
      exact Sup.ext_const hφ hxy b k
    refine N11_4Sqo.unlinked_pole hφ (A := {b}) (B := wl X \ {b}) isClosed_singleton isPreconnected_singleton (disjoint_singleton_left.2 bV.2)
      (wl_cut h hs hb h0 h1) (disjoint_left.2 fun p hp k => Voff p k hp.1) (disjoint_singleton_left.2 fun k => k.2 rfl) hz.1 hz.2 ex
      ⟨onW _ (realPt_mem z) (N11_4Sqo.real_not z), ez⟩ ey ⟨onW _ N17_2Chart.pole_mem N11_4Sqo.pole_not, hp⟩
  rcases lt_trichotomy r r' with k | k | k
  · exact (key _ _ k hub e).elim
  · rw [k]
  · exact (key _ _ k e hub).elim

/-- Near a point of the chord a component beside it is connected. -/
theorem local_conn {X : Curve} (h : halfChord X) (hs : X.Simple) {V : Region} (hV : IsComp (half \ X.trace) V) {b : Sph} (hb : b ∈ X.trace) (h0 : b ≠ pt 0) (h1 : b ≠ pole)
    (hcl : b ∈ closure V) {W : Set Sph} (hW : W ∈ 𝓝 b) : ∃ Z ⊆ V ∩ W, IsPreconnected Z ∧ Z ∈ 𝓝[V] b := by
  obtain ⟨φ, hφ, u, hu, rfl, hq⟩ := once h hs hV hb h0 h1 hcl
  have n1 : φ ⁻¹' W ∈ 𝓝[half] u := ((hφ.2 _ hu).mono subset_closure) hW
  obtain ⟨T, hT, hT', hc, hh⟩ := half_local n1
  refine ⟨φ '' T, ?_, hc.image _ (hφ.2.mono (hh.trans subset_closure)), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hφ.1.2.2.1.mapsTo (hh ht), hT ht⟩
  obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin.1 hT'
  have c1 : IsClosed (φ '' (closure half \ O)) := ((isClosed_closure.sdiff hO).isCompact.image_of_continuousOn (hφ.2.mono sdiff_subset)).isClosed
  refine mem_nhdsWithin.2 ⟨_, c1.isOpen_compl, ?_, ?_⟩
  · rintro ⟨t, ht, e⟩
    exact ht.2 (hq t ht.1 e ▸ hO'.1)
  · rintro p ⟨hp, hpV⟩
    rw [← hφ.1.2.2.1.image_eq] at hpV
    obtain ⟨t, ht, rfl⟩ := hpV
    refine ⟨t, hO'.2 ⟨by_contra fun k => hp ⟨t, ⟨subset_closure ht, k⟩, rfl⟩, ht⟩, rfl⟩

/-- **Beside the chord there is one region only.** `R` is a component off the chord and off `K`; the connected set `E` off the chord comes to the point `a` off the chord, where `R` comes
too, and near the point `b` of the chord off `K`, where `R` comes, the points of `E` lie in `R`. -/
theorem near_in {X : Curve} (h : halfChord X) (hs : X.Simple) {K : Set Sph} (hK : IsClosed K) {R : Region} (hR : IsComp (half \ (X.trace ∪ K)) R) {b : Sph} (hb : b ∈ X.trace)
    (h0 : b ≠ pt 0) (h1 : b ≠ pole) (hbK : b ∉ K) (hbR : b ∈ closure R) {E : Set Sph} (hE : IsPreconnected E) (hEs : E ⊆ half \ X.trace) {a : Sph} (haE : a ∈ closure E)
    (haR : a ∈ closure R) (ha : a ∉ X.trace) : ∃ O ∈ 𝓝 b, E ∩ O ⊆ R := by
  have Rs := N11_4Ssn.comp_sub hR
  have Rc := N11_4Ssn.comp_conn hR
  obtain ⟨r, hr⟩ : R.Nonempty := closure_nonempty_iff.1 ⟨_, haR⟩
  have rX : r ∈ half \ X.trace := ⟨(Rs hr).1, fun k => (Rs hr).2 (Or.inl k)⟩
  set V := connectedComponentIn (half \ X.trace) r with hV
  have cV : IsComp (half \ X.trace) V := ⟨r, rX, rfl⟩
  have RV : R ⊆ V := Rc.subset_connectedComponentIn hr fun p hp => ⟨(Rs hp).1, fun k => (Rs hp).2 (Or.inl k)⟩
  have EV : E ⊆ V := by
    have n1 : V ∈ 𝓝[half] a := N11_4Tff.comp_nhds (tr_cl X) (closure_mono RV haR) ha
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n1
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff_nhds.1 haE O hO
    exact N11_4Ssn.comp_max cV hE hEs ⟨p, hp', hO' ⟨hp, (hEs hp').1⟩⟩
  obtain ⟨Z, Zs, Zc, Zn⟩ := local_conn h hs cV hb h0 h1 (closure_mono RV hbR) (hK.isOpen_compl.mem_nhds hbK)
  obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 Zn
  have Vs := N11_4Ssn.comp_sub cV
  have ZR : Z ⊆ R := by
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff_nhds.1 hbR O hO
    exact N11_4Ssn.comp_max hR Zc (fun q hq => ⟨(Vs (Zs hq).1).1, fun k => k.elim (Vs (Zs hq).1).2 (Zs hq).2⟩) ⟨p, hO' ⟨hp, RV hp'⟩, hp'⟩
  exact ⟨O, hO, fun p hp => ZR (hO' ⟨hp.2, EV hp.1⟩)⟩

end IGBlueprint.Lib.N11_4Tga
