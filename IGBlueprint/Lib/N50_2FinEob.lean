import IGBlueprint.Lib.N49_5FinSeq

/-!
# Node 50.2, `TailStep`: two bands with one outer path have one outer part

`out_band`: the part of a band behind a contact, carried by `mv v u`, is a band of the carried path. `closed_same`: the closed set of a band is
determined by its path (the complement of the component of a point below). `outer_eq`: so the outer parts of the bands of two labels agree, as soon as
the paths up to the contacts agree above `u`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N49_5Fin
open IGBlueprint.Lib.N57_2Fin (band_closed disk_open of_rim rim_of prec_trans south_out rim_eq banks_eq)

variable {B B' : BankPair} {X X' : Curve} {c c' : Sph} {u v v' : ℂ} {μ : ℝ}

/-- **The part behind a contact, carried over, is a band.** -/
theorem out_band (h : Bd B X') (hc : c' ∈ B.contacts) (h0 : c' ≠ pt 0) (h1 : c' ≠ pole) (hu : u ∈ H) (hv : v ∈ H) (hm : 0 < μ) (hm1 : μ ≤ 1)
    (hr : ∀ t ∈ Icc 0 (X'.firstTime {c'}), X'.run t ∈ Reg μ) (hN : Near u v (μ / 8)) (hN' : Near v u (μ / 8)) :
    ((Zo B c').projected (mv v u)).ordered ((Xo X' c').map (mv v u)) ∧ ((Zo B c').projected (mv v u)).closed ⊆ closure half ∧
      (Zo B c').closed ⊆ Reg μ := by
  have hO := pre_of_ordered h.ord
  have T := two_of hO
  have hf := h.hf h1
  have hP := h.pre hc h1
  have hrim : (Zo B c').rim ⊆ Reg μ := fun w hw => by
    have h2 := rim_trace hP hw
    rw [show (Xo X' c').trace = _ from N15_1.trace_part X' le_rfl (first_mem _ _).1 (first_mem _ _).2] at h2
    obtain ⟨t, ht, rfl⟩ := h2
    exact hr t ht
  have hcl : (Zo B c').closed ⊆ Reg μ := by
    refine union_subset (iUnion₂_subset fun C hC w hw => ?_) hrim
    have hU := h.disk C ((T.disk_out hc hf).1 hC).1
    exact (reg_iff hm).2 ⟨subset_closure (hU hw), dom_ge (disk_open hC) hU hm hm1 (fun x hx => ((reg_iff hm).1 (hrim (front_rim hC hx))).2) w (subset_closure hw)⟩
  have n1 := hN'.mono hv (show μ / 8 ≤ μ by linarith) hm1
  have hdh : ∀ C ∈ (Zo B c').disks, C.U ⊆ half := fun C hC => h.disk C ((T.disk_out hc hf).1 hC).1
  have hE : Emb (mv v u) (Zo B c') (Zo B c').disks := by
    refine ⟨(mv_cont hv n1).mono hcl, (mv_inj hv hu n1).mono hcl, fun C hC hpC => N17_2Comp.pole_not_mem_half (hdh C hC hpC), fun C hC z hz => ?_⟩
    obtain ⟨z', hz', e⟩ := hdh C hC hz
    obtain rfl := OnePoint.coe_injective e
    exact mv_diff hv hu n1 (hcl (Or.inl (mem_iUnion₂.2 ⟨C, hC, hz⟩))) hz'
  have h2 := pre_map hP hE
  have h3 := closed_map hP hE
  have hsub : ((Zo B c').projected (mv v u)).closed ⊆ closure half := by
    rw [h3]; rintro _ ⟨x, hx, rfl⟩; exact mv_mem hv hu n1 (hcl hx)
  refine ⟨ordered_of h2 (band_closed _) ⟨⟨north (-1), fun hs => south_out (hsub hs)⟩, ?_⟩, hsub, hcl⟩
  rw [h3]
  exact mv_hole hu hv (band_closed _) hm hm1 hcl hN hN' (out_conn h.ord hc (by rw [h.finish]; exact h0) (by rw [h.start]; exact h1))

/-- The closed set of a band is determined by the path. -/
theorem closed_sub {Z Z' : BankPair} (h : Z.ordered X) (h' : Z'.ordered X) (hs : Z.closed ⊆ closure half) (hs' : Z'.closed ⊆ closure half) :
    Z'.closed ⊆ Z.closed := by
  have hconn : IsConnected Z.closedᶜ := h.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : Z.closedᶜ ⊆ X.traceᶜ := compl_subset_compl.2 (trace_closed (pre_of_ordered h))
  have h2 : Z.closedᶜ ⊆ Z'.closedᶜ := by
    refine hconn.isPreconnected.subset_of_closure_inter_subset (band_closed Z').isOpen_compl
      ⟨north (-1), fun hx => south_out (hs hx), fun hx => south_out (hs' hx)⟩ fun x hx => ?_
    by_contra hn
    have h3 : x ∈ frontier Z'.closed := by
      rw [← frontier_compl, (band_closed Z').isOpen_compl.frontier_eq]
      exact ⟨hx.1, hn⟩
    rw [rim_eq h'] at h3
    exact h1 hx.2 (rim_trace (pre_of_ordered h') h3)
  exact compl_subset_compl.1 h2

theorem band_same {Z Z' : BankPair} (h : Z.ordered X) (h' : Z'.ordered X) (hs : Z.closed ⊆ closure half) (hs' : Z'.closed ⊆ closure half)
    (hp : X.start = pole) : Z = Z' :=
  banks_eq h h' rfl rfl hp (Subset.antisymm (closed_sub h' h hs' hs) (closed_sub h h' hs hs'))

/-- **The outer parts of two bands agree.** -/
theorem outer_eq (h : Bd B X) (h' : Bd B' X') (hc : c ∈ B.contacts) (hc' : c' ∈ B'.contacts) (h0 : c ≠ pt 0) (h1 : c ≠ pole) (h0' : c' ≠ pt 0) (h1' : c' ≠ pole)
    (hu : u ∈ H) (hv : v ∈ H) (hv' : v' ∈ H) (hm : 0 < μ) (hm1 : μ ≤ 1)
    (hr : ∀ t ∈ Icc 0 (X.firstTime {c}), X.run t ∈ Reg μ) (hr' : ∀ t ∈ Icc 0 (X'.firstTime {c'}), X'.run t ∈ Reg μ)
    (hN : Near u v (μ / 8)) (hN' : Near v u (μ / 8)) (hM : Near u v' (μ / 8)) (hM' : Near v' u (μ / 8))
    (e : (Xo X c).map (mv v u) = (Xo X' c').map (mv v' u)) (s : Side) :
    (Zo B c s).map (coverOut v) = (Zo B' c' s).map (coverOut v') := by
  obtain ⟨a1, a2, a3⟩ := out_band h hc h0 h1 hu hv hm hm1 hr hN hN'
  obtain ⟨b1, b2, b3⟩ := out_band h' hc' h0' h1' hu hv' hm hm1 hr' hM hM'
  have n1 := hN'.mono hv (show μ / 8 ≤ μ by linarith) hm1
  have n2 := hM'.mono hv' (show μ / 8 ≤ μ by linarith) hm1
  rw [← e] at b1
  have hp : ((Xo X c).map (mv v u)).start = pole := by
    have hcX : c ∈ X.trace := rim_trace (pre_of_ordered h.ord) (Or.inl hc.1)
    have h2 := (N59_2Fin.map_facts' (N19_2.isCompact_trace (Xo X c)) subset_rfl ((mv_cont hv n1).mono (by
      rw [show (Xo X c).trace = _ from N15_1.trace_part X le_rfl (first_mem _ _).1 (first_mem _ _).2]
      rintro _ ⟨t, ht, rfl⟩; exact hr t ht))).1
    rw [h2, show (Xo X c).start = X.run 0 from N1_1J.part_start X 0 _, show X.run 0 = pole from h.start]
    exact mv_pole hv hu n1
  have key := congrFun (band_same a1 b1 a2 b2 hp) s
  have key : (Zo B c s).map (mv v u) = (Zo B' c' s).map (mv v' u) := key
  have t1 : ∀ {w : ℂ} {E : BankPair}, w ∈ H → Near w u μ → E.closed ⊆ Reg μ → ((E s).map (mv w u)).map (coverOut u) = (E s).map (coverOut w) := by
    intro w E hw hn hE
    have hsub : (E s).trace ⊆ Reg μ := (walk_closed s).trans hE
    have hmc : ContinuousOn (mv w u) (E s).trace := (mv_cont hw hn).mono hsub
    have hoc : ContinuousOn (coverOut u) (mv w u '' (E s).trace) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (N17_2Rev.continuous_exchange.continuousAt.comp (N56_9Fin.coverIn_at hu (mv_ne (hsub hx).2.1))).continuousWithinAt
    rw [N17_2Chart.map_map (N19_2.isCompact_trace _) ((N19_2.isCompact_trace _).image_of_continuousOn hmc) subset_rfl hmc (mapsTo_image _ _) hoc]
    exact N17_2Chart.map_congr subset_rfl fun x hx => cover_mv hw hu hn (hsub hx)
  rw [← t1 hv n1 a3, ← t1 hv' n2 b3, key]

end IGBlueprint.Lib.N50_2Fin.TailE
