import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N7_4BayesRestrict

/-!
# Node 7.4, Module 11 (board draft): Post-upward profile algebra and exchange/shield `IsBetween` charts

Strict standard-only geometric and algebraic bridge for Order B (`upPass` on required sides →
`n7_2` reversal → `downPass` = `upPass` on `p.turned` → `n3_2`/`n7_1` reversal back):
1. **`Profile.afterUp`**: updates wall `s` to `u_rem` and recharts any opposite required wall
   through `q = incident U s.opp.sign`, proving `afterUp_valid`, `afterUp_endsOK`,
   `afterUp_required_iff`, and `afterUp_nonpos`.
2. **`isBetween_of_exchange`**: conjugating `IsBetween L R U f` by `exchange` on both sides
   produces `IsBetween (R.rev.map exchange) (L.rev.map exchange) (exchange '' U) (exchange ∘ f ∘ exchange)`!
   (Wait: check banks! `exchange (Side.left.physicalRay) = Side.right.physicalRay` and
   `exchange (Side.right.physicalRay) = Side.left.physicalRay`, while `exchange` swaps `pt 0 ↔ pole`,
   so `exchange ∘ f ∘ exchange` maps `pt 0 ↦ pt 0`, `pole ↦ pole`, left bank `↦ (R.rev.map exchange).openTrace`,
   right bank `↦ (L.rev.map exchange).openTrace`!)
3. **`isBetween_push_pocket`**: pushing `IsBetween L' R' U' g` forward through a strip chart
   `q.chart` (with `q.entry = pt 0`, `q.exit = pole`, `U' ⊆ half`) produces
   `IsBetween (L'.map q.chart) (R'.map q.chart) (q.chart '' U') (q.chart ∘ g)`!
4. **`isBetween_final_oneWall_left`**, **`isBetween_final_oneWall_right`**, and
   **`isBetween_final_twoWalls`**: immediate one-line compositions of `isBetween_of_exchange` and
   `isBetween_push_pocket`, identifying the post-reversal redraw chart with `p.redraw k (shields W)`
   via `N7_4ShieldUniq.betweenLaw_eq_inChart`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. Post-upward profile `Profile.afterUp` -/

/-- The profile seen inside `q = incident U s.opp.sign` after an upward pass `U` on required
side `s` leaves remaining wall `u_rem` on side `s`. -/
def _root_.IGBlueprint.Profile.afterUp (p : Profile) (s : Side) (q : Pocket) (u_rem : Wall) : Profile :=
  ⟨fun d => if d = s then u_rem else if p.required d then (p.wall d).inSide q else Wall.constant 0,
   p.one, p.r⟩

theorem _root_.IGBlueprint.Profile.afterUp_required_iff (p : Profile) (s : Side) (q : Pocket) (u_rem : Wall) (d : Side) :
    (p.afterUp s q u_rem).required d ↔ p.required d := Iff.rfl

theorem _root_.IGBlueprint.Profile.afterUp_wall_self (p : Profile) (s : Side) (q : Pocket) (u_rem : Wall) :
    (p.afterUp s q u_rem).wall s = u_rem := by
  simp [Profile.afterUp]

theorem _root_.IGBlueprint.Profile.afterUp_wall_opp (p : Profile) (s : Side) (q : Pocket) (u_rem : Wall) :
    (p.afterUp s q u_rem).wall s.opp =
      if p.required s.opp then (p.wall s.opp).inSide q else Wall.constant 0 := by
  have hne : s.opp ≠ s := by cases s <;> decide
  simp [Profile.afterUp, hne]

theorem _root_.IGBlueprint.Profile.afterUp_valid {p : Profile} {s : Side} {U : Curve} {q : Pocket} {u_rem : Wall}
    (hp : p.valid) (hu : u_rem.valid)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hq : q.ofChord U) (hqs : q.side = s.opp) :
    (p.afterUp s q u_rem).valid := by
  refine ⟨fun d => ?_, hp.2⟩
  by_cases hds : d = s
  · rw [hds, Profile.afterUp_wall_self]; exact hu
  · have hd : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
    rw [hd, Profile.afterUp_wall_opp]
    split_ifs with hreq
    · have hfl := N14_1.first_last hUs hUh.1 hUh.2.1 hq (hqs ▸ hUopp)
      have hbase : q.base = s.opp.physicalRay := N14_1.base_eq' hUs hUh.1 hUh.2.1 hUopp hq hqs
      have hent : q.entry = pt 0 := hq.2.2.2.2.1.1.2.1.trans (by rw [hfl.1]; exact hUh.1)
      have hext : q.exit = pole := hq.2.2.2.2.1.1.2.2.trans (by rw [hfl.2]; exact hUh.2.1)
      exact (inSide_valid_and_val (hp.1 s.opp) hq hqs hbase hent hext).1
    · exact ⟨fun i j hij => (Fin.elim0 i), fun i => Fin.elim0 i⟩

theorem _root_.IGBlueprint.Profile.afterUp_endsOK {p : Profile} {s : Side} {U : Curve} {q : Pocket} {u_rem : Wall}
    (hp : p.valid) (he : p.endsOK) (hu_end : u_rem.endsOK)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hq : q.ofChord U) (hqs : q.side = s.opp) :
    (p.afterUp s q u_rem).endsOK := by
  intro d hd
  rw [Profile.afterUp_required_iff] at hd
  by_cases hds : d = s
  · rw [hds, Profile.afterUp_wall_self]; exact hu_end
  · have hdo : d = s.opp := by cases s <;> cases d <;> simp_all [Side.opp]
    rw [hdo, Profile.afterUp_wall_opp, if_pos (hdo ▸ hd)]
    have hbot : ((p.wall s.opp).inSide q).bottom = (p.wall s.opp).bottom := rfl
    have htop : ((p.wall s.opp).inSide q).top = (p.wall s.opp).top := by
      unfold Wall.top Wall.inSide Wall.diff
      refine congrArg ((p.wall s.opp).bottom + ·) ?_
      let e : Fin (((p.wall s.opp).steps.map fun m => (|q.realInv (q.side.sign * m.1)|, m.2)).length) ≃
          (p.wall s.opp).Idx := finCongr (List.length_map _)
      exact Fintype.sum_equiv e _ _ fun i => by
        simp [e, List.get_eq_getElem]
    exact ⟨hbot.symm ▸ (he s.opp (hdo ▸ hd)).1, htop.symm ▸ (he s.opp (hdo ▸ hd)).2⟩

theorem _root_.IGBlueprint.Profile.afterUp_wall_nonpos_preserved {p : Profile} {s : Side} {U : Curve} {q : Pocket}
    {u_rem : Wall} (hp : p.valid)
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hq : q.ofChord U) (hqs : q.side = s.opp)
    (hnonpos : ∀ x : ℝ, 0 ≤ x → (p.wall s.opp).val x ≤ 0) :
    ∀ x : ℝ, 0 ≤ x → ((p.afterUp s q u_rem).wall s.opp).val x ≤ 0 := by
  intro x hx
  rw [Profile.afterUp_wall_opp]
  split_ifs with hreq
  · have hfl := N14_1.first_last hUs hUh.1 hUh.2.1 hq (hqs ▸ hUopp)
    have hbase : q.base = s.opp.physicalRay := N14_1.base_eq' hUs hUh.1 hUh.2.1 hUopp hq hqs
    have hent : q.entry = pt 0 := hq.2.2.2.2.1.1.2.1.trans (by rw [hfl.1]; exact hUh.1)
    have hext : q.exit = pole := hq.2.2.2.2.1.1.2.2.trans (by rw [hfl.2]; exact hUh.2.1)
    have hinv := inSide_valid_and_val (hp.1 s.opp) hq hqs hbase hent hext
    rcases hx.eq_or_lt with rfl | hxp
    · rw [Wall.val_zero hinv.1]
      change (p.wall s.opp).bottom ≤ 0
      simpa [Wall.val_zero (hp.1 s.opp)] using hnonpos 0 le_rfl
    · have hray : s.opp.sign * x ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * x)
        rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hxp
      have hval := hinv.2 (s.opp.sign * x) hray
      have habs : |s.opp.sign * x| = x := by
        rw [abs_mul, abs_of_pos hxp]; cases s.opp <;> norm_num [Side.sign]
      rw [habs] at hval
      rw [hval]
      exact hnonpos _ (abs_nonneg _)
  · have hsum : (∑ i : (Wall.constant 0).Idx, if (Wall.constant 0).pos i ≤ x then (Wall.constant 0).diff i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => (by have := i.2; simp [Wall.Idx, Wall.constant] at this)
    rw [Wall.val, show (Wall.constant 0).bottom = 0 from rfl, hsum, add_zero]

/-! ### 2. Conjugation of `IsBetween` by `exchange` and pushforward by a strip chart -/

theorem exchange_pt_zero : exchange (pt 0) = pole := by
  simp [exchange, invert, dilation, atInfinity, pole, pt]

theorem exchange_pole : exchange pole = pt 0 := by
  simp [exchange, invert, dilation, atInfinity, pole, pt]

theorem exchange_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  simp [exchange, dilation, invert, atInfinity, pt, OnePoint.map_some, hz]

/-- For a simple curve `c` with trace in a compact set `K` and a continuous injective map `f` on `K`,
`(c.map f).openTrace = f '' c.openTrace`, `(c.map f).start = f c.start`, `(c.map f).finish = f c.finish`. -/
theorem map_ends_and_openTrace {c : Curve} {K : Set Sph} {f : SphereMap}
    (hK : IsCompact K) (hcK : c.trace ⊆ K) (hf_c : ContinuousOn f K) (hf_i : InjOn f K)
    (hs : c.Simple) :
    (c.map f).Simple ∧ (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish ∧
    (c.map f).openTrace = f '' c.openTrace := by
  have hmap_eq := N17_2Chart.map_eq hK hcK hf_c
  have hinj_raw : Function.Injective (N17_2Chart.comp f c.rep hf_c (fun u => hcK (N17_2Chart.rep_mem_trace c u))) := by
    intro a b hab
    exact N7_1C.injective_rep hs (hf_i (hcK (N17_2Chart.rep_mem_trace c a))
      (hcK (N17_2Chart.rep_mem_trace c b)) hab)
  have hms : (c.map f).Simple := by
    rw [hmap_eq]; exact N4_5B.simple_ofRaw hinj_raw
  have hstart : (c.map f).start = f c.start := by
    rw [hmap_eq, N4_3Rep.start_ofRaw]
    change f (c.rep 0) = f (c.run 0)
    rw [N7_1C.rep_zero]
  have hfinish : (c.map f).finish = f c.finish := by
    rw [hmap_eq, N4_3Rep.finish_ofRaw]
    change f (c.rep 1) = f (c.run 1)
    rw [N7_1C.rep_one]
  have hopen : (c.map f).openTrace = f '' c.openTrace := by
    rw [hmap_eq, N4_5B.openTrace_ofRaw hinj_raw]
    have hc_open : c.openTrace = (fun u : unitInterval => c.rep u) '' {u : unitInterval | 0 < (u : ℝ) ∧ (u : ℝ) < 1} := by
      have hrep := N17_2Chart.ofRaw_rep c
      conv_lhs => rw [← hrep]
      rw [N4_5B.openTrace_ofRaw (N7_1C.injective_rep hs)]
      ext x; rfl
    rw [hc_open, ← Set.image_comp]
    rfl
  exact ⟨hms, hstart, hfinish, hopen⟩

theorem exchange_physicalRay (s : Side) :
    exchange '' s.physicalRay = s.opp.physicalRay := by
  ext z; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx0 : x ≠ 0 := fun h => by rw [h] at hx; simp [Side.ray] at hx
    have hex : exchange (realPt x) = realPt (-x⁻¹) := by
      rw [realPt, exchange_pt (Complex.ofReal_ne_zero.2 hx0), realPt]; push_cast; rfl
    rw [hex]
    refine ⟨-x⁻¹, ?_, rfl⟩
    have hx' : 0 < s.sign * x := hx
    show 0 < s.opp.sign * (-x⁻¹)
    rw [N6_6.opp_sign]
    have : 0 < s.sign * x⁻¹ := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · have hs : s.sign < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg hs (inv_lt_zero.2 hlt)
      · have hs : 0 < s.sign := by nlinarith
        exact mul_pos hs (inv_pos.2 hgt)
    linarith
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := fun h => by rw [h] at hy; simp [Side.ray] at hy
    refine ⟨realPt (-y⁻¹), ⟨-y⁻¹, ?_, rfl⟩, ?_⟩
    · have hy' : 0 < s.opp.sign * y := hy
      rw [N6_6.opp_sign] at hy'
      show 0 < s.sign * (-y⁻¹)
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have hs : 0 < s.sign := by nlinarith
        exact mul_pos hs (neg_pos.2 (inv_lt_zero.2 hlt))
      · have hs : s.sign < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg hs (neg_lt_zero.2 (inv_pos.2 hgt))
    · have hny0 : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
      rw [realPt, exchange_pt (Complex.ofReal_ne_zero.2 hny0), realPt]
      push_cast; field_simp [hy0]

theorem stripChart_exchange : StripChart exchange half pole (pt 0) := by
  have hbij : BijOn exchange half half := by
    refine ⟨fun p hp => ?_, fun a _ b _ h => ?_, fun p hp => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hp
      have hz0 : z ≠ 0 := N7_1F.ne_zero_of_mem hz
      have h1 : exchange (pt z) = pt (N7_1F.J z) := exchange_pt hz0
      rw [h1]
      exact N17_2Chart.mem_half.2 (N7_1F.J_mem hz)
    · have := congrArg exchange h
      rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    · refine ⟨exchange p, ?_, N3_2.exchange_exchange p⟩
      obtain ⟨z, hz, rfl⟩ := hp
      have hz0 : z ≠ 0 := N7_1F.ne_zero_of_mem hz
      have h1 : exchange (pt z) = pt (N7_1F.J z) := exchange_pt hz0
      rw [h1]
      exact N17_2Chart.mem_half.2 (N7_1F.J_mem hz)
  have hdiff : ∀ z : ℂ, pt z ∈ half → exchange (pt z) ≠ pole → DifferentiableAt ℂ (localCoord exchange) z := by
    intro z hz _
    have hzH : z ∈ H := N17_2Chart.mem_half.1 hz
    have hev : localCoord exchange =ᶠ[𝓝 z] N7_1F.J := by
      filter_upwards [N1_1.isOpen_H.mem_nhds hzH] with w hw
      have hw0 : w ≠ 0 := N7_1F.ne_zero_of_mem hw
      change value (exchange (pt w)) = -w⁻¹
      rw [exchange_pt hw0]; rfl
    exact ((N7_1F.differentiableOn_J z hzH).differentiableAt (N1_1.isOpen_H.mem_nhds hzH)).congr_of_eventuallyEq hev
  have hreg : IsRegion half :=
    ⟨OnePoint.isOpenMap_coe _ N1_1.isOpen_H,
      (IsConnected.image (s := H) ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩,
        (convex_halfSpace_im_gt 0).isPreconnected⟩ pt OnePoint.continuous_coe.continuousOn)⟩
  refine ⟨⟨⟨⟨hreg, hreg, hbij, N17_2Rev.continuous_exchange.continuousOn, hdiff⟩,
      N17_2Rev.continuous_exchange.continuousOn⟩,
    exchange_pt_zero, exchange_pole⟩, fun a _ b _ h => by
      have := congrArg exchange h
      rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this⟩

/-- Conjugating `IsBetween L R U f` by `exchange` on both sides reverses the banks and yields
`IsBetween (R.rev.map exchange) (L.rev.map exchange) (exchange '' U) (exchange ∘ f ∘ exchange)`. -/
theorem isBetween_of_exchange {L R : Curve} {U : Region} {f : SphereMap}
    (hLs : L.Simple) (hLh : halfChord L) (hRs : R.Simple) (hRh : halfChord R)
    (hU_sub : U ⊆ half) (hf : IsBetween L R U f) :
    IsBetween (R.rev.map exchange) (L.rev.map exchange) (exchange '' U) (exchange ∘ f ∘ exchange) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hex_inj : InjOn exchange (closure half) := fun a _ b _ h => by
    have := congrArg exchange h; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this
  have hLrev_s : L.rev.Simple := simple_rev_curve hLs
  have hRrev_s : R.rev.Simple := simple_rev_curve hRs
  have hLrev_tr : L.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hLh.2.2
  have hRrev_tr : R.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hRh.2.2
  obtain ⟨-, hL_st, hL_fn, hL_op⟩ :=
    map_ends_and_openTrace hK hLrev_tr N17_2Rev.continuous_exchange.continuousOn hex_inj hLrev_s
  obtain ⟨-, hR_st, hR_fn, hR_op⟩ :=
    map_ends_and_openTrace hK hRrev_tr N17_2Rev.continuous_exchange.continuousOn hex_inj hRrev_s
  have hL_st' : (L.rev.map exchange).start = pt 0 := by
    rw [hL_st, start_rev_curve, hLh.2.1, exchange_pole]
  have hL_fn' : (L.rev.map exchange).finish = pole := by
    rw [hL_fn, finish_rev_curve, hLh.1, exchange_pt_zero]
  have hR_st' : (R.rev.map exchange).start = pt 0 := by
    rw [hR_st, start_rev_curve, hRh.2.1, exchange_pole]
  have hR_fn' : (R.rev.map exchange).finish = pole := by
    rw [hR_fn, finish_rev_curve, hRh.1, exchange_pt_zero]
  have hL_op' : L.rev.openTrace = L.openTrace := openTrace_rev_curve hLs
  have hR_op' : R.rev.openTrace = R.openTrace := openTrace_rev_curve hRs
  -- Compose `exchange ∘ (f ∘ exchange)` via `N17_2Comp.stripChart_comp`
  have hpole_half : pole ∉ half := N17_2Comp.pole_not_mem_half
  have hpole_U : pole ∉ U := fun h => hpole_half (hU_sub h)
  have hf_sc : StripChart f U (pt 0) pole := by
    have := hf.1; rwa [hLh.1, hLh.2.1] at this
  have h1 : StripChart (f ∘ exchange) U pole (pt 0) := by
    have h := N17_2Comp.stripChart_comp hpole_U hf_sc stripChart_exchange subset_rfl
    rw [hf_sc.1.1.1.2.2.1.image_eq, hf_sc.1.2.1, hf_sc.1.2.2] at h
    exact h
  have h2 : StripChart (exchange ∘ (f ∘ exchange)) (exchange '' U) (pt 0) pole := by
    have h := N17_2Comp.stripChart_comp hpole_half stripChart_exchange h1 hU_sub
    simpa [exchange_pole, exchange_pt_zero] using h
  refine ⟨by rw [hR_st', hR_fn']; exact h2, hL_st'.trans hR_st'.symm, hL_fn'.trans hR_fn'.symm, ?_, ?_⟩
  · unfold bank
    rw [Set.image_comp, Set.image_comp, exchange_physicalRay .left]
    change exchange '' (bank f .right) = (R.rev.map exchange).openTrace
    rw [hf.2.2.2.2, hR_op, hR_op']
  · unfold bank
    rw [Set.image_comp, Set.image_comp, exchange_physicalRay .right]
    change exchange '' (bank f .left) = (L.rev.map exchange).openTrace
    rw [hf.2.2.2.1, hL_op, hL_op']

/-- Pushing `IsBetween L' R' U' g` forward through a strip chart `q.chart` (with `q.entry = pt 0`,
`q.exit = pole`, `U' ⊆ half`, `L', R'` simple half-plane chords) yields
`IsBetween (L'.map q.chart) (R'.map q.chart) (q.chart '' U') (q.chart ∘ g)`. -/
theorem isBetween_push_pocket {L' R' : Curve} {U' : Region} {g : SphereMap} {q : Pocket}
    (hL's : L'.Simple) (hL'h : halfChord L') (hR's : R'.Simple) (hR'h : halfChord R')
    (hU'_sub : U' ⊆ half) (hg : IsBetween L' R' U' g)
    (hq_sc : StripChart q.chart (onSphere q.dom) (pt 0) pole) :
    IsBetween (L'.map q.chart) (R'.map q.chart) (q.chart '' U') (q.chart ∘ g) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqc := hq_sc.1.1.2
  have hqi := hq_sc.2
  obtain ⟨-, hL_st, hL_fn, hL_op⟩ := map_ends_and_openTrace hK hL'h.2.2 hqc hqi hL's
  obtain ⟨-, hR_st, hR_fn, hR_op⟩ := map_ends_and_openTrace hK hR'h.2.2 hqc hqi hR's
  have hL_st' : (L'.map q.chart).start = pt 0 := by rw [hL_st, hL'h.1, hq_sc.1.2.1]
  have hL_fn' : (L'.map q.chart).finish = pole := by rw [hL_fn, hL'h.2.1, hq_sc.1.2.2]
  have hR_st' : (R'.map q.chart).start = pt 0 := by rw [hR_st, hR'h.1, hq_sc.1.2.1]
  have hR_fn' : (R'.map q.chart).finish = pole := by rw [hR_fn, hR'h.2.1, hq_sc.1.2.2]
  have hpole_q : pole ∉ onSphere q.dom := ChartChoice.pole_not_mem hq_sc
  have hg_sc : StripChart g U' (pt 0) pole := by
    have := hg.1; rwa [hL'h.1, hL'h.2.1] at this
  have hcomp : StripChart (q.chart ∘ g) (q.chart '' U') (pt 0) pole := by
    have h := N17_2Comp.stripChart_comp hpole_q hq_sc hg_sc hU'_sub
    simpa [hq_sc.1.2.1, hq_sc.1.2.2] using h
  refine ⟨by rw [hL_st', hL_fn']; exact hcomp, hR_st'.trans hL_st'.symm, hR_fn'.trans hL_fn'.symm, ?_, ?_⟩
  · unfold bank; rw [Set.image_comp]
    change q.chart '' bank g .left = (L'.map q.chart).openTrace
    rw [hg.2.2.2.1, hL_op]
  · unfold bank; rw [Set.image_comp]
    change q.chart '' bank g .right = (R'.map q.chart).openTrace
    rw [hg.2.2.2.2, hR_op]

end IGBlueprint.Lib.N7_4

