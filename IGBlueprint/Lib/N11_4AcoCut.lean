import IGBlueprint.Lib.N11_4AcoJor
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N77_3FinFac

/-!
# Node 11.4, `AccessOrder`: the line of one chart

`Sit a c U K e g`: the chart `a` of `U \ K`, where `K` hangs from the end `e` and `g` is the other end. `fl g c s` is the flank on the side `s`, run from `g` to `e`.
* `Sit.hang`: `insert e K` is connected.
* `Sit.uniq`: a point of the flanks other than `e` is seen once.
* `Sit.apart`: if the line is at `fl g c s τ` over `x`, all points of the line which are not over the part of the flank up to `τ` are on one side of `x`.
* `Sit.mid`: between two points over `insert e K` the line stays over `insert e K`.
* `Sit.further`: near a point over the flank there are points further on the flank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Aco

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open scoped Classical

/-! ### Connected complements -/

/-- A closed subset of the sphere with a connected boundary is connected. -/
theorem conn_of_frontier {C : Set Sph} (hC : IsClosed C) (hf : IsPreconnected (frontier C)) (hne : Cᶜ.Nonempty) : IsPreconnected C := by
  rw [isPreconnected_closed_iff]
  have key : ∀ t t' : Set Sph, IsClosed t → IsClosed t' → C ⊆ t ∪ t' → (C ∩ t').Nonempty → frontier C ⊆ t → (C ∩ (t ∩ t')).Nonempty := by
    intro t t' ht ht' hs hn hft
    by_contra hcon
    have e1 : C ∩ t' = interior C ∩ tᶜ := by
      ext q
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : q ∉ t := fun h3 => hcon ⟨q, h1, h3, h2⟩
        refine ⟨by_contra fun h4 => h3 (hft ⟨subset_closure h1, h4⟩), h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨interior_subset h1, (hs (interior_subset h1)).resolve_left h2⟩
    have h1 : IsClopen (C ∩ t') := ⟨hC.inter ht', e1 ▸ isOpen_interior.inter ht.isOpen_compl⟩
    rcases isClopen_iff.1 h1 with h2 | h2
    · exact hn.ne_empty h2
    · obtain ⟨q, hq⟩ := hne
      exact hq (h2.symm.subset (mem_univ q)).1
  intro t t' ht ht' hs hn hn'
  by_contra hcon
  have hf' := isPreconnected_closed_iff.1 hf t t' ht ht' (hC.frontier_subset.trans hs)
  have hfs : frontier C ⊆ t ∨ frontier C ⊆ t' := by
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨q, hq, hqt⟩, r, hr, hrt⟩ := h
    obtain ⟨x, hx, hx'⟩ := hf' ⟨r, hr, (hs (hC.frontier_subset hr)).resolve_right hrt⟩ ⟨q, hq, (hs (hC.frontier_subset hq)).resolve_left hqt⟩
    exact hcon ⟨x, hC.frontier_subset hx, hx'⟩
  rcases hfs with h | h
  · exact hcon (key t t' ht ht' hs hn' h)
  · rw [inter_comm t t'] at hcon
    exact hcon (key t' t ht' ht (by rwa [union_comm]) hn h)

theorem line_conn' : IsPreconnected (closure half \ half) := by
  have h1 : IsPreconnected (range fun x : ℝ => realPt x) := isPreconnected_range (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  refine h1.subset_closure ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨N7_3Fin.realPt_mem x, N7_3Fin.realPt_not_half x⟩
  · rintro p ⟨h, h'⟩
    rcases N11_4F.boundary_cases h h' with rfl | rfl | ⟨s, y, -, rfl⟩
    · exact subset_closure ⟨0, N7_3Fin.realPt_zero⟩
    · exact mem_closure_of_tendsto (N11_4Rtw.line_pole .right) (.of_forall fun m => ⟨_, rfl⟩)
    · exact subset_closure ⟨y, rfl⟩

/-- The complement of the region of a chart is connected. -/
theorem compl_conn {f : SphereMap} {W : Region} (hf : Extended f half W) (hW : W.Nonempty) : IsPreconnected Wᶜ := by
  refine conn_of_frontier hf.1.2.1.1.isClosed_compl ?_ (by rwa [compl_compl])
  have e : frontier W = f '' (closure half \ half) := by
    apply Subset.antisymm
    · intro q hq
      have h1 : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn hf.2).isClosed
      have h2 : q ∈ f '' closure half := closure_minimal (hf.1.2.2.1.image_eq ▸ image_mono subset_closure) h1 (frontier_subset_closure hq)
      obtain ⟨z, hz, rfl⟩ := h2
      refine ⟨z, ⟨hz, fun hh => ?_⟩, rfl⟩
      rw [hf.1.2.1.1.frontier_eq] at hq
      exact hq.2 (hf.1.2.2.1.mapsTo hh)
    · rintro _ ⟨z, hz, rfl⟩
      exact N77_3Fin.Sup.ext_front hf hz.1 hz.2
  rw [frontier_compl, e]
  exact line_conn'.image _ (hf.2.mono sdiff_subset)

/-! ### The flanks from the far end -/

/-- The flank on the side `s`, run from the end `g`. -/
def fl (g : Sph) (c : Side → Curve) (s : Side) (τ : ℝ) : Sph := (c s).run (if g = pole then 1 - τ else τ)

theorem fl_facts {c : Side → Curve} {U : Set Sph} (h : N11_4.IsBetween c U) {e g : Sph} (he : (e = pt 0 ∧ g = pole) ∨ (e = pole ∧ g = pt 0)) (s : Side) :
    ContinuousOn (fl g c s) (Icc 0 1) ∧ InjOn (fl g c s) (Icc 0 1) ∧ fl g c s 0 = g ∧ fl g c s 1 = e ∧ fl g c s '' Icc 0 1 = (c s).trace := by
  have hc := (N17_2Window.continuous_run (c s))
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e1 : fl pole c s = fun τ => (c s).run (1 - τ) := by funext τ; simp [fl]
    have m : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [e1]
    refine ⟨(hc.comp (continuous_const.sub continuous_id)).continuousOn, fun t ht t' ht' e => ?_, ?_, ?_, ?_⟩
    · have := h.simple s (m t ht) (m t' ht') e; linarith
    · show (c s).run (1 - 0) = _; rw [sub_zero]; exact (h.chord s).2.1
    · show (c s).run (1 - 1) = _; rw [sub_self]; exact (h.chord s).1
    · ext q
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, m t ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, m t ht, by show (c s).run (1 - (1 - t)) = _; rw [sub_sub_cancel]⟩
  · have h0 : (pt 0 : Sph) ≠ pole := fun e => OnePoint.infty_ne_coe _ e.symm
    have e1 : fl (pt 0) c s = (c s).run := by funext τ; simp [fl, h0]
    rw [e1]
    exact ⟨hc.continuousOn, h.simple s, (h.chord s).1, (h.chord s).2.1, rfl⟩

/-- Matching flanks, from the far end. -/
theorem fl_match {c d : Side → Curve} {Z : Region} {s : Side} (hm : OrderedMatch Z (c s) (d s)) (g : Sph) :
    ∃ σ : ℝ → ℝ, MapsTo σ (Icc 0 1) (Icc 0 1) ∧ StrictMonoOn σ (Icc 0 1) ∧ (∀ τ ∈ Icc (0 : ℝ) 1, fl g c s τ ∈ Z → fl g d s (σ τ) = fl g c s τ) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, fl g d s τ ∈ Z → ∃ τ' ∈ Icc (0 : ℝ) 1, σ τ' = τ ∧ fl g c s τ' = fl g d s τ := by
  obtain ⟨u, hu⟩ := hm
  let v : ℝ → ℝ := fun t => u (projIcc 0 1 zero_le_one t)
  have hv : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), v t = u ⟨t, ht⟩ := fun t ht => by show (u (projIcc 0 1 zero_le_one t) : ℝ) = _; rw [projIcc_of_mem zero_le_one ht]
  have vm : MapsTo v (Icc 0 1) (Icc 0 1) := fun t _ => (u _).2
  have vs : StrictMonoOn v (Icc 0 1) := fun t ht t' ht' h => by
    rw [hv t ht, hv t' ht']; exact u.strictMono (show (⟨t, ht⟩ : unitInterval) < ⟨t', ht'⟩ from h)
  have r1 : ∀ t ∈ Icc (0 : ℝ) 1, (c s).run t ∈ Z → (d s).run (v t) = (c s).run t := fun t ht hz => by
    have e1 : (c s).run t = (c s).rep ⟨t, ht⟩ := N17_2Chart.run_coe (c s) ⟨t, ht⟩
    rw [e1] at hz ⊢
    rw [hv t ht, hu _ (Or.inl hz)]
    exact N17_2Chart.run_coe (d s) (u ⟨t, ht⟩)
  have r2 : ∀ t ∈ Icc (0 : ℝ) 1, (d s).run t ∈ Z → ∃ t' ∈ Icc (0 : ℝ) 1, v t' = t ∧ (c s).run t' = (d s).run t := fun t ht hz => by
    have e1 : (d s).run t = (d s).rep ⟨t, ht⟩ := N17_2Chart.run_coe (d s) ⟨t, ht⟩
    refine ⟨u.symm ⟨t, ht⟩, (u.symm ⟨t, ht⟩).2, ?_, ?_⟩
    · rw [hv _ (u.symm ⟨t, ht⟩).2, Subtype.coe_eta, OrderIso.apply_symm_apply]
    · have h2 := hu (u.symm ⟨t, ht⟩)
      rw [OrderIso.apply_symm_apply, ← e1] at h2
      rw [← h2 (Or.inr hz)]
      exact N17_2Chart.run_coe (c s) (u.symm ⟨t, ht⟩)
  by_cases hg : g = pole
  · have m : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e1 : ∀ c' : Side → Curve, fl g c' s = fun τ => (c' s).run (1 - τ) := fun c' => by funext τ; simp [fl, hg]
    rw [e1 c, e1 d]
    refine ⟨fun τ => 1 - v (1 - τ), fun t ht => m _ (vm (m t ht)), fun t ht t' ht' h => ?_, fun τ hτ hz => ?_, fun τ hτ hz => ?_⟩
    · have := vs (m t' ht') (m t ht) (by linarith); show 1 - v (1 - t) < 1 - v (1 - t'); linarith
    · show (d s).run (1 - (1 - v (1 - τ))) = _; rw [sub_sub_cancel]; exact r1 _ (m τ hτ) hz
    · obtain ⟨t', ht', e2, e3⟩ := r2 _ (m τ hτ) hz
      exact ⟨1 - t', m t' ht', by show 1 - v (1 - (1 - t')) = τ; rw [sub_sub_cancel, e2, sub_sub_cancel], by show (c s).run (1 - (1 - t')) = _; rw [sub_sub_cancel, e3]⟩
  · have e1 : ∀ c' : Side → Curve, fl g c' s = (c' s).run := fun c' => by funext τ; simp [fl, hg]
    rw [e1 c, e1 d]
    exact ⟨v, vm, vs, r1, r2⟩

/-! ### One chart -/

/-- The chart `a` of `U \ K`, with `K` hanging from the end `e`. -/
structure Sit (a : ChordData) (c : Side → Curve) (U K : Set Sph) (e g : Sph) : Prop where
  bet : N11_4.IsBetween c U
  good : a.good
  ends : (e = pt 0 ∧ g = pole) ∨ (e = pole ∧ g = pt 0)
  cpt : IsCompact K
  hangs : K ⊆ U ∪ {e}
  reg : a.region = U \ K
  goal : a.goal = g

namespace Sit

variable {a : ChordData} {c : Side → Curve} {U K : Set Sph} {e g : Sph} (h : Sit a c U K e g)
include h

theorem cont : ContinuousOn a.f (closure half) := h.good.2.1.2

theorem line_cont : Continuous fun x : ℝ => a.f (realPt x) :=
  h.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N7_3Fin.realPt_mem x

theorem ne_ends : e ≠ g := by
  have h0 : (pt 0 : Sph) ≠ pole := fun e => OnePoint.infty_ne_coe _ e.symm
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h0, h0.symm]

theorem ends_cur : e ∈ cur c ∧ g ∈ cur c := by
  obtain ⟨-, -, h1, h2, h3⟩ := fl_facts h.bet h.ends .left
  exact ⟨mem_iUnion.2 ⟨.left, h3 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, h2⟩⟩, mem_iUnion.2 ⟨.left, h3 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, h1⟩⟩⟩

theorem ends_off : e ∉ half ∧ g ∉ half := by
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨N11_4Rtw.zero_off, N11_4Rtw.pole_off⟩, ⟨N11_4Rtw.pole_off, N11_4Rtw.zero_off⟩]

theorem cur_off {q : Sph} (hq : q ∈ cur c) : q ∉ a.region := fun hr => by
  rw [h.reg] at hr; exact (Bet.sub h.bet hr.1).2 hq

theorem K_off {q : Sph} (hq : q ∈ insert e K) : q ∉ a.region := fun hr => by
  rcases hq with rfl | hq
  · exact h.cur_off h.ends_cur.1 hr
  · rw [h.reg] at hr; exact hr.2 hq

theorem K_cur {q : Sph} (hq : q ∈ insert e K) (hc : q ∈ cur c) : q = e := by
  rcases hq with rfl | hq
  · rfl
  · exact (h.hangs hq).resolve_left fun hU => (Bet.sub h.bet hU).2 hc

theorem K_closed : IsClosed (insert e K) := by rw [insert_eq]; exact isClosed_singleton.union h.cpt.isClosed

/-- Where the line can be. -/
theorem val (x : ℝ) : a.f (realPt x) ∈ cur c ∨ a.f (realPt x) ∈ insert e K := by
  have h1 := N77_3Fin.Sup.ext_front h.good.2.1 (N7_3Fin.realPt_mem x) (N7_3Fin.realPt_not_half x)
  rw [h.good.2.1.1.2.1.1.frontier_eq] at h1
  have h2 : a.f (realPt x) ∈ closure U := closure_mono (h.reg ▸ sdiff_subset) h1.1
  rcases Bet.closure_sub h.bet h2 with h3 | h3
  · exact Or.inr (Or.inr (by_contra fun h4 => h1.2 (h.reg ▸ ⟨h3, h4⟩)))
  · exact Or.inl h3

theorem nonempty : a.region.Nonempty := h.good.2.1.1.2.1.2.nonempty

/-- **The hanging set with its end is connected.** -/
theorem hang : IsPreconnected (insert e K) := by
  have hC := isPreconnected_closed_iff.1 (compl_conn h.good.2.1 h.nonempty)
  have heU : e ∉ U := fun k => (Bet.sub h.bet k).2 h.ends_cur.1
  have hsub : insert e K ⊆ a.regionᶜ := fun q hq => h.K_off hq
  have hcov : a.regionᶜ ⊆ Uᶜ ∪ insert e K := fun q hq => by
    by_cases hU : q ∈ U
    · exact Or.inr (Or.inr (by_contra fun k => hq (h.reg ▸ ⟨hU, k⟩)))
    · exact Or.inl hU
  have key : ∀ t t' : Set Sph, IsClosed t → IsClosed t' → insert e K ⊆ t ∪ t' → e ∈ t → (insert e K ∩ t').Nonempty → (insert e K ∩ (t ∩ t')).Nonempty := by
    intro t t' ht ht' hs het hn
    obtain ⟨q, hq, hq1, hq2⟩ := hC (Uᶜ ∪ insert e K ∩ t) (insert e K ∩ t') ((Bet.open h.bet).isClosed_compl.union (h.K_closed.inter ht)) (h.K_closed.inter ht')
      (fun q hq => (hcov hq).elim (fun k => Or.inl (Or.inl k)) fun k => (hs k).elim (fun k' => Or.inl (Or.inr ⟨k, k'⟩)) fun k' => Or.inr ⟨k, k'⟩)
      ⟨e, hsub (Or.inl rfl), Or.inl heU⟩ (hn.imp fun q hq => ⟨hsub hq.1, hq⟩)
    rcases hq1 with hq1 | hq1
    · have : q = e := by
        rcases hq2.1 with k | k
        · exact k
        · exact (h.hangs k).resolve_left hq1
      exact ⟨q, hq2.1, this ▸ het, hq2.2⟩
    · exact ⟨q, hq2.1, hq1.2, hq2.2⟩
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hs hn hn'
  rcases hs (Or.inl rfl) with k | k
  · exact key t t' ht ht' hs k hn'
  · rw [inter_comm t t']; exact key t' t ht' ht (by rwa [union_comm]) k hn

/-- **A point of the flanks other than `e` is seen once.** -/
theorem uniq {p : Sph} (hp : p ∈ cur c) (hpe : p ≠ e) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (eu : a.f u = p) (ev : a.f v = p) : u = v := by
  obtain ⟨z, hz⟩ := h.nonempty
  have hR := h.good.2.1.1.2.1
  have hcomp : IsComp (a.regionᶜ)ᶜ a.region := ⟨z, by rwa [compl_compl], by
    rw [compl_compl]
    exact Subset.antisymm (hR.2.isPreconnected.subset_connectedComponentIn hz Subset.rfl) (connectedComponentIn_subset _ _)⟩
  refine preimage_unique hR.1.isClosed_compl hcomp h.good.2.1 (h.cur_off hp) ?_ hu hv eu ev
  have e1 : a.regionᶜ \ {p} = (Uᶜ \ {p}) ∪ insert e K := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hU : q ∈ U
      · exact Or.inr (Or.inr (by_contra fun k => h1 (h.reg ▸ ⟨hU, k⟩)))
      · exact Or.inl ⟨hU, h2⟩
    · rintro (h1 | h1)
      · exact ⟨fun k => h1.1 (h.reg.subset k).1, h1.2⟩
      · exact ⟨h.K_off h1, fun k => hpe (h.K_cur (mem_singleton_iff.1 k ▸ h1) hp)⟩
  rw [e1]
  exact (Bet.punct h.bet hp).union e ⟨fun k => (Bet.sub h.bet k).2 h.ends_cur.1, fun k => hpe k.symm⟩ (Or.inl rfl) h.hang

theorem not_goal (x : ℝ) : a.f (realPt x) ≠ g := fun k =>
  OnePoint.infty_ne_coe _ (h.uniq h.ends_cur.2 h.ne_ends.symm (N7_3Fin.realPt_mem x) N4_5.pole_mem_closure_half k h.goal).symm

/-- A point of the line off `insert e K` is over the inner part of a flank. -/
theorem place {x : ℝ} (hx : a.f (realPt x) ∉ insert e K) : ∃ s, ∃ τ ∈ Ioo (0 : ℝ) 1, fl g c s τ = a.f (realPt x) := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 ((h.val x).resolve_right hx)
  obtain ⟨-, -, h1, h2, h3⟩ := fl_facts h.bet h.ends s
  rw [← h3] at hs
  obtain ⟨τ, hτ, e1⟩ := hs
  refine ⟨s, τ, ⟨hτ.1.lt_of_ne fun k => h.not_goal x ?_, hτ.2.lt_of_ne fun k => hx (Or.inl ?_)⟩, e1⟩
  · rw [← e1, ← k, h1]
  · rw [← e1, k, h2]

theorem fl_cur (s : Side) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : fl g c s τ ∈ cur c :=
  mem_iUnion.2 ⟨s, (fl_facts h.bet h.ends s).2.2.2.2 ▸ mem_image_of_mem _ hτ⟩

/-- The two flanks meet only at their ends. -/
theorem fl_meet {s t : Side} (hst : s ≠ t) {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (k : fl g c s τ = fl g c t τ') :
    (τ = 0 ∧ τ' = 0) ∨ (τ = 1 ∧ τ' = 1) := by
  obtain ⟨-, i1, a0, a1, a3⟩ := fl_facts h.bet h.ends s
  obtain ⟨-, i2, b0, b1, b3⟩ := fl_facts h.bet h.ends t
  have m1 : fl g c s τ ∈ (c s).trace := a3 ▸ mem_image_of_mem _ hτ
  have m2 : fl g c s τ ∈ (c t).trace := b3 ▸ k ▸ mem_image_of_mem _ hτ'
  have h1 : fl g c s τ = pt 0 ∨ fl g c s τ = pole := by
    cases s <;> cases t
    · exact absurd rfl hst
    · exact Bet.meet h.bet m1 m2
    · exact Bet.meet h.bet m2 m1
    · exact absurd rfl hst
  have h2 : fl g c s τ = g ∨ fl g c s τ = e := by
    rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1.symm, h1]
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases h2 with h2 | h2
  · exact Or.inl ⟨i1 hτ z (h2.trans a0.symm), i2 hτ' z (k.symm.trans (h2.trans b0.symm))⟩
  · exact Or.inr ⟨i1 hτ o (h2.trans a1.symm), i2 hτ' o (k.symm.trans (h2.trans b1.symm))⟩

/-- Off the first part of a flank every point of the line is joined to `e`. -/
theorem reach {s : Side} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : a.f (realPt u) ∉ fl g c s '' Icc 0 τ) :
    ∃ N : Set Sph, IsPreconnected N ∧ e ∈ N ∧ a.f (realPt u) ∈ N ∧ Disjoint N a.region ∧ ∀ t ∈ Icc 0 τ, fl g c s t ∉ N := by
  have sub : Icc 0 τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hτ.2.le
  obtain ⟨-, i1, a0, a1, -⟩ := fl_facts h.bet h.ends s
  by_cases hK : a.f (realPt u) ∈ insert e K
  · refine ⟨insert e K, h.hang, Or.inl rfl, hK, disjoint_left.2 fun q hq => h.K_off hq, fun t ht k => ?_⟩
    have h1 := i1 (sub ht) ⟨zero_le_one, le_rfl⟩ ((h.K_cur k (h.fl_cur s (sub ht))).trans a1.symm)
    linarith [ht.2, hτ.2]
  · obtain ⟨s', τ', hτ', e1⟩ := h.place hK
    obtain ⟨k0, -, b0, b1, -⟩ := fl_facts h.bet h.ends s'
    have sub' : Icc τ' 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hτ'.1.le
    refine ⟨fl g c s' '' Icc τ' 1, isPreconnected_Icc.image _ (k0.mono sub'), ⟨1, ⟨hτ'.2.le, le_rfl⟩, b1⟩, ⟨τ', ⟨le_rfl, hτ'.2.le⟩, e1⟩,
      disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩; exact h.cur_off (h.fl_cur s' (sub' ht))
    · rintro t ht ⟨t', ht', k⟩
      by_cases hs : s' = s
      · subst hs
        have := i1 (sub' ht') (sub ht) k
        exact hu ⟨τ', ⟨hτ'.1.le, by linarith [ht'.1, ht.2]⟩, e1⟩
      · rcases h.fl_meet hs (sub' ht') (sub ht) k with ⟨k1, -⟩ | ⟨-, k1⟩
        · linarith [ht'.1, hτ'.1]
        · linarith [ht.2, hτ.2]

/-- **All points of the line off the first part of the flank are on one side.** -/
theorem apart {s : Side} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {u x v : ℝ} (hx : a.f (realPt x) = fl g c s τ) (hu : a.f (realPt u) ∉ fl g c s '' Icc 0 τ)
    (hv : a.f (realPt v) ∉ fl g c s '' Icc 0 τ) (h1 : u < x) (h2 : x < v) : False := by
  have sub : Icc 0 τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hτ.2.le
  obtain ⟨k0, i1, a0, a1, -⟩ := fl_facts h.bet h.ends s
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := h.reach hτ hu
  obtain ⟨M, m1, m2, m3, m4, m5⟩ := h.reach hτ hv
  obtain ⟨E, eg, ee⟩ : ∃ E : End, E.turn (pt 0) = g ∧ E.turn pole = e := by
    rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨.top, N17_2Ends.exchange_pt_zero, ?_⟩
      show exchange pole = pt 0
      rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
    · exact ⟨.bottom, rfl, rfl⟩
  have hT := (N16_1Fin.mob_translate u).pre h.good.2.1
  have tr : ∀ t : ℝ, translate u (realPt t) = realPt (t + u) := fun t => by
    show pt ((t : ℂ) + (u : ℂ)) = pt ((t + u : ℝ) : ℂ); rw [Complex.ofReal_add]
  refine R11w.Rrd.cross (e := E) hT h.good.2.2 (by rw [eg]; exact h.goal) .right (x := x - u) (x' := v - u) (by linarith) (by linarith) hτ.1 (F := fl g c s)
    (k0.mono sub) (i1.mono sub) (a0.trans eg.symm) (fun t ht k => ?_) (fun t ht => h.cur_off (h.fl_cur s (sub ht))) ?_ (N := N ∪ M) (n1.union e n2 m2 m1)
    (n4.union_left m4) (fun t ht k => k.elim (n5 t ht) (m5 t ht)) ?_ ?_
  · have := i1 (sub ht) ⟨zero_le_one, le_rfl⟩ (k.trans (ee.trans a1.symm)); linarith [ht.2, hτ.2]
  · show a.f (translate u (realPt (Side.right.sign * (x - u)))) = _
    rw [tr, ← hx]; norm_num [Side.sign]
  · refine Or.inl ?_
    show a.f (translate u (pt 0)) ∈ N
    rw [← N7_3Fin.realPt_zero, tr, zero_add]; exact n3
  · refine Or.inr ?_
    show a.f (translate u (realPt (Side.right.sign * (v - u)))) ∈ M
    rw [tr]; convert m3 using 3; norm_num [Side.sign]

/-- **Between two points over the hanging set the line stays over it.** -/
theorem mid {u x v : ℝ} (hu : a.f (realPt u) ∈ insert e K) (hv : a.f (realPt v) ∈ insert e K) (h1 : u ≤ x) (h2 : x ≤ v) : a.f (realPt x) ∈ insert e K := by
  by_contra hx
  obtain ⟨s, τ, hτ, e1⟩ := h.place hx
  obtain ⟨-, i1, -, a1, -⟩ := fl_facts h.bet h.ends s
  have key : ∀ q ∈ insert e K, q ∉ fl g c s '' Icc 0 τ := by
    rintro q hq ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hτ.2.le⟩
    have := i1 ht' ⟨zero_le_one, le_rfl⟩ ((h.K_cur hq (h.fl_cur s ht')).trans a1.symm)
    linarith [ht.2, hτ.2]
  exact h.apart hτ e1.symm (key _ hu) (key _ hv) (h1.lt_of_ne fun k => hx (k ▸ hu)) (h2.lt_of_ne fun k => hx (k ▸ hv))

omit h in
/-- The time of the flank as a function of the point. -/
theorem exists_time (h : N11_4.IsBetween c U) (g : Sph) (s : Side) :
    ∃ θ : Sph → ℝ, ContinuousOn θ (c s).trace ∧ ∀ t ∈ Icc (0 : ℝ) 1, θ (fl g c s t) = t := by
  obtain ⟨τ, h1, h2⟩ := N11_4Rtw.exists_pos (h.simple s)
  by_cases hg : g = pole
  · refine ⟨fun q => 1 - τ q, continuousOn_const.sub h1, fun t ht => ?_⟩
    simp only [fl, hg, ↓reduceIte]
    rw [h2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
  · refine ⟨τ, h1, fun t ht => ?_⟩
    simp only [fl, hg, ↓reduceIte]
    exact h2 t ht

/-- **Near a point over the flank there are points further on the flank.** -/
theorem further {s : Side} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : a.f (realPt x) = fl g c s τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₁ ∈ Ioo (x - ε) (x + ε), ∃ τ₁ ∈ Ioo τ 1, a.f (realPt x₁) = fl g c s τ₁ := by
  obtain ⟨-, i1, a0, a1, a3⟩ := fl_facts h.bet h.ends s
  obtain ⟨θ, hθ, θt⟩ := exists_time h.bet g s
  have τI : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  -- near `x` the line is over this flank
  let A : Set Sph := insert e K ∪ ⋃ t ∈ {t | t ≠ s}, (c t).trace
  have cA : IsClosed A := h.K_closed.union ((Set.toFinite _).isClosed_biUnion fun t _ => (N4_1.isCompact_trace _).isClosed)
  have xA : a.f (realPt x) ∉ A := by
    rw [hx]
    rintro (k | k)
    · have := i1 τI ⟨zero_le_one, le_rfl⟩ ((h.K_cur k (h.fl_cur s τI)).trans a1.symm); exact hτ.2.ne this
    · obtain ⟨t, ht, k⟩ := mem_iUnion₂.1 k
      rw [← (fl_facts h.bet h.ends t).2.2.2.2] at k
      obtain ⟨τ', hτ', k⟩ := k
      rcases h.fl_meet ht hτ' τI k with ⟨-, k1⟩ | ⟨-, k1⟩
      · exact hτ.1.ne' k1
      · exact hτ.2.ne k1
  obtain ⟨δ, hδ, near⟩ := Metric.isOpen_iff.1 (cA.isOpen_compl.preimage h.line_cont) x xA
  have hmin : 0 < min δ ε := lt_min hδ hε
  set r := min δ ε / 2 with hr
  have r0 : 0 < r := by positivity
  have r1 : r < δ := by linarith [min_le_left δ ε]
  have r2 : r < ε := by linarith [min_le_right δ ε]
  have on : ∀ y ∈ Icc (x - r) (x + r), a.f (realPt y) ∈ (c s).trace ∧ a.f (realPt y) ≠ e := fun y hy => by
    have h1 : a.f (realPt y) ∉ A := near (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    refine ⟨?_, fun k => h1 (Or.inl (Or.inl k))⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 ((h.val y).resolve_right fun k => h1 (Or.inl k))
    by_cases hts : t = s
    · exact hts ▸ ht
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨t, hts, ht⟩)) h1
  set q : ℝ → ℝ := fun y => θ (a.f (realPt y)) with hq
  have qv : ∀ y ∈ Icc (x - r) (x + r), q y ∈ Icc (0 : ℝ) 1 ∧ fl g c s (q y) = a.f (realPt y) := fun y hy => by
    obtain ⟨t, ht, k⟩ := a3.symm ▸ (on y hy).1
    have : q y = t := by show θ (a.f (realPt y)) = t; rw [← k, θt t ht]
    rw [this]; exact ⟨ht, k⟩
  have qc : ContinuousOn q (Icc (x - r) (x + r)) := hθ.comp h.line_cont.continuousOn fun y hy => (on y hy).1
  have qi : ∀ y ∈ Icc (x - r) (x + r), ∀ y' ∈ Icc (x - r) (x + r), q y = q y' → y = y' := fun y hy y' hy' k => by
    have h1 : a.f (realPt y) = a.f (realPt y') := by rw [← (qv y hy).2, ← (qv y' hy').2, k]
    exact N7_3Fin.realPt_inj (h.uniq (mem_iUnion.2 ⟨s, (on y' hy').1⟩) (on y' hy').2 (N7_3Fin.realPt_mem y) (N7_3Fin.realPt_mem y') h1 rfl)
  have mx : x ∈ Icc (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have ml : x - r ∈ Icc (x - r) (x + r) := ⟨le_rfl, by linarith⟩
  have mr : x + r ∈ Icc (x - r) (x + r) := ⟨by linarith, le_rfl⟩
  have qx : q x = τ := by show θ (a.f (realPt x)) = τ; rw [hx, θt τ τI]
  by_contra hcon
  have le : ∀ y ∈ Icc (x - r) (x + r), q y ≤ τ := fun y hy => not_lt.1 fun k => hcon ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, q y,
    ⟨k, (qv y hy).1.2.lt_of_ne fun k1 => (on y hy).2 (by rw [← (qv y hy).2, k1, a1])⟩, (qv y hy).2.symm⟩
  have ltl : q (x - r) < τ := (le _ ml).lt_of_ne fun k => by have := qi _ ml _ mx (k.trans qx.symm); linarith
  have ltr : q (x + r) < τ := (le _ mr).lt_of_ne fun k => by have := qi _ mr _ mx (k.trans qx.symm); linarith
  obtain ⟨y, hy, k⟩ := intermediate_value_Icc (by linarith : x - r ≤ x) (qc.mono (Icc_subset_Icc_right (by linarith)))
    (show max (q (x - r)) (q (x + r)) ∈ Icc (q (x - r)) (q x) from ⟨le_max_left _ _, by rw [qx]; exact (max_lt ltl ltr).le⟩)
  obtain ⟨y', hy', k'⟩ := intermediate_value_Icc' (by linarith : x ≤ x + r) (qc.mono (Icc_subset_Icc_left (by linarith)))
    (show max (q (x - r)) (q (x + r)) ∈ Icc (q (x + r)) (q x) from ⟨le_max_right _ _, by rw [qx]; exact (max_lt ltl ltr).le⟩)
  have := qi y ⟨hy.1, by linarith [hy.2]⟩ y' ⟨by linarith [hy'.1], hy'.2⟩ (k.trans k'.symm)
  have e2 : y = x := le_antisymm hy.2 (this ▸ hy'.1)
  rw [e2, qx] at k
  exact (max_lt ltl ltr).ne k.symm

end Sit

end IGBlueprint.Lib.N11_4Aco
