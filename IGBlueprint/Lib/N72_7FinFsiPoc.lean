import IGBlueprint.Lib.N72_7FinFsiNea
import IGBlueprint.Lib.N6_5FinSide
import IGBlueprint.Lib.N6_6Region

/-!
# Node 72.7, `SideStep`: the pocket which begins at the foot

If `L` leaves the line at `q'` into the half-plane, then the line just after `q'` is the base of a pocket of `L`, which begins at the time of `q'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

namespace Poc

variable {L : Curve} {p : Pocket}

/-- The base is an interval. -/
theorem base_ord (hp : p.ofChord L) {y₁ y y₂ : ℝ} (h1 : realPt y₁ ∈ p.base) (h2 : realPt y₂ ∈ p.base) (h3 : y ∈ Icc y₁ y₂) : realPt y ∈ p.base := by
  have hr : ∀ s : Side, s.ray.OrdConnected := fun s => by
    refine ⟨fun a ha b hb z hz => ?_⟩
    have ha' : 0 < s.sign * a := ha
    have hb' : 0 < s.sign * b := hb
    show 0 < s.sign * z
    cases s <;> simp only [Side.sign] at ha' hb' ⊢ <;> linarith [hz.1, hz.2]
  have hc : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hb : IsPreconnected p.base := by
    refine ((hr p.side).isPreconnected.image realPt realPt_cont.continuousOn).image _ (hc.mono ?_)
    rintro _ ⟨u, -, rfl⟩; exact N7_3Fin.realPt_mem u
  have hn : ∀ z ∈ p.base, ∃ u : ℝ, z = realPt u := fun z hz => by
    obtain ⟨u, -, e⟩ := hp.2.2.2.2.2.1 hz; exact ⟨u, e.symm⟩
  have h4 : IsPreconnected ((fun z => (value z).re) '' p.base) := hb.image _ fun z hz => by
    obtain ⟨u, rfl⟩ := hn z hz
    exact (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (realPt_ne_pole u))).continuousWithinAt
  obtain ⟨z, hz, e⟩ := h4.ordConnected.out ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩ h3
  obtain ⟨u, rfl⟩ := hn z hz
  have : u = y := e
  rwa [← this]

theorem frontier_shut : IsClosed (halfᶜ : Set Sph) := N1_1.isOpen_half.isClosed_compl

/-- The first point of a pocket is a point of the line at the edge of the base. -/
theorem entry_real (hp : p.ofChord L) (hs : L.Simple) (hf : L.run 1 = pole) :
    ∃ e₁ : ℝ, L.run p.first = realPt e₁ ∧ realPt e₁ ∈ closure p.base := by
  have hc : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have h1 : p.chart (pt 0) ∈ closure p.base := by
    have h2 : pt 0 ∈ closure p.side.physicalRay := by
      have h3 : Tendsto (fun n : ℕ => p.side.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 (p.side.sign * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h3
      have h4 := (realPt_cont.tendsto 0).comp h3
      rw [show pt 0 = realPt 0 by simp [realPt]]
      refine mem_closure_of_tendsto h4 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
      show 0 < p.side.sign * (p.side.sign * (1 / ((n : ℝ) + 1)))
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; positivity
    refine ((hc _ N6_6.pt_zero_mem_closure_half).mono ?_).mem_closure_image h2
    rintro _ ⟨u, -, rfl⟩; exact N7_3Fin.realPt_mem u
  rw [hp.2.2.2.2.1.1.2.1] at h1
  have h5 : p.base ⊆ halfᶜ := fun z hz => by
    obtain ⟨u, -, rfl⟩ := hp.2.2.2.2.2.1 hz; exact N7_3Fin.realPt_not_half u
  have h6 : p.base ⊆ closure half := fun z hz => by
    obtain ⟨u, -, rfl⟩ := hp.2.2.2.2.2.1 hz; exact N7_3Fin.realPt_mem u
  have h7 : L.run p.first ≠ pole := fun e => by
    have := hs ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hf.symm)
    linarith [hp.2.1, hp.2.2.1]
  obtain ⟨e₁, h8⟩ := N4_5B.frontier_real ⟨closure_minimal h6 isClosed_closure h1, closure_minimal h5 frontier_shut h1⟩ h7
  exact ⟨e₁, h8, h8 ▸ h1⟩

/-- A free stretch of the line which meets the closure of a pocket is in this closure. -/
theorem free_sub (hp : p.ofChord L) {a b x : ℝ} (hf : ∀ y ∈ Ioc a b, realPt y ∉ L.trace) (hx : x ∈ Ioc a b) (hb : realPt x ∈ closure (onSphere p.dom)) :
    realPt '' Ioc a b ⊆ closure (onSphere p.dom) := by
  have h1 : IsPreconnected (Ioc a b) := isPreconnected_Ioc
  let V : Set ℝ := {y | ∃ U : Region, IsOpen U ∧ realPt y ∈ U ∧ U ∩ half ⊆ onSphere p.dom}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨U, hU, hy, hs⟩
    exact mem_of_superset ((hU.preimage realPt_cont).mem_nhds hy) fun z hz => ⟨U, hU, hz, hs⟩
  have hVs : V ⊆ realPt ⁻¹' closure (onSphere p.dom) := by
    rintro y ⟨U, hU, hy, hs⟩
    refine mem_closure_iff.2 fun O hO hyO => ?_
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 (N7_3Fin.realPt_mem y) _ (hO.inter hU) ⟨hyO, hy⟩
    exact ⟨w, hw1.1, hs ⟨hw1.2, hw2⟩⟩
  have hin : ∀ y ∈ Ioc a b, realPt y ∈ closure (onSphere p.dom) → y ∈ V := fun y hy hc =>
    N6_6Region.half_near (N6_6Region.dom_region hp).1 (N6_6Region.dom_closed hp) (hf y hy) hc ((N6_6Region.dom_in hp).trans sdiff_subset)
  have h2 : Ioc a b ⊆ V := h1.subset_of_closure_inter_subset hV ⟨x, hx, hin x hx hb⟩ fun y hy =>
    hin y hy.2 (closure_minimal hVs (isClosed_closure.preimage realPt_cont) hy.1)
  exact image_subset_iff.2 (h2.trans hVs)

end Poc

namespace Pic

variable {X L A : Curve} {Z : BankPair} {x c₀ τ v₀ v₁ q c q' : ℝ} (h : Pic X L Z x c₀ τ v₀ v₁ q)
include h

/-- **The pocket which begins at the foot.** -/
theorem pocket (hc : Hit L x c₀ q c q') {e : ℝ} (he : c < e) (hu : ∀ t ∈ Ioc c e, L.run t ∈ half) :
    ∃ p : Pocket, p.ofChord L ∧ p.side = .right ∧ p.first = c ∧ L.run c ∈ closure (onSphere p.dom) ∧
      ∀ y : ℝ, 0 < y → y < q' → realPt y ∉ closure (onSphere p.dom) := by
  have hcI : c ∈ unitInterval := ⟨h.mem.1.trans hc.mem.1.le, hc.mem.2.le⟩
  -- the line just after `q'` is free
  have h1 : IsClosed (L.run '' Icc e 1) := (isCompact_Icc.image (N17_2Window.continuous_run L)).isClosed
  have h2 : realPt q' ∉ L.run '' Icc e 1 := by
    rintro ⟨t, ht, e1⟩
    exact (he.trans_le ht.1).ne' (h.smp ⟨hcI.1.trans (he.le.trans ht.1), ht.2⟩ hcI (e1.trans hc.run.symm))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (h1.isOpen_compl.preimage realPt_cont) q' h2
  have hf : ∀ y ∈ Ioc q' (q' + ε / 2), realPt y ∉ L.trace := by
    rintro y hy ⟨t, ht, e1⟩
    rcases lt_trichotomy t c with h3 | h3 | h3
    · exact absurd (h.le_of_real hc ⟨ht.1, h3⟩ e1) (not_lt.2 hy.1.le)
    · rw [h3, hc.run] at e1; exact hy.1.ne (N7_3Fin.realPt_inj e1)
    · rcases le_total t e with h4 | h4
      · exact N7_3Fin.realPt_not_half y (e1 ▸ hu t ⟨h3, h4⟩)
      · exact hb (show y ∈ Metric.ball q' ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]) ⟨t, ⟨h4, ht.2⟩, e1⟩
  have hx : q' + ε / 2 ∈ Ioc q' (q' + ε / 2) := ⟨by linarith, le_rfl⟩
  obtain ⟨p, hp, hp1, -⟩ := N6_5Fin.exists_pocket ⟨h.smp, h.beg, h.fin, h.upp⟩ (hf _ hx)
  have hsd : p.side = .right := by
    obtain ⟨u, hu', e1⟩ := hp.2.2.2.2.2.1 hp1
    rw [N7_3Fin.realPt_inj e1] at hu'
    cases hs : p.side with
    | right => rfl
    | left =>
      rw [hs] at hu'
      have : 0 < (-1 : ℝ) * (q' + ε / 2) := hu'
      linarith [hc.pos]
  have hcl := Poc.free_sub hp hf hx (N6_6Region.base_closure hp hp1)
  have hcc : L.run c ∈ closure (onSphere p.dom) := by
    rw [hc.run]
    refine closure_minimal hcl isClosed_closure ?_
    refine ((realPt_cont.continuousWithinAt).mem_closure_image (s := Ioc q' (q' + ε / 2)) ?_)
    rw [closure_Ioc (by linarith)]; exact ⟨le_rfl, by linarith⟩
  have hcm := (N6_6Region.run_mem hp h.smp hcI).1 hcc
  have hbq : realPt q' ∉ p.base := fun h3 => disjoint_left.1 hp.2.2.2.2.2.2.1 h3 (hc.run ▸ N9_8.run_mem_trace L c)
  have hlow : ∀ y : ℝ, y < q' → realPt y ∉ p.base := fun y hy h3 => hbq (Poc.base_ord hp h3 hp1 ⟨hy.le, by linarith⟩)
  have hfc : p.first = c := by
    refine le_antisymm hcm.1 ?_
    by_contra h3
    push Not at h3
    obtain ⟨e₁, h4, h5⟩ := Poc.entry_real hp h.smp h.fin
    have h6 := h.le_of_real hc ⟨hp.1, h3⟩ h4
    have h9 : {z : Sph | z ≠ pole ∧ (value z).re < q'} ∈ 𝓝 (realPt e₁) := by
      have h10 : Tendsto (fun z => (value z).re) (𝓝 (realPt e₁)) (𝓝 e₁) :=
        Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (realPt_ne_pole e₁))
      exact Filter.Eventually.and (isOpen_ne.mem_nhds (realPt_ne_pole e₁)) (h10.eventually (gt_mem_nhds h6))
    obtain ⟨w, h7, h8⟩ := mem_closure_iff_nhds.1 h5 _ h9
    obtain ⟨y, -, rfl⟩ := hp.2.2.2.2.2.1 h8
    exact hlow y h7.2 h8
  refine ⟨p, hp, hsd, hfc, hcc, fun y hy0 hy hm => ?_⟩
  rcases N6_6Region.closed_cases hp hm with h3 | h3 | ⟨t, ht, e1⟩
  · exact N7_3Fin.realPt_not_half y (N6_6Region.dom_in hp h3).1
  · exact hlow y hy h3
  · rw [hfc] at ht
    have h4 := h.inc .right c hcI t ⟨hcI.1.trans ht.1, ht.2.trans hp.2.2.1⟩ ht.1 q' (by show 0 < (1 : ℝ) * q'; linarith [hc.pos]) y
      (by show 0 < (1 : ℝ) * y; linarith) hc.run e1
    rw [abs_of_pos hy0, abs_of_pos hc.pos] at h4
    linarith

end Pic

end IGBlueprint.Lib.N72_7Fin.Fot
