import IGBlueprint.Lib.N11_4SsrFlt
import IGBlueprint.Lib.N11_4SsnMid
import IGBlueprint.Lib.N11_4WlkRbaRoot

/-! # Node 11.4, `RimStep`, file 5: the facts on one posed chord

`Facts`: the four lemmas of `N11_4SsrFlt` for a posed chord, read back through the chart of its lane. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Ssr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rmt IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssn
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)

local notation "I01" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Z : Set Sph} {z : Pt}

/-- The side of the line on which the flank of the walk lies. -/
def tau (Φ : Strand A) : Side := N11_4Sdp.chartSide Φ.i Φ.s

/-- What is known of the line of a posed chord. -/
structure Facts (Φ : Strand A) (z : Pt) : Prop where
  order : ∀ s : Side, ∀ a ∈ s.ray, ∀ b ∈ s.ray, |b| < |a| → ∀ t ∈ I01, ∀ r ∈ I01, z.d.f (realPt a) = z.P.run t → z.d.f (realPt b) = z.P.run r → t ≤ r
  first : ∀ s : Side, ∀ a ∈ s.ray, ∀ b ∈ s.ray, z.d.f (realPt a) ∈ z.P.trace → z.d.f (realPt b) ∉ z.P.trace → |a| < |b|
  off : ∀ v : ℝ, z.d.f (realPt v) ∉ z.P.trace → z.d.f (realPt v) ≠ pt 0 → z.d.f (realPt v) ≠ pole →
    (v ∈ (tau Φ).ray ∧ z.d.f (realPt v) ∈ wal Φ z.y) ∨ (v ∈ (tau Φ).opp.ray ∧ z.d.f (realPt v) ∈ z.x.openTrace)
  run : ∀ v ∈ (tau Φ).ray, ¬∀ᶠ u in 𝓝 v, z.d.f (realPt u) ∈ z.P.trace ∩ wal Φ z.y ∧ z.d.f (realPt u) ≠ pt 0 ∧ z.d.f (realPt u) ≠ pole

theorem ends_or (e : End) : (e.turn (pt 0) = pt 0 ∧ e.turn pole = pole) ∨ (e.turn (pt 0) = pole ∧ e.turn pole = pt 0) := by
  cases e
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨N15_7.stripChart_exchange.1.2.1, N15_7.stripChart_exchange.1.2.2⟩

theorem trace_cases {x : Curve} (h : halfChord x) {q : Sph} (hq : q ∈ x.trace) : q = pt 0 ∨ q = pole ∨ q ∈ x.openTrace := by
  obtain ⟨t, ht, rfl⟩ := hq
  rcases ht.1.eq_or_lt with h0 | h0
  · exact Or.inl (by rw [← h0]; exact h.1)
  rcases ht.2.eq_or_lt with h1 | h1
  · exact Or.inr (Or.inl (by rw [h1]; exact h.2.1))
  · exact Or.inr (Or.inr ⟨t, ⟨h0, h1⟩, rfl⟩)

/-- **The facts hold for a posed chord.** -/
theorem facts (h : Posed Φ Z z) : Facts Φ z := by
  obtain ⟨φ, V, L, hPV, hRV⟩ := h.lane
  set τ := N11_4Sdp.chartSide Φ.i Φ.s with hτ
  set f := z.d.f with hf
  set U := z.d.region with hU
  have K : IsCompact (closure half) := isClosed_closure.isCompact
  have fc := h.chart.2
  have φc : ContinuousOn φ (closure half) := L.chart.2
  have φi := L.inj
  have p0 : (pt 0 : Sph) ∈ closure half := zero_real' ▸ real_closed 0
  have pp : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  have fV : ∀ q ∈ half, f q ∈ V := fun q hq => hRV (mem_image_of_mem f hq)
  -- the chart in the lane
  obtain ⟨θ, c1, e1, m1, m2, d1⟩ := chart_change (g := f) L.chart L.sub fc (fun q hq => h.chart.1.2.2.2.2 q hq.1 fun k => pole_not (k ▸ h.sub (mem_image_of_mem f hq.1)))
    (S := closure half) subset_rfl fun q _ => eventually_mem_nhdsWithin.mono fun w hw => fV w hw
  have θc : ContinuousOn θ (closure half) := c1.mono subset_union_left
  have θe : ∀ q ∈ closure half, φ (θ q) = f q := fun q hq => e1 (Or.inl hq)
  have θh : ∀ q ∈ half, θ q ∈ half := fun q hq => m1 ⟨hq, fV q hq⟩
  have cc : ∀ {q}, q ∈ half → q ∈ closure half := fun hq => subset_closure hq
  -- the path in the lane
  have hcl : ∀ t ∈ I01, z.P.run t ∈ φ '' closure half := fun t ht => by
    have h1 : IsClosed (φ '' closure half) := (K.image_of_continuousOn φc).isClosed
    have h2 : V ⊆ φ '' closure half := fun q hq => by
      obtain ⟨w, hw, e⟩ := L.chart.1.2.2.1.surjOn hq
      exact ⟨w, cc hw, e⟩
    exact closure_minimal h2 h1 (hPV (mem_image_of_mem _ ht))
  set p : ℝ → Sph := fun t => InverseOn φ (closure half) (z.P.run t) with hp
  have ps : ∀ t ∈ I01, p t ∈ closure half ∧ φ (p t) = z.P.run t := fun t ht => N14_1.inverseOn_spec (hcl t ht)
  have onP : ∀ {q}, q ∈ closure half → ∀ {t}, t ∈ I01 → (φ q = z.P.run t ↔ q = p t) := fun {q} hq {t} ht =>
    ⟨fun e => φi hq (ps t ht).1 (e.trans (ps t ht).2.symm), fun e => e ▸ (ps t ht).2⟩
  have trP : ∀ {q}, q ∈ closure half → (φ q ∈ z.P.trace ↔ q ∈ p '' I01) := fun {q} hq =>
    ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, ((onP hq ht).1 e.symm).symm⟩, fun ⟨t, ht, e⟩ => ⟨t, ht, ((onP hq ht).2 e.symm).symm⟩⟩
  have Ueq : θ '' half = half ∩ φ ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨θh q hq, by show φ (θ q) ∈ U; rw [θe q (cc hq)]; exact mem_image_of_mem f hq⟩
    · rintro ⟨hw, q, hq, e⟩
      exact ⟨q, hq, φi (cc (θh q hq)) (cc hw) ((θe q (cc hq)).trans e)⟩
  have hcut : U ⊆ half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace) := comp_sub h.region
  have Uoff : ∀ q ∈ θ '' half, q ∈ half \ p '' I01 := fun q hq => by
    rw [Ueq] at hq
    exact ⟨hq.1, fun k => (hcut hq.2).2 (Or.inr ((trP (cc hq.1)).2 k))⟩
  have Uconn : IsPreconnected (θ '' half) := N1_2.isRegion_half.2.isPreconnected.image _ (θc.mono subset_closure)
  have hsub : ⋃ t, (flk Φ z.x z.y t).trace ⊆ (flk Φ z.x z.y Φ.s).trace ∪ z.x.trace := iUnion_subset fun t => by
    by_cases h : t = Φ.s
    · rw [h]; exact subset_union_left
    · rw [show flk Φ z.x z.y t = z.x from ite_eq_right h]; exact subset_union_right
  have hVo : V ⊆ half \ ((flk Φ z.x z.y Φ.s).trace ∪ z.x.trace) := comp_sub L.comp
  have ends : (φ (pt 0) = pt 0 ∧ φ pole = pole) ∨ (φ (pt 0) = pole ∧ φ pole = pt 0) := by rw [L.launch, L.goal]; exact ends_or _
  have θp : θ pole = pole := φi (m2 pp) pp ((θe pole pp).trans (h.goal.trans ((ends_turn Φ).symm.trans L.goal.symm)))
  have F : Flt θ (θ '' half) p τ := by
    refine ⟨⟨⟨N1_2.isRegion_half, ⟨?_, ?_⟩, ⟨mapsTo_image _ _, fun a ha b hb e => ?_, surjOn_image _ _⟩, θc.mono subset_closure, fun q hq _ => d1 q ⟨hq, fV _ hq⟩⟩, θc⟩,
      fun q hq => (Uoff q hq).1, ?_, ?_, ?_, fun t ht => (ps t ht).1, ?_, ?_, θp, ?_, ?_, ?_⟩
    · rw [Ueq]; exact (L.chart.1.2.2.2.1).isOpen_inter_preimage N1_2.isRegion_half.1 h.chart.1.2.1.1
    · exact N1_2.isRegion_half.2.image _ (θc.mono subset_closure)
    · exact h.chart.1.2.2.1.injOn ha hb (by rw [← hf, ← θe a (cc ha), ← θe b (cc hb), e])
    · obtain ⟨q, hq⟩ := (N1_2.isRegion_half.2.nonempty)
      have hq' : θ q ∈ θ '' half := mem_image_of_mem _ hq
      refine ⟨θ q, Uoff _ hq', Subset.antisymm (Uconn.subset_connectedComponentIn hq' Uoff) ?_⟩
      have h1 := connectedComponentIn_subset (half \ p '' I01) (θ q)
      have h2 : φ '' connectedComponentIn (half \ p '' I01) (θ q) ⊆ U := by
        refine comp_max h.region (isPreconnected_connectedComponentIn.image _ (φc.mono fun w hw => cc (h1 hw).1)) ?_
          ⟨φ (θ q), mem_image_of_mem _ (mem_connectedComponentIn (Uoff _ hq')), by rw [θe q (cc hq)]; exact mem_image_of_mem f hq⟩
        rintro _ ⟨w, hw, rfl⟩
        have h3 := hVo (L.chart.1.2.2.1.mapsTo (h1 hw).1)
        exact ⟨h3.1, fun k => k.elim (fun k => h3.2 (hsub k)) fun k => (h1 hw).2 ((trP (cc (h1 hw).1)).1 k)⟩
      rw [Ueq]
      exact fun w hw => ⟨(h1 hw).1, h2 (mem_image_of_mem _ hw)⟩
    · exact ((N14_1.continuousOn_inverseOn K φc φi).comp (N1_2.continuousOn_run _) fun t ht => hcl t ht)
    · exact fun a ha b hb e => h.simple ha hb (by rw [← (ps a ha).2, ← (ps b hb).2, show p a = p b from e])
    · exact ((onP p0 Flt.m0).1 (L.launch.trans h.start.symm)).symm
    · exact (onP (m2 p0) Flt.m1).1 ((θe _ p0).trans h.tip)
    · intro t ht e
      refine h.aim ⟨t, ht, ?_⟩
      rw [← (ps t ht).2, e, L.goal, ends_turn]
    · rintro t ht ⟨r, hr, e⟩
      refine disjoint_left.1 h.off (mem_image_of_mem _ ht) ?_
      rw [← L.bank_mid, ← (ps t ht).2, ← e]
      exact mem_image_of_mem φ (mem_image_of_mem realPt hr)
    · intro s v hv hne
      have hvc := m2 (real_closed v)
      rcases h.banks s (mem_image_of_mem _ (mem_image_of_mem realPt hv)) with k | k
      · -- the ends of the flank
        have hE : ∀ {q : Sph}, (q = pt 0 ∨ q = pole) → f (realPt v) = q → θ (realPt v) ∈ p '' I01 := fun {q} hq e => by
          have h3 : f (realPt v) = φ (pt 0) ∨ f (realPt v) = φ pole := by
            rcases ends with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hq with rfl | rfl <;> simp [a, b, e]
          rcases h3 with h3 | h3
          · have h4 := φi hvc p0 ((θe _ (real_closed v)).trans h3)
            exact ⟨0, Flt.m0, by rw [h4]; exact ((onP p0 Flt.m0).1 (L.launch.trans h.start.symm)).symm⟩
          · exact absurd (φi hvc pp ((θe _ (real_closed v)).trans h3)) hne
        have hB : ∀ {x : Curve}, bank φ s = x.openTrace → f (realPt v) ∈ x.openTrace → θ (realPt v) ∈ realPt '' s.ray := fun {x} e1 e2 => by
          rw [← e1] at e2
          obtain ⟨_, ⟨w, hw, rfl⟩, e3⟩ := e2
          exact ⟨w, hw, φi (real_closed w) hvc (e3.trans (θe _ (real_closed v)).symm)⟩
        by_cases hs : s = τ
        · have e : flk Φ z.x z.y (departSide Φ.a s) = flk Φ z.x z.y Φ.s := by rw [hs, L.side]
          rw [e] at k
          rcases trace_cases L.chord k with k | k | k
          · exact Or.inr (hE (Or.inl rfl) k)
          · exact Or.inr (hE (Or.inr rfl) k)
          · exact Or.inl (hB (hs ▸ L.bank_wall) k)
        · have hs' : s = τ.opp := by revert hs; cases s <;> cases τ <;> simp [Side.opp]
          have e : flk Φ z.x z.y (departSide Φ.a s) = z.x := by
            rw [hs', N11_4Wlk.Rba.depart_opp, L.side]
            exact ite_eq_right (by cases Φ.s <;> simp [Side.opp])
          rw [e] at k
          rcases trace_cases L.mid.1 k with k | k | k
          · exact Or.inr (hE (Or.inl rfl) k)
          · exact Or.inr (hE (Or.inr rfl) k)
          · exact Or.inl (hB (hs' ▸ L.bank_mid) k)
      · exact Or.inr ((trP hvc).1 (by rw [θe _ (real_closed v)]; exact k))
  have cl' : ∀ v : ℝ, θ (realPt v) ∈ closure half := fun v => m2 (real_closed v)
  have tr : ∀ v : ℝ, f (realPt v) ∈ z.P.trace ↔ θ (realPt v) ∈ p '' I01 := fun v => by rw [← θe _ (real_closed v)]; exact trP (cl' v)
  have at' : ∀ v : ℝ, ∀ t ∈ I01, f (realPt v) = z.P.run t → θ (realPt v) = p t := fun v t ht e => (onP (cl' v) ht).1 ((θe _ (real_closed v)).trans e)
  have npole : ∀ v : ℝ, f (realPt v) ≠ pt 0 → f (realPt v) ≠ pole → θ (realPt v) ≠ pole := fun v h1 h2 e => by
    have := θe _ (real_closed v)
    rw [e] at this
    rcases ends with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] at this
    · exact h2 this.symm
    · exact h1 this.symm
  have wall_eq : wal Φ z.y = (flk Φ z.x z.y Φ.s).trace := by simp [wal, flk]
  refine ⟨fun s a ha b hb hab t ht r hr h1 h2 => F.order ha hb hab ht hr (at' a t ht h1) (at' b r hr h2),
    fun s a ha b hb h1 h2 => F.first ha hb ((tr a).1 h1) fun k => h2 ((tr b).2 k), fun v h1 h2 h3 => ?_, fun v hv hev => ?_⟩
  · have hv0 : v ≠ 0 := fun e => h1 (by
      rw [e, ← zero_real']; exact ⟨1, Flt.m1, h.tip.symm⟩)
    obtain ⟨s, hs⟩ : ∃ s : Side, v ∈ s.ray := by
      rcases lt_or_gt_of_ne hv0 with k | k
      · exact ⟨.left, by show 0 < -1 * v; linarith⟩
      · exact ⟨.right, by show 0 < 1 * v; linarith⟩
    have hb : f (realPt v) ∈ bank φ s := by
      obtain ⟨w, hw, e⟩ := (F.banks s v hs (npole v h2 h3)).resolve_right fun k => h1 ((tr v).2 k)
      exact ⟨realPt w, mem_image_of_mem _ hw, by rw [e, θe _ (real_closed v)]⟩
    by_cases hs' : s = τ
    · refine Or.inl ⟨by rw [tau, ← hτ, ← hs']; exact hs, ?_⟩
      rw [wall_eq]
      rw [hs', L.bank_wall] at hb
      exact image_mono Ioo_subset_Icc_self hb
    · have hs2 : s = τ.opp := by revert hs'; cases s <;> cases τ <;> simp [Side.opp]
      refine Or.inr ⟨by rw [tau, ← hτ, ← hs2]; exact hs, ?_⟩
      rwa [hs2, L.bank_mid] at hb
  · refine F.run_side hv (hev.mono fun u hu => ⟨?_, (tr u).1 hu.1.1⟩)
    have hw := hu.1.2
    rw [wall_eq] at hw
    rcases trace_cases L.chord hw with k | k | k
    · exact absurd k hu.2.1
    · exact absurd k hu.2.2
    · rw [← L.bank_wall] at k
      obtain ⟨_, ⟨w, hw, rfl⟩, e3⟩ := k
      exact ⟨w, hw, φi (real_closed w) (cl' u) (e3.trans (θe _ (real_closed u)).symm)⟩

end IGBlueprint.Lib.N11_4Ssr
