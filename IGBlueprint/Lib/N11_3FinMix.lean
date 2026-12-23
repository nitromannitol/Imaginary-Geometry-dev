import IGBlueprint.Lib.N11_3FinOrd
import IGBlueprint.Lib.N11_1FinStaCap
import IGBlueprint.Lib.N42_1FinCum

/-! # Node 11.3: two comparisons with one local experiment

`strip_change`: two charts of one region differ by a chart of the half-plane. `mix`: if `A` and `D` have the same alternative
chord and the same gates, then the first partitions of `A` and `D` form a valid comparison, after a change of the
core of `D`. -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Function
open IGBlueprint.Lib.N11_1FinGeo (pt_inj half_ne inv_diff withRails_eq rect_eq)
open IGBlueprint.Lib.N11_1FinSta (chart_fib gate_cont gate_half gate_ne core_inj core_cont core_maps wall_ne common_rel closure_common offWall capOf)

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint

/-- The change of the half-plane between two charts. -/
def chg (g f : SphereMap) : SphereMap := InverseOn g (closure half) ∘ f

section change

variable {f g : SphereMap} {U : Region} {x y y' : Sph}

theorem half_cl : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact

theorem strip_image (hf : StripChart f U x y) : f '' closure half = closure U := by
  have h1 : IsClosed (f '' closure half) := (half_cl.image_of_continuousOn hf.1.1.2).isClosed
  rw [← hf.1.1.1.2.2.1.image_eq]
  exact Subset.antisymm hf.1.1.2.image_closure (closure_minimal (image_mono subset_closure) h1)

theorem chg_spec (hf : StripChart f U x y) (hg : StripChart g U x y') {p : Sph} (hp : p ∈ closure half) :
    chg g f p ∈ closure half ∧ g (chg g f p) = f p := by
  have h1 : f p ∈ g '' closure half := by
    rw [strip_image hg, ← strip_image hf]; exact mem_image_of_mem _ hp
  exact Classical.epsilon_spec (p := fun q => q ∈ closure half ∧ g q = f p) h1

theorem chg_half (hf : StripChart f U x y) (hg : StripChart g U x y') {p : Sph} (hp : p ∈ closure half) :
    chg g f p ∈ half ↔ p ∈ half := by
  obtain ⟨h1, h2⟩ := chg_spec hf hg hp
  constructor
  · intro h
    have h3 : f p ∈ U := h2 ▸ hg.1.1.1.2.2.1.mapsTo h
    obtain ⟨q, hq, e⟩ := hf.1.1.1.2.2.1.surjOn h3
    exact hf.2 (subset_closure hq) hp e ▸ hq
  · intro h
    obtain ⟨q, hq, e⟩ := hg.1.1.1.2.2.1.surjOn (hf.1.1.1.2.2.1.mapsTo h)
    exact hg.2 (subset_closure hq) h1 (e.trans h2.symm) ▸ hq

theorem chg_strip (hU : U ⊆ half) (hf : StripChart f U x y) (hg : StripChart g U x y') :
    StripChart (chg g f) half (pt 0) (chg g f pole) := by
  have hs : ∀ {p}, p ∈ closure half → chg g f p ∈ closure half ∧ g (chg g f p) = f p := chg_spec hf hg
  have h0 : pt 0 ∈ closure half := N17_2Chart.pt_zero_mem
  have hc : ContinuousOn (chg g f) (closure half) :=
    (N14_1.continuousOn_inverseOn half_cl hg.1.1.2 hg.2).comp hf.1.1.2 fun p hp => by
      rw [strip_image hg, ← strip_image hf]; exact mem_image_of_mem _ hp
  have hi : InjOn (chg g f) (closure half) := fun p hp q hq e => hf.2 hp hq (by rw [← (hs hp).2, ← (hs hq).2, e])
  have hR : IsRegion half := N1_2.isRegion_half
  have hhp : pole ∉ U := fun h => N17_2Comp.pole_not_mem_half (hU h)
  refine ⟨⟨⟨⟨hR, hR, ⟨fun p hp => (chg_half hf hg (subset_closure hp)).2 hp, hi.mono subset_closure, fun q hq => ?_⟩,
    hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, ?_, rfl⟩, hi⟩
  · obtain ⟨p, hp, e⟩ := hf.1.1.1.2.2.1.surjOn (hg.1.1.1.2.2.1.mapsTo hq)
    exact ⟨p, hp, hg.2 (hs (subset_closure hp)).1 (subset_closure hq) ((hs (subset_closure hp)).2.trans e)⟩
  · have hz' : z ∈ H := by obtain ⟨w, hw, e⟩ := hz; exact pt_inj e ▸ hw
    have cf := N17_2Chart.conformal hhp hf
    have cg := N17_2Chart.conformal hhp hg
    have hlc : ∀ w ∈ H, localCoord (chg g f) w ∈ H ∧ localCoord g (localCoord (chg g f) w) = localCoord f w := fun w hw => by
      have h1 : chg g f (pt w) ∈ half := (chg_half hf hg (subset_closure (mem_image_of_mem _ hw))).2 (mem_image_of_mem _ hw)
      obtain ⟨v, hv, e⟩ := h1
      have h2 : localCoord (chg g f) w = v := by
        show value (chg g f (pt w)) = v; rw [← e]; rfl
      rw [h2]
      refine ⟨hv, ?_⟩
      show value (g (pt v)) = value (f (pt w))
      rw [e, (hs (subset_closure (mem_image_of_mem _ hw))).2]
    have h1 := inv_diff QuantumZipper.isOpen_H cg.1 cg.2.injOn
    have h2 : DifferentiableAt ℂ (invFunOn (localCoord g) H ∘ localCoord f) z := by
      refine ((h1.comp cf.1 fun w hw => ?_) z hz').differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')
      exact ⟨_, (hlc w hw).1, (hlc w hw).2⟩
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with w hw
    have h3 : localCoord f w ∈ localCoord g '' H := ⟨_, (hlc w hw).1, (hlc w hw).2⟩
    exact cg.2.injOn (hlc w hw).1 (invFunOn_mem h3) ((hlc w hw).2.trans (invFunOn_eq h3).symm)
  · exact hg.2 (hs h0).1 h0 (((hs h0).2.trans hf.1.2.1).trans hg.1.2.1.symm)

end change

/-! ### The mixed comparison -/

variable {n N : ℕ} {B δ : ℝ} {A D : Comparison n}

/-- The first partition of `D` with the core moved to the core of `A`. -/
def mvP (A D : Comparison n) : Partition n :=
  ⟨D.before.d, D.before.core ∘ chg D.alt.core A.alt.core, D.before.gate⟩

/-- The comparison of the first partitions of `A` and `D`. -/
def mixC (A D : Comparison n) (S : PrefixStop) (keep : Set Curve) : Comparison n :=
  ⟨fun t => if t then mvP A D else A.before, S, keep⟩

theorem sameReading_trans {a b c : ChordData} {u v w : Sph} (h : a.sameReading b u v) (h' : b.sameReading c v w) :
    a.sameReading c u w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s, x, hx, y, hy, h1, h2, h3⟩ <;>
    rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨s', x', hx', y', hy', h1', h2', h3'⟩
  · exact Or.inl ⟨h1, h2'⟩
  · exact absurd (h2.symm.trans h1').symm (OnePoint.coe_ne_infty _)
  · exact absurd (h2.symm.trans h1').symm (OnePoint.coe_ne_infty _)
  · exact absurd (h2.symm.trans h1') (OnePoint.coe_ne_infty _)
  · exact Or.inr (Or.inl ⟨h1, h2'⟩)
  · have h0 : (0 : ℝ) = x' := realPt_inj ((by simp [realPt] : realPt 0 = pt 0).trans (h2.symm.trans h1'))
    have h4 : 0 < s'.sign * x' := hx'
    rw [← h0, mul_zero] at h4; exact absurd h4 (lt_irrefl _)
  · exact absurd (h2.symm.trans h1') (OnePoint.coe_ne_infty _)
  · have h0 : (0 : ℝ) = y := realPt_inj ((by simp [realPt] : realPt 0 = pt 0).trans (h1'.symm.trans h2))
    have h4 : 0 < s.sign * y := hy
    rw [← h0, mul_zero] at h4; exact absurd h4 (lt_irrefl _)
  · have h0 : y = x' := realPt_inj (h2.symm.trans h1')
    subst h0
    have h4 : s = s' := by
      have a1 : 0 < s.sign * y := hy
      have a2 : 0 < s'.sign * y := hx'
      cases s <;> cases s' <;> simp only [Side.sign] at a1 a2 <;> first | rfl | (exfalso; linarith)
    subst h4
    exact Or.inr (Or.inr ⟨s, x, hx, y', hy', h1, h2', h3.trans h3'⟩)

theorem alt_gate (hA : A.valid N B δ) (hD : D.valid N B δ) (hd : A.alt.d = D.alt.d)
    (hpl : ∀ i, EqOn (A.before.place i) (D.before.place i) withRails) (i : Fin n) :
    EqOn (A.alt.gate i) (D.alt.gate i) withRails := by
  have h1 : EqOn (A.alt.gate i) (D.alt.gate i) (withRails ∩ rect) := fun z hz => by
    have e1 : A.alt.place i z = D.alt.place i z :=
      (hA.2.2.2.2.1 i hz.1).symm.trans ((hpl i hz.1).trans (hD.2.2.2.2.1 i hz.1))
    have e2 : A.alt.d.f (A.alt.gate i z) = A.alt.d.f (D.alt.gate i z) := by
      have e3 : D.alt.place i z = A.alt.d.f (D.alt.gate i z) := by rw [hd]; rfl
      rw [← e3]; exact e1
    exact chart_fib (hA.2.2.2.1 true).1 (subset_closure (gate_half (hA.2.2.2.1 true) i hz.2))
      (gate_half (hD.2.2.2.1 true) i hz.2) e2
  refine h1.of_subset_closure (gate_cont (hA.2.2.2.1 true) i) (gate_cont (hD.2.2.2.1 true) i) inter_subset_left ?_
  rw [inter_eq_self_of_subset_right N11_1FinSta.rect_sub, withRails_eq, rect_eq]
  exact N11_1RepNear.tall_closure

theorem alt_common (hA : A.valid N B δ) (hD : D.valid N B δ) (hg : ∀ i, EqOn (A.alt.gate i) (D.alt.gate i) withRails)
    (hn : 0 < n) : A.alt.wall = D.alt.wall ∧ A.alt.common = D.alt.common := by
  have h1 : A.alt.wall = D.alt.wall := iUnion_congr fun i => image_congr fun z hz => hg i hz.1
  refine ⟨h1, ?_⟩
  obtain ⟨z, hz, e⟩ := (hA.2.2.2.1 true).2.2.2.2.2.1
  obtain ⟨z', hz', e'⟩ := (hD.2.2.2.1 true).2.2.2.2.2.1
  have hr : (⟨-1, 1 / 2⟩ : ℂ) ∈ rect := by constructor <;> norm_num
  have h2 := ((hA.2.2.2.1 true).2.2.2.2.2.2 ⟨0, hn⟩ ⟨-1, 1 / 2⟩ hr).2 (by norm_num)
  have h3 := ((hD.2.2.2.1 true).2.2.2.2.2.2 ⟨0, hn⟩ ⟨-1, 1 / 2⟩ hr).2 (by norm_num)
  have h4 : A.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ = D.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ := hg _ (N11_1FinSta.rect_sub hr)
  have h2' : A.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ ∈ connectedComponentIn (half \ A.alt.wall) z := e ▸ h2
  have h3' : D.alt.gate ⟨0, hn⟩ ⟨-1, 1 / 2⟩ ∈ connectedComponentIn (half \ D.alt.wall) z' := e' ▸ h3
  refine e.trans ((connectedComponentIn_eq h2').trans (Eq.trans ?_ ((connectedComponentIn_eq h3').symm.trans e'.symm)))
  rw [h1, h4]

end IGBlueprint.Lib.N11_3Fin
