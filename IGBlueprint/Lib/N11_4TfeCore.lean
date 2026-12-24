import IGBlueprint.Lib.N11_4TfeLoop
import IGBlueprint.Lib.N14_2FinReturn

/-! # Node 11.4, the third gate, `ReadStep`: the gate between the two flanks

`Pic`: the chart `f` of a part `D` of the domain `D₀` between the flanks, and a gate `γ` in the chart. What is left of `D₀` lies in `N`.
`near_out`, `mem_ins`: the near half of the gate is outside the loop, and what of `D₀` is not over the outer part of the chart is inside.
`cap`, `closes`, `seat`: the clauses of the third gate, read towards the end. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap

/-- Under the gate, in the chart. -/
def Und (γ : Gate) (a b : ℝ → ℝ) : Set Sph := pt '' Bel (mid γ) (a 0) (b 0)

section
variable {γ : Gate} {a b : ℝ → ℝ} (A : N11_4Tfa.Arch γ a b)
include A

theorem arch_gmaps : MapsTo γ rect half := fun z hz => A.maps z (N11_4Tfa.rails_full (rect_sub hz)) hz.2

theorem arch_ginj : InjOn γ withRails := A.inj.mono N11_4Tfa.rails_full

theorem arch_ab : a 0 < b 0 := by
  have h1 := A.monoL (show (0 : ℝ) ∈ Icc (-4) 4 by norm_num) (show (4 : ℝ) ∈ Icc (-4) 4 by norm_num) (by norm_num)
  have h2 := A.monoR (show (0 : ℝ) ∈ Icc (-4) 4 by norm_num) (show (4 : ℝ) ∈ Icc (-4) 4 by norm_num) (by norm_num)
  exact h1.trans (A.lt.trans h2)

theorem arch_g0 : γ ((0 : ℝ) * Complex.I) = realPt (a 0) := by
  rw [← A.left 0 (by norm_num)]; congr 1; exact Complex.ext (by simp) (by simp)

theorem arch_g1 : γ ((1 : ℝ) * Complex.I) = realPt (b 0) := by
  rw [← A.right 0 (by norm_num)]; congr 1; exact Complex.ext (by simp) (by simp)

theorem arch_gfin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ ((t : ℂ) * Complex.I) ≠ pole := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [(arch_g0 A)]; exact OnePoint.coe_ne_infty _
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [(arch_g1 A)]; exact OnePoint.coe_ne_infty _
  · exact half_fin ((arch_gmaps A) (tI_rect ⟨h0, h1⟩))

theorem arch_cut : Cut (mid γ) (a 0) (b 0) where
  isArc := by
    refine ⟨(N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp
      ((A.cont.mono N11_4Tfa.rails_full).comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) fun s hs => trans_sub (tI_mem hs)) fun s hs => (arch_gfin A) hs,
      fun s hs t ht e => ?_, congrArg value (arch_g0 A), congrArg value (arch_g1 A)⟩
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ((arch_ginj A) (trans_sub (tI_mem hs)) (trans_sub (tI_mem ht)) (val_inj ((arch_gfin A) hs) ((arch_gfin A) ht) e)))
  pos s hs := half_im ((arch_gmaps A) (tI_rect hs))
  lt := (arch_ab A)

theorem arch_arc_eq : pt '' arc (mid γ) = γ '' transverse := by
  ext p; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, tI_mem ht, (N17_2Chart.pt_value ((arch_gfin A) ht)).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨z.im, hz.1.2, rfl⟩, ?_⟩
    rw [mid, trans_eq hz]
    refine N17_2Chart.pt_value ?_
    rw [← trans_eq hz]; exact (arch_gfin A) hz.1.2

end

structure Pic (C : Side → ℝ → Sph) (r : Side → ℝ) (N D₀ D : Set Sph) (f : SphereMap) (γ : Gate) (a b : ℝ → ℝ) (R ρ : ℝ) : Prop where
  ring : Ring C r (f ∘ γ) R
  chart : Extended f half D
  arch : N11_4Tfa.Arch γ a b
  o₀ : IsOpen D₀
  c₀ : IsPreconnected D₀
  sub₀ : D ⊆ D₀
  h₀ : D₀ ⊆ half
  k₀ : ∀ s, ∀ u ∈ Icc 0 (r s), C s u ∉ D₀
  nD : Disjoint N D
  cls : closure D ∩ D₀ ⊆ D ∪ N
  rail : ∀ z ∈ withRails \ rect, f (γ z) ∉ D₀
  outer : ∀ y : ℝ, y ≤ a 0 ∨ b 0 ≤ y → f (realPt y) ∉ N
  fp : f pole = pole
  base : ∃ u ∈ half, u ∉ Und γ a b ∧ u ∉ γ '' transverse ∧ R < ‖value (f u)‖
  -- near the end
  rho : ρ ≤ R
  near : ∀ y : ℝ, y ≤ a 0 ∨ b 0 ≤ y → f (realPt y) ≠ pole → ‖value (f (realPt y))‖ < ρ → f (realPt y) ∉ half ∧ f (realPt y) ≠ pt 0
  kS : ∀ p ∈ D₀, ‖value p‖ < ρ → ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, C s u ≠ p
  railS : ∀ s, ρ ≤ ‖value (C s (r s))‖

namespace Pic
variable {C : Side → ℝ → Sph} {r : Side → ℝ} {N D₀ D : Set Sph} {f : SphereMap} {γ : Gate} {a b : ℝ → ℝ} {R ρ : ℝ} (P : Pic C r N D₀ D f γ a b R ρ)
include P

theorem dh : D ⊆ half := P.sub₀.trans P.h₀

omit P in
theorem rf : withRails ⊆ N11_4Tfa.full := N11_4Tfa.rails_full
theorem gmaps : MapsTo γ rect half := arch_gmaps P.arch
theorem ginj : InjOn γ withRails := arch_ginj P.arch
theorem cut : Cut (mid γ) (a 0) (b 0) := arch_cut P.arch
theorem arc_eq : pt '' arc (mid γ) = γ '' transverse := arch_arc_eq P.arch

theorem sep {Y : Set Sph} (hY : IsPreconnected Y) (hh : Y ⊆ closure half) (ho : Disjoint Y (γ '' transverse)) (hm : (Y ∩ Und γ a b).Nonempty) : Y ⊆ Und γ a b :=
  P.cut.sep hY hh (P.arc_eq.symm ▸ ho) hm

/-- One half of the gate with its rails. -/
theorem half_sep {T : Set ℂ} (hT : IsPreconnected T) (hs : T ⊆ withRails) (h0 : ∀ z ∈ T, z.re ≠ 0) (hm : (γ '' T ∩ Und γ a b).Nonempty) : γ '' T ⊆ Und γ a b := by
  refine P.sep (hT.image _ ((P.arch.cont.mono rf).mono hs)) ?_ (disjoint_left.2 ?_) hm
  · rintro _ ⟨z, hz, rfl⟩
    exact ((P.arch.cont.mono rf z (hs hz)).mono rect_sub).mem_closure (rails_closure (hs hz)) P.gmaps
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact h0 z hz (P.ginj (trans_sub hw) (hs hz) e ▸ hw.2)

omit P in
theorem wr_conv : Convex ℝ withRails := by
  have : withRails = (Complex.reLm ⁻¹' Ioo (-4) 4) ∩ (Complex.imLm ⁻¹' Icc 0 1) := by
    ext z
    show |z.re| < 4 ∧ z.im ∈ Icc 0 1 ↔ z.re ∈ Ioo (-4) 4 ∧ z.im ∈ Icc 0 1
    rw [abs_lt]; rfl
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)

theorem hi_und : γ '' Hi ⊆ Und γ a b := by
  have h1 : (⟨1, 0⟩ : ℂ) ∈ {z ∈ withRails | 0 < z.re} := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h2 : γ ⟨1, 0⟩ ∈ Und γ a b := by
    rw [P.arch.left 1 (by norm_num)]
    refine P.cut.real_bel.2 ⟨P.arch.monoL (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have k1 := P.arch.monoL (show (1 : ℝ) ∈ Icc (-4) 4 by norm_num) (show (4 : ℝ) ∈ Icc (-4) 4 by norm_num) (by norm_num)
    have k2 := P.arch.monoR (show (0 : ℝ) ∈ Icc (-4) 4 by norm_num) (show (4 : ℝ) ∈ Icc (-4) 4 by norm_num) (by norm_num)
    exact k1.trans (P.arch.lt.trans k2)
  have key : γ '' {z ∈ withRails | 0 < z.re} ⊆ Und γ a b :=
    P.half_sep (T := {z ∈ withRails | 0 < z.re}) (wr_conv.inter (convex_halfSpace_re_gt 0)).isPreconnected (fun _ h => h.1) (fun _ h => ne_of_gt h.2) ⟨_, ⟨_, h1, rfl⟩, h2⟩
  rintro _ ⟨z, hz, rfl⟩
  exact key ⟨z, ⟨rect_sub hz.1, hz.2⟩, rfl⟩

theorem lo_und : ∀ z ∈ Lo, γ z ∉ Und γ a b := by
  intro z hz k
  have h1 : (⟨-1, 0⟩ : ℂ) ∈ {z ∈ withRails | z.re < 0} := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have := P.half_sep (T := {z ∈ withRails | z.re < 0}) (wr_conv.inter (convex_halfSpace_re_lt 0)).isPreconnected (fun _ h => h.1) (fun _ h => ne_of_lt h.2) ⟨_, ⟨z, ⟨rect_sub hz.1, hz.2⟩, rfl⟩, k⟩
    ⟨_, h1, rfl⟩
  rw [P.arch.left (-1) (by norm_num)] at this
  have k1 := (P.cut.real_bel.1 this).1
  exact lt_asymm k1 (P.arch.monoL (by norm_num) (by norm_num) (by norm_num))

/-! ### The outer part -/

/-- The part of the domain over the outer part of the chart, with its boundary. -/
def _root_.IGBlueprint.Lib.N11_4Tfe.Out (f : SphereMap) (γ : Gate) (a b : ℝ → ℝ) : Set Sph := f '' (half \ (Und γ a b ∪ γ '' transverse))
def _root_.IGBlueprint.Lib.N11_4Tfe.Ocl (f : SphereMap) (γ : Gate) (a b : ℝ → ℝ) : Set Sph := f '' (closure half \ Und γ a b)

theorem out_open : IsOpen (Out f γ a b) := by
  refine chart_open P.chart P.dh sdiff_subset (N17_2Far.isOpen_half.sdiff ?_)
  have e : Und γ a b ∪ γ '' transverse = pt '' closure (Bel (mid γ) (a 0) (b 0) ∪ arc (mid γ)) := by
    have : closure (Bel (mid γ) (a 0) (b 0) ∪ arc (mid γ)) = Bel (mid γ) (a 0) (b 0) ∪ arc (mid γ) := by
      refine Subset.antisymm ?_ subset_closure
      rw [closure_union, (isCompact_Icc.image_of_continuousOn P.cut.isArc.1).isClosed.closure_eq]
      exact union_subset P.cut.bel_closure subset_union_right
    rw [this, image_union, P.arc_eq]; rfl
  rw [e]
  have hb : Bornology.IsBounded (Bel (mid γ) (a 0) (b 0) ∪ arc (mid γ)) := P.cut.bel_bdd.union (isCompact_Icc.image_of_continuousOn P.cut.isArc.1).isBounded
  exact (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed

theorem ocl_closed : IsClosed (Ocl f γ a b) :=
  (P.cut.rest_closed.isCompact.image_of_continuousOn (P.chart.2.mono sdiff_subset)).isClosed

omit P in
theorem out_ocl : Out f γ a b ⊆ Ocl f γ a b := image_mono fun _ h => ⟨subset_closure h.1, fun k => h.2 (Or.inl k)⟩

/-- A point of the closed outer part. -/
theorem ocl_cases {p : Sph} (hp : p ∈ Ocl f γ a b) :
    p ∈ Out f γ a b ∨ p ∈ (f ∘ γ) '' transverse ∨ p = pole ∨ ∃ y : ℝ, (y ≤ a 0 ∨ b 0 ≤ y) ∧ p = f (realPt y) := by
  obtain ⟨u, ⟨hu, hn⟩, rfl⟩ := hp
  by_cases hh : u ∈ half
  · by_cases k : u ∈ γ '' transverse
    · obtain ⟨z, hz, rfl⟩ := k; exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inl ⟨u, ⟨hh, fun k' => k'.elim hn k⟩, rfl⟩
  · induction u using OnePoint.rec with
    | infty => exact Or.inr (Or.inr (Or.inl P.fp))
    | coe z =>
      have h0 : 0 ≤ z.im := N1_1.mem_closure_half hu
      have h3 : z.im = 0 := le_antisymm (not_lt.1 fun k => hh ⟨z, k, rfl⟩) h0
      have e : (z : Sph) = realPt z.re := congrArg pt (Complex.ext rfl (by rw [Complex.ofReal_im, h3]))
      refine Or.inr (Or.inr (Or.inr ⟨z.re, ?_, congrArg f e⟩))
      by_contra k
      push Not at k
      exact hn (e ▸ P.cut.real_bel.2 k)

theorem out_sub : Out f γ a b ⊆ D := by
  rintro _ ⟨u, hu, rfl⟩; exact P.chart.1.2.2.1.mapsTo hu.1

/-- **In the domain the outer part is closed off the gate.** -/
theorem ocl_D₀ {p : Sph} (hp : p ∈ Ocl f γ a b) (h0 : p ∈ D₀) (ht : p ∉ (f ∘ γ) '' transverse) : p ∈ Out f γ a b := by
  rcases P.ocl_cases hp with h | h | rfl | ⟨y, hy, rfl⟩
  · exact h
  · exact absurd h ht
  · exact absurd (P.h₀ h0) N17_2Comp.pole_not_mem_half
  · have hc : realPt y ∈ closure half := N2_9.realPt_mem_closure_half y
    have h1 : f (realPt y) ∈ closure D := by
      have := P.chart.2.image_closure ⟨_, hc, rfl⟩
      rwa [P.chart.1.2.2.1.image_eq] at this
    rcases P.cls ⟨h1, h0⟩ with k | k
    · exact absurd k (N14_2Fin.boundary_notMem (fun k => N17_2Comp.pole_not_mem_half (P.dh k)) P.chart fun e => N17_2Comp.pole_not_mem_half (P.dh (e ▸ k)))
    · exact absurd k (P.outer y hy)

theorem lo_out : (f ∘ γ) '' Lo ⊆ Out f γ a b := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨γ z, ⟨P.gmaps hz.1, fun k => k.elim (P.lo_und z hz) (lo_off P.ginj hz.1 hz.2.ne)⟩, rfl⟩

theorem gate_D : (f ∘ γ) '' rect ⊆ D := by
  rintro _ ⟨z, hz, rfl⟩; exact P.chart.1.2.2.1.mapsTo (P.gmaps hz)

/-- **The near half of the gate is outside the loop.** -/
theorem near_out : (f ∘ γ) ⟨-2, 1/2⟩ ∉ ins C r (f ∘ γ) := by
  obtain ⟨u, hu, hn, ht, hR⟩ := P.base
  have go : IsOpen (γ '' rect) := open_img rect_open (P.arch.cont.mono (rect_sub.trans rf)) (P.ginj.mono rect_sub) P.gmaps
  have hc : IsPreconnected half := P.chart.1.1.2.isPreconnected
  set Y := connectedComponentIn (half \ γ '' transverse) u with hY
  have hYs : Y ⊆ half \ γ '' transverse := connectedComponentIn_subset _ _
  have huY : u ∈ Y := mem_connectedComponentIn ⟨hu, ht⟩
  have hYn : ∀ w ∈ Y, w ∉ Und γ a b := fun w hw k => hn (P.sep isPreconnected_connectedComponentIn ((hYs.trans sdiff_subset).trans subset_closure)
    (disjoint_left.2 fun p hp => (hYs hp).2) ⟨w, hw, k⟩ huY)
  have hlo : γ '' Lo ⊆ Y := by
    refine (side_or N17_2Far.isOpen_half hc (P.arch.cont.mono rf) P.ginj go ?_ (fun z hz k => ?_) ⟨hu, ht⟩).resolve_right fun k => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact P.gmaps hz
    · have hi : z.im = 0 ∨ z.im = 1 := by
        by_contra h; push Not at h
        exact hz.2 ⟨hz.1.1, lt_of_le_of_ne hz.1.2.1 h.1.symm, lt_of_le_of_ne hz.1.2.2 h.2⟩
      have hx : z.re ∈ Icc (-4 : ℝ) 4 := abs_le.1 hz.1.1.le
      rcases hi with h | h
      · rw [show z = ⟨z.re, 0⟩ from Complex.ext rfl h, P.arch.left _ hx] at k; exact real_off _ k
      · rw [show z = ⟨z.re, 1⟩ from Complex.ext rfl h, P.arch.right _ hx] at k; exact real_off _ k
    · exact hYn _ (k ⟨_, mid_hi, rfl⟩) (P.hi_und ⟨_, mid_hi, rfl⟩)
  intro k
  have hfY : f '' Y ⊆ ins C r (f ∘ γ) := by
    refine P.ring.sep (isPreconnected_connectedComponentIn.image _ (P.chart.1.2.2.2.1.mono (hYs.trans sdiff_subset))) ?_ (disjoint_left.2 ?_) (fun s v hv => ?_)
      ⟨_, ⟨_, hlo ⟨_, mid_lo, rfl⟩, rfl⟩, k⟩
    · rintro _ ⟨w, hw, rfl⟩; exact P.dh (P.chart.1.2.2.1.mapsTo (hYs hw).1)
    · rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, e⟩
      by_cases hr : z ∈ rect
      · exact (hYs hw).2 ⟨z, hz, P.chart.1.2.2.1.injOn (P.gmaps hr) (hYs hw).1 e⟩
      · exact P.rail z ⟨hz.1, hr⟩ (show (f ∘ γ) z ∈ D₀ from e ▸ P.sub₀ (P.chart.1.2.2.1.mapsTo (hYs hw).1))
    · rintro ⟨w, hw, e⟩
      exact P.k₀ s v hv (e ▸ P.sub₀ (P.chart.1.2.2.1.mapsTo (hYs hw).1))
  exact absurd (P.ring.ins_rad (hfY ⟨u, huY, rfl⟩)) (not_le.2 hR)

theorem hi_ins : (f ∘ γ) '' Hi ⊆ ins C r (f ∘ γ) := P.ring.far_in P.near_out

/-- **What is not over the outer part is inside the loop.** -/
theorem mem_ins {n : Sph} (h0 : n ∈ D₀) (ht : n ∉ (f ∘ γ) '' transverse) (ho : n ∉ Out f γ a b) : n ∈ ins C r (f ∘ γ) := by
  have go : IsOpen ((f ∘ γ) '' rect) := open_img rect_open (P.ring.fc.mono rect_sub) (P.ring.fi.mono rect_sub) P.ring.fm
  set Y := connectedComponentIn (D₀ \ (f ∘ γ) '' transverse) n with hY
  have hYs : Y ⊆ D₀ \ (f ∘ γ) '' transverse := connectedComponentIn_subset _ _
  have hYc : IsPreconnected Y := isPreconnected_connectedComponentIn
  have hnY : n ∈ Y := mem_connectedComponentIn ⟨h0, ht⟩
  have hYo : Disjoint Y (Out f γ a b) := by
    rw [disjoint_left]
    intro p hp hpo
    obtain ⟨q, hq, h1, h2⟩ := hYc _ _ P.out_open P.ocl_closed.isOpen_compl (fun q hq => by
      by_cases k : q ∈ Ocl f γ a b
      · exact Or.inl (P.ocl_D₀ k (hYs hq).1 (hYs hq).2)
      · exact Or.inr k) ⟨p, hp, hpo⟩ ⟨n, hnY, fun k => ho (P.ocl_D₀ k h0 ht)⟩
    exact h2 (out_ocl h1)
  have key := (side_or P.o₀ P.c₀ P.ring.fc P.ring.fi go (P.gate_D.trans P.sub₀) P.rail ⟨h0, ht⟩).resolve_left fun k =>
    disjoint_left.1 hYo (k ⟨_, mid_lo, rfl⟩) (P.lo_out ⟨_, mid_lo, rfl⟩)
  exact P.ring.sep hYc ((hYs.trans sdiff_subset).trans P.h₀) (disjoint_left.2 fun p hp => (hYs hp).2) (fun s u hu k => P.k₀ s u hu (hYs k).1)
    ⟨_, key ⟨_, mid_hi, rfl⟩, P.hi_ins ⟨_, mid_hi, rfl⟩⟩ hnY

/-! ### The clauses -/

/-- The far side. -/
theorem cap {Y : Set Sph} (hY : IsPreconnected Y) (hf : Y ⊆ half) (ho : Disjoint Y ((f ∘ γ) '' transverse)) (hC : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, C s u ∉ Y)
    (hm : (f ∘ γ) ⟨2, 1/2⟩ ∈ Y) : Y ⊆ ins C r (f ∘ γ) :=
  P.ring.sep hY hf ho (fun s u hu => hC s u ⟨hu.1, (P.ring.sub1 hu).2.le⟩) ⟨_, hm, P.hi_ins ⟨_, mid_hi, rfl⟩⟩

/-- The near side misses `N` in the domain. -/
theorem closes {Y : Set Sph} (hY : IsPreconnected Y) (hf : Y ⊆ half) (ho : Disjoint Y ((f ∘ γ) '' transverse)) (hC : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, C s u ∉ Y)
    (hm : (f ∘ γ) ⟨-2, 1/2⟩ ∈ Y) : Disjoint (Y ∩ D₀) N := by
  rw [disjoint_left]
  rintro n ⟨hn, h0⟩ hN
  have h1 := P.mem_ins h0 (disjoint_left.1 ho hn) fun k => disjoint_left.1 P.nD hN (P.out_sub k)
  exact P.near_out (P.ring.sep hY hf ho (fun s u hu => hC s u ⟨hu.1, (P.ring.sub1 hu).2.le⟩) ⟨n, hn, h1⟩ hm)

end Pic

end IGBlueprint.Lib.N11_4Tfe
