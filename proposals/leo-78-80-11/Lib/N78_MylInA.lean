import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_1FinGeo
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N77_5RayCode
import IGBlueprint.Lib.N77_5RayMeas
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N15_1Simple

/-! The second chord of an ordered pair does not leave the filled stub of the first chord
before its last visit to the interior of that stub. Deterministic. -/

/-! Taken over from the other group: `proposals/open-pieces/78.1/joined/J78/Inside.lean` (group-a/open-pieces), text and names unchanged. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open InteractingSLE.WangWu (jordanIn)

namespace W78.Inside

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

local notation "I" => unitInterval

/-! ### Two lines that run together share a piece -/

theorem line_embedding {f : ℝ → ℂ} (hf : ProperLine f) : IsClosedEmbedding f := by
  have hc : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
      cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · exact tendsto_atTop_mono (fun t => (neg_le_abs _).trans (Complex.abs_re_le_norm _))
        (tendsto_neg_atBot_atTop.comp hf.lo)
    · exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hf.hi
  exact .of_continuous_injective_isClosedMap hf.cont hf.inj
    (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, hc⟩).isClosedMap

theorem shared_pieces {f g : Passage} (hf : ProperLine f.pos) (hg : ProperLine g.pos)
    {σ₁ σ₂ : ℝ} (h12 : σ₁ < σ₂) (h : ∀ σ ∈ Icc σ₁ σ₂, g.pos σ ∈ range f.pos) :
    ∃ τ : ℝ → ℝ, InjOn τ (Icc σ₁ σ₂) ∧ ∀ y₁ ∈ Icc σ₁ σ₂, ∀ y₂ ∈ Icc σ₁ σ₂, y₁ ≠ y₂ →
      g.piece y₁ y₂ = f.piece (τ y₁) (τ y₂) := by
  set τ : ℝ → ℝ := fun σ => invFun f.pos (g.pos σ) with hτ
  have hfτ : ∀ σ ∈ Icc σ₁ σ₂, f.pos (τ σ) = g.pos σ := fun σ hσ => invFun_eq (h σ hσ)
  have hinj : InjOn τ (Icc σ₁ σ₂) := fun x hx y hy e => hg.inj (by
    rw [← hfτ x hx, ← hfτ y hy, e])
  have hcont : ContinuousOn τ (Icc σ₁ σ₂) := by
    rw [(line_embedding hf).isInducing.continuousOn_iff]
    exact hg.cont.continuousOn.congr hfτ
  have hmono := hcont.strictMonoOn_of_injOn_Icc' h12.le hinj
  refine ⟨τ, hinj, fun y₁ hy₁ y₂ hy₂ hne => ?_⟩
  set y : ℝ → ℝ := fun u => y₁ + (y₂ - y₁) * u with hy
  have hyJ : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ Icc σ₁ σ₂ := by
    intro u hu
    have := (convex_Icc σ₁ σ₂) hy₁ hy₂ (sub_nonneg.2 hu.2) hu.1 (by ring)
    have e : (1 - u) • y₁ + u • y₂ = y u := by
      simp only [hy, smul_eq_mul]; ring
    rwa [e] at this
  have hτne : τ y₂ - τ y₁ ≠ 0 := sub_ne_zero.2 fun e => hne (hinj hy₂ hy₁ e).symm
  set φ : ℝ → ℝ := fun u => (τ (y u) - τ y₁) / (τ y₂ - τ y₁) with hφ
  have hy0 : y 0 = y₁ := by simp [hy]
  have hy1 : y 1 = y₂ := by simp [hy]
  have hyc : Continuous y := by rw [hy]; fun_prop
  have hφc : ContinuousOn φ unitInterval :=
    ((hcont.comp hyc.continuousOn hyJ).sub continuousOn_const).div_const _
  have hφm : MonotoneOn φ unitInterval := by
    intro u hu v hv huv
    have hu' := hyJ u hu
    have hv' := hyJ v hv
    rcases lt_or_gt_of_ne hne with h12' | h12'
    · have hyuv : y u ≤ y v := by
        simp only [hy]; nlinarith
      rcases hmono with m | m
      · exact div_le_div_of_nonneg_right (sub_le_sub_right (m.monotoneOn hu' hv' hyuv) _)
          (sub_pos.2 (m hy₁ hy₂ h12')).le
      · exact div_le_div_of_nonpos_of_le (sub_neg.2 (m hy₁ hy₂ h12')).le
          (sub_le_sub_right (m.antitoneOn hu' hv' hyuv) _)
    · have hyuv : y v ≤ y u := by
        simp only [hy]; nlinarith
      rcases hmono with m | m
      · exact div_le_div_of_nonpos_of_le (sub_neg.2 (m hy₂ hy₁ h12')).le
          (sub_le_sub_right (m.monotoneOn hv' hu' hyuv) _)
      · exact div_le_div_of_nonneg_right (sub_le_sub_right (m.antitoneOn hv' hu' hyuv) _)
          (sub_pos.2 (m hy₂ hy₁ h12')).le
  have hφ0 : φ 0 = 0 := by simp [hφ, hy0]
  have hφ1 : φ 1 = 1 := by simp only [hφ, hy1]; exact div_self hτne
  have hφI : ∀ u ∈ unitInterval, φ u ∈ unitInterval := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [← hφ0]; exact hφm unitInterval.zero_mem hu hu.1
    · rw [← hφ1]; exact hφm hu unitInterval.one_mem hu.2
  set F : ℝ → Sph := fun v => pt (f.pos (τ y₁ + (τ y₂ - τ y₁) * v)) with hF
  have hFc : ContinuousOn F unitInterval :=
    (OnePoint.continuous_coe.comp (hf.cont.comp (by fun_prop))).continuousOn
  have key := IGBlueprint.Lib.N5_2.ofFun_comp hFc hφI hφc hφm hφ0 hφ1
  show Curve.ofFun (fun u => pt (g.pos (y₁ + (y₂ - y₁) * u))) = Curve.ofFun F
  rw [← key]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
  show pt (g.pos (y u)) = pt (f.pos (τ y₁ + (τ y₂ - τ y₁) * φ u))
  have e : τ y₁ + (τ y₂ - τ y₁) * φ u = τ (y u) := by
    simp only [hφ]; rw [mul_div_cancel₀ _ hτne]; ring
  rw [e, hfτ _ (hyJ u hu)]

theorem split_interval {S T : Set ℝ} (hS : IsClosed S) {σ₁ σ₂ : ℝ} (h : σ₁ < σ₂)
    (hU : Icc σ₁ σ₂ ⊆ S ∪ T) :
    ∃ τ₁ τ₂, τ₁ < τ₂ ∧ Icc τ₁ τ₂ ⊆ Icc σ₁ σ₂ ∧ (Icc τ₁ τ₂ ⊆ S ∨ Icc τ₁ τ₂ ⊆ T) := by
  by_cases hc : Ioo σ₁ σ₂ ⊆ S
  · refine ⟨σ₁, σ₂, h, subset_rfl, Or.inl ?_⟩
    rw [← closure_Ioo h.ne]
    exact closure_minimal hc hS
  · obtain ⟨x, hx, hxS⟩ := not_subset.1 hc
    have hn : Sᶜ ∩ Ioo σ₁ σ₂ ∈ 𝓝 x :=
      inter_mem (hS.isOpen_compl.mem_nhds hxS) (isOpen_Ioo.mem_nhds hx)
    obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
    rw [Real.closedBall_eq_Icc] at hb
    refine ⟨x - ε, x + ε, by linarith, fun z hz => Ioo_subset_Icc_self (hb hz).2, Or.inr fun z hz => ?_⟩
    exact (hU (Ioo_subset_Icc_self (hb hz).2)).resolve_left (hb hz).1

/-! ### The sides of the three lines -/

theorem closure_up {f : ℝ → ℂ} (hf : ProperLine f) : closure (upSet f) ⊆ upSet f ∪ range f := by
  obtain ⟨-, hD, hdis, hcov, -⟩ := hf.sides
  intro z hz
  have hzD : z ∉ downSet f := fun h => by
    obtain ⟨w, hwD, hwU⟩ := mem_closure_iff.1 hz _ hD h
    exact disjoint_left.1 hdis hwU hwD
  by_cases hr : z ∈ range f
  · exact Or.inr hr
  · have : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact hr
    exact Or.inl (this.resolve_right hzD)

theorem closure_down {f : ℝ → ℂ} (hf : ProperLine f) :
    closure (downSet f) ⊆ downSet f ∪ range f := by
  obtain ⟨hU, -, hdis, hcov, -⟩ := hf.sides
  intro z hz
  have hzU : z ∉ upSet f := fun h => by
    obtain ⟨w, hwU, hwD⟩ := mem_closure_iff.1 hz _ hU h
    exact disjoint_left.1 hdis hwU hwD
  by_cases hr : z ∈ range f
  · exact Or.inr hr
  · have : z ∈ upSet f ∪ downSet f := by rw [hcov]; exact hr
    exact Or.inl (this.resolve_left hzU)

theorem closure_both {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hu : z ∈ closure (upSet f))
    (hd : z ∈ closure (downSet f)) : z ∈ range f := by
  obtain ⟨-, -, hdis, -⟩ := hf.sides
  rcases closure_up hf hu with h | h
  · rcases closure_down hf hd with h' | h'
    · exact absurd h' (disjoint_left.1 hdis h)
    · exact h'
  · exact h

theorem sub_up {f : ℝ → ℂ} (hf : ProperLine f) : range f ⊆ closure (upSet f) :=
  fun _ hz => (hf.sides'.2.2.2.2.2.2.2.2 hz).1

theorem sub_down {f : ℝ → ℂ} (hf : ProperLine f) : range f ⊆ closure (downSet f) :=
  fun _ hz => (hf.sides'.2.2.2.2.2.2.2.2 hz).2

/-- What is used of the order of the lines `a`, `b`, `c`. -/
structure Three (a b c : Passage) : Prop where
  ha : ProperLine a.pos
  hb : ProperLine b.pos
  hc : ProperLine c.pos
  aI : a.I = univ
  bI : b.I = univ
  cI : c.I = univ
  shift : c.pos = IGBlueprint.deck 1 ∘ a.pos
  ab : a.lower b
  bc : b.lower c
  nab : ¬a.sharedAny b
  nbc : ¬b.sharedAny c

/-- The second line does not stay on the two walls. -/
theorem b_in_gap {a b c : Passage} (h : Three a b c) {σ₁ σ₂ : ℝ} (h12 : σ₁ < σ₂) :
    ∃ σ ∈ Icc σ₁ σ₂, b.pos σ ∈ Gap a.pos c.pos := by
  by_contra hn
  push Not at hn
  have hU : Icc σ₁ σ₂ ⊆ b.pos ⁻¹' range a.pos ∪ b.pos ⁻¹' range c.pos := by
    intro σ hσ
    by_contra hh
    rw [mem_union, not_or] at hh
    have h1 : b.pos σ ∈ upSet a.pos :=
      (closure_up h.ha (h.ab.2.2.2 (mem_range_self σ))).resolve_right hh.1
    have h2 : b.pos σ ∈ downSet c.pos :=
      (closure_down h.hc (h.bc.2.2.1 (mem_range_self σ))).resolve_right hh.2
    exact hn σ hσ ⟨h1, h2⟩
  obtain ⟨τ₁, τ₂, h12', -, hor⟩ :=
    split_interval ((line_embedding h.ha).isClosed_range.preimage h.hb.cont) h12 hU
  have m1 : τ₁ ∈ Icc τ₁ τ₂ := left_mem_Icc.2 h12'.le
  have m2 : τ₂ ∈ Icc τ₁ τ₂ := right_mem_Icc.2 h12'.le
  rcases hor with hsub | hsub
  · obtain ⟨τ, hinj, hp⟩ := shared_pieces (f := a) (g := b) h.ha h.hb h12' fun σ hσ => hsub hσ
    have hne : τ τ₁ ≠ τ τ₂ := fun e => h12'.ne (hinj m1 m2 e)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h.nab ⟨τ τ₁, by simp [h.aI], τ τ₂, by simp [h.aI], τ₁, by simp [h.bI], τ₂,
        by simp [h.bI], hlt, h12'.ne, (hp τ₁ m1 τ₂ m2 h12'.ne).symm⟩
    · exact h.nab ⟨τ τ₂, by simp [h.aI], τ τ₁, by simp [h.aI], τ₂, by simp [h.bI], τ₁,
        by simp [h.bI], hlt, h12'.ne', (hp τ₂ m2 τ₁ m1 h12'.ne').symm⟩
  · obtain ⟨τ, hinj, hp⟩ := shared_pieces (f := c) (g := b) h.hc h.hb h12' fun σ hσ => hsub hσ
    have hne : τ τ₁ ≠ τ τ₂ := fun e => h12'.ne (hinj m1 m2 e)
    exact h.nbc ⟨τ₁, by simp [h.bI], τ₂, by simp [h.bI], τ τ₁, by simp [h.cI], τ τ₂,
      by simp [h.cI], h12', hne, hp τ₁ m1 τ₂ m2 h12'.ne⟩

/-- Every interval of the first line has a time which is not on the two neighbouring walls. -/
theorem a_single {a b c : Passage} (h : Three a b c) {σ₁ σ₂ : ℝ}
    (h12 : σ₁ < σ₂) : ∃ σ ∈ Icc σ₁ σ₂, a.pos σ ∉ range c.pos ∧ c.pos σ ∉ range a.pos := by
  by_contra hn
  push Not at hn
  have hU : Icc σ₁ σ₂ ⊆ a.pos ⁻¹' range c.pos ∪ c.pos ⁻¹' range a.pos := by
    intro σ hσ
    by_cases h1 : a.pos σ ∈ range c.pos
    · exact Or.inl h1
    · exact Or.inr (hn σ hσ h1)
  obtain ⟨τ₁, τ₂, h12', -, hor⟩ :=
    split_interval ((line_embedding h.hc).isClosed_range.preimage h.ha.cont) h12 hU
  have m1 : τ₁ ∈ Icc τ₁ τ₂ := left_mem_Icc.2 h12'.le
  have m2 : τ₂ ∈ Icc τ₁ τ₂ := right_mem_Icc.2 h12'.le
  rcases hor with hsub | hsub
  · have hin : ∀ σ ∈ Icc τ₁ τ₂, a.pos σ ∈ range b.pos := fun σ hσ =>
      closure_both h.hb (h.bc.2.2.2 (hsub hσ)) (h.ab.2.2.1 (mem_range_self σ))
    obtain ⟨τ, hinj, hp⟩ := shared_pieces (f := b) (g := a) h.hb h.ha h12' hin
    have hne : τ τ₁ ≠ τ τ₂ := fun e => h12'.ne (hinj m1 m2 e)
    exact h.nab ⟨τ₁, by simp [h.aI], τ₂, by simp [h.aI], τ τ₁, by simp [h.bI], τ τ₂,
      by simp [h.bI], h12', hne, hp τ₁ m1 τ₂ m2 h12'.ne⟩
  · have hin : ∀ σ ∈ Icc τ₁ τ₂, c.pos σ ∈ range b.pos := fun σ hσ =>
      closure_both h.hb (h.bc.2.2.2 (mem_range_self σ)) (h.ab.2.2.1 (hsub hσ))
    obtain ⟨τ, hinj, hp⟩ := shared_pieces (f := b) (g := c) h.hb h.hc h12' hin
    have hne : τ τ₁ ≠ τ τ₂ := fun e => h12'.ne (hinj m1 m2 e)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h.nbc ⟨τ τ₁, by simp [h.bI], τ τ₂, by simp [h.bI], τ₁, by simp [h.cI], τ₂,
        by simp [h.cI], hlt, h12'.ne, (hp τ₁ m1 τ₂ m2 h12'.ne).symm⟩
    · exact h.nbc ⟨τ τ₂, by simp [h.bI], τ τ₁, by simp [h.bI], τ₂, by simp [h.cI], τ₁,
        by simp [h.cI], hlt, h12'.ne', (hp τ₂ m2 τ₁ m1 h12'.ne').symm⟩

/-! ### Curves run along a given path -/

theorem clocked {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hne : F 1 ≠ F 0) :
    ∃ φ : I → I, Continuous φ ∧ Monotone φ ∧ φ 0 = 0 ∧ Surjective φ ∧
      ∀ u : I, (Curve.ofFun F).run (φ u) = F u := by
  set R : RawCurve := IGBlueprint.Lib.N5_2.rawOf F with hR
  have hRF : ∀ u : I, R u = F u := IGBlueprint.Lib.N1_2.ofFun_spec hF
  have hL : 0 < Curve.clock R 1 := by
    refine IGBlueprint.Lib.N6_3.clock_pos_of_ne (u := 1) ?_
    rw [hRF, hRF]; exact hne
  exact ⟨IGBlueprint.Lib.N4_3Rep.Phi R, IGBlueprint.Lib.N4_3Rep.Phi_continuous R,
    IGBlueprint.Lib.N4_3Rep.Phi_mono R, IGBlueprint.Lib.N4_3Rep.Phi_zero R hL,
    IGBlueprint.Lib.N4_3Rep.Phi_surj R hL, fun u => IGBlueprint.Lib.N5_2.run_Phi hF hL u⟩

/-- The chord drawn by a lift, on the parameter of the packed line. -/
def draw (a : Passage) (u : ℝ) : Sph := expPacked (pt (lineArc a.pos u))

theorem lineArc_packed (f : ℝ → ℂ) (u : ℝ) :
    pt (lineArc f u) ∈ ({pt (-1)} ∪ {pt 1}) ∪ packed '' (univ : Set ℂ) := by
  unfold lineArc
  split_ifs
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨_, mem_univ _, packed_eq _⟩

theorem draw_cont {a : Passage} (ha : ProperLine a.pos) : ContinuousOn (draw a) unitInterval :=
  (IGBlueprint.Lib.N34_3.continuousOn_expPacked_gap univ).comp
    (OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn ha))
    fun u _ => lineArc_packed a.pos u

theorem draw_zero (a : Passage) : draw a 0 = pt 0 := by
  unfold draw
  rw [lineArc_zero]
  exact IGBlueprint.Lib.N34_3.expPacked_neg_one

theorem draw_one (a : Passage) : draw a 1 = pole := by
  unfold draw
  rw [lineArc_one]
  exact IGBlueprint.Lib.N34_3.expPacked_one

theorem draw_mid (a : Passage) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    draw a u = pt (Complex.exp (a.pos (lt u))) := by
  unfold draw
  have e : lineArc a.pos u = pk (a.pos (lt u)) := by
    unfold lineArc
    rw [if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
  rw [e, ← packed_eq]
  exact IGBlueprint.Lib.N34_3.expPacked_packed_gap _

theorem map_eq {a : Passage} (ha : ProperLine a.pos) {A : Curve}
    (h : a.packedLine.map expPacked = A) : A = Curve.ofFun (draw a) := by
  set L : ℝ → Sph := fun u => pt (lineArc a.pos u) with hL
  have hLc : ContinuousOn L unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn ha)
  have hP : a.packedLine = Curve.ofFun L := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun u _ => ?_
    show _ = pt (lineArc a.pos u)
    unfold lineArc
    split_ifs <;> rfl
  have hne : L 1 ≠ L 0 := by
    simp only [hL, lineArc_one, lineArc_zero]
    intro e
    have := OnePoint.coe_injective e
    norm_num at this
  obtain ⟨φ, hφc, hφm, hφ0, hφs, hrun⟩ := clocked hLc hne
  set P := Curve.ofFun L with hPdef
  set F : ℝ → Sph := fun x => expPacked (P.run x) with hF
  have hPmem : ∀ x ∈ unitInterval, P.run x ∈ ({pt (-1)} ∪ {pt 1}) ∪ packed '' (univ : Set ℂ) := by
    intro x hx
    obtain ⟨u, hu⟩ := hφs ⟨x, hx⟩
    have : P.run x = L u := by rw [← hrun u, hu]
    rw [this]; exact lineArc_packed _ _
  have hPc : Continuous P.run := IGBlueprint.Lib.N17_2Window.continuous_run P
  have hFc : ContinuousOn F unitInterval :=
    (IGBlueprint.Lib.N34_3.continuousOn_expPacked_gap univ).comp hPc.continuousOn hPmem
  set ψ : ℝ → ℝ := fun x => (φ (projIcc 0 1 zero_le_one x) : ℝ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp (hφc.comp continuous_projIcc)
  have hψm : Monotone ψ := fun x y hxy => hφm (monotone_projIcc zero_le_one hxy)
  have hψ0 : ψ 0 = 0 := by
    simp only [hψ, projIcc_left]
    exact congrArg Subtype.val hφ0
  have hψ1 : ψ 1 = 1 := by
    obtain ⟨u, hu⟩ := hφs 1
    have h2 := hφm (show u ≤ (1 : I) from u.2.2)
    rw [hu] at h2
    have h1 : φ 1 = 1 := le_antisymm (φ 1).2.2 h2
    simp only [hψ, projIcc_right]
    exact congrArg Subtype.val h1
  have key := IGBlueprint.Lib.N5_2.ofFun_comp hFc (φ := ψ) (fun x _ => (φ _).2) hψc.continuousOn
    (hψm.monotoneOn _) hψ0 hψ1
  have e : Curve.ofFun (F ∘ ψ) = Curve.ofFun (draw a) := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
    show expPacked (P.run (ψ u)) = draw a u
    have : ψ u = φ ⟨u, hu⟩ := by simp only [hψ, projIcc_of_mem _ hu]
    rw [this, hrun]
    rfl
  rw [← e, key, ← h, hP]
  rfl

/-! ### Lenses -/

theorem room_eq (l : Lens) : expPacked '' l.room = pt '' (Complex.exp '' points l.dom) := by
  show expPacked '' (packed '' points l.dom) = _
  rw [image_image, image_image]
  exact image_congr fun z _ => IGBlueprint.Lib.N34_3.expPacked_packed_gap z

/-- The time at which a crossing curve is in a lens. -/
theorem visit {b : Passage} (hb : ProperLine b.pos) {l : Lens} (h : l.crosses b.packedLine)
    (hne : l.entry ≠ l.exit) :
    ∃ β₀ ∈ Icc (0 : ℝ) 1, ∃ β₁ ∈ Icc (0 : ℝ) 1, l.entry = pt (lineArc b.pos β₀) ∧
      l.exit = pt (lineArc b.pos β₁) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, pt (lineArc b.pos v) ∈ closure l.room → v ∈ Icc β₀ β₁ := by
  obtain ⟨⟨h0, h1, hle⟩, htr, -⟩ := h
  obtain ⟨β₀, hβ₀, e0⟩ := packed_point hb h0
  obtain ⟨β₁, hβ₁, e1⟩ := packed_point hb h1
  have hβ : β₀ ≤ β₁ := (precedes_iff hb hβ₀ hβ₁).1 (e0 ▸ e1 ▸ ⟨h0, h1, hle⟩)
  have hβ' : β₀ < β₁ := lt_of_le_of_ne hβ fun e => hne (by rw [e0, e1, e])
  refine ⟨β₀, hβ₀, β₁, hβ₁, e0, e1, fun v hv hm => ?_⟩
  have hmem : pt (lineArc b.pos v) ∈ b.packedLine.trace := by
    rw [packed_trace hb]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have : pt (lineArc b.pos v) ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [htr]; exact ⟨hmem, hm⟩
  rw [e0, e1, (between_eq hb hβ₀ hβ₁ hβ').1] at this
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := this
  have hwI : w ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hβ₀.1 hβ₁.2 hw
  rw [← lineArc_injOn hb hwI hv (OnePoint.coe_injective e)]
  exact hw

theorem cells_apart {f g : ℝ → ℂ} (hg : ProperLine g) {s₀ s₁ t₀ t₁ r₀ r₁ q₀ q₁ : ℝ}
    (h : Cell f g s₀ s₁ t₀ t₁) (k : Cell f g r₀ r₁ q₀ q₁) :
    r₁ ≤ s₀ ∨ s₁ ≤ r₀ ∨ (s₀ = r₀ ∧ s₁ = r₁ ∧ t₀ = q₀ ∧ t₁ = q₁) := by
  rcases le_or_gt r₁ s₀ with h1 | h1
  · exact Or.inl h1
  rcases le_or_gt s₁ r₀ with h2 | h2
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have a1 : r₀ ∉ Ioo s₀ s₁ := fun m => h.free _ m _ k.t0I k.opening
  have a2 : r₁ ∉ Ioo s₀ s₁ := fun m => h.free _ m _ k.t1I k.closing
  have a3 : s₀ ∉ Ioo r₀ r₁ := fun m => k.free _ m _ h.t0I h.opening
  have a4 : s₁ ∉ Ioo r₀ r₁ := fun m => k.free _ m _ h.t1I h.closing
  have b1 : s₁ ≤ r₁ := not_lt.1 fun c => a2 ⟨h1, c⟩
  have b2 : r₁ ≤ s₁ := not_lt.1 fun c => a4 ⟨h2, c⟩
  have b3 : r₀ ≤ s₀ := not_lt.1 fun c => a1 ⟨c, h2⟩
  have b4 : s₀ ≤ r₀ := not_lt.1 fun c => a3 ⟨c, h1⟩
  have es : s₀ = r₀ := le_antisymm b4 b3
  have et : s₁ = r₁ := le_antisymm b1 b2
  refine ⟨es, et, ?_, ?_⟩
  · exact lineArc_injOn hg h.t0I k.t0I (by rw [← h.opening, ← k.opening, es])
  · exact lineArc_injOn hg h.t1I k.t1I (by rw [← h.closing, ← k.closing, et])

/-! ### The theorem -/

theorem translate_zero (a : Passage) : a.translate 0 = a := by
  have : IGBlueprint.deck 0 ∘ a.pos = a.pos := by
    funext t; simp [IGBlueprint.deck]
  unfold Passage.translate
  rw [this]

theorem inside (x : DirectedPair) (a b : Passage) (s : ℝ) (hg : stubGeometry x.1)
    (ox : orderedLifts a b x) :
    ∀ t ∈ Icc (0 : ℝ) (sSup {t | t ∈ unitInterval ∧
        x.2.run t ∈ interior (stubHull (orderedPrefix x.1 s))}),
      x.2.run t ∈ stubHull (orderedPrefix x.1 s) := by
  set A := orderedPrefix x.1 s with hA
  set U := connectedComponentIn A.traceᶜ pole with hUdef
  obtain ⟨hal, hbl, hord3⟩ := ox
  have h3 := hord3 0
  simp only [translate_zero, zero_add] at h3
  obtain ⟨hab, hbc, nab, nbc, hpart⟩ := h3
  set c := a.translate 1 with hcdef
  obtain ⟨⟨aI, ac, ai, alo, ahi⟩, hap⟩ := hal
  obtain ⟨⟨bI, bc', bi, blo, bhi⟩, hbp⟩ := hbl
  have ha : ProperLine a.pos := ⟨ac, ai, alo, ahi⟩
  have hb : ProperLine b.pos := ⟨bc', bi, blo, bhi⟩
  have hshift : c.pos = IGBlueprint.deck 1 ∘ a.pos := rfl
  have hcline : ProperLine c.pos := hshift ▸ IGBlueprint.Lib.N29_2.properLine_deck ha 1
  have cI : c.I = univ := aI
  have h3' : Three a b c := ⟨ha, hb, hcline, aI, bI, cI, hshift, hab, hbc, nab, nbc⟩
  obtain ⟨-, -, -, hbij, hcomp, hcross, hprec⟩ := hpart
  -- the two chords
  have hp : x.1 = Curve.ofFun (draw a) := map_eq ha hap
  have hq : x.2 = Curve.ofFun (draw b) := map_eq hb hbp
  have hne : ∀ d : Passage, draw d 1 ≠ draw d 0 := fun d => by
    rw [draw_one, draw_zero]; exact OnePoint.infty_ne_coe 0
  obtain ⟨φ, hφc, hφm, hφ0, hφs, hrunp⟩ := clocked (draw_cont ha) (hne a)
  obtain ⟨ψ, hψc, hψm, hψ0, hψs, hrunq⟩ := clocked (draw_cont hb) (hne b)
  rw [← hp] at hrunp
  rw [← hq] at hrunq
  -- the prefix is an initial part of the first chord
  obtain ⟨T, hTI, hT⟩ := IGBlueprint.Lib.N77_5RayMeas.prefix_nonempty hg s
  replace hT : x.1.part 0 T = A := hT
  have htrA : A.trace = x.1.run '' Icc 0 T := by
    rw [← hT]; exact IGBlueprint.Lib.N15_1.trace_part _ le_rfl hTI.1 hTI.2
  have hcl : x.1.run '' Icc T 1 ⊆ closure U := by
    have hmem : T ∈ {t | t ∈ unitInterval ∧ x.1.part 0 t = (coordinateRay x.1).prefixTo s} :=
      ⟨hTI, hT⟩
    have hle : (coordinateRay x.1).capTime x.1 s ≤ T := csInf_le ⟨0, fun t ht => ht.1.1⟩ hmem
    exact (image_mono (Icc_subset_Icc hle le_rfl)).trans (hg.2.2.1 s)
  have hptrace : ∀ u ∈ unitInterval, draw a u ∈ A.trace ∪ closure U := by
    intro u hu
    have e : draw a u = x.1.run (φ ⟨u, hu⟩) := (hrunp ⟨u, hu⟩).symm
    rcases le_total (φ ⟨u, hu⟩ : ℝ) T with h | h
    · exact Or.inl (by rw [htrA, e]; exact mem_image_of_mem _ ⟨(φ _).2.1, h⟩)
    · exact Or.inr (hcl (by rw [e]; exact mem_image_of_mem _ ⟨h, (φ _).2.2⟩))
  set K : Set I := {u | (φ u : ℝ) ≤ T} with hK
  have hKc : IsClosed K := isClosed_le (continuous_subtype_val.comp hφc) continuous_const
  have hKne : K.Nonempty := ⟨0, by
    show (φ 0 : ℝ) ≤ T
    rw [hφ0]; exact hTI.1⟩
  obtain ⟨um, humK, hum⟩ := hKc.isCompact.exists_isGreatest hKne
  have hpre : ∀ u ∈ unitInterval, u ≤ (um : ℝ) → draw a u ∈ A.trace := by
    intro u hu hle
    have h1 : (φ ⟨u, hu⟩ : ℝ) ≤ T :=
      le_trans (show (φ ⟨u, hu⟩ : ℝ) ≤ φ um from hφm (show (⟨u, hu⟩ : I) ≤ um from hle)) humK
    rw [htrA, ← hrunp ⟨u, hu⟩]
    exact mem_image_of_mem _ ⟨(φ _).2.1, h1⟩
  have hfirst : ∀ u ∈ unitInterval, draw a u ∈ A.trace →
      (∀ u' ∈ unitInterval, draw a u' = draw a u → u' = u) → u ≤ (um : ℝ) := by
    intro u hu hm huniq
    rw [htrA] at hm
    obtain ⟨r, hr, e⟩ := hm
    have hrI : r ∈ unitInterval := ⟨hr.1, hr.2.trans hTI.2⟩
    obtain ⟨w, hw⟩ := hφs ⟨r, hrI⟩
    have e' : draw a w = draw a u := by rw [← hrunp w, hw]; exact e
    have hwK : w ∈ K := by
      show (φ w : ℝ) ≤ T
      rw [hw]; exact hr.2
    rw [← huniq w w.2 e']
    exact hum hwK
  have hpt0 : pt 0 ∈ A.trace := draw_zero a ▸ hpre 0 unitInterval.zero_mem um.2.1
  -- topology of the exterior
  have hAc : IsClosed A.trace := by
    rw [htrA]
    have : Continuous x.1.run := IGBlueprint.Lib.N17_2Window.continuous_run _
    exact (isCompact_Icc.image this).isClosed
  have hUo : IsOpen U := hAc.isOpen_compl.connectedComponentIn
  have hUsub : U ⊆ A.traceᶜ := connectedComponentIn_subset _ _
  intro t ht
  show x.2.run t ∈ Uᶜ
  intro htU
  have hpole : pole ∈ U := by
    have : (connectedComponentIn A.traceᶜ pole).Nonempty := ⟨_, htU⟩
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 this)
  have hint : interior (stubHull A) = (closure U)ᶜ := interior_compl
  have hqc : Continuous x.2.run := IGBlueprint.Lib.N17_2Window.continuous_run _
  -- a later time outside the closure of the exterior
  set S := {t | t ∈ unitInterval ∧ x.2.run t ∈ interior (stubHull A)} with hS
  have hSbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hlater : ∃ t' ∈ S, t < t' := by
    rcases S.eq_empty_or_nonempty with he | hne'
    · exfalso
      rw [he, Real.sSup_empty] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      have : x.2.run t = pt 0 := by
        have h0 := hrunq 0
        rw [hψ0] at h0
        rw [ht0]
        exact h0.trans (draw_zero b)
      exact hUsub htU (this ▸ hpt0)
    · refine exists_lt_of_lt_csSup hne' (lt_of_le_of_ne ht.2 fun e => ?_)
      have hmem : t ∈ closure S := by rw [e]; exact csSup_mem_closure hne' hSbdd
      obtain ⟨r, hrU, hrS⟩ := mem_closure_iff.1 hmem _ (hUo.preimage hqc) htU
      have h2 := hrS.2
      rw [hint] at h2
      exact h2 (subset_closure hrU)
  obtain ⟨t', ht'S, htt'⟩ := hlater
  have ht'U : x.2.run t' ∉ closure U := by
    have h2 := ht'S.2
    rwa [hint] at h2
  have htI : t ∈ unitInterval := ⟨ht.1, htt'.le.trans ht'S.1.2⟩
  obtain ⟨v₀, hv₀⟩ := hψs ⟨t, htI⟩
  obtain ⟨v₀', hv₀'⟩ := hψs ⟨t', ht'S.1⟩
  have hv0U : draw b v₀ ∈ U := by rw [← hrunq v₀, hv₀]; exact htU
  have hv0U' : draw b v₀' ∉ closure U := by rw [← hrunq v₀', hv₀']; exact ht'U
  have hvv : (v₀ : ℝ) < v₀' := by
    refine lt_of_not_ge fun h => ?_
    have := hψm (show v₀' ≤ v₀ from h)
    rw [hv₀, hv₀'] at this
    exact not_le.2 htt' this
  have h00 : (v₀ : ℝ) ≠ 0 := fun h => by
    rw [h, draw_zero] at hv0U; exact hUsub hv0U hpt0
  have h11 : (v₀' : ℝ) ≠ 1 := fun h => by
    rw [h, draw_one] at hv0U'; exact hv0U' (subset_closure hpole)
  have h0lt : (0 : ℝ) < v₀ := lt_of_le_of_ne v₀.2.1 h00.symm
  have h1lt : (v₀' : ℝ) < 1 := lt_of_le_of_ne v₀'.2.2 h11
  -- move both times off the walls
  have pick : ∀ (W : Set Sph), IsOpen W → ∀ v : ℝ, v ∈ Ioo (0 : ℝ) 1 → draw b v ∈ W → ∀ ε > 0,
      ∃ w ∈ Ioo (0 : ℝ) 1, |w - v| < ε ∧ draw b w ∈ W ∧ b.pos (lt w) ∈ Gap a.pos c.pos := by
    intro W hW v hv hvW ε hε
    have hn : Ioo (0 : ℝ) 1 ∩ draw b ⁻¹' W ∩ Ioo (v - ε) (v + ε) ∈ 𝓝 v := by
      refine inter_mem (inter_mem (isOpen_Ioo.mem_nhds hv) ?_)
        (Ioo_mem_nhds (by linarith) (by linarith))
      exact ((draw_cont hb).continuousAt (Icc_mem_nhds hv.1 hv.2)).preimage_mem_nhds
        (hW.mem_nhds hvW)
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
    rw [Real.closedBall_eq_Icc] at hsub
    have hl : v - δ ∈ Icc (v - δ) (v + δ) := left_mem_Icc.2 (by linarith)
    have hr : v + δ ∈ Icc (v - δ) (v + δ) := right_mem_Icc.2 (by linarith)
    have hl01 := (hsub hl).1.1
    have hr01 := (hsub hr).1.1
    obtain ⟨σ, hσ, hgap⟩ := b_in_gap h3' (lt_strictMono hl01 hr01 (by linarith))
    obtain ⟨w, hw, hwσ⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ
    have hwm : w ∈ Icc (v - δ) (v + δ) := by
      constructor
      · exact (lt_strictMono.le_iff_le hl01 hw).1 (hwσ.symm ▸ hσ.1)
      · exact (lt_strictMono.le_iff_le hw hr01).1 (hwσ.symm ▸ hσ.2)
    have := hsub hwm
    refine ⟨w, hw, ?_, this.1.2, hwσ.symm ▸ hgap⟩
    rw [abs_lt]
    exact ⟨by linarith [this.2.1], by linarith [this.2.2]⟩
  have hε : 0 < ((v₀' : ℝ) - v₀) / 2 := by linarith
  obtain ⟨v, hv, hvn, hvU, hvg⟩ :=
    pick U hUo v₀ ⟨h0lt, hvv.trans h1lt⟩ hv0U _ hε
  obtain ⟨v', hv', hvn', hvU', hvg'⟩ :=
    pick (closure U)ᶜ isClosed_closure.isOpen_compl v₀' ⟨h0lt.trans hvv, h1lt⟩ hv0U' _ hε
  have hvv' : v < v' := by
    rw [abs_lt] at hvn hvn'
    linarith [hvn.2, hvn'.1]
  -- the two lenses
  set w := b.pos (lt v) with hwdef
  set w' := b.pos (lt v') with hwdef'
  have hgapo : IsOpen (Gap a.pos c.pos) := ha.sides.1.inter hcline.sides.2.1
  set W₀ := connectedComponentIn (Gap a.pos c.pos) w with hW₀
  set W₁ := connectedComponentIn (Gap a.pos c.pos) w' with hW₁
  obtain ⟨-, l₀, hl₀, hd₀⟩ := hcomp W₀ ⟨w, hvg, rfl⟩
  obtain ⟨-, l, hl, hd⟩ := hcomp W₁ ⟨w', hvg', rfl⟩
  have hac : Below a.pos c.pos := ⟨hab.1.trans hbc.1, hbc.2.1.trans hab.2.1⟩
  obtain ⟨r₀, r₁, q₀, q₁, k, ke, kx, kr⟩ := cell_of_incident ha hshift hac hl₀
  obtain ⟨s₀, s₁, t₀, t₁, m, me, mx, mr⟩ := cell_of_incident ha hshift hac hl
  have hwW : w ∈ W₀ := mem_connectedComponentIn hvg
  have hwW' : w' ∈ W₁ := mem_connectedComponentIn hvg'
  -- the exponential of a lens avoids the first chord
  have hopen : ∀ z, IsOpen (pt '' (Complex.exp '' connectedComponentIn (Gap a.pos c.pos) z)) :=
    fun z => OnePoint.isOpenEmbedding_coe.isOpenMap _
      (Complex.isOpenMap_exp _ hgapo.connectedComponentIn)
  have hpre' : ∀ z ∈ Gap a.pos c.pos,
      IsPreconnected (pt '' (Complex.exp '' connectedComponentIn (Gap a.pos c.pos) z)) :=
    fun z _ => (isPreconnected_connectedComponentIn.image _ Complex.continuous_exp.continuousOn).image
      _ OnePoint.continuous_coe.continuousOn
  have havoid : ∀ z, pt '' (Complex.exp '' connectedComponentIn (Gap a.pos c.pos) z) ⊆ A.traceᶜ := by
    rintro z _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hmem
    have hslit : Complex.exp y ∈ a.slitRegion :=
      hbij.mapsTo (connectedComponentIn_subset _ _ hy)
    rw [htrA] at hmem
    obtain ⟨r, hr, e⟩ := hmem
    have hrI : r ∈ unitInterval := ⟨hr.1, hr.2.trans hTI.2⟩
    obtain ⟨u, hu⟩ := hφs ⟨r, hrI⟩
    have e' : draw a u = pt (Complex.exp y) := by rw [← hrunp u, hu]; exact e
    rcases eq_or_lt_of_le u.2.1 with h | h
    · rw [← h, draw_zero] at e'
      exact hslit (Or.inl (OnePoint.coe_injective e').symm)
    rcases eq_or_lt_of_le u.2.2 with h' | h'
    · rw [h', draw_one] at e'
      exact OnePoint.infty_ne_coe _ e'
    · rw [draw_mid a ⟨h, h'⟩] at e'
      exact hslit (Or.inr ⟨_, mem_range_self _, OnePoint.coe_injective e'⟩)
  have hHv : draw b v ∈ pt '' (Complex.exp '' W₀) := by
    rw [draw_mid b hv]; exact mem_image_of_mem _ (mem_image_of_mem _ hwW)
  have hHv' : draw b v' ∈ pt '' (Complex.exp '' W₁) := by
    rw [draw_mid b hv']; exact mem_image_of_mem _ (mem_image_of_mem _ hwW')
  have hW01 : W₀ ≠ W₁ := by
    intro e
    have h1 : pt '' (Complex.exp '' W₀) ⊆ U := by
      have := (hpre' w hvg).subset_connectedComponentIn hHv (havoid w)
      rwa [← connectedComponentIn_eq hvU] at this
    exact hvU' (subset_closure (h1 (e ▸ hHv')))
  -- the closure of the exponential of a lens
  have hbound : ∀ (l : Lens) (z : ℂ) (p₀ p₁ p₂ p₃ : ℝ), Cell a.pos c.pos p₀ p₁ p₂ p₃ →
      l.room = pt '' jordanIn (loop a.pos c.pos p₀ p₁ p₂ p₃) →
      points l.dom = connectedComponentIn (Gap a.pos c.pos) z →
      closure (pt '' (Complex.exp '' connectedComponentIn (Gap a.pos c.pos) z)) ⊆
        pt '' (Complex.exp '' connectedComponentIn (Gap a.pos c.pos) z) ∪
          (draw a '' Icc p₀ p₁ ∪ draw a '' Icc p₂ p₃) ∧
      draw a '' Icc p₀ p₁ ∪ draw a '' Icc p₂ p₃ ⊆
        closure (pt '' (Complex.exp '' connectedComponentIn (Gap a.pos c.pos) z)) := by
    intro l z p₀ p₁ p₂ p₃ n nr nd
    have hJ := n.jordan ha hcline
    have hclJ := InteractingSLE.WangWu.closure_jordanIn hJ
    have hbd := InteractingSLE.WangWu.isBounded_jordanIn hJ
    have hcr : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos p₀ p₁ p₂ p₃)) := by
      rw [nr, closure_pt_image hbd]
    have hsub : closure l.room ⊆ ({pt (-1)} ∪ {pt 1}) ∪ packed '' (univ : Set ℂ) := by
      rw [hcr, hclJ]
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y ∈ Diam ∪ {1, -1} := by
        rcases hy with hy | hy
        · exact Or.inl (n.inside_Diam hy)
        · exact n.loop_sub hy
      rcases hy' with hy' | hy'
      · rw [← range_pk] at hy'
        obtain ⟨y₀, rfl⟩ := hy'
        exact Or.inr ⟨y₀, mem_univ _, packed_eq _⟩
      · rcases hy' with rfl | rfl
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl rfl)
    have hcont : ContinuousOn expPacked (closure l.room) :=
      (IGBlueprint.Lib.N34_3.continuousOn_expPacked_gap univ).mono hsub
    have himg : expPacked '' l.room = pt '' (Complex.exp '' connectedComponentIn (Gap a.pos c.pos) z) := by
      rw [room_eq, nd]
    have hwall : expPacked '' (pt '' loop a.pos c.pos p₀ p₁ p₂ p₃) =
        draw a '' Icc p₀ p₁ ∪ draw a '' Icc p₂ p₃ := by
      unfold loop
      rw [image_union, image_union]
      congr 1
      · rw [image_image, image_image]; rfl
      · rw [image_image, image_image]
        refine image_congr fun u hu => ?_
        have huI : u ∈ unitInterval := n.tIcc hu
        show expPacked (pt (lineArc c.pos u)) = expPacked (pt (lineArc a.pos u))
        rcases eq_or_lt_of_le huI.1 with h | h
        · rw [← h, lineArc_zero, lineArc_zero]
        rcases eq_or_lt_of_le huI.2 with h' | h'
        · rw [h', lineArc_one, lineArc_one]
        change draw c u = draw a u
        rw [draw_mid c ⟨h, h'⟩, draw_mid a ⟨h, h'⟩, hshift]
        congr 1
        show Complex.exp (IGBlueprint.deck 1 (a.pos (lt u))) = _
        unfold IGBlueprint.deck
        rw [Complex.exp_add]
        have : Complex.exp ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I) = 1 := by
          have e2 : ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) * Complex.I := by
            simp [fullTurn]
          rw [e2, Complex.exp_two_pi_mul_I]
        rw [this, mul_one]
    constructor
    · rw [← himg]
      have hK : IsCompact (closure l.room) := isClosed_closure.isCompact
      have h1 : closure (expPacked '' l.room) ⊆ expPacked '' closure l.room :=
        closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hcont).isClosed
      refine h1.trans ?_
      rw [hcr, hclJ, image_union, image_union, ← nr, hwall]
    · rw [← himg, ← hwall]
      refine (image_mono ?_).trans hcont.image_closure
      rw [hcr, hclJ]
      exact image_mono subset_union_right
  have hb₀ := hbound l₀ w _ _ _ _ k kr hd₀
  have hb₁ := hbound l w' _ _ _ _ m mr hd
  -- the walls of the second lens lie in the prefix
  have hwall : draw a '' Icc s₀ s₁ ∪ draw a '' Icc t₀ t₁ ⊆ A.trace := by
    intro y hy
    have hyc := hb₁.2 hy
    have hyp : y ∈ A.trace ∪ closure U := by
      rcases hy with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact hptrace u (m.sIcc hu)
      · exact hptrace u (m.tIcc hu)
    by_contra hyA
    have hyU : y ∈ closure U := hyp.resolve_left hyA
    set C := connectedComponentIn A.traceᶜ y with hC
    have hCo : IsOpen C := hAc.isOpen_compl.connectedComponentIn
    have hyC : y ∈ C := mem_connectedComponentIn hyA
    obtain ⟨z, hzC, hzW⟩ := mem_closure_iff.1 hyc _ hCo hyC
    have h1 : pt '' (Complex.exp '' W₁) ⊆ C := by
      have := (hpre' w' hvg').subset_connectedComponentIn hzW (havoid w')
      rwa [← connectedComponentIn_eq hzC] at this
    obtain ⟨z', hz'C, hz'U⟩ := mem_closure_iff.1 hyU _ hCo hyC
    have hCU : C = U := by
      rw [hC, connectedComponentIn_eq hz'C, hUdef, ← connectedComponentIn_eq hz'U]
    exact hvU' (subset_closure (hCU ▸ h1 hHv'))
  -- single times on the walls
  have single : ∀ p₀ p₁ : ℝ, 0 ≤ p₀ → p₀ < p₁ → p₁ ≤ 1 → ∃ u ∈ Ioo p₀ p₁, u ∈ unitInterval ∧
      ∀ u' ∈ unitInterval, draw a u' = draw a u → u' = u := by
    intro p₀ p₁ h0 h01 h1
    have hm1 : p₀ + (p₁ - p₀) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm2 : p₀ + 2 * (p₁ - p₀) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨σ, hσ, hn1, hn2⟩ := a_single h3' (lt_strictMono hm1 hm2 (by linarith))
    obtain ⟨u, hu, huσ⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ
    have hu1 : p₀ + (p₁ - p₀) / 3 ≤ u := (lt_strictMono.le_iff_le hm1 hu).1 (huσ.symm ▸ hσ.1)
    have hu2 : u ≤ p₀ + 2 * (p₁ - p₀) / 3 := (lt_strictMono.le_iff_le hu hm2).1 (huσ.symm ▸ hσ.2)
    refine ⟨u, ⟨by linarith, by linarith⟩, ⟨hu.1.le, hu.2.le⟩, fun u' hu' e => ?_⟩
    rw [draw_mid a hu] at e
    rcases eq_or_lt_of_le hu'.1 with h | h
    · rw [← h, draw_zero] at e
      exact absurd (OnePoint.coe_injective e).symm (Complex.exp_ne_zero _)
    rcases eq_or_lt_of_le hu'.2 with h' | h'
    · rw [h', draw_one] at e
      exact absurd e (OnePoint.infty_ne_coe _)
    rw [draw_mid a ⟨h, h'⟩] at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e)
    have hdeck : a.pos (lt u') = IGBlueprint.deck n (a.pos (lt u)) := by
      rw [hn]
      unfold IGBlueprint.deck
      simp [fullTurn]; ring
    have hn0 : n = 0 := by
      rw [huσ] at hdeck
      by_contra hn0
      -- a contact with a farther translate is a contact with a neighbouring one
      have up : ∀ j : ℕ, range (a.translate ((j : ℤ) + 1)).pos ⊆ closure c.above ∧
          (a.translate ((j : ℤ) + 1)).above ⊆ c.above := by
        intro j
        induction j with
        | zero =>
          exact ⟨sub_up hcline, subset_rfl⟩
        | succ j ih =>
          have hj := hord3 ((j : ℤ) + 1)
          simp only at hj
          obtain ⟨j1, j2, -⟩ := hj
          have e3 : (((j + 1 : ℕ) : ℤ) + 1) = (j : ℤ) + 1 + 1 := by push_cast; ring
          rw [e3]
          exact ⟨j2.2.2.2.trans (closure_mono (j1.2.1.trans ih.2)), j2.2.1.trans (j1.2.1.trans ih.2)⟩
      have down : ∀ j : ℕ, range (a.translate (-((j : ℤ) + 1))).pos ⊆
            closure (a.translate (-1)).below ∧
          (a.translate (-((j : ℤ) + 1))).below ⊆ (a.translate (-1)).below := by
        intro j
        induction j with
        | zero =>
          have e3 : (-(((0 : ℕ) : ℤ) + 1)) = -1 := by simp
          rw [e3]
          exact ⟨sub_down (f := (a.translate (-1)).pos) (IGBlueprint.Lib.N29_2.properLine_deck ha (-1)), subset_rfl⟩
        | succ j ih =>
          have hj := hord3 (-(((j + 1 : ℕ) : ℤ) + 1))
          simp only at hj
          obtain ⟨j1, j2, -⟩ := hj
          have e3 : -(((j + 1 : ℕ) : ℤ) + 1) + 1 = -((j : ℤ) + 1) := by push_cast; ring
          rw [e3] at j2
          exact ⟨j1.2.2.1.trans (closure_mono (j2.1.trans ih.2)), j1.1.trans (j2.1.trans ih.2)⟩
      have hself : a.pos σ ∈ range (a.translate (-n)).pos := by
        refine ⟨lt u', ?_⟩
        show IGBlueprint.deck (-n) (a.pos (lt u')) = a.pos σ
        rw [hdeck]
        unfold IGBlueprint.deck
        push_cast; ring
      have hac' : a.pos σ ∈ closure c.below :=
        closure_mono hbc.1 (hab.2.2.1 (mem_range_self σ))
      have haa' : a.pos σ ∈ closure (a.translate (-1)).above := by
        have hj := hord3 (-1)
        simp only at hj
        obtain ⟨j1, j2, -⟩ := hj
        have e0 : a.translate (-1 + 1) = a := by rw [neg_add_cancel, translate_zero]
        rw [e0] at j2
        exact closure_mono j1.2.1 (j2.2.2.2 (mem_range_self σ))
      rcases lt_or_gt_of_ne hn0 with hneg | hpos
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, -n = (j : ℤ) + 1 := ⟨(-n - 1).toNat, by omega⟩
        rw [hj] at hself
        exact hn1 (closure_both hcline ((up j).1 hself) hac')
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, -n = -((j : ℤ) + 1) := ⟨(n - 1).toNat, by omega⟩
        rw [hj] at hself
        obtain ⟨τ, hτ⟩ := closure_both (f := (a.translate (-1)).pos) (IGBlueprint.Lib.N29_2.properLine_deck ha (-1))
          haa' ((down j).1 hself)
        refine hn2 ⟨τ, ?_⟩
        rw [hshift]
        show a.pos τ = IGBlueprint.deck 1 (a.pos σ)
        rw [← hτ]
        show a.pos τ = IGBlueprint.deck 1 (IGBlueprint.deck (-1) (a.pos τ))
        unfold IGBlueprint.deck
        push_cast; ring
    rw [hn0] at hdeck
    have : a.pos (lt u') = a.pos (lt u) := by rw [hdeck]; simp [IGBlueprint.deck]
    exact lt_strictMono.injOn ⟨h, h'⟩ hu (ai this)
  -- order of the two lenses
  have hne₀ : l₀.entry ≠ l₀.exit := fun e => by
    rw [ke, kx] at e
    exact k.slt.ne (lineArc_injOn ha k.s0I k.s1I (OnePoint.coe_injective e))
  have hne₁ : l.entry ≠ l.exit := fun e => by
    rw [me, mx] at e
    exact m.slt.ne (lineArc_injOn ha m.s0I m.s1I (OnePoint.coe_injective e))
  obtain ⟨β₀, hβ₀, β₁, hβ₁, eβ, eβ', hvis₀⟩ := visit hb (hcross l₀ hl₀) hne₀
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, eγ, eγ', hvis₁⟩ := visit hb (hcross l hl) hne₁
  have hin : ∀ (l : Lens) (z : ℂ) (y : ℝ), y ∈ Ioo (0 : ℝ) 1 → points l.dom =
      connectedComponentIn (Gap a.pos c.pos) z → b.pos (lt y) ∈ connectedComponentIn (Gap a.pos c.pos) z →
      pt (lineArc b.pos y) ∈ closure l.room := by
    intro l z y hy nd hm
    refine subset_closure ?_
    show _ ∈ packed '' points l.dom
    refine ⟨b.pos (lt y), nd ▸ hm, ?_⟩
    rw [packed_eq]
    unfold lineArc
    rw [if_neg (not_le.2 hy.1), if_neg (not_le.2 hy.2)]
  have hvm := hvis₀ v ⟨hv.1.le, hv.2.le⟩ (hin l₀ w v hv hd₀ hwW)
  have hvm' := hvis₁ v' ⟨hv'.1.le, hv'.2.le⟩ (hin l w' v' hv' hd hwW')
  have hfirstlens : r₁ ≤ s₀ := by
    rcases cells_apart hcline m k with h | h | ⟨h1, h2, h3, h4⟩
    · exact h
    · exfalso
      have pa : a.packedLine.precedes l.exit l₀.entry := by
        rw [mx, ke]
        exact (precedes_iff ha m.s1I k.s0I).2 h
      have pb := (hprec l l₀ hl hl₀ pa).2
      rw [eγ', eβ] at pb
      have := (precedes_iff hb hγ₁ hβ₀).1 pb
      linarith [hvm.1, hvm'.2]
    · exfalso
      apply hW01
      have : l₀.room = l.room := by rw [kr, mr, h1, h2, h3, h4]
      have hpts : points l₀.dom = points l.dom := by
        have hinj : Injective packed := fun z z' e => by
          have := congrArg unpack e
          rwa [IGBlueprint.Lib.N29_5.unpack_packed, IGBlueprint.Lib.N29_5.unpack_packed] at this
        exact hinj.image_injective this
      rw [← hd₀, ← hd, hpts]
  have hfirstc : q₁ ≤ t₀ := by
    have pa : a.packedLine.precedes l₀.exit l.entry := by
      rw [kx, me]
      exact (precedes_iff ha k.s1I m.s0I).2 hfirstlens
    have pc := (hprec l₀ l hl₀ hl pa).1
    rw [kx, me, k.closing, m.opening] at pc
    exact (precedes_iff hcline k.t1I m.t0I).1 pc
  obtain ⟨u₁, hu₁, hu₁I, huniq₁⟩ := single s₀ s₁ m.s0 m.slt m.s1
  obtain ⟨u₂, hu₂, hu₂I, huniq₂⟩ := single t₀ t₁ m.t0 m.tlt m.t1
  have hum₁ : u₁ ≤ (um : ℝ) := hfirst u₁ hu₁I
    (hwall (Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hu₁)))) huniq₁
  have hum₂ : u₂ ≤ (um : ℝ) := hfirst u₂ hu₂I
    (hwall (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hu₂)))) huniq₂
  have hwall₀ : draw a '' Icc r₀ r₁ ∪ draw a '' Icc q₀ q₁ ⊆ A.trace := by
    rintro y (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact hpre u (k.sIcc hu) (by linarith [hu.2, hu₁.1])
    · exact hpre u (k.tIcc hu) (by linarith [hu.2, hu₂.1])
  -- the first lens is then a bounded component of the complement of the prefix
  have hUW : U ⊆ pt '' (Complex.exp '' W₀) := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen w)
      (isClosed_closure (s := pt '' (Complex.exp '' W₀))).isOpen_compl ?_ ?_ ⟨_, hvU, hHv⟩
    · exact disjoint_compl_right.mono_left subset_closure
    · intro y hy
      by_cases hc : y ∈ closure (pt '' (Complex.exp '' W₀))
      · rcases hb₀.1 hc with h | h
        · exact Or.inl h
        · exact absurd (hwall₀ h) (hUsub hy)
      · exact Or.inr hc
  obtain ⟨_, _, e⟩ := hUW hpole
  exact OnePoint.coe_ne_infty _ e

end W78.Inside
