import IGBlueprint.Lib.PrintedP18LineFollow
import IGBlueprint.Lib.PrintedP4PathSame
import IGBlueprint.Lib.PrintedP4LineGoesOn
import IGBlueprint.Lib.PrintedP4BdryCommon
import IGBlueprint.Lib.PrintedP4RayTipGerm

/-!
# Uniqueness of the flow line from the tip of a line from the real line

Every flow line of the conditional field from the tip of a line from the real line is the same curve
as the line, up to the first contact of either with the rest of the boundary.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint.Lib

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- For every frame the line goes on from its tip as a flow line of the conditional field. -/
theorem line_goes_frame {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap) (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Lines p q N Ω) (hS : S.legal Gap P) (i : Fin p) (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ)
    (hf : S.frame P i h' W) :
    ∀ᵐ ω ∂P, ∀ s, S.lineTip i ω s → ∀ t, s < t → S.lineFree i ω s t →
      S.lineFrom i h' W ω s (W ω) (S.η i ω) (S.ζ i ω) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hS
  have hS' : S.legal (fun _ _ _ => True) P :=
    ⟨h1, h2, h3, h4, h5, h6, h7, trivial, h9, h10, h11, h12, h13, h14, h15⟩
  obtain ⟨h₁, W₁, -, hg⟩ := exists_frame_line S i h1 (h5 i)
  obtain ⟨-, M, -, -, -, hlaw, -⟩ := H₀ Ω P S.k S.b S.h h1 h2 h3 h4 p q S.x S.φ S.z S.θ S.η S.ζ
    S.γ h5 h6 h7 h8 N S.ξ S.σ S.ρ h9 h10 h11 h12 h13 S.zs S.C h14 h15
  filter_upwards [Order.ae_germ S i hS' h' W hf, hg, hf.2, hlaw] with ω hgerm hg₁ hd hgo s hs t
    hst hfree
  have hs0 : 0 < s := by
    refine pos_of_ne_zero fun h => ?_
    have e : S.η i ω s = (S.x i : ℂ) := by
      rw [h]; exact sub_eq_zero.1 hd.2.2.1
    have h' := hs.2.2.1
    rw [e] at h'
    exact absurd (show (0 : ℝ) < (S.x i : ℂ).im from h') (by simp)
  have cl : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ S.ζ i ω → (min (u : ℝ≥0∞) (S.ζ i ω)).toNNReal = u :=
    fun u hu => by rw [min_eq_left hu, ENNReal.toNNReal_coe]
  have hgen : (bdryStage (W ω) (S.η i ω) (S.ζ i ω) (S.x i)).generated := by
    refine ⟨⟨?_, ?_, fun u hu => ?_⟩, hg₁.2.1, hg₁.2.2.1, hg₁.2.2.2⟩
    · show S.η i ω (min ((0:ℝ≥0) : ℝ≥0∞) (S.ζ i ω)).toNNReal - (S.x i : ℂ) = 0
      rw [cl 0 (by simp)]
      exact hd.2.2.1
    · refine hd.2.2.2.1.congr fun u hu => ?_
      show S.η i ω (min (u : ℝ≥0∞) (S.ζ i ω)).toNNReal - (S.x i : ℂ) = _
      rw [cl u hu]
    · have e : (bdryStage (W ω) (S.η i ω) (S.ζ i ω) (S.x i)).η '' Icc 0 u =
          (fun t => S.η i ω t - S.x i) '' Icc 0 u := by
        refine image_congr fun v hv => ?_
        show S.η i ω (min (v : ℝ≥0∞) (S.ζ i ω)).toNNReal - (S.x i : ℂ) = _
        rw [cl v (le_of_lt (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv.2) hu))]
      show InteractingSLE.IsFilling _ ((bdryStage (W ω) (S.η i ω) (S.ζ i ω) (S.x i)).η '' Icc 0 u)
      rw [e]
      exact hd.2.2.2.2 u hu
  refine ⟨hst, ⟨hd.1, hd.2.1, hgen⟩, exists_lifted hgen hd.1 hd.2.1 hs0 hs.2.1,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, hfree, hgerm s hs, fun v hv hvt => ?_⟩
  obtain ⟨j, hj, hsj⟩ := hs.1.1
  have hlast : ∀ l, S.ξ l = S.ξ j → S.σ l ω ≤ S.σ j ω := fun l hl =>
    hsj ▸ hs.1.2 l (hl.trans hj)
  have hv0 : 0 ≤ v := s.coe_nonneg.trans hv.le
  have ev : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv0
  have hsv : s < v.toNNReal := by rw [← NNReal.coe_lt_coe, ev]; exact hv
  have hvt' : v.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.2 hvt.le)
  obtain ⟨n, a, c, ha1, ha2, ha3, ha4, ha5, ha6⟩ := hgo.2.2.2.2.1 j i hj hlast v.toNNReal
    (by rw [hsj]; exact ENNReal.coe_lt_coe.2 hsv) (hfree _ ⟨hsv.le, hvt'⟩).1
    fun u hu1 hu2 => by
      rw [hsj, ENNReal.coe_lt_coe] at hu1
      have h := hfree u ⟨hu1.le, hu2.trans hvt'⟩
      exact ⟨h.2.1, by rw [hj]; exact h.2.2⟩
  rw [hsj, ENNReal.coe_lt_coe] at ha1
  rw [hj] at ha5 ha6
  refine ⟨n, a, c, NNReal.coe_lt_coe.2 ha1, ?_, ?_, ?_, ?_, ha6⟩
  · rw [← ev]; exact NNReal.coe_lt_coe.2 ha2
  · rw [← ev]; exact NNReal.coe_lt_coe.2 ha3
  · intro u hu
    exact ⟨a.coe_nonneg.trans hu.1,
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) ha4⟩
  · intro u hu
    refine (ha5 u.toNNReal ⟨?_, Real.toNNReal_le_iff_le_coe.2 hu.2⟩).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal u (a.coe_nonneg.trans hu.1)]
    exact hu.1

/-- **Uniqueness** in the last sentence of Theorem 1.8, for a line from the real line. -/
theorem lineOnly {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}
    (H₀ : CommutationHalfPlaneAnyStopsFor Gap) : InHalfPlane Gap LineOnly := by
  intro p q N Ω _ P _ S hS i h' W hf
  filter_upwards [line_goes_frame H₀ P S hS i h' W hf, line_follow P S hS i h' W, hf.2] with
    ω hgo hfol hd s hs W' Y ζ' t t₁ hY hst₁ hfree
  have hB := hgo s hs t₁ hst₁ hfree
  have hst : s < t := hY.lt
  set β : ℝ → ℂ := fun v => S.η i ω (min (v.toNNReal : ℝ≥0∞) (S.ζ i ω)).toNNReal with hβdef
  set γ : ℝ → ℂ := fun v => Y (min (v.toNNReal : ℝ≥0∞) ζ').toNNReal with hγdef
  have hs0 : 0 < s := by
    refine pos_of_ne_zero fun h => ?_
    have e : S.η i ω s = (S.x i : ℂ) := by
      rw [h]; exact sub_eq_zero.1 hd.2.2.1
    have h'' := hs.2.2.1
    rw [e] at h''
    exact absurd (show (0 : ℝ) < (S.x i : ℂ).im from h'') (by simp)
  have rB : Runs (linePassage (S.η i ω) (S.ζ i ω)) β ((s/2 : ℝ≥0) : ℝ) t₁ :=
    stopped_runs hB.regular.2.2 hB.regular.1 (s/2) t₁
  have rC : Runs (linePassage Y ζ') γ ((s/2 : ℝ≥0) : ℝ) t :=
    stopped_runs hY.regular.2.2 hY.regular.1 (s/2) t
  have hh : ((s/2 : ℝ≥0) : ℝ) < s := NNReal.coe_lt_coe.2 (NNReal.half_lt_self hs0.ne')
  have run : ∀ {B : Passage} {β : ℝ → ℂ} {t : ℝ}, Runs B β ((s/2 : ℝ≥0) : ℝ) t → (s:ℝ) < t →
      t ∈ B.I → EqOn β B.pos (Icc (s:ℝ) t) ∧ Moves β s t := by
    intro B β t r st mt
    obtain ⟨β', -, e1, m1, e2⟩ := r.2 s t hh st mt
    rw [min_self] at e2
    refine ⟨e2.trans e1, fun p q hp hpq hq hc => m1 p q hp hpq hq fun z hz => ?_⟩
    rw [← e2 ⟨hp.trans hz.1, hz.2.trans hq⟩, ← e2 ⟨hp, hpq.le.trans hq⟩]
    exact hc z hz
  have sr₁ : (s:ℝ) < t₁ := NNReal.coe_lt_coe.2 hst₁
  have sr : (s:ℝ) < t := NNReal.coe_lt_coe.2 hst
  have memB : (t₁:ℝ) ∈ (linePassage (S.η i ω) (S.ζ i ω)).I :=
    ⟨t₁.coe_nonneg, by
      rw [Real.toNNReal_coe]; exact (hfree t₁ ⟨hst₁.le, le_rfl⟩).1⟩
  have memC : (t:ℝ) ∈ (linePassage Y ζ').I :=
    ⟨t.coe_nonneg, by
      rw [Real.toNNReal_coe]; exact (hY.free t ⟨hst.le, le_rfl⟩).1⟩
  obtain ⟨eB, mB⟩ := run rB sr₁ memB
  obtain ⟨eC, mC⟩ := run rC sr memC
  -- the germ
  set a := bdryStage (W ω) (S.η i ω) (S.ζ i ω) (S.x i) with ha
  set b := bdryStage W' Y ζ' (S.x i) with hb
  have sa : (s : ℝ≥0∞) < S.ζ i ω := (hfree s ⟨le_rfl, hst₁.le⟩).1
  have sb : (s : ℝ≥0∞) < ζ' := (hY.free s ⟨le_rfl, hst.le⟩).1
  have βa : ∀ v : ℝ≥0, β v = a.η v + S.x i := fun v => by
    simp only [hβdef, ha, bdryStage, Real.toNNReal_coe, sub_add_cancel]
  have γb : ∀ v : ℝ≥0, γ v = b.η v + S.x i := fun v => by
    simp only [hγdef, hb, bdryStage, Real.toNNReal_coe, sub_add_cancel]
  have nc : ∀ (c : Stage) (f : ℝ → ℂ), (∀ v : ℝ≥0, f v = c.η v + S.x i) → ∀ T : ℝ, (s:ℝ) < T →
      Moves f s T → ∃ u : ℝ≥0, c.η (s + u) ≠ c.η s := by
    intro c f e T hsT m
    have := m s T le_rfl hsT le_rfl
    push Not at this
    obtain ⟨x, hx, hne⟩ := this
    have hsx : s ≤ x.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal x (s.coe_nonneg.trans hx.1)]; exact hx.1
    refine ⟨x.toNNReal - s, fun h => hne ?_⟩
    rw [add_tsub_cancel_of_le hsx] at h
    have ex : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x (s.coe_nonneg.trans hx.1)
    rw [← ex, e, h, ← e]
  obtain ⟨τ, τ', hτ, hτ', -, -, heq⟩ := bdry_common (a := a) (b := b) (s := s) hB.regular.2.2
    hY.regular.2.2 hB.regular.1 hY.regular.1 hB.regular.2.1 hY.regular.2.1 hs0 sa sb
    (fun u hu => (hY.past.2 u hu).symm) hB.start hY.start
    (nc a β βa t₁ sr₁ mB) (nc b γ γb t sr mC)
  have tr : ∀ (c : Stage) (f : ℝ → ℂ), Continuous f → (∀ v : ℝ≥0, f v = c.η v + S.x i) →
      ∀ σ : ℝ≥0, (Curve.ofFun (fun v => pt (c.η (s + σ * v.toNNReal)))).map (translate (S.x i))
        = (bare f).piece s ((s + σ : ℝ≥0) : ℝ) := by
    intro c f hfc e σ
    have ec : ∀ v : ℝ≥0, c.η v = f v - S.x i := fun v => by rw [e, add_sub_cancel_right]
    have cont : Continuous fun v : ℝ => pt (c.η (s + σ * v.toNNReal)) := by
      have e2 : (fun v : ℝ => pt (c.η (s + σ * v.toNNReal))) =
          fun v : ℝ => pt (f ((s + σ * v.toNNReal : ℝ≥0) : ℝ) - S.x i) :=
        funext fun v => by rw [ec]
      rw [e2]
      exact OnePoint.continuous_coe.comp ((hfc.comp (NNReal.continuous_coe.comp
        (continuous_const.add (continuous_const.mul continuous_real_toNNReal)))).sub
        continuous_const)
    refine (IGBlueprint.Lib.N77_4Stubs.map_ofFun cont.continuousOn
      (IGBlueprint.Lib.N30_2Trace.continuous_translate _).continuousOn).trans ?_
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun v hv => ?_
    show pt (c.η (s + σ * (v:ℝ).toNNReal) + (S.x i : ℂ)) =
      pt (f (s + (((s + σ : ℝ≥0) : ℝ) - s) * v))
    rw [← e]
    congr 2
    push_cast
    rw [Real.coe_toNNReal (v:ℝ) hv.1]
    ring
  have whole : (bare γ).piece s ((s + τ' : ℝ≥0) : ℝ) = (bare β).piece s ((s + τ : ℝ≥0) : ℝ) := by
    rw [← tr a β rB.1 βa τ, ← tr b γ rC.1 γb τ', heq]
  have lt_add : ∀ σ : ℝ≥0, 0 < σ → (s:ℝ) < ((s + σ : ℝ≥0) : ℝ) := fun σ hσ =>
    NNReal.coe_lt_coe.2 (lt_add_of_pos_right s hσ)
  have start : γ s = β s := by
    simp only [hγdef, hβdef, Real.toNNReal_coe, min_eq_left sa.le, min_eq_left sb.le,
      ENNReal.toNNReal_coe]
    exact hY.past.1 s le_rfl
  obtain ⟨u, v, hu, hub, -, hv, hvb, -, e⟩ := germ_small rC.1 rB.1 (lt_add τ' hτ')
    (lt_add τ hτ) sr mC sr₁ mB start whole (b := min (t:ℝ) t₁) (lt_min sr sr₁)
  have germ : ∃ g g' : ℝ, (s:ℝ) < g ∧ (s:ℝ) < g' ∧ Moves β s (max (t₁:ℝ) g') ∧
      Moves γ s (max (t:ℝ) g) ∧ (bare γ).piece s g = (bare β).piece s g' := by
    refine ⟨u, v, hu, hv, ?_, ?_, e⟩
    · rw [max_eq_left (hvb.le.trans (min_le_right _ _))]; exact mB
    · rw [max_eq_left (hub.le.trans (min_le_left _ _))]; exact mC
  have main := path_same rB.1 rC.1 sr sr₁ germ (hfol s t t₁ W' Y ζ' hB hY)
  have pB : ∀ u ∈ Ioc (s:ℝ) t₁,
      (linePassage (S.η i ω) (S.ζ i ω)).piece s u = (bare β).piece s u := by
    intro u hu
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun w hw => congrArg pt (eB ?_).symm
    have h1 := mul_nonneg (sub_nonneg.2 hu.1.le) hw.1
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 hu.1.le) hw.2
    exact ⟨by linarith, by linarith [hu.2]⟩
  have pC : ∀ u ∈ Ioc (s:ℝ) t, (linePassage Y ζ').piece s u = (bare γ).piece s u := by
    intro u hu
    refine IGBlueprint.Lib.N1_2.ofFun_congr fun w hw => congrArg pt (eC ?_).symm
    have h1 := mul_nonneg (sub_nonneg.2 hu.1.le) hw.1
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 hu.1.le) hw.2
    exact ⟨by linarith, by linarith [hu.2]⟩
  rcases main with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
  · refine Or.inl ⟨u, hu, ?_⟩
    show (linePassage (S.η i ω) (S.ζ i ω)).piece s u = (linePassage Y ζ').piece s t
    rw [pB u hu, pC t ⟨sr, le_rfl⟩, e]
  · refine Or.inr ⟨u, hu, ?_⟩
    show (linePassage Y ζ').piece s u = (linePassage (S.η i ω) (S.ζ i ω)).piece s t₁
    rw [pC u hu, pB t₁ ⟨sr₁, le_rfl⟩, e]

/-- Uniqueness under gaps below `π`, without further premise. -/
theorem lineOnly_narrow : InHalfPlane (fun _ x φ => BoundaryNarrow x φ) LineOnly :=
  lineOnly commutationHalfPlaneAnyStopsNarrow_holds

end IGBlueprint.PrintedIV.P18
