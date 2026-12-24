import IGBlueprint.Lib.PrintedP8aEndLaw
import IGBlueprint.Lib.PrintedP8aSide
import InteractingSLE.Spec.AuditFix.StrongCross

/-!
# The line near the end point of the other one

`pairSide_holds` proves `PairSide`.  The second line is continued along the real axis beyond its end point.  The first
line misses the side of this continuation which lies under the second line, so near the end point it is on the other
side or on the second line, and both lie in the closure of the unbounded component.  The two lines share no arc (W0b),
so the first line is inside that component at some earlier times.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open Bornology
open InteractingSLE InteractingSLE.Supp9B
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.PrintedIV.P8a

-- the imports bring a second `H` of the blueprint; the lemmas here use the one of `QuantumZipper`
local notation "H" => QuantumZipper.H

variable {M N : ℝ≥0 → ℂ} {ζM ζN : ℝ≥0∞} {xM xN : ℝ}

private theorem misses_left (hM : GoodLine M ζM xM) (hN : GoodLine N ζN xN) (hx : xM ≤ xN)
    (hord : ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζN → (c : ℝ≥0∞) < ζM → HasOrderedProperCompletions N a M c)
    (hend : ∀ t s : ℝ≥0, (t : ℝ≥0∞) < ζN → (s : ℝ≥0∞) = ζM → N t = M s → (M s).re < xM) 
    (hxx : xM = xN) {E : ℝ≥0 → ℂ} (hE : IsProperCurve E)
    (hEM : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζM → E s = M s)
    (hEr : ∀ s : ℝ≥0, ¬ (s : ℝ≥0∞) ≤ ζM → ∃ T : ℝ≥0, (T : ℝ≥0∞) = ζM ∧ (E s).im = 0 ∧
      ((E s).re - (M T).re) * (xM - (M T).re) < 0)
    (hEray : ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζM → ∀ y : ℝ, (y - (M T).re) * (xM - (M T).re) < 0 →
      (y : ℂ) ∈ range E) :
    Disjoint (trace N ζN) (leftSide E ∩ H) := by
  have hSides := sides_of_proper hM hE hEM fun s hs => (hEr s hs).choose_spec.2.1
  have hE00 : E 0 = (xM : ℂ) := (hEM 0 (by simp)).trans hM.zero
  have hE0 : (E 0).im = 0 := by simp [hE00]
  have hE0r : (E 0).re = xM := by simp [hE00]
  have hN00 : N 0 = (xN : ℂ) := hN.zero
  have h0ζ : ((0 : ℝ≥0) : ℝ≥0∞) < ζN := hN.pos
  set α : Prop := ∃ T : ℝ≥0, (T : ℝ≥0∞) = ζM ∧ xM < (M T).re ∧ (M T).re < xN with hα
  -- the side which `N` avoids
  obtain ⟨V, W, hVW, hV⟩ : ∃ V W : Set ℂ, Sides (trace M ζM) (V ∩ H) (W ∩ H) ∧
      ((¬ α ∧ V = leftSide E ∧ W = rightSide E) ∨ (α ∧ V = rightSide E ∧ W = leftSide E)) := by
    by_cases h : α
    · exact ⟨rightSide E, leftSide E, hSides.symm, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨leftSide E, rightSide E, hSides, Or.inl ⟨h, rfl, rfl⟩⟩
  have hVo : IsOpen V := by
    rcases hV with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    exacts [isOpen_left hE, isOpen_right hE]
  have hWo : IsOpen W := by
    rcases hV with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [isOpen_right hE, isOpen_left hE]
  have hVW' : Disjoint V W := by
    rcases hV with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [disjoint_leftSide_rightSide hE hE0, (disjoint_leftSide_rightSide hE hE0).symm]
  have hcompl : (seedRayClosure E)ᶜ = V ∪ W := by
    rw [compl_seedRayClosure_eq hE hE0]
    rcases hV with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [rfl, union_comm _ _]
  have hVc : V ⊆ (seedRayClosure E)ᶜ := hcompl ▸ subset_union_left
  have hVl : V = leftSide E := by
    rcases hV with ⟨-, h, -⟩ | ⟨⟨T, -, h1, h2⟩, -, -⟩
    · exact h
    · exact absurd (h1.trans h2) (by rw [hxx]; exact lt_irrefl _)
  rw [← hVl]
  refine Set.disjoint_left.2 ?_
  rintro z ⟨s₀, hs₀, rfl⟩ hz
  -- it is enough to consider times before the end of `N`
  obtain ⟨s, hsζ, hsV, hsH⟩ : ∃ s : ℝ≥0, (s : ℝ≥0∞) < ζN ∧ N s ∈ V ∧ N s ∈ H := by
    obtain ⟨a, b, hab, hbζ, -, -, hin⟩ := hN.exists_Ioc hs₀ ((hVo.inter isOpen_H).mem_nhds hz) one_pos
    obtain ⟨u, hau, hub⟩ := exists_between hab
    exact ⟨u, (ENNReal.coe_lt_coe.2 hub).trans_le hbζ, hin u ⟨hau, hub.le⟩⟩
  -- `N` does not start in `V`
  have hN0 : N 0 ∉ V := by
    intro h0V
    have h0c := hVc h0V
    rcases hV with ⟨-, rfl, -⟩ | ⟨⟨T, hT, h1, h2⟩, rfl, -⟩
    · rcases hx.eq_or_lt with e | e
      · exact h0c (Or.inl ⟨0, by rw [hE00, hN00, e]⟩)
      · have := ofReal_mem_rightSide hE.2.2.1 hE0 (hE0r.symm ▸ e) (hN00 ▸ h0c)
        exact (disjoint_leftSide_rightSide hE hE0).notMem_of_mem_left (hN00 ▸ h0V) this
    · -- here the start of `N` lies beyond the end of `M`, on the continuation
      exact h0c (Or.inl (hN00 ▸ hEray T hT xN (by nlinarith)))
  -- the start of `N` is off the trace of `M` when `N` starts beyond the end of `M`
  have hN0A : α → N 0 ∉ trace M ζM := by
    rintro ⟨T, hT, h1, h2⟩ ⟨u, hu, e⟩
    have hu' : u ≤ T := by rw [← hT] at hu; exact_mod_cast hu
    rw [hN00] at e
    have h3 := hM.real_side hT hu' (by simp [e])
    rw [e, ofReal_re] at h3
    nlinarith
  set S : Set ℝ≥0 := {t | (t : ℝ≥0∞) < ζN ∧ N t ∈ V} with hS
  have hsS : s ∈ S := ⟨hsζ, hsV⟩
  have hSne : S.Nonempty := ⟨s, hsS⟩
  set t₁ : ℝ≥0 := sInf S with ht₁
  have hbdd : BddBelow S := OrderBot.bddBelow S
  have ht₁s : t₁ ≤ s := csInf_le hbdd hsS
  have ht₁ζ : (t₁ : ℝ≥0∞) < ζN := (ENNReal.coe_le_coe.2 ht₁s).trans_lt hsζ
  have hcl : t₁ ∈ closure S := csInf_mem_closure hSne hbdd
  have hfreq : ∃ᶠ u in 𝓝 t₁, u ∈ S := mem_closure_iff_frequently.1 hcl
  have hbelow : ∀ u < t₁, N u ∉ V := fun u hu h =>
    absurd (csInf_le hbdd (show u ∈ S from ⟨(ENNReal.coe_lt_coe.2 hu).trans ht₁ζ, h⟩)) (not_le.2 hu)
  have ht₁V : N t₁ ∉ V := by
    intro h
    rcases eq_or_ne t₁ 0 with e | e
    · exact hN0 (e ▸ h)
    have h1 : ∀ᶠ u in 𝓝 t₁, N u ∈ V := (hN.continuousAt ht₁ζ).eventually (hVo.mem_nhds h)
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, pos_iff_ne_zero.2 e⟩
    obtain ⟨u, hau, hut⟩ := exists_between ha
    exact hbelow u hut (hsub ⟨hau, hut.le⟩)
  -- where `N t₁` is
  have ht₁E : N t₁ ∈ range E := by
    have h1 : N t₁ ∈ seedRayClosure E := by
      by_contra hc
      have h2 : N t₁ ∈ V ∪ W := hcompl ▸ hc
      have h3 : N t₁ ∈ W := h2.resolve_left ht₁V
      have h4 : ∀ᶠ u in 𝓝 t₁, N u ∈ W := (hN.continuousAt ht₁ζ).eventually (hWo.mem_nhds h3)
      obtain ⟨u, huS, huW⟩ := (hfreq.and_eventually h4).exists
      exact hVW'.notMem_of_mem_left huS.2 huW
    rcases h1 with h1 | ⟨hre, him⟩
    · exact h1
    refine ⟨0, Complex.ext hre.symm ?_⟩
    rw [hE0]
    exact le_antisymm (hN.im_nonneg ht₁ζ.le) (hE0 ▸ him)
  obtain ⟨u, hu⟩ := ht₁E
  by_cases huM : (u : ℝ≥0∞) ≤ ζM
  swap
  · -- `N t₁` is on the continuation of `M`, off the trace of `M`
    obtain ⟨T, hT, huim, huside⟩ := hEr u huM
    set y : ℂ := N t₁ with hy
    have hyim : y.im = 0 := hu ▸ huim
    have hyA : y ∉ trace M ζM := by
      rintro ⟨v, hv, e⟩
      have h1 : E v = E u := by rw [hEM v hv, e, hu]
      exact huM (hE.2.1 h1 ▸ hv)
    have hyM : 0 < |y.re - xM| := by
      refine abs_pos.2 (sub_ne_zero.2 fun e => hyA ?_)
      have : y = (xM : ℂ) := Complex.ext (by simpa using e) (by simpa using hyim)
      exact this ▸ hM.ofReal_mem_trace
    obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 hM.isClosed_trace.isOpen_compl _ hyA
    set ρ : ℝ := min ρ₀ |y.re - xM| with hρdef
    have hρ : 0 < ρ := lt_min hρ₀ hyM
    have hball : ball y ρ ⊆ (trace M ζM)ᶜ := (ball_subset_ball (min_le_left _ _)).trans hball₀
    have hpc : IsPreconnected (ball y ρ ∩ H) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hsides := hVW.subset_or_subset hpc fun z hz => ⟨hz.2, hball hz.1⟩
    -- the half disc is not in the other side
    have hW' : ¬ ball y ρ ∩ H ⊆ W ∩ H := by
      intro hsub
      have h1 : ∀ᶠ v in 𝓝 t₁, N v ∈ ball y ρ :=
        (hN.continuousAt ht₁ζ).eventually (ball_mem_nhds y hρ)
      have h2 : ∀ᶠ v : ℝ≥0 in 𝓝 t₁, (v : ℝ≥0∞) < ζN :=
        (ENNReal.continuous_coe.tendsto t₁).eventually (gt_mem_nhds ht₁ζ)
      obtain ⟨v, hvS, hvb, -⟩ := (hfreq.and_eventually (h1.and h2)).exists
      obtain ⟨a, b, hab, hbζ, -, -, hin⟩ :=
        hN.exists_Ioc hvS.1.le ((hVo.inter isOpen_ball).mem_nhds ⟨hvS.2, hvb⟩) one_pos
      obtain ⟨w, hw, hwH⟩ := hN.fresh a b hab hbζ
      exact hVW'.notMem_of_mem_left (hin w hw).1 (hsub ⟨(hin w hw).2, hwH.1⟩).1
    have hVsub : ball y ρ ∩ H ⊆ V ∩ H := hsides.resolve_right hW'
    rcases hV with ⟨hnα, hVl, -⟩ | ⟨⟨T', hT', hα1, hα2⟩, hVr, -⟩
    · have ht0 : t₁ ≠ 0 := by
        intro e
        -- `N` cannot start on the continuation of `M` when `α` fails
        have h1 : y = (xN : ℂ) := by rw [hy, e, hN00]
        have h2 : (E u).re = xN := by rw [hu, h1, ofReal_re]
        rw [h2] at huside
        rcases mul_neg_iff.1 huside with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hnα ⟨T, hT, by linarith, by linarith⟩
        · linarith
      have h1 : ∀ᶠ v in 𝓝 t₁, N v ∈ ball y ρ :=
        (hN.continuousAt ht₁ζ).eventually (ball_mem_nhds y hρ)
      obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, pos_iff_ne_zero.2 ht0⟩
      obtain ⟨b, hab, hbt⟩ := exists_between ha
      obtain ⟨w, hw, hwH⟩ := hN.fresh a b hab ((ENNReal.coe_le_coe.2 hbt.le).trans ht₁ζ.le)
      have hwt : w < t₁ := hw.2.trans_lt hbt
      exact hbelow w hwt (hVsub ⟨hsub ⟨hw.1, hwt.le⟩, hwH.1⟩).1
    · obtain rfl : T' = T := ENNReal.coe_injective (hT'.trans hT.symm)
      have hyre : xM < y.re := by
        have h1 : (M T').re - xM > 0 := by linarith
        rw [hu] at huside
        rcases mul_neg_iff.1 huside with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      -- the half disc meets the left side
      have hyL : y ∈ closure (leftSide E) :=
        seedRayClosure_subset_closure_leftSide hE hE0 (Or.inl ⟨u, hu⟩)
      obtain ⟨q, hqb, hqL⟩ := mem_closure_iff.1 hyL _ isOpen_ball (mem_ball_self hρ)
      obtain ⟨ε, hε, hqε⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter (isOpen_left hE)) q ⟨hqb, hqL⟩
      obtain ⟨q', hq', hq'0⟩ : ∃ q' ∈ ball q ε, q'.im ≠ 0 := by
        by_cases h : q.im = 0
        · refine ⟨q + ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
          · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
            exact half_lt_self hε
          · rw [add_im, mul_I_im, ofReal_re, h, zero_add]
            exact (half_pos hε).ne'
        · exact ⟨q, mem_ball_self hε, h⟩
      obtain ⟨hq'b, hq'L⟩ := hqε hq'
      have hq'R : q' ∈ rightSide E := by
        rcases lt_or_gt_of_ne hq'0 with h | h
        · refine lowerRight_subset_rightSide hE.2.2.1 hE0 ⟨?_, h⟩
          have h1 : |q'.re - y.re| < y.re - xM := by
            have h2 := (Complex.abs_re_le_norm (q' - y)).trans_lt (by
              rw [← dist_eq_norm]
              exact (mem_ball.1 hq'b).trans_le (min_le_right _ _))
            rwa [sub_re, abs_of_pos (sub_pos.2 hyre)] at h2
          rw [hE0r]
          linarith [(abs_lt.1 h1).1]
        · have h1 := (hVsub ⟨hq'b, h⟩).1
          rwa [hVr] at h1
      exact (disjoint_leftSide_rightSide hE hE0).notMem_of_mem_left hq'L hq'R
  -- `N t₁` is on the trace of `M`
  have htouch : N t₁ = M u := by rw [← hu, hEM u huM]
  rcases hV with ⟨hnα, hVl, -⟩ | ⟨hαt, hVr, hWl⟩
  · rcases huM.lt_or_eq with hlt | heq
    · have h1 := eventually_notMem_left hM hN hx hord hE hEM hlt ht₁ζ htouch
      obtain ⟨v, hvS, hv⟩ := (hfreq.and_eventually h1).exists
      exact hv (hVl ▸ hvS.2)
    -- the two lines touch at the end of `M`
    have hw := hend t₁ u ht₁ζ heq htouch
    set w : ℝ := (M u).re with hwdef
    have hMw : M u = (w : ℂ) := Complex.ext (by simp [hwdef]) (by simpa using hM.endReal u heq)
    have hNw : N t₁ = (w : ℂ) := htouch.trans hMw
    have hzVH : N s ∈ V ∩ H := ⟨hsV, hsH⟩
    set P : Set ℂ := connectedComponentIn (V ∩ H) (N s) with hPdef
    have hVH : IsOpen (V ∩ H) := hVo.inter isOpen_H
    have hPo : IsOpen P := hVH.connectedComponentIn
    have hPsub : P ⊆ V ∩ H := connectedComponentIn_subset _ _
    have hPcl : closure P ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z hz => show 0 ≤ z.im from le_of_lt (hPsub hz).2)
        (isClosed_le continuous_const continuous_im)
    have hVpc : IsPreconnected V := by
      rw [hVl]; exact isPreconnected_connectedComponentIn
    -- the component reaches the real line inside the side
    obtain ⟨y0, hy0P, hy0V, hy0H⟩ : ∃ y0 ∈ closure P, y0 ∈ V ∧ y0 ∉ H := by
      by_contra hc
      push Not at hc
      have hcov : V ⊆ P ∪ (closure P)ᶜ := by
        intro q hq
        by_cases hqc : q ∈ closure P
        swap
        · exact Or.inr hqc
        refine Or.inl ?_
        have hqVH : q ∈ V ∩ H := ⟨hq, hc q hqc hq⟩
        obtain ⟨q', hq'1, hq'2⟩ := mem_closure_iff.1 hqc _ hVH.connectedComponentIn
          (mem_connectedComponentIn hqVH)
        have e : connectedComponentIn (V ∩ H) q = P := by
          rw [connectedComponentIn_eq hq'1, hPdef, connectedComponentIn_eq hq'2]
        exact e ▸ mem_connectedComponentIn hqVH
      have hp0 : E 0 - 1 - I ∈ V := by
        rw [hVl]
        refine mem_connectedComponentIn ?_
        exact lowerLeft_subset_compl hE.2.2.1 (left_ref_mem_lowerLeft hE0)
      have hp0P : E 0 - 1 - I ∉ closure P := by
        intro h
        have h1 : 0 ≤ (E 0 - 1 - I).im := hPcl h
        simp [hE0] at h1
        linarith
      rcases hVpc.subset_or_subset hPo isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) hcov with h | h
      · exact hp0P (subset_closure (h hp0))
      · exact h hzVH.1 (subset_closure (mem_connectedComponentIn hzVH))
    set y : ℝ := y0.re with hydef
    have hy0 : y0 = (y : ℂ) := by
      refine Complex.ext (by simp [hydef]) ?_
      rw [ofReal_im]
      exact le_antisymm (not_lt.1 hy0H) (hPcl hy0P)
    have hyV : (y : ℂ) ∈ leftSide E := hVl ▸ hy0 ▸ hy0V
    have hyc : (y : ℂ) ∉ seedRayClosure E := connectedComponentIn_subset _ _ hyV
    have hyxM : y < xM := by
      rcases lt_trichotomy y xM with h | h | h
      · exact h
      · exact absurd (Or.inl ⟨0, by rw [hE00, h]⟩) hyc
      · have := ofReal_mem_rightSide hE.2.2.1 hE0 (hE0r.symm ▸ h) hyc
        exact absurd this ((disjoint_leftSide_rightSide hE hE0).notMem_of_mem_left hyV)
    have hwy : w < y := by
      rcases lt_trichotomy w y with h | h | h
      · exact h
      · exact absurd (Or.inl ⟨u, by rw [hEM u huM, hMw, h]⟩) hyc
      · exact absurd (Or.inl (hEray u heq y (by
          rw [← hwdef]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)))) hyc
    have hsides : ((N t₁).re - y) * (xN - y) < 0 := by
      rw [hNw, ofReal_re]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hnoty : ∀ v ≤ t₁, N v ≠ (y : ℂ) := by
      intro v hv e
      rcases hv.lt_or_eq with h | h
      · exact hbelow v h (e ▸ hy0 ▸ hy0V)
      · rw [h, hNw] at e
        exact hwy.ne (Complex.ofReal_injective e)
    obtain ⟨J, hJ, hJH, hJs, ρ, hρ, hball⟩ :=
      hN.exists_cut ht₁ζ.le (by rw [hNw, ofReal_im]) hsides hnoty
    have hPJ : P ⊆ Jᶜ := by
      intro q hq hqJ
      obtain ⟨v, hv, rfl⟩ := hJs ⟨hqJ, (hPsub hq).2⟩
      rcases hv.2.lt_or_eq with h | h
      · exact hbelow v h (hPsub hq).1
      · have h1 := (hPsub hq).2
        rw [h, hNw] at h1
        have h2 : (0 : ℝ) < (w : ℂ).im := h1
        simp at h2
    have hzD : N s ∈ jordanIn J := by
      rcases Foundations.ThetaCurve.subset_jordanIn_or_subset_jordanOut hJ
        isPreconnected_connectedComponentIn hPJ with h | h
      · exact h (mem_connectedComponentIn hzVH)
      · obtain ⟨q, hqb, hqP⟩ := mem_closure_iff.1 (hy0 ▸ hy0P) _ isOpen_ball (mem_ball_self hρ)
        exact absurd (h hqP) ((WangWu.disjoint_jordanIn_jordanOut J).notMem_of_mem_left
          (hball ⟨hqb, (hPsub hqP).2⟩))
    have ht₁D : N t₁ ∉ jordanIn J := fun h => by
      have h1 := hJH h
      rw [hNw] at h1
      have h2 : (0 : ℝ) < (w : ℂ).im := h1
      simp at h2
    exact hN.notMem_of_cut hJ hJH hJs ht₁D ht₁s hsζ.le hzD
  · obtain ⟨T, hT, hα1, hα2⟩ := hαt
    have hct : ContinuousOn N (Icc 0 t₁) := hN.cont.mono (GoodLine.Icc_subset ht₁ζ.le)
    set C : Set ℝ≥0 := Icc 0 t₁ ∩ N ⁻¹' (trace M ζM) with hC
    have hCc : IsCompact C := isCompact_Icc.of_isClosed_subset
      (hct.preimage_isClosed_of_isClosed isClosed_Icc hM.isClosed_trace) inter_subset_left
    obtain ⟨t₀, ht₀, hmin⟩ := hCc.exists_isLeast
      ⟨t₁, ⟨zero_le, le_rfl⟩, show N t₁ ∈ trace M ζM from htouch ▸ ⟨u, huM, rfl⟩⟩
    have ht₀0 : t₀ ≠ 0 := fun e => hN0A ⟨T, hT, hα1, hα2⟩ (e ▸ ht₀.2)
    have ht₀ζ : (t₀ : ℝ≥0∞) < ζN := (ENNReal.coe_le_coe.2 ht₀.1.2).trans_lt ht₁ζ
    obtain ⟨τ, hτ, e⟩ := ht₀.2
    have hτlt : (τ : ℝ≥0∞) < ζM := by
      refine lt_of_le_of_ne hτ fun h => ?_
      have h1 := hend t₀ τ ht₀ζ h e.symm
      obtain rfl : τ = T := ENNReal.coe_injective (h.trans hT.symm)
      linarith
    have h1 := eventually_notMem_left hM hN hx hord hE hEM hτlt ht₀ζ e.symm
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, pos_iff_ne_zero.2 ht₀0⟩
    obtain ⟨b, hab, hbt⟩ := exists_between ha
    obtain ⟨v, hv, hvH⟩ := hN.fresh a b hab ((ENNReal.coe_le_coe.2 hbt.le).trans ht₀ζ.le)
    have hvt : v < t₀ := hv.2.trans_lt hbt
    have hvA : N v ∉ trace M ζM := fun h =>
      absurd (hmin ⟨⟨zero_le, hvt.le.trans ht₀.1.2⟩, h⟩) (not_le.2 hvt)
    have h2 : N v ∈ H \ trace M ζM := ⟨hvH.1, hvA⟩
    rw [← hVW.union] at h2
    rcases h2 with h2 | h2
    · exact hbelow v (hvt.trans_le ht₀.1.2) h2.1
    · exact hsub ⟨hv.1, hvt.le⟩ (hWl ▸ h2.1)

/-- The conclusion of `PairSide` for one pair of lines. -/
private def Near (P Q : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (u : ℝ≥0) : Prop :=
  ∃ N : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧ δ < u ∧
    (∀ s ∈ Ioo (u - δ) (u + δ), Q s ∈ closure (offLine P ζ (((N : ℂ) + 1) * I))) ∧
    ∃ s ∈ Ioo (u - δ) u, Q s ∈ offLine P ζ (((N : ℂ) + 1) * I)

/-- A line `P` ending left of its start, and a line `Q` which misses the region under `P`, is at the end point of `P`
at the time `u`, and shares no arc with `P` before. -/
private theorem near_of_miss {P Q : ℝ≥0 → ℂ} {ζ ζQ : ℝ≥0∞} (hP : GoodLine P ζ 0) (hQ : GoodLine Q ζQ 0)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) = ζ) (hw : (P T).re < 0)
    (hord : ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζQ → (c : ℝ≥0∞) < ζ → HasOrderedProperCompletions Q a P c)
    {u : ℝ≥0} (hu0 : 0 < u) (hu : (u : ℝ≥0∞) < ζQ) (heq : Q u = P T)
    (hnoarc : ∀ a b : ℝ≥0, a < b → b ≤ u → ¬ Q '' Ioo a b ⊆ P '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) :
    Near P Q ζ u := by
  obtain ⟨E, hE, hEP, hEr, hEray⟩ := hP.exists_proper
  set A : Set ℂ := P '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} with hA
  set w : ℝ := (P T).re with hwdef
  have hyim : (P T).im = 0 := hP.endReal T hT
  have hy : P T = (w : ℂ) := Complex.ext (by simp [hwdef]) (by simpa using hyim)
  have hmiss : Disjoint (trace Q ζQ) (leftSide E ∩ H) := by
    refine misses_left hP hQ le_rfl hord (fun t s _ hs _ => ?_) rfl hE hEP hEr hEray
    have : s = T := by
      rw [← hT] at hs
      exact_mod_cast hs
    rw [this]
    exact hw
  have hsides : Sides A (leftSide E ∩ H) (rightSide E ∩ H) :=
    sides_of_proper hP hE hEP fun s hs => (hEr s hs).choose_spec.2.1
  have hE00 : E 0 = 0 := by rw [hEP 0 (by simp), hP.zero]; simp
  have hE0 : (E 0).im = 0 := by simp [hE00]
  have hAE : A ⊆ range E := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hEP s hs⟩
  have hAset : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} = Icc 0 T := by
    ext t
    simp [← hT]
  have hAc : IsCompact A := by
    rw [hA, hAset]
    exact isCompact_Icc.image_of_continuousOn (hAset ▸ hP.cont)
  obtain ⟨R₀, hR₀⟩ := hAc.isBounded.exists_norm_le
  set R : ℝ := max R₀ 0 + |w| + 1 with hR
  have hRA : ∀ z : ℂ, R ≤ ‖z‖ → z ∉ A := by
    intro z hz hzA
    have h1 := hR₀ z hzA
    have h2 := le_max_left R₀ 0
    have h3 := abs_nonneg w
    linarith
  have hwR : -R < w - 1 / 2 := by
    have h1 := neg_abs_le w
    have h2 := le_max_right R₀ 0
    linarith
  have hR0 : 0 < R := by
    have h1 := abs_nonneg w
    have h2 := le_max_right R₀ 0
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, ?_⟩
  set p₀ : ℂ := ((n : ℂ) + 1) * I with hp₀
  set V : Set ℂ := offLine P ζ p₀ with hV
  have hVdef : V = connectedComponentIn (H \ A) p₀ := rfl
  -- points under no control of the line
  have hreal : ∀ x : ℝ, x < w → (x : ℂ) ∉ A := by
    rintro x hx ⟨s, hs, e⟩
    have hsT : s ≤ T := by rw [← hT] at hs; exact_mod_cast hs
    have h1 := hP.real_side hT hsT (by rw [e]; simp)
    rw [e, ofReal_re] at h1
    have h2 : (x - w) * (0 - w) < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hx) (by linarith)
    exact absurd h1 (not_le.2 h2)
  -- the side under the end point is not met from below
  have hlow : ∀ z : ℂ, z.re < 0 → z.im ≤ 0 → z ∉ seedRayClosure E → z ∈ leftSide E := by
    intro z hzre hzim hz
    have hll : lowerLeft 0 ⊆ (seedRayClosure E)ᶜ := by
      rintro v ⟨hvre, hvim⟩ (⟨s, rfl⟩ | ⟨hre, -⟩)
      · exact absurd (hE.2.2.1 s) (not_le.2 hvim)
      · rw [hE00] at hre
        simp at hre
        exact absurd hre (ne_of_lt hvre)
    have hcl : z ∈ closure (lowerLeft 0) := by
      have ht : Tendsto (fun s : ℝ => z - (s : ℂ) * I) (𝓝[>] 0) (𝓝 z) := by
        have : Continuous (fun s : ℝ => z - (s : ℂ) * I) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0 : ℝ) < s := hs
      refine ⟨by simpa using hzre, ?_⟩
      simp
      linarith
    have hconv : Convex ℝ (lowerLeft 0) :=
      (convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_lt 0)
    have hpc : IsPreconnected (insert z (lowerLeft 0)) :=
      hconv.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
    have href : E 0 - 1 - I ∈ lowerLeft 0 := by
      constructor <;> simp [hE00]
    exact hpc.subset_connectedComponentIn (mem_insert_of_mem _ href) (insert_subset hz hll) (mem_insert _ _)
  have hdisj := disjoint_leftSide_rightSide hE hE0
  -- the local piece of the other side
  set ρ : ℝ := -w / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hET : E T = P T := hEP T hT.le
  obtain ⟨C, hCpc, hCsub, hCoff, hCev⟩ :=
    side_facts (S := rightSide) (Or.inr rfl) hE hE0 T (V := ball (P T) ρ) (by rw [hET]; exact ball_mem_nhds _ hρ0)
  rw [hET] at hCev
  have hball : ∀ z ∈ ball (P T) ρ, z.re < 0 := by
    intro z hz
    have h1 := (abs_re_le_norm (z - P T)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_re, ← hwdef] at h1
    have h2 := le_abs_self (z.re - w)
    linarith
  have hup : ∀ z ∈ ball (P T) ρ, z ∈ rightSide E → z ∈ H := by
    intro z hz hzR
    by_contra h
    have hzim : z.im ≤ 0 := not_lt.1 h
    have hzoff : z ∉ seedRayClosure E := connectedComponentIn_subset _ _ hzR
    exact hdisj.notMem_of_mem_left (hlow z (hball z hz) hzim hzoff) hzR
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff_ball.1 hCev
  set m : ℝ := min (min η₀ ρ) 1 with hm
  have hm0 : 0 < m := lt_min (lt_min hη₀ hρ0) one_pos
  have hmη : m ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hmρ : m ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  set x₀ : ℝ := w - m / 8 with hx₀
  set x₁ : ℝ := w - m / 4 with hx₁
  set K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-R - 1) x₀ with hK
  have hKc : IsCompact K := isCompact_Icc.image continuous_ofReal
  have hKA : Disjoint K A := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hreal x (lt_of_le_of_lt hx.2 (by rw [hx₀]; linarith))
  obtain ⟨ε, hε, hthick⟩ := hKA.exists_thickenings hKc hAc.isClosed
  set B₁ : Set ℂ := {z | -R - 1 ≤ z.re} ∩ {z | z.re ≤ x₀} ∩ {z | 0 < z.im} ∩ {z | z.im < ε} with hB₁
  set B₂ : Set ℂ := {z | z.re < -R} ∩ {z | 0 < z.im} with hB₂
  set B₃ : Set ℂ := {z | R < z.im} with hB₃
  have h1sub : B₁ ⊆ H \ A := by
    rintro z ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h3, fun hzA => ?_⟩
    have hzK : z ∈ thickening ε K := by
      refine mem_thickening_iff.2 ⟨(z.re : ℂ), ⟨z.re, ⟨h1, h2⟩, rfl⟩, ?_⟩
      have h5 : z - (z.re : ℂ) = (z.im : ℂ) * I := by
        conv_lhs => lhs; rw [← re_add_im z]
        ring
      rw [dist_eq_norm, h5, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]
      exact h4
    exact hthick.notMem_of_mem_left hzK (self_subset_thickening hε _ hzA)
  have h2sub : B₂ ⊆ H \ A := by
    rintro z ⟨h1, h2⟩
    refine ⟨h2, hRA z ?_⟩
    have h3 := abs_re_le_norm z
    have h4 := neg_le_abs z.re
    have h5 : z.re < -R := h1
    linarith
  have h3sub : B₃ ⊆ H \ A := by
    intro z hz
    have h1 : R < z.im := hz
    exact ⟨hR0.trans h1, hRA z (h1.le.trans ((le_abs_self _).trans (abs_im_le_norm z)))⟩
  have c1 : IsPreconnected B₁ :=
    ((((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter (convex_halfSpace_im_gt 0)).inter
      (convex_halfSpace_im_lt _)).isPreconnected
  have c2 : IsPreconnected B₂ := ((convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have c3 : IsPreconnected B₃ := (convex_halfSpace_im_gt R).isPreconnected
  have h23 : IsPreconnected (B₂ ∪ B₃) := by
    refine IsPreconnected.union (⟨-R - 1, R + 1⟩ : ℂ) ?_ ?_ c2 c3
    · exact ⟨show (-R - 1 : ℝ) < -R by linarith, show (0 : ℝ) < R + 1 by linarith⟩
    · exact show R < R + 1 by linarith
  have h123 : IsPreconnected (B₁ ∪ (B₂ ∪ B₃)) := by
    refine IsPreconnected.union (⟨-R - 1 / 2, min ε 1 / 2⟩ : ℂ) ?_ (Or.inl ?_) c1 h23
    · have h1 : 0 < min ε 1 := lt_min hε one_pos
      have h2 := min_le_left ε 1
      refine ⟨⟨⟨show (-R - 1 : ℝ) ≤ -R - 1 / 2 by linarith, show (-R - 1 / 2 : ℝ) ≤ x₀ from ?_⟩,
        show (0 : ℝ) < min ε 1 / 2 by linarith⟩, show min ε 1 / 2 < ε by linarith⟩
      rw [hx₀]
      linarith
    · have h1 : 0 < min ε 1 := lt_min hε one_pos
      exact ⟨show (-R - 1 / 2 : ℝ) < -R by linarith, show (0 : ℝ) < min ε 1 / 2 by linarith⟩
  have hp₀3 : p₀ ∈ B₃ := by
    show R < p₀.im
    have : p₀.im = (n : ℝ) + 1 := by simp [hp₀]
    rw [this]
    linarith
  have hBV : B₁ ∪ (B₂ ∪ B₃) ⊆ V :=
    h123.subset_connectedComponentIn (Or.inr (Or.inr hp₀3)) (union_subset h1sub (union_subset h2sub h3sub))
  -- the local piece meets the far region
  have hCH : C ⊆ H \ A := by
    intro z hz
    have h1 := hCsub hz
    exact ⟨hup z h1.2 h1.1, fun hzA => hCoff hz (Or.inl (hAE hzA))⟩
  have hx₁E : (x₁ : ℂ) ∈ closure (rightSide E) := by
    refine seedRayClosure_subset_closure_rightSide hE hE0 (Or.inl (hEray T hT x₁ ?_))
    rw [← hwdef]
    exact mul_neg_of_neg_of_pos (by rw [hx₁]; linarith) (by linarith)
  obtain ⟨z, hzR, hzd⟩ := Metric.mem_closure_iff.1 hx₁E (min ε (m / 16)) (lt_min hε (by linarith))
  have hzd' : ‖z - (x₁ : ℂ)‖ < min ε (m / 16) := by rwa [dist_comm, dist_eq_norm] at hzd
  have hzy : z ∈ ball (P T) m := by
    rw [mem_ball, hy]
    have h1 : dist (x₁ : ℂ) (w : ℂ) = m / 4 := by
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx₁,
        show w - m / 4 - w = -(m / 4) by ring, abs_neg, abs_of_pos (by linarith)]
    have h2 : dist z (x₁ : ℂ) < m / 16 := by
      rw [dist_eq_norm]
      exact hzd'.trans_le (min_le_right _ _)
    have h3 := dist_triangle z (x₁ : ℂ) (w : ℂ)
    linarith
  have hzH : z ∈ H := hup z (ball_subset_ball hmρ hzy) hzR
  have hzC : z ∈ C := hη z (ball_subset_ball hmη hzy) hzR
  have hzB : z ∈ B₁ := by
    have h1 := (abs_re_le_norm (z - (x₁ : ℂ))).trans_lt (hzd'.trans_le (min_le_right _ _))
    have h2 := (abs_im_le_norm (z - (x₁ : ℂ))).trans_lt (hzd'.trans_le (min_le_left _ _))
    rw [sub_re, ofReal_re, abs_lt] at h1
    rw [sub_im, ofReal_im, sub_zero, abs_lt] at h2
    refine ⟨⟨⟨show -R - 1 ≤ z.re from ?_, show z.re ≤ x₀ from ?_⟩, hzH⟩, h2.2⟩
    · rw [hx₁] at h1
      linarith [h1.1]
    · rw [hx₁] at h1
      rw [hx₀]
      linarith [h1.2]
  have hCV : C ⊆ V := by
    have hVpc : IsPreconnected V := isPreconnected_connectedComponentIn
    have hzV : z ∈ V := hBV (Or.inl hzB)
    have h1 : IsPreconnected (V ∪ C) := IsPreconnected.union z hzV hzC hVpc hCpc
    have h2 : V ∪ C ⊆ H \ A := union_subset (connectedComponentIn_subset _ _) hCH
    exact subset_union_right.trans
      (h1.subset_connectedComponentIn (Or.inl (hBV (Or.inr (Or.inr hp₀3)))) h2)
  have hnear : ∀ v ∈ ball (P T) m, v ∈ rightSide E → v ∈ V := fun v hv hvR =>
    hCV (hη v (ball_subset_ball hmη hv) hvR)
  -- the other line near the time `u`
  have hmem : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζQ → Q s ∈ ball (P T) m → Q s ∈ H → Q s ∈ closure V ∧ (Q s ∉ A → Q s ∈ V) := by
    intro s hs hsb hsH
    have hout : Q s ∉ A → Q s ∈ V := by
      intro hsA
      have h1 : Q s ∈ (leftSide E ∩ H) ∪ (rightSide E ∩ H) := by
        rw [hsides.union]
        exact ⟨hsH, hsA⟩
      rcases h1 with h1 | h1
      · exact absurd h1 (hmiss.notMem_of_mem_left ⟨s, hs, rfl⟩)
      · exact hnear _ hsb h1.1
    refine ⟨?_, hout⟩
    by_cases hsA : Q s ∈ A
    swap
    · exact subset_closure (hout hsA)
    have h1 := hsides.adhR ⟨hsA, hsH⟩
    refine mem_closure_iff_nhds.2 fun W hW => ?_
    obtain ⟨v, ⟨hvW, hvb⟩, hvR⟩ := mem_closure_iff_nhds.1 h1 _ (inter_mem hW (isOpen_ball.mem_nhds hsb))
    exact ⟨v, hvW, hnear v hvb hvR.1⟩
  have hcu : ContinuousAt Q u := hQ.continuousAt hu
  have h1 : ∀ᶠ s in 𝓝 u, Q s ∈ ball (P T) m := hcu.eventually (heq ▸ isOpen_ball.mem_nhds (mem_ball_self hm0))
  have h2 : ∀ᶠ s : ℝ≥0 in 𝓝 u, (s : ℝ≥0∞) < ζQ := (ENNReal.continuous_coe.tendsto u).eventually (gt_mem_nhds hu)
  obtain ⟨d, hd, hdsub⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  set δ : ℝ≥0 := min (Real.toNNReal (d / 2)) (u / 2) with hδ
  have hδ0 : 0 < δ := lt_min (Real.toNNReal_pos.2 (by linarith)) (div_pos hu0 two_pos)
  have hδu : δ < u := (min_le_right _ _).trans_lt (NNReal.half_lt_self hu0.ne')
  have hδd : (δ : ℝ) ≤ d / 2 := by
    have h : δ ≤ Real.toNNReal (d / 2) := min_le_left _ _
    have h' := NNReal.coe_le_coe.2 h
    rwa [Real.coe_toNNReal _ (by linarith)] at h'
  have hwin : ∀ s ∈ Ioo (u - δ) (u + δ), Q s ∈ ball (P T) m ∧ (s : ℝ≥0∞) < ζQ := by
    intro s hs
    refine hdsub s ?_
    rw [mem_ball, NNReal.dist_eq, abs_lt]
    have h3 := NNReal.coe_lt_coe.2 hs.1
    have h4 := NNReal.coe_lt_coe.2 hs.2
    rw [NNReal.coe_sub hδu.le] at h3
    rw [NNReal.coe_add] at h4
    constructor <;> linarith
  -- times in the half-plane are dense
  have hfresh : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζQ → ∀ W ∈ 𝓝 s, ∃ s' ∈ W, (s' : ℝ≥0∞) ≤ ζQ ∧ Q s' ∈ H := by
    intro s hs W hW
    have h3 : ∀ᶠ v : ℝ≥0 in 𝓝 s, (v : ℝ≥0∞) < ζQ := (ENNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds hs)
    obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and hW h3)
    set h : ℝ≥0 := Real.toNNReal (e / 2) with hh
    have hh0 : 0 < h := Real.toNNReal_pos.2 (by linarith)
    have hhe : (h : ℝ) = e / 2 := Real.coe_toNNReal _ (by linarith)
    have hin : ∀ v ∈ Icc s (s + h), v ∈ ball s e := by
      intro v hv
      rw [mem_ball, NNReal.dist_eq, abs_lt]
      have h4 := NNReal.coe_le_coe.2 hv.1
      have h5 := NNReal.coe_le_coe.2 hv.2
      rw [NNReal.coe_add, hhe] at h5
      constructor <;> linarith
    have hend : ((s + h : ℝ≥0) : ℝ≥0∞) ≤ ζQ := (hesub _ (hin _ ⟨le_self_add, le_rfl⟩)).2.le
    obtain ⟨s', hs', hsH, -⟩ := hQ.fresh s (s + h) (lt_add_of_pos_right _ hh0) hend
    have h6 := hesub s' (hin s' ⟨hs'.1.le, hs'.2⟩)
    exact ⟨s', h6.1, h6.2.le, hsH⟩
  refine ⟨δ, hδ0, hδu, fun s hs => ?_, ?_⟩
  · have hsζ := (hwin s hs).2
    refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (hQ.continuousAt hsζ)
    refine Filter.frequently_iff.2 fun {W} hW => ?_
    obtain ⟨s', hs', hs'ζ, hs'H⟩ := hfresh s hsζ _ (inter_mem hW (isOpen_Ioo.mem_nhds hs))
    exact ⟨s', hs'.1, (hmem s' hs'ζ (hwin s' hs'.2).1 hs'H).1⟩
  · have hlt : u - δ < u := tsub_lt_self hu0 hδ0
    obtain ⟨_, ⟨s, hs, rfl⟩, hsA⟩ := Set.not_subset.1 (hnoarc (u - δ) u hlt le_rfl)
    have hsu : s ∈ Ioo (u - δ) (u + δ) := ⟨hs.1, hs.2.trans (lt_add_of_pos_right _ hδ0)⟩
    have hsζ := (hwin s hsu).2
    have h3 : ∀ᶠ v in 𝓝 s, Q v ∉ A := (hQ.continuousAt hsζ).eventually (hAc.isClosed.isOpen_compl.mem_nhds hsA)
    obtain ⟨s', ⟨hs'A, hs'I⟩, hs'ζ, hs'H⟩ := hfresh s hsζ _ (inter_mem h3 (isOpen_Ioo.mem_nhds hs))
    have hs'u : s' ∈ Ioo (u - δ) (u + δ) := ⟨hs'I.1, hs'I.2.trans (lt_add_of_pos_right _ hδ0)⟩
    exact ⟨s', hs'I, (hmem s' hs'ζ (hwin s' hs'u).1 hs'H).2 hs'A⟩

/-- An arc of one simple line inside the trace of another one is an arc of the other one. -/
private theorem arc_swap {P Q : ℝ≥0 → ℂ} {ζ ζQ : ℝ≥0∞} (hP : GoodLine P ζ 0) (hQ : GoodLine Q ζQ 0)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) = ζ) {a b : ℝ≥0} (hab : a < b) (hb : (b : ℝ≥0∞) ≤ ζQ)
    (hsub : Q '' Ioo a b ⊆ P '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) :
    ∃ c d : ℝ≥0, c < d ∧ d < T ∧ P '' Ioo c d ⊆ Q '' Icc 0 b := by
  have hset : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} = Icc 0 T := by
    ext t
    simp [← hT]
  have hPc : ContinuousOn P (Icc 0 T) := hset ▸ hP.cont
  have hPi : InjOn P (Icc 0 T) := hset ▸ hP.inj
  rw [hset] at hsub
  obtain ⟨a', haa, hab'⟩ := exists_between hab
  obtain ⟨b', hab'', hbb⟩ := exists_between hab'
  have hKsub : Icc a' b' ⊆ Ioo a b := fun s hs => ⟨haa.trans_le hs.1, hs.2.trans_lt hbb⟩
  have hKζ : Icc a' b' ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζQ} := fun s hs =>
    (ENNReal.coe_le_coe.2 (hs.2.trans hbb.le)).trans hb
  set X : Set ℂ := Q '' Icc a' b' with hX
  have hXpc : IsPreconnected X := isPreconnected_Icc.image _ (hQ.cont.mono hKζ)
  have hXc : IsCompact X := isCompact_Icc.image_of_continuousOn (hQ.cont.mono hKζ)
  have hXP : X ⊆ P '' Icc 0 T := (image_mono hKsub).trans hsub
  set J : Set ℝ≥0 := Icc 0 T ∩ P ⁻¹' X with hJ
  have hJc : IsCompact J :=
    isCompact_Icc.of_isClosed_subset (hPc.preimage_isClosed_of_isClosed isClosed_Icc hXc.isClosed) inter_subset_left
  have hpart : ∀ t₁ ∈ J, ∀ t₂ ∈ J, ∀ t, t₁ ≤ t → t ≤ t₂ → t ∈ J := by
    intro t₁ h₁ t₂ h₂ t ht₁ ht₂
    have htI : t ∈ Icc 0 T := ⟨zero_le, ht₂.trans h₂.1.2⟩
    have c1 : IsClosed (P '' (J ∩ Iic t)) :=
      ((hJc.inter_right isClosed_Iic).image_of_continuousOn (hPc.mono (inter_subset_left.trans inter_subset_left))).isClosed
    have c2 : IsClosed (P '' (J ∩ Ici t)) :=
      ((hJc.inter_right isClosed_Ici).image_of_continuousOn (hPc.mono (inter_subset_left.trans inter_subset_left))).isClosed
    have hcov : X ⊆ P '' (J ∩ Iic t) ∪ P '' (J ∩ Ici t) := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := hXP hx
      rcases le_total s t with h | h
      · exact Or.inl ⟨s, ⟨⟨hs, hx⟩, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨⟨hs, hx⟩, h⟩, rfl⟩
    obtain ⟨x, -, ⟨s₁, hs₁, e₁⟩, s₂, hs₂, e₂⟩ :=
      isPreconnected_closed_iff.1 hXpc _ _ c1 c2 hcov
        ⟨P t₁, h₁.2, t₁, ⟨h₁, ht₁⟩, rfl⟩ ⟨P t₂, h₂.2, t₂, ⟨h₂, ht₂⟩, rfl⟩
    have he : s₁ = s₂ := hPi hs₁.1.1 hs₂.1.1 (e₁.trans e₂.symm)
    have : s₁ = t := le_antisymm hs₁.2 (he ▸ hs₂.2)
    exact this ▸ hs₁.1
  have hne : Q a' ≠ Q b' := fun h =>
    hab''.ne (hQ.inj (hKζ (left_mem_Icc.2 hab''.le)) (hKζ (right_mem_Icc.2 hab''.le)) h)
  obtain ⟨s₁, hs₁, e₁⟩ := hXP (mem_image_of_mem Q (left_mem_Icc.2 hab''.le))
  obtain ⟨s₂, hs₂, e₂⟩ := hXP (mem_image_of_mem Q (right_mem_Icc.2 hab''.le))
  have h₁J : s₁ ∈ J := ⟨hs₁, by rw [mem_preimage, e₁]; exact mem_image_of_mem Q (left_mem_Icc.2 hab''.le)⟩
  have h₂J : s₂ ∈ J := ⟨hs₂, by rw [mem_preimage, e₂]; exact mem_image_of_mem Q (right_mem_Icc.2 hab''.le)⟩
  have h12 : s₁ ≠ s₂ := fun h => hne (by rw [← e₁, ← e₂, h])
  obtain ⟨c, d, hcd, hcJ, hdJ⟩ : ∃ c d : ℝ≥0, c < d ∧ c ∈ J ∧ d ∈ J := by
    rcases h12.lt_or_gt with h | h
    exacts [⟨s₁, s₂, h, h₁J, h₂J⟩, ⟨s₂, s₁, h, h₂J, h₁J⟩]
  obtain ⟨m, hcm, hmd⟩ := exists_between hcd
  refine ⟨c, m, hcm, hmd.trans_le hdJ.1.2, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htJ : t ∈ J := hpart c hcJ d hdJ t ht.1.le (ht.2.le.trans hmd.le)
  obtain ⟨s, hs, e⟩ := htJ.2
  exact ⟨s, ⟨zero_le, hs.2.trans hbb.le⟩, e⟩

/-- An arc of one simple line, before its visit to the end point of the other one and inside the trace of the other,
lies before the end of the other one. -/
private theorem arc_before {P Q : ℝ≥0 → ℂ} {ζ ζQ : ℝ≥0∞} (hP : GoodLine P ζ 0) (hQ : GoodLine Q ζQ 0)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) = ζ) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < ζQ) (heq : Q u = P T)
    {a b : ℝ≥0} (hab : a < b) (hbu : b ≤ u) (hsub : Q '' Ioo a b ⊆ P '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) :
    ∃ p q c : ℝ≥0, p < q ∧ q < u ∧ c < T ∧ Q '' Ioo p q ⊆ P '' Icc 0 c := by
  have hset : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} = Icc 0 T := by
    ext t
    simp [← hT]
  have hPc : ContinuousOn P (Icc 0 T) := hset ▸ hP.cont
  rw [hset] at hsub
  obtain ⟨a', haa, hab'⟩ := exists_between hab
  obtain ⟨b', hab'', hbb⟩ := exists_between hab'
  have hKsub : Icc a' b' ⊆ Ioo a b := fun s hs => ⟨haa.trans_le hs.1, hs.2.trans_lt hbb⟩
  have hbu' : b' < u := hbb.trans_le hbu
  have hKζ : Icc a' b' ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζQ} := fun s hs =>
    (ENNReal.coe_le_coe.2 (hs.2.trans hbu'.le)).trans hu.le
  set X : Set ℂ := Q '' Icc a' b' with hX
  have hXc : IsCompact X := isCompact_Icc.image_of_continuousOn (hQ.cont.mono hKζ)
  set J : Set ℝ≥0 := Icc 0 T ∩ P ⁻¹' X with hJ
  have hJc : IsCompact J :=
    isCompact_Icc.of_isClosed_subset (hPc.preimage_isClosed_of_isClosed isClosed_Icc hXc.isClosed) inter_subset_left
  have hXJ : X ⊆ P '' J := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := (image_mono hKsub).trans hsub hx
    exact ⟨s, ⟨hs, hx⟩, rfl⟩
  have hJne : J.Nonempty := by
    obtain ⟨s, hs, -⟩ := hXJ (mem_image_of_mem Q (left_mem_Icc.2 hab''.le))
    exact ⟨s, hs⟩
  have hc := hJc.sSup_mem hJne
  have hcT : sSup J < T := by
    refine lt_of_le_of_ne hc.1.2 fun h => ?_
    have h1 : P T ∈ X := h ▸ hc.2
    obtain ⟨s, hs, e⟩ := h1
    have : s = u := hQ.inj (hKζ hs) hu.le (e.trans heq.symm)
    exact absurd (this ▸ hs.2) (not_le.2 hbu')
  refine ⟨a', b', sSup J, hab'', hbu', hcT, fun x hx => ?_⟩
  obtain ⟨s, hs, e⟩ := hXJ (image_mono Ioo_subset_Icc_self hx)
  exact ⟨s, ⟨zero_le, le_csSup hJc.bddAbove hs⟩, e⟩

private theorem offLine_reflect (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (N : ℕ) :
    offLine (reflectCurve η) ζ (((N : ℂ) + 1) * I) = refl '' offLine η ζ (((N : ℂ) + 1) * I) := by
  have hfix : reflHomeo (((N : ℂ) + 1) * I) = ((N : ℂ) + 1) * I := by
    show refl (((N : ℂ) + 1) * I) = ((N : ℂ) + 1) * I
    apply Complex.ext <;> simp [InteractingSLE.Supp9B.refl]
  have hset : reflHomeo '' (H \ η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ})
      = H \ reflectCurve η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} := by
    rw [image_sdiff reflHomeo.injective]
    congr 1
    · ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact refl_mem_H.2 hv
      · intro hz
        exact ⟨refl z, refl_mem_H.2 hz, InteractingSLE.Supp9B.refl_refl z⟩
    · rw [image_image]
      rfl
  unfold offLine
  by_cases h : ((N : ℂ) + 1) * I ∈ H \ η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}
  · have := reflHomeo.image_connectedComponentIn h
    rw [hset, hfix] at this
    exact this.symm
  · have h' : ((N : ℂ) + 1) * I ∉ H \ reflectCurve η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} := by
      rw [← hset, ← hfix, reflHomeo.injective.mem_set_image]
      exact h
    rw [connectedComponentIn_eq_empty h, connectedComponentIn_eq_empty h', image_empty]

private theorem near_reflect {P Q : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {u : ℝ≥0}
    (h : Near (reflectCurve P) (reflectCurve Q) ζ u) : Near P Q ζ u := by
  obtain ⟨N, δ, h0, hu, hcl, s, hs, hsV⟩ := h
  have hmem : ∀ (z : ℂ) (S : Set ℂ), refl z ∈ refl '' S ↔ z ∈ S := fun z S =>
    InteractingSLE.Supp9B.refl_injective.mem_set_image
  refine ⟨N, δ, h0, hu, fun t ht => ?_, s, hs, ?_⟩
  · have h1 := hcl t ht
    rw [offLine_reflect] at h1
    have h2 : closure (refl '' offLine P ζ (((N : ℂ) + 1) * I))
        = refl '' closure (offLine P ζ (((N : ℂ) + 1) * I)) := (reflHomeo.image_closure _).symm
    rw [h2] at h1
    exact (hmem _ _).1 h1
  · rw [offLine_reflect] at hsV
    exact (hmem _ _).1 hsV

/-- **`PairSide` holds.** -/
theorem pairSide_holds : PairSide := by
  intro κ θ₁ θ₂ hκ hκ4 hne _ c hc S _ Q _ Hf γ₁ γ₂ U₁ U₂ hpair _
  obtain ⟨hh, hη₁, hη₂⟩ := hpair
  set b : Steps := ⟨c.fn, c.jumps⟩ with hbdef
  have hb : b.valid := hc
  have hL₁ := ae_line Q κ 0 θ₁ hκ hκ4 b hb Hf hh γ₁ U₁ hη₁
  have hL₂ := ae_line Q κ 0 θ₂ hκ hκ4 b hb Hf hh γ₂ U₂ hη₂
  rcases hne.lt_or_gt with hθ | hθ
  · -- `θ₁ < θ₂`: the second line is the left one
    have hord := (InteractingSLE.Seal.Final.IsFlowLine_stays_right_of_lt hκ hκ4 hc le_rfl hθ hh hη₁ hη₂).1
    have hw0b := InteractingSLE.AuditFix.Cross.w0bStatement_zero_closed κ hκ hκ4 c.fn c.jumps hc 0 0 θ₁ θ₂ le_rfl hθ
      Q Hf hh γ₁ γ₂ U₁ U₂ hη₁ hη₂
    filter_upwards [hL₁, hL₂, hord, hw0b] with x h₁ h₂ ho hw
    intro T hT0 hT hside u hu0 hu heq
    rcases hside with ⟨h, -⟩ | ⟨-, hneg⟩
    · exact absurd h hθ.not_gt
    have hζ₁ : 0 < U₁ x := lt_of_le_of_lt zero_le hu
    have hζ₂ : 0 < U₂ x := by rw [← hT]; exact_mod_cast hT0
    have g₁ := goodLine h₁ hζ₁
    have g₂ := goodLine h₂ hζ₂
    refine near_of_miss g₂ g₁ hT hneg ho hu0 hu heq fun a a' haa ha' hsub => ?_
    obtain ⟨p, q, d, hpq, hqu, hdT, hQP⟩ := arc_before g₂ g₁ hT hu heq haa ha' hsub
    have hqζ : (q : ℝ≥0∞) < U₁ x := (ENNReal.coe_le_coe.2 hqu.le).trans_lt hu
    have hdζ : (d : ℝ≥0∞) < U₂ x := by rw [← hT]; exact_mod_cast hdT
    exact hw q d hqζ hdζ (ho q d hqζ hdζ) ⟨p, q, hpq, le_rfl, hQP⟩
  · -- `θ₂ < θ₁`: reflect
    have hord := (InteractingSLE.Seal.Final.IsFlowLine_stays_right_of_lt hκ hκ4 hc le_rfl hθ hh hη₂ hη₁).1
    have hw0b := InteractingSLE.AuditFix.Cross.w0bStatement_zero_closed κ hκ hκ4 c.fn c.jumps hc 0 0 θ₂ θ₁ le_rfl hθ
      Q Hf hh γ₂ γ₁ U₂ U₁ hη₂ hη₁
    filter_upwards [hL₁, hL₂, hord, hw0b] with x h₁ h₂ ho hw
    intro T hT0 hT hside u hu0 hu heq
    rcases hside with ⟨-, hpos⟩ | ⟨h, -⟩
    swap
    · exact absurd h hθ.not_gt
    have hζ₁ : 0 < U₁ x := lt_of_le_of_lt zero_le hu
    have hζ₂ : 0 < U₂ x := by rw [← hT]; exact_mod_cast hT0
    have g₁ := goodLine h₁ hζ₁
    have g₂ := goodLine h₂ hζ₂
    have r₁ : GoodLine (reflectCurve (γ₁ x)) (U₁ x) 0 := by simpa using goodLine_reflect g₁
    have r₂ : GoodLine (reflectCurve (γ₂ x)) (U₂ x) 0 := by simpa using goodLine_reflect g₂
    refine near_reflect (near_of_miss r₂ r₁ hT ?_ ?_ hu0 hu (congrArg InteractingSLE.Supp9B.refl heq) ?_)
    · simpa [reflectCurve, InteractingSLE.Supp9B.refl] using hpos
    · exact fun a c ha hc' => InteractingSLE.Supp9B.hasOrderedProperCompletions_reflect (ho c a hc' ha)
        (by simp [g₂.zero]) (by simp [g₁.zero]) (by simp [g₁.zero, g₂.zero])
    intro a a' haa ha' hsub
    have ha'ζ : (a' : ℝ≥0∞) ≤ U₁ x := (ENNReal.coe_le_coe.2 ha').trans hu.le
    have hsub' : γ₁ x '' Ioo a a' ⊆ γ₂ x '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ U₂ x} := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, e⟩ := hsub ⟨s, hs, rfl⟩
      exact ⟨t, ht, InteractingSLE.Supp9B.refl_injective e⟩
    obtain ⟨p, q, hpq, hqT, hPQ⟩ := arc_swap g₂ g₁ hT haa ha'ζ hsub'
    have hqζ : (q : ℝ≥0∞) < U₂ x := by rw [← hT]; exact_mod_cast hqT
    have ha'ζ' : (a' : ℝ≥0∞) < U₁ x := (ENNReal.coe_le_coe.2 ha').trans_lt hu
    exact hw q a' hqζ ha'ζ' (ho q a' hqζ ha'ζ') ⟨p, q, hpq, le_rfl, hPQ⟩

end IGBlueprint.PrintedIV.P8a

#print axioms IGBlueprint.PrintedIV.P8a.pairSide_holds
