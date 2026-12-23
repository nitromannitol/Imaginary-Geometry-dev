import IGBlueprint.Lib.N47_2FinLawPal

/-!
# Node 47.2, step `LawStep`: a code of a cell is the component chart up to a dilation

`Rel.same`: **the map and the lift of a code are those of the normalized component chart, up to a dilation.** So the code of a cell is
determined by the walks, up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {p : Word × ℝ} {L R c₀ : Curve} {n : ℕ} {c : Cod} {sp : SphereMap} {g : ℂ → ℂ} {a : ℂ → ℝ} {T : ℂ → ℂ → ℝ}
  {C : Chamber} {V : Set ℂ} {ch : InteractingSLE.Chart}

theorem Cod.tn_cont (c : Cod) : ContinuousOn (Function.uncurry c.tn) {q | q.1 ∈ closure H ∧ q.2 ∈ closure H ∧ q.1 ≠ q.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun q : {q : ℂ × ℂ | q.1 ∈ closure H ∧ q.2 ∈ closure H ∧ q.1 ≠ q.2} =>
      (⟨(⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2.1⟩), fun e => q.2.2.2 (congrArg Subtype.val e)⟩ : Dm) := by fun_prop
  refine (c.2.1.1.continuous.comp h1).congr fun q => ?_
  show _ = c.tn q.1.1 q.1.2
  rw [Cod.tn, dite_eq_left ⟨⟨q.2.1, q.2.2.1⟩, q.2.2.2⟩]
  rfl

theorem Cod.th_cont (c : Cod) : ContinuousOn c.th (Ico (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine c.2.2.2.1.continuous.congr fun q => ?_
  show _ = c.th q.1
  rw [Cod.th, dite_eq_left q.2]

theorem Rel.pairLift (h : Rel K p L R n c) : PairLift (closure H) c.f c.tn := ⟨c.tn_cont, h.pair⟩

/-- **A code of a cell is the component chart up to a dilation.** -/
theorem Rel.same (hf : frontierOrder L R c₀) (hc : Rel K p L R n c) (hcel : Cel L R V ch C) (hn : planeList n ∈ V)
    (hG : Geom L R sp g) (hg : ∀ z ∈ H, g z = ch.2.1 z) (hT : Follows L R g a T) :
    c.f '' H = V ∧ c.sp (pt 0) = C.leave ∧ c.sp pole = C.enter ∧
      ∃ β : ℝ, 0 < β ∧ (∀ z ∈ closure H, g z = c.f (β * z)) ∧ ∀ z ∈ H, a z = c.ar (β * z) := by
  obtain ⟨z₀, hz₀, e₀⟩ := hc.base
  obtain ⟨h1, h2, h3, β, hβ, hs⟩ := hc.geom.scale hf hcel hz₀ (by rw [e₀]; exact hn)
  have hgc : ∀ z ∈ closure H, g z = c.f (β * z) := by
    have h4 : EqOn g (fun z => c.f (β * z)) H := fun z hz => (hg z hz).trans (hs z hz)
    exact h4.of_subset_closure hG.gcont (hc.geom.gcont.comp (continuous_const.mul continuous_id).continuousOn fun z hz => dil_mem hβ hz)
      subset_closure subset_rfl
  refine ⟨h1, h2, h3, β, hβ, hgc, ?_⟩
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hP := pair_dil hβ hc.pairLift hgc
  -- the constant is zero
  obtain ⟨s, h0, htt, ht1, hx, hy, hi, ex, ey, hth, hlim, hpin⟩ := hc.pin
  have hsimp : (s.select L R).Simple ∧ halfChord (s.select L R) := by
    cases s; exacts [⟨hf.1, hf.2.2.1⟩, ⟨hf.2.1, hf.2.2.2.1⟩]
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hsimp.1 hsimp.2
  set W := vl (s.select L R) with hW
  have ht : c.t ∈ Ico (0 : ℝ) 1 := ⟨h0, htt.trans ht1⟩
  have ht' : c.t' ∈ Ico (0 : ℝ) 1 := ⟨h0.trans htt.le, ht1⟩
  have hdiv : ∀ {x : ℝ}, x ∈ s.ray → x / β ∈ s.ray := fun {x} hx => by
    have h1 : 0 < s.sign * x := hx
    show 0 < s.sign * (x / β)
    rw [← mul_div_assoc]; exact div_pos h1 hβ
  have hcast : ∀ x : ℝ, (β : ℂ) * ((x / β : ℝ) : ℂ) = x := fun x => by
    rw [Complex.ofReal_div]; field_simp
  have hgx : ∀ x : ℝ, g ((x / β : ℝ) : ℂ) = c.f x := fun x => by rw [hgc _ (real_cl _), hcast]
  have e1 : g ((c.x / β : ℝ) : ℂ) = W c.t := by
    rw [hgx]; show _ = value ((s.select L R).run c.t); rw [ex]; rfl
  have e2 : g ((c.y / β : ℝ) : ℂ) = W c.t' := by
    rw [hgx]; show _ = value ((s.select L R).run c.t'); rw [ey]; rfl
  have him : 0 < (W c.t).im := by
    obtain ⟨w, hw, e⟩ := hi c.t ⟨le_rfl, htt.le⟩
    show 0 < (value ((s.select L R).run c.t)).im
    rw [← e]; exact hw
  have k1 := hT.turn s _ (hdiv hx) _ (hdiv hy) c.t c.t' h0 htt ht1 e1 him e2
  have k2 := th_unique p1 p3 h0 htt ht1 (c.th_cont.mono fun r hr => ⟨ht'.1.trans hr.1, hr.2⟩) hth hlim
  have hxy : c.x ≠ c.y := fun e => by
    have h3 : W c.t = W c.t' := by rw [← e1, ← e2, e]
    exact htt.ne (p1.inj ht ht' h3)
  have hxy' : ((c.x / β : ℝ) : ℂ) ≠ ((c.y / β : ℝ) : ℂ) := fun e => hxy (by
    have := Complex.ofReal_injective e
    field_simp at this
    exact this)
  have k3 : T ((c.x / β : ℝ) : ℂ) ((c.y / β : ℝ) : ℂ) = c.tn c.x c.y := by
    have : T ((c.x / β : ℝ) : ℂ) ((c.y / β : ℝ) : ℂ) + s.select π 0 = c.tn c.x c.y + s.select π 0 := by
      rw [k1, ← k2, hpin]
    exact add_right_cancel this
  have key : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → T z w = c.tn (β * z) (β * w) := fun z hz w hw hzw => by
    have h4 := pair_const hT.pair hP hz hw hzw (real_cl _) (real_cl _) hxy'
    rw [hcast, hcast, k3, sub_self] at h4
    linarith
  intro z hz
  have h5 := hc.arg _ (dil_memH hβ hz)
  have h6 : Tendsto (fun m : ℕ => z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) / β) atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · have h7 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h8 := (h7.div_const (β : ℂ)).const_add z
      simpa using h8
    · intro e
      have h7 : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) / β = 0 := by simpa using e
      rcases div_eq_zero_iff.1 h7 with h8 | h8
      · have h9 : (1 / ((m : ℝ) + 1) : ℝ) = 0 := by exact_mod_cast h8
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact this.ne' h9
      · exact hβ' h8
  refine tendsto_nhds_unique ((hT.diag z hz).comp h6) (h5.congr fun m => ?_)
  have hz1 : z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) / β ∈ H := by
    show 0 < (z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) / β).im
    rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  have hne : z ≠ z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) / β := fun e => by
    have h7 : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) / β = 0 := by simpa using e.symm
    rcases div_eq_zero_iff.1 h7 with h8 | h8
    · have h9 : (1 / ((m : ℝ) + 1) : ℝ) = 0 := by exact_mod_cast h8
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact this.ne' h9
    · exact hβ' h8
  show _ = T z (z + _)
  rw [key z (subset_closure hz) _ (subset_closure hz1) hne, mul_add, mul_div_cancel₀ _ hβ']

end IGBlueprint.Lib.N47_2FinLaw
