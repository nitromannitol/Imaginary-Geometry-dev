import IGBlueprint.Lib.N32_3FinBd
import IGBlueprint.Lib.N29_7FinRec

/-!
# Node 32.3, step `PastStep`: the closed band determines the two rays

`down_sub`, `up_sub'`: the complement of a closed band has a lower and an upper part, told apart by the height. `range_eq`: a proper
line is determined by its lower side. `same_ray`: two rays with one trace are equal, since the capacity gives the time back.
`band_rays`: equal closed bands have equal rays.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

section Lines

variable {f g f₁ g₁ : ℝ → ℂ}

/-- The lower part of the complement of a band is in the lower part of every band with the same complement. -/
theorem down_sub (hf : ProperLine f) (hf₁ : ProperLine f₁) (hg₁ : ProperLine g₁) (h₁ : downSet f₁ ⊆ downSet g₁)
    (h : downSet f ⊆ downSet f₁ ∪ upSet g₁) : downSet f ⊆ downSet f₁ := by
  have hdis : Disjoint (downSet f₁) (upSet g₁) := hg₁.sides.2.2.1.symm.mono_left h₁
  obtain ⟨-, -, -, -, -, hc, -, ⟨Y, hY⟩⟩ := hf.sides
  obtain ⟨-, hD, -, -, -, -, -, ⟨Y', hY'⟩⟩ := hf₁.sides
  refine (hc.subset_or_subset hD hg₁.sides.1 hdis h).resolve_right fun h2 => ?_
  exact Set.disjoint_left.1 hdis (hY' _ (min_le_right Y Y')) (h2 (hY _ (min_le_left Y Y')))

/-- The same for the upper parts. -/
theorem up_sub' (hg : ProperLine g) (hf₁ : ProperLine f₁) (hg₁ : ProperLine g₁) (h₁ : downSet f₁ ⊆ downSet g₁)
    (h : upSet g ⊆ downSet f₁ ∪ upSet g₁) : upSet g ⊆ upSet g₁ := by
  have hdis : Disjoint (downSet f₁) (upSet g₁) := hg₁.sides.2.2.1.symm.mono_left h₁
  obtain ⟨-, -, -, -, hc, -, ⟨Y, hY⟩, -⟩ := hg.sides
  obtain ⟨hU, -, -, -, -, -, ⟨Y', hY'⟩, -⟩ := hg₁.sides
  refine (hc.subset_or_subset hf₁.sides.2.1 hU hdis h).resolve_left fun h2 => ?_
  exact Set.disjoint_left.1 hdis (h2 (hY _ (le_max_left Y Y'))) (hY' _ (le_max_right Y Y'))

/-- A proper line is the boundary of its lower side. -/
theorem range_down (hf : ProperLine f) : range f = closure (downSet f) \ downSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  refine Subset.antisymm (fun p hp => ⟨(hf.subset_closure_sides hp).2, fun h => ?_⟩) fun p hp => ?_
  · exact (hcov.le (Or.inr h)) hp
  · by_contra h
    exact (hcov.ge h).elim (fun h1 => Set.disjoint_left.1 (hdis.closure_right hU) h1 hp.1) hp.2

/-- A proper line is the boundary of its upper side. -/
theorem range_up (hf : ProperLine f) : range f = closure (upSet f) \ upSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  refine Subset.antisymm (fun p hp => ⟨(hf.subset_closure_sides hp).1, fun h => ?_⟩) fun p hp => ?_
  · exact (hcov.le (Or.inl h)) hp
  · by_contra h
    exact (hcov.ge h).elim hp.2 fun h1 => Set.disjoint_left.1 (hdis.symm.closure_right hD) h1 hp.1

/-- Two proper lines with one range differ by an increasing change of time. -/
theorem same_line (hf : ProperLine f) (hf₁ : ProperLine f₁) (h : range f = range f₁) :
    ∃ φ : ℝ ≃o ℝ, ∀ r, f₁ (φ r) = f r := by
  let R := Function.invFun f₁ ∘ f
  have hR : ∀ r, f₁ (R r) = f r := fun r => Function.invFun_eq (h.le (mem_range_self r))
  have hRc : Continuous R := continuousOn_univ.1 ((N29_1.continuousOn_time hf₁).comp hf.cont.continuousOn
    fun r _ => h.le (mem_range_self r))
  have hRi : Function.Injective R := fun p q hpq => hf.inj (by rw [← hR p, ← hR q, hpq])
  have hRs : Function.Surjective R := fun q => by
    obtain ⟨p, hp⟩ := h.ge (mem_range_self q)
    exact ⟨p, hf₁.inj ((hR p).trans hp)⟩
  rcases hRc.strictMono_of_inj hRi with hm | hm
  · exact ⟨StrictMono.orderIsoOfSurjective R hm hRs, hR⟩
  · exfalso
    have h1 : Tendsto R atTop atBot := by
      refine tendsto_atBot.2 fun M => ?_
      obtain ⟨p, hp⟩ := hRs M
      filter_upwards [eventually_ge_atTop p] with q hq
      rw [← hp]; exact hm.antitone hq
    have h2 : Tendsto (Complex.re ∘ f) atTop atBot := by
      refine (hf₁.lo.comp h1).congr fun r => ?_
      show (f₁ (R r)).re = (f r).re
      rw [hR]
    obtain ⟨r, h3, h4⟩ := ((h2.eventually_lt_atBot 0).and (hf.hi.eventually_gt_atTop 0)).exists
    exact lt_asymm h3 h4

end Lines

/-- **Two rays with one trace are equal.** -/
theorem same_ray {E E₁ : PlaneRay} (h : Nice E) (h₁ : Nice E₁) (φ : ℝ ≃o ℝ) (hφ : ∀ r, E₁.η (φ r) = E.η r) : E = E₁ := by
  have h1 : ∀ r, φ r = r := fun r => by
    refine (N26_1Fin.time_of_trace (h.full.can.2 r).1 (h₁.full.can.2 (φ r)).1 le_rfl le_rfl ?_).symm
    unfold PlaneRay.trace
    congr 1
    rw [← φ.image_Iic, image_image]
    exact image_congr fun x _ => (hφ x).symm
  have h2 : E.η = E₁.η := funext fun r => by rw [← hφ r, h1]
  refine N29_7Fin.eq_of_exitPath h h₁ fun n => ?_
  unfold PlaneRay.exitPath PlaneRay.prefixTo PlaneRay.exitTime
  rw [h2]

theorem same_ray_line {E E₁ : PlaneRay} (h : Nice E) (h₁ : Nice E₁) {m m₁ : ℤ} (hr : range (line E m) = range (line E₁ m₁)) :
    E = E₁ := by
  obtain ⟨φ, hφ⟩ := same_line (properLine h m) (properLine h₁ m₁) hr
  refine same_ray h h₁ φ fun r => ?_
  have h2 : pos E₁ 0 (φ r) = pos E 0 r := by rw [← exp_line h₁ m₁, ← exp_line h m, hφ]
  exact add_right_cancel (b := (0 : ℂ)) h2

/-- **Equal closed bands have equal rays.** -/
theorem band_rays {k : ℝ} {e e' e₁ e₁' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d d₁ m m₁ : ℤ} (W : World k e e' S)
    (W₁ : World k e₁ e₁' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (hd₁ : Alt (e₁ v) (e₁' v) d₁)
    (h : closure (Bnd e e' d m v) = closure (Bnd e₁ e₁' d₁ m₁ v)) : e v = e₁ v ∧ e' v = e₁' v := by
  have h1 := congrArg compl h
  rw [compl_closure_bnd W hv hd, compl_closure_bnd W₁ hv hd₁] at h1
  have pf := properLine (W.nL v hv) m
  have pg := properLine (W.nR v hv) (m + 1 - d)
  have pf₁ := properLine (W₁.nL v hv) m₁
  have pg₁ := properLine (W₁.nR v hv) (m₁ + 1 - d₁)
  have s := (sand hd m).1
  have s₁ := (sand hd₁ m₁).1
  have hD := Subset.antisymm (down_sub pf pf₁ pg₁ s₁ (subset_union_left.trans h1.le))
    (down_sub pf₁ pf pg s (subset_union_left.trans h1.ge))
  have hU := Subset.antisymm (up_sub' pg pf₁ pg₁ s₁ (subset_union_right.trans h1.le))
    (up_sub' pg₁ pf pg s (subset_union_right.trans h1.ge))
  exact ⟨same_ray_line (W.nL v hv) (W₁.nL v hv) (by rw [range_down pf, range_down pf₁, hD]),
    same_ray_line (W.nR v hv) (W₁.nR v hv) (by rw [range_up pg, range_up pg₁, hU])⟩

end IGBlueprint.Lib.N32_3Fin
