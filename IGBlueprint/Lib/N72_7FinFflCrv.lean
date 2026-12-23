import IGBlueprint.Lib.N72_7FinFflRea
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N63_6FinCut

/-!
# Node 72.7, `FlowStep`: the past

`seg_eq`: matched strands have the same track, in the two clocks. `past_eq`: the old curve with the old piece is the new curve with the new piece,
seen through `targetMap m`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

local notation "I" => unitInterval

variable {m e κ : ℝ} {a a' : Stage} {T T' : ℝ≥0}

theorem seg_eq (he : 0 < e) (hκ : 0 < κ) (ha : Continuous a.η) (ha' : Continuous a'.η) (hT : 0 < T) (h : Mat e κ a a' T T') :
    (a'.segment T').map (mv e κ) = a.segment T := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := h
  have hT0 : (0 : ℝ) < T := hT
  have hc : ∀ {b : Stage}, Continuous b.η → ∀ S : ℝ≥0, Continuous fun u : ℝ => pt (b.η ((S : ℝ) * u).toNNReal) := fun hb S =>
    OnePoint.continuous_coe.comp (hb.comp (continuous_real_toNNReal.comp (by fun_prop)))
  have hm : ∀ u ∈ I, ((T' : ℝ) * u).toNNReal ∈ Icc (0 : ℝ≥0) T' := fun u hu =>
    ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T'.coe_nonneg hu.2)⟩
  have hmono := h2.monotoneOn
  have hb : ∀ t ∈ Icc (0 : ℝ≥0) T', σ t ≤ T := fun t ht => h4 ▸ hmono ht ⟨bot_le, le_rfl⟩ ht.2
  unfold Stage.segment
  rw [N47_2Fin.map_ofFun (hc ha' T').continuousOn (cont_mv he.ne' hκ).continuousOn]
  refine Eq.trans ?_ (StrongMarkov.ofFun_comp' (F := fun u : ℝ => pt (a.η ((T : ℝ) * u).toNNReal)) (φ := fun u : ℝ => (σ ((T' : ℝ) * u).toNNReal : ℝ) / T)
    (hc ha T).continuousOn (fun u hu => ⟨by positivity, (div_le_one hT0).2 (hb _ (hm u hu))⟩) ?_ ?_ ?_ ?_)
  · refine N1_2.ofFun_congr fun u hu => ?_
    show mv e κ (pt (a'.η ((T' : ℝ) * u).toNNReal)) = pt (a.η ((T : ℝ) * ((σ ((T' : ℝ) * u).toNNReal : ℝ) / T)).toNNReal)
    rw [mul_div_cancel₀ _ hT0.ne', Real.toNNReal_coe]
    exact (h5 _ (hm u hu)).symm
  · have h6 : ContinuousOn (fun u : ℝ => σ ((T' : ℝ) * u).toNNReal) I :=
      h1.comp (continuous_real_toNNReal.comp (by fun_prop)).continuousOn hm
    exact (NNReal.continuous_coe.comp_continuousOn h6).div_const _
  · intro u hu v hv huv
    refine div_le_div_of_nonneg_right ?_ hT0.le
    exact_mod_cast hmono (hm u hu) (hm v hv) (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left huv T'.coe_nonneg))
  · simp [h3]
  · simp [h4, hT0.ne']

/-- **The past.** -/
theorem past_eq {f f' : SphereMap} {q q' : Curve} {v' : Word} (hm : 0 < m) (he : 0 < e) (hκ : 0 < κ) (hf : ContinuousOn f (closure half)) (hf' : Geo f' q')
    (hc : ∀ z ∈ closure half, targetMap m (f' z) = f (mv e κ z)) (hp : q'.map (targetMap m) = q) (ha' : Reg v' a')
    (hT' : (T' : ℝ≥0∞) ≤ a'.life) (h : (a'.segment T').map (mv e κ) = a.segment T) :
    (q'.join ((a'.segment T').map f')).map (targetMap m) = q.join ((a.segment T).map f) := by
  have hTm := N33_1Fin.continuous_targetMap hm.ne'
  have hcp : IsCompact (closure half) := isClosed_closure.isCompact
  have hs := N47_3Fin.seg_sub ha' hT'
  have hj : q'.finish = ((a'.segment T').map f').start := by rw [(N7_3Fin.map_facts hs hf'.cont).1, N47_3Fin.seg_start ha', hf'.tip]
  have hE : EqOn (targetMap m ∘ f') (f ∘ mv e κ) (closure half) := fun z hz => hc z hz
  rw [N63_6Fin.map_joinK isCompact_univ hj (subset_univ _) (subset_univ _) hTm.continuousOn, hp,
    N17_2Chart.map_map hcp isCompact_univ hs hf'.cont (mapsTo_univ _ _) hTm.continuousOn, N17_2Chart.map_congr hs hE,
    ← N17_2Chart.map_map hcp hcp hs (cont_mv he.ne' hκ).continuousOn (mv_sem he.ne' hκ).maps hf, h]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
