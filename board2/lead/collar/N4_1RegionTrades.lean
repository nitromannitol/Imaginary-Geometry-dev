import IGBlueprint.Lib.N4_1ChartTubeControl
import IGBlueprint.Lib.N4_1ChartOpenTube
import IGBlueprint.Lib.N4_1TubePath

/-! A protected open region along the stopped driving graph suffices
for the local chart Taylor criterion. The compact neighborhood is
chosen separately on each sample. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

theorem region_path_trades {T : ℝ≥0} {X B J : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)} (hO : RealChartRegion T f d h j V O)
    (hgraph : ∀ t∈Icc 0 T, (t,X t)∈O)
    (hx : Continuous X) (hm : Continuous (M · ω)) (hB : Continuous B)
    (hd : Continuous (D · ω)) (hh : Continuous (H · ω))
    (hX : ∀ t, X t=M t ω+B t) (hQ : ∀ t, Q t ω=M t ω^2-↑(min t T))
    (hG : ∀ t, G t ω=f t (X t)-J t)
    (hD : ∀ t, D t ω=d t (X t)) (hH : ∀ t, H t ω=h t (X t))
    (hfX : ∀ t, X (min t T)=X t) (hfB : ∀ t, B (min t T)=B t)
    (hfJ : ∀ t, J (min t T)=J t)
    (hfM : ∀ t, M (min t T) ω=M t ω) (hfD : ∀ t, D (min t T) ω=D t ω)
    (hfH : ∀ t, H (min t T) ω=H t ω) (hff : ∀ t, f (min t T)=f t)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (eB : ∀ t≤T, B t-B 0=∫ r in (0:ℝ)..t, b r)
    (eJ : ∀ t≤T, J t-J 0=∫ r in (0:ℝ)..t,V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*b r+H r.toNNReal ω)
    {K : ℝ} (hK : 0≤K)
    (hmK : ∀ t, |M t ω|≤K) (hdK : ∀ t, |D t ω|≤K) (hhK : ∀ t, |H t ω|≤K)
    (hgK : ∀ t, |G t ω|≤K) :
    ∃ C B, 0≤C ∧ 0≤B ∧ ControlledTrades M Q (fun t x => D t x-2*H t x*M t x) H G C B ω := by
  obtain ⟨P,hP,hPO,hp,δ,hδ,hcell⟩ := exists_compact_chart_tube hO.opened hx.continuousOn hgraph
  let E := 2*K+((K+2*K*K)*(2*K)+K*(2*(K^2+T)))
  have hE : 0≤E := by dsimp [E]; positivity
  have hqK (t) : |Q t ω|≤K^2+T := by
    rw [hQ]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmK _) _
    · rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact NNReal.coe_le_coe.2 (min_le_right _ _)
  have hfK (t) : |D t ω-2*H t ω*M t ω|≤K+2*K*K := by
    refine (abs_sub _ _).trans (add_le_add (hdK t) ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hhK t) (by norm_num)) (hmK t) (abs_nonneg _) (by positivity)
  have hbound (u v : ℝ≥0) : |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v|≤E := by
    unfold tradeError
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ((add_le_add (hgK v) (hgK u)).trans_eq (two_mul K).symm))
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_mul]
      exact mul_le_mul (hfK u) ((abs_sub _ _).trans ((add_le_add (hmK v) (hmK u)).trans_eq (two_mul K).symm)) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul (hhK u) ((abs_sub _ _).trans ((add_le_add (hqK v) (hqK u)).trans_eq (two_mul (K^2+T)).symm)) (abs_nonneg _) hK
  exact tube_path_trades hP (hO.velocity.mono hPO) (hO.value.mono hPO) (hO.third.mono hPO)
    (fun p hp => hO.spatial p (hPO hp)) (fun t ht => hp t ⟨bot_le,ht⟩) hδ hcell
    (fun r hr hrT x hx => hO.temporal r hr hrT x (hPO hx)) hx hm hB hd hh hX hQ hG hD hH hfX hfB hfJ
    hfM hfD hfH hff hb eB eJ hK hE hhK (fun u v _ => hbound u v)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.region_path_trades
