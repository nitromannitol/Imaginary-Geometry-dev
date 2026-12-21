import IGBlueprint.Lib.N4_1RegionTrades

/-! The original driver's absolutely continuous finite variation
part is adjusted by the bounded Girsanov correction. The local
Taylor trades then use the tilted stopped Brownian path. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

theorem tilted_region_trades {T : ℝ≥0} {X J : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)} (hO : RealChartRegion T f d h j V O)
    (hgraph : ∀ t∈Icc 0 T, (t,X t)∈O)
    (hx : Continuous X) (hm : Continuous (M · ω))
    (hd : Continuous (D · ω)) (hh : Continuous (H · ω))
    {β C : ℝ≥0 → ℝ} (hC : Continuous C)
    {b₀ : ℝ → ℝ} (hb₀ : IntervalIntegrable b₀ volume 0 T)
    (hX : ∀ t≤T, X t=β t+∫ r in (0:ℝ)..t,b₀ r)
    (hM : ∀ t≤T, M t ω=β t+∫ r in (0:ℝ)..t,C r.toNNReal)
    (hQ : ∀ t, Q t ω=M t ω^2-↑(min t T))
    (hG : ∀ t, G t ω=f t (X t)-J t)
    (hD : ∀ t, D t ω=d t (X t)) (hH : ∀ t, H t ω=h t (X t))
    (hfX : ∀ t, X (min t T)=X t) (hfJ : ∀ t, J (min t T)=J t)
    (hfM : ∀ t, M (min t T) ω=M t ω) (hfD : ∀ t, D (min t T) ω=D t ω)
    (hfH : ∀ t, H (min t T) ω=H t ω) (hff : ∀ t, f (min t T)=f t)
    (eJ : ∀ t≤T, J t-J 0=∫ r in (0:ℝ)..t,
      V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*(b₀ r-C r.toNNReal)+H r.toNNReal ω)
    {K : ℝ} (hK : 0≤K) (hmK : ∀ t, |M t ω|≤K) (hdK : ∀ t, |D t ω|≤K)
    (hhK : ∀ t, |H t ω|≤K) (hgK : ∀ t, |G t ω|≤K) :
    ∃ A B, 0≤A ∧ 0≤B ∧ ControlledTrades M Q (fun t x => D t x-2*H t x*M t x) H G A B ω := by
  let B := fun t => X t-M t ω
  let b := fun r : ℝ => b₀ r-C r.toNNReal
  have hbC : IntervalIntegrable (fun r : ℝ => C r.toNNReal) volume 0 T :=
    (hC.comp continuous_real_toNNReal).intervalIntegrable _ _
  have hb : IntervalIntegrable b volume 0 T := hb₀.sub hbC
  have hB0 : B 0=0 := by
    simp only [B,hX 0 bot_le,hM 0 bot_le,NNReal.coe_zero,intervalIntegral.integral_same,add_zero,sub_self]
  have hB (t : ℝ≥0) (ht : t≤T) : B t-B 0=∫ r in (0:ℝ)..t,b r := by
    have hsub : uIcc (0:ℝ) t⊆uIcc 0 (T:ℝ) := by
      rw [uIcc_of_le t.coe_nonneg,uIcc_of_le T.coe_nonneg]
      exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
    rw [hB0,sub_zero]
    unfold B b
    rw [hX t ht,hM t ht,intervalIntegral.integral_sub (hb₀.mono_set hsub) (hbC.mono_set hsub)]
    ring
  have hfB (t : ℝ≥0) : B (min t T)=B t := by simp only [B,hfX,hfM]
  exact region_path_trades hO hgraph hx hm (hx.sub hm) hd hh (fun t => by dsimp [B]; ring)
    hQ hG hD hH hfX hfB hfJ hfM hfD hfH hff hb hB eJ hK hmK hdK hhK hgK

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tilted_region_trades
