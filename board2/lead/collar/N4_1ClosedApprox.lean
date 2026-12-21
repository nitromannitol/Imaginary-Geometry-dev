import InteractingSLE.Foundations.Loewner.YuanSimpleApprox
import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple

/-! A trace continuous through its finite terminal capacity is
still uniformly approximable by simple curves. Reparametrize a
strictly earlier approximant onto the whole closed interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE
open QuantumZipper (H)
namespace IGBlueprint.Lib.N4_1

theorem finite_closed_simple_approx {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}
    (hT : 0<T) (hη : IsLoewnerTraceLT W T η) (hW : Continuous W) (hW0 : W 0=0)
    (hc : ContinuousOn η (Icc 0 T)) : Sec6.HasSimpleApproxOn η T := by
  have existsApprox (ε : ℝ) (hε : 0<ε) :
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 T) ∧ InjOn γ (Icc 0 T) ∧ γ 0=0 ∧
        MapsTo γ (Ioc 0 T) H ∧ ∀ t∈Icc 0 T, dist (γ t) (η t)<ε := by
    obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
    obtain ⟨R,hR0,hRT⟩ := exists_between (show max 0 (T-δ)<T by
      exact max_lt hT (sub_lt_self _ hδ))
    have hR : 0<R := (le_max_left _ _).trans_lt hR0
    have hTR : T-R<δ := by
      have h := (le_max_right 0 (T-δ)).trans_lt hR0
      linarith
    obtain ⟨γ,hγ,hconv⟩ := hη.hasSimpleApproxOn hW hW0 hRT
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hconv (ε/2) (by positivity)).exists
    let k := R/T
    have hk : 0<k := div_pos hR hT
    have hk1 : k≤1 := (div_le_one hT).2 hRT.le
    have hkT : T*k=R := by dsimp [k]; field_simp
    have hmap (t : ℝ) (ht : t∈Icc 0 T) : t*k∈Icc 0 R :=
      ⟨mul_nonneg ht.1 hk.le,(mul_le_mul_of_nonneg_right ht.2 hk.le).trans_eq hkT⟩
    refine ⟨fun t => γ n (t*k),(hγ n).1.comp (continuous_id.mul continuous_const).continuousOn hmap,
      ?_,by simp [(hγ n).2.2.1],?_,?_⟩
    · intro t ht s hs he
      exact mul_right_cancel₀ hk.ne' ((hγ n).2.1 (hmap t ht) (hmap s hs) he)
    · intro t ht
      exact (hγ n).2.2.2 ⟨mul_pos ht.1 hk,(hmap t ⟨ht.1.le,ht.2⟩).2⟩
    · intro t ht
      have htR := hmap t ht
      have htT : t*k∈Icc 0 T := ⟨htR.1,htR.2.trans hRT.le⟩
      have hdist : dist (t*k) t<δ := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 (mul_le_of_le_one_right ht.1 hk1))]
        have hle := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 hk1)
        nlinarith [hkT]
      calc
        _ ≤ dist (γ n (t*k)) (η (t*k)) + dist (η (t*k)) (η t) := dist_triangle _ _ _
        _ < ε := by
          have h₁ : dist (γ n (t*k)) (η (t*k))<ε/2 := by rw [dist_comm]; exact hn (t*k) htR
          linarith [h₁,hδc (t*k) htT t ht hdist]
  have hex (n : ℕ) := existsApprox (1/((n:ℝ)+1)) (by positivity)
  choose γ hγc hγi hγ0 hγH hγdist using hex
  refine ⟨γ,fun n => ⟨hγc n,hγi n,hγ0 n,hγH n⟩,Metric.tendstoUniformlyOn_iff.2 ?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop n] with k hk t ht
  have hnk : (n:ℝ)≤k := Nat.cast_le.2 hk
  rw [dist_comm]
  exact (hγdist k t ht).trans_le ((one_div_le_one_div_of_le (by positivity) (by linarith : (n:ℝ)+1≤k+1)).trans hn.le)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.finite_closed_simple_approx
