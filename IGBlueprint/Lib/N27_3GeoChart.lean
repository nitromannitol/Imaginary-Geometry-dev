import IGBlueprint.Lib.N27_3GeoMark
import IGBlueprint.Lib.N27_3GeoDefs
import IGBlueprint.Lib.N27_3SlitChart
import IGBlueprint.Lib.N27_3ShoreChartLaw
import IGBlueprint.Lib.N27_3ShoreIdentity
import IGBlueprint.Lib.N27_4GateReady

/-! The forward chart of the recorded line at a time at which the second starting point is
alive (node 27.3). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open QuantumZipper (H IsForwardSol fwdMap fwdMapInv logDerivFwd)

namespace IGBlueprint.Lib.N27_3

open InteractingSLE.Exist.Staged N2_3KK N42_1CanonRun N42_1GeomCarrier

variable {k : ℝ} {g : GatePair}

theorem chart_data (hk : 0 < k) (hg : g.valid k) {a : Stage} (h : Good k (recWord k g, a))
    (hW : Continuous a.W) (h0 : a.W 0 = 0) {q : ℝ≥0} (hq : (q : ℝ≥0∞) < a.life)
    (halive : ∃ v, IsForwardSol a.toDrive.realDriver ((g.y - g.x : ℝ) : ℂ) q v)
    (hnear : ∀ᶠ v in 𝓝[≠] (0 : ℝ),
      (keyWord (shoreKey k g a q)).heights k (v + keyShift (shoreKey k g a q)) + tilt k g =
        if v < 0 then -lam k else lam k) :
    ∃ (φ : ℂ → ℂ) (r : ℝ), Uniformized a (shoreKey k g a q) φ r ∧
      fwdMap a.toDrive.realDriver q ((g.y - g.x : ℝ) : ℂ) =
        (keyShift (shoreKey k g a q) : ℂ) ∧
      (∀ w ∈ H ∪ Complex.ofReal '' Ioo (-r) r,
        Tendsto (fun z => fwdMap a.toDrive.realDriver q (z + ((g.y - g.x : ℝ) : ℂ)) -
          (keyShift (shoreKey k g a q) : ℂ)) (𝓝[H] (φ w)) (𝓝 w)) ∧
      (∀ z, fwdMap (keyDrv (shoreKey k g a q)) (keyTime (shoreKey k g a q)) z =
        fwdMap a.toDrive.realDriver q z) := by
  set K := shoreKey k g a q with hK
  have hV : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hV0 : a.toDrive.realDriver 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0]
  have hX : g.y - g.x ≠ 0 := sub_ne_zero.2 hg.2.1.symm
  obtain ⟨σ, φ, r, hσ, hr, hφ, hinv, hlim, hder, hlog, harg⟩ :=
    slit_chart hV hV0 q.coe_nonneg hX halive
  have hσk : σ = keyShift K :=
    Complex.ofReal_injective (hσ.symm.trans (fwdMap_start_eq_keyShift hk hg h hq halive))
  rw [hσk] at hσ hinv hlim hder
  obtain ⟨-, heq⟩ := keyDrv_eqOn (k := k) g hW h0 q
  have hfwd : ∀ z, fwdMap (keyDrv K) (keyTime K) z = fwdMap a.toDrive.realDriver q z := fun z =>
    InteractingSLE.Ito.fwdMap_congr_of_eqOn heq
  have hld : logDerivFwd (keyDrv K) (keyTime K) = logDerivFwd a.toDrive.realDriver q :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn q.2 heq
  have hkeyF : (fun z => keyF K (z + (g.y : ℂ))) = fun z =>
      fwdMap a.toDrive.realDriver q (z + ((g.y - g.x : ℝ) : ℂ)) - (keyShift K : ℂ) := by
    funext z
    unfold keyF
    rw [hfwd]
    congr 2
    push_cast
    ring
  have hfree : (⟨chartSteps K, 0, 0, 0, 0⟩ : GatePair).freeAt k (keyShift K) 0 := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
    obtain ⟨ε, hε, hb⟩ := hnear
    refine ⟨ε, hε, fun u hu hu0 => ?_⟩
    have h1 := hb (show dist u 0 < ε by rw [Real.dist_0_eq_abs, abs_lt]; exact hu) hu0
    change (keyWord K).heights k (keyShift K + u) + tilt k g = _
    rw [add_comm (keyShift K), h1, zero_mul, sub_zero]
  refine ⟨φ, r, ⟨?_, hφ, hr, ?_, ?_, ?_, ?_, ?_⟩, hσ, hlim, hfwd⟩
  · exact N27_4.freeAt_word_ready (g := ⟨chartSteps K, 0, 0, 0, 0⟩) hk (chartSteps_valid K) hfree
  · intro w hw
    rw [hkeyF]
    exact hlim w hw
  · intro w hw
    rw [hkeyF, hld]
    exact hder w hw
  · rw [hld]
    exact hlog
  · rw [hld]
    exact harg
  · intro w hw
    exact (hinv w hw).symm

end IGBlueprint.Lib.N27_3
