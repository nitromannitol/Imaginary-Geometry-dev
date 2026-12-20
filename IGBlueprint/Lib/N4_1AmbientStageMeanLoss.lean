import IGBlueprint.Lib.N4_1AmbientProtectedMeanLoss
import IGBlueprint.Lib.N4_1AmbientEvolutionRestart

/-! Rewrite the deterministic corrected mean-loss theorem in the two
actual original and normalized reference stages. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green N2_2Adapt

set_option maxHeartbeats 1000000 in
theorem ambient_stage_mean_loss {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (q : ℝ) (A B : Stage) (w v : Word)
    (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (eL : Fin v.left.length ↪ Fin w.left.length) (eR : Fin v.right.length ↪ Fin w.right.length)
    (hweightL : ∀ j, v.ρL j=w.ρL (eL j)) (hweightR : ∀ j, v.ρR j=w.ρR (eR j))
    (hLc : ∀ i, Continuous fun t : ℝ => A.toDrive.left w i t.toNNReal)
    (hRc : ∀ i, Continuous fun t : ℝ => A.toDrive.right w i t.toNNReal)
    (hretL : ∀ j t, t∈Icc 0 (T:ℝ) → A.toDrive.left w (eL j) t.toNNReal∈Icc
      (gmap (Ito.rpath A.W) t l).re (gmap (Ito.rpath A.W) t r).re)
    (hretR : ∀ j t, t∈Icc 0 (T:ℝ) → A.toDrive.right w (eR j) t.toNNReal∈Icc
      (gmap (Ito.rpath A.W) t l).re (gmap (Ito.rpath A.W) t r).re)
    {δ : ℝ} (hδ : 0<δ)
    (hgapL : ∀ i, i∉range eL → ∀ t∈Icc 0 (T:ℝ), A.toDrive.left w i t.toNNReal+δ≤A.W t.toNNReal)
    (hgapR : ∀ i, i∉range eR → ∀ t∈Icc 0 (T:ℝ), A.W t.toNNReal+δ≤A.toDrive.right w i t.toNNReal)
    (d : ℝ) {a₀ : ℂ → ℝ}
    (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K) {σ : ℝ}
    (hσ : swallowTime (Ito.rpath A.W) z=ENNReal.ofReal σ) (hσT : σ≤T) :
    let W := Ito.rpath A.W
    let F := fun t : ℝ => canonicalChart a K A.W t.toNNReal
    let s := fun t : ℝ => (p.s (p.C t)).toNNReal
    let y := φ (Sec7.targetChange a z)-(d:ℂ)
    (∀ u ≤ s T, B.W u=p.U u-d) →
    (∀ j t, t∈Icc 0 (T:ℝ) → F t (A.toDrive.left w (eL j) t.toNNReal:ℂ)=((B.toDrive.left v j (s t)+d:ℝ):ℂ)) →
    (∀ j t, t∈Icc 0 (T:ℝ) → F t (A.toDrive.right w (eR j) t.toNNReal:ℂ)=((B.toDrive.right v j (s t)+d:ℝ):ℂ)) →
    (∀ᶠ t in 𝓝[<] σ, (A.reword w t.toNNReal).ordered ∧ (B.reword v (s t)).ordered) →
    Tendsto (fun t => ((A.reword w t.toNNReal).mean q (fwdMap W t z)-chi q*(logDerivFwd W t z).im)-
      ((B.reword v (s t)).mean q (fwdMap (Ito.rpath B.W) (s t) y)-
        chi q*((logDerivFwd (Ito.rpath B.W) (s t) y).im+a₀ z))) (𝓝[<] σ) (𝓝 0) := by
  intro W F s y hB hL hR hord
  have hWr : Continuous W := hW.comp continuous_real_toNNReal
  have hWzero : W 0=0 := by simpa [W,Ito.rpath] using hW0
  have hWdef : (fun u : ℝ≥0 => W u)=A.W := by funext u; simp [W,Ito.rpath]
  have hclock := (p.clock_read hWr hWzero hl hr hra hK hφ).2.2.2.1
  have hsR (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : 0≤p.s (p.C t) := p.s_nonneg _ (p.clock_mem ht)
  have hsco (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : (s t:ℝ)=p.s (p.C t) :=
    Real.coe_toNNReal _ (hsR t ht)
  have hsLe (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : s t ≤ s T := by
    apply Real.toNNReal_le_toNNReal
    have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
    exact p.smono.monotoneOn (p.clock_mem ht) (p.clock_mem ⟨T.coe_nonneg,le_rfl⟩)
      ((hRate.clk_le_clk ht ⟨T.coe_nonneg,le_rfl⟩).2 ht.2)
  have hBW (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      B.W (s t)=((F t (W t:ℂ)).re-d)/1 := by
    have hd := congrArg Complex.re (hclock t ht).1
    rw [hWdef] at hd
    rw [hB _ (hsLe t ht),hsco t ht,div_one]
    simpa only [F,ofReal_re] using congrArg (fun x : ℝ => x-d) hd.symm
  have h := p.ambient_restarted_mean_loss hWr hWzero hT hl hr hra hK hφ q A B w v eL eR hweightL hweightR
    (fun _ _ => rfl) hLc hRc hretL hretR hδ hgapL hgapR one_pos d ha₀c ha₀ ha₀lim hz hzK hσ hσT
  have h' := h (by simpa only [F,s,hWdef,one_pow,div_one] using hBW)
    (fun j t ht => by simpa only [F,s,hWdef,one_pow,div_one,one_mul] using hL j t ht)
    (fun j t ht => by simpa only [F,s,hWdef,one_pow,div_one,one_mul] using hR j t ht)
    (by simpa only [s,one_pow,div_one] using hord)
  refine h'.congr' ?_
  have hσpos : 0<σ := by
    have hw := swallowTime_pos hWr hz
    rw [hσ] at hw
    exact ENNReal.ofReal_pos.1 hw
  filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hσpos),self_mem_nhdsWithin] with t ht0 htσ
  have ht : t∈Icc 0 (T:ℝ) := ⟨ht0.le,htσ.le.trans hσT⟩
  have he : EqOn (Ito.rpath B.W) (fun u => p.U u-d) (Icc 0 (s t:ℝ)) := by
    intro u hu
    change B.W u.toNNReal=p.U u-d
    rw [hB _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans (hsLe t ht)),Real.coe_toNNReal _ hu.1]
  have hn := ambient_normalized_driver_read p.U one_pos d (s t).coe_nonneg (φ (Sec7.targetChange a z))
  have hmap : fwdMap (Ito.rpath B.W) (s t) y=fwdMap p.U (p.s (p.C t)) (φ (Sec7.targetChange a z)) := by
    rw [Ito.fwdMap_congr_of_eqOn_of_le he le_rfl]
    exact (ASep.GC.fwdMap_sub_const p.U d _ _).trans (by rw [hsco t ht])
  have hwind : logDerivFwd (Ito.rpath B.W) (s t) y=logDerivFwd p.U (p.s (p.C t)) (φ (Sec7.targetChange a z)) := by
    rw [Ito.logDerivFwd_congr_of_eqOn he (s t).coe_nonneg le_rfl]
    have h := hn.2
    simp only [one_pow,one_mul,ofReal_one,div_one] at h
    rw [hsco t ht] at h ⊢
    exact h
  have hzlive : z∈H\fwdHull W t := mem_compl_hull hz (by rw [hσ,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1]; exact htσ)
  have ht' : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 ht.2
  have htcoe : (t.toNNReal:ℝ)=t := Real.coe_toNNReal _ ht.1
  have hzlive' : z∈H\fwdHull W t.toNNReal := by rw [htcoe]; exact hzlive
  have hy := p.ambient_centered_read ht' hzlive' hzK
  have hcanonical := p.canonical_eq hWr hK ht'
  change fwdMap p.U (p.s (p.C t.toNNReal)) (φ (Sec7.targetChange a z)) =
    (reflectMapOut (mapOut (obstacle p.V K (p.C t.toNNReal))) ∘ mobC a (fun u => W u) p.vk t.toNNReal)
      (gmap W t.toNNReal z) -
    (reflectMapOut (mapOut (obstacle p.V K (p.C t.toNNReal))) ∘ mobC a (fun u => W u) p.vk t.toNNReal)
      (W t.toNNReal:ℂ) at hy
  rw [←hcanonical,hWdef] at hy
  have hy' : fwdMap p.U (p.s (p.C t)) (φ (Sec7.targetChange a z))=F t (gmap W t z)-F t (W t:ℂ) := by
    simpa only [F,htcoe] using hy
  simp only [one_pow,div_one,ofReal_one,hWdef]
  change _ = ((A.reword w t.toNNReal).mean q (fwdMap W t z)-chi q*(logDerivFwd W t z).im)-
    ((B.reword v (s t)).mean q (fwdMap (Ito.rpath B.W) (s t) y)-
      chi q*((logDerivFwd (Ito.rpath B.W) (s t) y).im+a₀ z))
  rw [hmap,hwind,hy']

end IGBlueprint.Lib.N4_1
