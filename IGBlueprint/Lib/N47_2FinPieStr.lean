import IGBlueprint.Lib.N47_2FinPieFin

/-!
# Node 47.2, `PieceStep`: one strand

`fol_strand`: the image of a stage with interior pieces is followed by the codes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N43_4Fin (mem0 mem1)
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)

local notation "𝕀" => unitInterval

variable {ι : Type} {A : Set Sph} {R : ι → Curve}

/-- **The image of a strand.** -/
theorem fol_strand {a : Stage} (hη : Continuous a.η) (hinj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hfi : InjOn f half) {codes : ℕ → OpenPath} (hpc : a.interiorPieces f codes)
    (hR : ∀ i n, ∃ j, codes i n = R j) {τ : ℝ → ℝ≥0} (hτ : StrictMonoOn τ (Ioo 0 1)) (hτc : ContinuousOn τ (Ioo 0 1))
    (hτl : ∀ s ∈ Ioo (0 : ℝ) 1, (τ s : ℝ≥0∞) < a.life) {γ : ℝ → Sph} (hγ : ∀ s ∈ Ioo (0 : ℝ) 1, γ s = f (pt (a.η (τ s))))
    (hin : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → f (pt (a.η t)) ∈ A → a.η t ∈ H) : Fol A γ R := by
  intro r u v h1 h2 h3 h4 h5
  have mr : r ∈ Ioo (0 : ℝ) 1 := ⟨h1, h2.trans (h3.trans h4)⟩
  have mu : u ∈ Ioo (0 : ℝ) 1 := ⟨h1.trans h2, h3.trans h4⟩
  have mv : v ∈ Ioo (0 : ℝ) 1 := ⟨mu.1.trans h3, h4⟩
  have hsub : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → Icc x y ⊆ Ioo 0 1 := fun hx hy z hz =>
    ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hsur : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → x ≤ y → ∀ t ∈ Icc (τ x) (τ y), ∃ z ∈ Icc x y, τ z = t :=
    fun hx hy hxy t ht => intermediate_value_Icc hxy (hτc.mono (hsub hx hy)) ht
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < τ x := fun x hx =>
    (bot_le : (0 : ℝ≥0) ≤ _).trans_lt (hτ (a := x / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx (by linarith [hx.1]))
  have hH : ∀ t ∈ Icc (τ r) (τ v), a.η t ∈ H := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := hsur mr mv (h2.trans h3).le t ht
    have hz' := hsub mr mv hz
    exact hin _ (hpos z hz') (hτl z hz') (hγ z hz' ▸ h5 ⟨z, hz, rfl⟩)
  have hru : τ r < τ u := hτ mr mu h2
  have huv : τ u < τ v := hτ mu mv h3
  have hl : ∀ t ≤ τ v, (t : ℝ≥0∞) < a.life := fun t ht => (ENNReal.coe_le_coe.2 ht).trans_lt (hτl v mv)
  have hO : (a.η '' Icc (τ u) (τ v))ᶜ ∈ 𝓝 (a.η (τ r)) := by
    refine (isCompact_Icc.image hη).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨t, ht, e⟩
    exact (hru.trans_le ht.1).ne' (hinj (hl t ht.2) (hl _ (hru.trans huv).le) e)
  obtain ⟨i, n, s, hs, d, d1, d2, d3, d4⟩ := hpc (τ r) (τ u) (τ v) hru huv (hτl v mv) (by rintro _ ⟨t, ht, rfl⟩; exact hH t ht) _ hO
  obtain ⟨t, ht, rfl⟩ := hsur mr mu h2.le s ⟨hs.1.le, hs.2.le⟩
  have mt : t ∈ Ioo (0 : ℝ) 1 := hsub mr mu ht
  have hrt : r < t := (hτ.lt_iff_lt mr mt).1 hs.1
  have htu : t < u := (hτ.lt_iff_lt mt mu).1 hs.2
  have htv : t < v := htu.trans h3
  have hsv : (τ t : ℝ) < τ v := NNReal.coe_lt_coe.2 (hs.2.trans huv)
  have hα : Continuous (tr a) := hη.comp continuous_real_toNNReal
  have hinj' : InjOn (tr a) (Icc 0 (τ v : ℝ)) := fun x hx y hy hxy => by
    have h4 : ∀ z ∈ Icc (0 : ℝ) (τ v), ((z.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun z hz => hl _ (Real.toNNReal_le_iff_le_coe.2 hz.2)
    have h5 := hinj (h4 x hx) (h4 y hy) hxy
    rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h5
  have hA := after_seg hη (τ t).coe_nonneg hsv hinj'
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at hA
  set F : ℝ → Sph := fun x => pt (tr a (τ t + (τ v - τ t) * x)) with hF
  have hFc : Continuous F := OnePoint.continuous_coe.comp (hα.comp (by fun_prop))
  have hFh : ∀ x ∈ 𝕀, F x ∈ half := fun x hx => by
    have h6 := aff_mem hsv.le hx
    refine ⟨_, hH _ ⟨?_, ?_⟩, rfl⟩
    · exact NNReal.le_toNNReal_of_coe_le ((NNReal.coe_le_coe.2 hs.1.le).trans h6.1)
    · exact Real.toNNReal_le_iff_le_coe.2 h6.2
  have hFf : ContinuousOn f (F '' 𝕀) := hf.mono (by rintro _ ⟨x, hx, rfl⟩; exact subset_closure (hFh x hx))
  have hfF : ContinuousOn (f ∘ F) 𝕀 := hFf.comp hFc.continuousOn fun x hx => ⟨x, hx, rfl⟩
  have hX : ((a.segment (τ v)).after (a.segment (τ t))).map f = Curve.ofFun (f ∘ F) := by
    rw [hA]; exact map_ofFun hFc.continuousOn hFf
  have hd : (0 : ℝ) < τ v - τ t := by linarith
  -- the same curve in the clock of `γ`
  have hXγ : Curve.ofFun (f ∘ F) = Curve.ofFun fun x => γ (t + (v - t) * x) := by
    let φ : ℝ → ℝ := fun x => ((τ (t + (v - t) * x) : ℝ) - τ t) / (τ v - τ t)
    have hm : ∀ x ∈ 𝕀, t + (v - t) * x ∈ Icc t v := fun x hx => aff_mem htv.le hx
    have hmono : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, x ≤ y → (τ (t + (v - t) * x) : ℝ) ≤ τ (t + (v - t) * y) := fun x hx y hy hxy =>
      NNReal.coe_le_coe.2 (hτ.monotoneOn (hsub mt mv (hm x hx)) (hsub mt mv (hm y hy)) (by nlinarith))
    have h0 : φ 0 = 0 := by simp [φ]
    have h1' : φ 1 = 1 := by
      show ((τ (t + (v - t) * 1) : ℝ) - τ t) / (τ v - τ t) = 1
      rw [show t + (v - t) * 1 = v by ring, div_self hd.ne']
    have hφm : MonotoneOn φ 𝕀 := fun x hx y hy hxy => div_le_div_of_nonneg_right (sub_le_sub_right (hmono x hx y hy hxy) _) hd.le
    have hφc : ContinuousOn φ 𝕀 := by
      have h6 : ContinuousOn (fun x => (τ (t + (v - t) * x) : ℝ)) 𝕀 :=
        NNReal.continuous_coe.comp_continuousOn (hτc.comp (by fun_prop) fun x hx => hsub mt mv (hm x hx))
      exact (h6.sub continuousOn_const).div_const _
    have key := StrongMarkov.ofFun_comp' (φ := φ) hfF (fun x hx => ⟨h0 ▸ hφm mem0 hx hx.1, h1' ▸ hφm hx mem1 hx.2⟩) hφc hφm h0 h1'
    refine key.symm.trans (N1_2.ofFun_congr fun x hx => ?_)
    rw [hγ _ (hsub mt mv (hm x hx))]
    show f (pt (a.η (τ t + (τ v - τ t) * (((τ (t + (v - t) * x) : ℝ) - τ t) / (τ v - τ t)) : ℝ).toNNReal)) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, Real.toNNReal_coe]
  have hst : (Curve.ofFun (f ∘ F)).start = f (pt (a.η (τ t))) := by
    let p : RawCurve := ⟨fun x => (f ∘ F) x, hfF.domRestrict⟩
    rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl, N4_3Rep.start_ofRaw]
    show f (pt (a.η (τ t + (τ v - τ t) * ((0 : unitInterval) : ℝ) : ℝ).toNNReal)) = _
    rw [Set.Icc.coe_zero, mul_zero, add_zero, Real.toNNReal_coe]
  rw [hX] at d4
  obtain ⟨q, q', a1, a2, a3, a4, a5⟩ := prefix_split d4 (by rw [hst, d3]) d1
  obtain ⟨j, hj⟩ := hR i n
  refine ⟨j, t, ⟨hrt, htu⟩, v, ⟨le_rfl, h4.le⟩, q, q', a1, a2, a3, ?_, ?_⟩
  · rw [← hj, a4, hXγ]
  · rw [← hj, a5]
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨_, ⟨z, ⟨hzO, hzH⟩, rfl⟩, e1⟩ := d2 hp
    obtain ⟨x, hx, e2⟩ := hp'
    have hx' := hsub mu mv hx
    have mx : τ x ∈ Icc (τ u) (τ v) := ⟨hτ.monotoneOn mu hx' hx.1, hτ.monotoneOn hx' mv hx.2⟩
    rw [hγ x hx', ← e1] at e2
    have e3 := hfi ⟨_, hH _ ⟨hru.le.trans mx.1, mx.2⟩, rfl⟩ ⟨z, hzH, rfl⟩ e2
    exact hzO ⟨τ x, mx, OnePoint.coe_injective e3⟩

end IGBlueprint.Lib.N47_2Fin.Pie
