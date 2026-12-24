import IGBlueprint.Lib.N78_MxtAbs

/-!
# Node 78.1, `TipStep`: the law given the stub

`Mk.main`: on Borel data. `rest_law`: the same with measurability only almost everywhere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Mxt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov

variable {Ω U W : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U] [MeasurableSpace W]
  {k : ℝ} {w : Word} {M : Measure Ω} [IsProbabilityMeasure M] {π : Measure W} [IsProbabilityMeasure π] {X : Ω → U} {C : Ω → Curve} {V : Ω → W}
  {S Y : Ω → Curve} {T G : Set Ω}

omit [Nonempty U] in
/-- One fixed `u`: the tail is drawn by the kernel. -/
theorem one_u {D : Set (U × Curve)} (hD : Code D) {ν : Measure Curve} [IsFiniteMeasure ν] {κ : Measure (Curve × Curve)} {q : Kernel Curve Curve}
    [IsFiniteKernel q] (u : U) (mt : AEMeasurable (stop D u).tail (ν.restrict (stop D u).live))
    (hκ : κ = (ν.restrict (stop D u).live).map fun c => ((stop D u).cut c, (stop D u).tail c))
    (h : κ = ((ν.restrict (stop D u).live).map (stop D u).cut) ⊗ₘ q) {H : Curve × Curve → ℝ≥0∞} (mH : Measurable H) :
    ∫⁻ c in (stop D u).live, H ((stop D u).cut c, (stop D u).tail c) ∂ν =
      ∫⁻ c in (stop D u).live, ∫⁻ r, H ((stop D u).cut c, r) ∂q ((stop D u).cut c) ∂ν := by
  have mc := (stop_valid hD u).2.1
  have e1 : ∫⁻ z, H z ∂κ = ∫⁻ c in (stop D u).live, H ((stop D u).cut c, (stop D u).tail c) ∂ν := by
    rw [hκ, lintegral_map' mH.aemeasurable (mc.aemeasurable.prodMk mt)]
  rw [← e1, h, Measure.lintegral_compProd mH, lintegral_map (Measurable.lintegral_kernel_prod_right' mH) mc]

theorem Mk.main (H : Mk k w M π X C V S Y T G) (hk : ordinary k) (hw : w.ready) (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∃ L : Kernel Curve Curve, IsMarkovKernel L ∧ AEMeasurable (fun ω => (C ω).after (Y ω)) (M.restrict T) ∧
      (∀ᵐ ω ∂M, ω ∈ T → L (S ω) = chordIn (segChart (Y ω)) k (segWord w (Y ω))) ∧
      ∀ Φ : Curve × W × Curve → ℝ≥0∞, Measurable Φ →
        ∫⁻ ω in T, Φ (S ω, V ω, (C ω).after (Y ω)) ∂M = ∫⁻ ω in T, ∫⁻ v, ∫⁻ c, Φ (S ω, v, c) ∂L (S ω) ∂π ∂M := by
  have := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨c0⟩
  obtain ⟨D, hD, hD1, hD2⟩ := H.exists_code
  obtain ⟨κ, hκf, hκ⟩ := exists_kap hD hk.1 hw.1
  have mh : MeasurableSet {z : U × Curve | z.2 ∈ (stop D z.1).hits} := (meas_both hD).1
  have mc := meas_cut hD
  have ml := meas_live mh mc
  have mt : Measurable fun z : U × Curve => z.2.part (tim D z) 1 := by
    have h1 : Measurable fun z : U × Curve => (z.2, tim D z, (1 : ℝ)) := measurable_snd.prodMk ((meas_both hD).2.prodMk measurable_const)
    exact CurveMeas.measurable_part.comp h1
  have : IsProbabilityMeasure (M.map X) := (Measure.isProbabilityMeasure_map_iff H.mX.aemeasurable).2 inferInstance
  have hj := N11_4Gate.joint_rest U k hk (fun _ => w) (stop D) κ (M.map X)
    (Eventually.of_forall fun u => ⟨hw, stop_valid hD u, stop_c0 hD u, hκ u⟩)
  set Q := κ.condKernel with hQ
  have hs := slit_ae (μ := M.map X) hk.1 hw.1 hL hR (stop_valid hD) (stop_c0 hD) mh mc Q (hj.mono fun u h => h.2)
  -- the event, read on the chords
  have hlawC : M.map (fun ω => (X ω, C ω)) = (M.map X).prod (chordal k w) := by
    have h1 : M.map (fun ω => (X ω, C ω)) = (M.map fun ω => (X ω, C ω, V ω)).map fun x => (x.1, x.2.1) := by
      rw [Measure.map_map (by fun_prop) (H.mX.prodMk (H.mC.prodMk H.mV))]; rfl
    rw [h1, H.law]
    have h2 := Measure.map_prod_map (M.map X) ((chordal k w).prod π) measurable_id (measurable_fst (α := Curve) (β := W))
    rw [Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul] at h2
    exact h2.symm
  have hev : ∀ᵐ ω ∂M, (ω ∈ T ↔ C ω ∈ (stop D (X ω)).live) ∧ (ω ∈ T → (stop D (X ω)).cut (C ω) = Y ω ∧ ω ∈ G ∩ T) := by
    filter_upwards [H.aG, hD2] with ω h1 h2
    exact ⟨⟨fun h => (H.read hD h1 h (h2 h)).2, H.back hD1 h1⟩, fun h => ⟨(H.read hD h1 h (h2 h)).1, h1, h⟩⟩
  -- the stub and the pair of `X` and the head fix each other
  have mXY : Measurable fun ω => (X ω, Y ω) := H.mX.prodMk H.mY
  obtain ⟨g, mg, hg⟩ := fac H.mS mXY (H.mG.inter H.mT) fun x hx y hy e => by
    have h1 := H.g2 x hx.1 y hy.1 hx.2 e
    exact Prod.ext h1.1 h1.2
  obtain ⟨f, mf, hf⟩ := fac mXY H.mS (H.mG.inter H.mT) fun x hx y hy e => by
    simp only [Prod.mk.injEq] at e
    exact H.g1 x hx.1 y hy.1 hx.2 e.1 (by rw [e.2]; exact (H.hY y hy.1 hy.2).1)
  have hR' : ∀ᵐ ω ∂M, ω ∈ T → (C ω).after (Y ω) = (C ω).part (tim D (X ω, C ω)) 1 := by
    filter_upwards [hev] with ω h hT
    rw [← stop_tail hD (h.1.1 hT).1, ← (h.2 hT).1]
    rfl
  refine ⟨Q.comap g mg, inferInstance, ?_, ?_, fun Φ mΦ => ?_⟩
  · refine ⟨_, mt.comp (H.mX.prodMk H.mC), ?_⟩
    change ∀ᵐ ω ∂M.restrict T, _
    rw [ae_restrict_iff' H.mT]
    exact hR'
  · rw [← hlawC] at hs
    filter_upwards [ae_of_ae_map (H.mX.prodMk H.mC).aemeasurable hs, hev] with ω h1 h2 hT
    rw [Kernel.comap_apply, ← hg ω (h2.2 hT).2, ← (h2.2 hT).1]
    exact h1 (h2.1.1 hT)
  -- the integrals
  set A : (U × Curve) × Curve → ℝ≥0∞ := fun x => ∫⁻ v, Φ (f x.1, v, x.2) ∂π with hA
  have mA : Measurable A := by
    have h1 : Measurable fun y : ((U × Curve) × Curve) × W => Φ (f y.1.1, y.2, y.1.2) :=
      mΦ.comp ((mf.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact h1.lintegral_prod_right'
  set J : U × Curve → ℝ≥0∞ := fun z => ∫⁻ r, A (z, r) ∂Q z with hJ
  have mJ : Measurable J := Measurable.lintegral_kernel_prod_right' mA
  have cutm : Measurable fun z : U × Curve => (z.1, (stop D z.1).cut z.2) := measurable_fst.prodMk mc
  -- the left side
  have lhs : ∫⁻ ω in T, Φ (S ω, V ω, (C ω).after (Y ω)) ∂M =
      ∫⁻ u, ∫⁻ c in (stop D u).live, A ((u, (stop D u).cut c), c.part (tim D (u, c)) 1) ∂chordal k w ∂M.map X := by
    set Ψ : U × Curve × W → ℝ≥0∞ := {x | x.2.1 ∈ (stop D x.1).live}.indicator
      fun x => Φ (f (x.1, (stop D x.1).cut x.2.1), x.2.2, x.2.1.part (tim D (x.1, x.2.1)) 1) with hΨ
    have m1 : Measurable fun x : U × Curve × W => (x.1, x.2.1) := by fun_prop
    have mΨ : Measurable Ψ := by
      refine Measurable.indicator (mΦ.comp ?_) (m1 ml)
      exact ((mf.comp cutm).comp m1).prodMk ((measurable_snd.comp measurable_snd).prodMk (mt.comp m1))
    have e1 : ∫⁻ ω in T, Φ (S ω, V ω, (C ω).after (Y ω)) ∂M = ∫⁻ ω, Ψ (X ω, C ω, V ω) ∂M := by
      rw [← lintegral_indicator H.mT]
      refine lintegral_congr_ae ?_
      filter_upwards [hev, hR'] with ω h1 h2
      by_cases hT : ω ∈ T
      · have h3 : (X ω, C ω, V ω) ∈ {x : U × Curve × W | x.2.1 ∈ (stop D x.1).live} := h1.1.1 hT
        rw [indicator_of_mem hT, hΨ, indicator_of_mem h3, h2 hT, hf ω (h1.2 hT).2, ← (h1.2 hT).1]
      · have h3 : (X ω, C ω, V ω) ∉ {x : U × Curve × W | x.2.1 ∈ (stop D x.1).live} := fun h => hT (h1.1.2 h)
        rw [indicator_of_notMem hT, hΨ, indicator_of_notMem h3]
    rw [e1, ← lintegral_map mΨ (H.mX.prodMk (H.mC.prodMk H.mV)), H.law, lintegral_prod _ mΨ.aemeasurable]
    refine lintegral_congr fun u => ?_
    have mu : Measurable fun y : Curve × W => (u, y) := measurable_prodMk_left
    rw [lintegral_prod (fun y => Ψ (u, y)) (mΨ.comp mu).aemeasurable, ← lintegral_indicator (measurableSet_live (stop_valid hD u))]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ (stop D u).live
    · rw [indicator_of_mem hc]
      refine lintegral_congr fun v => ?_
      have h3 : (u, c, v) ∈ {x : U × Curve × W | x.2.1 ∈ (stop D x.1).live} := hc
      rw [hΨ, indicator_of_mem h3]
    · rw [indicator_of_notMem hc]
      refine (lintegral_congr fun v => ?_).trans lintegral_zero
      have h3 : (u, c, v) ∉ {x : U × Curve × W | x.2.1 ∈ (stop D x.1).live} := hc
      rw [hΨ, indicator_of_notMem h3]
  have rhs : ∫⁻ ω in T, ∫⁻ v, ∫⁻ c, Φ (S ω, v, c) ∂(Q.comap g mg) (S ω) ∂π ∂M =
      ∫⁻ u, ∫⁻ c in (stop D u).live, J (u, (stop D u).cut c) ∂chordal k w ∂M.map X := by
    set Ψ : U × Curve → ℝ≥0∞ := {x | x.2 ∈ (stop D x.1).live}.indicator fun x => J (x.1, (stop D x.1).cut x.2) with hΨ
    have mΨ : Measurable Ψ := Measurable.indicator (mJ.comp cutm) ml
    have e1 : ∫⁻ ω in T, ∫⁻ v, ∫⁻ c, Φ (S ω, v, c) ∂(Q.comap g mg) (S ω) ∂π ∂M = ∫⁻ ω, Ψ (X ω, C ω) ∂M := by
      rw [← lintegral_indicator H.mT]
      refine lintegral_congr_ae ?_
      filter_upwards [hev] with ω h1
      by_cases hT : ω ∈ T
      · have h3 : (X ω, C ω) ∈ {x : U × Curve | x.2 ∈ (stop D x.1).live} := h1.1.1 hT
        rw [indicator_of_mem hT, hΨ, indicator_of_mem h3, Kernel.comap_apply, ← hg ω (h1.2 hT).2, (h1.2 hT).1, hJ, hA, hf ω (h1.2 hT).2]
        refine lintegral_lintegral_swap ?_
        have h4 : Measurable fun y : W × Curve => (f (X ω, Y ω), y.1, y.2) := by fun_prop
        exact (mΦ.comp h4).aemeasurable
      · have h3 : (X ω, C ω) ∉ {x : U × Curve | x.2 ∈ (stop D x.1).live} := fun h => hT (h1.1.2 h)
        rw [indicator_of_notMem hT, hΨ, indicator_of_notMem h3]
    rw [e1, ← lintegral_map mΨ (H.mX.prodMk H.mC), hlawC, lintegral_prod _ mΨ.aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_indicator (measurableSet_live (stop_valid hD u))]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ (stop D u).live
    · have h3 : (u, c) ∈ {x : U × Curve | x.2 ∈ (stop D x.1).live} := hc
      rw [indicator_of_mem hc, hΨ, indicator_of_mem h3]
    · have h3 : (u, c) ∉ {x : U × Curve | x.2 ∈ (stop D x.1).live} := hc
      rw [indicator_of_notMem hc, hΨ, indicator_of_notMem h3]
  rw [lhs, rhs]
  refine lintegral_congr_ae ?_
  filter_upwards [hj] with u hu
  have mu : Measurable fun c : Curve => (u, c) := measurable_prodMk_left
  have mL := measurableSet_live (stop_valid hD u)
  have htl : ∀ c ∈ (stop D u).live, (stop D u).tail c = c.part (tim D (u, c)) 1 := fun c hc => stop_tail hD hc.1
  have mAu : Measurable fun y : Curve × Curve => A ((u, y.1), y.2) := by
    have h1 : Measurable fun y : Curve × Curve => ((u, y.1), y.2) := by fun_prop
    exact mA.comp h1
  have h1 := one_u hD (ν := chordal k w) u (q := Q.comap (Prod.mk u) measurable_prodMk_left)
    ⟨_, mt.comp mu, (ae_restrict_iff' mL).2 (Eventually.of_forall htl)⟩ (hκ u) hu.1 mAu
  refine (setLIntegral_congr_fun mL fun c hc => ?_).trans h1
  simp only [htl c hc]

/-- **The law given the stub**, with measurability almost everywhere. -/
theorem rest_law (hk : ordinary k) (hw : w.ready) (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0)
    (mX : AEMeasurable X M) (mC : AEMeasurable C M) (mV : AEMeasurable V M) (mS : AEMeasurable S M) (mY : AEMeasurable Y M)
    (mT : NullMeasurableSet T M) (law : M.map (fun ω => (X ω, C ω, V ω)) = (M.map X).prod ((chordal k w).prod π)) (aG : ∀ᵐ ω ∂M, ω ∈ G)
    (hY : ∀ ω ∈ G, ω ∈ T → (Y ω).Prefix (C ω) ∧ Y ω ≠ C ω ∧ 0 < N1_1.Lc (Y ω))
    (hT : ∀ ω ∈ G, ∀ ω' ∈ G, ω ∈ T → S ω = S ω' → ω' ∈ T)
    (g1 : ∀ ω ∈ G, ∀ ω' ∈ G, ω ∈ T → X ω = X ω' → (Y ω).Prefix (C ω') → S ω = S ω')
    (g2 : ∀ ω ∈ G, ∀ ω' ∈ G, ω ∈ T → S ω = S ω' → X ω = X ω' ∧ Y ω = Y ω') :
    ∃ L : Kernel Curve Curve, IsMarkovKernel L ∧ AEMeasurable (fun ω => (C ω).after (Y ω)) (M.restrict T) ∧
      (∀ᵐ ω ∂M, ω ∈ T → L (S ω) = chordIn (segChart (Y ω)) k (segWord w (Y ω))) ∧
      ∀ Φ : Curve × W × Curve → ℝ≥0∞, Measurable Φ →
        ∫⁻ ω in T, Φ (S ω, V ω, (C ω).after (Y ω)) ∂M = ∫⁻ ω in T, ∫⁻ v, ∫⁻ c, Φ (S ω, v, c) ∂L (S ω) ∂π ∂M := by
  obtain ⟨T₀, -, mT₀, eT⟩ := mT.exists_measurable_superset_ae_eq
  have eT' : ∀ᵐ ω ∂M, (ω ∈ T₀ ↔ ω ∈ T) := eT.mono fun ω h => iff_of_eq h
  set good : Set Ω := {ω | ω ∈ G ∧ X ω = mX.mk X ω ∧ C ω = mC.mk C ω ∧ V ω = mV.mk V ω ∧ S ω = mS.mk S ω ∧ Y ω = mY.mk Y ω ∧ (ω ∈ T₀ ↔ ω ∈ T)}
  have hgood : ∀ᵐ ω ∂M, ω ∈ good := by
    filter_upwards [aG, mX.ae_eq_mk, mC.ae_eq_mk, mV.ae_eq_mk, mS.ae_eq_mk, mY.ae_eq_mk, eT'] with ω h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  set E : Set Ω := (toMeasurable M goodᶜ)ᶜ
  have hE : ∀ ω ∈ E, ω ∈ good := fun ω h => by
    by_contra hn
    exact h (subset_toMeasurable _ _ hn)
  have aE : ∀ᵐ ω ∂M, ω ∈ E := by
    have h : M (toMeasurable M goodᶜ) = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hgood
    exact measure_eq_zero_iff_ae_notMem.1 h
  have H : Mk k w M π (mX.mk X) (mC.mk C) (mV.mk V) (mS.mk S) (mY.mk Y) T₀ E := by
    refine ⟨mX.measurable_mk, mC.measurable_mk, mV.measurable_mk, mS.measurable_mk, mY.measurable_mk, mT₀, (measurableSet_toMeasurable _ _).compl, aE,
      ?_, fun ω h h1 => ?_, fun ω h ω' h' h1 e => ?_, fun ω h ω' h' h1 e e' => ?_, fun ω h ω' h' h1 e => ?_⟩
    · rw [← Measure.map_congr mX.ae_eq_mk, ← law]
      refine Measure.map_congr ?_
      filter_upwards [mX.ae_eq_mk, mC.ae_eq_mk, mV.ae_eq_mk] with ω h1 h2 h3
      rw [h1, h2, h3]
    · obtain ⟨a, -, b, -, -, c, d⟩ := hE ω h
      rw [← b, ← c]; exact hY ω a (d.1 h1)
    · obtain ⟨a, -, -, -, b, -, d⟩ := hE ω h
      obtain ⟨a', -, -, -, b', -, d'⟩ := hE ω' h'
      rw [← b, ← b'] at e
      exact d'.2 (hT ω a ω' a' (d.1 h1) e)
    · obtain ⟨a, x, c, -, b, y, d⟩ := hE ω h
      obtain ⟨a', x', c', -, b', y', d'⟩ := hE ω' h'
      rw [← x, ← x'] at e
      rw [← y, ← c'] at e'
      rw [← b, ← b']
      exact g1 ω a ω' a' (d.1 h1) e e'
    · obtain ⟨a, x, c, -, b, y, d⟩ := hE ω h
      obtain ⟨a', x', c', -, b', y', d'⟩ := hE ω' h'
      rw [← b, ← b'] at e
      rw [← x, ← x', ← y, ← y']
      exact g2 ω a ω' a' (d.1 h1) e
  obtain ⟨L, hL', h1, h2, h3⟩ := H.main hk hw hL hR
  have er : M.restrict T₀ = M.restrict T := Measure.restrict_congr_set eT
  rw [er] at h1 h3
  have eA : (fun ω => (mC.mk C ω).after (mY.mk Y ω)) =ᵐ[M] fun ω => (C ω).after (Y ω) := by
    filter_upwards [mC.ae_eq_mk, mY.ae_eq_mk] with ω a b
    rw [a, b]
  refine ⟨L, hL', h1.congr (ae_restrict_of_ae eA), ?_, fun Φ mΦ => ?_⟩
  · filter_upwards [h2, hgood] with ω a b hT
    obtain ⟨-, -, -, -, b1, b2, d⟩ := b
    rw [b1, b2]
    exact a (d.2 hT)
  · have e1 := h3 Φ mΦ
    refine Eq.trans (Eq.trans (lintegral_congr_ae (ae_restrict_of_ae ?_)) e1) (lintegral_congr_ae (ae_restrict_of_ae ?_))
    · filter_upwards [hgood] with ω b
      obtain ⟨-, -, b0, b3, b1, b2, d⟩ := b
      rw [← b0, ← b3, ← b1, ← b2]
    · filter_upwards [hgood] with ω b
      obtain ⟨-, -, b0, b3, b1, b2, d⟩ := b
      rw [← b1]

end IGBlueprint.Lib.N78_Mxt
