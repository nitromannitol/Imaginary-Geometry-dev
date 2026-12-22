import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N15_8FinFun
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Node 19.4: the converse of the reversal between two walls

`walls_conv`: let the path consist, given its two walls, of independent pieces with the law `Q` in the gaps, and let
the law of the walls be invariant under the reversed reflection. If the law of the path is invariant, then `Q` is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N17_1Fin (measurable_piece)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK inChart_eq)

theorem dil_anti {a : ℝ} (ha : 0 < a) (z : Sph) :
    dilation a (antiExchange z) = antiExchange (dilation a⁻¹ z) := by
  have h0 : ∀ b : ℝ, dilation b (pt 0) = pt 0 := fun b => by
    show pt ((b : ℂ) * 0) = pt 0
    rw [mul_zero]
  induction z using OnePoint.rec with
  | infty =>
    show dilation a (antiExchange pole) = antiExchange pole
    rw [N3_2.anti_pole, h0]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · show dilation a (antiExchange (pt 0)) = antiExchange (dilation a⁻¹ (pt 0))
      rw [h0, N3_2.anti_zero]; rfl
    · have h1 : ((a⁻¹ : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast (inv_pos.2 ha).ne') hz
      show dilation a (antiExchange (pt z)) = antiExchange (pt (((a⁻¹ : ℝ) : ℂ) * z))
      rw [N3_2.anti_pt hz, N3_2.anti_pt h1]
      show pt ((a : ℂ) * _) = _
      congr 1
      have h2 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      conv_lhs => rw [← Complex.conj_ofReal a]
      rw [← map_mul]
      congr 1
      push_cast
      field_simp

theorem scaled_star {Q : Measure Curve} [IsFiniteMeasure Q] (hQ : Scaled Q) : Scaled (Q.map starPath) := by
  have hS := measurable_starPath
  have hu : IsCompact (univ : Set Sph) := isCompact_univ
  refine ⟨fun a ha => ?_, ?_⟩
  · have ha' := inv_pos.2 ha
    have m1 : Measurable fun c : Curve => c.map (dilation a) := N61_1.measurable_cmap (N17_2Rev.continuous_dilation ha)
    have m2 : Measurable fun c : Curve => c.map (dilation a⁻¹) :=
      N61_1.measurable_cmap (N17_2Rev.continuous_dilation ha')
    have e : (fun c : Curve => c.map (dilation a)) ∘ starPath = starPath ∘ fun c : Curve => c.map (dilation a⁻¹) := by
      funext c
      show (c.rev.map antiExchange).map (dilation a) = (c.map (dilation a⁻¹)).rev.map antiExchange
      have hd := (N17_2Rev.continuous_dilation ha).continuousOn (s := univ)
      have hd' := (N17_2Rev.continuous_dilation ha').continuousOn (s := univ)
      have hx := N3_2.continuous_antiExchange.continuousOn (s := univ)
      rw [show (c.map (dilation a⁻¹)).rev = c.rev.map (dilation a⁻¹) from turn_map (r := true) hu (subset_univ _) hd',
        N17_2Chart.map_map hu hu (subset_univ _) hx (mapsTo_univ _ _) hd,
        N17_2Chart.map_map hu hu (subset_univ _) hd' (mapsTo_univ _ _) hx]
      exact N17_2Chart.map_congr (subset_univ _) fun z _ => dil_anti ha z
    unfold inChart
    rw [Measure.map_map m1 hS, e, ← Measure.map_map hS m2, show Q.map (fun c => c.map (dilation a⁻¹)) = Q from
      hQ.dil _ ha']
  · refine AeFactor.ae_map_of_ae hS ?_
    filter_upwards [hQ.trace] with c hc
    rw [N3_2.trace_star]
    rintro _ ⟨z, hz, rfl⟩
    exact N3_2.mapsTo_antiExchange (hc hz)

/-- A law is determined by its image in a chart. -/
theorem chart_law {P Q : Measure Curve} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hP : ∀ᵐ c ∂P, c.trace ⊆ closure half)
    (hQ : ∀ᵐ c ∂Q, c.trace ⊆ closure half) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hi : InjOn f (closure half)) (h : inChart f P = inChart f Q) : P = Q := by
  have : Nonempty Curve := ⟨Curve.const pole⟩
  have hm := measurable_mapK hf
  have h0 : ∀ᵐ c ∂(P + Q), c.trace ⊆ closure half := ae_add_measure_iff.2 ⟨hP, hQ⟩
  obtain ⟨g, hg, -, h1⟩ := AeFactor.ae_factor (P := P + Q) hm (φ := id) measurable_id
    (ψ := fun d => Classical.epsilon fun c => c.trace ⊆ closure half ∧ mapK f c = d) (h0.mono fun c hc => by
      have h2 := Classical.epsilon_spec (p := fun c' : Curve => c'.trace ⊆ closure half ∧ mapK f c' = mapK f c)
        ⟨c, hc, rfl⟩
      refine N15_8Fin.map_inj hf hi hc h2.1 ?_
      change c.map f = _
      rw [← mapK_of hc, ← mapK_of h2.1]; exact h2.2.symm)
  obtain ⟨hP', hQ'⟩ := ae_add_measure_iff.1 h1
  have key : ∀ {M : Measure Curve}, (∀ᵐ c ∂M, id c = g (mapK f c)) → M = (M.map (mapK f)).map g := fun {M} h => by
    rw [Measure.map_map hg hm]
    conv_lhs => rw [← Measure.map_id (μ := M)]
    exact Measure.map_congr h
  rw [key hP', key hQ', ← inChart_eq hP, ← inChart_eq hQ, h]

/-- The conjugate of a kernel by two involutions. -/
theorem conj_kernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {Λ : Measure X} [IsProbabilityMeasure Λ]
    {S : X → X} (hS : Measurable S) (hSS : ∀ x, S (S x) = x) (hΛ : Λ.map S = Λ) {T : Y → Y} (hT : Measurable T)
    (θ : Kernel X Y) [IsMarkovKernel θ] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (h : (Λ ⊗ₘ θ).map (Prod.map S T) = Λ ⊗ₘ θ) : ∀ᵐ x ∂Λ, (θ x).map T = θ (S x) := by
  have : IsMarkovKernel (θ.map T) := Kernel.IsMarkovKernel.map _ hT
  have : IsMarkovKernel ((θ.map T).comap S hS) := Kernel.IsMarkovKernel.comap _ hS
  have e : Λ ⊗ₘ (θ.map T).comap S hS = Λ ⊗ₘ θ := by
    rw [← h]
    have : IsProbabilityMeasure ((Λ ⊗ₘ θ).map (Prod.map S T)) :=
      (Measure.isProbabilityMeasure_map_iff (hS.prodMap hT).aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hS.prodMap hT) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have e : Prod.map S T ⁻¹' (A ×ˢ B) = (S ⁻¹' A) ×ˢ (T ⁻¹' B) := rfl
    rw [e, Measure.compProd_apply_prod (hS hA) (hT hB)]
    conv_lhs => rw [← hΛ]
    rw [setLIntegral_map hA (Kernel.measurable_coe _ hB) hS]
    refine lintegral_congr fun x => ?_
    rw [Kernel.comap_apply, Kernel.map_apply _ hT, Measure.map_apply hT hB, hSS]
  have h1 := Kernel.ae_eq_of_compProd_eq e
  rw [← hΛ] at h1
  filter_upwards [ae_of_ae_map hS.aemeasurable h1] with x hx
  rw [← hx, Kernel.comap_apply, Kernel.map_apply _ hT, hSS]

/-- **The converse of the reversal between two walls.** -/
theorem walls_conv {Q : Measure Curve} [IsProbabilityMeasure Q] (hQ : Scaled Q) {Λ : Measure (Curve × Curve)}
    [IsProbabilityMeasure Λ] (hΛ : Λ.map (Prod.map starPath starPath) = Λ) (θ : Kernel (Curve × Curve) Curve)
    [IsMarkovKernel θ]
    (h1 : ∀ᵐ w ∂Λ, independentPieces (θ w) {C | C.gap w.1 w.2} fun C => inChart C.chart Q)
    (h2 : ∀ᵐ z ∂Λ ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2) (h3 : ∀ᵐ z ∂Λ ⊗ₘ θ, Wal z.1.1 z.1.2 z.2)
    (h4 : ((Λ ⊗ₘ θ).map Prod.snd).map starPath = (Λ ⊗ₘ θ).map Prod.snd) : Q.map starPath = Q := by
  have hS := measurable_starPath
  have hSS : Measurable (Prod.map starPath starPath) := hS.prodMap hS
  have hinv : ∀ w : Curve × Curve, Prod.map starPath starPath (Prod.map starPath starPath w) = w := fun w =>
    Prod.ext (star_star _) (star_star _)
  have : Nonempty (Curve × Curve) := ⟨(Curve.const pole, Curve.const pole)⟩
  -- the walls are functions of the path
  obtain ⟨α, hα, -, h5⟩ := AeFactor.ae_factor (P := Λ ⊗ₘ θ) (π := Prod.snd) (φ := Prod.fst) measurable_snd
    measurable_fst (ψ := fun c => Classical.epsilon fun a : Curve × Curve => Wal a.1 a.2 c) (h3.mono fun z hz => by
      have h := Classical.epsilon_spec (p := fun a : Curve × Curve => Wal a.1 a.2 z.2) ⟨_, hz⟩
      obtain ⟨e1, e2⟩ := wal_unique hz h
      exact Prod.ext e1 e2)
  set ν := (Λ ⊗ₘ θ).map Prod.snd with hν
  have h6 : ∀ᵐ c ∂ν, Wal (α c).1 (α c).2 c := by
    refine AeFactor.ae_map_of_ae measurable_snd ?_
    filter_upwards [h3, h5] with z a b
    rwa [← b]
  have h7 := h6
  rw [← h4] at h7
  have h8 := ae_of_ae_map hS.aemeasurable h7
  have h9 : ∀ᵐ c ∂ν, Prod.map starPath starPath (α c) = α (starPath c) := by
    filter_upwards [h6, h8] with c a b
    obtain ⟨e1, e2⟩ := wal_unique a.star b
    exact Prod.ext e1 e2
  have hg : Measurable fun c => (α c, c) := hα.prodMk measurable_id
  have h10 : Λ ⊗ₘ θ = ν.map fun c => (α c, c) := by
    rw [hν, Measure.map_map hg measurable_snd]
    conv_lhs => rw [← Measure.map_id (μ := Λ ⊗ₘ θ)]
    exact Measure.map_congr (h5.mono fun z hz => Prod.ext hz rfl)
  have h11 : (Λ ⊗ₘ θ).map (Prod.map (Prod.map starPath starPath) starPath) = Λ ⊗ₘ θ := by
    conv_rhs => rw [h10, ← h4, Measure.map_map hg hS]
    rw [h10, Measure.map_map (hSS.prodMap hS) hg]
    exact Measure.map_congr (h9.mono fun c hc => Prod.ext hc rfl)
  have key := conj_kernel hSS hinv hΛ hS θ h11
  have h12 := h1
  rw [← hΛ] at h12
  obtain ⟨w, a1, a2, a3, a4⟩ := (h1.and ((ae_of_ae_map hSS.aemeasurable h12).and
    ((Measure.ae_ae_of_ae_compProd h2).and key))).exists
  obtain ⟨c, hc⟩ := a3.exists
  have hL := hc.1
  have hR := hc.2.1
  have hL' := hc.2.2.1
  have hR' := hc.2.2.2.1
  obtain ⟨C, hC, -⟩ := (runs_of hc).tiled.2.2 0 1 le_rfl one_pos le_rfl
  have hCm := gap_marked hC
  have hD : (mate C).gap (starPath w.1) (starPath w.2) := gap_star hL hR hL' hR' hC
  have hDm := gap_marked hD
  have b1 : (θ (Prod.map starPath starPath w)).map (mate C).piece = inChart (mate C).chart Q := (a2.1 _ hD).2
  have b2 : ((θ w).map starPath).map (mate C).piece = inChart (mate C).chart (Q.map starPath) := by
    have hM := measurable_moved antiH true
    have he : (mate C).piece ∘ starPath =ᵐ[θ w] (fun c => (turn true c).map antiH) ∘ C.piece := by
      filter_upwards [a3] with c hc
      have hv := hc.2.2.2.2.2.2.2.2.2.2.2.1
      exact (runs_star hL hL' (runs_of hc) (fun C hC => ⟨hv _ ⟨hC.2.2.1.2.1, hC.2.2.2.1.2.1⟩,
        hv _ ⟨hC.2.2.1.1, hC.2.2.2.1.1⟩⟩) fun C hC => (gap_marked hC).2).2 C hC
    rw [Measure.map_map (measurable_piece _) hS, Measure.map_congr he,
      ← Measure.map_map hM (measurable_piece C), (a1.1 C hC).2]
    exact ((carry_anti hQ (scaled_star hQ) rfl).law C hCm.1 hCm.2).2
  rw [a4, b1] at b2
  have hs := chart_spec hDm.1
  have : IsProbabilityMeasure (Q.map starPath) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  exact (chart_law hQ.trace (scaled_star hQ).trace hs.1.1.2 hs.2 b2).symm

end IGBlueprint.Lib.N19_4Fin
