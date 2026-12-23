import IGBlueprint.Lib.N72_8FinRraLed
import IGBlueprint.Lib.N66_1FinRFrs

/-!
# Node 72.8, `RayRid`: a ray is led by a strand at every fresh visit

`fresh_led`: a fresh visit which is seen by both lists of helpers is led by a gate line, so by a strand. `fresh_sheet`: the visits of a ray on a sheet, as in
`N66_1Fin.fresh_sheet`, with the test `LineGood`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Rra

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N66_1Fin (fresh_cut)

variable {k : ℝ} {C : Set Sample}

theorem fresh_led (hk : 0 < chi k) {O : Window} {h : Fld O} {B : Set ℂ} {c c' : ℕ → Passage} {a : Passage} {s : ℝ}
    (W : Pairs k (fun g => LineGood C k g ∩ {h | GateFacts k g h}) h B c c') (hB : IsOpen B)
    (hBb : Bornology.IsBounded B) {x x' : ℝ} (ha : Help a c k x x') (ha' : Help a c' k x x') (pa : IsPath a) (hs : a.fresh s)
    (hsB : a.pos s ∈ B) (hx : x < s) (hx' : s < x') : Led C k h a s := by
  obtain ⟨i, j, N, p₀, p, S, q, V, σ, t, hsp, hc⟩ := fresh_cut W hB hBb ha ha' pa hs hsB hx hx'
  obtain ⟨g, H', G, τ, -, m, -, -, -, ⟨f1, f3⟩, f4, -, f5, f6, -⟩ := hc .left
  have hs0 : s ∈ Ioo p₀ S := ⟨t.lt₀.trans hsp.1, hsp.2⟩
  have hs1 : s ∈ Icc p₀ S := Ioo_subset_Icc_self hs0
  have hσ : σ s ∈ Ioo (σ p) (σ S) := ⟨(t.lt_iff t.mp hs1).2 hsp.1, (t.lt_iff hs1 t.mS).2 hsp.2⟩
  exact (led_of_lead f1 f4 f5 f6 hσ).twin (t.twin hk.ne' pa (W.path i) hs0)

/-- **A ray is led by a strand at its fresh visits.** -/
theorem fresh_sheet {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (hk : flowing k) (hC : Carrier k C) (hP : IsProbabilityMeasure P)
    {O : Window} {b : Background} {p : Seed} {l : Sheet} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (ha : OnSheet P k b p θ h γ O l) :
    ∀ᵐ x ∂P, ∀ (m : ℤ) (s : ℝ), let A := Passage.fromRay b.U l.z (γ x) p θ m
      A.fresh s → A.pos s ∈ points O → l.marked b.U (γ x) s m → Led C k (l.field O p (h x)) A s := by
  have hchi : 0 < chi k := chi_pos hk
  have h273 := N27_3Final.n27_3_of fun _ h => N27_5Closed.shrinkingTrials h
  have hcon : ConicHelp k := conicHelp_of (N27_5FinHR.heightRead hk) (conicPath_of (N27_5Closed.conicPathG hk))
  set T' : GatePair → Set HField := fun g => LineGood C k g ∩ {h | GateFacts k g h} with hT'd
  have hT' : Typical k T' := typical_facts hk (T := LineGood C k) (typical_lineGood hk hC)
  have hcut : PairCuts k T' := N27_3K13.pairCuts_of_cuts hk (bddCuts hk hT')
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  have hk4 : p.q < 4 := a2 ▸ hk.2
  have fa := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 hk4 a3 a5
  have key : ∀ᵐ x ∂P, ∀ (m : ℤ) (c₀ : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) → ball (ratC c₀) ρ ⊆ points O → ∀ s : ℝ,
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        A.fresh s → A.pos s ∈ ball (ratC c₀) (ρ / 2) → l.marked b.U (γ x) s m → Led C k (l.field O p (h x)) A s := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun c₀ => ae_all_iff.2 fun ρ => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ ball (ratC c₀) ρ ⊆ points O
    swap
    · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hc
    obtain ⟨hρ, hball⟩ := hc
    set V := ballWin (ratC c₀) ρ with hVd
    set O₁ := ballWin (ratC c₀) (ρ / 2) with hOd
    obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC c₀) hρ
    have hVO : V ≤ O := by show points V ⊆ points O; rw [hVd, points_ball]; exact hball
    have hOV : insideCompactly O₁ V := inside_disc (by linarith)
    have hOV' : O₁ ≤ V := fun w hw => hOV.2 (subset_closure hw)
    have hOne : (points O₁).Nonempty := (disc_facts (q := ratC c₀) (half_pos hρ)).1.1
    obtain ⟨zz, hzz⟩ := exists_dense_seeds V g1.1
    set z : ℕ → ℂ := fun i => zz (i / 2) with hz
    set φA := (θ * p.σ + m * p.r) / chi k with hφA
    set ψ : ℕ → ℝ := fun _ => φA with hψ
    have d0 : denseList V (z ∘ fun i => 2 * i) := by
      have : (z ∘ fun i => 2 * i) = zz := funext fun i => by simp [hz]
      rw [this]; exact hzz
    have d1 : denseList V (z ∘ fun i => 2 * i + 1) := by
      have : (z ∘ fun i => 2 * i + 1) = zz := funext fun i => by
        show zz ((2 * i + 1) / 2) = zz i
        congr 1; omega
      rw [this]; exact hzz
    have hSA : OnSheet P k b p θ h γ V l := ⟨a1, a2, a3, a4, a5, hVO.trans a6, over_mono hVO a7⟩
    have hFA : AEMeasurable (fun x => l.field O₁ p (h x)) P :=
      ((N25_2.measurable_add_fld _).comp
        (N25_2.measurable_restrictField (hOV'.trans (hVO.trans a6)))).comp_aemeasurable a4.1
    have acA := field_ac a1 a3 a4 g1 (hVO.trans a6) hOne hOV.1 hOV.2 (over_mono hVO a7)
    obtain ⟨Λ, J, hΛ, hJ, j1, j2, j3, -, κ, hκ, F', hF', k1, k2, k3⟩ :=
      exists_cast hk g1 g2 g3 hOV' (z := z) (fun i => hzz.1 (mem_range_self _)) ψ hFA acA
    have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
    have hlawF : Λ.map Prod.fst = gffLaw V 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
    have hR : Measurable fun e : Std V => restrictField O₁ e.1 :=
      (N25_2.measurable_restrictField hOV').comp measurable_fst
    have eR : Λ.map (fun e : Std V => restrictField O₁ e.1) = (gffLaw V 0).map (restrictField O₁) := by
      rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hOV') measurable_fst]; rfl
    have hread : ∀ᵐ x ∂P, ∀ᵐ e ∂κ (l.field O₁ p (h x)), restrictField O₁ e.1 = l.field O₁ p (h x) := by
      have h1 : ∀ᵐ e ∂P ⊗ₘ κ.comap F' hF', restrictField O₁ e.2.1 = l.field O₁ p (h e.1) := by
        rw [← k3]; exact j3
      filter_upwards [Measure.ae_ae_of_ae_compProd h1, k2] with x hx hx'
      rw [Kernel.comap_apply, ← hx'] at hx
      exact hx
    have hall := ((ae_fine_all hΛ).and ((ae_help h273 hΛ _ odd_inj (fun _ => rfl) d1).and
      ((regions_cuts hcut hρ hΛ).and (ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun i' : ℕ =>
          ae_pair h273 hΛ (i := 2 * i) (j := 2 * i' + 1) (by omega)))))
    have hallA := ae_fiber hFA hR (by rw [eR]; exact acA) k1 hall
    have cA := hcon P b p θ h γ l (ratC c₀) ρ Λ z ψ κ hP hρ hSA hΛ hκ k1 (fun i => 2 * i) φA m
      even_inj (fun _ => rfl) d0 (by rw [hφA]; exact angle_eq hchi.ne' _ _ _)
    have cB := hcon P b p θ h γ l (ratC c₀) ρ Λ z ψ κ hP hρ hSA hΛ hκ k1 (fun i => 2 * i + 1) φA m
      odd_inj (fun _ => rfl) d1 (by rw [hφA]; exact angle_eq hchi.ne' _ _ _)
    filter_upwards [hread, hallA, cA, cB, fa] with x x1 x2 x3 x4 x5
    intro _ _ s A hst hsq hms
    obtain ⟨e, y1, ⟨y2, y4, y5, y6⟩, y7, y8⟩ := (x1.and (x2.and (x3.and x4))).exists
    have pA : IsPath A := x5.isPath
    obtain ⟨α, β, hα, hβ, i1, i2⟩ := exists_stay hst isOpen_ball hsq
    have hmA : ∀ s' ∈ Icc α β, l.marked b.U (γ x) s' m := fun s' hs' =>
      x5.marked_persist (p := p) (θ := θ) (over_mono (hOV'.trans hVO) a7) isPreconnected_Icc i1
        (fun r hr => by rw [hOd, points_ball]; exact i2 ⟨r, hr, rfl⟩) ⟨hα.le, hβ.le⟩ hs' hms
    have HA := y7 α β (hα.trans hβ) i1 i2 hmA
    have HB := y8 α β (hα.trans hβ) i1 i2 hmA
    have W : Pairs k T' (restrictField O₁ e.1) (ball (ratC c₀) (ρ / 2))
        (fun i => psg V z ψ k (raysOf e) (2 * i)) (fun i => psg V z ψ k (raysOf e) (2 * i + 1)) :=
      ⟨fun i => (y2 _).isPath, fun i => (y2 _).isPath, fun i α β => y4 i α β, fun i i' => (y6 i i').1,
        fun i i' => (y6 i i').2, fun i i' D hD hDB => y5 _ _ (by omega) D hD hDB⟩
    have L := fresh_led hchi W isOpen_ball isBounded_ball HA HB pA hst hsq hα hβ
    rw [y1, ← restrict_field (hOV'.trans hVO) a6 a7] at L
    exact L.up (hOV'.trans hVO)
  filter_upwards [key] with x hx m s A hst hsO hms
  obtain ⟨c₀, ρ, h1, h2, h3⟩ := exists_ratball2 O.isOpen hsO
  exact hx m c₀ ρ h1 h2 s hst h3 hms

end IGBlueprint.Lib.N72_8Fin.Rra
