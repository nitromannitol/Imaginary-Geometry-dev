import IGBlueprint.Lib.N36_1FinPairs

/-!
# Node 36.1: the gate pair on the side of the contact, almost surely

`orderedGates`: step 2, `OrderedGates k`. The reduction to helpers is the one of `N27_5Fin.n27_5_from`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N36_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin

/-- **Step 2.** -/
theorem orderedGates {k : ℝ} (hk : flowing k) : OrderedGates k := by
  have hS : ∀ k, flowing k → ShrinkingTrials k := fun _ hk => N27_5Closed.shrinkingTrials hk
  have h273 : Frozen27_3 := N27_3Final.n27_3_of hS
  have hcut : ∀ k, flowing k → ∀ T : GatePair → Set HField, Typical k T → PairCuts k T :=
    fun k hk T hT => N27_3K13.pairCuts_of_cuts hk (N27_3Fin.bddCuts hk hT)
  have hcon : ∀ k, flowing k → ConicHelp k := fun k hk =>
    conicHelp_of (N27_5FinHR.heightRead hk) (conicPath_of (N27_5Closed.conicPathG hk))
  intro Ω _ P O b c p q l j θ φ h g γ δ hP ha hb T hT
  have hchi : 0 < chi k := chi_pos hk
  set T' : GatePair → Set HField := fun g => T g ∩ {h | GateFacts k g h} with hT'd
  have hT' : Typical k T' := typical_facts hk hT
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  have hk4 : p.q < 4 := a2 ▸ hk.2
  have hk4' : q.q < 4 := b2 ▸ hk.2
  have fa := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 hk4 a3 a5
  have fb := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 b1 hk4' b3 b5
  have key : ∀ᵐ x ∂P, ∀ (m n : ℤ) (c₀ : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) → ball (ratC c₀) ρ ⊆ points O →
      l.field O p (h x) = j.field O q (g x) → ∀ s t : ℝ,
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ ball (ratC c₀) (ρ / 2) →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          ¬ A.sameIn B s t → ∀ e, A.onSide B s t e → A.noCommonNear B s t →
            SideGate k T (l.field O p (h x)) A B s t e := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun c₀ => ae_all_iff.2 fun ρ => ?_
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
    set φB := (φ * q.σ + n * q.r) / chi k with hφB
    set ψ : ℕ → ℝ := fun i => if i % 2 = 0 then φA else φB with hψ
    have e0 : ∀ i, ψ (2 * i) = φA := fun i => by simp [hψ]
    have e1 : ∀ i, ψ (2 * i + 1) = φB := fun i => by simp [hψ, Nat.add_mod]
    have d0 : denseList V (z ∘ fun i => 2 * i) := by
      have : (z ∘ fun i => 2 * i) = zz := funext fun i => by simp [hz]
      rw [this]; exact hzz
    have d1 : denseList V (z ∘ fun i => 2 * i + 1) := by
      have : (z ∘ fun i => 2 * i + 1) = zz := funext fun i => by
        show zz ((2 * i + 1) / 2) = zz i
        congr 1; omega
      rw [this]; exact hzz
    have hSA : OnSheet P k b p θ h γ V l := ⟨a1, a2, a3, a4, a5, hVO.trans a6, over_mono hVO a7⟩
    have hSB : OnSheet P k c q φ g δ V j := ⟨b1, b2, b3, b4, b5, hVO.trans b6, over_mono hVO b7⟩
    have hFA : AEMeasurable (fun x => l.field O₁ p (h x)) P :=
      ((N25_2.measurable_add_fld _).comp
        (N25_2.measurable_restrictField (hOV'.trans (hVO.trans a6)))).comp_aemeasurable a4.1
    have hFB : AEMeasurable (fun x => j.field O₁ q (g x)) P :=
      ((N25_2.measurable_add_fld _).comp
        (N25_2.measurable_restrictField (hOV'.trans (hVO.trans b6)))).comp_aemeasurable b4.1
    have acA := field_ac a1 a3 a4 g1 (hVO.trans a6) hOne hOV.1 hOV.2 (over_mono hVO a7)
    have acB := field_ac b1 b3 b4 g1 (hVO.trans b6) hOne hOV.1 hOV.2 (over_mono hVO b7)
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
    have hall := ((ae_fine_all hΛ).and ((ae_help h273 hΛ _ even_inj e0 d0).and
      ((ae_help h273 hΛ _ odd_inj e1 d1).and ((regions_cuts (hcut k hk T' hT') hρ hΛ).and
        (ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun i' : ℕ =>
          ae_pair h273 hΛ (i := 2 * i) (j := 2 * i' + 1) (by omega))))))
    have hallA := ae_fiber hFA hR (by rw [eR]; exact acA) k1 hall
    have cA := hcon k hk P b p θ h γ l (ratC c₀) ρ Λ z ψ κ hP hρ hSA hΛ hκ k1 (fun i => 2 * i) φA m
      even_inj e0 d0 (by rw [hφA]; exact angle_eq hchi.ne' _ _ _)
    have cB := hcon k hk P c q φ g δ j (ratC c₀) ρ Λ z ψ κ hP hρ hSB hΛ hκ k1 (fun i => 2 * i + 1) φB n
      odd_inj e1 d1 (by rw [hφB]; exact angle_eq hchi.ne' _ _ _)
    filter_upwards [hread, hallA, cA, cB, fa, fb] with x x1 x2 x3 x4 x5 x6
    intro _ _ hE s t A B hst hsq hms hmt hnot e₀ hon hno
    have hEO : l.field O₁ p (h x) = j.field O₁ q (g x) := by
      have h1 := congrArg (restrictField O₁) hE
      rwa [restrict_field (hOV'.trans hVO) a6 a7, restrict_field (hOV'.trans hVO) b6 b7] at h1
    rw [← hEO] at x4
    obtain ⟨e, y1, ⟨y2, y3, y4, y5, y6⟩, y7, y8⟩ := (x1.and (x2.and (x3.and x4))).exists
    have pA : IsPath A := x5.isPath
    have pB : IsPath B := x6.isPath
    have hsq' : B.pos t ∈ ball (ratC c₀) (ρ / 2) := hst.2.2 ▸ hsq
    obtain ⟨α, β, hα, hβ, i1, i2⟩ := exists_stay hst.1 isOpen_ball hsq
    obtain ⟨α', β', hα', hβ', i1', i2'⟩ := exists_stay hst.2.1 isOpen_ball hsq'
    have hmA : ∀ s' ∈ Icc α β, l.marked b.U (γ x) s' m := fun s' hs' =>
      x5.marked_persist (p := p) (θ := θ) (over_mono (hOV'.trans hVO) a7) isPreconnected_Icc i1
        (fun r hr => by rw [hOd, points_ball]; exact i2 ⟨r, hr, rfl⟩) ⟨hα.le, hβ.le⟩ hs' hms
    have hmB : ∀ s' ∈ Icc α' β', j.marked c.U (δ x) s' n := fun s' hs' =>
      x6.marked_persist (p := q) (θ := φ) (over_mono (hOV'.trans hVO) b7) isPreconnected_Icc i1'
        (fun r hr => by rw [hOd, points_ball]; exact i2' ⟨r, hr, rfl⟩) ⟨hα'.le, hβ'.le⟩ hs' hmt
    have HA := y7 α β (hα.trans hβ) i1 i2 hmA
    have HB := y8 α' β' (hα'.trans hβ') i1' i2' hmB
    have W : Pairs k T' (restrictField O₁ e.1) (ball (ratC c₀) (ρ / 2))
        (fun i => psg V z ψ k (raysOf e) (2 * i)) (fun i => psg V z ψ k (raysOf e) (2 * i + 1)) :=
      ⟨fun i => (y2 _).isPath, fun i => (y2 _).isPath, fun i α β => y4 i α β, fun i i' => (y6 i i').1,
        fun i i' => (y6 i i').2, fun i i' D hD hDB => y5 _ _ (by omega) D hD hDB⟩
    have L := sideGate_of_pairs W hchi (fun g H' hH' => hH'.2) isOpen_ball isBounded_ball HA HB hα hβ hα' hβ'
      pA pB hst hsq hnot hon hno
    rw [y1, ← restrict_field (hOV'.trans hVO) a6 a7] at L
    exact SideGate.enlarge (hOV'.trans hVO) (fun g => inter_subset_left) L
  filter_upwards [key] with x hx hE m n s t A B hst hsO hms hmt
  obtain ⟨c₀, ρ, h1, h2, h3⟩ := exists_ratball2 O.isOpen hsO
  exact hx m n c₀ ρ h1 h2 hE s t hst h3 hms hmt

end IGBlueprint.Lib.N36_1Fin
