import IGBlueprint.Lib.N27_5CnlAll

/-!
# Short helpers of a conical ray for every `ρ`

For the all-times clause of 79.1 at `ρ ≥ q/2 - 2` (in particular `ρ = 0`), where the line is simple. The frozen
`N28_2Fin.JointLaw` assumes `p.ρ < q/2 - 2`; the proof of `N27_5Cnl.conicalHelpers_of` does not use this. Here are
the structure without that field, the conclusion over it, and the same proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Helpers

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N27_5Cnl

/-- `N28_2Fin.JointLaw` without its field `force : p.ρ < avoid k`, so that it also covers a conical ray which does
not touch itself. -/
structure JointLawAll {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (Q : Measure (Ω × S))
    (P : Measure Ω) (Λ : Measure S) (k : ℝ) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (O : Window) (l : Sheet) (V : Window) (z : ℕ → ℂ) (φ : ℝ) (g : S → Fld V)
    (δ : S → ℕ → Ray) : Prop where
  prob : IsProbabilityMeasure P
  root : l.z = 0
  sheet : OnSheet P k b p θ h γ O l
  fam : OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) g δ
  dense : denseList V z
  mg : Measurable g
  mδ : Measurable δ
  le : O ≤ V
  dom : P.map (fun x => l.field O p (h x)) ≪ Λ.map fun e => restrictField O (g e)
  law : ∃ (κ : Kernel (Fld O) S) (_ : IsMarkovKernel κ) (F : Ω → Fld O) (hF : Measurable F),
    (Λ.map fun e => (restrictField O (g e), e)) = (Λ.map fun e => restrictField O (g e)) ⊗ₘ κ ∧
    (fun x => l.field O p (h x)) =ᵐ[P] F ∧ Q = P ⊗ₘ κ.comap F hF

/-- `N28_2Fin.ConicalHelpers` for every `ρ`: short ordinary helpers of a conical receiver. -/
def ConicalHelpersAll (k : ℝ) : Prop :=
  ∀ {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] (Q : Measure (Ω × S)) (P : Measure Ω)
    (Λ : Measure S) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray)
    (O : Window) (l : Sheet) (V : Window) (z : ℕ → ℂ) (φ : ℝ) (g : S → Fld V) (δ : S → ℕ → Ray),
    JointLawAll Q P Λ k b p θ h γ O l V z φ g δ →
    ∀ m : ℤ, -θ * p.σ - m * p.r = -φ * chi k →
    ∀ᵐ e ∂Q,
      let a := Passage.fromRay b.U l.z (γ e.1) p θ m
      ∀ r T, a.freshInterval r T → a.pos '' Icc r T ⊆ points O → l.marked b.U (γ e.1) r m →
        ∀ N ∈ 𝓝 (a.pos r), ∃ i, ∃ s ∈ Ioo r T,
          let c := Passage.ray V (z i) (δ e.2 i) k φ
          ∃ t ∈ c.I, c.fresh t ∧ c.earlier t ⊆ N ∧ c.earlier t ∩ a.pos '' Icc r T ⊆ {a.pos s} ∧
            a.matchedOut c k s t

/-- **Short helpers of a conical receiver.** -/
theorem conicalHelpersAll_of {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hR : HeightRead k) (hG : ConicPathG k) :
    ConicalHelpersAll k := by
  intro Ω S _ _ Q P Λ b p θ h γ O l V z φ g δ hJ m hm
  obtain ⟨Rd, R1, R2⟩ := hR
  have hP := hJ.prob
  have hF := hJ.fam
  have hPΛ : IsProbabilityMeasure Λ := hF.2.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hJ.sheet
  obtain ⟨κ, hκ, F, hFm, k1, k2, rfl⟩ := hJ.law
  have hVt : V ≠ ⊤ := by
    rcases N25_1Fin.bg_cases hF.2.1 with ⟨hU, -⟩ | ⟨-, he⟩
    · exact hU
    · cases he
  have hR0 : Measurable (restrictField O : Fld V → _) := N25_2.measurable_restrictField hJ.le
  have hRm : Measurable fun e => restrictField O (g e) := hR0.comp hJ.mg
  have hRV : Measurable fun e : Std V => restrictField O e.1 := hR0.comp measurable_fst
  have hac : P.map F ≪ Λ.map fun e => restrictField O (g e) := by
    rw [← Measure.map_congr k2]; exact hJ.dom
  have hT := measurable_toStd hJ.mg hJ.mδ
  have e1 : (Λ.map (toStd g δ)).map (fun e : Std V => restrictField O e.1) = Λ.map fun e => restrictField O (g e) :=
    Measure.map_map hRV hT
  have c1 := hG P b p θ h γ O l V (Λ.map (toStd g δ)) z φ (κ.map (toStd g δ)) hP hJ.sheet
    (family_std hVt hJ.mg hJ.mδ hF) hJ.dense hJ.le (by rw [e1]; exact hJ.dom) (Kernel.IsMarkovKernel.map _ hT)
    (push_disint hRm hRV hT (fun _ => rfl) k1) m hm
  have fx := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 (show p.q < 4 from a2 ▸ hk.2) a3 a5
  have gx := ae_good_ray a1 a3 a5
  have ge := (ae_good_fam hF).and (ae_fine_all hF)
  have c3 := ae_fiber hFm.aemeasurable hRm hac k1 ge
  -- the helpers as paths, for almost every pair
  have key : ∀ᵐ y ∂P ⊗ₘ κ.comap F hFm, ∀ d : Dat, At O (fun t => l.marked b.U (γ y.1) t m)
      (Ray.endTime (around b.U l.z) (γ y.1)) (Passage.fromRay b.U l.z (γ y.1) p θ m) d →
        Ev V l.z z d (γ y.1) (δ y.2) := by
    refine ae_all_iff.2 fun d => ae_joint (A := {x | At O (fun t => l.marked b.U (γ x) t m)
      (Ray.endTime (around b.U l.z) (γ x)) (Passage.fromRay b.U l.z (γ x) p θ m) d})
      (E := {y | Ev V l.z z d (γ y.1) (δ y.2)}) (null_ev (aemeas_fst hFm a5.2.1) hJ.mδ d) ?_
    filter_upwards [c1, k2, c3, fx, gx] with x x1 x2 x3 x4 x5 hA
    rw [Kernel.map_apply _ hT, x2] at x1
    rw [Kernel.comap_apply]
    filter_upwards [ae_of_ae_map hT.aemeasurable x1, x3] with e e1 e2
    have hA' : At O (fun t => l.marked b.U (γ x) t m) (Ray.endTime (around b.U l.z) (γ x))
      (Passage.fromRay b.U l.z (γ x) p θ m) d := hA
    obtain ⟨c, ρ, hc, hsub⟩ := hA'.disc
    have h1 := e1 c ρ hc d.r₀ d.v₁ hA'.fr.1 hA'.fr.2.1 hsub hA'.mark
    rw [raysOf_toStd e2.1] at h1
    exact ev_of_help x4 x5 e2.2 e2.1 hA' h1
  have hA := ae_rdsA R1 hP hJ.sheet m
  have hB := ae_rdsB R1 hJ.le hF
  have hH := ae_help_all hS hF hJ.dense
  filter_upwards [key, ae_fst (κ := κ) hFm (hA.and (fx.and (gx.and k2))), ae_snd hFm hRm hac k1 (ge.and (hB.and hH)),
    ae_same hFm hRm hac k1] with y y1 y2 y3 y4
  obtain ⟨u1, u2, u3, u4⟩ := y2
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := y3
  have hB' : ∀ i, RdsB Rd O V (fun B => l.field B p (h y.1)) (z i) (δ y.2 i) (hp V z φ k (δ y.2) i) := by
    intro i c r h1 h2 h3 N α β h4 h5 h6 h7
    have h8 := w3 i c r h1 h2 h3 N α β h4 h5 h6 h7
    have hle : ballWin (ratC c) r ≤ O := by
      show points (ballWin (ratC c) r) ⊆ points O; rw [points_ball]; exact h2
    have h9 := congrArg (restrictField (ballWin (ratC c) r)) (y4.trans u4.symm)
    rw [restrict_field hle a6 a7, restrict_restrict hle hJ.le] at h9
    exact Eq.mp (congrArg (fun f => Rd (ballWin (ratC c) r) f (hp V z φ k (δ y.2) i) α β) h9) h8
  intro a r T hfr hO hmk N hN
  exact ends R2 a7 u2 u3 w2 w1 u1 hB' w4 y1 hfr hO hmk hN

/-- **`ConicalHelpersAll` for every flowing `k`.** -/
theorem conicalHelpersAll {k : ℝ} (hk : flowing k) : ConicalHelpersAll k :=
  conicalHelpersAll_of hk (N27_5Closed.shortHelpers hk) (N27_5FinHR.heightRead hk) (N27_5Closed.conicPathG hk)

end IGBlueprint.Lib.N79_1Helpers
