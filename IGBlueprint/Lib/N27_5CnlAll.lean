import IGBlueprint.Lib.N27_5CnlEnd
import IGBlueprint.Lib.N27_5Closed

/-!
# Node 28.2: `ConicalHelpers`

`conicalHelpers_of`: short helpers of a conical receiver, from the short helpers of 27.3, the reading of the
heights and `ConicPathG k`. `conicalHelpers`: the same without hypotheses, for every flowing `k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Cnl

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N22_1Fin

/-- The first clause of `HeightRead`. -/
def Reads1 (k : ℝ) (Rd : HRel) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (O : Window) (l : Sheet), IsProbabilityMeasure P → OnSheet P k b p θ h γ O l →
    ∀ᵐ x ∂P, ∀ (m : ℤ) (α β : ℝ), let a := Passage.fromRay b.U l.z (γ x) p θ m
      α < β → Icc α β ⊆ a.I → a.pos '' Icc α β ⊆ points O → (∀ s ∈ Icc α β, l.marked b.U (γ x) s m) →
        Rd O (l.field O p (h x)) a α β

/-- The readings of the receiver. -/
theorem ae_rdsA {k : ℝ} {Rd : HRel} (R1 : Reads1 k Rd) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} {O : Window} {l : Sheet}
    (hP : IsProbabilityMeasure P) (hS : OnSheet P k b p θ h γ O l) (m : ℤ) :
    ∀ᵐ x ∂P, RdsA Rd O (fun B => l.field B p (h x)) (fun t => l.marked b.U (γ x) t m)
      (Passage.fromRay b.U l.z (γ x) p θ m) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hS
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun r => ?_
  by_cases hc : 0 < (r : ℝ) ∧ ball (ratC c) r ⊆ points O
  swap
  · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hc
  have hle : ballWin (ratC c) r ≤ O := by
    show points (ballWin (ratC c) r) ⊆ points O; rw [points_ball]; exact hc.2
  have h1 := R1 P b p θ h γ (ballWin (ratC c) r) l hP ⟨a1, a2, a3, a4, a5, hle.trans a6, over_mono hle a7⟩
  filter_upwards [h1] with x hx _ _ α β h2 h3 h4 h5
  exact hx m α β h2 h3 (by rw [points_ball]; exact h4) h5

/-- The readings of the family. -/
theorem ae_rdsB {k : ℝ} {Rd : HRel} (R1 : Reads1 k Rd) {S : Type} [MeasurableSpace S] {Λ : Measure S} {O V : Window}
    (hOV : O ≤ V) {z : ℕ → ℂ} {φ : ℝ} {g : S → Fld V} {δ : S → ℕ → Ray}
    (hF : OrdinaryFamily (.proper V 0) k Λ z (fun _ => φ) g δ) :
    ∀ᵐ e ∂Λ, ∀ i, RdsB Rd O V (fun B => restrictField B (g e)) (z i) (δ e i) (hp V z φ k (δ e) i) := by
  have hPΛ : IsProbabilityMeasure Λ := hF.2.2.1
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun c => ae_all_iff.2 fun r => ?_
  by_cases hc : 0 < (r : ℝ) ∧ ball (ratC c) r ⊆ points O ∧ z i ∉ ball (ratC c) r
  swap
  · exact ae_of_all _ fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  have hle : ballWin (ratC c) r ≤ O := by
    show points (ballWin (ratC c) r) ⊆ points O; rw [points_ball]; exact hc.2.1
  have h0 : ∀ᵐ e ∂Λ, ∀ (N : ℤ) (α β : ℝ), α < β → Icc α β ⊆ (hp V z φ k (δ e) i).I →
      (hp V z φ k (δ e) i).pos '' Icc α β ⊆ ball (ratC c) r →
      (∀ s ∈ Icc α β, (discSheet (z i) (ratC c) N).marked V (δ e i) s 0) →
        Rd (ballWin (ratC c) r) (restrictField (ballWin (ratC c) r) (g e)) (hp V z φ k (δ e) i) α β := by
    refine ae_all_iff.2 fun N => ?_
    have h1 := R1 Λ (.proper V 0) (.flow k 0 0) φ g (fun e => δ e i) (ballWin (ratC c) r)
      (discSheet (z i) (ratC c) N) hPΛ ⟨N26_1Fin.flow_good k hF.1, rfl, hF.2.1, hF.2.2.2.1, hF.2.2.2.2.1 i,
        hle.trans hOV, discSheet_over hc.1 hc.2.2 N⟩
    filter_upwards [h1] with e he α β h2 h3 h4 h5
    have h6 := he 0 α β h2 h3 (by rw [points_ball]; exact h4) h5
    exact Eq.mp (congrArg (fun f => Rd (ballWin (ratC c) r) f (hp V z φ k (δ e) i) α β) (flow_field hF.1.1 _ _ _)) h6
  exact h0.mono fun e he _ _ _ => he

/-- The event of one list of data is null measurable for every law with a measurable family. -/
theorem null_ev {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {Q : Measure (Ω × S)} [IsFiniteMeasure Q]
    {V : Window} {l₀ : ℂ} {z : ℕ → ℂ} {γ : Ω → Ray} {δ : S → ℕ → Ray} (hγ : AEMeasurable (fun y : Ω × S => γ y.1) Q)
    (hδ : Measurable δ) (d : Dat) : NullMeasurableSet {y : Ω × S | Ev V l₀ z d (γ y.1) (δ y.2)} Q := by
  have e : {y : Ω × S | Ev V l₀ z d (γ y.1) (δ y.2)} = ⋃ (i : ℕ) (n : ℕ), (fun y : Ω × S =>
      (pathOf l₀ (γ y.1 d.n), pathOf (z i) (δ y.2 i n), endOf (exhauster (around V (z i)) n) (δ y.2 i n))) ⁻¹'
        hlpSet d.r₀ d.r d.u d.v (closedBall (ratC d.q) d.ρ) := by
    ext y; simp only [mem_iUnion]; rfl
  rw [e]
  refine NullMeasurableSet.iUnion fun i => NullMeasurableSet.iUnion fun n => null_preimage ?_ fun μ _ =>
    null_hlp _ _ _ _ isClosed_closedBall μ
  have h1 : Measurable fun y : Ω × S => δ y.2 i n :=
    (measurable_pi_apply n).comp ((measurable_pi_apply i).comp (hδ.comp measurable_snd))
  exact ((measurable_pathOf l₀).comp_aemeasurable ((measurable_pi_apply d.n).comp_aemeasurable hγ)).prodMk
    (((measurable_pathOf (z i)).comp h1).prodMk ((measurable_endOf _).comp h1)).aemeasurable

/-- **Short helpers of a conical receiver.** -/
theorem conicalHelpers_of {k : ℝ} (hk : flowing k) (hS : ShortHelpers k) (hR : HeightRead k) (hG : ConicPathG k) :
    ConicalHelpers k := by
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

/-- **`ConicalHelpers` for every flowing `k`.** -/
theorem conicalHelpers {k : ℝ} (hk : flowing k) : ConicalHelpers k :=
  conicalHelpers_of hk (N27_5Closed.shortHelpers hk) (N27_5FinHR.heightRead hk) (N27_5Closed.conicPathG hk)

end IGBlueprint.Lib.N27_5Cnl
