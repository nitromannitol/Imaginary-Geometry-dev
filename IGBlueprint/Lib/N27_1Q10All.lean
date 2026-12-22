import IGBlueprint.Lib.N27_1Q10Ac
import IGBlueprint.Lib.N29_2Reindex

/-!
# Node 27.1, piece Q10: the same stopped rays in a disc, for all members of a family

`same_all`: a fact which holds almost surely for the family over the zero boundary field of a window `W` holds,
for almost every outcome of a family over any background, for some outcome over `W` with the same stopped
rays of all members in `J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1Q10

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3K8 (Ob h21 h22)
open N21_2Fin (GivenL)

theorem ae_rg1 {p : Seed} (hp : p.good) {b : Background} (hb : b.fits p) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, Rg p (around b.U z) (γ x) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    exact rg_proper (exitLaws_of h22 hp (N30_2Around.properData_around _ h1 hU h3 h2 hz)) hs'
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    have hfull := (entLaws_of h21 hp).full
    rw [← he.2] at hfull
    filter_upwards [hal, ae_of_ae_map he.1 hfull] with x ⟨j, _, hj⟩ hx
    rw [hj, around_top hU]
    exact rg_plane hx j

/-- A family with another version of the field. -/
theorem family_congr' {p : Seed} {b : Background} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℂ}
    {θ : ℕ → ℝ} {h h' : Ω → Fld b.U} {γ : Ω → ℕ → Ray} (hf : RayFamily b p P z θ h γ) (hF : h =ᵐ[P] h') :
    RayFamily b p P z θ h' γ := by
  have h1 := fun j : ℕ => N25_1Fin.family_congr (n := 1) (z := fun _ => z j) (θ := fun _ => θ j)
    (γ := fun x _ => γ x j) ⟨hf.1, hf.2.1, hf.2.2.1, fun _ => hf.2.2.2.1 j,
      N29_2.independentOver_precomp_map hf.2.2.2.2 (fun _ : Fin 1 => j) (fun a b _ => Subsingleton.elim a b)
        (fun _ => id) fun _ => measurable_id⟩ hF
  obtain ⟨K, h5, h6⟩ := hf.2.2.2.2
  exact ⟨hf.1, hf.2.1, (h1 0).2.2.1, fun j => (h1 j).2.2.2.1 0, K, given_congr_left h5 hF, by
    rw [Measure.map_congr hF.symm]; exact h6⟩

/-- The exit ray of one member as a measurable reading, with its conditional law. -/
theorem exists_reading {p : Seed} (hp : p.good) {b : Background} (hb : b.fits p) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld b.U} (hl : HasLawOn P h b.law)
    {z : ℂ} {θ : ℝ} {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) {V O : Window} (hO : Ob b z V O) :
    ∃ Φ : Ray → RayPath, Measurable Φ ∧ (∀ᵐ x ∂P, Φ (γ x) = rayCode (Ray.stop (around b.U z) V (γ x))) ∧
      (∀ᵐ x ∂P, Ray.stop (around b.U z) V (γ x) ∈ Good) ∧ GivenL P h (fun x => Φ (γ x))
        ((exKer hp z θ V O).comap (restrictField O) (N25_2.measurable_restrictField hO.le)) := by
  have hrg := ae_rg1 hp hb hs
  obtain ⟨F, hF, hFe⟩ := aemeasurable_stop hrg hO.zero hO.exit.2.2
  have h1 : ∀ᵐ x ∂P, rayCode (F (γ x)) = rayCode (Ray.stop (around b.U z) V (γ x)) :=
    hFe.mono fun x hx => by rw [hx]
  exact ⟨fun g => rayCode (F g), measurable_rayCode.comp hF, h1,
    hrg.mono fun x hx => (hx.adm_stop hO.zero hO.exit.2.2).good,
    (code_given hp hb hl hs hO).congr Filter.EventuallyEq.rfl (h1.mono fun x hx => hx.symm)⟩

/-- **The same stopped rays of all members.** -/
theorem same_all {p : Seed} (hp : p.good) {b : Background} {W O : Window} {Ω S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {P : Measure Ω} {Λ : Measure S}
    (hW1 : Greenian W) (hW2 : W ≠ ⊤) (hW3 : IsConnected (points W)) {z z' : ℕ → ℂ} {θ : ℝ} {V : ℕ → Window}
    {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray} {h' : S → Fld W} {γ' : S → ℕ → Ray}
    (hf : RayFamily b p P z (fun _ => θ) h γ) (hh' : Measurable h') (hγ' : Measurable γ')
    (hf' : RayFamily (.proper W 0) p Λ z' (fun _ => θ) h' γ') {J : Set ℕ} (h0J : 0 ∈ J)
    (hz : ∀ j ∈ J, z' j = z j) (hO : ∀ j ∈ J, Ob b (z j) (V j) O)
    (hO' : ∀ j ∈ J, Ob (.proper W 0) (z j) (V j) O) {q : S → Prop} (hq : ∀ᵐ s ∂Λ, q s) :
    ∀ᵐ x ∂P, ∃ s, q s ∧ ∀ j ∈ J, Ray.stop (around W (z j)) (V j) (γ' s j) =
      Ray.stop (around b.U (z j)) (V j) (γ x j) := by
  classical
  have := hf.2.1
  have := hf'.2.1
  obtain ⟨g, hg, hge⟩ : ∃ g, Measurable g ∧ h =ᵐ[P] g :=
    ⟨_, hf.2.2.1.1.measurable_mk, hf.2.2.1.1.ae_eq_mk⟩
  have hf := family_congr' hf hge
  have hle := (hO 0 h0J).le
  have hle' : O ≤ W := (hO' 0 h0J).le
  have hs' : ∀ j ∈ J, RaySample (.proper W 0) p Λ (z j) θ h' fun s => γ' s j := fun j hj => by
    have := hf'.2.2.2.1 j
    rwa [hz j hj] at this
  have c₀ : RayPath := rayCode default
  have key : ∀ j, ∃ (Φ Φ' : Ray → RayPath) (κ : Kernel (Fld O) RayPath) (_ : IsMarkovKernel κ),
      Measurable Φ ∧ Measurable Φ' ∧
      GivenL P g (fun x => Φ (γ x j)) (κ.comap (restrictField O) (N25_2.measurable_restrictField hle)) ∧
      GivenL Λ h' (fun s => Φ' (γ' s j)) (κ.comap (restrictField O) (N25_2.measurable_restrictField hle')) ∧
      (j ∈ J → (∀ᵐ x ∂P, Φ (γ x j) = rayCode (Ray.stop (around b.U (z j)) (V j) (γ x j))) ∧
        (∀ᵐ s ∂Λ, Φ' (γ' s j) = rayCode (Ray.stop (around W (z j)) (V j) (γ' s j))) ∧
        (∀ᵐ x ∂P, Ray.stop (around b.U (z j)) (V j) (γ x j) ∈ Good) ∧
        ∀ᵐ s ∂Λ, Ray.stop (around W (z j)) (V j) (γ' s j) ∈ Good) := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨Φ, m1, a1, b1, c1⟩ := exists_reading hp hf.1 hf.2.2.1 (hf.2.2.2.1 j) (hO j hj)
      obtain ⟨Φ', m2, a2, b2, c2⟩ := exists_reading hp hf'.1 hf'.2.2.1 (hs' j hj) (hO' j hj)
      exact ⟨Φ, Φ', exKer hp (z j) θ (V j) O, inferInstance, m1, m2, c1, c2, fun _ => ⟨a1, a2, b1, b2⟩⟩
    · refine ⟨fun _ => c₀, fun _ => c₀, Kernel.const _ (Measure.dirac c₀), inferInstance, measurable_const,
        measurable_const, ⟨hg.aemeasurable, aemeasurable_const, fun f hf => ?_⟩,
        ⟨hh'.aemeasurable, aemeasurable_const, fun f hf => ?_⟩, fun h => absurd h hj⟩
      · refine lintegral_congr fun x => ?_
        rw [Kernel.comap_apply, Kernel.const_apply]
        exact (lintegral_dirac' _ (hf.comp measurable_prodMk_left)).symm
      · refine lintegral_congr fun x => ?_
        rw [Kernel.comap_apply, Kernel.const_apply]
        exact (lintegral_dirac' _ (hf.comp measurable_prodMk_left)).symm
  choose Φ Φ' κ hκ m1 m2 g1 g2 hr using key
  have h0 : P.map (fun x => (restrictField O (g x), Φ 0 (γ x 0))) ≪
      Λ.map fun s => (restrictField O (h' s), Φ' 0 (γ' s 0)) := by
    have mC : AEMeasurable (fun x => Φ 0 (γ x 0)) P := (g1 0).mG
    have h1 := N27_3K8.code_ac hp hf.1 hW1 hW2 hW3 hg hh' (hf.2.2.2.1 0) (hs' 0 h0J) (hO 0 h0J) (hO' 0 h0J)
      mC.measurable_mk ((m2 0).comp ((measurable_pi_apply 0).comp hγ'))
      (by filter_upwards [mC.ae_eq_mk, (hr 0 h0J).1] with x x1 x2; exact x1.symm.trans x2) (hr 0 h0J).2.1
    have h2 : (fun x => (restrictField O (g x), Φ 0 (γ x 0))) =ᵐ[P]
        fun x => (restrictField O (g x), mC.mk _ x) := mC.ae_eq_mk.mono fun x hx => Prod.ext rfl hx
    rw [Measure.map_congr h2]
    exact h1
  have hac := family_ac hf.2.2.2.2 hf'.2.2.2.2 (N25_2.measurable_restrictField hle)
    (N25_2.measurable_restrictField hle') m1 m2 (κ := fun i => κ (i + 1)) (fun i => g1 (i + 1))
    (fun i => g2 (i + 1)) h0
  have hF : AEMeasurable (fun x i => Φ i (γ x i)) P := aemeasurable_pi_iff.2 fun i => (g1 i).mG
  have hR : Measurable fun s i => Φ' i (γ' s i) := measurable_pi_iff.2 fun i =>
    (m2 i).comp ((measurable_pi_apply i).comp hγ')
  have h4 := N27_3K8.exists_same hF hR hac
    (q := fun s => q s ∧ ∀ j, j ∈ J → Φ' j (γ' s j) = rayCode (Ray.stop (around W (z j)) (V j) (γ' s j)) ∧
      Ray.stop (around W (z j)) (V j) (γ' s j) ∈ Good)
    (hq.and (ae_all_iff.2 fun j => by
      by_cases hj : j ∈ J
      · exact ((hr j hj).2.1.and (hr j hj).2.2.2).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => absurd h hj))
  have h5 : ∀ᵐ x ∂P, ∀ j, j ∈ J → Φ j (γ x j) = rayCode (Ray.stop (around b.U (z j)) (V j) (γ x j)) ∧
      Ray.stop (around b.U (z j)) (V j) (γ x j) ∈ Good := ae_all_iff.2 fun j => by
    by_cases hj : j ∈ J
    · exact ((hr j hj).1.and (hr j hj).2.2.1).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h hj
  filter_upwards [h4, h5] with x ⟨s, ⟨y1, y2⟩, y3⟩ x1
  refine ⟨s, y1, fun j hj => ?_⟩
  have h6 : Φ' j (γ' s j) = Φ j (γ x j) := congrFun y3 j
  rw [(y2 j hj).1, (x1 j hj).1] at h6
  rw [← rayDecode_rayCode (y2 j hj).2, h6, rayDecode_rayCode (x1 j hj).2]

end IGBlueprint.Lib.N27_1Q10
