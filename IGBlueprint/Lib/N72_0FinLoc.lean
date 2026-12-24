import IGBlueprint.Lib.N27_1Q10All
import IGBlueprint.Lib.N27_3K8Same
import IGBlueprint.Lib.N72_0FinSrc
import IGBlueprint.Lib.AeFactor

/-!
# Node 72.0: the ray from the source as a function of the field near the source

`exists_loc`: for a flow line seed there is one measurable function which reads, from the field in a small window about the seed, the ray stopped
at the exit of a smaller window. It is the same function for all backgrounds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3K8 (Ob h21 h22)
open IGBlueprint.Lib.N21_2Fin (GivenL)

/-- A value which is a function of all of `h` and whose law given `h` depends on `R h` only is a function of `R h`. -/
theorem code_factor {Ω X Y C : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → X}
    (hh : Measurable h) {g : X → C} (hg : Measurable g) {R : X → Y} (hR : Measurable R) {κ : Kernel Y C} [IsMarkovKernel κ]
    (hG : GivenL P h (fun x => g (h x)) (κ.comap R hR)) : ∃ c : Y → C, Measurable c ∧ ∀ᵐ x ∂P, g (h x) = c (R (h x)) := by
  have hgm : Measurable fun x => g (h x) := hg.comp hh
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd hh.aemeasurable hgm.aemeasurable hG.map_eq
  have h2 : condDistrib (fun x => g (h x)) h P =ᵐ[P.map h] Kernel.deterministic g hg :=
    condDistrib_ae_eq_of_measure_eq_compProd hh.aemeasurable hgm.aemeasurable (by
      rw [Measure.compProd_deterministic, Measure.map_map (measurable_id'.prodMk hg) hh]; rfl)
  have h3 : ∀ᵐ x ∂P, κ (R (h x)) = Measure.dirac (g (h x)) := by
    filter_upwards [ae_of_ae_map hh.aemeasurable h1, ae_of_ae_map hh.aemeasurable h2] with x a1 a2
    rw [a2, Kernel.deterministic_apply, Kernel.comap_apply] at a1
    exact a1.symm
  classical
  let ψ : Y → C := fun y => Classical.epsilon fun s => κ y = Measure.dirac s
  obtain ⟨c, hc, -, h4⟩ := IGBlueprint.Lib.AeFactor.ae_factor (P := P) (hR.comp hh) hgm (ψ := ψ) (by
    filter_upwards [h3] with x hx
    have h5 : κ (R (h x)) = Measure.dirac (ψ (R (h x))) := Classical.epsilon_spec (p := fun s => κ (R (h x)) = Measure.dirac s) ⟨_, hx⟩
    rw [hx] at h5
    exact dirac_eq_dirac_iff.1 h5)
  exact ⟨c, hc, h4⟩

theorem sample_congr {p : Seed} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {z : ℂ} {θ : ℝ} {h h' : Ω → Fld b.U}
    {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) (hF : h =ᵐ[P] h') : RaySample b p P z θ h' γ := by
  obtain ⟨hz, hγ, hs⟩ := hs
  refine ⟨hz, hγ, ?_⟩
  by_cases hU : b.U = ⊤
  · obtain ⟨e, he, hal⟩ := (ite_eq_left hU ▸ hs : ∃ e : Ω → PlaneRay, _)
    refine (ite_eq_left hU).symm ▸ (?_ : ∃ e : Ω → PlaneRay, _)
    refine ⟨e, ⟨he.1.congr (hF.mono fun x hx => ?_), ?_⟩, ?_⟩
    · show (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h x))) = _
      rw [hx]
    · rw [← he.2]
      refine Measure.map_congr (hF.mono fun x hx => ?_)
      show (e x, reduceField p.r (moveField ⊤ z (θ * p.σ) (h' x))) = _
      rw [← hx]
    · filter_upwards [hal, hF] with x h7 hx
      rw [← hx]; exact h7
  · have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
    refine (ite_eq_right hU).symm ▸ (?_ : HasLawOn P _ _)
    refine ⟨hs'.1.congr (hF.mono fun x hx => ?_), ?_⟩
    · show (γ x, moveField (around b.U z) z (θ * p.σ) (h x)) = _
      rw [hx]
    · rw [← hs'.2]
      refine Measure.map_congr (hF.mono fun x hx => ?_)
      show (γ x, moveField (around b.U z) z (θ * p.σ) (h' x)) = _
      rw [← hx]

/-- **The local code of the ray.** -/
theorem exists_loc {p : Seed} (hp : p.good) (hq : flowing p.q) (θ : ℝ) {V O : Window} (hO : Ob (.proper dWin 0) 0 V O) :
    ∃ c : Fld O → RayPath, Measurable c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background},
      b.fits p → ∀ {h : Ω → Fld b.U} {γ : Ω → Ray}, HasLawOn P h b.law → RaySample b p P 0 θ h γ → Ob b 0 V O →
        ∀ᵐ x ∂P, rayCode (Ray.stop (around b.U 0) V (γ x)) = c (restrictField O (h x)) := by
  obtain ⟨hG, hc, h0, ht, hm⟩ := N26_4Fin.disk_data
  have hb' : (Background.proper dWin 0).fits p := ⟨Or.inl ⟨hG, ht, hm, rfl⟩, hc, fun h => absurd h ht⟩
  obtain ⟨F, hF, hs'⟩ := N72_0FinSrc.ray_known_of hp (N72_0FinSrc.plane_version (b := p.b) hq hp.2) hG ht hc hm h0
    (N72_0FinSrc.cps_disk (z := 0) (by rw [N25_6Fin.points_around ht, N40_2Rep.points_dWin])) θ
  have hΛ : IsProbabilityMeasure (gffLaw dWin 0) := N25_2.isProbabilityMeasure_gffLaw hG.2 (N24_3Fin.harm_loc hm)
  have hsb : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have hsO : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have : Nonempty RayPath := ⟨rayCode default⟩
  obtain ⟨Φ, hΦ, a1, -, a3⟩ := N27_1Q10.exists_reading hp hb' (P := gffLaw dWin 0) (h := id) ⟨aemeasurable_id, Measure.map_id.trans (ite_eq_right ht).symm⟩ hs' hO
  obtain ⟨c, hcm, a4⟩ := code_factor measurable_id (hΦ.comp hF) (N25_2.measurable_restrictField hO.le) a3
  refine ⟨c, hcm, fun {Ω} _ {P} _ {b} hb {h γ} hl hs hOb => ?_⟩
  obtain ⟨h₁, hh₁, he⟩ : ∃ h₁, Measurable h₁ ∧ h =ᵐ[P] h₁ := ⟨_, hl.1.measurable_mk, hl.1.ae_eq_mk⟩
  obtain ⟨Ψ, hΨ, b1, -, -⟩ := N27_1Q10.exists_reading hp hb hl hs hOb
  have hγ := hs.2.1
  have b2 : ∀ᵐ x ∂P, Ψ (hγ.mk γ x) = rayCode (Ray.stop (around b.U 0) V (γ x)) := by
    filter_upwards [b1, hγ.ae_eq_mk] with x x1 x2
    rw [← x2]; exact x1
  have hac := N27_3K8.code_ac hp hb hG ht hc hh₁ measurable_id (sample_congr hs he) hs' hOb hO (hΨ.comp hγ.measurable_mk) (hΦ.comp hF) b2 a1
  have hS : MeasurableSet {q : Fld O × RayPath | q.2 = c q.1} := measurableSet_eq_fun measurable_snd (hcm.comp measurable_fst)
  have b3 : ∀ᵐ q ∂(gffLaw dWin 0).map (fun x => (restrictField O (id x), (Φ ∘ F) x)), q.2 = c q.1 :=
    (ae_map_iff (((N25_2.measurable_restrictField hO.le).comp measurable_id).prodMk (hΦ.comp hF)).aemeasurable hS).2 a4
  have b4 := ae_of_ae_map (((N25_2.measurable_restrictField hOb.le).comp hh₁).prodMk (hΨ.comp hγ.measurable_mk)).aemeasurable (hac.ae_le b3)
  filter_upwards [b4, b2, he] with x x1 x2 x3
  rw [← x2, x3]; exact x1

end IGBlueprint.Lib.N72_0Fin.Loc
