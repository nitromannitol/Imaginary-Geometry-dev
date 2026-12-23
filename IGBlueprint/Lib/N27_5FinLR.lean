import IGBlueprint.Lib.N27_5FinLRConf
import Mathlib.Probability.Kernel.Representation

/-!
# Node 27.5: local readings of the ordinary exit paths exist

`hasLocalRead`: one jointly measurable map samples, from an independent label, the exit path of an ordinary
ray given the field around the window. The map `read hp z B O h u` represents the conditional law `kz` of
`N27_5FinLRRead`; it only looks at the field modulo the period.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5FinLR

open IGBlueprint IGBlueprint.Lib.N27_5Fin
open N21_2Fin (GivenL)

variable {p : Seed} {k : ℝ}

theorem exists_rep (hp : p.good) (z : ℂ) (B O : Window) :
    ∃ F : ModField (around O z) p.r → unitInterval → Curve, Measurable (Function.uncurry F) ∧
      ∀ y, (volume : Measure unitInterval).map (F y) =
        ((ker hp (around B z) (around O z)).map fun c => c.map (translate z)) y := by
  have : IsMarkovKernel ((ker hp (around B z) (around O z)).map fun c => c.map (translate z)) :=
    Kernel.IsMarkovKernel.map _ (measurable_map_translate z)
  exact Kernel.exists_measurable_map_eq_unitInterval _

/-- The local reading. -/
def read (hp : p.good) (z : ℂ) (B O : Window) (h : Fld O) (u : unitInterval) : Curve :=
  Classical.choose (exists_rep hp z B O) (rdAt p.r z O h) u

theorem measurable_read (hp : p.good) (z : ℂ) (B O : Window) : Measurable (Function.uncurry (read hp z B O)) :=
  (Classical.choose_spec (exists_rep hp z B O)).1.comp
    (((measurable_rdAt p.r z O).comp measurable_fst).prodMk measurable_snd)

theorem map_read (hp : p.good) (z : ℂ) (B O : Window) (h : Fld O) :
    (volume : Measure unitInterval).map (read hp z B O h) = kz hp z B O h := by
  rw [kz_apply]
  exact ((Classical.choose_spec (exists_rep hp z B O)).2 _).trans
    (Kernel.map_apply _ (measurable_map_translate z) _)

theorem read_period (hp : p.good) (z : ℂ) (B O : Window) (h : Fld O) (n : ℤ) (u : unitInterval) :
    read hp z B O (h + cst O (n * p.r)) u = read hp z B O h u := by
  unfold read
  rw [rdAt_period]

/-- A reading at a restricted and shifted field. -/
theorem measurable_arg_read {U O : Window} {T : Fld O → unitInterval → Curve}
    (hT : Measurable (Function.uncurry T)) (hO : O ≤ U) (c : ℝ) :
    Measurable (Function.uncurry fun (h : Fld U) u => T (restrictField O h + cst O c) u) := by
  have h1 : Measurable fun y : Fld U × unitInterval => (restrictField O y.1 + cst O c, y.2) :=
    ((measurable_arg hO c).comp measurable_fst).prodMk measurable_snd
  exact hT.comp h1

/-- **Local readings of the ordinary exit paths.** -/
theorem localRead (hk : flowing k) :
    LocalRead k (volume : Measure unitInterval) (read (N26_1Fin.flow_good k hk)) where
  prob := inferInstance
  meas := measurable_read _
  per z B O h n u := by
    rw [← N26_1Fin.flow_r k hk]
    exact read_period _ z B O h n u
  one := by
    intro Ω _ Λ U z θ g δ hU hf B O hB hO
    have : IsProbabilityMeasure Λ := hf.2.2.1
    have h1 := ray_given hk hU hf 0 hB hO
    have hOU : O ≤ U := subset_closure.trans hO.2
    exact ⟨h1.mF.prodMk h1.mG, graph_law h1 (measurable_arg_read (measurable_read _ (z 0) B O) hOU (θ 0 * chi k))
      fun h => map_read _ _ _ _ _⟩
  fam := by
    intro Ω _ Λ U z θ g δ hU hf B O hBO
    have : IsProbabilityMeasure Λ := hf.2.2.1
    have hOU : ∀ i, O i ≤ U := fun i => subset_closure.trans (hBO i).2.2
    choose Φ hΦ h1 _ using fun i => exists_pth hk hU hf (i + 1) (hBO i).1 (hBO i).2
    obtain ⟨K, hK, h2, hKe⟩ : ∃ K : ℕ → Kernel (Fld U) Curve, (∀ i, IsMarkovKernel (K i)) ∧
        (∀ i, GivenL Λ g (fun x => Φ i (δ x (i + 1))) (K i)) ∧
        ∀ i h, K i h = kz (N26_1Fin.flow_good k hk) (z (i + 1)) (B i) (O i)
          (restrictField (O i) h + cst (O i) (θ (i + 1) * chi k)) :=
      ⟨fun i => (kz (N26_1Fin.flow_good k hk) (z (i + 1)) (B i) (O i)).comap
          (fun h => restrictField (O i) h + cst (O i) (θ (i + 1) * chi k)) (measurable_arg (hOU i) _),
        fun i => Kernel.IsMarkovKernel.comap _ (measurable_arg (hOU i) _),
        fun i => (ray_given hk hU hf (i + 1) (hBO i).1 (hBO i).2).congr (ae_of_all _ fun _ => rfl) (h1 i),
        fun i h => rfl⟩
    have he : (fun x => ((g x, δ x 0), fun i => Φ i (δ x (i + 1)))) =ᵐ[Λ]
        fun x => ((g x, δ x 0), fun i => pth U (z (i + 1)) (B i) (δ x (i + 1))) := by
      filter_upwards [ae_all_iff.2 h1] with x hx
      exact Prod.ext rfl (funext fun i => (hx i).symm)
    have hm : AEMeasurable (fun x => ((g x, δ x 0), fun i => Φ i (δ x (i + 1)))) Λ :=
      ((h2 0).mF.prodMk (hf.2.2.2.2.1 0).2.1).prodMk (aemeasurable_pi_iff.2 fun i => (h2 i).mG)
    refine ⟨hm.congr he, (Measure.map_congr he).symm.trans ?_⟩
    have hI : @IndependentOver Ω _ (Fld U) _ ℕ Ray _ Λ g δ := hf.2.2.2.2.2
    exact family_law hI hΦ h2
      (f := fun i h u => read (N26_1Fin.flow_good k hk) (z (i + 1)) (B i) (O i)
        (restrictField (O i) h + cst (O i) (θ (i + 1) * chi k)) u)
      (fun i => measurable_arg_read (measurable_read _ (z (i + 1)) (B i) (O i)) (hOU i) _)
      fun i h => (map_read _ _ _ _ _).trans (hKe i h).symm
  conf := by
    intro D f α hsc hb hb' hfd hfi hα z B O hBO hOD
    filter_upwards [kz_conf hk hsc hb hb' hfd hfi hα hBO hOD] with u hu
    rw [map_read, map_read]
    exact hu

/-- **Local readings exist.** -/
theorem hasLocalRead {k : ℝ} (hk : flowing k) : N27_5Fin.HasLocalRead k := ⟨_, _, localRead hk⟩

end IGBlueprint.Lib.N27_5FinLR
