import IGBlueprint.Lib.N27_5FinTipA
import IGBlueprint.Lib.N27_5FinOwn
import IGBlueprint.Lib.N27_3FinReader

/-!
# Node 27.5: the law at the tip of a stopped ray, in the coordinate of a chart

`TipX`: a tip chart of a stopped ray with a usable opening and a scale. `Matched`: the stopped tail and
the field of the ray are the ones of a chordal experiment without forces, read through the chart.
`TipX.to_ray`, `TipX.to_chord`: almost sure properties pass from the chordal experiment to a fibre of the
ray given its past, and back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

theorem bare_clear (c : ℝ) : N27_1Fin.Clear Word.bare c := ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem bare_ready : Word.bare.ready := N27_1Fin.Clear.ready N1_3.ordered_bare one_pos (bare_clear 1)

/-- A tip chart of the ray `e` stopped at `τ`, with a usable opening, at the scale `a`, `D`. -/
structure TipX (e : PlaneRay) (τ : ℝ) (p : Seed) (V : Window) (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ)
    (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (a D : ℝ) : Prop where
  C : Tip (e.trace τ) o G k₀ δ
  L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃
  ha : 0 < a
  hD : 0 < D
  hδ : D < δ
  w : o.a = e.lifted p.ρ τ
  val : o.valid
  unf : o.unforced
  out : o.z ∉ closure (points (inest G k₀ a D).outer.inside)
  clr : ∃ c > 0, N27_1Fin.Clear o.word c ∧ ∀ z ∈ ball (0 : ℂ) D, ‖k₀ z‖ < c
  maps : MapsTo (phys (e.trace τ) o) (closure (points (inest G k₀ a D).outer.inside)) (points V)

/-- The tail and the field of the ray are read from a chordal experiment. -/
def Matched {U : Window} (e : PlaneRay) (τ : ℝ) (p : Seed) (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ)
    (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (a D : ℝ) (x : ExitPair U) (w : Curve × HField) : Prop :=
  o.toEdge (inest G k₀ a D) (x.1.inward τ) = (lch Word.bare G k₀ δ ℓ₃).segment (inest G k₀ a D) w.1 ∧
    restrictField (mid a D) w.2 =
      pullAdd (mid a D) (fun u => phys (e.trace τ) o (G u)) (tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃) x.2

variable {e : PlaneRay} {τ : ℝ} {p : Seed} {U V : Window} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {a D : ℝ}

namespace TipX

variable (X : TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D)
include X

theorem nst : Nst G k₀ δ G k₀ δ a D := nst_self X.C.chart X.ha X.hD X.hδ

theorem usable : o.usable (inest G k₀ a D) := ⟨X.val, X.nst.valid, X.out⟩

theorem launch : (lch Word.bare G k₀ δ ℓ₃).valid (inest G k₀ a D) :=
  X.nst.launch_valid X.L.d3 X.L.e3 bare_ready

theorem mapsV (hVU : V ≤ U) : MapsTo (fun u => phys (e.trace τ) o (G u)) (points (mid a D)) (points U) :=
  fun _ hu => hVU (X.maps (subset_closure (X.nst.mid_sub (mid_sub_hat X.C.chart X.ha X.hD X.hδ hu))))

theorem equiv (hq : 0 < p.q) : Equivalent (o.model.experiment (inest G k₀ a D) p.q)
    ((lch Word.bare G k₀ δ ℓ₃).experiment (inest G k₀ a D) p.q) := by
  obtain ⟨c, hc0, hcl, hc⟩ := X.clr
  exact ((N4_1Final.n4_1 p.q hq).1 _ _ _ X.nst.valid (N5_2L.launch_valid_id X.nst.valid (word_ready X.val hc0 hcl))
    X.launch (X.nst.launch_matches X.L.d3 X.L.e3 X.L.n3 (bare_clear D) hcl hc p.q)).1

variable {κ : Measure (ExitPair U)} [IsProbabilityMeasure κ] {σ T : ℝ}

theorem from_meas (hq : 0 < p.q) (ht : o.tested (inest G k₀ a D) p.q (κ.map (o.fromExit (inest G k₀ a D) p τ))) :
    AEMeasurable (o.fromExit (U := U) (inest G k₀ a D) p τ) κ := by
  obtain ⟨c, hc0, hcl, hc⟩ := X.clr
  by_contra hn
  have h1 := ht.1.2
  simp only [Measure.map_of_not_aemeasurable_of_ne_zero hn (IsProbabilityMeasure.ne_zero κ)] at h1
  exact N27_1Fin.experiment_no_atom hq X.nst.valid (word_ready X.val hc0 hcl) _ h1

/-- The two readings coincide. -/
theorem matched_of (hVU : V ≤ U) (hp : p.good) (hg : e.geometricTo T) (hτ : τ ≤ T) {x : ExitPair U}
    (hx : x.1.absolute τ = e.absolute τ) {w : Curve × HField}
    (h : o.fromExit (inest G k₀ a D) p τ x = ((lch Word.bare G k₀ δ ℓ₃).segment (inest G k₀ a D) w.1,
      (lch Word.bare G k₀ δ ℓ₃).localField (inest G k₀ a D) p.q w.2)) :
    Matched e τ p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w := by
  refine ⟨congrArg Prod.fst h, Tip.read_id X.C X.L X.ha X.hD X.hδ hg hτ rfl hp X.w Word.bare (X.mapsV hVU) ?_⟩
  have h1 := congrArg Prod.snd h
  rw [Seat.read_eq hx hg hτ] at h1
  refine Eq.trans ?_ h1
  have h3 : (localCoord (e.inv τ) ∘ o.f) = phys (e.trace τ) o := funext fun z => N27_3Fin.inv_eq hg hτ _
  show pullAdd _ (localCoord (e.inv τ) ∘ o.f) (N25_6Fin.tm p e τ o (inest G k₀ a D)) x.2 = _
  rw [h3]

variable (hVU : V ≤ U) (hp : p.good) (hg : e.geometricTo T) (hτ : τ ≤ T)
  (hrec : ∀ᵐ x' ∂κ, x'.1.absolute τ = e.absolute τ ∧ Adm p V x'.1)
  (ht : o.tested (inest G k₀ a D) p.q (κ.map (o.fromExit (inest G k₀ a D) p τ)))
include hVU hp hg hτ hrec ht

/-- **From the chordal experiment to the fibre of the ray.** -/
theorem to_ray {Q : Curve × HField → Prop} (hQ : ∀ᵐ w ∂paired p.q Word.bare, Q w) :
    ∀ᵐ x ∂κ, ∃ w, Q w ∧ Matched e τ p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w := by
  have hm := N4_1.experiment_aemeasurable X.nst.valid X.launch hp.1
  have hpr : IsProbabilityMeasure (paired p.q Word.bare) := N4_1.isProbabilityMeasure_paired hp.1 bare_ready.1
  have hpr' : IsFiniteMeasure (paired p.q (lch Word.bare G k₀ δ ℓ₃).word) := by
    show IsFiniteMeasure (paired p.q Word.bare); infer_instance
  have h1 : ∀ᵐ u ∂(lch Word.bare G k₀ δ ℓ₃).experiment (inest G k₀ a D) p.q, ∃ w, Q w ∧
      u = ((lch Word.bare G k₀ δ ℓ₃).segment (inest G k₀ a D) w.1,
        (lch Word.bare G k₀ δ ℓ₃).localField (inest G k₀ a D) p.q w.2) :=
    ae_map_ae hm (hQ.mono fun w hw => ⟨w, hw, rfl⟩)
  have h2 := ht.1.1.ae_le ((X.equiv hp.1).1.ae_le h1)
  filter_upwards [ae_of_ae_map (X.from_meas hp.1 ht) h2, hrec] with x ⟨w, hw, he⟩ hx
  exact ⟨w, hw, X.matched_of hVU hp hg hτ hx.1 he⟩

/-- **From the fibre of the ray to the chordal experiment.** -/
theorem to_chord {P : ExitPair U → Prop} (hP : ∀ᵐ x ∂κ, P x) :
    ∀ᵐ w ∂paired p.q Word.bare, ∃ x, P x ∧ (x.1.absolute τ = e.absolute τ ∧ Adm p V x.1) ∧
      Matched e τ p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D x w := by
  have hstd : StdAe κ := N22_1Fin.stdAe_pair (hrec.mono fun x hx => hx.2.good)
  have h1 : ∀ᵐ u ∂κ.map (o.fromExit (inest G k₀ a D) p τ), ∃ x, (P x ∧ x.1.absolute τ = e.absolute τ ∧
      Adm p V x.1) ∧ u = o.fromExit (inest G k₀ a D) p τ x :=
    ae_map_std hstd (X.from_meas hp.1 ht) (by filter_upwards [hP, hrec] with x h1 h2 using ⟨x, ⟨h1, h2⟩, rfl⟩)
  have h2 := (X.equiv hp.1).2.ae_le (ht.1.2.ae_le h1)
  filter_upwards [ae_of_ae_map (N4_1.experiment_aemeasurable X.nst.valid X.launch hp.1) h2] with w ⟨x, hx, he⟩
  exact ⟨x, hx.1, hx.2, X.matched_of hVU hp hg hτ hx.2.1 he.symm⟩

end TipX

end IGBlueprint.Lib.N27_5Fin
