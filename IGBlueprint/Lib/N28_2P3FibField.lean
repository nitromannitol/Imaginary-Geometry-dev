import IGBlueprint.Lib.N28_2P3FibTerm

/-!
# Node 28.2, piece P3, step 3: the field identity

`field_const`: the field which the interior test reads in the opening, read once more through an inlay `G`, is the field
on the sheet read in the chart `χ = phys K o ∘ G`, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N24_3Fin (F ext Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N25_6Fin (tm fx)

variable {V : Set ℂ} {o : Opening} {N N' : Nest} {G χ : ℂ → ℂ} {β α : ℂ → ℝ} {c : ℂ}
  {e : PlaneRay} {T τ : ℝ} {p : Seed} {l : Sheet} {O U : Window}

theorem mid_off_pole (hu : o.usable N) : points N.middle.inside ⊆ Hp o := fun z hz =>
  ⟨N25_6Fin.middle_le hu.2.1 hz, fun h1 => hu.2.2 (by
    rw [mem_singleton_iff] at h1; rw [← h1]
    exact subset_closure (N4_1.middle_subset_outer hu.2.1 hz))⟩

/-- The physical chart on the middle cap. -/
theorem phys_mid (hu : o.usable N) (hg : e.geometricTo T) (hτ : τ ≤ T) :
    DifferentiableOn ℂ (phys (e.trace τ) o) (points N.middle.inside) ∧
      InjOn (phys (e.trace τ) o) (points N.middle.inside) := by
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hu.1).z_pos
  have hK := hull_trace hg hτ
  refine ⟨?_, (phys_injOn hK hz).mono (mid_off_pole hu)⟩
  exact hK.F_diff.comp (N25_6Fin.opening_conf hu).1 fun z hz' => f_punc hz (mid_off_pole hu hz')

/-- **The term of the interior test is continuous.** -/
theorem term_cont (hu : o.usable N) (hg : e.geometricTo T) (hτ : τ ≤ T) :
    ContinuousOn (tm p e τ o N) (points N.middle.inside) := by
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hu.1).z_pos
  have hMO : points N.middle.inside ⊆ closure (points N.outer.inside) := fun z hz' =>
    subset_closure (N4_1.middle_subset_outer hu.2.1 hz')
  have hfc := (N25_6Fin.opening_conf hu).1.continuousOn
  have h1 : ContinuousOn (fun z => Real.log ‖o.f z‖) (points N.middle.inside) :=
    hfc.norm.log fun z hz' => norm_ne_zero_iff.2 (N24_3Fin.mem_punc.1 (f_punc hz (mid_off_pole hu hz'))).2
  have hch : ContinuousOn (fun z => e.chartTerm p τ (fx e τ o z)) (points N.middle.inside) := by
    refine (N21_2Fin.continuousOn_chartTerm (N24_3Fin.ray_spec hg hτ) p).comp
      ((phys_mid hu hg hτ).1.continuousOn.congr fun z _ => inv_eq hg hτ _) fun z hz' => ?_
    rw [(N24_3Fin.ray_trace hg hτ).2.1]
    show localCoord (e.inv τ) (o.f z) ∈ _
    rw [inv_eq hg hτ]
    exact phys_ext (hull_trace hg hτ) hz (mid_off_pole hu hz')
  exact (((continuousOn_const.mul ((branch_f hu).1.mono hMO)).add (continuousOn_const.mul h1)).sub
    (continuousOn_const.mul ((branch_df hu).1.mono hMO))).sub hch

/-- A constant in the additive term is a constant of the field. -/
theorem pullAdd_const {W : Window} {f : ℂ → ℂ} {g : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points W))
    (hi : InjOn f (points W)) (hm : MapsTo f (points W) (points U)) (hg : ContinuousOn g (points W)) (κ : ℝ)
    (h : Fld U) : pullAdd W f (fun z => g z + κ) h = shift (pullAdd W f g h) κ := by
  have h1 := PlaneTurn.pullAdd_shift hd hi hm hg 0 (-κ) (g' := fun z => g z + κ) (fun z _ => by simp) h
  rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at h1
  exact h1

/-- **The field identity.** -/
theorem field_const (hg : e.geometricTo T) (hτ : τ ≤ T) (hp : p.good) (ho : o.a = e.lifted p.ρ τ)
    (hu : o.usable N') (hN : N.valid) (hV : V ⊆ Hp o) (hG : Inlay N V c G β)
    (hmid : MapsTo G (points N.middle.inside) (points N'.middle.inside))
    (hχ : EqOn (fun z => phys (e.trace τ) o (G z)) χ H) (hα : Lift H χ α) (hl : l.over O) (hl0 : l.z = 0)
    (hO : MapsTo χ H (points O)) (hOU : O ≤ U)
    (hU : MapsTo (phys (e.trace τ) o) (points N'.middle.inside) (points U)) (h : Fld U) :
    ∃ κ : ℝ, coordField N.middle.inside G β (chi p.q)
      (pullAdd N'.middle.inside (phys (e.trace τ) o) (tm p e τ o N') h) =
        shift (coordField N.middle.inside χ α (chi p.q) (l.field O p h)) κ := by
  obtain ⟨κ, hκ⟩ := term_const hg hτ hp ho hu hN hV hG hmid hχ hα hl hl0 hO
  refine ⟨κ, ?_⟩
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨hd, hi⟩ := phys_mid hu hg hτ
  have hβ : ContinuousOn (fun z => -chi p.q * β z) (points N.middle.inside) :=
    continuousOn_const.mul (hG.lift.1.mono hM)
  have h1 := N4_6FieldCompose.pullAdd_comp (U := U) (V := N'.middle.inside) (W := N.middle.inside)
    (f := phys (e.trace τ) o) (g := G) (a := tm p e τ o N') (b := fun z => -chi p.q * β z) hd hi hU
    (term_cont hu hg hτ) (hG.holo.mono hM) (hG.bij.injOn.mono hM) hmid hβ h
  have hχe : EqOn (phys (e.trace τ) o ∘ G) χ (points N.middle.inside) := fun z hz => hχ (hM hz)
  have hχd : DifferentiableOn ℂ χ (points N.middle.inside) :=
    (hd.comp (hG.holo.mono hM) hmid).congr fun z hz => (hχe hz).symm
  have hχi : InjOn χ (points N.middle.inside) := (hi.comp (hG.bij.injOn.mono hM) hmid).congr hχe
  have hχm : MapsTo χ (points N.middle.inside) (points O) := fun z hz => hO (hM hz)
  have hic : ContinuousOn (l.insertion p) (points O) := N28_2Fin.continuousOn_insertion hl p
  have hαc : ContinuousOn (fun z => -chi p.q * α z) (points N.middle.inside) :=
    continuousOn_const.mul (hα.1.mono hM)
  have h2 := N4_6FieldCompose.pullAdd_comp (U := U) (V := O) (W := N.middle.inside)
    (f := fun z => z) (g := χ) (a := l.insertion p) (b := fun z => -chi p.q * α z) differentiableOn_id (injOn_id _)
    (fun z hz => hOU hz) hic hχd hχi hχm hαc h
  have h3 : l.field O p h = pullAdd O (fun z => z) (l.insertion p) h := N27_5Fin.add_regular hOU hic h
  show pullAdd N.middle.inside G (fun z => -chi p.q * β z) _ =
    shift (pullAdd N.middle.inside χ (fun z => -chi p.q * α z) _) κ
  rw [h1, h3, h2]
  refine (N4_6FieldRead.pullAdd_congr_on h hχe hκ).trans ?_
  exact pullAdd_const (f := χ) (g := fun z => l.insertion p (χ z) + -chi p.q * α z) hχd hχi
    (fun z hz => hOU (hχm hz)) ((hic.comp hχd.continuousOn hχm).add hαc) κ h

end IGBlueprint.Lib.N28_2P3
