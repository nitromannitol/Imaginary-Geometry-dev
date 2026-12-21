import IGBlueprint.Lib.N4_1SlabLocalize
import IGBlueprint.Lib.N4_1CompactControl
import IGBlueprint.Lib.N4_1JointHolomorphic

/-! A single continuous adapted control bounds the actual compact
slab observations, including all real spatial points of a fixed
collar. The two spatial suprema are measurable by countable reads. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}
    {R : Ω → ℝ → ℝ} {β : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem exists_control_process (ha : Observed 𝓕 p R)
    (hβ : Adapted 𝓕 β) (hβc : ∀ ω, Continuous (β · ω))
    (hRc : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ)))
    (q : ℝ) (b : ι → ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hl : ∀ ω, (p ω).left = l) (hr : ∀ ω, (p ω).right = r)
    (hvel : ∀ x ∈ Icc l r, Adapted 𝓕 fun t ω =>
      (chartVelocity ((p ω).f (cut (σ ω) t)) ((p ω).w (cut (σ ω) t)) x).re / Real.sqrt q)
    (hthird : ∀ x ∈ Icc l r, Adapted 𝓕 fun t ω =>
      q*(deriv (deriv (deriv ((p ω).f (cut (σ ω) t)))) (x : ℂ)).re/2) :
    ∃ X : ℝ≥0 → Ω → ℝ, Adapted 𝓕 X ∧ (∀ ω, Continuous (X · ω)) ∧
      (∀ t ω, X t ω = X (min t (σ ω)) ω) ∧
      (∀ ω t, t ≤ σ ω → (p ω).ControlAt q b (R ω) (β · ω) t (X t ω)) ∧
      ∀ ω, X 0 ω = 1 + |(p ω).w 0/Real.sqrt q| + |β 0 ω| +
        sSup (range fun x : Icc l r => |(chartVelocity ((p ω).f 0) ((p ω).w 0) (x : ℝ)).re / Real.sqrt q|) +
        sSup (range fun x : Icc l r => |q*(deriv (deriv (deriv ((p ω).f 0))) (x : ℝ)).re/2|) +
        (p ω).a 0^2 + ((p ω).a 0^2)⁻¹ + |(p ω).curvature q 0| + |(p ω).innovation q b 0| +
        |(p ω).s 0| + |R ω 0| + |(p ω).correction q b (R ω) 0| := by
  let Z := Icc l r
  letI : CompactSpace Z := isCompact_iff_compactSpace.1 isCompact_Icc
  letI : Nonempty Z := ⟨⟨l,le_rfl,hlr⟩⟩
  have hmem (ω : Ω) (x : Z) : (x : ℝ) ∈ Icc (p ω).left (p ω).right := by rw [hl,hr]; exact x.2
  let V := fun (t : ℝ≥0) (x : Z) ω =>
    |(chartVelocity ((p ω).f (cut (σ ω) t)) ((p ω).w (cut (σ ω) t)) (x : ℝ)).re / Real.sqrt q|
  let D := fun (t : ℝ≥0) (x : Z) ω =>
    |q*(deriv (deriv (deriv ((p ω).f (cut (σ ω) t)))) (x : ℝ)).re/2|
  have hVl (ω : Ω) : Continuous (fun u : ℝ≥0 × Z => V u.1 u.2 ω) := by
    have hc : Continuous (fun u : ℝ≥0 × Z => (cut (σ ω) u.1,((u.2 : ℝ) : ℂ))) :=
      ((cut_cont (σ ω)).comp continuous_fst).prodMk (continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))
    have hm : ∀ u : ℝ≥0 × Z, (cut (σ ω) u.1,((u.2 : ℝ) : ℂ)) ∈ Icc 0 (σ ω : ℝ) ×ˢ (p ω).O :=
      fun u => ⟨cut_mem _ _,(p ω).interior _ (hmem ω u.2)⟩
    exact ((continuous_re.comp ((p ω).velocity.comp_continuous hc hm)).div_const _).abs
  have hDl (ω : Ω) : Continuous (fun u : ℝ≥0 × Z => D u.1 u.2 ω) := by
    have hd := continuousOn_deriv_family (isCompact_Icc : IsCompact (Icc 0 (σ ω : ℝ))) (p ω).opened
      (f := fun t => deriv (deriv ((p ω).f t)))
      (fun t ht => (((p ω).hol t ht).deriv (p ω).opened).deriv (p ω).opened) (p ω).second
    have hc : Continuous (fun u : ℝ≥0 × Z => (cut (σ ω) u.1,((u.2 : ℝ) : ℂ))) :=
      ((cut_cont (σ ω)).comp continuous_fst).prodMk (continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))
    have hm : ∀ u : ℝ≥0 × Z, (cut (σ ω) u.1,((u.2 : ℝ) : ℂ)) ∈ Icc 0 (σ ω : ℝ) ×ˢ (p ω).O :=
      fun u => ⟨cut_mem _ _,(p ω).interior _ (hmem ω u.2)⟩
    exact ((continuous_const.mul (continuous_re.comp (hd.comp_continuous hc hm))).div_const _).abs
  let Vmax := fun t ω => sSup (range fun x : Z => V t x ω)
  let Dmax := fun t ω => sSup (range fun x : Z => D t x ω)
  have hVadapt (x : Z) : Adapted 𝓕 (fun t ω => V t x ω) := by
    intro t
    letI : MeasurableSpace Ω := 𝓕 t
    exact ((hvel x x.2) t).abs
  have hDadapt (x : Z) : Adapted 𝓕 (fun t ω => D t x ω) := by
    intro t
    letI : MeasurableSpace Ω := 𝓕 t
    exact ((hthird x x.2) t).abs
  obtain ⟨hVm,hVc,hVb⟩ := adapted_compact_sup (F := V) hVadapt hVl
  obtain ⟨hDm,hDc,hDb⟩ := adapted_compact_sup (F := D) hDadapt hDl
  let A := fun t ω => (p ω).a (cut (σ ω) t)
  let C := fun t ω => (p ω).curvature q (cut (σ ω) t)
  let I := fun t ω => (p ω).innovation q b t
  let S := fun t ω => (p ω).s (cut (σ ω) t)
  let X := fun t ω => 1 + |(p ω).w (cut (σ ω) t)/Real.sqrt q| + |β (min t (σ ω)) ω| +
    Vmax t ω + Dmax t ω + A t ω^2 + (A t ω^2)⁻¹ + |C t ω| + |I t ω| + |S t ω| +
    |R ω (cut (σ ω) t)| + |(p ω).correction q b (R ω) (cut (σ ω) t)|
  have hβ' : StronglyAdapted 𝓕 (fun t ω => β (min t (σ ω)) ω) := by
    have hp := hβ.stronglyAdapted.isStronglyProgressive_of_continuous hβc
    have h := hp.stronglyAdapted_stoppedProcess ha.stop
    intro t
    convert h t using 1
    funext ω
    rw [stoppedProcess,← WithTop.coe_min]
    rfl
  refine ⟨X,?_,?_,?_,?_,?_⟩
  · intro t
    letI : MeasurableSpace Ω := 𝓕 t
    have hA := (ha.slope t).measurable
    have hC := (ha.chart q b).curvature t |>.measurable
    have hI := (ha.chart q b).innovation t |>.measurable
    exact (((((((((((measurable_const.add (((ha.w t).measurable.div_const _).abs)).add
      ((hβ' t).measurable.abs)).add (hVm t)).add (hDm t)).add (hA.pow_const 2)).add
      (hA.pow_const 2).inv).add hC.abs).add hI.abs).add ((ha.clock t).measurable.abs)).add
      ((ha.remote t).measurable.abs)).add (ha.drift q b t).abs)
  · intro ω
    have ha0 := (p ω).cont_slope
    have hapos : ∀ t, 0 < A t ω := fun t => (p ω).positive _ (cut_mem _ _)
    exact (((((((((((continuous_const.add (((p ω).cont_driver.div_const _).abs)).add
      ((hβc ω).comp (continuous_id.min continuous_const)).abs).add (hVc ω)).add (hDc ω)).add
      (ha0.pow 2)).add ((ha0.pow 2).inv₀ (fun t => (sq_pos_of_pos (hapos t)).ne'))).add
      ((p ω).cont_curvature q).abs).add ((p ω).cont_innovation q b (p ω).image_cont).abs).add
      ((p ω).clock.comp_continuous (cut_cont _) (cut_mem _)).abs).add
      ((hRc ω).comp_continuous (cut_cont _) (cut_mem _)).abs).add
      (((p ω).correction_cont q b (hRc ω)).comp_continuous (cut_cont _) (cut_mem _)).abs)
  · intro t ω
    simp only [X,Vmax,Dmax,V,D,A,C,I,S,cut_cut,innovation,min_assoc,min_self]
  · intro ω t ht
    have hv0 : 0 ≤ Vmax t ω := (abs_nonneg (V t ⟨l,le_rfl,hlr⟩ ω)).trans (by
      simpa only [V,abs_abs] using hVb t ω ⟨l,le_rfl,hlr⟩)
    have hd0 : 0 ≤ Dmax t ω := (abs_nonneg (D t ⟨l,le_rfl,hlr⟩ ω)).trans (by
      simpa only [D,abs_abs] using hDb t ω ⟨l,le_rfl,hlr⟩)
    have hi0 : 0 ≤ (A t ω^2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
    have hcut := cut_eq ht
    have hmin := min_eq_left ht
    have hs0 := le_abs_self (S t ω)
    have hV (x : ℝ) (hx : x ∈ Icc (p ω).left (p ω).right) :
        |(chartVelocity ((p ω).f t) ((p ω).w t) x).re / Real.sqrt q| ≤ Vmax t ω := by
      have hx' : x ∈ Z := by rwa [hl,hr] at hx
      have h := hVb t ω ⟨x,hx'⟩
      change V t ⟨x,hx'⟩ ω ≤ Vmax t ω at h
      dsimp only [V] at h
      rw [hcut] at h
      exact h
    have hD (x : ℝ) (hx : x ∈ Icc (p ω).left (p ω).right) :
        |q*(deriv (deriv (deriv ((p ω).f t))) (x : ℂ)).re/2| ≤ Dmax t ω := by
      have hx' : x ∈ Z := by rwa [hl,hr] at hx
      have h := hDb t ω ⟨x,hx'⟩
      change D t ⟨x,hx'⟩ ω ≤ Dmax t ω at h
      dsimp only [D] at h
      rw [hcut] at h
      exact h
    have hA : A t ω = (p ω).a t := by dsimp only [A]; rw [hcut]
    have hC : C t ω = (p ω).curvature q t := by dsimp only [C]; rw [hcut]
    have hS : S t ω = (p ω).s t := by dsimp only [S]; rw [hcut]
    rw [hA] at hi0
    rw [hS] at hs0
    refine ⟨?_,?_,fun x hx => (hV x hx).trans ?_,fun x hx => (hD x hx).trans ?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      simp only [X,hcut,hmin,hA,hC,hS,I]
      linarith [abs_nonneg ((p ω).w t/Real.sqrt q),abs_nonneg (β t ω),sq_nonneg ((p ω).a t),
        abs_nonneg ((p ω).curvature q t),abs_nonneg ((p ω).innovation q b t),abs_nonneg ((p ω).s t),
        abs_nonneg (R ω t),abs_nonneg ((p ω).correction q b (R ω) t)]
  · intro ω
    simp only [X,Vmax,Dmax,V,D,A,C,I,S,cut_eq (show (0 : ℝ≥0) ≤ σ ω from bot_le),NNReal.coe_zero,min_eq_left (show (0 : ℝ≥0) ≤ σ ω from bot_le)]
    rfl

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.exists_control_process
