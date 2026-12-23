import IGBlueprint.Lib.N37_4FinBnkFaiA
import IGBlueprint.Lib.N29_8Closed
import IGBlueprint.Lib.N29_8PlaneAsm
import IGBlueprint.Lib.N29_8PlaneHas
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N28_2P3FibTerm
import IGBlueprint.Lib.N28_2P3FibField
import IGBlueprint.Lib.N37_4FinLawPul
import IGBlueprint.Lib.N37_3Coll
import IGBlueprint.Lib.N11_1RepRec

/-!
# Node 37.4, `PlaneMeet`: the field in a launch, and one lens of a fibre

`rd_half`: for the field of the chord with two adjacent forces, the curve which is read in the coordinates of a launch is, inside of the
half-plane, on the path of the field. `pair_hit`: a point of the transit of a lens is a point of the second ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H)

/-- The field `κ` in the nest is flat after subtraction of the forces, and the curve which is read from it is, after the chart `χ` and inside of
the half-plane, on the curve `c`. -/
def RdOf (N : Nest) (k l r : ℝ) (χ : SphereMap) (G : Fld N.middle.inside → Curve) (κ : Fld N.middle.inside) (c : Curve) : Prop :=
  κ - regular N.middle.inside (adjD k l r) ∈ Vn k N.middle.inside ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ H, (G κ).run s = pt z → z ∈ points N.middle.inside ∧ localCoord χ z ∈ H ∧ pt (localCoord χ z) ∈ c.trace

section Half

variable {k l r : ℝ} {N N' : Nest} {χ : SphereMap} {β : ℂ → ℝ}

/-- The field in the coordinates of a launch is flat. -/
theorem flat_launch (hk : 0 < k) (hw : (Word.adjacent l r).ready) (hN : N.valid) (hA : (lch l r χ β).valid N)
    (hβ : ∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) :
    ∀ᵐ x ∂paired k (Word.adjacent l r),
      coordField N.middle.inside (localCoord χ) β (chi k) x.2 - regular N.middle.inside (adjD k l r) ∈ Vn k N.middle.inside := by
  set A := N37_3.idLaunch (Word.adjacent l r) with hAdef
  set B := lch l r χ β with hBdef
  have hAv : A.valid N := N37_3.idLaunch_valid hN hw
  obtain ⟨hE, -⟩ := (N4_1Final.n4_1 k hk).1 N A B hN hAv hA (lch_match k hN hA hβ)
  set S : Set (Fld N.middle.inside) := {κ | κ - regular N.middle.inside (adjD k l r) ∈ Vn k N.middle.inside} with hSd
  have hS : MeasurableSet S := (N25_2.measurable_sub_fld _) (measurableSet_vn k _)
  have b1 : ∀ᵐ x ∂paired k A.word, A.localField N k x.2 ∈ S := by
    filter_upwards [flat_ae hk hw (N4_1.inside_le_hWin hN.2.1)] with x hx
    rw [hAdef, N37_3.localField_id hN]; exact hx
  have hS' : MeasurableSet {z : Curve × Fld N.middle.inside | z.2 ∈ S} := measurable_snd hS
  have c1 := (ae_map_iff (N4_1.experiment_aemeasurable hN hAv hk) hS').2 b1
  exact (ae_map_iff (N4_1.experiment_aemeasurable hN hA hk) hS').1 (hE.2.ae_le c1)

/-- **The curve which is read in a launch is on the path of the field.** -/
theorem rd_half (hk : 0 < k) (hw : (Word.adjacent l r).ready) (hN : N.valid) (hN' : N'.valid) (hA : (lch l r χ β).valid N)
    (hβ : ∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0))
    (hm : MapsTo χ (closure (onSphere N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r))
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k (Word.adjacent l r) G) :
    ∀ᵐ f ∂(Word.adjacent l r).field k, RdOf N k l r χ G (coordField N.middle.inside (localCoord χ) β (chi k) f)
      (graphPath k (Word.adjacent l r) f) := by
  have : IsProbabilityMeasure (paired k (Word.adjacent l r)) := N4_1.isProbabilityMeasure_paired hk hw.1
  obtain ⟨G', hG'⟩ := N37_3.exists_atOpening hk hw hN'
  rw [← N37_3.paired_snd hk hw.1]
  refine N47_2FinLaw.ae_map_of_ae' measurable_snd.aemeasurable ?_
  filter_upwards [paired_agr hk hw hN hN' hA hβ hm hG hG', flat_launch hk hw hN hA hβ, hG'.2, (N15_6.fieldGraph_graphPath hk hw.1).2]
    with x ha a3 a4 a5
  obtain ⟨a1, a2, -, -⟩ := ha
  rw [lread_restrict hN hN' hA hm] at a1 a2
  refine ⟨a3, fun s hs z hz h => ?_⟩
  rw [a5]
  have hsub := N4_1.closure_inner_subset hN
  have h1 : pt z ∈ (G (coordField N.middle.inside (localCoord χ) β (chi k) x.2)).trace := ⟨s, hs, h⟩
  have h2 : pt z ∈ closure (onSphere N.outer.inside) := hsub (a1 h1)
  have h3 : z ∈ points N.middle.inside := N37_3Co.mem_middle_of_closure_inner hN hz (a1 h1)
  have h5 : χ (pt z) = pt (localCoord χ z) := N4_1.embed_eq_pt_value hA h2
  refine ⟨h3, ?_, ?_⟩
  · obtain ⟨w, hw', he⟩ := hA.2.2.2.2.1 (mem_image_of_mem pt (N4_1.middle_subset_outer hN h3))
    have h6 : pt w = pt (localCoord χ z) := he.trans h5
    rw [← OnePoint.coe_injective h6]; exact hw'
  · rw [← h5]
    have h7 : χ (pt z) ∈ ((G (coordField N.middle.inside (localCoord χ) β (chi k) x.2)).map χ).trace := by
      rw [N4_1.trace_map_compact isClosed_closure.isCompact (a1.trans hsub) hA.2.2.1]
      exact mem_image_of_mem _ h1
    have h8 := N11_1Rep.prefix_sub a2 h7
    rw [a4] at h8
    obtain ⟨t, ht, h9⟩ := N4_1.trace_through_subset _ _ h8
    exact ⟨t, ⟨ht.1, ht.2.trans (N4_1.firstTime_mem _ _).2⟩, h9⟩

end Half

section Fibre

open IGBlueprint.Lib.N29_7Fin (Clean Fine corr)
open IGBlueprint.Lib.N29_8Fin (FibreData)
open IGBlueprint.Lib.N29_8Geo (Pair)

variable {p : Seed} {φ θ₀ : ℝ} {a b : PlaneRay} {l : Lens}

/-- A point of the transit of a lens is a point of the second ray. -/
theorem pair_hit (hP : Pair p θ₀ φ a b) (hl : l.based p θ₀ a.sequence) {w : ℂ} (hw : w ∈ H) (h : pt w ∈ (l.transit p φ b.sequence).trace) :
    l.project w ∈ range b.η := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl.1
  obtain ⟨h0, h1, hin⟩ := N29_8Plane.trip_ends T
  obtain ⟨u, hu, he⟩ := h
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl (0 : ℝ) hw
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hu.1.lt_of_ne fun h => ?_, hu.2.lt_of_ne fun h => ?_⟩
    · rw [← h] at he; exact hw0 (OnePoint.coe_injective (he.symm.trans h0))
    · rw [h] at he; exact OnePoint.coe_ne_infty w (he.symm.trans h1)
  have h2 := T.trav.lift u hu'
  have h3 : (value ∘ (l.traversal (sheets p φ b.sequence 0).packedLine).run) u = w := by
    show value ((l.transit p φ b.sequence).run u) = w
    rw [he]; rfl
  rw [h3, T.pos] at h2
  refine ⟨N29_5Fin.lt (χ u), ?_⟩
  rw [← hP.new.exp, ← h2]; rfl

/-- The projection of a lens of a clean ray is a chart. -/
theorem proj_inj' (hc : Clean a) (hl : l.based p θ₀ a.sequence) : InjOn l.project H := fun z hz w hw h => by
  have h1 : ∀ z ∈ H, l.liftMap z ∈ N29_5Fin.Gap a.tipLog (deck 1 ∘ a.tipLog) := fun z hz => hc.dom_sub hl.1 (N29_7Fin.lift_open hl.1.1 hz).1
  exact (N34_5FinDsk.lift_conf hl.1.1).2 hz hw ((N29_5Fin.bijOn_gap hc.fine.line hc.below).injOn (h1 z hz) (h1 w hw) h)

variable {N : Nest} {χ : SphereMap} {β : ℂ → ℝ} {w : Word} {Φ L : ℂ → ℂ} {α : ℂ → ℝ}

/-- **The additive terms differ by a constant.** -/
theorem corr_brn (hN : N.valid) (hv : l.valid) (hA : Launch.valid N ⟨w, χ, β⟩) (hB : Brs Φ L α)
    (hΦ : ∀ z ∈ points N.outer.inside, l.project (localCoord χ z) = Φ z) :
    ∃ c : ℝ, ∀ z ∈ points N.middle.inside, brn p L α z = corr p l φ (localCoord χ z) + -chi p.q * β z + c := by
  have hmo : points N.middle.inside ⊆ points N.outer.inside := N4_1.middle_subset_outer hN
  have hmH : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hχ : MapsTo (localCoord χ) (points N.outer.inside) H := fun z hz => by
    obtain ⟨w, hw', he⟩ := hA.2.2.2.2.1 (mem_image_of_mem pt hz)
    have h6 : pt w = pt (localCoord χ z) := he.trans (N4_1.embed_eq_pt_value hA (subset_closure (mem_image_of_mem pt hz)))
    rw [← OnePoint.coe_injective h6]; exact hw'
  have hχd : DifferentiableOn ℂ (localCoord χ) (points N.outer.inside) := hA.2.2.2.2.2.2.1
  have hβ : Lift (points N.outer.inside) (localCoord χ) β := hA.2.2.2.2.2.2.2.1
  have hld := (N34_5FinDsk.lift_conf hv).1
  obtain ⟨hac, haa⟩ := N34_5FinDsk.arg_lens hv
  have hcL : ContinuousOn (fun z => l.liftMap (localCoord χ z)) (points N.outer.inside) := hld.continuousOn.comp hχd.continuousOn hχ
  have hpr := N28_2P3.middle_conn hN
  have hex : ∀ z ∈ points N.outer.inside, Complex.exp (l.liftMap (localCoord χ z)) = Φ z := hΦ
  obtain ⟨c₁, h1⟩ := N28_2P3.arg_const (g := Φ) hpr
    (Complex.continuous_im.comp_continuousOn (hB.log.continuousOn.mono hmH)) (Complex.continuous_im.comp_continuousOn (hcL.mono hmo))
    (fun z hz => N27_1Fin.argOf_im (hB.exp z (hmH hz))) fun z hz => N27_1Fin.argOf_im (hex z (hmo hz))
  obtain ⟨c₂, h2⟩ := N28_2P3.arg_const (g := deriv Φ) hpr (hB.lift.1.mono hmH)
    (b := fun z => (l.liftMap (localCoord χ z)).im + (l.argument (localCoord χ z) + β z))
    ((Complex.continuous_im.comp_continuousOn (hcL.mono hmo)).add ((hac.comp (hχd.continuousOn.mono hmo) (hχ.mono_left hmo)).add (hβ.1.mono hmo)))
    (fun z hz => hB.lift.2 z (hmH hz)) fun z hz => by
      have hz' := hmo hz
      have d1 : HasDerivAt (localCoord χ) (deriv (localCoord χ) z) z := (hχd.differentiableAt (N.outer.inside.isOpen.mem_nhds hz')).hasDerivAt
      have d2 : HasDerivAt l.liftMap (deriv l.liftMap (localCoord χ z)) (localCoord χ z) :=
        (hld.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hχ hz'))).hasDerivAt
      have d3 := (d2.comp z d1).cexp
      have d4 : Φ =ᶠ[𝓝 z] fun z => Complex.exp ((l.liftMap ∘ localCoord χ) z) := by
        filter_upwards [N.outer.inside.isOpen.mem_nhds hz'] with y hy using (hex y hy).symm
      rw [d4.deriv_eq, d3.deriv]
      exact N27_3Fin.argOf_mul (N27_1Fin.argOf_im rfl) (N27_3Fin.argOf_mul (haa _ (hχ hz')) (hβ.2 z hz'))
  refine ⟨-(φ * p.σ) - p.A * c₁ - p.σ * c₂, fun z hz => ?_⟩
  have h3 : (L z).re = (l.liftMap (localCoord χ z)).re := by
    have := congrArg norm ((hB.exp z (hmH hz)).trans (hex z (hmo hz)).symm)
    rwa [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at this
  have h4 : (L z).im = (l.liftMap (localCoord χ z)).im + c₁ := h1 z hz
  unfold brn corr
  rw [h3, h4, h2 z hz]
  show _ = _ + -p.σ * β z + _
  ring

/-- **The field in the chart is the field of the lens in the launch**, up to a constant. -/
theorem raw_eq (hN : N.valid) (hc : Clean a) (hl : l.based p θ₀ a.sequence) (hA : Launch.valid N ⟨w, χ, β⟩) (hB : Brs Φ L α)
    (hΦ : ∀ z ∈ points N.outer.inside, l.project (localCoord χ z) = Φ z) (g : PlaneField) :
    ∃ c : ℝ, pullAdd N.middle.inside Φ (brn p L α) g =
      shift (coordField N.middle.inside (localCoord χ) β (chi p.q) (l.field p φ g)) c := by
  have hv := hl.1.1
  have hmo : points N.middle.inside ⊆ points N.outer.inside := N4_1.middle_subset_outer hN
  obtain ⟨c, h1⟩ := corr_brn (p := p) (φ := φ) hN hv hA hB hΦ
  have hχ : MapsTo (localCoord χ) (points N.middle.inside) (points hWin) := fun z hz => by
    obtain ⟨w, hw', he⟩ := hA.2.2.2.2.1 (mem_image_of_mem pt (hmo hz))
    have h6 : pt w = pt (localCoord χ z) := he.trans (N4_1.embed_eq_pt_value hA (subset_closure (mem_image_of_mem pt (hmo hz))))
    rw [← OnePoint.coe_injective h6]; exact hw'
  have hχd : DifferentiableOn ℂ (localCoord χ) (points N.middle.inside) := hA.2.2.2.2.2.2.1.mono hmo
  have hχi : InjOn (localCoord χ) (points N.middle.inside) := fun z hz y hy h => by
    have a1 : pt z ∈ closure (onSphere N.outer.inside) := subset_closure (mem_image_of_mem pt (hmo hz))
    have a2 : pt y ∈ closure (onSphere N.outer.inside) := subset_closure (mem_image_of_mem pt (hmo hy))
    refine OnePoint.coe_injective (hA.2.2.2.1 a1 a2 ?_)
    have h : value (χ (pt z)) = value (χ (pt y)) := h
    exact (N4_1.embed_eq_pt_value hA a1).trans ((congrArg pt h).trans (N4_1.embed_eq_pt_value hA a2).symm)
  have hβ : ContinuousOn (fun z => -chi p.q * β z) (points N.middle.inside) := continuousOn_const.mul (hA.2.2.2.2.2.2.2.1.1.mono hmo)
  have hcc : ContinuousOn (corr p l φ) (points hWin) := corr_on hv p φ
  have e1 : coordField N.middle.inside (localCoord χ) β (chi p.q) (l.field p φ g) =
      pullAdd N.middle.inside (l.project ∘ localCoord χ) (fun z => corr p l φ (localCoord χ z) + -chi p.q * β z) g :=
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (f := l.project) (a := corr p l φ) (proj_diff hv) (proj_inj' hc hl)
      (fun _ _ => trivial) hcc hχd hχi hχ hβ g
  refine ⟨c, ?_⟩
  rw [e1]
  exact (N4_6FieldRead.pullAdd_congr_on g (fun z hz => (hΦ z (hmo hz)).symm) h1).trans (N28_2P3.pullAdd_const (U := ⊤)
    (g := fun z => corr p l φ (localCoord χ z) + -chi p.q * β z) ((proj_diff hv).comp hχd hχ) ((proj_inj' hc hl).comp hχi hχ)
    (fun _ _ => trivial) ((hcc.comp hχd.continuousOn hχ).add hβ) c g)

end Fibre

end IGBlueprint.Lib.N37_4Fin
