import IGBlueprint.Lib.N15_8FinGL2
import IGBlueprint.Lib.N3_2FullBranch

/-!
# Node 15.8: the first line and the two arms as functions of the second line and its path

`map_inj`: the image under an injective chart determines the curve. `gl_fun`: for independent `y` and
`v`, the line `back (y,v)` and the arms `G (y,v)` have the product law of `(ρ; -k/2)` and `stripArms`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {k ρ : ℝ}

/-- **The image under an injective chart determines the curve.** -/
theorem map_inj {F : SphereMap} (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    {c d : Curve} (hc : c.trace ⊆ closure half) (hd : d.trace ⊆ closure half)
    (h : c.map F = d.map F) : c = d := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set K' := F '' closure half
  have hK' : IsCompact K' := hK.image_of_continuousOn hF
  have hinv := N14_1.continuousOn_inverseOn hK hF hi
  have hleft : ∀ z ∈ closure half, InverseOn F (closure half) (F z) = z := fun z hz => by
    have h1 := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ F x = F z) ⟨z, hz, rfl⟩
    exact hi h1.1 hz h1.2
  have key : ∀ {c : Curve}, c.trace ⊆ closure half →
      (c.map F).map (InverseOn F (closure half)) = c := fun {c} hc => by
    rw [N17_2Chart.map_map hK hK' hc hF (mapsTo_image F _) hinv]
    exact (N17_2Chart.map_congr (g := id) hc fun z hz => hleft z hz).trans (map_ident c fun _ => rfl)
  rw [← key hc, h, key hd]

theorem strip_prob (H : Par k ρ) : IsProbabilityMeasure (stripArms k) := by
  have := out_prob H
  have := endw_prob (k := k) H.flow.1 zero_le_one
  rw [strip_eq H.flow.1 H.land]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk measurable_inread).aemeasurable).2 inferInstance

theorem inread_sub {r d : Curve} {q : Pocket} (h : Inc r q) (hd : d.trace ⊆ closure half) :
    (inread (r, d)).trace ⊆ closure half := by
  rw [inread_eq h hd, N6_4Fin.trace_map_on isClosed_closure.isCompact hd h.cont]
  rintro _ ⟨z, hz, rfl⟩
  exact h.maps (hd hz)

/-- The strip arms: the first is landed, the second stays in the closed half-plane. -/
theorem strip_ae (H : Par k ρ) : ∀ᵐ a ∂stripArms k, landed a.1 ∧ a.2.trace ⊆ closure half := by
  have := out_prob H
  have := endw_prob (k := k) H.flow.1 zero_le_one
  have h1 : ∀ᵐ z ∂(chordal k (outgoing k)).prod (chordal k (endw k 1)),
      landed z.1 ∧ (inread z).trace ⊆ closure half := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae H.land,
      Measure.quasiMeasurePreserving_snd.ae (endw_sub H.flow.1 zero_le_one)] with z h1 h2
    exact ⟨h1, inread_sub (exists_inc h1) h2⟩
  rw [strip_eq H.flow.1 H.land]
  exact AeFactor.ae_map_of_ae (π := fun z : Curve × Curve => (z.1, inread z))
    (measurable_fst.prodMk measurable_inread)
    (p := fun a => landed a.1 ∧ a.2.trace ⊆ closure half) h1

/-- What is known of the first line, the arms, the second line and its path. -/
structure Fact (x : Curve) (a : Arms) (y v : Curve) : Prop where
  rel : Rel x a y v
  gx : Good x
  x1 : realPt 1 ∉ x.trace
  land : landed a.1
  sub : a.2.trace ⊆ closure half
  gy : Good y
  y1 : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace
  gv : Good v
  hits : Hits v

theorem Fact.first {x y v : Curve} {a : Arms} (h : Fact x a y v) : First x a.1 y := by
  rw [h.rel.hy]
  exact (first_second (exists_out h.gx h.x1) (lands_of h.land)).1

theorem Fact.inn {x y v : Curve} {a : Arms} (h : Fact x a y v) : Inn y (incident y (-1)) :=
  exists_inn h.gy (h.y1 (-1) ⟨le_rfl, by norm_num⟩)

theorem Fact.cut {x y v : Curve} {a : Arms} (h : Fact x a y v) : Cut v (v.firstTime wall) :=
  h.hits.cut h.gv

theorem Fact.second {x y v : Curve} {a : Arms} (h : Fact x a y v) : Second y v x := by
  rw [h.rel.hx]
  exact (second_back h.inn h.gv h.cut).1

theorem Fact.unique {x y v : Curve} {a a' : Arms} (h : Fact x a y v) (h' : Fact x a' y v) : a = a' := by
  have ho := exists_out h.gx h.x1
  refine Prod.ext (First.inj ho h.gy (lands_of h.land) (lands_of h'.land) h.first h'.first) ?_
  have e := h.rel.hl.trans h'.rel.hl.symm
  rw [outread_eq h.sub, outread_eq h'.sub] at e
  exact map_inj ho.cont ho.inj h.sub h'.sub e

/-- **The first line and its arms as functions of the second line and its path.** -/
theorem gl_fun (H : Par k ρ) : ∃ G : Curve × Curve → Arms, Measurable G ∧
    ((chordal k (near k ρ)).prod (chordal k (far k ρ))).map (fun z => (back z, G z)) =
      (adjLaw k ρ (-k/2)).prod (stripArms k) ∧
    ∀ᵐ z ∂(chordal k (near k ρ)).prod (chordal k (far k ρ)), Fact (back z) (G z) z.1 z.2 := by
  have := near_prob H
  have := far_prob H
  have := adj_prob H
  have := strip_prob H
  obtain ⟨J, h1, h2, h3⟩ := exists_gl H
  have hJ : IsProbabilityMeasure J := by
    refine (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 ?_
    rw [h1]; infer_instance
  have hfact : ∀ᵐ z ∂J, Fact z.1.1 z.1.2 z.2.1 z.2.2 := by
    have a1 : ∀ᵐ q ∂J.map Prod.fst, (Good q.1 ∧ realPt 1 ∉ q.1.trace) ∧
        landed q.2.1 ∧ q.2.2.trace ⊆ closure half := by
      rw [h1]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_first H.flow H.low),
        Measure.quasiMeasurePreserving_snd.ae (strip_ae H)] with q h4 h5
      exact ⟨h4, h5⟩
    have a2 : ∀ᵐ q ∂J.map Prod.snd, (Good q.1 ∧ ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ q.1.trace) ∧
        Good q.2 ∧ Hits q.2 := by
      rw [h2]
      have b1 : ∀ᵐ y ∂chordal k (near k ρ), Good y ∧ ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace := by
        filter_upwards [good_near H.flow H.low, near_off_floor H] with y h4 h5
        exact ⟨h4.1, h5⟩
      have b2 : ∀ᵐ v ∂chordal k (far k ρ), Good v ∧ Hits v := by
        filter_upwards [N5_3Fin.legal_good ⟨H.flow.1, H.flow.2.le⟩
          (far_legal' H.flow H.two H.low), hits_ae H.flow H.two H.low] with v h4 h5
        exact ⟨h4, h5⟩
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae b1,
        Measure.quasiMeasurePreserving_snd.ae b2] with q h4 h5
      exact ⟨h4, h5⟩
    filter_upwards [h3, ae_of_ae_map measurable_fst.aemeasurable a1,
      ae_of_ae_map measurable_snd.aemeasurable a2] with z b1 b2 b3
    exact ⟨b1, b2.1.1, b2.1.2, b2.2.1, b2.2.2, b3.1.1, b3.1.2, b3.2.1, b3.2.2⟩
  let ψ : Curve × Curve → Arms := fun q => Classical.epsilon fun a => Fact (back q) a q.1 q.2
  obtain ⟨G, hG, -, hGe⟩ := AeFactor.ae_factor (P := J) (π := Prod.snd) measurable_snd
    (φ := fun z => z.1.2) (measurable_snd.comp measurable_fst) (ψ := ψ) (hfact.mono fun z hz => by
      have hz' : Fact (back z.2) z.1.2 z.2.1 z.2.2 := by rw [← show z.1.1 = back z.2 from hz.rel.hx]; exact hz
      exact hz'.unique (Classical.epsilon_spec (p := fun a => Fact (back z.2) a z.2.1 z.2.2)
        ⟨_, hz'⟩))
  have m : Measurable fun z : Curve × Curve => (back z, G z) := measurable_back.prodMk hG
  refine ⟨G, hG, ?_, ?_⟩
  · rw [← h1, ← h2, Measure.map_map m measurable_snd]
    refine Measure.map_congr ?_
    filter_upwards [hfact, hGe] with z hz hg
    show (back z.2, G z.2) = z.1
    rw [← show z.1.2 = G z.2 from hg, ← show z.1.1 = back z.2 from hz.rel.hx]
  · rw [← h2]
    refine AeFactor.ae_map_of_ae measurable_snd (p := fun z => Fact (back z) (G z) z.1 z.2) ?_
    filter_upwards [hfact, hGe] with z hz hg
    show Fact (back z.2) (G z.2) z.2.1 z.2.2
    rw [← show z.1.2 = G z.2 from hg, ← show z.1.1 = back z.2 from hz.rel.hx]
    exact hz

end IGBlueprint.Lib.N15_8Fin
