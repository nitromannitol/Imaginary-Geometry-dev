import IGBlueprint.Lib.N37_2FinRd

/-!
# Node 37.2: the own cuts before a time, for conical sources

`cutAny`: the statement `N30_4Fin.CutRead` for a survey of any good seed. The proof is that of `N30_4Fin.cutRead` with `read_any`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4FinCut

variable {n : ℕ}

/-- The own cuts before a time are read from the own past and the field near the other pieces. -/
def CutAny (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
    Schedule.adapted d.b.U d.z P r.γ r.s .all → ∀ (i : Fin n) (s₀ : ℝ) (k : ℕ) (O : Window), O ≤ d.b.U → ∀ q : ℝ,
    let S := fun x => min s₀ (Ray.endTime (around d.b.U (d.z i)) (r.γ x i) k)
    let N := fun x => Request.origin d.b.U d.z (r.γ x) [⟨i, .cut (S x), true⟩]
    Known P (observed fun x =>
        (Request.report d.b.U d.z (r.γ x) [⟨i, .cut (S x), true⟩, ⟨i, .cut (max q (S x)), true⟩] .all,
          restrictField O (shift (r.h x) (-(N x : ℝ) * d.p.r))))
      {x | S x < q ∧ (∀ j, (r.s x j).label ≠ i → (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points O) ∧
        ∀ j, (r.s x j).label = i → (r.s x j).atCut = .seed ∨ ∃ t < q, (r.s x j).atCut = .cut t}

/-- **The own cuts before a time are read from the own past and the field near the other pieces.** -/
theorem cutAny (d : Survey n) (m : ℕ) (hver : ∃ F, PlaneVersion d.p F) : CutAny d m := by
  intro Ω _ P r hs ha i s₀ k O hO q S N
  obtain ⟨hp, -, -, hfam⟩ := hs
  have hrg := ae_rg N27_3K8.h21 N27_3K8.h22 hp hfam
  have hfit := hfam.1
  have hray := hfam.2.2.2.1
  let F : Ω → Reports n × Fld O := fun x =>
    (Request.report d.b.U d.z (r.γ x) [⟨i, .cut (S x), true⟩, ⟨i, .cut (max q (S x)), true⟩] .all,
      restrictField O (shift (r.h x) (-(N x : ℝ) * d.p.r)))
  have hF : Measurable[observed F] F := comap_measurable F
  have hN : d.b.U ≠ ⊤ → ∀ x, -N x = 0 := fun hU x => by
    have : N x = 0 := ite_eq_right hU
    rw [this, neg_zero]
  -- the two entries of the report
  have hor : ∀ x, Request.origin d.b.U d.z (r.γ x)
      [⟨i, .cut (S x), true⟩, ⟨i, .cut (max q (S x)), true⟩] = N x := fun x => by
    show _ = Request.origin _ _ _ _
    unfold Request.origin
    simp
  have hin1 : Inhabited (Fin n × RayCut × Bool × Ray) := ⟨(i, default)⟩
  have h0 : ∀ x, N30_2Rec.entry (F x).1 0 = (i, .cut (S x), true, Ray.addIndex ((RayCut.cut (S x)).sample (r.γ x i)) (-N x)) :=
    fun x => by
      show N30_2Rec.entry (Request.report _ _ _ _ _) 0 = _
      unfold Request.report
      rw [hor]
      simp [N30_2Rec.entry, Request.shows]
  have h1 : ∀ x, N30_2Rec.entry (F x).1 1 =
      (i, .cut (max q (S x)), true, Ray.addIndex ((RayCut.cut (max q (S x))).sample (r.γ x i)) (-N x)) :=
    fun x => by
      show N30_2Rec.entry (Request.report _ _ _ _ _) 1 = _
      unfold Request.report
      rw [hor]
      simp [N30_2Rec.entry, Request.shows]
  have hSm : Measurable[observed F] S := by
    have h2 := (N30_2Meas.measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp
      ((N30_2Rec.measurable_entry 0).comp measurable_fst)))).comp hF
    convert h2 using 1
    funext x
    show S x = N30_2Meas.tcv (N30_2Rec.entry (F x).1 0).2.1
    rw [h0]; rfl
  let Y : Ω → Ray := fun x => (N30_2Rec.entry (F x).1 1).2.2.2
  have hY : Measurable[observed F] Y := (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    ((N30_2Rec.measurable_entry 1).comp measurable_fst)))).comp hF
  have hE : MeasurableSet[Com (observed F) P] {x | S x < q} := le_com _ (hSm measurableSet_Iio)
  -- windows for the other labels
  have hex : ∀ j, ∃ W : ℕ → Window, d.z j ∈ points O → Wins O (d.z j) W := fun j => by
    by_cases hj : d.z j ∈ points O
    · obtain ⟨W, hW⟩ := exists_wins hj; exact ⟨W, fun _ => hW⟩
    · exact ⟨fun _ => ⊤, fun h => absurd h hj⟩
  choose W hW using hex
  have key := known_okC (L := observed F) (N := fun x => -N x) (O := O) (W := W) (i₀ := i) (q := q) hrg hN hE
    (fun j _ => hW j)
    (fun j _ hj k => ⟨(hW j hj).cpt k, fun w hw => N25_1Fin.mem_around.2 (hO ((hW j hj).sub k w hw))⟩)
    (fun j _ hj k => by
      obtain ⟨T, hT, hTe⟩ := read_any hp hver hfit (hray j) hO ((hW j hj).zero k) ((hW j hj).conn k) ((hW j hj).cpt k)
        ((hW j hj).sub k)
      refine measurable_com_congr (g := fun x => T (F x).2) ?_
        ((hT.comp (measurable_snd.comp hF)).mono le_com le_rfl)
      filter_upwards [hTe] with x hx
      rw [← hx (-N x), Int.cast_neg])
    (hY.mono le_com le_rfl)
    (fun x hx m => by
      show (N30_2Rec.entry (F x).1 1).2.2.2 m = _
      rw [h1, max_eq_left (le_of_lt hx)]; rfl)
    ha
  convert key using 1
  ext x
  exact ⟨fun ⟨h2, h3, h4⟩ => ⟨h2, fun j => ⟨h3 j, h4 j⟩⟩, fun ⟨h2, h3⟩ => ⟨h2, fun j => (h3 j).1, fun j => (h3 j).2⟩⟩

end IGBlueprint.Lib.N37_2Fin
