import IGBlueprint.Lib.Stm37_4
import IGBlueprint.Lib.N37_4FinAsm

/-!
# Node 37.4: the frozen statement from the steps

`Fibre.reply`: the clauses of one face. `n37_4_from`: the frozen statement of node 37.4 from the steps of `Lib/N37_4FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

namespace Fibre

variable {p : Seed} {U : Window} {a : Ray} {D₀ : Window → SlitFace} {J : Measure (MaxPair U)}
  {G : (C : Window) → Fld C → Response} (F : Fibre p U a D₀ J G)
include F

/-- The observation of the frozen statement has the law of the part of the ray, given a visit. -/
theorem map_observation (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) {C : Window} (hC : Face U a C)
    (h0 : J {y | Enters U y.1 C} ≠ 0) : J.map (SlitFace.observation (pick G) C) = arrival C J := by
  rw [F.law hr hC h0]
  refine congrArg (fun f => J.map f) (funext fun y => ?_)
  show (SlitFace.response (pick G) C y.2, _) = _
  rw [pick_eq]

/-- The field under the law of the part. -/
theorem arrival_snd (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) {C : Window} (hC : Face U a C)
    (h0 : J {y | Enters U y.1 C} ≠ 0) : (arrival C J).map Prod.snd = J.map fun y => restrictField C y.2 := by
  rw [F.law hr hC h0]
  exact Measure.map_map measurable_snd (((F.readG C hC).comp ((hr C hC).comp measurable_snd)).prodMk ((hr C hC).comp measurable_snd))

/-- **The part is read from the field in the face.** -/
theorem reads (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) {C : Window} (hC : Face U a C)
    (h0 : J {y | Enters U y.1 C} ≠ 0) : Recovers (arrival C J) Prod.snd Prod.fst := by
  refine ⟨measurable_snd.aemeasurable, G C, F.readG C hC, ?_⟩
  rw [F.law hr hC h0]
  have hX : Measurable fun y : MaxPair U => restrictField C y.2 := (hr C hC).comp measurable_snd
  have hm : Measurable fun y : MaxPair U => (G C (restrictField C y.2), restrictField C y.2) := ((F.readG C hC).comp hX).prodMk hX
  exact (ae_map_iff (p := fun x : Response × Fld C => G C x.2 = x.1) hm.aemeasurable
    (measurableSet_eq_fun ((F.readG C hC).comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _ => rfl)

/-- **All clauses of one face.** -/
theorem reply (hp : p.good) {θ : Fin 2 → ℝ} (hstd : StdAe J) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h)
    (d : SlitFace) (hd : d.valid p U a) (h0 : J {y | Enters U y.1 d.C} ≠ 0)
    (hdD : D₀ d.C = d) (hcl : insideCompactly d.C U → d.closes ≠ none)
    (hmean : ∃ M : Fld d.C, MeanIn d.C J M)
    (hchord : ∀ᵐ y ∂J, insideCompactly d.C U → Enters U y.1 d.C → ∀ (s : ℝ × ℝ) (l : Lens), d.closes = some s → d.sealed p U a s l →
      (resp U y.1 d.C).endsAt ((graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) (restrictField d.C y.2))).map (l.chartAt 0)))
    (hlens : insideCompactly d.C U → ∀ (s : ℝ × ℝ) (l : Lens), d.closes = some s → d.sealed p U a s l →
      HasLawOn (J.map fun y => restrictField d.C y.2) (l.field p (θ 1)) ((coneWord p ((θ 1 - θ 0) * p.σ)).field p.q))
    (hview : ¬ insideCompactly d.C U → ∃ v : SlitView, v.followsBanks d U a)
    (hbank : ¬ insideCompactly d.C U → ∀ M : Fld d.C, MeanIn d.C J M → ∀ v : SlitView, v.followsBanks d U a →
      v.inherited d.C p (θ 1) ((p.r - (θ 1 - θ 0) * p.σ) / lam p.q - 2) ((θ 1 - θ 0) * p.σ / lam p.q - 2)
        (Curve.const (v.f (pt 0))) M (arrival d.C J))
    (htip : ¬ insideCompactly d.C U → allFreeTips p (θ 1) (arrival d.C J)) :
    d.reply p a (θ 0) (θ 1) U (arrival d.C J) := by
  have hC : Face U a d.C := hd.1
  obtain ⟨M, hM⟩ := hmean
  refine ⟨F.reads hr hC h0, ?_, M, hM.1, ?_, ?_⟩
  · refine F.ae_arrival hstd hr hC (Q := fun x => x.1.valid U ∧ (x.1.closed = true →
      ∃ v, d.closes = some v ∧ ∃ b, x.1.endsAt b ∧ b.finish = pt (Ray.atPoint U 0 a v.1))) ?_
    filter_upwards [F.passes] with y hy h1
    refine ⟨hy.valid _ hC h1, fun h2 => ?_⟩
    have h3 := hy.ends _ hC h1 (of_decide_eq_true h2)
    rwa [hdD] at h3
  · rw [F.arrival_snd hr hC h0]; exact hM.2
  · by_cases hB : insideCompactly d.C U
    · rw [ite_eq_left hB]
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (hcl hB)
      obtain ⟨-, -, l, hl⟩ := hd.2.2.1 s hs
      have h1 := hlens hB s l hs hl
      have hk : 0 < p.q := hp.1
      have hw := N29_8Fin.cone_ordered p ((θ 1 - θ 0) * p.σ)
      have hg : Measurable (graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ))) := (N15_6.fieldGraph_graphPath hk hw).1
      refine ⟨s, l, hs, hl, ⟨?_, ?_⟩, ?_⟩
      · have h2 : AEMeasurable (fun x : Reply d.C => l.field p (θ 1) x.2) (arrival d.C J) := by
          have h3 := h1.1
          rw [← F.arrival_snd hr hC h0] at h3
          exact h3.comp_measurable measurable_snd
        exact (hg.comp_aemeasurable h2).prodMk h2
      · rw [N29_8Fin.paired_eq hk hw, ← h1.2, ← F.arrival_snd hr hC h0]
        have h3 := h1.1
        rw [← F.arrival_snd hr hC h0] at h3
        have hgg : Measurable fun f : HField => (graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) f, f) := hg.prodMk measurable_id
        exact ((AEMeasurable.map_map_of_aemeasurable hgg.aemeasurable h3).trans
          (AEMeasurable.map_map_of_aemeasurable (hgg.comp_aemeasurable h3) measurable_snd.aemeasurable)).symm
      · refine F.ae_arrival hstd hr hC (Q := fun x : Reply d.C => x.1.endsAt
          ((graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) x.2)).map (l.chartAt 0))) ?_
        filter_upwards [hchord] with y hy h2
        exact hy hB h2 s l hs hl
    · rw [ite_eq_right hB]
      exact ⟨hview hB, hbank hB M hM, htip hB⟩

end Fibre

/-- Codes of the second ray and the field. -/
theorem stdAe_code {U : Window} {J : Measure (MaxPair U)} (h : ∀ᵐ y ∂J, N28_2Fin.decR (N28_2Fin.encR y.1) = y.1) : StdAe J :=
  ⟨N28_2Fin.RayStd × Fld U, inferInstance, inferInstance, fun z => (N28_2Fin.encR z.1, z.2), fun z => (N28_2Fin.decR z.1, z.2),
    (N28_2Fin.measurable_encR.comp measurable_fst).prodMk measurable_snd,
    (N28_2Fin.measurable_decR.comp measurable_fst).prodMk measurable_snd, h.mono fun _ hy => Prod.ext hy rfl⟩

theorem ae_codes : AeSample fun _ U _ _ q _ => N28_2Fin.decR (N28_2Fin.encR q) = q ∧ geo U q = Ray.geometry U 0 q := by
  intro p U Ω _ d m P hd
  filter_upwards [ae_code hd 1, ae_geo hd 1] with x h1 h2 using ⟨h1, h2⟩

/-- **Node 37.4 from the steps.** -/
theorem n37_4_from (hFace : FaceStep) (hPass : PassStep) (hView : ViewStep) (hHole : HoleStep) (hChord : ChordStep) (hJoin : JoinStep)
    (hMeas : MeasStep) (hField : FieldStep) (hLens : LensStep) (hLocal : LocalStep) (hSeal : SealStep) (hBank : BankStep) (hTip : TipStep) :
    IGBlueprint.Lib.Stm.n37_4 := by
  intro p U Ω _ d m P hd
  obtain ⟨L, K, hL, hK, hLK⟩ := exists_kernels hd
  refine ⟨L, K, hL, hK, ?_, hLK⟩
  obtain ⟨E, hE1, hE2⟩ := hJoin
  filter_upwards [ae_prob hK, hFace.fibre hd hK, hPass.fibre hd hK, hView.fibre hd hK, hHole.fibre hd hK, hChord.fibre hd hK,
    hE1.fibre hd hK, ae_codes.fibre hd hK, hMeas d m P hd K hK, hField d m P hd K hK, hLens d m P hd K hK, hLocal d m P hd K hK,
    hSeal d m P hd K hK, hBank d m P hd K hK, hTip d m P hd K hK] with a hprob h1 h2 h3 h4 h5 h6 h7 k1 k2 k3 k4 k5 k6 k7
  obtain ⟨⟨D₀, hD⟩, hclose⟩ := h1.exists.choose_spec
  have hview := h3.exists.choose_spec
  have hhole := h4.exists.choose_spec D₀ hD
  choose! G hG1 hG2 using k4
  have F : Fibre p U a D₀ (K a) G := ⟨hprob, hD, h2.mono fun y hy => hy D₀ hD, fun C hC => (k1 C hC).2, hG1, hG2, k2.2⟩
  have hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  have hstd : StdAe (K a) := stdAe_code (h7.mono fun y hy => hy.1)
  have hCe : ∀ C, Face U a C → (D₀ C).C = C := fun C hC => face_C hD hC
  have hpos : ∀ C, Face U a C → K a {y | Enters U y.1 C} ≠ 0 := fun C hC => by
    refine F.pos (fun V hV hVi hVc hV0 => ?_) ?_ hhole hC
    · have h8 := k5 (D₀ V) (face_valid hD hV)
      rw [hCe V hV] at h8
      exact h8 hVi hVc hV0
    · filter_upwards [h5] with y hy V hV hVi hVe
      have h8 := face_valid hD hV
      have h9 := hy (D₀ V) h8
      rw [hCe V hV] at h9
      have h10 := hclose (D₀ V) h8 (by rw [hCe V hV]; exact hVi)
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h10
      obtain ⟨-, -, l, hl⟩ := h8.2.2.1 s hs
      exact of_decide_eq_true (h9 hVi hVe s l hs hl).1
  refine ⟨D₀, pick G, hD, fun C hC => ⟨?_, ?_⟩, F.indep_read hr, ?_, ?_⟩
  · have h8 := face_valid hD hC
    have hC' : Face U a (D₀ C).C := h8.1
    have h0 := hpos _ hC'
    rw [F.map_observation hr hC' h0]
    exact F.reply hd.1 hstd hr (D₀ C) h8 h0 (by rw [hCe C hC]) (hclose _ h8) (k2.1 _ hC')
      (h5.mono fun y hy hB => hy (D₀ C) h8 hB) (k3 _ h8) (hview _ h8) (fun hB => k6 _ h8 hB h0) fun hB => k7 _ h8 hB h0
  · obtain ⟨B, hB1, hB2, hB3⟩ := (k1 C hC).2.exists_measurable_subset_ae_eq
    refine ⟨B, hB2, hB1, ?_⟩
    rw [measure_congr hB3]
    exact pos_iff_ne_zero.2 (hpos C hC)
  · filter_upwards [F.passes, F.ae_read, F.enters_iff] with y e1 e2 e3 using Fibre.follows e1 e2 e3
  · exact F.recovers hstd hr (h7.mono fun y hy => hy.2) h6 (hE2 p U a)

end IGBlueprint.Lib.N37_4Fin
