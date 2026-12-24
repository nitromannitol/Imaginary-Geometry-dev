import IGBlueprint.Lib.N11_4Rdd2Defs
import IGBlueprint.Lib.N11_4Rdd2Can
import IGBlueprint.Lib.N11_4Rdd2Fac

/-! # Node 11.4, `RedrawFor AdmUsed`: one copy

`pack_of_tied`: for one copy at one height, tied to two junctions, the data of the four parts give the reference law of the
label, the kernel of the missing ends and the good set. The log factor of the departure is replaced by its good version
(`canon`), so that the walks of the test need no good set. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke

/-- The pack of a copy. -/
abbrev CPack := Pack Walks WalkEnds Curve OutsideAux Curve Curve Curve Curve Ends

section mono
variable {A : Scheme} {C : Copy A} {p : Profile} {k L D : ℝ} {J₀ J₁ : Junction} {D₀ D₁ M M' : ℝ}

theorem DepHolds.mono {Q : DepData} (h : DepHolds Q C p k L D J₀ D₀ M) (hM : 0 < M) (hle : M ≤ M') :
    DepHolds Q C p k L D J₀ D₀ M' :=
  ⟨h.finBase, fun z => (h.bdd z).trans hle, h.mass,
    fun w hw => (h.low w hw).mono fun _ hq => (one_div_le_one_div_of_le hM hle).trans hq, h.adm, h.law⟩

theorem MidHolds.mono {Q : MidData} (h : MidHolds Q C p k L D J₀ J₁ D₀ D₁ M) (hle : M ≤ M') :
    MidHolds Q C p k L D J₀ J₁ D₀ D₁ M' := ⟨fun z => (h.bdd z).trans hle, h.law, h.full⟩

theorem ArrHolds.mono {Q : ArrData} (h : ArrHolds Q C p k L D J₀ J₁ D₀ D₁ M) (hM : 0 < M) (hle : M ≤ M') :
    ArrHolds Q C p k L D J₀ J₁ D₀ D₁ M' :=
  ⟨fun z => (h.bdd z).trans hle, h.mass, fun w hw => (h.law w hw).mono fun _ hu => hu.mono fun _ hm =>
    ⟨hm.1, (one_div_le_one_div_of_le hM hle).trans hm.2.1, hm.2.2⟩⟩

end mono

theorem meas_glue (J₀ : Junction) (D₀ : ℝ) : Measurable (glue J₀ D₀) :=
  CurveMeas.measurable_join.comp (((meas_zoom _ _).comp measurable_fst).prodMk measurable_snd)

theorem meas_outs {J₀ J₁ : Junction} (hv : (box₀ J₀).box.valid) (D₀ D₁ : ℝ) : Measurable (outs J₀ J₁ D₀ D₁) := by
  refine measurable_pi_iff.2 fun e => ?_
  cases e with
  | bottom => exact (meas_zoom _ _).comp ((N11_3Fin.meas_toV hv).comp measurable_fst)
  | top =>
    have h : Measurable fun c : Curve => c.part 1 0 := CurveMeas.measurable_part.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    exact h.comp ((meas_zoom _ _).comp measurable_snd)

/-- What the pack of a copy gives. -/
structure Serves {A : Scheme} (X : CPack) (C : Copy A) (p : Profile) (k L D M : ℝ) : Prop where
  hK : X.K = M
  ha : X.a = 1/M
  law : ∀ w ∈ C.wTest p L D,
    AEMeasurable (midEnds C L D) ((p.redraw k (shields w)).restrict (C.mTest L D true false)) ∧
    ((p.redraw k (shields w)).restrict (C.mTest L D true false)).map (midEnds C L D) =
      X.BB (recEnds C p L D w).1 ⊗ₘ X.L.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left ∧
    ∀ᵐ Y ∂X.BB (recEnds C p L D w).1, (recEnds C p L D w, Y) ∈ X.T

theorem pack_of_tied {A : Scheme} {C : Copy A} {p : Profile} {k L D : ℝ} {J₀ J₁ : Junction} {D₀ D₁ M : ℝ} (hM : 0 < M)
    (hv : (box₀ J₀).box.valid) {Q₁ : DepData} {Q₂ : MidData} {Q₃ : ArrData} {Q₄ : JoinData}
    (H₁ : DepHolds Q₁ C p k L D J₀ D₀ M) (H₂ : MidHolds Q₂ C p k L D J₀ J₁ D₀ D₁ M)
    (H₃ : ArrHolds Q₃ C p k L D J₀ J₁ D₀ D₁ M) (H₄ : ∀ w ∈ live C p k L D, JoinHolds Q₄ C p k L D J₀ J₁ D₀ D₁ w)
    (hrec : MeasurableSet (recEnds C p L D '' C.wTest p L D)) {V : Set Walks} (mV : MeasurableSet V)
    (hV : ∀ w ∈ C.wTest p L D, (w ∈ live C p k L D ↔ (recEnds C p L D w).1 ∈ V)) :
    ∃ X : CPack, Serves X C p k L D M ∧ ∀ R ε : ℝ, 0 ≤ ε → DepNear Q₁ C p k L D J₀ R ε → MidNear Q₂ C p L D J₀ D₀ R ε →
      ArrNear Q₃ C p L D J₀ D₀ R ε → JoinNear Q₄ C L D R →
      ∀ (z t : Output) (b : WalkEnds), ((z.1, b), z.2) ∈ X.T → ((t.1, b), t.2) ∈ X.T → C.matchEnds p L D R z t →
        tv (X.L ((z.1, b), z.2)) (X.L ((t.1, b), t.2)) ≤ Real.exp (3 * M) * |3 * ε| := by
  have fb := H₁.finBase
  set β : Measure Curve := (box₀ J₀).base k with hβ
  set ν : Kernel Rec BoxRecord := (Kernel.const Rec β) ⊗ₖ Q₁.E with hν
  have νe : ∀ s, ν s = β ⊗ₘ Q₁.E.comap (Prod.mk s) measurable_prodMk_left := fun s => by
    rw [hν, Kernel.compProd_apply_eq_compProd_sectR]; rfl
  obtain ⟨d, dm, db, de, dn⟩ := canon ν Q₁.g Q₁.meas hM H₁.bdd
  let X : CPack :=
    { β := β, finβ := fb, E₁ := Q₁.E, fin₁ := Q₁.fin, g₁ := d, R := Q₂.R, finR := Q₂.fin, g₂ := Q₂.g, T₂ := Q₂.T,
      E₃ := Q₃.E, fin₃ := Q₃.fin, g₃ := Q₃.g, T₃ := Q₃.T, fO := BoxData.frontOf, cr := (box₀ J₀).box.crossing,
      gl := glue J₀ D₀, ps := Q₄.ps, en := outs J₀ J₁ D₀ D₁, Ch := Q₄.Ch, Y₀ := Q₄.Y,
      Sg := recEnds C p L D '' C.wTest p L D ∩ Prod.fst ⁻¹' V, V := V, K := M, a := 1/M,
      m₁ := dm, m₂ := Q₂.meas, m₃ := Q₃.meas, mT₂ := Q₂.measT, mT₃ := Q₃.measT, mO := N11_3Fin.meas_frontOf,
      mcr := N11_3Fin.meas_crossing hv, mgl := meas_glue J₀ D₀, mps := Q₄.meas, men := meas_outs hv D₀ D₁,
      mCh := Q₄.measCh, mY := Q₄.measY, mS := hrec.inter (mV.preimage measurable_fst), mV := mV,
      b₁ := db, b₂ := H₂.bdd, b₃ := H₃.bdd, one₁ := H₁.mass, one₃ := H₃.mass }
  have apos : 0 < X.a := one_div_pos.2 hM
  refine ⟨X, ⟨rfl, rfl, fun w hw => ?_⟩, ?_⟩
  · by_cases hl : w ∈ live C p k L D
    swap
    · have h0 : (p.redraw k (shields w)).restrict (C.mTest L D true false) = 0 := by
        rw [Measure.restrict_eq_zero]
        by_contra hn
        exact hl ⟨hw, hn⟩
      have hVn : (recEnds C p L D w).1 ∉ X.V := fun h => hl ((hV w hw).2 h)
      rw [h0, X.BB_out hVn]
      exact ⟨aemeasurable_zero_measure, by simp, by simp⟩
    have hVi : (recEnds C p L D w).1 ∈ X.V := (hV w hw).1 hl
    obtain ⟨read, meas, md, ar, fmd, far, emd, ear, law⟩ := H₄ w hl
    have front := H₁.law w hl
    have sf : SFinite (frLaw k p J₀ D₀ w) := by rw [front]; unfold weight; infer_instance
    have tru : X.Tru (recEnds C p L D w) (frLaw k p J₀ D₀ w) md ar := by
      refine ⟨⟨⟨w, hw, rfl⟩, hVi⟩, (H₁.adm w hl).mono fun x hx => hx.1, H₁.low w hl, ?_, ?_, ?_, ?_, ?_⟩
      · refine front.trans ?_
        unfold weight
        congr 1
        refine withDensity_congr_ae ?_
        have := de (recEnds C p L D w)
        rw [νe] at this
        filter_upwards [this] with x hx
        show ENNReal.ofReal (Real.exp (Q₁.g (recEnds C p L D w, x))) = ENNReal.ofReal (Real.exp (d (recEnds C p L D w, x)))
        rw [hx]
      · filter_upwards [emd, H₂.law w hl] with u h1 h2
        rw [h1, h2]; rfl
      · filter_upwards [emd, H₂.law w hl, H₂.full w hl] with u h1 h2 h3
        rw [h1, h2]
        exact (withDensity_absolutelyContinuous _ _).ae_le h3
      · filter_upwards [emd, H₃.law w hl, ear] with u h1 h2 h3
        rw [h1]
        filter_upwards [h2, h3] with m h2 h3
        exact ⟨h2.1, h2.2.1, by rw [h3, h2.2.2]; rfl⟩
      · filter_upwards [emd, read] with u h1 h2
        rw [h1]; exact h2
    exact ⟨meas, law.trans (tru.law apos hVi), tru.full apos⟩
  · intro R ε hε n₁ n₂ n₃ n₄ z t b hz ht hm
    obtain ⟨⟨w, hw, ew⟩, hzV⟩ := hz.1
    obtain ⟨⟨w', hw', ew'⟩, htV⟩ := ht.1
    have ew1 : recEnds C p L D w = (z.1, b) := ew
    have ew1' : recEnds C p L D w' = (t.1, b) := ew'
    have hl : w ∈ live C p k L D := (hV w hw).2 (by rw [ew1]; exact hzV)
    have hl' : w' ∈ live C p k L D := (hV w' hw').2 (by rw [ew1']; exact htV)
    have hyz : glue J₀ D₀ (Q₄.ps z.2) = z.2 := hz.2.2.1
    have hyt : glue J₀ D₀ (Q₄.ps t.2) = t.2 := ht.2.2.1
    have hq : (Q₄.ps z.2).1 = (Q₄.ps t.2).1 := n₄ _ hz.2.1 _ ht.2.1 fun e => (hm e).2.2.2
    have key : ∀ s s' : Rec, recEnds C p L D w = s → recEnds C p L D w' = s' → s.2 = s'.2 →
        matchWalks C p L D R s.1 s'.1 → (∀ q, Q₁.E (s, q) = Q₁.E (s', q)) ∧
          ∀ᵐ x ∂(box₀ J₀).base k ⊗ₘ Q₁.E.comap (Prod.mk s) measurable_prodMk_left, |Q₁.g (s, x) - Q₁.g (s', x)| ≤ ε := by
      rintro _ _ rfl rfl h1 h2
      exact n₁ w hl w' hl' h1 h2
    have hd := key _ _ ew1 ew1' rfl fun e => ⟨(hm e).1, (hm e).2.1, (hm e).2.2.1⟩
    have hν' : ν (z.1, b) = ν (t.1, b) := by
      rw [νe, νe]
      congr 1
      ext q : 1
      exact hd.1 q
    have hmm : ∀ u, (box₀ J₀).box.crossing u = (Q₄.ps z.2).1 → C.matchEnds p L D R
        (z.1, glue J₀ D₀ ((box₀ J₀).box.crossing u, (Q₄.ps z.2).2))
        (t.1, glue J₀ D₀ ((box₀ J₀).box.crossing u, (Q₄.ps t.2).2)) := by
      intro u hu
      have e1 : glue J₀ D₀ ((box₀ J₀).box.crossing u, (Q₄.ps z.2).2) = z.2 := by rw [hu]; exact hyz
      have e2 : glue J₀ D₀ ((box₀ J₀).box.crossing u, (Q₄.ps t.2).2) = t.2 := by rw [hu, hq]; exact hyt
      rw [e1, e2]
      exact hm
    refine X.near hz ht hq hd.1 (dn _ _ ε hε hν' (by rw [νe]; exact hd.2)) (fun u hu h1 h2 => ?_) apos fun u hu h1 h2 => ?_
    · exact n₂ z.1 t.1 b u _ _ h1 h2 (hmm u hu)
    · have hu' : (box₀ J₀).box.crossing u = (Q₄.ps z.2).1 := hu
      have h := n₃ z.1 t.1 b u _ _ h1 h2 (hmm u hu)
      have e1 : ((box₀ J₀).box.crossing u, (Q₄.ps z.2).2) = Q₄.ps z.2 := by rw [hu']
      have e2 : ((box₀ J₀).box.crossing u, (Q₄.ps t.2).2) = Q₄.ps t.2 := by rw [hu', hq]
      rw [e1, e2] at h
      exact h

end IGBlueprint.Lib.N11_4Rdd2
