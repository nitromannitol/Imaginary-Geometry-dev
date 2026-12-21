import IGBlueprint.Lib.N28_2SheetLocalLaw
import IGBlueprint.Lib.N28_2HelperSample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- On each fixed buffered sheet and ordinary helper seed, recruit
the genuine full maximal sample by its retained field. The original
field law and all fixed reference typicality tests survive together. -/
theorem recruit_reference_helper {X : Type*} [MeasurableSpace X]
    {p : Seed} (hp : p.good) (hk : p.q < 4) {b : Background} (hb : b.fits p)
    (P : Measure X) [IsProbabilityMeasure P] (h : X → Fld b.U) (hh : Measurable h)
    (hLaw : P.map h = b.law) {V O : Window} {l : Sheet}
    (hV : Greenian V) (hVtop : V ≠ ⊤) (hVConn : IsConnected (points V))
    (hVU : V ≤ b.U) (hOV : insideCompactly O V) (hl : l.«over» V)
    {z : ℂ} (hz : z ∈ points O) (hW : Greenian (around V z))
    (hWtop : around V z ≠ ⊤) (hWConn : IsConnected (points (around V z)))
    (β : ℝ) (B : (V : Window) → (w : ℂ) → ℝ → Set (MaxPair (around V w))) (hB :
      ∀ V w θ, w ∈ points V → Greenian V → IsConnected (points V) →
        ∀ᵐ y ∂maximal (.flow p.q 0 0) (around V w) (fun _ => θ*chi p.q), y ∈ B V w θ) :
    let μ := maximal (.flow p.q 0 0) (around V z) (fun _ => β*chi p.q)
    ∃ Q : Measure (X × MaxPair (around V z)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P ∧ Q.map Prod.snd ≪ μ ∧
      ∀ᵐ x ∂Q, x.2 ∈ B V z β ∧
        moveField O (-z) (-β*chi p.q) x.2.2 = l.field O p (h x.1) := by
  simp only [neg_mul]
  let μ := maximal (.flow p.q 0 0) (around V z) (fun _ => β*chi p.q)
  let F := moveField V (-z) (-(β*chi p.q))
  have hOV' : O ≤ V := fun x hx => hOV.2 (subset_closure hx)
  have hOU := hOV'.trans hVU
  have hzV := hOV' hz
  have hχ : flowing p.q := ⟨hp.1,hk⟩
  have hSampler := reference_helper_sample hV hVtop hVConn hzV hW hWtop hWConn (β := β) hχ
  letI : IsProbabilityMeasure μ := hSampler.1
  let H := fun x => l.field O p (h x)
  let G := fun y : MaxPair (around V z) => moveField O (-z) (-(β*chi p.q)) y.2
  have hH : Measurable H :=
    ((N25_2.measurable_add_fld (regular O (l.insertion p))).comp
      (N25_2.measurable_restrictField hOU)).comp hh
  have hFull : HasLawOn μ (fun y : MaxPair (around V z) => F y.2) (gffLaw V (fun _ => 0)) := by
    simpa only [Background.law,Background.proper,if_neg hVtop,neg_mul] using hSampler.2.2.1
  have hF : Measurable F := by
    rw [show F = (fun g => SupercriticalConformalCovariance.ZBConformal.distPullback
      (around_translate_bij hVtop z) (g - regular (around V z) (fun _ => β*chi p.q))) from
        funext (moveField_translate_formula hVtop z (β*chi p.q))]
    exact (SupercriticalConformalCovariance.ZBConformal.measurable_distPullback _).comp
      (N25_2.measurable_sub_fld _)
  have hG_eq : G = (restrictField O : Fld V → Fld O) ∘ F ∘ Prod.snd := by
    funext y
    exact (restrict_helper_move hVtop hOV' z (β*chi p.q) y.2).symm
  have hG : Measurable G := by
    rw [hG_eq]
    exact (N25_2.measurable_restrictField hOV').comp (hF.comp measurable_snd)
  have hG_law : μ.map G = (gffLaw V (fun _ => 0)).map (restrictField (U := V) O) := by
    rw [hG_eq,← Measure.map_map (N25_2.measurable_restrictField hOV') (hF.comp measurable_snd)]
    exact congrArg (Measure.map (restrictField (U := V) O)) hFull.2
  have hH_law : P.map H = b.law.map (l.field O p) := by
    change P.map ((l.field O p) ∘ h) = _
    rw [← Measure.map_map ((N25_2.measurable_add_fld (regular O (l.insertion p))).comp
      (N25_2.measurable_restrictField hOU)) hh,hLaw]
  have hac : P.map H ≪ μ.map G := by
    rw [hH_law,hG_law]
    exact sheet_local_ac hp hb hV ⟨z,hz⟩ hVU hOV hl
  obtain ⟨Q,hQ,hfst,hsnd,hmatch⟩ := lift_maximal_helper_ac (ordinary_seed_calibration hχ).1
    ⟨hW,hWConn,by simpa only [sub_self] using (around_translate_bij hVtop z).2.mapsTo hzV,
      hWtop,fun _ _ => InnerProductSpace.harmonicAt_const _⟩ hH hG hac
  have htyp : ∀ᵐ y ∂μ, y ∈ B V z β := hB V z β hzV hV hVConn
  have htypQ := ae_of_ae_map measurable_snd.aemeasurable (hsnd.ae_le htyp)
  exact ⟨Q,hQ,hfst,hsnd,htypQ.and hmatch⟩

end IGBlueprint.Lib.N28_2
