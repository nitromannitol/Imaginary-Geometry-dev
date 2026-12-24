import IGBlueprint.Lib.N27_5FinKer
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 78.1: one reader of the flow ray for all boundary data

The ordinary flow ray in the half-plane `{Im w > -1}`, stopped at the exit from a compact window `V`, is a measurable
function of the field in a larger compact window `O`, and the SAME function serves for every harmonic mean
(`exists_reader`). For the zero mean this is node 28.3 (the ray is a function of the field) with the locality of node 25.1.
For the others it follows since the local laws of the pair (field on `O`, stopped ray) are equivalent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_KerFin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N27_3K8 (RefAe upper_Q lower_Q ray_local Ob)
open IGBlueprint.Lib.N28_2Fin (around_maps maps_around measurable_moveField move_back_self)

/-- The half-plane seen from a seed at height one. -/
def W0 : Window := around hWin Complex.I

/-- A variable whose events are all known from `G` is a function of `G`. -/
theorem factor_com {Ω F E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {P : Measure Ω} {G : Ω → F} (hG : Measurable G) {C : Ω → E}
    (hC : Measurable[Com (observed G) P] C) : ∃ Φ : F → E, Measurable Φ ∧ ∀ᵐ x ∂P, C x = Φ (G x) := by
  have he := measurableEmbedding_embeddingReal E
  have h1 : AEStronglyMeasurable[observed G] (fun x => embeddingReal E (C x)) P :=
    aesm_of_com hG.comap_le (he.measurable.comp hC)
  obtain ⟨g, hg, hgC⟩ := h1
  have h2 : Measurable[MeasurableSpace.comap G inferInstance] g := hg.measurable
  obtain ⟨ψ, hψ, rfl⟩ := h2.exists_eq_measurable_comp
  obtain ⟨r, hr, hri⟩ := he.exists_measurable_extend measurable_id (fun _ => ‹Nonempty E›)
  refine ⟨r ∘ ψ, hr.comp hψ, ?_⟩
  filter_upwards [hgC] with x hx
  show C x = r (ψ (G x))
  have h3 : embeddingReal E (C x) = ψ (G x) := hx
  rw [← h3]
  exact (congrFun hri (C x)).symm

/-- An event whose indicator is a function of the information is known. -/
theorem known_of_cp {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (_hL : L ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A)
    (h : AEStronglyMeasurable[L] (cp mΩ P A) P) : Known P L A := by
  have h1 : cp mΩ P A = A.indicator fun _ => (1 : ℝ) :=
    condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator hA) (ind_int hA)
  rw [h1] at h
  obtain ⟨g, hg, hgA⟩ := h
  refine ⟨g ⁻¹' {1}, hg.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [hgA] with x hx
  show x ∈ A ↔ g x = 1
  rw [← hx]
  by_cases hxA : x ∈ A <;> simp [hxA]

theorem zero_valid : (⟨fun _ => 0, ∅⟩ : Steps).valid := by
  intro y _
  exact Eventually.of_forall fun _ => rfl

theorem fld_back {O : Window} (z : ℂ) (c : ℝ) (g : Fld O) :
    moveField O (-z) (-c) (moveField (around O z) z c g) = g := move_back_self g

/-- The stopped ray of a version is a function of the field in the outer window. -/
theorem version_reads {p : Seed} (hp : p.good) {b : Steps} [IsProbabilityMeasure b.law]
    (hfit : (Background.proper hWin b.mean).fits p) {V O' : Window} (hO : O' ≤ hWin)
    (hob : Ob (.proper hWin b.mean) Complex.I V O') {F : HField → Ray} (hF : Measurable F)
    (hs : RaySample (.proper hWin b.mean) p b.law Complex.I 0 id F)
    (hrg : ∀ᵐ x ∂b.law, Rg p (around hWin Complex.I) (F x)) {S : Ray → PlaneRay} (hS : Measurable S)
    (hSe : ∀ᵐ x ∂b.law, Ray.stop (around hWin Complex.I) V (F x) = S (F x)) :
    ∃ Φ : Fld O' → RayPath, Measurable Φ ∧ ∀ᵐ h ∂b.law, rayCode (S (F h)) = Φ (restrictField O' h) := by
  have hCm : Measurable fun h : HField => rayCode (S (F h)) := measurable_rayCode.comp (hS.comp hF)
  have hCe : ∀ᵐ x ∂b.law, rayCode (S (F x)) = rayCode (Ray.stop (around hWin Complex.I) V (F x)) :=
    hSe.mono fun x hx => congrArg rayCode hx.symm
  have hid : b.law.map id = (Background.proper hWin b.mean).law := by
    have h : (Background.proper hWin b.mean).law = b.law := ite_eq_right N25_6Fin.hWin_ne_top
    rw [Measure.map_id, h]
  refine factor_com (N25_2.measurable_restrictField hO) (C := fun h => rayCode (S (F h))) fun D hD => ?_
  have h := ray_local (b := .proper hWin b.mean) (P := b.law) (h := id) (V := V) (O := O') (θ := 0) (γ := F)
    hp hfit measurable_id hid hs hrg hob hCm hCe hD
  have e : observed (id : HField → HField) = (inferInstance : MeasurableSpace HField) := MeasurableSpace.comap_id
  have h' : AEStronglyMeasurable[observed (restrictField (U := hWin) O')]
      (cp (inferInstance : MeasurableSpace HField) b.law ((fun h => rayCode (S (F h))) ⁻¹' D)) b.law := e ▸ h
  exact known_of_cp (N25_2.measurable_restrictField hO).comap_le (hCm hD) h'

/-- **One reader for all proper means.** -/
theorem exists_reader {k : ℝ} (hk : flowing k) {V : Window} (hV : exitWindow V W0) :
    ∃ (O : Window) (Φ : Fld O → RayPath), O ≤ W0 ∧ Measurable Φ ∧
      ∀ m : ℂ → ℝ, properData W0 m →
        ∀ᵐ x ∂exitJoint (.flow k 0 0) m V W0, rayCode x.1 = Φ (restrictField O x.2) := by
  set p : Seed := .flow k 0 0 with hpdef
  have hp : p.good := N25_6Fin.good_flow hk
  set b : Steps := ⟨fun _ => 0, ∅⟩ with hbdef
  have hb : b.valid := zero_valid
  have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
  obtain ⟨F, hver⟩ : ∃ F, HalfVersion k 0 b Complex.I F := ⟨_, N43_2Fin.version hk hb hI⟩
  have hPr : IsProbabilityMeasure b.law := N43_2Fin.isProb_law hk hb
  have hfit : (Background.proper hWin b.mean).fits p := N43_1Fin.half_fits hb
  set c : ℝ := 0 * p.σ with hc
  set m₀ : ℂ → ℝ := fun w => b.mean (w + Complex.I) + c with hm₀
  have hprop : properData W0 m₀ := by
    have h := N25_6Fin.proper_steps hb hI
    have e : m₀ = fun w => b.mean (w + Complex.I) := by
      funext w; rw [hm₀, hc]; ring
    rw [e]; exact h
  obtain ⟨O₁, hO₁, hVO₁⟩ := exists_outer hprop hV
  -- the outer window, seen in the half-plane
  set O' : Window := around O₁ (-Complex.I) with hO'
  have hOH : insideCompactly O' hWin := by
    have h := N43_1Fin.inside_around (z := -Complex.I) hO₁.2.2
    refine ⟨h.1, h.2.trans fun w hw => ?_⟩
    have h1 : w + -Complex.I ∈ points W0 := mem_around.1 hw
    have h2 := mem_around.1 h1
    rwa [neg_add_cancel_right] at h2
  have hpts : points (around O' Complex.I) = points O₁ := by
    ext w
    rw [mem_around, mem_around, add_neg_cancel_right]
  have hVO : insideCompactly V (around O' Complex.I) := ⟨hVO₁.1, by rw [hpts]; exact hVO₁.2⟩
  have hOW : insideCompactly (around O' Complex.I) W0 := N43_1Fin.inside_around hOH
  have hO'le : O' ≤ hWin := subset_closure.trans hOH.2
  have hob : Ob (.proper hWin b.mean) Complex.I V O' :=
    ⟨mem_around.2 (by rw [add_neg_cancel]; exact hO₁.1), hV.1, hV.2.1, hVO, hOH⟩
  have hs : RaySample (.proper hWin b.mean) p b.law Complex.I 0 id F := hver.2
  have hrg := N43_1Fin.ae_rg_one hp hfit hs
  obtain ⟨S, hS, hSe⟩ := aemeasurable_stop hrg hV.1 hV.2.2
  obtain ⟨Φ', hΦ', hCe⟩ := version_reads hp hfit hO'le hob hver.1 hs hrg hS hSe
  set O : Window := around O' Complex.I with hOdef
  have hOle : O ≤ W0 := subset_closure.trans hOW.2
  have mb : Measurable (moveField O' (-Complex.I) (-c) : Fld O → Fld O') := measurable_moveField maps_around
  have mr : Measurable fun x : ExitPair W0 => restrictField O x.2 :=
    (N25_2.measurable_restrictField hOle).comp measurable_snd
  set Φ : Fld O → RayPath := fun g => Φ' (moveField O' (-Complex.I) (-c) g) with hΦ
  have hΦm : Measurable Φ := hΦ'.comp mb
  -- the zero mean
  have hbase : ∀ᵐ x ∂exitJoint p m₀ V W0, rayCode x.1 = Φ (restrictField O x.2) := by
    obtain ⟨-, -, hlaw⟩ := hs
    have hlaw' : HasLawOn b.law (fun h => (F h, moveField W0 Complex.I c h)) (maximal p W0 m₀) := by
      have h := (ite_eq_right N25_6Fin.hWin_ne_top ▸ hlaw : HasLawOn b.law _ _)
      exact h
    have hst := law_stop (exitLaws_of n22_1_of hp hprop) hlaw' hV
    rw [← hst.2]
    refine (ae_map_iff hst.1 (measurableSet_eq_fun (measurable_rayCode.comp measurable_fst) (hΦm.comp mr))).2 ?_
    filter_upwards [hSe, hCe] with h h1 h2
    show rayCode (Ray.stop W0 V (F h)) = Φ' (moveField O' (-Complex.I) (-c) (restrictField O (moveField W0 Complex.I c h)))
    have h3 : restrictField O (moveField W0 Complex.I c h) = moveField O Complex.I c (restrictField O' h) :=
      N43_1Fin.restrict_move hO'le Complex.I c h
    rw [h3, fld_back, ← h2]
    exact congrArg rayCode h1
  refine ⟨O, Φ, hOle, hΦm, fun m hm => ?_⟩
  -- all proper means
  let R : Fld O → PlaneRay → Prop := fun g e => rayCode e = Φ g
  obtain ⟨T, M₁, S₁⟩ := exists_setup hp hm hV.1 hOW hVO
  obtain ⟨T', M₁', S₁'⟩ := exists_setup hp hprop hV.1 hOW hVO
  have h1 : RefAe p V O R := by
    refine lower_Q S₁' (S₁'.of_law (R := fun y => R (restrictField O y.2) y.1) ?_)
    rw [eq_exitJoint (uniqueExit p hp _ _ hprop V hV) S₁'.prescription]
    exact hbase
  have h2 : ∀ᵐ y ∂S₁.law, R (restrictField O y.2) y.1 := S₁.ae_law (upper_Q S₁ h1)
  rwa [eq_exitJoint (uniqueExit p hp _ _ hm V hV) S₁.prescription] at h2

end IGBlueprint.Lib.N78_KerFin
