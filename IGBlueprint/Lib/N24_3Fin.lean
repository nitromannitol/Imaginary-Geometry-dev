import IGBlueprint.Lib.N24_3FinPath
import IGBlueprint.S24Coordinate

/-! # Node 24.3 from node 22.1

The exit law in the window `B` of `U`, pushed by the chart, satisfies the exit prescription of the
image window (`push_prescr`), so by the uniqueness in 22.1 it is the exit law there (`law_img`). The
coupling of the two exit laws is the graph of the chart map, and one regular conditional law of the
stopped trace given the local field modulo the period serves both sides. Only the existence and
uniqueness clause of 22.1 is used (`n24_3_core`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- Existence and uniqueness of the exit law, the first clause of 22.1. -/
def OneExit (p : Seed) : Prop :=
  ∀ (U : Window) (m : ℂ → ℝ), properData U m → ∀ V, exitWindow V U → ∃! J' : Measure (ExitPair U), ExitPrescription p m V J'

theorem joint_spec {p : Seed} (hO : OneExit p) {U B : Window} {m : ℂ → ℝ} (hm : properData U m) (hB : exitWindow B U) :
    ExitPrescription p m B (exitJoint p m B U) ∧ ∀ J', ExitPrescription p m B J' → J' = exitJoint p m B U := by
  obtain ⟨J,hJ,hu⟩ := hO U m hm B hB
  have h1 : ExitPrescription p m B (exitJoint p m B U) := Classical.epsilon_spec (p := fun J : Measure (ExitPair U) => ExitPrescription p m B J) ⟨J,hJ⟩
  exact ⟨h1,fun J' h2 => (hu _ h2).trans (hu _ h1).symm⟩

section
variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window}
  (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} {m₀ : ℂ → ℝ}

/-- **The image of the exit law is the exit law of the image.** -/
theorem law_img (hp : Flat p) (hO : OneExit p) (hm : properData U m₀) :
    exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V = (exitJoint p m₀ B U).map (push X p.σ) := by
  obtain ⟨h1,h2⟩ := joint_spec hO hm X.exB
  exact ((joint_spec hO (img_data X.S.c hm p.σ) (img_exit X.S.c X.exB)).2 _ (push_prescr X hp h1 h2 hm)).symm

include X in
/-- The coupling. -/
theorem pair_img (hp : Flat p) (hO : OneExit p) (hm : properData U m₀) :
    ∃ P : Measure (ExitPair U × ExitPair V),
      Coupling P (exitJoint p m₀ B U) (exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V) ∧
      (∀ᵐ x ∂P, x.2.2 = fldI V g a p.σ x.1.2 ∧ x.2.1.exitPath (win (f '' points B)) = (x.1.1.exitPath B).map (atInfinity f)) ∧
      Recovers P (fun x => x.1.1) (fun x => x.2.1) ∧ Recovers P (fun x => x.2.1) (fun x => x.1.1) := by
  have hE := (joint_spec hO hm X.exB).1
  rw [law_img X hp hO hm]
  set J := exitJoint p m₀ B U
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hΦ := push_meas X p.σ
  have hG : Measurable fun x : ExitPair U => (x,push X p.σ x) := measurable_id.prodMk hΦ
  have hgood : ∀ᵐ z ∂J.map (fun x => (x,push X p.σ x)), z.1.1 ∈ Good ∧ z.2.1 ∈ Good := by
    refine (ae_map_iff hG.aemeasurable (((measurable_fst.comp measurable_fst) measurableSet_good).inter
      ((measurable_fst.comp measurable_snd) measurableSet_good))).2 ?_
    filter_upwards [hJ] with x hx
    refine ⟨hx.good,?_⟩
    show imgM X x.1 ∈ Good
    rw [imgM_eq X hx]; exact img_good X.S (emb_of X hx) hx.good
  have key : ∀ {q : ExitPair U × ExitPair V → Prop}, (∀ᵐ x ∂J, q (x,push X p.σ x)) → ∀ᵐ z ∂J.map (fun x => (x,push X p.σ x)), q z :=
    fun hq => ae_map_of_ae' hG (stdAe_pair (ae_good hJ)) (stdAe_two hgood) hq
  refine ⟨J.map fun x => (x,push X p.σ x),⟨?_,?_⟩,key ?_,⟨(measurable_fst.comp measurable_fst).aemeasurable,imgM X,imgM_meas X,key ?_⟩,
    ⟨(measurable_fst.comp measurable_snd).aemeasurable,imgM X.symm,imgM_meas X.symm,key ?_⟩⟩
  · rw [Measure.map_map measurable_fst hG]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd hG]; rfl
  · filter_upwards [hJ] with x hx
    refine ⟨rfl,?_⟩
    show (imgM X x.1).exitPath _ = _
    rw [imgM_eq X hx]; exact path_img X hx
  · exact Eventually.of_forall fun x => rfl
  · filter_upwards [hJ] with x hx
    show imgM X.symm (imgM X x.1) = x.1
    rw [imgM_eq X hx,imgM_eq X.symm (adm_ray X hx)]
    exact ray_inv X hx

include X in
/-- The common conditional law. -/
theorem kernel_img (hp : Flat p) (hO : OneExit p) (hm : properData U m₀) {r : ℝ} (hr : 0 < r) {Q : Window} (hQ : exitWindow Q U) :
    ∃ K : ModField (win (f '' points Q)) r → Measure Curve,
      Given (exitJoint p m₀ B U) (fun x => (reduceField r (restrictField Q x.2)).inChart (win (f '' points Q)) g (fun z => -p.σ*a z))
        (fun x => (x.1.exitPath B).map (atInfinity f)) K ∧
      Given (exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V) (fun x => reduceField r (restrictField (win (f '' points Q)) x.2))
        (fun x => x.1.exitPath (win (f '' points B))) K := by
  have hE := (joint_spec hO hm X.exB).1
  have hE' := (joint_spec hO (img_data X.S.c hm p.σ) (img_exit X.S.c X.exB)).1
  have hQU := le_of_inside hQ.2.2
  have hQV := img_le X.S.c hQU
  have hQb := img_bij X.S.c hQU
  have h0' : (0:ℂ) ∈ points (win (f '' points Q)) := (img_exit X.S.c hQ).1
  have hlaw := law_img X hp hO hm
  set J := exitJoint p m₀ B U
  set L := exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V
  have := hE.1.1
  have := hE'.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hL : ∀ᵐ x ∂L, Adm p (win (f '' points B)) x.1 := hE'.2.1
  have hΦ := push_meas X p.σ
  let F : ExitPair V → ModField (win (f '' points Q)) r := fun y => reduceField r (restrictField (win (f '' points Q)) y.2)
  let G : ExitPair V → Curve := fun y => exitCurve (win (f '' points B)) y.1
  have hF : Measurable F := (N21_2Fin.measurable_reduce r).comp ((N21_2Fin.measurable_restrict hQV).comp measurable_snd)
  have hG : Measurable G := (measurable_exitCurve _).comp measurable_fst
  have hGe : ∀ᵐ y ∂L, G y = y.1.exitPath (win (f '' points B)) := hL.mono fun y hy => exitCurve_eq _ (starts_adm hy)
  have hdis : L.map (fun y => (F y,G y)) = (L.map F) ⊗ₘ condDistrib G F L := (compProd_map_condDistrib hF.aemeasurable hG.aemeasurable).symm
  -- the data on the first space
  have hF1 : (fun x : ExitPair U => (reduceField r (restrictField Q x.2)).inChart (win (f '' points Q)) g (fun z => -p.σ*a z)) =
      F ∘ push X p.σ := funext fun x => inChart_restrict X.S.c hr hQU hQV hQb hQ.1 h0' p.σ x.2
  have hG1 : (fun x : ExitPair U => (x.1.exitPath B).map (atInfinity f)) =ᵐ[J] G ∘ push X p.σ := by
    filter_upwards [hJ] with x hx
    show _ = exitCurve _ (imgM X x.1)
    rw [imgM_eq X hx,exitCurve_eq _ (starts_adm (adm_ray X hx))]
    exact (path_img X hx).symm
  refine ⟨condDistrib G F L,given_of_law ?_ ⟨_,hG.comp hΦ,hG1⟩ _ ?_,given_of_law hF.aemeasurable ⟨G,hG,hGe.mono fun _ h => h.symm⟩ _ ?_⟩
  · rw [hF1]; exact (hF.comp hΦ).aemeasurable
  · rw [hF1]
    refine (Measure.map_congr (g := (fun y => (F y,G y)) ∘ push X p.σ) (hG1.mono fun x hx => Prod.ext (congrFun hF1 x) hx)).trans ?_
    rw [← Measure.map_map (hF.prodMk hG) hΦ,← Measure.map_map hF hΦ,← hlaw]
    exact hdis
  · rw [← hdis]
    exact Measure.map_congr (hGe.mono fun y hy => Prod.ext rfl hy.symm)

end

/-- **Node 24.3 from existence and uniqueness of the exit law.** -/
theorem n24_3_core (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ) (hk : flowing k) (hO : OneExit (Seed.flow k 0 0))
    (hc : c.good) (hm : properData c.U m) :
    ∀ B, exitWindow B c.U → c.pair k m B ∧ ∀ O, exitWindow O c.U → insideCompactly B O → c.localKernel k m B O := by
  intro B hB
  have hch := ch_of_good hc hm.2.2.1
  obtain ⟨C,O',h,C',O'',h',S,h1,h2⟩ := exists_setup hch hB.2.2.1 hB.2.2.2
  have X : Ctx c.U c.V c.f c.g c.a C O' h C' O'' h' B := ⟨S,hB,h1,h2⟩
  have hp := flat_flow hk.1
  have hr : 0 < period k := by
    have h3 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
    have h4 : Real.sqrt k < 2 := by rw [Real.sqrt_lt' two_pos]; linarith [hk.2]
    have h5 : 0 < chi k := by
      show 0 < 2/Real.sqrt k - Real.sqrt k/2
      rw [sub_pos,lt_div_iff₀ h3]; nlinarith
    unfold period; positivity
  exact ⟨pair_img X hp hO hm,fun O hO' _ => kernel_img X hp hO hm hr hO'⟩

/-- **Node 24.3 from node 22.1.** The hypothesis is the frozen statement of `IGBlueprint.n22_1`; the
conclusion is the frozen statement of `IGBlueprint.n24_3`. -/
theorem n24_3_of
    (h22_1 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
      (∀ V, exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
      (∃ V, Exhausts U V) ∧
      (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
      (PlaneGraph p → ProperGraph p U m)) :
    ∀ (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ), flowing k → c.good → properData c.U m →
      ∀ B, exitWindow B c.U → c.pair k m B ∧ ∀ O, exitWindow O c.U → insideCompactly B O → c.localKernel k m B O := by
  intro c k m hk hc hm
  refine n24_3_core c k m hk (fun U m' hU V hV => ((h22_1 (Seed.flow k 0 0) U m' ?_ hU).1 V hV).1) hc hm
  refine ⟨hk.1,?_⟩
  show -2 < 2-k+fullTurn*0/lam k
  rw [mul_zero,zero_div,add_zero]; linarith [hk.2]

end IGBlueprint.Lib.N24_3Fin
