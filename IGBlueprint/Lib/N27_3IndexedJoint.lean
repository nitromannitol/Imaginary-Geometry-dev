import IGBlueprint.Lib.N27_3PanelCoverNear
import IGBlueprint.Lib.N27_3InnerDisks
import IGBlueprint.Lib.N27_3ReflectJoint
import IGBlueprint.Lib.N27_3SaveCuts
import IGBlueprint.Lib.N27_3_JointCodes
import IGBlueprint.Lib.N27_3_OwnTests
import IGBlueprint.Lib.N27_3_CollarTest
import IGBlueprint.Lib.N27_3_FollowPrefix
import IGBlueprint.Lib.N27_3_OrientPrefix
import IGBlueprint.Lib.N27_3_IndexedCompletion

/-! Node 27.3: the link of `indexedJoint` and `joint` from the ten pieces. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib

variable {k : ℝ}
variable {Ω : Type} [MeasurableSpace Ω]

theorem panelCover (hk : flowing k) (hc : ChartCodes) (hf : FlatTransition)
    (ho : OwnTests k) (hb : CollarTest)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (L : Set Window) (hl : DiskList V L)
    (R : CutCode → Ω → Store d.U) (M : CutCode → Ω → Fld d.U)
    (hs : ∀ c, Saved d P z h γ c (R c) (M c)) :
    ∃ B : Set (Panel d.U), B.Countable ∧
      ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
        ∀ l r m n T s t, ClearPair V (a 0) (a 1) l r m n →
          s ∈ Ioo l T → T < r → t ∈ Ioo m n → (a 0).firstAt (a 1) T s t →
          ∃ w ∈ B, ∃ u ∈ Ioo l s, ∃ v ∈ Ioo m t, ∃ p q,
            Usable k P (R w.c) (fun y => h y - M w.c y) w x
              (restrictField V (h x)) (a 0) (a 1) u r v n T s t p q := by
  obtain ⟨B,hB,hc'⟩ := panelCoverNear hk hc hf ho hb d P z θ h γ hF V hV L hl R M hs
  refine ⟨B,hB,?_⟩
  filter_upwards [hc'] with x hx
  intro a l r m n T s t hp hs' hT ht hfirst
  obtain ⟨d',hd⟩ := exists_between hs'.1
  obtain ⟨w,hw,u,hu,rest⟩ := hx l r m n T s t hp hs' hT ht hfirst d' hd
  exact ⟨w,hw,u,⟨hu.1,hu.2.trans hd.2⟩,rest⟩

theorem indexedJoint (hk : flowing k) : IndexedJoint k := by
  intro Ω mΩ d P z θ h γ ho E hE V hV hc hn
  letI : IsProbabilityMeasure P := ho.2.2.1
  obtain ⟨L,hL⟩ := innerDisks V hc hn
  obtain ⟨R,M,hS⟩ := saveCuts d P z θ h γ ho
  obtain ⟨B,hB,hcov⟩ := panelCover hk jointCodes reflectJoint (ownTests hk)
    collarTest d P z θ h γ ho V hV L hL R M hS
  letI : Countable B := hB.to_subtype
  have hall := (ae_all_iff (μ := P) (ι := ↥B)).2 (fun w : B =>
    indexedCompletion (P := P) (R := R w.val.c) (Y := fun y => h y - M w.val.c y)
      (hS w.val.c).1 (hS w.val.c).2.2.2.1 hk hE w.val)
  filter_upwards [hcov, hall] with x hx hx'
  intro a l r m n T s t hcl hs hT ht hfirst
  obtain ⟨w,hw,u,hu,v,hv,p,q,huse⟩ := hx l r m n T s t hcl hs hT ht hfirst
  obtain ⟨hg,hC,hr,hac,hsec,hp,hq,he,hpred⟩ := huse
  obtain ⟨H',hE',hS',hJ,hx₁,hx₂⟩ := hx' ⟨w,hw⟩ hg hac hsec
  obtain ⟨h₁,h₂⟩ := hpred H' hS' hJ
  obtain ⟨f,hf,hfa⟩ := followPrefix hp hC.1 hx₁ h₁
  obtain ⟨j,hj,hjb⟩ := followPrefix hq hC.1 hx₂ h₂
  obtain ⟨e,he'⟩ := orientPrefix (h := H') hg hC.1 hC.2.2.2.1 hp hq
    ⟨hu.2,hs.2⟩ hT ⟨hv.2,ht.2⟩ hfirst he hx₁ hx₂ hf hj hfa hjb
  refine ⟨w.g,H',w.C (R w.c x),e,f,j,u,v,hg,hE',hC,?_,hu,hv,hfa,hjb,he'⟩
  exact hr H' hJ

theorem joint (hk : flowing k) : Joint k := by
  intro Ω m d P z θ h γ ho E hE V hV hc hn
  have ht : ChartTypical k (fun g _ => E g) := by
    intro g hg X mX C W _ _ _ _
    obtain ⟨A, hs, hA, hf⟩ := (hE g hg).exists_measurable_mem
    exact ⟨Prod.snd ⁻¹' A, measurable_snd hA, fun _ => hs, fun _ y hy => hf y hy⟩
  filter_upwards [@indexedJoint k hk Ω m d P z θ h γ ho (fun g _ => E g) ht V hV hc hn] with x hx
  intro a l r m' n T s t h₁ h₂ h₃ h₄ h₅
  exact hx l r m' n T s t h₁ h₂ h₃ h₄ h₅

end IGBlueprint.Lib.N27_3
