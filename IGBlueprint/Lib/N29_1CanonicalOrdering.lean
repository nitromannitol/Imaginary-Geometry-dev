import IGBlueprint.Lib.N29_1ContactReduction
import IGBlueprint.Lib.N29_1DirectedStationarity
import IGBlueprint.Lib.N29_1OrderedAssembly
import IGBlueprint.Lib.N29_1RationalTransfer
import IGBlueprint.Lib.N29_1StationaryEval
import IGBlueprint.Lib.N29_2CanonicalPair
import IGBlueprint.Lib.N29_2PointwiseCovariance
import IGBlueprint.Lib.N29_2CanonicalSandwich

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- Translating both directed paths preserves containment on one closed side. -/
theorem closedSide_translate {f b F B : ℝ → ℂ} (hf : ProperLine f) (hF : ProperLine F) {w : ℂ}
    (hfr : range F = (fun z => z+w) '' range f) (hbr : ∀ t, B t = b t+w)
    (hside : range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f)) :
    range B ⊆ closure (upSet F) ∨ range B ⊆ closure (downSet F) := by
  have h (S T : Set ℂ) (hST : ∀ z ∈ S, z+w ∈ T) (hs : range b ⊆ closure S) : range B ⊆ closure T := by
    rintro _ ⟨t,rfl⟩
    rw [hbr]
    apply closure_mono (image_subset_iff.2 hST)
    exact image_closure_subset_closure_image (continuous_id.add continuous_const) ⟨b t,hs (mem_range_self t),rfl⟩
  exact hside.imp (h _ _ fun z hz => (sides_translate hf hF hfr z).1.2 hz)
    (h _ _ fun z hz => (sides_translate hf hF hfr z).2.2 hz)

/-- The sample's arbitrary common real field section cancels from both side comparisons.
All stationarity work is on the canonical field quotient, with its own probability law. -/
theorem ae_closed_sides_of_canonical_covariance {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : conicPair p P θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hprop : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → ProperLine (F y).tipLog → ProperLine (L y))
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (htrans : let d := (θ 1 - θ 0)*p.σ
      ∀ᵐ y ∂wpField p.r, ∃ w : ℂ, w.re = -Real.log 2 ∧
        (∀ t, L (dyadicField p y) t = L y (t+Real.log 2)+w) ∧
        (∀ t, deck (angleOffset p d (dyadicField p y)) (L ((dyadicField p y).raise d) t) =
          deck (angleOffset p d y) (L (y.raise d) (t+Real.log 2))+w)) :
    ∀ᵐ x ∂P, ∀ i j : ℤ,
      range (sheets p (θ 1) (γ x 1) j).pos ⊆ closure (upSet (sheets p (θ 0) (γ x 0) i).pos) ∨
      range (sheets p (θ 1) (γ x 1) j).pos ⊆ closure (downSet (sheets p (θ 0) (γ x 0) i).pos) := by
  let d := (θ 1-θ 0)*p.σ
  let H := fun x => moveField ⊤ 0 (θ 0*p.σ) (h x)
  let Y := fun x => reduceField p.r (H x)
  let G := fun y : WPField p.r => deck (angleOffset p d y) ∘ L (y.raise d)
  let A := fun i x => sheets p (θ 0) (γ x 0) i
  let B := fun j x => sheets p (θ 1) (γ x 1) j
  let f := fun (i : ℤ) y => deck i ∘ L y
  let b := fun (j : ℤ) y => deck j ∘ G y
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and ((ae_logProps hp hq).and (ae_continuous_tipLog hp hq))
  have hr := N21_2.seed_r_pos hp
  have hwp : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI := hwp.1
  have hL : ∀ᵐ y ∂wpField p.r, ProperLine (L y) := by
    filter_upwards [ae_planeVersion_of_property hp hF hreg] with y hy
    exact hprop y hy.1 hy.2.1.ne ⟨hy.2.2,injective_tipLog hy.2.1 hy.2.2,
      tendsto_re_tipLog_atBot hy.2.1,tendsto_re_tipLog_atTop hy.2.1⟩
  have hLr : ∀ᵐ y ∂wpField p.r, ProperLine (L (y.raise d)) := by
    apply ae_of_ae_map (measurable_modField_raise hr d).aemeasurable (p := fun y => ProperLine (L y))
    rwa [wpField_map_raise hp d]
  have hfc (i : ℤ) : ∀ᵐ y ∂wpField p.r, ProperLine (f i y) := hL.mono fun y hy => properLine_deck hy i
  have hbc (j : ℤ) : ∀ᵐ y ∂wpField p.r, ProperLine (b j y) := hLr.mono fun y hy =>
    properLine_deck (properLine_deck hy _) _
  have hfcm (i : ℤ) (t : ℝ) : Measurable fun y => f i y t := (hLm t).add measurable_const
  have hGm (t : ℝ) : Measurable fun y => G y t := by
    have hk := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp (measurable_angleOffset hp d)
    exact ((hLm t).comp (measurable_modField_raise hr d)).add ((hk.const_mul _).mul_const _)
  have hbcm (j : ℤ) (t : ℝ) : Measurable fun y => b j y t := (hGm t).add measurable_const
  have hline := ae_isLine' hp hq hg
  have hno := ae_no_shared_and_no_runAlong hp hq hg hF hInv ha hb hc
  have hR := ae_localRule_all_contacts hp hq hg
  have hsample := ae_canonical_pair_readout hp hg hF L hread (hreg.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hread' : ∀ᵐ x ∂P, ∃ w : ℂ, (∀ i t, (A i x).pos t = f i (Y x) t+w) ∧
      (∀ j t, (B j x).pos t = b j (Y x) t+w) := by
    filter_upwards [hsample] with x hx
    let m := ⌊H x (unitTest ⊤) / p.r⌋
    change (A 0 x).pos = deck m ∘ L (Y x) ∧ (B 0 x).pos = deck m ∘ G (Y x) ∧ _ at hx
    refine ⟨(fullTurn : ℂ)*m*Complex.I,fun i t => ?_,fun j t => ?_⟩
    · have he : (A i x).pos = deck i ∘ (A 0 x).pos := by
        funext t; simp [A,sheets,Passage.logLine,Function.comp_def,deck]
      rw [he,hx.1]
      simp [f,Function.comp_def,deck]
      ring
    · have he : (B j x).pos = deck j ∘ (B 0 x).pos := by
        funext t; simp [B,sheets,Passage.logLine,Function.comp_def,deck]
      rw [he,hx.2.1]
      simp [b,Function.comp_def,deck]
      ring
  have hD : MeasurePreserving (dyadicField p) (wpField p.r) (wpField p.r) :=
    ⟨N24_5.measurable_inChart_scale hr two_ne_zero _,wpField_map_dyadic hp hInv⟩
  have hclosed (i j : ℤ) : ∀ᵐ y ∂wpField p.r,
      range (b j y) ⊆ closure (upSet (f i y)) ∨ range (b j y) ⊆ closure (downSet (f i y)) := by
    have hAi : ∀ᵐ x ∂P, ProperLine (A i x).pos := hline.mono fun x hx => properLine_of_isLine (hx 0 (θ 0) i)
    have hBj : ∀ᵐ x ∂P, Continuous (B j x).pos := hline.mono fun x hx => (hx 1 (θ 1) j).2.1
    have hoff (x : Ω) : (B j x).offset-(A i x).offset = (-θ 1*p.σ-j*p.r)-(-θ 0*p.σ-i*p.r) := rfl
    have hnin : ∀ᵐ x ∂P, ∀ s t, ¬ ((A i x).project 0).sameIn ((B j x).project 0) s t := by
      filter_upwards [hno,hline] with x hx hl s t hsm
      obtain ⟨u,hu,v,hv,hus,hvt,he⟩ := hsm
      apply hx.1
      apply (sharedAny_project_decks i j).1
      -- The frozen pieces are unchanged by projection's time domain.
      refine ⟨u,hu,s,?_,v,hv,t,?_,hus,hvt.ne,he⟩
      · change s ∈ (Passage.logLine ⊤ (γ x 0) p (θ 0) i).I; rw [(hl 0 (θ 0) i).1]; trivial
      · change t ∈ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).I; rw [(hl 1 (θ 1) j).1]; trivial
    have hdir := ae_uniform_switch_direction hAi hBj (Eventually.of_forall hoff)
      (hR.mono fun _ hx s t => hx i j s t) hnin
    have htr : ∀ᵐ x ∂P, ∃ w : ℂ, (∀ t, (A i x).pos t = f i (Y x) t+w) ∧
        (∀ t, (B j x).pos t = b j (Y x) t+w) := hread'.mono fun _ ⟨w,ha,hb⟩ => ⟨w,ha i,hb j⟩
    obtain ⟨harc,hdir'⟩ := ae_stationary_inputs_of_observations hY (fun q => hfcm i q) (fun q => hbcm j q)
      (hfc i) ((hbc j).mono fun _ hy => hy.cont) hAi hBj htr (hno.mono fun _ hx => hx.2 i j) hdir
    have htr' : ∀ᵐ y ∂wpField p.r, ∃ (w : ℂ) (c : ℝ), w.re = -Real.log 2 ∧
        range (f i (dyadicField p y)) = (fun z => z+w) '' range (f i y) ∧
        ∀ t, b j (dyadicField p y) t = b j y (t+c)+w := by
      filter_upwards [htrans] with y ⟨w,hw,hl,hg⟩
      refine ⟨w,Real.log 2,hw,?_,?_⟩
      · have ht (t : ℝ) : f i (dyadicField p y) t = f i y (t+Real.log 2)+w := by
          simp only [f,Function.comp_apply,hl,deck]; ring
        ext z
        constructor
        · rintro ⟨t,rfl⟩; exact ⟨f i y (t+Real.log 2),mem_range_self _,(ht t).symm⟩
        · rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t-Real.log 2,by rw [ht,sub_add_cancel]⟩
      · intro t
        have he : G (dyadicField p y) t = G y (t+Real.log 2)+w := hg t
        change deck j (G (dyadicField p y) t) = deck j (G y (t+Real.log 2)) + w
        rw [he]
        simp only [deck]; ring
    exact ae_oneSided_of_stationary_ae_eval hD (hfc i) ((hbc j).mono fun _ h => h.cont) harc
      (fun q => hfcm i q) (hbcm j) hdir' (neg_ne_zero.2 (ne_of_gt (Real.log_pos (by norm_num)))) htr'
  have hclosedY : ∀ᵐ x ∂P, ∀ i j : ℤ,
      range (b j (Y x)) ⊆ closure (upSet (f i (Y x))) ∨ range (b j (Y x)) ⊆ closure (downSet (f i (Y x))) := by
    apply ae_of_ae_map hY.1 (p := fun y => ∀ i j : ℤ, range (b j y) ⊆ closure (upSet (f i y)) ∨
      range (b j y) ⊆ closure (downSet (f i y)))
    rw [hY.2]
    exact ae_all_iff.2 fun i => ae_all_iff.2 fun j => hclosed i j
  have hfY : ∀ᵐ x ∂P, ∀ i : ℤ, ProperLine (f i (Y x)) := by
    apply ae_of_ae_map hY.1 (p := fun y => ∀ i : ℤ, ProperLine (f i y))
    rw [hY.2]
    exact ae_all_iff.2 hfc
  filter_upwards [hclosedY,hfY,hread',hline] with x hx hf' ⟨w,ha',hb'⟩ hl
  intro i j
  have hfr : range (A i x).pos = (fun z => z+w) '' range (f i (Y x)) := by
    rw [← range_comp]; exact congrArg range (funext (ha' i))
  exact closedSide_translate (hf' i) (properLine_of_isLine (hl 0 (θ 0) i)) hfr (hb' j) (hx i j)

end IGBlueprint.Lib.N29_1
