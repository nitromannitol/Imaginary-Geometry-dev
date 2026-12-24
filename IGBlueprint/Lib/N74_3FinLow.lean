import IGBlueprint.Lib.N74_3FinOne
import Mathlib.Probability.ProductMeasure

/-!
# Node 74.3: the law of the joined path below eight

`uniqStep`: the projected walls determine the law. `symStep`: the half turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (dl)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (ng ng_lifts)

variable {a c a' c' : Passage} {T T' : Set Lens} {l l' : Lens} {K : ℝ}

/-- The lenses with a path through them are countable. -/
theorem joins_countable {b : Lens → Curve} {y : Curve} (h : Joins a c T b y) : T.Countable := by
  obtain ⟨φ,S,H,-⟩ := h
  have g : ∀ l : T, ∃ q : ℚ, (q : ℝ) ∈ φ l '' Ioo 0 1 := fun l => by
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn (H.mono l l.2 i0 i1 one_pos)
    exact ⟨q,intermediate_value_Ioo zero_le_one (H.cont l l.2) ⟨h1,h2⟩⟩
  choose q hq using g
  have hi : Injective q := fun l l' e => Subtype.ext (H.disj l l.2 l' l'.2 ⟨q l,hq l,e ▸ hq l'⟩)
  exact countable_coe_iff.1 hi.countable

theorem ext_mem (b : T → Curve) (l : T) : ext T b l = b l := by
  unfold ext; rw [dite_eq_left l.2]

/-- Renaming of independent chords. -/
theorem fam_equiv (hK : 4 < K) (e : T ≃ T') : (fam K T).map (fun b l' => b (e.symm l')) = fam K T' := by
  have := crl_prob hK
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : T' => crl K) e
  convert h using 2
  funext b l'
  obtain ⟨l,rfl⟩ := e.surjective l'
  rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply,e.symm_apply_apply]

theorem lowUniq (hK : 4 < K) {x : DirectedPair} {ν ν' : Measure Curve} (h : Low K x ν) (h' : Low K x ν') : ν = ν' := by
  have := crl_prob hK
  obtain ⟨a,c,T,ha,hc,hT,hm,hj,rfl⟩ := h
  obtain ⟨a',c',T',ha',hc',hT',hm',hj',rfl⟩ := h'
  obtain ⟨b₀,-,φ,S,R,-⟩ := hj.exists
  obtain ⟨b₀',-,φ',S',R',-⟩ := hj'.exists
  obtain ⟨n,o,o',ea,ec⟩ := lifts_move R.str R'.str ha hc ha' hc'
  have g : ∀ l : T, ∃ l' : T', points l'.1.dom = deck n '' points l.1.dom := fun l => by
    obtain ⟨l',h1,h2⟩ := R'.all _ (lens_move ea ec R.str (R.inc l l.2))
    exact ⟨⟨l',h1⟩,h2⟩
  choose G hG using g
  have hinj : Injective (deck n) := fun x y h => add_right_cancel h
  have hb : Bijective G := by
    constructor
    · intro l₁ l₂ h
      have h1 := (hG l₁).symm.trans ((congrArg (fun l : T' => points l.1.dom) h).trans (hG l₂))
      exact Subtype.ext (R.one _ l₁.2 _ l₂.2 (hinj.image_injective h1))
    · intro l'
      have e1 : a.pos = deck (-n) ∘ a'.pos ∘ o.symm := by
        rw [ea]; funext t; simp [deck_neg]
      have e2 : c.pos = deck (-n) ∘ c'.pos ∘ o'.symm := by
        rw [ec]; funext t; simp [deck_neg]
      obtain ⟨l,h1,h2⟩ := R.all _ (lens_move e1 e2 R'.str (R'.inc l' l'.2))
      refine ⟨⟨l,h1⟩,Subtype.ext (R'.one _ (G _).2 _ l'.2 ?_)⟩
      rw [hG]
      show deck n '' points l.dom = _
      rw [h2]
      show deck n '' (deck (-n) '' points l'.1.dom) = _
      rw [image_image]; simp only [deck_neg',image_id']
  let e : T ≃ T' := Equiv.ofBijective G hb
  have hQ := fam_equiv hK e
  have mR : Measurable fun (b : T → Curve) (l' : T') => b (e.symm l') := Measurable.of_eval fun l' => measurable_pi_apply _
  rw [←hQ] at hj'
  have h1 : ∀ᵐ b ∂fam K T, phys a c T b = phys a' c' T' fun l' => b (e.symm l') := by
    filter_upwards [hj,ae_of_ae_map mR.aemeasurable hj'] with b ⟨y,hy⟩ ⟨y',hy'⟩
    rw [phys_eq hy,phys_eq hy']
    refine joins_move ea ec hT hT' (fun l hl l' hl' h => ?_) hy hy'
    rw [ext_mem b ⟨l,hl⟩,ext_mem _ ⟨l',hl'⟩]
    refine congrArg b ?_
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (R'.one _ hl' _ (G _).2 (h.trans (hG ⟨l,hl⟩).symm))
  rw [Measure.map_congr h1]
  conv_rhs => rw [←hQ]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [hQ]; exact hm') mR.aemeasurable]
  rfl

/-- **The projected walls determine the law.** -/
theorem uniqStep : UniqStep := by
  intro K x ν ν' hK h h'
  rcases lt_or_ge K 8 with h8 | h8
  · exact lowUniq hK (h.1 h8) (h'.1 h8)
  · exact highUniq hK (h.2 h8) (h'.2 h8)

theorem lowSym (hK : narrow K) {x : DirectedPair} {ν : Measure Curve} (h : Low K x ν) : Low K (swapReversed x) (ν.map invertedReverse) := by
  classical
  have := crl_prob hK.1
  obtain ⟨a,c,T,ha,hc,hT,hm,hj,rfl⟩ := h
  obtain ⟨b₀,y₀,hy₀⟩ := hj.exists
  have hcT : Countable T := (joins_countable hy₀).to_subtype
  obtain ⟨φ,S,R,-⟩ := hy₀
  have g : ∀ l : Lens, ∃ r : ℝ, 0 < r ∧ (l ∈ T → (tl r l).scaled) := fun l => by
    by_cases hl : l ∈ T
    · obtain ⟨r,h1,h2⟩ := exists_tl R.str (R.inc l hl)
      exact ⟨r,h1,fun _ => h2⟩
    · exact ⟨1,one_pos,fun h => absurd h hl⟩
  choose r hr hrs using g
  let f : Lens → Lens := fun l => tl (r l) l
  have hf : InjOn f T := fun l hl l' hl' e =>
    R.one l hl l' hl' ((Homeomorph.neg ℂ).injective.image_injective (congrArg (fun l : Lens => points l.dom) e))
  let e : T ≃ f '' T := Equiv.Set.imageOfInjOn f T hf
  have he : ∀ l : T, ((e l : f '' T) : Lens) = f l := fun l => rfl
  let Ψ : (T → Curve) → T → Curve := fun b l => fr (r l) (b l)
  have mΨ : Measurable Ψ := Measurable.of_eval fun l => (meas_fr (hr l)).comp (measurable_pi_apply l)
  have hΨ : (fam K T).map Ψ = fam K T := by
    rw [Measure.infinitePi_map_pi (μ := fun _ : T => crl K) (f := fun l : T => fr (r l)) fun l => meas_fr (hr l)]
    exact congrArg Measure.infinitePi (funext fun l => law_fr hK.1 hK.2.le (hr l))
  let Φ : (T → Curve) → f '' T → Curve := fun b l' => fr (r (e.symm l')) (b (e.symm l'))
  have mΦ : Measurable Φ := Measurable.of_eval fun l' => (measurable_pi_apply (e.symm l')).comp mΨ
  have hΦ : (fam K T).map Φ = fam K (f '' T) := by
    have mR : Measurable fun (b : T → Curve) (l' : f '' T) => b (e.symm l') := Measurable.of_eval fun l' => measurable_pi_apply _
    rw [←fam_equiv hK.1 e]
    conv_rhs => rw [←hΨ]
    rw [Measure.map_map mR mΨ]; rfl
  have hC : ∀ᵐ b ∂fam K T, ∀ l : T, Chd (fr (r l) (b l)) := by
    refine ae_all_iff.2 fun l => ?_
    have h1 : (fam K T).map (fun b => Ψ b l) = crl K := by
      have h2 := Measure.map_map (μ := fam K T) (measurable_pi_apply l) mΨ
      rw [hΨ,Measure.infinitePi_map_eval (μ := fun _ : T => crl K) l] at h2
      exact h2.symm
    have h2 := crl_chd hK
    rw [←h1] at h2
    exact ae_of_ae_map ((measurable_pi_apply l).comp mΨ).aemeasurable h2
  have key : ∀ᵐ b ∂fam K T, Joins (ng c) (ng a) (f '' T) (ext (f '' T) (Φ b)) (invertedReverse (phys a c T b)) := by
    filter_upwards [hj,hC] with b ⟨y,hy⟩ h1
    rw [phys_eq hy]
    obtain ⟨φ,S,H,rfl⟩ := hy
    obtain ⟨φ',H'⟩ := run_turn (B' := ext (f '' T) (Φ b)) H r (fun l _ => hr l) (fun l hl => by rw [ext_mem b ⟨l,hl⟩]; exact h1 ⟨l,hl⟩) fun l hl => by
      have h3 : e.symm ⟨f l,l,hl,rfl⟩ = ⟨l,hl⟩ := by rw [Equiv.symm_apply_eq]; exact Subtype.ext (he ⟨l,hl⟩).symm
      rw [ext_mem b ⟨l,hl⟩]
      refine (ext_mem (Φ b) ⟨f l,l,hl,rfl⟩).trans ?_
      show fr (r (e.symm _)) (b (e.symm _)) = _
      rw [h3]
    exact ⟨φ',_,H',(strip_turn H H').symm⟩
  have mi := N77_2Fin.meas_inv
  have h1 : ∀ᵐ b ∂fam K T, phys (ng c) (ng a) (f '' T) (Φ b) = invertedReverse (phys a c T b) := key.mono fun b h => phys_eq h
  have h3 : AEMeasurable (fun b => phys (ng c) (ng a) (f '' T) (Φ b)) (fam K T) := (mi.comp_aemeasurable hm).congr (h1.mono fun _ h => h.symm)
  have h4 : AEMeasurable (phys (ng c) (ng a) (f '' T)) (fam K (f '' T)) := by
    have hc' : Countable (f '' T) := e.symm.injective.countable
    have := N77_1Fin.aem_of_comp (std_of (fam K T)) mΦ.aemeasurable h3
    rwa [hΦ] at this
  refine ⟨ng c,ng a,f '' T,ng_lifts hc,ng_lifts ha,?_,h4,?_,?_⟩
  · rintro _ ⟨l,hl,rfl⟩; exact hrs l hl
  · have hc' : Countable (f '' T) := e.symm.injective.countable
    rw [←hΦ]
    exact N26_1Fin.ae_push (std_of (fam K T)) mΦ.aemeasurable (q := fun b => ∃ y, Joins (ng c) (ng a) (f '' T) (ext (f '' T) b) y) (key.mono fun b h => ⟨_,h⟩)
  · rw [AEMeasurable.map_map_of_aemeasurable mi.aemeasurable hm]
    conv_rhs => rw [←hΦ]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hΦ]; exact h4) mΦ.aemeasurable]
    exact (Measure.map_congr h1).symm

/-- **The half turn.** -/
theorem symStep : SymStep := fun _ _ _ h4 h8 h => ⟨fun h' => lowSym ⟨h4,h'⟩ (h.1 h'),fun h' => highSym h4 h8 (h.2 h')⟩

end IGBlueprint.Lib.N74_3Fin
