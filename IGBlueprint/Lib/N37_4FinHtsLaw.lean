import IGBlueprint.Lib.N37_4FinHtsVal
import IGBlueprint.Lib.N37_4FinHtsArc
import IGBlueprint.Lib.N37_4FinHtsGeo
import IGBlueprint.Lib.N37_4FinTipRun

/-!
# Node 37.4, heights at a tip: the values of the mean given the stopped part

`tip_vals`: for almost every sample with a free tip, the mean of the field given the stopped part has at the banks of the second ray, at each
fresh rational time before the tip, the values of the exterior mean of the plane ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive encR decR)
open IGBlueprint.Lib.N37_2Fin (Nice)
open IGBlueprint.Lib.N29_7Fin (Psi)
open IGBlueprint.Lib.N27_6Fin (cc)

variable {p : Seed} {U C : Window} {a : Ray} {S : PrefixStop} {J : Measure (MaxPair U)} {D₀ : Window → SlitFace}
  {G : (C : Window) → Fld C → Response} {m : ℂ → ℝ} {c₀ : ℝ} {q : Ray} {T : ℝ} {e : PlaneRay}

/-- The residuals of a field against the grounded means of the stages. -/
def StgN (p : Seed) (U : Window) (m : ℂ → ℝ) (x : Ray × Fld U) : Prop := ∀ (s : ℚ) (n : ℕ), (s : ℝ) < Ray.endTime U x.1 n → ∃ M : Fld U,
  (x.1 n).grounded p m s M ∧ ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ (x.1 n).trace s) r (cc ((x.1 n).trace s) a) →
    Nice r (pullAdd (hCap r) (cc ((x.1 n).trace s) a) (fun _ => 0) (x.2 - M))

theorem rel_of_stage (hCU : C ≤ U) {h : Fld U} (hs : StgN p U m (q, moveField U 0 c₀ h)) : Rel p U C m c₀ T q (restrictField C h) := by
  intro s n _ hn
  obtain ⟨N, h1, h2⟩ := hs s n hn
  exact ⟨N, h1, fun a r hr hb hm => nice_part hCU hb.2.1 hb.2.2.1 hm (h2 a r hr hb)⟩

/-- The rest of the face is off the ray up to the tip. -/
theorem rm_off (h : Fine U q) (m : Mate U q T e) (hT : T ∈ Ray.inFace U q C) (h0 : (0 : ℂ) ∉ points C) :
    Disjoint (points (Rm C (Bt U C q T))) (e.trace T) := by
  refine disjoint_left.2 fun z h1 hzt => ?_
  rw [points_rm] at h1
  have hz0 : z ≠ 0 := fun h2 => h0 (h2 ▸ h1.1)
  rcases hzt with h2 | ⟨u, hu, h2⟩
  · exact hz0 h2
  · exact h1.2 ((bt_iff h hT hz0 h1.1).2 ⟨u, hu, by rw [m.eta h hu]; exact h2⟩)

/-- **The values for one sample.** -/
theorem vals_one (hU : properData U m) (hCU : C ≤ U) (h : Fine U q) (hpl : N27_6Fin.Plane U q) (h0 : (0 : ℂ) ∉ points C)
    (hT : T ∈ Ray.inFace U q C) {P : Measure (Reply C)} [IsProbabilityMeasure P] {M : Fld C} (hM : MeanAt C (Bt U C q T) P M)
    (hR : ∀ᵐ x ∂P, Rel p U C m c₀ T q x.2) {s : ℚ} (hs : (s : ℝ) < T) (me : Mate U q T e) (hf : ∀ u < (s : ℝ), e.η u ≠ e.η s) :
    StgVal p e s (points (Rm C (Bt U C q T))) fun z => hvalue M z + c₀ := by
  intro θ ρ hρ hm
  have hadm : LQGMetric.ZBAdmissible C := InteractingSLE.GFF.zbAdmissible_mono hCU hU.1.2
  have hch : ∀ φ : Test C, ∫ x : Reply C, cis (x.2 φ) ∂P = charGaussian (M φ) (greenCov (points (Rm C (Bt U C q T))) φ φ) := fun φ => by
    have h1 := hM.1.2.2 φ
    rw [condExp_bot] at h1
    exact h1.exists.choose_spec
  have h7 : ∀ᵐ x ∂P, ∀ (s : ℚ) (n : ℕ) (a r : ℚ), bankChart (points (Rm C (Bt U C q T))) r (cc ((q n).trace s) a) →
      Nice r (pullAdd (hCap r) (cc ((q n).trace s) a) (fun _ => 0) (x.2 - M)) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun r => N27_6Fin.ae_imp fun hf =>
      N27_6Fin.char_nice (X := Prod.snd) hadm measurable_snd (rm_le C _) hch hf
  obtain ⟨x, h8, h9⟩ := (hR.and h7).exists
  obtain ⟨hg, hrep⟩ := harm_rep (Rm C (Bt U C q T)).isOpen (rm_le C _) hM.2
  have hsA : (s : ℝ) ∈ Alive U q := low_alive me.live hs.le
  obtain ⟨e', he', hc⟩ := hpl s hsA
  have hF : ∀ t ≤ (s : ℝ), e.tipLog t = e'.tipLog t := fun t ht => by
    rw [← me.pos t (ht.trans hs.le), N27_6Fin.log_clock h.walks hsA hc ht]
  obtain ⟨h1, hi, hUe⟩ := same_tip me.ln.fine he' hF
  have hP : Psi e s = Psi e' s := by funext y; unfold Psi; rw [hi]
  rw [extMean_same h1 hUe (same_X me.ln.fine he' hF hf) p, hP]
  rw [hP] at hm
  refine path_val hU h (rm_le C _) hCU hg hrep h8 h9 hs.le he' hsA hc ((rm_off h me hT h0).mono_right ?_) hρ hm
  rw [← h1]
  exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hs.le))

section Fibre

variable (h : Fib p U a J) (F : Fibre p U a D₀ J G) (hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h) (hC : Face U a C)
  (hS : S.Valid)
include h F hr hC hS

/-- **The residuals given the stopped part.** -/
theorem tip_res {K : Curve → Measure (Reply C)} (hK : Given (tipLaw S (J.map (zOf G C))) (tipPart S) id K)
    (hst : ∀ᵐ y ∂J, StgN p U m (y.1, moveField U 0 c₀ y.2)) :
    ∀ᵐ y ∂J, Ev U C S y.1 → IsProbabilityMeasure (K (tipPart S (zOf G C y))) ∧
      ∀ᵐ x ∂K (tipPart S (zOf G C y)), Rel p U C m c₀ (Tt U C S y.1) y.1 x.2 := by
  have := F.prob
  have hD := F.dec
  obtain ⟨i, hok⟩ := ae_tok h F
  have hZ := measurable_zOf F hr hC
  have hW := measurable_wOt (C := C) hr
  have hτ := measurable_tipPart (C := C) hS
  have hRs := measurable_rs (C := C) hS
  have : Nonempty (Reply C) := ⟨(default, 0)⟩
  have : Countable (Oth U a C) := by
    have := (faces_countable U a).to_subtype
    exact Function.Injective.countable (f := fun V : Oth U a C => (⟨V.1, V.2.1⟩ : {C : Window | Face U a C})) fun V W h => Subtype.ext (Subtype.mk.inj h)
  have hprob : ∀ᵐ y ∂J, zOf G C y ∈ Rs S C → IsProbabilityMeasure (K (tipPart S (zOf G C y))) :=
    ae_of_ae_map hZ.aemeasurable ((ae_restrict_iff' hRs).1 (ae_of_ae_map hτ.aemeasurable hK.2.2.2.1))
  have h1 := fib_drop (J := J) h.std hZ hW (indep_zw F hr hC) hRs (measurable_wo F) hτ hK (ψ := fun x : Reply C => x.2) measurable_snd
    (Q := fun c w f => ∃ y : MaxPair U, TOk p U a D₀ G i y ∧ Ev U C S y.1 ∧ tipPart S (zOf G C y) = c ∧ wOt U a C y = w ∧
      Rel p U C m c₀ (Tt U C S y.1) y.1 f) (by
    filter_upwards [hok, hst] with y hy h2 h3 h4
    exact ⟨y, hy, (hy.ev_iff hD hC hS).2 ⟨h3, h4⟩, rfl, rfl, rel_of_stage hC.le h2⟩)
  filter_upwards [h1, hok, hprob] with y h2 hy h5 hE
  obtain ⟨h3, h4⟩ := (hy.ev_iff hD hC hS).1 hE
  refine ⟨h5 h3, (h2 h3 h4).mono fun x hx => ?_⟩
  obtain ⟨y', hy', hE', e1, e2, hRel⟩ := hx
  have hyy := hy'.ft_inj hD hC h.opn hS hy hE' hE e1 e2
  rw [Ft_ev hE, Ft_ev hE'] at hyy
  have e3 : Tt U C S y'.1 = Tt U C S y.1 := congrArg (fun z => z.2.1) hyy
  have e4 := congrArg (fun z => z.2.2) hyy
  simp only [e3] at e4 hRel
  exact hRel.trans hy'.gd.fine hy.gd.fine (hy'.gd.code hy.gd e4)

/-- **The values of the mean given the stopped part.** -/
theorem tip_vals (hU : properData U m) (h0 : (0 : ℂ) ∉ points C) {K : Curve → Measure (Reply C)}
    (hK : Given (tipLaw S (J.map (zOf G C))) (tipPart S) id K) (hst : ∀ᵐ y ∂J, StgN p U m (y.1, moveField U 0 c₀ y.2))
    (hpl : ∀ᵐ y ∂J, N27_6Fin.Plane U y.1) :
    ∀ᵐ y ∂J, Ev U C S y.1 → ∀ M : Fld C, MeanAt C (tipPart S (zOf G C y)) (K (tipPart S (zOf G C y))) M → ∀ s : ℚ, (s : ℝ) < Tt U C S y.1 →
      ∀ e, Mate U y.1 (Tt U C S y.1) e → (∀ u < (s : ℝ), e.η u ≠ e.η s) →
        StgVal p e s (points (Rm C (Bt U C y.1 (Tt U C S y.1)))) fun z => hvalue M z + c₀ := by
  obtain ⟨i, hok⟩ := ae_tok h F
  filter_upwards [tip_res h F hr hC hS hK hst, hok, hpl] with y h1 hy h2 hE M hM s hs e me hf
  obtain ⟨h3, h4⟩ := h1 hE
  rw [hy.tip_eq hC hS hE] at hM h3 h4
  exact vals_one hU hC.le hy.gd.fine h2 h0 (Tt_hit hy.gd.fine hS hE).1 hM h4 hs me hf

end Fibre

end IGBlueprint.Lib.N37_4Fin
