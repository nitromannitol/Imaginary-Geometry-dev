import IGBlueprint.Lib.N78_2WordAbs
import IGBlueprint.Lib.N16_1FinClock
import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N72_2FinFrh

/-!
# Node 78.1, `corr_cell`: two boundary lines with another target are one stopped curve

`turned_path`: for words which correspond under `z ↦ z/(z+1)`, the line of the field and the line of the field read in the new coordinate, stopped at one closed
set, are one curve in the two coordinates. This is `QWord.law_turned` before the laws are taken. The charts of `QWord.follow` are `cay` and `cay ∘ mob 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin (Turned through)
open IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N6_3Nest

/-! ### Curves under injective maps -/

theorem through_congr {c : Curve} {A B : Set Sph} (h : ∀ x ∈ c.trace, x ∈ A ↔ x ∈ B) : c.through A = c.through B := by
  have e : {t ∈ unitInterval | c.run t ∈ A} = {t ∈ unitInterval | c.run t ∈ B} := by
    ext t
    exact and_congr_right fun ht => h _ (mem_image_of_mem _ ht)
  rw [Curve.through, Curve.through, Curve.firstTime, Curve.firstTime, e]

theorem map_map' {f g : SphereMap} (hf : Continuous f) (hg : Continuous g) (c : Curve) : (c.map f).map g = c.map (g ∘ f) :=
  N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hf.continuousOn (mapsTo_univ _ _) hg.continuousOn

theorem map_cancel {f g : SphereMap} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, g (f x) = x) (c : Curve) : (c.map f).map g = c := by
  rw [map_map' hf hg, show g ∘ f = id from funext h]
  exact N72_2Fin.map_id' c

theorem trace_map' {f : SphereMap} (hf : Continuous f) (c : Curve) : (c.map f).trace = f '' c.trace :=
  (N7_4Fin.map_facts' (c := c) (f := f) hf.continuousOn).2.2

/-! ### The map `z ↦ z/(1+vz)` -/

theorem ex_ex (x : Sph) : exchange (exchange x) = x := N3_2.exchange_exchange x

theorem tr_tr (a : ℂ) (x : Sph) : translate (-a) (translate a x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + a + -a) = pt z; rw [add_neg_cancel_right]

theorem mob_inv (v : ℝ) (x : Sph) : N16_1Fin.mob (-v) (N16_1Fin.mob v x) = x := by
  unfold N16_1Fin.mob
  rw [ex_ex]
  have h := tr_tr (-(v : ℂ)) (exchange x)
  rw [Complex.ofReal_neg, h, ex_ex]

theorem mob_inv' (v : ℝ) (x : Sph) : N16_1Fin.mob v (N16_1Fin.mob (-v) x) = x := by
  have h := mob_inv (-v) x
  rwa [neg_neg] at h

theorem mob_inj (v : ℝ) : Function.Injective (N16_1Fin.mob v) := Function.LeftInverse.injective (mob_inv v)

theorem mob_pt {v : ℝ} {z : ℂ} (h : 1 + (v : ℂ) * z ≠ 0) : N16_1Fin.mob v (pt z) = pt (z / (1 + v * z)) := by
  unfold N16_1Fin.mob
  by_cases hz : z = 0
  · subst hz
    rw [N6_3.exchange_zero]
    show exchange pole = _
    rw [N6_3.exchange_pole]; simp
  · rw [N6_3.exchange_pt hz]
    show exchange (pt (-z⁻¹ + -(v : ℂ))) = _
    have h1 : -z⁻¹ + -(v : ℂ) ≠ 0 := fun h0 => h (by
      have : -(z⁻¹ + (v : ℂ)) * z = 0 := by rw [neg_add]; exact mul_eq_zero_of_left h0 z
      rw [neg_mul, add_mul, inv_mul_cancel₀ hz, neg_eq_zero] at this
      exact this)
    rw [N6_3.exchange_pt h1]
    congr 1
    have e : -z⁻¹ + -(v : ℂ) = -((1 + v * z) / z) := by field_simp; ring
    rw [e, inv_neg, neg_neg, inv_div]

theorem mob_up (v : ℝ) : MapsTo (N16_1Fin.mob v) (closure half) (closure half) := by
  refine (show MapsTo (N16_1Fin.mob v) half half from ?_).closure (N16_1Fin.continuous_mob v)
  rintro _ ⟨z, hz, rfl⟩
  have hz : 0 < z.im := hz
  have h : 1 + (v : ℂ) * z ≠ 0 := by
    intro h0
    rcases eq_or_ne v 0 with rfl | hv
    · simp at h0
    · have := congrArg Complex.im h0
      simp at this
      exact this.elim hv hz.ne'
  rw [mob_pt h]
  refine ⟨_, ?_, rfl⟩
  show 0 < (z / (1 + v * z)).im
  have e : z / (1 + (v : ℂ) * z) = ((1 : ℝ) : ℂ) * z / ((v : ℂ) * z + 1) := by rw [Complex.ofReal_one, one_mul, add_comm]
  rw [e, QAbs.mob_im, one_mul]
  exact div_pos hz (Complex.normSq_pos.2 (by rwa [add_comm]))

/-! ### A chart of the closed half plane which misses the pole -/

/-- `z ↦ -1/(z + i)`. -/
def cay : SphereMap := exchange ∘ translate Complex.I

theorem cay_cont : Continuous cay := N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _)

def cayInv : SphereMap := translate (-Complex.I) ∘ exchange

theorem cayInv_cont : Continuous cayInv := (N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange

theorem cay_inv (x : Sph) : cayInv (cay x) = x := by
  show translate _ (exchange (exchange _)) = _
  rw [ex_ex, tr_tr]

theorem cay_inj : Function.Injective cay := Function.LeftInverse.injective cay_inv

theorem cay_low : cay (pt (-Complex.I)) = pole := by
  show exchange (pt (-Complex.I + Complex.I)) = pole
  rw [neg_add_cancel, N6_3.exchange_zero]

theorem low_not : pt (-Complex.I) ∉ closure half := fun h => by
  rcases N15_8Fin.closure_cases h with h | h | ⟨x, h⟩
  · exact OnePoint.coe_ne_infty _ h
  · obtain ⟨z, hz, h⟩ := h
    have hz : 0 < z.im := hz
    rw [QAbs.pt_inj h] at hz
    norm_num at hz
  · have := congrArg Complex.im (QAbs.pt_inj h)
    norm_num at this

theorem cay_pole {u : Sph} (hu : u ∈ closure half) : cay u ≠ pole := fun h =>
  low_not (cay_inj (h.trans cay_low.symm) ▸ hu)

/-! ### The two stopped lines -/

variable {k : ℝ} {w v : Word} {S : Set Sph}

/-- Where the line ends. -/
theorem end_in (hk : flowing k) (hw : w.ready) (hp : pole ∈ S) (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → realPt (s.sign * r) ∈ S) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ c.run 1 ∈ S := by
  filter_upwards [N5_2.ae_chordal_simple_ready hk hw, N8_3Fin.ae_finish ⟨hk.1, hk.2.le⟩ hw] with c hs hf
  refine ⟨hs, ?_⟩
  change c.finish ∈ S
  by_cases h : c.finish = pole
  · rw [h]; exact hp
  obtain ⟨z, hz, him, hb⟩ := hf h
  have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
  have hzp : c.finish = realPt z.re := by rw [hz]; show pt z = pt (z.re : ℂ); rw [hzr]
  rw [hzp]
  rcases hb with ⟨h0', h⟩ | ⟨h0', h⟩
  · have h' := hbad .right z.re h0' (by rw [N5_1End.cum_right_eq w hw.1]; exact h)
    simpa [Side.sign] using h'
  · have hc : w.cum .left (-z.re) = InteractingSLE.Theorem14.SB.Vq.wL w.xL w.ρL z.re := by
      have h4 : w.cum .left (-z.re) = ∑ i : Fin w.left.length, if |w.xL i| ≤ -z.re then w.ρL i else 0 := rfl
      rw [h4, ← Finset.sum_filter]
      unfold InteractingSLE.Theorem14.SB.Vq.wL
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [abs_of_nonpos (hw.1.2.1 i), neg_le_neg_iff]
    have h' := hbad .left (-z.re) (by linarith) (hc ▸ h)
    simpa [Side.sign] using h'

/-- **The two stopped lines are one curve**, for the target `1`. -/
theorem turned_path (hk : flowing k) (hw : w.ready) (hv : v.ready) (h : Turned k w v) (hS : IsClosed S) (hp : pole ∈ S) (h0 : pt 0 ∉ S)
    (hfar : ∀ t : ℝ, 1 ≤ t → realPt t ∈ S) (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → realPt (s.sign * r) ∈ S) :
    ∀ᵐ g ∂w.field k, (graphPath k w g).through S =
      ((graphPath k v (N15_8Fin.through 1 1 (chi k) g)).through (N16_1Fin.mob 1 ⁻¹' S)).map (N16_1Fin.mob 1) := by
  have hk0 : 0 < k := hk.1
  obtain ⟨hmw, hlw⟩ := N9_4Fin.field_chord (w := w) hk0 hw.1
  obtain ⟨hmv, hlv⟩ := N9_4Fin.field_chord (w := v) hk0 hv.1
  have hT : AEMeasurable (N15_8Fin.through 1 1 (chi k)) (w.field k) := (N15_8Fin.measurable_through _).aemeasurable
  have he : ∀ᵐ g ∂w.field k, (graphPath k w g).Simple ∧ (graphPath k w g).run 1 ∈ S := by
    have := end_in hk hw hp hbad
    rw [← hlw] at this
    exact ae_of_ae_map hmw.aemeasurable this
  have hd : ∀ᵐ g ∂w.field k, (graphPath k v (N15_8Fin.through 1 1 (chi k) g)).Simple := by
    have := N5_2.ae_chordal_simple_ready hk hv
    rw [← hlv, ← N15_8Fin.turned_law h] at this
    exact ae_of_ae_map hT (ae_of_ae_map hmv.aemeasurable this)
  have hmc := N16_1Fin.continuous_mob 1
  have hE : IsClosed (cay '' S) := (hS.isCompact.image cay_cont).isClosed
  filter_upwards [he, hd, target_steps hk0 (local41 hk0) hw hv h] with g hg hg' hs
  set e := graphPath k w g
  set d := graphPath k v (N15_8Fin.through 1 1 (chi k) g)
  have key := QWord.follow (ψ := cay) (ψ' := cay ∘ N16_1Fin.mob 1) (E := cay '' S) (e := e) (d := d) cay_cont.continuousOn cay_inj.injOn
    (fun u hu => cay_pole hu) (hE.union isClosed_singleton) (fun h => h0 (cay_inj.mem_set_image.1 h)) (fun t ht => mem_image_of_mem _ (hfar t ht))
    (mem_image_of_mem _ hp) (cay_cont.comp hmc).continuousOn (cay_inj.comp (mob_inj 1)).injOn (fun u hu => cay_pole (mob_up 1 hu))
    (fun z hz him => ?_) hs.1.1 hs.2.1.1 hs.1.2 hs.2.1.2 (mem_image_of_mem _ hg.2) hg.1 hg' hs.2.2
  · have eS : cay '' S ∪ {pole} = cay '' (S ∪ {pt (-Complex.I)}) := by rw [image_union, image_singleton, cay_low]
    have cS : IsClosed (S ∪ {pt (-Complex.I)}) := hS.union isClosed_singleton
    have ePre : S ∪ {pt (-Complex.I)} = N16_1Fin.mob 1 '' (N16_1Fin.mob 1 ⁻¹' (S ∪ {pt (-Complex.I)})) :=
      (image_preimage_eq _ fun x => ⟨_, mob_inv' 1 x⟩).symm
    rw [eS, N4_1.through_map_injective cay_cont cay_inj cS, ← map_map' hmc cay_cont, N4_1.through_map_injective cay_cont cay_inj cS] at key
    have key := congrArg (fun c : Curve => c.map cayInv) key
    simp only [map_cancel cay_cont cayInv_cont cay_inv] at key
    rw [ePre, N4_1.through_map_injective hmc (mob_inj 1) (cS.preimage hmc), ← ePre] at key
    have a1 : e.through (S ∪ {pt (-Complex.I)}) = e.through S := through_congr fun x hx => by
      refine or_iff_left fun h => low_not ?_
      rw [← mem_singleton_iff.1 h]; exact hs.1.2 hx
    have a2 : d.through (N16_1Fin.mob 1 ⁻¹' (S ∪ {pt (-Complex.I)})) = d.through (N16_1Fin.mob 1 ⁻¹' S) := through_congr fun x hx => by
      refine or_iff_left fun h => low_not ?_
      rw [← mem_singleton_iff.1 h]; exact mob_up 1 (hs.2.1.2 hx)
    rw [← a1, ← a2]; exact key
  · obtain ⟨a, b, c⟩ := QAbs.koe_target hz him
    show cay (N16_1Fin.mob 1 (pt _)) = cay (pt _)
    rw [c, mob_pt (by rw [Complex.ofReal_one, one_mul, add_comm]; exact b), Complex.ofReal_one, one_mul, add_comm]

end IGBlueprint.Lib.N78_Mxd
