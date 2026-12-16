import IGBlueprint.Lib.N1_1Dil
import InteractingSLE.Spec.Sec5.StagedRepLaterScale

/-!
# Node 1.1, step 4: dilation of the stage (IG.tex 298-301, "by restart and dilation")

For a good curve `c` and `a > 0` the curve `c.map (dilation a)` (the law `inChart (dilation a)`)
has the stage of `c` dilated:
* `map_run_image`: the prefix images of a mapped curve are the images of the prefixes of `c`, read
  through the normalized clock `Phi` of the mapped raw curve;
* `segDrv_eq_of_images`: two driven curves with the same family of prefix images have the same
  canonical driver;
* `cf_map_dilation`: the path of `c.map (dilation a)` has the prefix images of `a · cf c`
  (`dilC a⁻¹ (cf c)`);
* **`WE_map_dilation`**: on a set of good driven curves, `W'_t = a W_{t/a²}`;
* **`VE_map_dilation`**: `V'_t = a V_{t/a²}` for the mark started at `a x` (Leo's `rightImg_scale`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### Driven curves with the same prefix images -/

/-- **Two driven curves with the same prefix images have the same canonical driver.** -/
theorem segDrv_eq_of_images {γ γ' : ℝ → ℂ} (hd : IsDrivenCurve γ) (hd' : IsDrivenCurve γ')
    (himg : ∀ A, 0 ≤ A → ∃ B, 0 ≤ B ∧ γ' '' Icc 0 A = γ '' Icc 0 B) {s : ℝ}
    (hs : ENNReal.ofReal s < capLife γ') : segDrv γ' s = segDrv γ s := by
  refine InteractingSLE.Theorem14.SB.Nd.segDrv_congr_prefix fun s' hs' => ?_
  rcases le_or_gt s' 0 with h0 | h0
  · rw [hd'.capInv_of_nonpos h0, hd.capInv_of_nonpos h0, Icc_self, image_singleton,
      image_singleton, hd'.zero, hd.zero]
  have hlife : ENNReal.ofReal s' < capLife γ' :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs') hs
  obtain ⟨hA0, hA⟩ := hd'.capInv_spec h0.le hlife
  obtain ⟨B, hB0, hAB⟩ := himg _ hA0
  have hcap : capClock γ B = s' := by
    rw [← hA]
    unfold capClock
    rw [hAB]
  rw [hAB, ← hcap, hd.capInv_eq hB0]

/-! ### The prefixes of a mapped curve -/

/-- **The prefix images of a mapped curve.** -/
theorem map_run_image (c : Curve) {f : Sph → Sph} (hf : Continuous f)
    (hne : f (c.run 0) ≠ f (c.run 1)) :
    ∃ φ : I → I, Monotone φ ∧ φ 1 = 1 ∧ Function.Surjective φ ∧
      (∀ a b, φ a = φ b → f (c.run a) = f (c.run b)) ∧
      ∀ t : I, (c.map f).run '' Icc 0 (φ t : ℝ) = (fun v => f (c.run v)) '' Icc 0 (t : ℝ) := by
  set p : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = (f ∘ c.run) u
    with hpdef
  have hp : ∀ u : I, p u = f (c.run u) := fun u =>
    N1_2.ofFun_spec (hf.comp_continuousOn (N1_2.continuousOn_run c)) u
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      have h01 := eq_of_clock_eq p (zero_le_one : (0 : I) ≤ 1) (by rw [clock_zero, ← h])
      rw [hp, hp] at h01
      simpa using h01
  have hrep : (c.map f).rep = q p hL := rep_ofRaw hL
  refine ⟨Phi p, Phi_mono p, Phi_one p hL, Phi_surj p hL, fun a b h => ?_, fun t => ?_⟩
  · have h' := eq_of_Phi_eq p hL h
    rwa [hp, hp] at h'
  · ext z
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨v, ⟨hv0, hv⟩, rfl⟩
      have hvI : v ∈ I := ⟨hv0, hv.trans (Phi p t).2.2⟩
      set g : ℝ → ℝ := fun x => (Phi p (Set.projIcc 0 1 zero_le_one x) : ℝ) with hgdef
      have hg : Continuous g :=
        continuous_subtype_val.comp ((Phi_continuous p).comp continuous_projIcc)
      have hg0 : g 0 = 0 := by
        simp only [hgdef]
        rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from Set.projIcc_left _,
          Phi_zero p hL]
        rfl
      have hgt : g t = Phi p t := by
        simp only [hgdef]
        rw [Set.projIcc_val]
      obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc t.2.1 hg.continuousOn
        (show v ∈ Icc (g 0) (g t) from ⟨by rw [hg0]; exact hv0, by rw [hgt]; exact hv⟩)
      refine ⟨x, hx, ?_⟩
      have hxI : x ∈ I := ⟨hx.1, hx.2.trans t.2.2⟩
      have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hxI⟩ := Set.projIcc_of_mem _ hxI
      have e2 : Phi p ⟨x, hxI⟩ = ⟨v, hvI⟩ := Subtype.ext (by
        rw [← e1]
        exact hgx)
      rw [run_mk _ hvI, hrep, ← e2, q_Phi p hL]
      exact (hp ⟨x, hxI⟩).symm
    · rintro ⟨u, ⟨hu0, hu⟩, rfl⟩
      have huI : u ∈ I := ⟨hu0, hu.trans t.2.2⟩
      refine ⟨Phi p ⟨u, huI⟩, ⟨(Phi p _).2.1, Phi_mono p (show (⟨u, huI⟩ : I) ≤ t from hu)⟩, ?_⟩
      rw [run_mk _ (Phi p _).2, hrep, Subtype.coe_eta, q_Phi p hL]
      exact hp _

/-! ### The dilated path -/

theorem continuous_dilation' {k : ℝ} (hk : k ≠ 0) : Continuous (dilation k) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  refine OnePoint.continuous_map (continuous_const.mul continuous_id) ?_
  rw [Filter.coclosedCompact_eq_cocompact]
  exact (Homeomorph.mulLeft₀ (k : ℂ) hk').isClosedEmbedding.tendsto_cocompact

theorem dilation_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt (a * z) := rfl

theorem vrun_dilation_image {c : Curve} (hc : Good c) (a : ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1) :
    (fun v => value (dilation a (c.run v))) '' Icc 0 t =
      dilC a⁻¹ (cf c) '' Icc 0 (t / (1 - t)) := by
  rw [image_dilC, inv_inv, image_cf c (div_nonneg ht0 (by linarith)), stretch_inv ht, image_image]
  refine image_congr fun v hv => ?_
  have hne : c.run v ≠ pole := run_ne_pole_of hc.2.2 ⟨hv.1, lt_of_le_of_lt hv.2 ht⟩
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
  show value (dilation a (c.run v)) = InteractingSLE.Sec7.Lemma725RefFull.dil a (value (c.run v))
  rw [← hw]
  rfl

/-- **The path of the dilated curve has the prefix images of `a · cf c`.** -/
theorem cf_map_dilation {c : Curve} (hc : Good c) {a : ℝ} (ha : 0 < a) :
    (∀ A, 0 ≤ A → ∃ B, 0 ≤ B ∧
      cf (c.map (dilation a)) '' Icc 0 A = dilC a⁻¹ (cf c) '' Icc 0 B) ∧
    (∀ B, 0 ≤ B → ∃ A, 0 ≤ A ∧
      dilC a⁻¹ (cf c) '' Icc 0 B = cf (c.map (dilation a)) '' Icc 0 A) := by
  have h0 : c.run 0 = pt 0 := hc.1.1
  have h1' : c.run 1 = pole := hc.1.2.1
  have hne : dilation a (c.run 0) ≠ dilation a (c.run 1) := by
    rw [h0, h1']
    exact OnePoint.coe_ne_infty _
  obtain ⟨φ, -, h1, hsurj, hfib, himg⟩ := map_run_image c (continuous_dilation' ha.ne') hne
  have key : ∀ t : I, (t : ℝ) < 1 → (φ t : ℝ) < 1 →
      cf (c.map (dilation a)) '' Icc 0 ((φ t : ℝ) / (1 - φ t)) =
        dilC a⁻¹ (cf c) '' Icc 0 ((t : ℝ) / (1 - t)) := by
    intro t ht hφt
    rw [image_cf _ (div_nonneg (φ t).2.1 (by linarith)), stretch_inv hφt,
      ← vrun_dilation_image hc a t.2.1 ht,
      show vrun (c.map (dilation a)) '' Icc 0 (φ t : ℝ) =
        value '' ((c.map (dilation a)).run '' Icc 0 (φ t : ℝ)) by rw [image_image]; rfl,
      himg t, image_image]
  have inv_stretch : ∀ A : ℝ, 0 ≤ A → A / (1 + A) / (1 - A / (1 + A)) = A := fun A hA => by
    have h1A : (1 + A) ≠ 0 := by linarith
    field_simp
    ring
  constructor
  · intro A hA
    have hu : A / (1 + A) ∈ I :=
      ⟨div_nonneg hA (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have hu1 : A / (1 + A) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    obtain ⟨t, ht⟩ := hsurj ⟨A / (1 + A), hu⟩
    have hφ : (φ t : ℝ) = A / (1 + A) := by rw [ht]
    have ht1 : (t : ℝ) < 1 := by
      by_contra hn
      have e : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 hn))
      rw [e, h1] at hφ
      have : (1 : ℝ) = A / (1 + A) := hφ
      linarith
    refine ⟨(t : ℝ) / (1 - t), div_nonneg t.2.1 (by linarith), ?_⟩
    rw [← key t ht1 (by rw [hφ]; exact hu1), hφ, inv_stretch A hA]
  · intro B hB
    have hu : B / (1 + B) ∈ I :=
      ⟨div_nonneg hB (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have hu1 : B / (1 + B) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    set t : I := ⟨B / (1 + B), hu⟩ with htdef
    have hφt : (φ t : ℝ) < 1 := by
      by_contra hn
      have e : φ t = φ 1 := by
        rw [h1]
        exact Subtype.ext (le_antisymm (φ t).2.2 (not_lt.1 hn))
      have hf := hfib t 1 e
      have hne' : c.run (t : ℝ) ≠ pole := run_ne_pole_of hc.2.2 ⟨t.2.1, hu1⟩
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne'
      rw [← hw, show ((1 : I) : ℝ) = 1 from rfl, h1'] at hf
      change dilation a (pt w) = dilation a pole at hf
      rw [dilation_pt] at hf
      exact OnePoint.coe_ne_infty _ hf
    refine ⟨(φ t : ℝ) / (1 - φ t), div_nonneg (φ t).2.1 (by linarith), ?_⟩
    rw [key t hu1 hφt]
    show dilC a⁻¹ (cf c) '' Icc 0 B = dilC a⁻¹ (cf c) '' Icc 0 (B / (1 + B) / (1 - B / (1 + B)))
    rw [inv_stretch B hB]

/-! ### The dilated stage -/

/-- **The driver of the dilated stage**: `W'_t = a W_{t/a²}`. -/
theorem WE_map_dilation {E : Set Curve} {c : Curve} {k : ℝ≥0} (hk : 0 < k) (hc : c ∈ E)
    (hg : GoodD c) (hcd : c.map (dilation k) ∈ E) (hgd : GoodD (c.map (dilation k))) (t : ℝ≥0) :
    WE E (c.map (dilation k)) t = k * WE E c (t / k ^ 2) := by
  have ha : (0 : ℝ) < k := hk
  rw [WE_eq hcd hgd.2.1 hgd.2.2, WE_eq hc hg.2.1 hg.2.2]
  show segDrv (cf (c.map (dilation k))) t = k * segDrv (cf c) ((t / k ^ 2 : ℝ≥0) : ℝ)
  have h1 : segDrv (cf (c.map (dilation k))) t = segDrv (dilC (k : ℝ)⁻¹ (cf c)) t :=
    segDrv_eq_of_images (isDrivenCurve_dilC hg.2.1 (inv_pos.2 ha)) hgd.2.1
      (cf_map_dilation hg.1 ha).1 (by rw [hgd.2.2]; exact ENNReal.ofReal_lt_top)
  have h2 := segDrv_dilC hg.2.1 (inv_pos.2 ha) (s := (t : ℝ)) t.coe_nonneg
    (by rw [hg.2.2]; exact ENNReal.ofReal_lt_top)
  have e : ((k : ℝ)⁻¹) ^ 2 * (t : ℝ) = ((t / k ^ 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_pow]
    field_simp
  rw [h1, h2, e, div_inv_eq_mul, mul_comm]

/-- **The mark of the dilated stage**: `V'_t = a V_{t/a²}` for the mark started at `a x`. -/
theorem VE_map_dilation {E : Set Curve} {c : Curve} {k : ℝ≥0} (hk : 0 < k) (hc : c ∈ E)
    (hg : GoodD c) (hcd : c.map (dilation k) ∈ E) (hgd : GoodD (c.map (dilation k))) (x : ℝ)
    (t : ℝ≥0) : VE E (k * x) (c.map (dilation k)) t = k * VE E x c (t / k ^ 2) := by
  have ha : (0 : ℝ) < k := hk
  have hw : (fun s : ℝ => WE E (c.map (dilation k)) s.toNNReal) =
      InteractingSLE.Sec5.CrossCond.StagedRepLater.scD k (fun s : ℝ => WE E c s.toNNReal) := by
    funext s
    rw [WE_map_dilation hk hc hg hcd hgd]
    show (k : ℝ) * WE E c (s.toNNReal / k ^ 2) = k * WE E c (s / (k : ℝ) ^ 2).toNNReal
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal', Real.coe_toNNReal']
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    rcases le_total s 0 with h | h
    · rw [max_eq_right h, zero_div, max_eq_right (by rw [div_le_iff₀ hk2, zero_mul]; exact h)]
    · rw [max_eq_left h, max_eq_left (div_nonneg h hk2.le)]
  unfold VE
  rw [hw]
  have hts : (t : ℝ) = (k : ℝ) ^ 2 * ((t / k ^ 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_pow]
    field_simp
  rw [hts]
  exact InteractingSLE.Sec5.CrossCond.StagedRepLater.rightImg_scale (continuous_WE_real E c) ha x
    (t / k ^ 2).2

end IGBlueprint.Lib.N1_1
