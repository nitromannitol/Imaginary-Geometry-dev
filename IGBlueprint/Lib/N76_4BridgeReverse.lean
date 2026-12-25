import IGBlueprint.Lib.N76_4BridgeMain
import IGBlueprint.Lib.N76_4DiskLaw
import IGBlueprint.Lib.N76_4Reverse

/-! Node 76.4: the reversed bridge is a bridge. A window of the bridge reaching its right end
has the law of the same window of the wedge, weighted by the density of what remains before it;
turning every bead and reversing time carries this window to an initial one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Preorder
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_4Poisson

open IGBlueprint.Lib.N76_4Turn IGBlueprint.Lib.N76_4

variable {γ : ℝ} {P : Measure BeadSequence} [IsProbabilityMeasure P]
  {N : Measure (Fld quantumStrip)} {q : ℝ → ℝ × ℝ → ℝ} {Z : ℝ} {tgt : ℝ × ℝ}

/-- The turn of a bead atom: time counted back from `c`, field turned. -/
def flip (c : ℝ) (p : ℝ × Fld quantumStrip) : ℝ × Fld quantumStrip := (c - p.1, turn p.2)

theorem measurable_flip (c : ℝ) : Measurable (flip c) :=
  (measurable_const.sub measurable_fst).prodMk (measurable_turn.comp measurable_snd)

theorem fieldLength_turn (γ : ℝ) (s : Side) (k : Fld quantumStrip) :
    fieldLength γ s (turn k) = fieldLength γ s.opp k := by
  show stripLengthLimit γ (stripShore (stripShore k .left) s) univ = _
  rw [stripShore_turn]
  rfl

theorem mass_flip (γ : ℝ) (s : Side) (c : ℝ) (m : Measure (ℝ × Fld quantumStrip)) :
    mass γ s (m.map (flip c)) = mass γ s.opp m := by
  unfold mass
  rw [lintegral_map (f := fun p : ℝ × Fld quantumStrip => fieldLength γ s p.2)
    ((measurable_fieldLength γ s).comp measurable_snd) (measurable_flip c)]
  exact lintegral_congr fun p => fieldLength_turn γ s p.2

theorem totals_flip (γ c : ℝ) (m : Measure (ℝ × Fld quantumStrip)) :
    totals γ (m.map (flip c)) = (totals γ m).swap := by
  unfold totals
  rw [mass_flip, mass_flip]
  rfl

theorem part_rev (T t : ℝ) (D : BeadSequence) :
    part (Ioo 0 t) (revBeads T D) = (part (Ioo (T - t) T) D).map (flip T) := by
  have hb : beadMeasure (revBeads T D) = (beadMeasure D).map (flip T) := by
    unfold beadMeasure
    rw [Measure.map_sum (measurable_flip T).aemeasurable]
    congr 1
    funext n
    rw [Measure.map_dirac' (measurable_flip T)]
    rfl
  unfold part
  rw [hb, Measure.restrict_map (measurable_flip T) (measurableSet_Ioo.prod MeasurableSet.univ)]
  congr 2
  ext p
  simp only [flip, mem_preimage, mem_prod, mem_Ioo, mem_univ, and_true]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem intensity_flip (hN : SigmaFinite N) (hturn : N.map turn = N) (c a b : ℝ) :
    ((volume.restrict (Ioo a b)).prod N).map (flip c) =
      (volume.restrict (Ioo (c - b) (c - a))).prod N := by
  have h1 : (volume.restrict (Ioo a b)).map (fun x : ℝ => c - x) =
      volume.restrict (Ioo (c - b) (c - a)) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).restrict_preimage
      (measurableSet_Ioo (a := c - b) (b := c - a))
    rw [preimage_const_sub_Ioo, sub_sub_cancel, sub_sub_cancel] at h
    exact h.map_eq
  have h2 := Measure.map_prod_map (volume.restrict (Ioo a b)) N
    (by fun_prop : Measurable fun x : ℝ => c - x) measurable_turn
  rw [h1, hturn] at h2
  exact h2.symm

/-- Turning and reversing a window of the wedge gives a window of the wedge. -/
theorem Wedge.law_flip (hw : Wedge γ P N q) (hturn : N.map turn = N) {a b c : ℝ}
    (ha : 0 ≤ a) (hcb : 0 ≤ c - b) :
    P.map (fun D => (part (Ioo a b) D).map (flip c)) = P.map (part (Ioo (c - b) (c - a))) := by
  haveI := hw.sigma
  have hs : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_lt hx.1
  have hs' : Ioo (c - b) (c - a) ⊆ Ioi (0 : ℝ) := fun x hx => hcb.trans_lt hx.1
  have h := (hw.part_counts measurableSet_Ioo hs).map (measurable_flip c)
  rw [intensity_flip hw.sigma hturn] at h
  exact law_unique ((Measure.measurable_map _ (measurable_flip c)).comp
    (measurable_part measurableSet_Ioo)) (measurable_part measurableSet_Ioo) h
    (hw.part_counts measurableSet_Ioo hs')

/-- The bead densities are symmetric in the two lengths. -/
theorem Wedge.dens_swap (hw : Wedge γ P N q) (hturn : N.map turn = N) {a : ℝ} (ha : 0 < a)
    (y : ℝ × ℝ) : q a y.swap = q a y := by
  set f : ℝ × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (q a y) with hf
  have hfm : Measurable f := hw.measurable_ofReal ha
  have hJ : Ioo (0 : ℝ) a ⊆ Ioi 0 := fun x hx => hx.1
  have hlaw : P.map (fun D => totals γ (part (Ioo 0 a) D)) = volume.withDensity f :=
    hw.law_totals measurableSet_Ioo hJ le_rfl ha (by rw [zero_add])
  have hm : Measurable fun D => totals γ (part (Ioo 0 a) D) :=
    (measurable_totals γ).comp (measurable_part measurableSet_Ioo)
  have hsw : (volume.withDensity f).map Prod.swap = volume.withDensity f := by
    conv_lhs => rw [← hlaw]
    rw [Measure.map_map measurable_swap hm]
    have e : Prod.swap ∘ (fun D => totals γ (part (Ioo 0 a) D)) =
        totals γ ∘ fun D => (part (Ioo 0 a) D).map (flip a) := by
      funext D
      exact (totals_flip γ a _).symm
    have hm' : Measurable fun D => (part (Ioo 0 a) D).map (flip a) :=
      (Measure.measurable_map _ (measurable_flip a)).comp (measurable_part measurableSet_Ioo)
    rw [e, ← Measure.map_map (measurable_totals γ) hm',
      hw.law_flip hturn le_rfl (by rw [sub_self]), sub_self, sub_zero,
      Measure.map_map (measurable_totals γ) (measurable_part measurableSet_Ioo)]
    exact hlaw
  have hsw' : (volume.withDensity f).map Prod.swap = volume.withDensity (f ∘ Prod.swap) := by
    have hv : (volume : Measure (ℝ × ℝ)).map Prod.swap = volume :=
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).map_eq
    ext s hs
    rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
      withDensity_apply _ hs]
    conv_rhs => rw [← hv]
    rw [setLIntegral_map (f := f ∘ Prod.swap) hs (hfm.comp measurable_swap) measurable_swap]
    exact setLIntegral_congr_fun (measurable_swap hs) fun x _ => by
      simp only [Function.comp_apply, Prod.swap_swap]
  haveI := hw.prob
  haveI : IsProbabilityMeasure (volume.withDensity f) := by
    rw [← hlaw]; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hae : f =ᵐ[volume] f ∘ Prod.swap :=
    (withDensity_eq_iff_of_sigmaFinite hfm.aemeasurable
      (hfm.comp measurable_swap).aemeasurable).1 (hsw.symm.trans hsw')
  have hae' : q a =ᵐ[volume] q a ∘ Prod.swap := by
    filter_upwards [hae] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hw.nonneg ha _) (hw.nonneg ha _)).1 hx
  have he := (Continuous.ae_eq_iff_eq volume (hw.continuous ha)
    ((hw.continuous ha).comp continuous_swap)).1 hae'
  exact (congrFun he y).symm

theorem part_restrict (J K : Set ℝ) (D : BeadSequence) (hK : MeasurableSet K) :
    (part J D).restrict (K ×ˢ univ) = part (K ∩ J) D := by
  unfold part
  rw [Measure.restrict_restrict (hK.prod MeasurableSet.univ), prod_inter_prod, univ_inter]

/-- Integrating out the part of the weight's window which the observable does not see. -/
theorem Wedge.absorb (hw : Wedge γ P N q) {S K : Set ℝ} (hSm : MeasurableSet S)
    (hKm : MeasurableSet K) (hd : Disjoint S K) (hS : S ⊆ Ioi 0) (hK : K ⊆ Ioi 0)
    {s e k d τ : ℝ} (hs : 0 ≤ s) (he : 0 < e) (hSae : S =ᵐ[volume] Ioo s (s + e))
    (hk : 0 ≤ k) (hd0 : 0 < d) (hKae : K =ᵐ[volume] Ioo k (k + d)) (hτ : 0 < τ) (hZ0 : 0 < Z)
    {G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ D, rest γ q tgt Z τ (part (S ∪ K) D) * G (part S D) ∂P =
      ∫⁻ D, rest γ q tgt Z (d + τ) (part S D) * G (part S D) ∂P := by
  set G' : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ :=
    fun c => rest γ q tgt Z τ c * G (c.restrict (S ×ˢ univ)) with hG'
  have hG'm : Measurable G' := (hw.measurable_rest tgt Z hτ).mul
    (hG.comp (measurable_restrict (hSm.prod MeasurableSet.univ)))
  have e1 : ∀ D, rest γ q tgt Z τ (part (S ∪ K) D) * G (part S D) = G' (part (S ∪ K) D) := by
    intro D
    simp only [hG']
    rw [part_restrict _ _ D hSm, inter_eq_left.2 subset_union_left]
  simp only [e1]
  rw [hw.merge hSm hKm hd hG'm]
  refine lintegral_congr_ae ?_
  filter_upwards [hw.ae_mass_ne_top hSm hS hs he hSae] with D₁ h1
  have e2 : ∀ᵐ D₂ ∂P, G' (part S D₁ + part K D₂) =
      ENNReal.ofReal (q τ ((tgt - totals γ (part S D₁)) - totals γ (part K D₂))) *
        (ENNReal.ofReal Z⁻¹ * G (part S D₁)) := by
    filter_upwards [hw.ae_mass_ne_top hKm hK hk hd0 hKae] with D₂ h2
    have hr : (part S D₁ + part K D₂).restrict (S ×ˢ univ) = part S D₁ := by
      rw [Measure.restrict_add, part_restrict _ _ D₁ hSm, part_restrict _ _ D₂ hSm,
        inter_self, hd.inter_eq]
      simp [part]
    simp only [hG']
    rw [hr]
    unfold rest
    rw [totals_add γ h1 h2, sub_add_eq_sub_sub, div_eq_mul_inv,
      ENNReal.ofReal_mul (hw.nonneg hτ _), mul_assoc]
  have hm : Measurable fun D₂ => ENNReal.ofReal
      (q τ ((tgt - totals γ (part S D₁)) - totals γ (part K D₂))) :=
    (hw.measurable_ofReal hτ).comp
      (measurable_const.sub ((measurable_totals γ).comp (measurable_part hKm)))
  rw [lintegral_congr_ae e2, lintegral_mul_const _ hm, hw.step hKm hK hk hd0 hKae hτ]
  have hdτ : 0 < d + τ := add_pos hd0 hτ
  unfold rest
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (hw.nonneg hdτ _), mul_assoc]

/-- Two weights for a window `(a,b)`: from the left of `b`, and from the right of `a`. -/
theorem Wedge.window (hw : Wedge γ P N q) (hZ0 : 0 < Z) {T a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hbT : b < T) {G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ D, rest γ q tgt Z (T - b) (part (Ioo 0 b) D) * G (part (Ioo a b) D) ∂P =
      ∫⁻ D, rest γ q tgt Z a (part (Ioo a T) D) * G (part (Ioo a b) D) ∂P := by
  have hab0 : 0 < b - a := sub_pos.2 hab
  have hTb : 0 < T - b := sub_pos.2 hbT
  have hSs : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans hx.1
  have hSae : Ioo a b =ᵐ[volume] Ioo a (a + (b - a)) := by rw [add_sub_cancel]
  have e1 : Ioo (0 : ℝ) b = Ioo a b ∪ Ioc 0 a := by
    rw [union_comm, Ioc_union_Ioo_eq_Ioo ha.le hab]
  have e2 : Ioo a T = Ioo a b ∪ Ico b T := (Ioo_union_Ico_eq_Ioo hab hbT.le).symm
  have d1 : Disjoint (Ioo a b) (Ioc 0 a) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt_of_ge h2.2 h1.1
  have d2 : Disjoint (Ioo a b) (Ico b T) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt_of_ge h2.1 h1.2
  have h1 := hw.absorb (tgt := tgt) (Z := Z) measurableSet_Ioo measurableSet_Ioc d1 hSs
    (fun x hx => hx.1) ha.le hab0 hSae le_rfl ha
    (by rw [zero_add]; exact Ioo_ae_eq_Ioc.symm) hTb hZ0 hG
  have h2 := hw.absorb (tgt := tgt) (Z := Z) measurableSet_Ioo measurableSet_Ico d2 hSs
    (fun x hx => (ha.trans hab).trans_le hx.1) ha.le hab0 hSae (ha.trans hab).le hTb
    (by rw [add_sub_cancel]; exact Ioo_ae_eq_Ico.symm) ha hZ0 hG
  rw [e1, e2, h1, h2, add_comm a]

/-- Laws of random measures pass to increasing limits. -/
theorem law_of_windows {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {R R' : Measure Ω} [IsFiniteMeasure R] [IsFiniteMeasure R'] {X : ℕ → Ω → Measure α}
    {Y : Ω → Measure α} (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (h : ∀ n, R.map (X n) = R'.map (X n))
    (hlim : ∀ ω (A : Set α), MeasurableSet A → Tendsto (fun n => X n ω A) atTop (𝓝 (Y ω A))) :
    R.map Y = R'.map Y := by
  refine IGBlueprint.Lib.N76_4.measure_law_ext hY fun I => ?_
  set s : I → Set α := fun i => i.1.1 with hsdef
  have hs : ∀ i, MeasurableSet (s i) := fun i => i.1.2
  change R.map (fun ω i => Y ω (s i)) = R'.map (fun ω i => Y ω (s i))
  have hVm : ∀ n, Measurable fun ω i => X n ω (s i) := fun n => measurable_pi_iff.2 fun i => (Measure.measurable_coe (hs i)).comp (hX n)
  have hVinf : Measurable fun ω i => Y ω (s i) := 
    measurable_pi_iff.2 fun i => (Measure.measurable_coe (hs i)).comp hY
  have hfin : ∀ n, R.map (fun ω i => X n ω (s i)) = R'.map (fun ω i => X n ω (s i)) := by
    intro n
    have hm : Measurable fun m : Measure α => fun i => m (s i) :=
      measurable_pi_iff.2 fun i => Measure.measurable_coe (hs i)
    have e : ∀ Q : Measure Ω, Q.map (fun ω i => X n ω (s i)) =
        (Q.map (X n)).map (fun m i => m (s i)) := fun Q => (Measure.map_map hm (hX n)).symm
    rw [e, e, h n]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hint : ∀ (Q : Measure Ω) [IsFiniteMeasure Q],
      Tendsto (fun n => ∫ v, g v ∂Q.map (fun ω i => X n ω (s i))) atTop
        (𝓝 (∫ v, g v ∂Q.map (fun ω i => Y ω (s i)))) := by
    intro Q _
    have e : ∀ W : Ω → (I → ℝ≥0∞), Measurable W →
        ∫ v, g v ∂Q.map W = ∫ ω, g (W ω) ∂Q := fun W hW =>
      integral_map hW.aemeasurable g.continuous.aestronglyMeasurable
    rw [e _ hVinf]
    simp only [e _ (hVm _)]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => (g.continuous.measurable.comp (hVm _)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _)
      (ae_of_all _ fun ω => (g.continuous.tendsto _).comp
        (tendsto_pi_nhds.2 fun i => hlim ω _ (hs i)))
  refine tendsto_nhds_unique (hint R) ?_
  simp only [hfin]
  exact hint R'

/-- A window of the bridge reaching its right end has the weighted law of the wedge. -/
theorem Wedge.right_window (hw : Wedge γ P N q) (hZ0 : 0 < Z) {T : ℝ}
    {R : Measure BeadSequence} [IsProbabilityMeasure R]
    (hR : ∀ s ∈ Ioo 0 T, ∀ G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞, Measurable G →
      ∫⁻ D, G (part (Ioo 0 s) D) ∂ R =
        ∫⁻ D, rest γ q tgt Z (T - s) (part (Ioo 0 s) D) * G (part (Ioo 0 s) D) ∂P)
    {a : ℝ} (ha : a ∈ Ioo 0 T) {G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ D, G (part (Ioo a T) D) ∂ R =
      ∫⁻ D, rest γ q tgt Z a (part (Ioo a T) D) * G (part (Ioo a T) D) ∂P := by
  set w : BeadSequence → ℝ≥0∞ := fun D => rest γ q tgt Z a (part (Ioo a T) D) with hwdef
  have hwm : Measurable w :=
    (hw.measurable_rest tgt Z ha.1).comp (measurable_part measurableSet_Ioo)
  set Q := P.withDensity w with hQ
  have hQint : ∀ F : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞, Measurable F →
      ∀ {J : Set ℝ}, MeasurableSet J →
      ∫⁻ D, F (part J D) ∂Q = ∫⁻ D, w D * F (part J D) ∂P := fun F hF J hJ =>
    lintegral_withDensity_eq_lintegral_mul _ hwm (hF.comp (measurable_part hJ))
  set b : ℕ → ℝ := fun n => T - (T - a) / (n + 2) with hbdef
  have haT : 0 < T - a := sub_pos.2 ha.2
  have hab : ∀ n, a < b n := by
    intro n
    have h1 : (T - a) / (n + 2) < T - a :=
      div_lt_self haT (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    simp only [hbdef]; linarith
  have hbT : ∀ n, b n < T := fun n => sub_lt_self T (div_pos haT (by positivity))
  have hbm : Monotone b := by
    intro m n hmn
    have h1 : (T - a) / (n + 2) ≤ (T - a) / (m + 2) :=
      div_le_div_of_nonneg_left haT.le (by positivity) (by gcongr)
    simp only [hbdef]; linarith
  have hblim : Tendsto b atTop (𝓝 T) := by
    have h1 : Tendsto (fun n : ℕ => (T - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hbdef] using (tendsto_const_nhds (x := T)).sub h1
  have hwin : ∀ n (F : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞), Measurable F →
      ∫⁻ D, F (part (Ioo a (b n)) D) ∂ R = ∫⁻ D, F (part (Ioo a (b n)) D) ∂Q := by
    intro n F hF
    have e : ∀ D, (part (Ioo 0 (b n)) D).restrict (Ioo a (b n) ×ˢ univ) =
        part (Ioo a (b n)) D := fun D => by
      rw [part_restrict _ _ D measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo_left ha.1.le)]
    have h1 := hR (b n) ⟨ha.1.trans (hab n), hbT n⟩
      (fun c => F (c.restrict (Ioo a (b n) ×ˢ univ)))
      (hF.comp (measurable_restrict (measurableSet_Ioo.prod MeasurableSet.univ)))
    simp only [e] at h1
    rw [h1, hQint F hF measurableSet_Ioo, hw.window hZ0 ha.1 (hab n) (hbT n) hF]
  have hmap : ∀ n, R.map (part (Ioo a (b n))) = Q.map (part (Ioo a (b n))) := by
    intro n
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF (measurable_part measurableSet_Ioo),
      lintegral_map hF (measurable_part measurableSet_Ioo)]
    exact hwin n F hF
  haveI : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    have h := hwin 0 (fun _ => 1) measurable_const
    rw [lintegral_one, lintegral_one, measure_univ] at h
    rw [← h]
    exact ENNReal.one_lt_top
  have hfull : R.map (part (Ioo a T)) = Q.map (part (Ioo a T)) := by
    refine law_of_windows (fun n => measurable_part measurableSet_Ioo)
      (measurable_part measurableSet_Ioo) hmap fun D A hA => ?_
    have hu : ⋃ n, Ioo a (b n) = Ioo a T := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨hn.1, hn.2.trans (hbT n)⟩
      · intro hx
        obtain ⟨n, hn⟩ := (hblim.eventually_const_lt hx.2).exists
        exact ⟨n, hx.1, hn⟩
    have e : ∀ J : Set ℝ, part J D A = beadMeasure D (A ∩ J ×ˢ univ) := fun J => by
      unfold part
      rw [Measure.restrict_apply hA]
    have hmono : Monotone fun n => A ∩ Ioo a (b n) ×ˢ (univ : Set (Fld quantumStrip)) :=
      fun m n hmn => inter_subset_inter_right _
        (prod_mono (Ioo_subset_Ioo_right (hbm hmn)) Subset.rfl)
    have h1 := tendsto_measure_iUnion_atTop (μ := beadMeasure D) hmono
    rw [← inter_iUnion, ← iUnion_prod_const, hu] at h1
    simp only [e]
    exact h1
  have h := congrArg (fun m => ∫⁻ c, G c ∂m) hfull
  simp only [lintegral_map hG (measurable_part measurableSet_Ioo)] at h
  rw [h, hQint G hG measurableSet_Ioo]

theorem measurable_turnBead : Measurable turnBead := by
  refine measurable_comap_iff.2 ?_
  have h : Measurable fun b : QuantumBead => (b.strip, b.field, b.bank) :=
    comap_measurable _
  exact h.fst.prodMk ((measurable_turn.comp h.snd.fst).prodMk h.snd.snd)

theorem measurable_revBeads (T : ℝ) : Measurable (revBeads T) :=
  measurable_pi_iff.2 fun n => (measurable_const.sub (measurable_pi_apply n).fst).prodMk
    (measurable_turnBead.comp (measurable_pi_apply n).snd)

/-- The reversed bridge of a wedge whose disk law is turn invariant is a bridge. -/
theorem Wedge.reverses (hw : Wedge γ P N q) (hturn : N.map turn = N) {T ℓ : ℝ} (hT : 0 < T)
    (hℓ : 0 < ℓ) {R : Measure BeadSequence} (hR : bridgeBeads γ T ℓ P q R) :
    AEMeasurable (revBeads T) R ∧ bridgeBeads γ T ℓ P q (R.map (revBeads T)) := by
  obtain ⟨hRprob, hae, hbr⟩ := hR
  haveI := hRprob
  have hrm := measurable_revBeads T
  refine ⟨hrm.aemeasurable, (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).2 hRprob, ?_, ?_⟩
  · have hmeas : MeasurableSet {D : BeadSequence |
        (∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) ∧
          InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}} := by
      have hD : ∀ n, Measurable fun D : BeadSequence => (D n).1 := fun n =>
        (measurable_pi_apply n).fst
      refine MeasurableSet.inter (s₁ := {D : BeadSequence |
        ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ}) ?_ ?_
      · rw [setOf_forall]
        have hs : Countable Side := by
          refine Function.Injective.countable (f := fun s : Side => decide (s = .left))
            fun s t h => ?_
          cases s <;> cases t <;> simp_all
        refine MeasurableSet.iInter fun s => ?_
        have e : (fun D => sideMass γ D s (Ioo 0 T)) =
            fun D => mass γ s (part (Ioo 0 T) D) :=
          funext fun D => (mass_part γ s D measurableSet_Ioo).symm
        have hm : Measurable fun D => sideMass γ D s (Ioo 0 T) := by
          rw [e]
          exact (measurable_mass γ s).comp (measurable_part measurableSet_Ioo)
        exact hm (measurableSet_singleton _)
      · have e : {D : BeadSequence | InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}} =
            {D | ∀ n m, (D n).1 ∈ Ioo 0 T → (D m).1 ∈ Ioo 0 T → (D n).1 = (D m).1 → n = m} := by
          ext D
          exact ⟨fun h n m a b c => h a b c, fun h n a m b c => h n m a b c⟩
        show MeasurableSet {D : BeadSequence |
          InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}}
        rw [e]
        exact (Measurable.forall fun n => Measurable.forall fun m =>
          (measurableSet_setOf.1 (hD n measurableSet_Ioo)).imp
            ((measurableSet_setOf.1 (hD m measurableSet_Ioo)).imp
              ((measurableSet_setOf.1 (measurableSet_eq_fun (hD n) (hD m))).imp
                measurable_const))).setOf
    refine (ae_map_iff hrm.aemeasurable hmeas).2 ?_
    filter_upwards [hae] with D hD
    constructor
    · intro s
      rw [sideMass_rev γ T D s (A := Ioo 0 T) (B := Ioo 0 T) fun x => ?_]
      · exact hD.1 _
      · simp only [mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    · intro n hn m hm h
      have key : ∀ k, (revBeads T D k).1 ∈ Ioo 0 T → (D k).1 ∈ Ioo 0 T := fun k hk => by
        change T - (D k).1 ∈ Ioo 0 T at hk
        exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
      exact hD.2 (key n hn) (key m hm) (sub_right_injective h)
  · intro t ht
    set Z := q T (ℓ, ℓ) with hZ
    have hZ0 : 0 < Z := hw.dens.2.2.2 T ℓ ℓ hT hℓ hℓ
    have hdens : ∀ s ∈ Ioo 0 T, weight P (fun D =>
        q (T - s) ((ℓ, ℓ) - beadTotals γ D (Ioo 0 s)) / q T (ℓ, ℓ)) =
        P.withDensity (fun D => rest γ q (ℓ, ℓ) Z (T - s) (part (Ioo 0 s) D)) := by
      intro s _
      unfold weight rest
      congr 1
      funext D
      rw [totals_part γ D measurableSet_Ioo]
    have hrm' : ∀ s ∈ Ioo 0 T, Measurable fun D =>
        rest γ q (ℓ, ℓ) Z (T - s) (part (Ioo 0 s) D) := fun s hs =>
      (hw.measurable_rest _ _ (sub_pos.2 hs.2)).comp (measurable_part measurableSet_Ioo)
    have hcfg : ∀ s : ℝ, bridgeConfiguration s = part (Ioo 0 s) := fun s =>
      funext fun D => config_part s D
    have hR' : ∀ s ∈ Ioo 0 T, ∀ G : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞, Measurable G →
        ∫⁻ D, G (part (Ioo 0 s) D) ∂ R = ∫⁻ D, rest γ q (ℓ, ℓ) Z (T - s) (part (Ioo 0 s) D) *
          G (part (Ioo 0 s) D) ∂P := by
      intro s hs G hG
      have h := hbr s hs
      rw [hcfg, hdens s hs] at h
      have h' := congrArg (fun m => ∫⁻ c, G c ∂m) h
      simp only [lintegral_map hG (measurable_part measurableSet_Ioo)] at h'
      rw [h', lintegral_withDensity_eq_lintegral_mul _ (hrm' s hs)
        (g := fun D => G (part (Ioo 0 s) D)) (hG.comp (measurable_part measurableSet_Ioo))]
      rfl
    rw [hcfg, hdens t ht]
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    rw [lintegral_map hG (measurable_part measurableSet_Ioo),
      lintegral_map hG (measurable_part measurableSet_Ioo),
      lintegral_withDensity_eq_lintegral_mul _ (hrm' t ht)
        (g := fun D => G (part (Ioo 0 t) D)) (hG.comp (measurable_part measurableSet_Ioo))]
    have ha : T - t ∈ Ioo 0 T := ⟨sub_pos.2 ht.2, sub_lt_self T ht.1⟩
    set H : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ :=
      fun c => rest γ q (ℓ, ℓ) Z (T - t) c * G c with hH
    have hHm : Measurable H := (hw.measurable_rest _ _ (sub_pos.2 ht.2)).mul hG
    have hmapm : Measurable fun c : Measure (ℝ × Fld quantumStrip) => c.map (flip T) :=
      Measure.measurable_map _ (measurable_flip T)
    have hsym : ∀ c : Measure (ℝ × Fld quantumStrip),
        rest γ q (ℓ, ℓ) Z (T - t) (c.map (flip T)) = rest γ q (ℓ, ℓ) Z (T - t) c := by
      intro c
      unfold rest
      have e : ((ℓ, ℓ) : ℝ × ℝ) - (totals γ c).swap = ((ℓ, ℓ) - totals γ c).swap := rfl
      rw [totals_flip, e, hw.dens_swap hturn (sub_pos.2 ht.2)]
    have e1 : ∫⁻ D, G (part (Ioo 0 t) D) ∂ R.map (revBeads T) =
        ∫⁻ D, G ((part (Ioo (T - t) T) D).map (flip T)) ∂ R := by
      rw [lintegral_map (f := fun D => G (part (Ioo 0 t) D))
        (hG.comp (measurable_part measurableSet_Ioo)) hrm]
      simp only [part_rev]
    have e2 : ∫⁻ D, G ((part (Ioo (T - t) T) D).map (flip T)) ∂ R =
        ∫⁻ D, H ((part (Ioo (T - t) T) D).map (flip T)) ∂P := by
      rw [hw.right_window hZ0 hR' ha (G := fun c => G (c.map (flip T))) (hG.comp hmapm)]
      simp only [hH, hsym]
    have hl := hw.law_flip hturn (a := T - t) (b := T) (c := T) ha.1.le (by rw [sub_self])
    rw [sub_self, sub_sub_cancel] at hl
    have e3 : ∫⁻ D, H ((part (Ioo (T - t) T) D).map (flip T)) ∂P =
        ∫⁻ D, H (part (Ioo 0 t) D) ∂P := by
      have h := congrArg (fun m => ∫⁻ c, H c ∂m) hl
      rw [lintegral_map (g := fun D => (part (Ioo (T - t) T) D).map (flip T)) hHm
          (hmapm.comp (measurable_part measurableSet_Ioo)),
        lintegral_map hHm (measurable_part measurableSet_Ioo)] at h
      exact h
    exact e1.trans (e2.trans e3)

/-- The reversed bridge is a bridge. -/
theorem bridge_reverses (γ W T ℓ : ℝ) (hT : 0 < T) (hℓ : 0 < ℓ)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) (hdisk : DiskReadings γ W)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R) :
    AEMeasurable (revBeads T) R ∧ bridgeBeads γ T ℓ P q (R.map (revBeads T)) := by
  haveI := hP.1
  obtain ⟨N, hN, hc⟩ := poisson_of_wedge γ W P hP
  have hw : Wedge γ P N q := ⟨hP.1, (hdisk.2.2.2 N hN).1, hc, hq⟩
  exact hw.reverses (disk_turn γ W hdisk N hN) hT hℓ hR

end IGBlueprint.Lib.N76_4Poisson
