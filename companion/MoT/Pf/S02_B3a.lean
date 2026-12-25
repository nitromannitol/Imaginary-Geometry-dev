import MoT.Pf.S02_B3c
import MoT.LevRegenDef

/-!
# Section 2, piece B3, part a: the stable subordinator

For a Poisson process `N` with intensity `dv ⊗ β/Γ(1-β) x^{-1-β} dx` on (label, size), `0 < β < 1`,
  the sum
`T_v` of the sizes with label `≤ v` is almost surely finite, is a subordinator with `E e^{-q T_v} =
  e^{-v q^β}`, is
strictly increasing and unbounded; its closed range is Lebesgue null and the gaps of it are the
  jump intervals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MoT.Lev
open scoped NNReal ENNReal Topology

namespace MoT.Pf.S02_B3

variable {m : Measure (ℝ≥0 × ℝ≥0)}

/-! ## The sums of one good realisation -/

lemma subT_eq (m : Measure (ℝ≥0 × ℝ≥0)) (v : ℝ≥0) : subT m v = (lab m (Iic v)).toNNReal := by
  rw [subT, lab_apply m measurableSet_Iic]

lemma coe_subT (hm : Good m) (v : ℝ≥0) : (subT m v : ℝ≥0∞) = lab m (Iic v) := by
  rw [subT_eq, ENNReal.coe_toNNReal (hm.fin v)]

lemma subT_zero (hm : Good m) : subT m 0 = 0 := by
  have h : Iic (0 : ℝ≥0) = {0} := by
    ext x
    simp
  rw [subT_eq, h, hm.zero, ENNReal.toNNReal_zero]

lemma lab_Iic_add (m : Measure (ℝ≥0 × ℝ≥0)) {u v : ℝ≥0} (huv : u ≤ v) :
    lab m (Iic v) = lab m (Iic u) + lab m (Ioc u v) := by
  rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic huv]

lemma strictMono_subT (hm : Good m) : StrictMono (subT m) := by
  intro u v huv
  rw [← ENNReal.coe_lt_coe, coe_subT hm, coe_subT hm, lab_Iic_add m huv.le]
  exact ENNReal.lt_add_right (hm.fin u) (hm.pos u v huv)

lemma tendsto_atTop_subT (hm : Good m) : Tendsto (subT m) atTop atTop := by
  refine (strictMono_subT hm).monotone.tendsto_atTop_atTop fun C => ?_
  have h : lab m univ = ⨆ n : ℕ, lab m (Iic (n : ℝ≥0)) := by
    have hu : ⋃ n : ℕ, Iic (n : ℝ≥0) = univ := eq_univ_of_forall fun x => by
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact mem_iUnion.2 ⟨n, hn⟩
    have hmono : Monotone fun n : ℕ => Iic (n : ℝ≥0) :=
      fun a b hab => Iic_subset_Iic.2 (Nat.cast_le.2 hab)
    rw [← hu, hmono.measure_iUnion]
  rw [hm.unb] at h
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (h ▸ ENNReal.coe_lt_top : (C : ℝ≥0∞) < ⨆ n : ℕ,
    lab m (Iic (n : ℝ≥0)))
  rw [← coe_subT hm, ENNReal.coe_lt_coe] at hn
  exact ⟨n, hn.le⟩

lemma continuousWithinAt_subT (hm : Good m) (v : ℝ≥0) : ContinuousWithinAt (subT m) (Ioi v) v := by
  have h := tendsto_measure_biInter_gt (μ := lab m) (s := fun r : ℝ≥0 => Iic r) (a := v)
    (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ h => Iic_subset_Iic.2 h) ⟨v + 1,
      lt_add_one v, hm.fin _⟩
  have hI : ⋂ r > v, Iic r = Iic v := by
    ext x
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun hx => le_of_forall_gt_imp_ge_of_dense hx, fun hx r hr => hx.trans hr.le⟩
  rw [hI] at h
  have h1 := (ENNReal.tendsto_toNNReal (hm.fin v)).comp h
  have he : subT m = fun r => (lab m (Iic r)).toNNReal := funext fun r => subT_eq m r
  rw [ContinuousWithinAt, he]
  exact h1

lemma leftLim_subT (hm : Good m) {v : ℝ≥0} (hv : 0 < v) : Function.leftLim (subT m) v =
  (lab m (Iio v)).toNNReal := by
  obtain ⟨u, hu, huv, hlim⟩ := exists_seq_strictMono_tendsto' hv
  have hfin : lab m (Iio v) ≠ ⊤ := ne_top_of_le_ne_top (hm.fin v) (measure_mono Iio_subset_Iic_self)
  have h1 : Tendsto (fun n => subT m (u n)) atTop (𝓝 (Function.leftLim (subT m) v)) :=
    ((strictMono_subT hm).monotone.tendsto_leftLim v).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => (huv n).2⟩)
  have hU : ⋃ n, Iic (u n) = Iio v := by
    refine Subset.antisymm (iUnion_subset fun n => Iic_subset_Iio.2 (huv n).2) fun x hx => ?_
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_nhds hx)).exists
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have h2 : Tendsto (fun n => lab m (Iic (u n))) atTop (𝓝 (lab m (Iio v))) := by
    rw [← hU]
    exact tendsto_measure_iUnion_atTop fun a b hab => Iic_subset_Iic.2 (hu.monotone hab)
  have h3 : Tendsto (fun n => subT m (u n)) atTop (𝓝 (lab m (Iio v)).toNNReal) := by
    have he : (fun n => subT m (u n)) = fun n => (lab m (Iic (u n))).toNNReal :=
      funext fun n => subT_eq m _
    rw [he]
    exact (ENNReal.tendsto_toNNReal hfin).comp h2
  exact tendsto_nhds_unique h1 h3

lemma subT_jump (hm : Good m) {v : ℝ≥0} (hv : 0 < v) :
    subT m v = Function.leftLim (subT m) v + (lab m {v}).toNNReal := by
  have hfin : lab m (Iio v) ≠ ⊤ := ne_top_of_le_ne_top (hm.fin v) (measure_mono Iio_subset_Iic_self)
  have hfin' : lab m {v} ≠ ⊤ := ne_top_of_le_ne_top (hm.fin v) (measure_mono
    (singleton_subset_iff.2 self_mem_Iic))
  have h : lab m (Iic v) = lab m (Iio v) + lab m {v} := by
    rw [← measure_union (by simp) (measurableSet_singleton v), Iio_union_right]
  rw [leftLim_subT hm hv, subT_eq, h, ENNReal.toNNReal_add hfin hfin']

/-! ## The closed range of one good realisation -/

lemma disjoint_Ioo_subRange (hm : Good m) {v : ℝ≥0} (hv : 0 < v) :
    Disjoint (Ioo (Function.leftLim (subT m) v) (subT m v)) (subRange m) := by
  refine Disjoint.closure_right (disjoint_left.2 ?_) isOpen_Ioo
  rintro t ⟨h1, h2⟩ ⟨u, rfl⟩
  rcases lt_or_ge u v with h | h
  · exact h1.not_ge ((strictMono_subT hm).monotone.le_leftLim h)
  · exact h2.not_ge ((strictMono_subT hm).monotone h)

lemma leftLim_mem_subRange (hm : Good m) {v : ℝ≥0} (hv : 0 < v) : Function.leftLim (subT m) v ∈
  subRange m := by
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  exact mem_closure_of_tendsto ((strictMono_subT hm).monotone.tendsto_leftLim v) (.of_forall fun u
    => mem_range_self u)

lemma subT_mem_subRange (m : Measure (ℝ≥0 × ℝ≥0)) (v : ℝ≥0) : subT m v ∈ subRange m :=
  subset_closure (mem_range_self v)

lemma leb_subRange (hm : Good m) : leb (subRange m) = 0 := by
  have : SigmaFinite (lab m) := by
    refine ⟨⟨⟨fun n => Iic (n : ℝ≥0), fun _ => trivial, fun n => (hm.fin _).lt_top, ?_⟩⟩⟩
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, hn⟩
  set A : Set ℝ≥0 := {u | 0 < lab m {u}} with hA
  have hAc : A.Countable := Measure.countable_meas_pos_of_disjoint_iUnion (μ := lab m)
    (fun u => measurableSet_singleton u) (fun a b hab => disjoint_singleton.2 hab)
  have hcompl : lab m Aᶜ = 0 := by
    have h : Aᶜ = {u | lab m {u} = 0} := by
      ext u
      simp [hA, pos_iff_ne_zero]
    rw [h, hm.atom]
  have hbound : ∀ v : ℝ≥0, leb (subRange m ∩ Iic (subT m v)) = 0 := by
    intro v
    set S : Set ℝ≥0 := A ∩ Iic v with hS
    have hSc : S.Countable := hAc.mono inter_subset_left
    have hpos : ∀ u ∈ S, 0 < u := by
      intro u hu
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h1 : 0 < lab m {u} := hu.1
      rw [h0, hm.zero] at h1
      exact lt_irrefl _ h1
    set G : ℝ≥0 → Set ℝ≥0 := fun u => Ioo (Function.leftLim (subT m) u) (subT m u) with hG
    have hdisj : S.PairwiseDisjoint G := by
      have key : ∀ a b : ℝ≥0, a < b → Disjoint (G a) (G b) := fun a b hab =>
        disjoint_left.2 fun t ha hb =>
          (ha.2.trans_le ((strictMono_subT hm).monotone.le_leftLim hab)).not_gt hb.1
      intro a _ b _ hab
      rcases hab.lt_or_gt with h | h
      exacts [key a b h, (key b a h).symm]
    have hlebG : ∀ u ∈ S, leb (G u) = lab m {u} := by
      intro u hu
      have hfin : lab m {u} ≠ ⊤ :=
        ne_top_of_le_ne_top (hm.fin u) (measure_mono (singleton_subset_iff.2 self_mem_Iic))
      have h1 : leb (G u) = leb (Ioc (Function.leftLim (subT m) u) (subT m u)) :=
        measure_congr (by
          have : NullSingletonClass leb := ⟨leb_singleton⟩
          exact Ioo_ae_eq_Ioc)
      rw [h1, leb_Ioc, subT_jump hm (hpos u hu), add_tsub_cancel_left, ENNReal.coe_toNNReal hfin]
    have hU : leb (⋃ u ∈ S, G u) = (subT m v : ℝ≥0∞) := by
      rw [measure_biUnion hSc hdisj fun u _ => measurableSet_Ioo,
        tsum_congr fun u : S => hlebG u u.2,
        ← measure_biUnion hSc (fun a _ b _ hab => disjoint_singleton.2 hab) fun u _ =>
          measurableSet_singleton u,
        biUnion_of_singleton, coe_subT hm]
      refine le_antisymm (measure_mono inter_subset_right) ?_
      have h1 : Iic v ⊆ S ∪ Aᶜ := fun x hx => by
        by_cases h : x ∈ A
        exacts [Or.inl ⟨h, hx⟩, Or.inr h]
      refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
      rw [hcompl, add_zero]
    have hsub : ⋃ u ∈ S, G u ⊆ Iic (subT m v) := iUnion₂_subset fun u hu x hx =>
      hx.2.le.trans ((strictMono_subT hm).monotone hu.2)
    have hGm : MeasurableSet (⋃ u ∈ S, G u) := MeasurableSet.biUnion hSc fun u _ =>
      measurableSet_Ioo
    have h2 : subRange m ∩ Iic (subT m v) ⊆ Iic (subT m v) \ ⋃ u ∈ S, G u := by
      rintro x ⟨hx1, hx2⟩
      refine ⟨hx2, fun h => ?_⟩
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (disjoint_Ioo_subRange hm (hpos u hu)) hxu hx1
    refine measure_mono_null h2 ?_
    rw [measure_sdiff hsub hGm.nullMeasurableSet (by rw [hU]; exact ENNReal.coe_ne_top), hU,
      leb_Iic, tsub_self]
  have h : subRange m ⊆ ⋃ n : ℕ, subRange m ∩ Iic (subT m (n : ℝ≥0)) := by
    intro x hx
    obtain ⟨v, hv⟩ := ((tendsto_atTop_subT hm).eventually_ge_atTop x).exists
    obtain ⟨n, hn⟩ := exists_nat_ge v
    exact mem_iUnion.2 ⟨n, hx, hv.trans ((strictMono_subT hm).monotone hn)⟩
  exact measure_mono_null h (measure_iUnion_null fun n => hbound _)

lemma isGap_subRange_iff (hm : Good m) (a b : ℝ≥0) :
    IsGap (subRange m) a b ↔ ∃ v : ℝ≥0, Function.leftLim (subT m) v = a ∧ subT m v = b ∧ a < b := by
  have hmono := (strictMono_subT hm).monotone
  constructor
  · intro h
    set S : Set ℝ≥0 := {v | a < subT m v} with hS
    have hne : S.Nonempty := by
      obtain ⟨v, hv⟩ := ((tendsto_atTop_subT hm).eventually_gt_atTop a).exists
      exact ⟨v, hv⟩
    set v : ℝ≥0 := sInf S with hv
    have habove : ∀ w, v < w → b ≤ subT m w := by
      intro w hw
      obtain ⟨w', hw', hw'w⟩ := exists_lt_of_csInf_lt hne hw
      have h1 : a < subT m w := lt_of_lt_of_le hw' (hmono hw'w.le)
      by_contra h2
      exact h.empty _ ⟨h1, not_le.1 h2⟩ (subT_mem_subRange m w)
    have hbelow : ∀ w, w < v → subT m w ≤ a := fun w hw => by
      by_contra h1
      exact hw.not_ge (csInf_le (OrderBot.bddBelow S) (not_le.1 h1))
    have hb : b ≤ subT m v := by
      refine ge_of_tendsto (continuousWithinAt_subT hm v) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using habove w hw
    have hv0 : 0 < v := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, subT_zero hm] at hb
      exact (lt_of_lt_of_le h.lt hb).not_ge zero_le
    have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv0⟩
    have hl : Function.leftLim (subT m) v ≤ a := by
      refine le_of_tendsto (hmono.tendsto_leftLim v) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using hbelow w hw
    have hd := disjoint_left.1 (disjoint_Ioo_subRange hm hv0)
    have ha : Function.leftLim (subT m) v = a := by
      refine le_antisymm hl (not_lt.1 fun c => ?_)
      exact hd ⟨c, h.lt.trans_le hb⟩ h.left
    have hb' : subT m v = b := by
      refine le_antisymm (not_lt.1 fun c => ?_) hb
      exact hd ⟨hl.trans_lt h.lt, c⟩ h.right
    exact ⟨v, ha, hb', h.lt⟩
  · rintro ⟨v, rfl, rfl, hab⟩
    have hv : 0 < v := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h1 : Function.leftLim (subT m) v = subT m v :=
        leftLim_eq_of_eq_bot _ (by
          have he : Iio (0 : ℝ≥0) = ∅ := by
            ext x
            simp
          rw [h0, he, nhdsWithin_empty])
      exact hab.ne h1
    exact ⟨hab, leftLim_mem_subRange hm hv, subT_mem_subRange m v,
      fun t ht => disjoint_left.1 (disjoint_Ioo_subRange hm hv) ht⟩

/-! ## The theorems -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω →
  Measure (ℝ≥0 × ℝ≥0)} {β : ℝ}

theorem exists_subordinator (β : ℝ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (N' : Ω' → Measure (ℝ≥0 × ℝ≥0)),
      IsProbabilityMeasure P' ∧ Measurable N' ∧ IsPoisson N' (stableInt β) P' :=
  MoT.POIA.exists_poisson_type (stableInt β)

theorem sub_finite (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, ∀ v : ℝ≥0, ∫⁻ p in Iic v ×ˢ univ, (p.2 : ℝ≥0∞) ∂N ω ≠ ⊤ := by
  filter_upwards [ae_fin hβ hN] with ω h v
  rw [← lab_apply _ measurableSet_Iic]
  exact h v

lemma aemeasurable_subT (hN : IsPoisson N (stableInt β) P) (v : ℝ≥0) : AEMeasurable (fun ω => subT
  (N ω) v) P := by
  simp_rw [subT_eq]
  exact (aemeasurable_lab hN measurableSet_Iic).ennreal_toNNReal

/-! ### Independent and stationary increments -/

/-- The atoms of `m` with label after `s`, with the labels moved back by `s`. -/
def shiftM (s : ℝ≥0) (m : Measure (ℝ≥0 × ℝ≥0)) : Measure (ℝ≥0 × ℝ≥0) :=
  (m.restrict (Ioi s ×ˢ univ)).map fun p => (p.1 - s, p.2)

lemma measurable_shift_point (s : ℝ≥0) : Measurable fun p : ℝ≥0 × ℝ≥0 => (p.1 - s, p.2) :=
  (measurable_fst.sub_const s).prodMk measurable_snd

lemma leb_shift (s : ℝ≥0) : (leb.restrict (Ioi s)).map (fun v => v - s) = leb := by
  have hsub : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hsub hA, Measure.restrict_apply (hsub hA),
    leb_apply ((hsub hA).inter measurableSet_Ioi),
    leb_apply hA]
  have h : Real.toNNReal ⁻¹' ((fun v => v - s) ⁻¹' A ∩ Ioi s) ∩ Ici 0 =
      (fun x : ℝ => x - s) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ioi 0) := by
    have key : ∀ x : ℝ, (s : ℝ) < x → x.toNNReal - s = (x - s).toNNReal := fun x hx => by
      have h0 : 0 ≤ x := s.2.trans hx.le
      rw [← NNReal.coe_inj, NNReal.coe_sub ((Real.le_toNNReal_iff_coe_le h0).2 hx.le),
        Real.coe_toNNReal x h0,
        Real.coe_toNNReal _ (sub_nonneg.2 hx.le)]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ici]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      have h3 : (s : ℝ) < x := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0] at h2
        exact h2
      rw [key x h3] at h1
      exact ⟨h1, sub_pos.2 h3⟩
    · rintro ⟨h1, h2⟩
      have h3 : (s : ℝ) < x := sub_pos.1 h2
      have h0 : 0 ≤ x := s.2.trans h3.le
      refine ⟨⟨by rwa [key x h3], ?_⟩, h0⟩
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0]
      exact h3
  rw [h]
  have h1 : volume ((fun x : ℝ => x - s) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ioi 0)) =
    volume (Real.toNNReal ⁻¹' A ∩ Ioi 0) := by
    simp only [sub_eq_add_neg]
    exact measure_preimage_add_right volume _ _
  rw [h1]
  exact measure_congr (ae_eq_set_inter (ae_eq_refl _) Ioi_ae_eq_Ici)

lemma isPoisson_shiftM (hN : IsPoisson N (stableInt β) P) (s : ℝ≥0) :
    IsPoisson (fun ω => shiftM s (N ω)) (stableInt β) P := by
  have h := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict hN (measurableSet_Ioi.prod .univ :
    MeasurableSet (Ioi s ×ˢ univ)))
    (measurable_shift_point s)
  have he : ((stableInt β).restrict (Ioi s ×ˢ univ)).map (fun p => (p.1 - s, p.2)) = stableInt β :=
    by
    have h1 : (stableInt β).restrict (Ioi s ×ˢ univ) =
      (leb.restrict (Ioi s)).prod (stableJumps β) := by
      unfold stableInt
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have h2 : (fun p : ℝ≥0 × ℝ≥0 => (p.1 - s, p.2)) = Prod.map (fun v => v - s) id := rfl
    have h3 : Measurable fun v : ℝ≥0 => v - s := measurable_id.sub_const s
    rw [h1, h2]
    refine (Measure.map_prod_map _ _ h3 measurable_id).symm.trans ?_
    rw [leb_shift, Measure.map_id]
    rfl
  rwa [he] at h

lemma lab_shiftM (s : ℝ≥0) (m : Measure (ℝ≥0 × ℝ≥0)) (u : ℝ≥0) : lab (shiftM s m) (Iic u) =
  lab m (Ioc s (s + u)) := by
  have h : (fun p : ℝ≥0 × ℝ≥0 => (p.1 - s, p.2)) ⁻¹' (Iic u ×ˢ univ) ∩ Ioi s ×ˢ univ =
    Ioc s (s + u) ×ˢ univ := by
    ext ⟨a, b⟩
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_univ, and_true, mem_Ioi, mem_Ioc]
    rw [tsub_le_iff_left, and_comm]
  have hB : MeasurableSet (Iic u ×ˢ (univ : Set ℝ≥0)) := measurableSet_Iic.prod .univ
  rw [lab_apply _ measurableSet_Iic, lab_apply _ measurableSet_Ioc, shiftM,
    setLIntegral_map hB measurable_size (measurable_shift_point s),
      Measure.restrict_restrict (measurable_shift_point s hB), h]

lemma subT_shiftM (hm : Good m) (s u : ℝ≥0) : (subT (shiftM s m) u : ℝ) =
  subT m (s + u) - subT m s := by
  have h : lab m (Ioc s (s + u)) ≠ ⊤ := ne_top_of_le_ne_top (hm.fin (s + u)) (measure_mono
    Ioc_subset_Iic_self)
  have h1 : subT m (s + u) = subT m s + subT (shiftM s m) u := by
    rw [subT_eq (shiftM s m), lab_shiftM, ← ENNReal.coe_inj, ENNReal.coe_add, coe_subT hm,
      coe_subT hm,
      ENNReal.coe_toNNReal h, lab_Iic_add m (le_self_add : s ≤ s + u)]
  rw [h1, NNReal.coe_add, add_sub_cancel_left]

lemma sub_indepIncrements (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    HasIndepIncrements (fun v ω => (subT (N ω) v : ℝ)) P := by
  intro n t ht
  set S : Fin n → Set (ℝ≥0 × ℝ≥0) := fun i => Ioc (t i.castSucc) (t i.succ) ×ˢ univ with hS
  have hSm : ∀ i, MeasurableSet (S i) := fun i => measurableSet_Ioc.prod .univ
  have hd : Pairwise (Function.onFun Disjoint S) := by
    have key : ∀ i j : Fin n, i < j → Disjoint (S i) (S j) := fun i j hij => by
      refine disjoint_left.2 fun p hi hj => ?_
      have h1 : t i.succ ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.2 hij)
      exact (hi.1.2.trans h1).not_gt hj.1.1
    intro i j hij
    rcases hij.lt_or_gt with h | h
    exacts [key i j h, (key j i h).symm]
  have hi := MoT.POIA.iIndepFun_restrict hN (MoT.POIA.aemeasurable hN) hSm hd
  have hg : Measurable fun ν : Measure (ℝ≥0 × ℝ≥0) => (∫⁻ p, (p.2 : ℝ≥0∞) ∂ν).toReal :=
    (Measure.measurable_lintegral measurable_size).ennreal_toReal
  refine (hi.comp (fun _ ν => (∫⁻ p, (p.2 : ℝ≥0∞) ∂ν).toReal) fun _ => hg).congr fun i => ?_
  filter_upwards [ae_good hβ hN] with ω hm
  have h1 : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_lt_succ (i := i)).le
  have h2 : lab (N ω) (Ioc (t i.castSucc) (t i.succ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hm.fin (t i.succ)) (measure_mono Ioc_subset_Iic_self)
  have h3 : (subT (N ω) (t i.succ) : ℝ≥0∞) =
      subT (N ω) (t i.castSucc) + lab (N ω) (Ioc (t i.castSucc) (t i.succ)) := by
    rw [coe_subT hm, coe_subT hm, lab_Iic_add _ h1]
  have h4 := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_add ENNReal.coe_ne_top h2, ENNReal.coe_toReal, ENNReal.coe_toReal] at h4
  rw [Function.comp_apply, ← lab_apply _ measurableSet_Ioc, h4, add_sub_cancel_left]

lemma sub_stationary (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) {s t : ℝ≥0} (hst :
  s ≤ t) :
    IdentDistrib (fun ω => (subT (N ω) t : ℝ) - subT (N ω) s) (fun ω => (subT (N ω) (t - s) : ℝ)) P
      P := by
  have h := isPoisson_shiftM hN s
  have hi := MoT.POIA.identDistrib h hN (MoT.POIA.aemeasurable h) (MoT.POIA.aemeasurable hN)
  have hg : Measurable fun ν : Measure (ℝ≥0 × ℝ≥0) => ((subT ν (t - s) : ℝ≥0) : ℝ) := by
    have h1 : Measurable fun ν : Measure (ℝ≥0 × ℝ≥0) => ∫⁻ p in Iic (t - s) ×ˢ univ,
      (p.2 : ℝ≥0∞) ∂ν := by
      have hB : MeasurableSet (Iic (t - s) ×ˢ (univ : Set ℝ≥0)) := measurableSet_Iic.prod .univ
      simp_rw [← lintegral_indicator hB]
      exact Measure.measurable_lintegral (measurable_size.indicator hB)
    exact h1.ennreal_toNNReal.coe_nnreal_real
  have h2 := hi.comp hg
  have h3 : (fun ω => ((subT (shiftM s (N ω)) (t - s) : ℝ≥0) : ℝ)) =ᵐ[P]
      fun ω => (subT (N ω) t : ℝ) - subT (N ω) s := by
    filter_upwards [ae_good hβ hN] with ω hm
    rw [subT_shiftM hm, add_tsub_cancel_of_le hst]
  have hm : AEMeasurable (fun ω => (subT (N ω) t : ℝ) - subT (N ω) s) P :=
    (aemeasurable_subT hN t).coe_nnreal_real.sub (aemeasurable_subT hN s).coe_nnreal_real
  exact (IdentDistrib.of_ae_eq (h2.aemeasurable_fst) h3).symm.trans h2

theorem sub_stable (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    IsStableSub β 1 (fun v ω => (subT (N ω) v : ℝ)) P := by
  refine
    { meas := fun t => (aemeasurable_subT hN t).coe_nnreal_real
      zero := ?_
      indep := sub_indepIncrements hβ hN
      stat := fun s t hst => sub_stationary hβ hN hst
      cadlag := ?_
      mono := ?_
      laplace := ?_ }
  · filter_upwards [ae_good hβ hN] with ω hm
    simp [subT_zero hm]
  · filter_upwards [ae_good hβ hN] with ω hm
    have hmono : Monotone fun v => (subT (N ω) v : ℝ) := fun a b hab =>
      NNReal.coe_le_coe.2 ((strictMono_subT hm).monotone hab)
    exact ⟨fun x => NNReal.continuous_coe.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_subT hm x),
      fun x => ⟨_, hmono.tendsto_leftLim x⟩⟩
  · filter_upwards [ae_good hβ hN] with ω hm a b hab
    exact NNReal.coe_le_coe.2 ((strictMono_subT hm).monotone hab)
  · intro v q hq
    have h1 : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-q * (subT (N ω) v : ℝ))) =
        MoT.POIA.nexp (ENNReal.ofReal q * lab (N ω) (Iic v)) := by
      filter_upwards [ae_good hβ hN] with ω hm
      rw [← coe_subT hm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hq,
        MoT.POIA.nexp_ofReal (mul_nonneg hq (NNReal.coe_nonneg _)), neg_mul]
    have h2 : AEStronglyMeasurable (fun ω => Real.exp (-q * (subT (N ω) v : ℝ))) P :=
      (Real.measurable_exp.comp_aemeasurable
        ((aemeasurable_subT hN v).coe_nnreal_real.const_mul (-q))).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => (Real.exp_pos _).le) h2,
      lintegral_congr_ae h1,
      laplace_lab hβ hN measurableSet_Iic hq, leb_Iic, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      MoT.POIA.nexp_ofReal (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg hq _)),
      ENNReal.toReal_ofReal (Real.exp_pos _).le, one_mul]

theorem sub_strictMono (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, StrictMono (subT (N ω)) ∧ Tendsto (subT (N ω)) atTop atTop := by
  filter_upwards [ae_good hβ hN] with ω hm
  exact ⟨strictMono_subT hm, tendsto_atTop_subT hm⟩

theorem sub_range (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, leb (subRange (N ω)) = 0 ∧ ∀ a b : ℝ≥0, IsGap (subRange (N ω)) a b ↔
      ∃ v : ℝ≥0, Function.leftLim (subT (N ω)) v = a ∧ subT (N ω) v = b ∧ a < b := by
  filter_upwards [ae_good hβ hN] with ω hm
  exact ⟨leb_subRange hm, isGap_subRange_iff hm⟩

end MoT.Pf.S02_B3
