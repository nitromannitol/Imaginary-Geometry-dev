import IGBlueprint.Lib.N46_3FinVis
import IGBlueprint.Lib.N46_3FinGdXPhy
import IGBlueprint.Lib.N16_1FinThr
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N11_2FinBoxC
import IGBlueprint.Lib.HydroTrack

/-!
# Node 46.3, `GoodStep`: initial pieces of the chord and of its projection

For a chord `c` of the packed strip with the path `X = lin c`: `thr_x`: the projection up to its first visit to `z` is the past of `X` at the first
visit. `thr_c`: the chord up to a point of the strip projects to the past of `X` at one time. `zero_comp`: the component of zero on the sphere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The clock of the real line. -/
def kc (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

theorem kc_mem (t : ℝ) : kc t ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos t
  exact ⟨by unfold kc; positivity, by unfold kc; rw [div_lt_one (by linarith)]; linarith⟩

theorem kc_mono : StrictMono kc := fun s t hst => by
  have h := Real.exp_pos s
  have h' := Real.exp_pos t
  unfold kc
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [Real.exp_lt_exp.2 hst]

theorem kc_surj {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ t, kc t = s := by
  have h1 : 0 < s / (1 - s) := div_pos hs.1 (by linarith [hs.2])
  refine ⟨Real.log (s / (1 - s)), ?_⟩
  unfold kc
  rw [Real.exp_log h1]
  have h2 : (1:ℝ) - s ≠ 0 := by linarith [hs.2]
  field_simp; ring

variable {c : Curve} {z u : ℂ}

theorem packed_unpack (w : ℂ) : packed (unpack (packed w)) = packed w := Classical.epsilon_spec (p := fun v => packed v = packed w) ⟨w, rfl⟩

theorem packed_injective : Function.Injective packed := fun _ _ h => pk_injective (OnePoint.coe_injective h)

theorem run_kc (E : Ends c) (t : ℝ) : c.run (kc t) = packed ((lin c).L t) := by
  obtain ⟨w, hw⟩ := E.inner _ (kc_mem t)
  show _ = packed (unpack (c.run (kc t)))
  rw [hw, packed_unpack]

/-- The path of the projection in the clock of the chord. -/
def fx (c : Curve) (t : ℝ) : Sph := expPacked (c.run t)

theorem fx_kc (E : Ends c) (t : ℝ) : fx c (kc t) = pt ((lin c).X t) := by
  unfold fx; rw [run_kc E, packed_eq, N34_5FinPrj.expPacked_pk]; rfl

theorem fx_zero (E : Ends c) : fx c 0 = pole := by
  unfold fx; rw [show c.run 0 = pt 1 from E.start]; exact N42_4Fin.expPacked_one

theorem fx_one (E : Ends c) : fx c 1 = pt 0 := by
  unfold fx; rw [show c.run 1 = pt (-1) from E.finish]; exact N42_4Fin.expPacked_neg

theorem run_mem (E : Ends c) {t : ℝ} (ht : t ∈ I) : c.run t ∈ pt '' {w | w ∈ Diam ∨ w = 1 ∨ w = -1} := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact ⟨1, .inr (.inl rfl), E.start.symm⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact ⟨-1, .inr (.inr rfl), E.finish.symm⟩
  obtain ⟨w, hw⟩ := E.inner t ⟨h0, h1⟩
  exact ⟨pk w, .inl (pk_mem w), hw.symm⟩

theorem fx_cont (E : Ends c) : ContinuousOn (fx c) I := by
  have h1 : ContinuousOn expPacked (pt '' {w | w ∈ Diam ∨ w = 1 ∨ w = -1}) := by
    rintro _ ⟨w, hw, rfl⟩
    have h3 := N42_4Fin.expPacked_cont w hw
    show Tendsto expPacked (𝓝[pt '' _] _) _
    rw [show 𝓝[pt '' {w | w ∈ Diam ∨ w = 1 ∨ w = -1}] (pt w) = map pt (𝓝[{w | w ∈ Diam ∨ w = 1 ∨ w = -1}] w) from
      (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
    exact h3
  exact h1.comp (N1_2.continuousOn_run c) fun t ht => run_mem E ht

/-- The past on the sphere. -/
def Pst (d : InwardLift) (t : ℝ) : Region := insert pole (pt '' (d.X '' Iic t))

/-- **The projection up to its first visit.** -/
theorem thr_x (E : Ends c) {t : ℝ} (h1 : (lin c).X t = z) (h2 : ∀ s < t, (lin c).X s ≠ z) :
    ((c.map expPacked).through {pt z}).trace = Pst (lin c) t := by
  have hc := fx_cont E
  have hL := N16_1Fin.clock_of_ne hc (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (by rw [fx_zero E, fx_one E]; exact (OnePoint.coe_ne_infty _).symm)
  have hfz : ∀ s ∈ I, s < kc t → fx c s ≠ pt z := fun s hs hst he => by
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [fx_zero E] at he; exact (OnePoint.coe_ne_infty _) he.symm
    · obtain ⟨r, rfl⟩ := kc_surj ⟨h0, hst.trans (kc_mem t).2⟩
      rw [fx_kc E] at he
      exact h2 r (kc_mono.lt_iff_lt.1 hst) (OnePoint.coe_injective he)
  have hin : ∀ r ≤ t, pt ((lin c).X r) ∈ ((Curve.ofFun (fx c)).through {pt z}).trace := fun r hr =>
    N16_1Fin.mem_through_of hc hL (Ioo_subset_Icc_self (kc_mem r)) (fx_kc E r) fun s hs hsr =>
      hfz s hs (hsr.trans_le (kc_mono.monotone hr))
  show ((Curve.ofFun (fx c)).through {pt z}).trace = _
  refine Subset.antisymm (fun q hq => ?_) ?_
  · by_cases hqz : q = pt z
    · exact .inr ⟨z, ⟨t, mem_Iic.2 le_rfl, h1⟩, hqz.symm⟩
    · obtain ⟨s, hs, rfl, h3⟩ := N16_1Fin.of_mem_through hc hL hqz hq
      have h4 : s ≤ kc t := by
        by_contra hlt
        exact h3 (kc t) (Ioo_subset_Icc_self (kc_mem t)) (not_le.1 hlt) (by rw [fx_kc E, h1])
      rcases hs.1.eq_or_lt with rfl | h0
      · exact .inl (fx_zero E)
      · obtain ⟨r, rfl⟩ := kc_surj ⟨h0, h4.trans_lt (kc_mem t).2⟩
        exact .inr ⟨_, ⟨r, mem_Iic.2 (kc_mono.le_iff_le.1 h4), rfl⟩, (fx_kc E r).symm⟩
  · rintro _ (rfl | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    · exact N16_1Fin.mem_through_of hc hL ⟨le_rfl, zero_le_one⟩ (fx_zero E) fun s hs hs0 => absurd hs.1 (not_le.2 hs0)
    · exact hin r hr

/-- **The chord up to a point of the strip.** -/
theorem thr_c (E : Ends c) (h : packed u ∈ c.trace) : ∃ t, (lin c).L t = u ∧
    (c.through {packed u}).trace = c.run '' Icc 0 (kc t) ∧ expPacked '' (c.through {packed u}).trace = Pst (lin c) t := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec h
  set T := c.firstTime {packed u}
  have h3 := N16_1Fin.trace_through (r := packed u) c
  have hne : ∀ x : ℂ, x = 1 ∨ x = -1 → packed u ≠ pt x := fun x hx e => by
    have h4 : pk u = x := OnePoint.coe_injective e
    have h5 : |(pk u).re| + |(pk u).im| < 1 := pk_mem u
    rw [h4] at h5
    rcases hx with rfl | rfl <;> norm_num at h5
  have h0 : 0 < T := lt_of_le_of_ne h1.1 fun e => hne 1 (.inl rfl) (by rw [← h2, ← e]; exact E.start)
  have h1' : T < 1 := lt_of_le_of_ne h1.2 fun e => hne (-1) (.inr rfl) (by rw [← h2, e]; exact E.finish)
  obtain ⟨t, ht⟩ := kc_surj ⟨h0, h1'⟩
  have h4 : (c.through {packed u}).trace = c.run '' Icc 0 (kc t) := by rw [h3, ht]
  refine ⟨t, packed_injective (by rw [← run_kc E, ht, h2]), h4, ?_⟩
  rw [h4, image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact .inl (fx_zero E)
    · obtain ⟨r, rfl⟩ := kc_surj ⟨hs0, hs.2.trans_lt (kc_mem t).2⟩
      exact .inr ⟨_, ⟨r, mem_Iic.2 (kc_mono.le_iff_le.1 hs.2), rfl⟩, (fx_kc E r).symm⟩
  · rintro _ (rfl | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, (kc_mem t).1.le⟩, fx_zero E⟩
    · exact ⟨kc r, ⟨(kc_mem r).1.le, kc_mono.monotone hr⟩, fx_kc E r⟩

/-- **The component of zero.** -/
theorem zero_comp (d : InwardLift) (t : ℝ) : zeroComponent (Pst d t) = pt '' d.dom t := by
  have h1 : (Pst d t)ᶜ = pt '' (d.X '' Iic t)ᶜ := by
    ext x
    induction x using OnePoint.rec with
    | infty => exact ⟨fun h => absurd (Or.inl rfl) h, fun ⟨w, _, hw⟩ => absurd hw (OnePoint.coe_ne_infty _)⟩
    | coe x =>
      constructor
      · exact fun h => ⟨x, fun hx => h (.inr ⟨x, hx, rfl⟩), rfl⟩
      · rintro ⟨w, hw, e⟩ (h | ⟨v, hv, e'⟩)
        · exact OnePoint.coe_ne_infty _ h
        · have e1 : v = w := OnePoint.coe_injective (e'.trans e.symm)
          exact hw (e1 ▸ hv)
  unfold zeroComponent InwardLift.dom
  rw [h1, HydroTrack.pt_image_connectedComponentIn]

theorem pst_inj {d : InwardLift} (hd : d.valid) {s t : ℝ} (h : Pst d s = Pst d t) : s = t := by
  have h1 : d.dom s = d.dom t := OnePoint.coe_injective.image_injective (((zero_comp d s).symm.trans (congrArg zeroComponent h)).trans (zero_comp d t))
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hd.2.2.2.2.2.1 _ _ hlt).ne h1.symm
  · exact (hd.2.2.2.2.2.1 _ _ hlt).ne h1

theorem zero_not (E : Ends c) (h : packed u ∉ c.trace) : pt 0 ∈ expPacked '' (c.through {packed u}).trace := by
  rw [N11_2FinBox.through_none (by rw [Set.disjoint_singleton_right]; exact h)]
  exact ⟨c.run 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fx_one E⟩

end IGBlueprint.Lib.N46_3Fin
