import IGBlueprint.Lib.N53_1FinHMrk
import IGBlueprint.Lib.N53_1FinRSmp
import IGBlueprint.Lib.N29_12FinArc
import IGBlueprint.Lib.N1_1LiftCut

/-!
# Node 53.1, `HitStep`: equal samples mean equal paths

`same_path`: two arms with the same samples are the same path up to one change of clock. `after_arc`: the piece between two samples.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol LocArc arc_eq arc_of_fol)
open IGBlueprint.Lib.N29_12Fin (fol_of_arcs part_arc)
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt sample_iff lifted_eq)

variable {a b : OffRay}

theorem size_of_lifted {s t : ℝ} (h : a.liftedPart s = b.liftedPart t) : a.size s = b.size t := by
  unfold OffRay.size; rw [h]

theorem size_zero (ha : Arcy a) : a.size 0 = 0 := by
  have h1 : (a.liftedPart 0).start = pt (a.u 0) := by
    rw [lifted_eq, arc_eq le_rfl ha.1.continuousOn, N4_3Rep.start_ofRaw]
    show pt (a.u (0 + (0 - 0) * _)) = _
    simp
  have h2 : (a.liftedPart 0).part 0 0 = a.liftedPart 0 := N17_2Chart.ofFun_congr fun q => by
    have h3 : (a.liftedPart 0).run 0 = pt (a.u 0) := h1
    simp [h3]
  have h4 := N1_1.Lc_part (a.liftedPart 0) (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [h2, zero_mul] at h4
  exact h4

theorem size_inj (ha : Arcy a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : a.size s = a.size t) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (size_lt ha hs h1).ne
  · exact h1
  · exact absurd h (size_lt ha ht h1).ne'

/-- The matching of the two paths up to a sample. -/
theorem fol_sample (ha : Arcy a) (hb : Arcy b) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : a.liftedPart s = b.liftedPart t) :
    ∃ ς, ς 0 = 0 ∧ ς s = t ∧ Fol a.u b.u 0 s ς := by
  rw [lifted_eq, lifted_eq] at h
  exact fol_of_arcs hs ht ha.1.continuousOn (fun q hq => ha.locArc hq.1) hb.1.continuousOn (fun q hq => hb.locArc hq.1) h

/-- The matching keeps the size. -/
theorem fol_size (ha : Arcy a) (hb : Arcy b) {s r : ℝ} {ς : ℝ → ℝ} (h0 : ς 0 = 0) (h : Fol a.u b.u 0 s ς) (hr : r ∈ Icc 0 s) :
    0 ≤ ς r ∧ b.size (ς r) = a.size r := by
  rcases hr.1.lt_or_eq with h1 | rfl
  · have h2 : Fol a.u b.u 0 r ς := ⟨h.cont.mono (Icc_subset_Icc le_rfl hr.2), h.mono.mono (Icc_subset_Icc le_rfl hr.2),
      fun q hq => h.pos q ⟨hq.1, hq.2.trans hr.2⟩⟩
    have h3 : 0 < ς r := h0 ▸ h.mono ⟨le_rfl, hr.1.trans hr.2⟩ hr h1
    refine ⟨h3.le, ?_⟩
    have h4 := arc_of_fol h1 ha.1.continuousOn hb.1.continuousOn h2
    rw [h0] at h4
    refine size_of_lifted ?_
    rw [lifted_eq, lifted_eq, h4]
  · refine ⟨h0.ge, size_of_lifted ?_⟩
    rw [h0]
    refine N17_2Chart.ofFun_congr fun q => ?_
    have := h.pos 0 hr
    rw [h0] at this
    simp [this]

/-- **Equal samples mean equal paths.** -/
theorem same_path (ha : Arcy a) (hb : Arcy b) (h : a.sample = b.sample) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContinuousOn φ (Ici 0) ∧ StrictMonoOn φ (Ici 0) ∧ Tendsto φ atTop atTop ∧ ∀ s ≥ 0, a.u s = b.u (φ s) := by
  have key : ∀ {a b : OffRay}, Arcy a → Arcy b → a.sample = b.sample → ∀ s > 0, ∃ t ≥ s, ∃ t' > 0, a.liftedPart t = b.liftedPart t' := by
    intro a b ha hb h s hs
    obtain ⟨t, ht, q, hq⟩ := exists_sample ha hs
    obtain ⟨t₁, h1, h2, h3⟩ := (sample_iff ha).1 hq
    obtain ⟨t', h4, h5, h6⟩ := (sample_iff hb).1 (h ▸ hq)
    have e : t₁ = t := size_inj ha h1 (hs.le.trans ht) (size_of_lifted h3)
    refine ⟨t, ht, t', lt_of_le_of_ne h4 ?_, h6.symm⟩
    rintro rfl
    have h7 := size_of_lifted h6
    have h9 : b.size 0 = a.size 0 := by
      rw [size_zero ha, size_zero hb]
    rw [h9] at h7
    exact (size_lt ha le_rfl (hs.trans_le ht)).ne h7
  have h1 : ∀ s : ℝ, ∃ s' : ℝ, 0 ≤ s → 0 ≤ s' ∧ b.size s' = a.size s := fun s => by
    by_cases hs : 0 ≤ s
    · obtain ⟨t, ht, t', ht', h2⟩ := key ha hb h (s + 1) (by linarith)
      obtain ⟨ς, h3, -, h4⟩ := fol_sample ha hb (by linarith) ht' h2
      exact ⟨ς s, fun _ => fol_size ha hb h3 h4 ⟨hs, by linarith⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose φ hφ using h1
  have h2 : ∀ s > 0, ∃ t ≥ s, ∃ ς, Fol a.u b.u 0 t ς ∧ EqOn φ ς (Icc 0 t) := fun s hs => by
    obtain ⟨t, ht, t', ht', h2⟩ := key ha hb h s hs
    obtain ⟨ς, h3, -, h4⟩ := fol_sample ha hb (by linarith) ht' h2
    refine ⟨t, ht, ς, h4, fun r hr => ?_⟩
    obtain ⟨h5, h6⟩ := fol_size ha hb h3 h4 hr
    exact size_inj hb (hφ r hr.1).1 h5 ((hφ r hr.1).2.trans h6.symm)
  have hm : StrictMonoOn φ (Ici 0) := fun s hs t ht hst => by
    obtain ⟨T, hT, ς, h3, h4⟩ := h2 t (lt_of_le_of_lt hs hst)
    rw [h4 ⟨hs, hst.le.trans hT⟩, h4 ⟨ht, hT⟩]
    exact h3.mono ⟨hs, hst.le.trans hT⟩ ⟨ht, hT⟩ hst
  refine ⟨φ, ?_, fun s hs => ?_, hm, ?_, fun s hs => ?_⟩
  · refine size_inj hb (hφ 0 le_rfl).1 le_rfl ((hφ 0 le_rfl).2.trans ?_)
    rw [size_zero ha, size_zero hb]
  · obtain ⟨T, hT, ς, h3, h4⟩ := h2 (s + 1) (by have : (0:ℝ) ≤ s := hs; linarith)
    have hsT : s < T := by linarith
    refine ((h3.cont.congr h4) s ⟨hs, hsT.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsT)] with r h5 h6 using ⟨h5, le_of_lt h6⟩
  · refine tendsto_atTop.2 fun N => ?_
    obtain ⟨t', ht', t, ht, h3⟩ := key hb ha h.symm (max N 1) (by positivity)
    have h4 : φ t = t' := size_inj hb (hφ t ht.le).1 ((by positivity : (0:ℝ) ≤ max N 1).trans ht') ((hφ t ht.le).2.trans (size_of_lifted h3).symm)
    filter_upwards [eventually_ge_atTop t] with r hr
    exact ((le_max_left N 1).trans (ht'.trans h4.ge)).trans (hm.monotoneOn ht.le (ht.le.trans hr) hr)
  · obtain ⟨T, hT, ς, h3, h4⟩ := h2 (s + 1) (by linarith)
    rw [h4 ⟨hs, by linarith⟩]
    exact (h3.pos s ⟨hs, by linarith⟩).symm

/-- A simple piece of a continuous path. -/
theorem arc_arc {u : ℝ → ℂ} {t₁ t₂ : ℝ} (hu : Continuous u) (h12 : t₁ < t₂) (hi : InjOn u (Icc t₁ t₂)) :
    Arc (N28_2Fin.arc u t₁ t₂) u t₁ t₂ := by
  have h0 : 0 < t₂ - t₁ := sub_pos.2 h12
  have hm : ∀ x : unitInterval, t₁ + (t₂ - t₁) * (x : ℝ) ∈ Icc t₁ t₂ := fun x => by
    constructor <;> nlinarith [x.2.1, x.2.2]
  refine ⟨h12, hu.continuousOn, hi, ?_, ?_, ?_, ?_⟩ <;> rw [arc_eq h12.le hu.continuousOn]
  · refine N4_5B.simple_ofRaw fun x y h => Subtype.ext ?_
    have h1 := hi (hm x) (hm y) (OnePoint.coe_injective h)
    exact mul_left_cancel₀ h0.ne' (add_left_cancel h1)
  · rw [N15_3G1Cut.trace_ofRaw]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨_, hm q, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨⟨(q - t₁) / (t₂ - t₁), div_nonneg (by linarith [hq.1]) h0.le, (div_le_one h0).2 (by linarith [hq.2])⟩, ?_⟩
      show pt (u (t₁ + (t₂ - t₁) * ((q - t₁) / (t₂ - t₁)))) = _
      rw [mul_div_cancel₀ _ h0.ne', add_sub_cancel]
  · rw [N4_3Rep.start_ofRaw]
    show pt (u (t₁ + (t₂ - t₁) * ((0 : unitInterval) : ℝ))) = _
    simp
  · rw [N4_3Rep.finish_ofRaw]
    show pt (u (t₁ + (t₂ - t₁) * ((1 : unitInterval) : ℝ))) = _
    simp

/-- **The piece between two samples** is the arc between the two times. -/
theorem after_arc (ha : Arcy a) {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h12 : t₁ < t₂) :
    (a.liftedPart t₂).after (a.liftedPart t₁) = N28_2Fin.arc a.u t₁ t₂ := by
  have ht : 0 < t₂ := h1.trans_lt h12
  let β : ℝ → ℂ := fun x => a.u (t₂ * x)
  have hβ : Continuous β := ha.1.comp (continuous_const.mul continuous_id)
  obtain ⟨E, hE⟩ := part_arc hβ.continuousOn fun q hq => N46_2Fin.LocArc.scale ht (ha.locArc (mul_pos ht hq.1))
  have hc : t₁ / t₂ ∈ unitInterval := ⟨by positivity, (div_le_one ht).2 h12.le⟩
  have h2 := hE 0 ⟨t₁ / t₂, hc⟩ hc.1
  have h3 := hE ⟨t₁ / t₂, hc⟩ 1 hc.2
  have e0 : ((E 0 : unitInterval) : ℝ) = 0 := by rw [N1_2.orderIso_zero]; rfl
  have e0' : ((E 1 : unitInterval) : ℝ) = 1 := by rw [N1_2.orderIso_one]; rfl
  have e1 : N28_2Fin.arc β 0 1 = a.liftedPart t₂ := N17_2Chart.ofFun_congr fun q => by simp [β]
  have e2 : N28_2Fin.arc β 0 (t₁ / t₂) = a.liftedPart t₁ := N17_2Chart.ofFun_congr fun q => by
    show pt (a.u (t₂ * (0 + (t₁ / t₂ - 0) * q))) = _
    congr 2; field_simp; ring
  have e3 : N28_2Fin.arc β (t₁ / t₂) 1 = N28_2Fin.arc a.u t₁ t₂ := N17_2Chart.ofFun_congr fun q => by
    show pt (a.u (t₂ * (t₁ / t₂ + (1 - t₁ / t₂) * q))) = _
    congr 2; field_simp
  have hL : 0 < N1_1.Lc (a.liftedPart t₂) := by
    have := size_lt ha le_rfl ht
    rwa [size_zero ha] at this
  rw [e0, e1] at h2
  rw [e0', e1] at h3
  rw [← h2.trans e2, N1_1.after_part _ (E _).2 hL, h3]
  exact e3

end IGBlueprint.Lib.N53_1Fin
