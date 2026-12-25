import MoT.S13P1Def
import MoT.S13R1H
import MoT.S13OA
import MoT.S03A4G

/-!
# 13.P1, part A: the length on one edge

* `edgeReads_of_length`: `LengthReadings` gives `EdgeReads` on both rays; that the limit exists in a chart follows because the measure is not zero.
* `EdgeReads.move`: the readings go through every chart which carries one edge into the other (charts of pieces, dilations).
* `lengthReadings_of_rays`: the readings on both rays together give `LengthReadings`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S03A2
open QuantumZipper (IsVagueLimitOnR)
open scoped ENNReal

namespace MoT.S13P1

variable {γ : ℝ} {h : HField} {I J : Set ℝ}

theorem flat (hI : IsOpen I) : FlatEdge hWin I := ⟨hI, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem edgeChart {ψ : ℂ → ℂ} {g : ℝ → ℝ} (hψ : Conf ψ hWin hWin) (hI : IsOpen I)
    (hg : ∀ x ∈ I, g x ∈ J ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) : EdgeChart ψ hWin hWin I J g := ⟨hψ, flat hI, hg⟩

theorem qLenOn_eq (hI : IsOpen I) {ν : Measure ℝ} (H : IsVagueLimitOnR I (lenSeq γ h) ν) : qLenOn γ I h = ν := by
  have he : ∃ ν, IsVagueLimitOnR I (lenSeq γ h) ν := ⟨ν, H⟩
  have h1 : qLenOn γ I h = he.choose := dite_eq_left he
  rw [h1]
  exact Vg.unique hI he.choose_spec H

/-- A measure which is not the default value is a limit. -/
theorem limit_of_ne (H : I.Nonempty → qLenOn γ I h ≠ 0) : IsVagueLimitOnR I (lenSeq γ h) (qLenOn γ I h) := by
  by_cases he : ∃ ν, IsVagueLimitOnR I (lenSeq γ h) ν
  · have h1 : qLenOn γ I h = he.choose := dite_eq_left he
    rw [h1]; exact he.choose_spec
  · rcases I.eq_empty_or_nonempty with rfl | hn
    · refine absurd ⟨0, by simp, by simp, fun f _ _ h3 => ?_⟩ he
      have : f = 0 := by
        funext x
        exact image_eq_zero_of_notMem_tsupport fun hx => (h3 hx).elim
      simp [this]
    · exact absurd (dite_eq_right he) (H hn)

/-- The image of an open set under a continuous injective function has positive length. -/
theorem pos_image {ν : Measure ℝ} (hd : diffuseSupport J ν) {g : ℝ → ℝ} (hc : ContinuousOn g I) (hi : InjOn g I) (hm : MapsTo g I J) (hI : IsOpen I)
    (hn : I.Nonempty) : 0 < ν (g '' I) := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hI x hx
  have hs : uIcc x (x + ε / 2) ⊆ I := by
    rw [uIcc_of_le (by linarith)]
    intro z hz
    refine hb ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hne : g x ≠ g (x + ε / 2) := fun e => by
    have := hi (hs left_mem_uIcc) (hs right_mem_uIcc) e
    linarith
  have h1 : uIcc (g x) (g (x + ε / 2)) ⊆ g '' I := (intermediate_value_uIcc (hc.mono hs)).trans (image_mono hs)
  have h2 : Ioo (min (g x) (g (x + ε / 2))) (max (g x) (g (x + ε / 2))) ⊆ g '' I := Ioo_subset_Icc_self.trans h1
  refine (hd.2 _ (h2.trans hm.image_subset) isOpen_Ioo (nonempty_Ioo.2 ?_)).trans_le (measure_mono h2)
  exact min_lt_max.2 hne

/-- The readings from the values alone. -/
theorem EdgeReads.of_values (hJ : IsOpen J) (hd : diffuseSupport J (qLenOn γ J h))
    (H : ∀ ψ : ℂ → ℂ, Conf ψ hWin hWin → ∀ I : Set ℝ, IsOpen I → ∀ g : ℝ → ℝ,
      (∀ x ∈ I, g x ∈ J ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) →
      ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin ψ h) B = qLenOn γ J h (g '' B)) : EdgeReads γ J h := by
  refine ⟨fun ψ hψ I hI g hg => ⟨limit_of_ne fun hn h0 => ?_, H ψ hψ I hI g hg⟩, hd⟩
  have hE := edgeChart hψ hI hg
  have h1 := pos_image hd (S03A4.edge_cont (flat hJ) hE) (S03A4.edge_inj (flat hJ) hE) (fun x hx => (hg x hx).1) hI hn
  rw [← H ψ hψ I hI g hg I Subset.rfl hI.measurableSet, h0] at h1
  simp at h1

theorem edgeReads_of_length (H : LengthReadings γ h) : EdgeReads γ {0}ᶜ h :=
  EdgeReads.of_values isOpen_compl_singleton H.diffuse H.chart

theorem EdgeReads.limit (H : EdgeReads γ J h) (hJ : IsOpen J) : IsVagueLimitOnR J (lenSeq γ h) (qLenOn γ J h) := by
  have h1 := (H.chart id ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩ J hJ (fun x => x) fun x hx => ⟨hx, tendsto_id.mono_left nhdsWithin_le_nhds⟩).1
  rwa [chg_id] at h1

/-- **The readings go through charts of edges.** -/
theorem EdgeReads.move (H : EdgeReads γ J h) (hJ : IsOpen J) {F : ℂ → ℂ} (hF : Conf F hWin hWin) (hI : IsOpen I) {G : ℝ → ℝ}
    (hG : ∀ x ∈ I, G x ∈ J ∧ Tendsto F (𝓝[points hWin] (x : ℂ)) (𝓝 (G x : ℂ))) :
    EdgeReads γ I (chg γ hWin F h) ∧ ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin F h) B = qLenOn γ J h (G '' B) := by
  have hE := edgeChart hF hI hG
  have hc := S03A4.edge_cont (flat hJ) hE
  have hi := S03A4.edge_inj (flat hJ) hE
  obtain ⟨hl, hv⟩ := H.chart F hF I hI G hG
  refine ⟨⟨fun ψ hψ K hK g hg => ?_, fun x => ?_, fun B hB ho hn => ?_⟩, hv⟩
  · have hE' := edgeChart hψ hK hg
    have hc' := S03A4.edge_cont (flat hI) hE'
    have hi' := S03A4.edge_inj (flat hI) hE'
    have h1 := H.chart (F ∘ ψ) (hF.comp hψ) K hK (fun x => G (g x)) fun x hx => ⟨(hG _ (hg x hx).1).1, ?_⟩
    · rw [chg_comp γ hF hψ]
      refine ⟨h1.1, fun B hB hm => ?_⟩
      rw [h1.2 B hB hm, hv (g '' B) (by rintro _ ⟨x, hx, rfl⟩; exact (hg x (hB hx)).1)
        (hm.image_of_continuousOn_injOn (hc'.mono hB) (hi'.mono hB)), image_image]
    · refine (hG _ (hg x hx).1).2.comp (tendsto_nhdsWithin_iff.2 ⟨(hg x hx).2, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz using hψ.maps hz
  · by_cases hx : x ∈ I
    · rw [hv _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact H.diffuse.1 _
    · exact measure_mono_null (singleton_subset_iff.2 hx) hl.1
  · rw [hv B hB ho.measurableSet]
    exact pos_image H.diffuse (hc.mono hB) (hi.mono hB) (fun x hx => (hG x (hB hx)).1) ho hn

/-- Dilations. -/
theorem EdgeReads.dil {s : Side} (H : EdgeReads γ s.ray h) {a : ℝ} (ha : 0 < a) : EdgeReads γ s.ray (chg γ hWin (mulChart (a : ℂ)) h) ∧
    ∀ B ⊆ s.ray, MeasurableSet B → qLenOn γ s.ray (chg γ hWin (mulChart (a : ℂ)) h) B = qLenOn γ s.ray h ((fun x => a * x) '' B) :=
  H.move (S13O.isOpen_ray s) (conf_mul_half ha) (S13O.isOpen_ray s) fun x hx => ⟨by
    show 0 < s.sign * (a * x)
    rw [mul_left_comm]; exact mul_pos ha hx, S13R1.tendsto_mul_half a x⟩

/-! ## Both rays -/

/-- The rule for additions holds whenever the limit exists. -/
theorem add_of_limit (hlim : IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h)) {u : ℂ → ℝ} (hu : ContinuousOn u {z | 0 ≤ z.im ∧ z ≠ 0}) :
    qLen γ (h + regular hWin u) = (qLen γ h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  have hu' : ContinuousOn u (points hWin ∪ (edgeS γ).e '' {0}ᶜ) := by
    refine hu.mono ?_
    rintro z (hz | ⟨x, hx, rfl⟩)
    · have hz' : 0 < z.im := hz
      exact ⟨hz'.le, fun e => by rw [e] at hz'; simp at hz'⟩
    · exact ⟨(Complex.ofReal_im x).ge, Complex.ofReal_ne_zero.2 hx⟩
  have hr : ∀ h : HField, Rep (edgeS γ) volume h {0}ᶜ (lenSeq γ h) := fun h => by rw [← edgeSeq_half]; exact edge_rep γ h _
  exact qLenOn_eq isOpen_compl_singleton (Rep.weyl (edgeS_fits γ S13R1.flat_half) hu' (hr _) (hr _) hlim)

/-- With a length on both rays, `qLen` is the sum. -/
theorem qLen_sum (hl : EdgeReads γ Side.left.ray h) (hr : EdgeReads γ Side.right.ray h) :
    IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) ∧ qLen γ h = qLenOn γ Side.left.ray h + qLenOn γ Side.right.ray h := by
  have h1 := S13O.limit_union (S13O.isOpen_ray .left) (S13O.isOpen_ray .right) (S13O.ray_disjoint .left) (S10.lenSeq_locfin γ h)
    (hl.limit (S13O.isOpen_ray _)) (hr.limit (S13O.isOpen_ray _))
  rw [show Side.left.ray ∪ Side.right.ray = ({0}ᶜ : Set ℝ) from (S13O.ray_union .left).symm] at h1
  have e : qLen γ h = _ := qLenOn_eq isOpen_compl_singleton h1
  exact ⟨e ▸ h1, e⟩

/-- **The readings on both rays give the readings of the length.** -/
theorem lengthReadings_of_rays (hl : EdgeReads γ Side.left.ray h) (hr : EdgeReads γ Side.right.ray h) : LengthReadings γ h := by
  obtain ⟨hlim, e⟩ := qLen_sum hl hr
  have oL := S13O.isOpen_ray .left
  have oR := S13O.isOpen_ray .right
  refine ⟨hlim, ⟨fun x => ?_, fun B hB ho hn => ?_⟩, fun u hu => add_of_limit hlim hu, fun ψ hψ I hI g hg B hB hm => ?_⟩
  · rw [e, Measure.add_apply, hl.diffuse.1, hr.diffuse.1, add_zero]
  · obtain ⟨x, hx⟩ := hn
    rw [e, Measure.add_apply]
    rcases (S13O.ray_union .left ▸ hB hx : x ∈ Side.left.ray ∪ Side.left.opp.ray) with h1 | h1
    · exact ((hl.diffuse.2 (B ∩ Side.left.ray) inter_subset_right (ho.inter oL) ⟨x, hx, h1⟩).trans_le (measure_mono inter_subset_left)).trans_le le_self_add
    · exact ((hr.diffuse.2 (B ∩ Side.right.ray) inter_subset_right (ho.inter oR) ⟨x, hx, h1⟩).trans_le (measure_mono inter_subset_left)).trans_le le_add_self
  · have hE := edgeChart (J := {0}ᶜ) hψ hI hg
    have hc := S03A4.edge_cont S13R1.flat_half hE
    set IL := I ∩ g ⁻¹' Side.left.ray with hIL
    set IR := I ∩ g ⁻¹' Side.right.ray with hIR
    have o1 : IsOpen IL := hc.isOpen_inter_preimage hI oL
    have o2 : IsOpen IR := hc.isOpen_inter_preimage hI oR
    have hu : I = IL ∪ IR := by
      rw [hIL, hIR, ← inter_union_distrib_left]
      refine (inter_eq_left.2 fun x hx => ?_).symm
      have h1 : g x ∈ ({0}ᶜ : Set ℝ) := (hg x hx).1
      rw [S13O.ray_union .left] at h1
      exact h1
    have hd : Disjoint IL IR := (((S13O.ray_disjoint .left).preimage g).mono inter_subset_right inter_subset_right)
    obtain ⟨l1, v1⟩ := hl.chart ψ hψ IL o1 g fun x hx => ⟨hx.2, (hg x hx.1).2⟩
    obtain ⟨l2, v2⟩ := hr.chart ψ hψ IR o2 g fun x hx => ⟨hx.2, (hg x hx.1).2⟩
    have h1 := S13O.limit_union o1 o2 hd (S10.lenSeq_locfin γ _) l1 l2
    rw [← hu] at h1
    have cut : ∀ {ν : Measure ℝ} {K : Set ℝ}, ν Kᶜ = 0 → ∀ B, ν B = ν (B ∩ K) := fun h0 B => (measure_inter_conull h0).symm
    rw [qLenOn_eq hI h1, Measure.add_apply, cut l1.1, cut l2.1, v1 _ inter_subset_right (hm.inter o1.measurableSet),
      v2 _ inter_subset_right (hm.inter o2.measurableSet), e, Measure.add_apply, cut (hl.limit oL).1 (g '' B), cut (hr.limit oR).1 (g '' B)]
    have im : ∀ R : Set ℝ, g '' (B ∩ (I ∩ g ⁻¹' R)) = g '' B ∩ R := fun R => by
      ext y; constructor
      · rintro ⟨x, ⟨hx, -, h2⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h2⟩
      · rintro ⟨⟨x, hx, rfl⟩, h2⟩; exact ⟨x, ⟨hx, hB hx, h2⟩, rfl⟩
    rw [hIL, hIR, im, im]

/-- The bank `s` is read on its own ray. -/
theorem bank_ray (hl : EdgeReads γ Side.left.ray h) (hr : EdgeReads γ Side.right.ray h) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ h s B = qLenOn γ s.ray h ((fun x => s.sign * x) '' B) := by
  cases s
  · exact S13O.bankLen_eq (hl.limit (S13O.isOpen_ray _)) ⟨_, hr.limit (S13O.isOpen_ray _)⟩ hB hm
  · exact S13O.bankLen_eq (hr.limit (S13O.isOpen_ray _)) ⟨_, hl.limit (S13O.isOpen_ray _)⟩ hB hm

theorem image_Ioi (s : Side) : (fun x => s.sign * x) '' Ioi 0 = s.ray := S13O.image_sign s _

theorem bankTotal_ray (hl : EdgeReads γ Side.left.ray h) (hr : EdgeReads γ Side.right.ray h) (s : Side) :
    bankTotal γ h s = qLenOn γ s.ray h s.ray := by
  have h1 := bank_ray hl hr s Subset.rfl measurableSet_Ioi
  rw [image_Ioi] at h1
  rw [← h1]
  unfold bankTotal bankLen
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_self]

end MoT.S13P1
