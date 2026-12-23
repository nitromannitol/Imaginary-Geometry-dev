import IGBlueprint.Lib.N78_TipFacts
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1PrefixState

/-! A path spends no interval of time in an earlier filled stub of itself: the times off the stub are
dense after the cut. Equal filled traces would give equal capacities. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_FreeTimes
open IGBlueprint

/-- A point of the closure of the pole component of the complement, outside that component, is on the trace. -/
lemma mem_of_closure_comp {F : Set Sph} (hF : IsClosed F) {z : Sph}
    (hz : z ∈ closure (connectedComponentIn Fᶜ pole)) (hn : z ∉ connectedComponentIn Fᶜ pole) : z ∈ F := by
  by_contra hzF
  have ho : IsOpen (connectedComponentIn Fᶜ z) := hF.isOpen_compl.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz _ ho (mem_connectedComponentIn hzF)
  have h1 := connectedComponentIn_eq hw1
  have h2 := connectedComponentIn_eq hw2
  exact hn (h2 ▸ h1 ▸ mem_connectedComponentIn hzF)

lemma capTime_pos {A : Curve} (hg : stubGeometry A) (s : ℝ) : 0 < (coordinateRay A).capTime A s := by
  have hm := hg.2.2.2.1
  have h0 : 0 ≤ (coordinateRay A).capTime A (s - 1) :=
    hm.monotone.le_of_tendsto hg.2.2.2.2.2.1 (s - 1)
  exact h0.trans_lt (hm (by linarith))

lemma capTime_surj {A : Curve} (hg : stubGeometry A) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ σ, (coordinateRay A).capTime A σ = t := by
  obtain ⟨a, ha⟩ := (hg.2.2.2.2.2.1.eventually_lt_const ht.1).exists
  obtain ⟨b, hb⟩ := (hg.2.2.2.2.2.2.1.eventually_const_lt ht.2).exists
  exact mem_range_of_exists_le_of_exists_ge hg.2.2.2.2.1 ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-- In every interval of times after the cut the path leaves the filled stub. -/
theorem free_dense {A : Curve} (hg : stubGeometry A) (s : ℝ) {a b : ℝ}
    (ha : (coordinateRay A).capTime A s ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, A.run t ∈ connectedComponentIn (orderedPrefix A s).traceᶜ pole := by
  by_contra hcon
  push Not at hcon
  set e := coordinateRay A with he
  have hgen : e.generated := hg.2.1
  have hm : StrictMono (e.capTime A) := hg.2.2.2.1
  obtain ⟨a', haa', ha'b⟩ := exists_between hab
  obtain ⟨b', ha'b', hb'b⟩ := exists_between ha'b
  have hpos : 0 < a' := (capTime_pos hg s).trans_le (ha.trans haa'.le)
  obtain ⟨σa, hσa⟩ := capTime_surj hg (t := a') ⟨hpos, ha'b'.trans (hb'b.trans_le hb)⟩
  obtain ⟨σb, hσb⟩ := capTime_surj hg (t := b') ⟨hpos.trans ha'b', hb'b.trans_le hb⟩
  have hσ : σa < σb := hm.lt_iff_lt.1 (by rw [hσa, hσb]; exact ha'b')
  have hsσ : s ≤ σa := hm.le_iff_le.1 (by rw [hσa]; exact ha.trans haa'.le)
  have htr : ∀ σ, (e.prefixTo σ).trace = pt '' e.trace σ := fun σ =>
    IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hgen σ
  have hmono : ∀ {x y : ℝ}, x ≤ y → e.trace x ⊆ e.trace y := fun h =>
    insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hcl : ∀ σ, IsClosed (e.prefixTo σ).trace := fun σ =>
    (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).isClosed
  have key : e.trace σb ⊆ e.trace σa := by
    refine insert_subset (mem_insert _ _) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ σa with h | h
    · exact mem_insert_of_mem _ (mem_image_of_mem _ h)
    have h1 : a' < e.capTime A τ := hσa ▸ hm h
    have h2 : e.capTime A τ ≤ b' := hσb ▸ hm.monotone hτ
    have hhull := hcon (e.capTime A τ) ⟨haa'.trans h1, h2.trans_lt hb'b⟩
    have hrun := IGBlueprint.Lib.N78_TipFacts.run_capTime hg τ
    have hext : A.run (e.capTime A τ) ∈ closedExterior (e.prefixTo σa) :=
      hg.2.2.1 σa ⟨_, ⟨hm.monotone h.le, (h2.trans_lt (hb'b.trans_le hb)).le⟩, rfl⟩
    have hout : A.run (e.capTime A τ) ∉ connectedComponentIn (e.prefixTo σa).traceᶜ pole := by
      intro hc
      refine hhull (connectedComponentIn_mono pole (compl_subset_compl.2 ?_) hc)
      change (e.prefixTo s).trace ⊆ _
      rw [htr, htr]
      exact image_mono (hmono hsσ)
    have hF := mem_of_closure_comp (hcl σa) hext hout
    rw [hrun, htr] at hF
    obtain ⟨z, hz, hzz⟩ := hF
    exact (OnePoint.coe_injective hzz) ▸ hz
  have heq : e.trace σb = e.trace σa := key.antisymm (hmono hσ.le)
  have hR : ∀ σ, reciprocalDisk (e.trace σ) σ (e.inv σ) := fun σ =>
    (((hgen σ).2.2.2 σ le_rfl).2.1).1
  have h2 := hR σb
  rw [heq] at h2
  exact hσ.ne (IGBlueprint.Lib.N27_1.capacity_eq_of_reciprocalDisk (hR σa) h2 (mem_insert _ _))

/-- The form used for a lift: after the cut time the times off the stub are dense. -/
theorem dense_free {A : Curve} (hg : stubGeometry A) (s : ℝ) {t₁ t₂ : ℝ}
    (h1 : (coordinateRay A).capTime A s = t₁) (h12 : t₁ < t₂) (h2 : t₂ ≤ 1) :
    Icc (0 : ℝ) 1 ⊆
      closure {t | t ∈ Icc (0 : ℝ) 1 ∧ A.run (t₁ + (t₂ - t₁) * t) ∈ connectedComponentIn (orderedPrefix A s).traceᶜ pole} := by
  intro u hu
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hd : 0 < t₂ - t₁ := sub_pos.2 h12
  set v := max 0 (u - ε / 2) with hv
  set w := min 1 (u + ε / 2) with hw
  have hvw : v < w := by
    rw [hv, hw, max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith [hu.1]⟩, by linarith [hu.2], by linarith⟩
  have hv0 : 0 ≤ v := le_max_left _ _
  have hw1 : w ≤ 1 := min_le_left _ _
  obtain ⟨t, ht, hfree⟩ := free_dense hg s (a := t₁ + (t₂ - t₁) * v) (b := t₁ + (t₂ - t₁) * w)
    (by rw [h1]; exact le_add_of_nonneg_right (mul_nonneg hd.le hv0))
    (by nlinarith) (by nlinarith)
  set r := (t - t₁) / (t₂ - t₁) with hr
  have htr : t₁ + (t₂ - t₁) * r = t := by rw [hr]; field_simp; ring
  have hrv : v < r := by rw [hr, lt_div_iff₀ hd]; nlinarith [ht.1]
  have hrw : r < w := by rw [hr, div_lt_iff₀ hd]; nlinarith [ht.2]
  refine ⟨r, ⟨⟨hv0.trans hrv.le, hrw.le.trans hw1⟩, by rw [htr]; exact hfree⟩, ?_⟩
  have h3 : u - ε / 2 ≤ v := le_max_right _ _
  have h4 : w ≤ u + ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

#print axioms dense_free
end IGBlueprint.Lib.N78_FreeTimes
