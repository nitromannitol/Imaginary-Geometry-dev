import IGBlueprint.Lib.N65_3FinTac
import IGBlueprint.Lib.N59_1FinInr

/-!
# Node 65.3: from a ray near the point to `Crosses`

`crosses_of`: a listed ray which follows the image of the new part up to the point and the image of the old bank from the point on crosses it.
Only small times count, so the ray is regular there because it is a local arc at each time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont part_map)

local notation "I" => unitInterval

/-- **A change of clock of a path.** -/
theorem fun_clock {F : ℝ → Sph} {μ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hμ : ContinuousOn μ (Icc a b)) (hm : StrictMonoOn μ (Icc a b))
    (hF : ContinuousOn F (Icc (μ a) (μ b))) :
    (Curve.ofFun fun s => F (μ (a + (b - a) * s))) = Curve.ofFun fun s => F (μ a + (μ b - μ a) * s) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hd : 0 < μ b - μ a := by have := hm ha hb h; linarith
  have m1 : ∀ s ∈ I, a + (b - a) * s ∈ Icc a b := fun s hs => N47_2Fin.aff_mem hab hs
  let ψ : ℝ → ℝ := fun s => (μ (a + (b - a) * s) - μ a) / (μ b - μ a)
  have hc : ContinuousOn ψ I := ((hμ.comp (by fun_prop) m1).sub continuousOn_const).div_const _
  have hmψ : MonotoneOn ψ I := fun s hs t ht hst => by
    refine div_le_div_of_nonneg_right (sub_le_sub_right (hm.monotoneOn (m1 s hs) (m1 t ht) ?_) _) hd.le
    nlinarith
  have h0 : ψ 0 = 0 := by simp [ψ]
  have h1 : ψ 1 = 1 := by
    show (μ (a + (b - a) * 1) - μ a) / (μ b - μ a) = 1
    rw [show a + (b - a) * 1 = b by ring, div_self hd.ne']
  have hle : μ a ≤ μ b := by linarith
  have hG : ContinuousOn (fun s => F (μ a + (μ b - μ a) * s)) I := hF.comp (by fun_prop) fun s hs => N47_2Fin.aff_mem hle hs
  have key := StrongMarkov.ofFun_comp' (φ := ψ) hG (fun s hs => ⟨h0 ▸ hmψ ⟨le_rfl, zero_le_one⟩ hs hs.1,
    h1 ▸ hmψ hs ⟨zero_le_one, le_rfl⟩ hs.2⟩) hc hmψ h0 h1
  refine Eq.trans (N1_2.ofFun_congr fun s hs => ?_) key
  show F _ = F (μ a + (μ b - μ a) * ((μ (a + (b - a) * s) - μ a) / (μ b - μ a)))
  rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

/-- The passage follows the path `G` up to the time `β`, on a last interval of `[0, 1]`. -/
def Comes (R : Passage) (G : ℝ → Sph) (β : ℝ) : Prop :=
  ∃ p ∈ Ico (0 : ℝ) 1, ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc p 1) ∧ StrictMonoOn μ (Icc p 1) ∧ μ 1 = β ∧ ∀ z ∈ Icc p 1, pt (R.pos (μ z)) = G z

/-- The passage follows the path `G` from the time `β` on, on a first interval of `[0, 1]`. -/
def Goes (R : Passage) (G : ℝ → Sph) (β : ℝ) : Prop :=
  ∃ r ∈ Ioc (0 : ℝ) 1, ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 r) ∧ StrictMonoOn μ (Icc 0 r) ∧ μ 0 = β ∧ ∀ z ∈ Icc 0 r, pt (R.pos (μ z)) = G z

theorem crosses_of {d : Fusion} (hu : d.u ∈ H) {e : Side} (hF : Fits d e) {i : ℕ} (hi : planeList i ∈ H) {β : ℝ}
    (hβ : (lray d (col d e) i).localArc β) (h1 : Comes (lray d (col d e) i) (coverOut d.u ∘ (newPart d e).run) β)
    (h2 : Goes (lray d (col d e) i) (coverOut d.u ∘ (rest d e).run) β) : Crosses d e := by
  set R := lray d (col d e) i with hR
  obtain ⟨δ, hδ, hI, hc, hinj, hs⟩ := hβ
  obtain ⟨p, hp, μ, m1, m2, m3, m4⟩ := h1
  obtain ⟨r, hr, ν, n1, n2, n3, n4⟩ := h2
  obtain ⟨p', hp', hp1⟩ : ∃ p' ∈ Ioo (0 : ℝ) 1, p ≤ p' ∧ β - δ ≤ μ p' := by
    have h := (m1 1 ⟨hp.2.le, le_rfl⟩).preimage_mem_nhdsWithin (Ioi_mem_nhds (show β - δ < μ 1 by rw [m3]; linarith))
    obtain ⟨ε, hε, h'⟩ := Metric.mem_nhdsWithin_iff.1 h
    have hh : max p (1 - ε / 2) < 1 := max_lt hp.2 (by linarith)
    obtain ⟨x, hx1, hx2⟩ := exists_between hh
    have hx3 := (le_max_left p (1 - ε / 2)).trans_lt hx1
    have hx4 := (le_max_right p (1 - ε / 2)).trans_lt hx1
    refine ⟨x, ⟨hp.1.trans_lt hx3, hx2⟩, hx3.le, le_of_lt (h' ⟨?_, hx3.le, hx2.le⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨r', hr', hr1⟩ : ∃ r' ∈ Ioo (0 : ℝ) 1, r' ≤ r ∧ ν r' ≤ β + δ := by
    have h := (n1 0 ⟨le_rfl, hr.1.le⟩).preimage_mem_nhdsWithin (Iio_mem_nhds (show ν 0 < β + δ by rw [n3]; linarith))
    obtain ⟨ε, hε, h'⟩ := Metric.mem_nhdsWithin_iff.1 h
    have hh : 0 < min r (ε / 2) := lt_min hr.1 (by linarith)
    obtain ⟨x, hx1, hx2⟩ := exists_between hh
    have hx3 := hx2.trans_le (min_le_left r (ε / 2))
    have hx4 := hx2.trans_le (min_le_right r (ε / 2))
    refine ⟨x, ⟨hx1, hx3.trans_le hr.2⟩, hx3.le, le_of_lt (h' ⟨?_, hx1.le, hx3.le⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hαβ : μ p' < β := by rw [← m3]; exact m2 ⟨hp1.1, hp'.2.le⟩ ⟨hp.2.le, le_rfl⟩ hp'.2
  have hβγ : β < ν r' := by rw [← n3]; exact n2 ⟨le_rfl, hr.1.le⟩ ⟨hr'.1.le, hr1.1⟩ hr'.1
  have hsub : Icc (μ p') (ν r') ⊆ Icc (β - δ) (β + δ) := Icc_subset_Icc hp1.2 hr1.2
  have hRc : ContinuousOn (fun x => pt (R.pos x)) (Icc (β - δ) (β + δ)) := OnePoint.continuous_coe.comp_continuousOn hc
  refine ⟨i, hi, μ p', β, ν r', hαβ, hβγ, ⟨hsub.trans hI, hc.mono hsub, hinj.mono hsub, ?_⟩, p', hp', r', hr', ?_, ?_⟩
  · exact ⟨hs.1.mono fun x hx => ⟨hsub hx.1, hsub hx.2.1, hx.2.2⟩, fun x hx => hs.2 x ⟨hsub hx.1, hsub hx.2.1, hx.2.2⟩⟩
  · have h5 : ((newPart d e).part p' 1).map (coverOut d.u) =
        Curve.ofFun fun s => coverOut d.u ((newPart d e).run (p' + (1 - p') * s)) :=
      N47_2Fin.map_ofFun (F := fun s => (newPart d e).run (p' + (1 - p') * s)) ((run_cont _).comp (by fun_prop)).continuousOn (by
        rintro _ ⟨s, hs, rfl⟩
        have h4 := N47_2Fin.aff_mem hp'.2.le hs
        exact (N59_2Fin.continuousAt_coverOut hu (hF.off _ ⟨hp'.1.trans_le h4.1, h4.2⟩)).continuousWithinAt)
    rw [h5]
    have h3 := fun_clock (F := fun x => pt (R.pos x)) (μ := μ) (a := p') (b := 1) hp'.2.le (m1.mono (Icc_subset_Icc_left hp1.1))
      (m2.mono (Icc_subset_Icc_left hp1.1)) (hRc.mono (by rw [m3]; exact Icc_subset_Icc hp1.2 (by linarith)))
    rw [m3] at h3
    refine Eq.trans (N1_2.ofFun_congr fun s hs => ?_) h3
    have h4 := N47_2Fin.aff_mem hp'.2.le hs
    exact (m4 _ ⟨hp1.1.trans h4.1, h4.2⟩).symm
  · rw [part_map le_rfl hr'.1.le hr'.2.le fun q hq => (N59_2Fin.continuousAt_coverOut hu fun e' => hF.off' (e' ▸ hq)).continuousWithinAt]
    have h3 := fun_clock (F := fun x => pt (R.pos x)) (μ := ν) (a := 0) (b := r') hr'.1.le (n1.mono (Icc_subset_Icc_right hr1.1))
      (n2.mono (Icc_subset_Icc_right hr1.1)) (hRc.mono (by rw [n3]; exact Icc_subset_Icc (by linarith) hr1.2))
    rw [n3] at h3
    refine Eq.trans (N1_2.ofFun_congr fun s hs => ?_) h3
    have h4 := N47_2Fin.aff_mem hr'.1.le hs
    exact (n4 _ ⟨h4.1, h4.2.trans hr1.1⟩).symm

end IGBlueprint.Lib.N65_3Fin
