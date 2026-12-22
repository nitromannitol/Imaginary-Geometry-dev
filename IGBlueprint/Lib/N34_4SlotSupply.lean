import IGBlueprint.Lib.N34_4SlotCap
import IGBlueprint.Lib.N34_4SlotDefs

/-!
# Node 34.4: the chart of the visible slot is a slot chart

The data of `vrel44` (with the receipt of the record) give all ten clauses of `SlotCap`, with the
disk `M` as the compact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_4 InteractingSLE

theorem slotCap_of_data {e : Side} {c₁ c₂ : Curve} {a b : Passage}
    (ha : ∀ u, a.pos u = value (c₁.run u)) (hb : ∀ u, b.pos u = value (c₂.run u))
    {R : RecordCap} (hR : R.valid e a b) {M : Set ℂ} (hM : IsCompact M) {f : ℂ → ℂ} {uq : ℝ}
    (hE : EqOn f R.chart.f (closure (halfDisk 2)))
    (hfc : ContinuousOn f (closure (halfDisk 4))) (hfi : InjOn f (closure (halfDisk 4)))
    (hfd : DifferentiableOn ℂ f (halfDisk 4)) (hfm : MapsTo f (closure (halfDisk 4)) M)
    (hopp : f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ a.pos '' Ioc R.old uq)
    (hray : f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ b.pos '' Ico 0 R.incoming)
    (hdis : Disjoint (f '' halfDisk 4) (a.pos '' Icc 0 1 ∪ b.pos '' Icc 0 R.incoming)) :
    SlotCap f M c₁ c₂ R.old R.incoming := by
  obtain ⟨hr2, -, haold, hfin, hinc, ⟨x, y, hreal, -⟩, -, -, -, -, -⟩ := hR
  obtain ⟨-, -, -, -, -, h0a, h0b, hx0, hy0, hx, hy⟩ := hreal
  have h24 : closure (halfDisk 2) ⊆ closure (halfDisk 4) :=
    closure_mono (inter_subset_inter_right _ (ball_subset_ball (by norm_num)))
  have hcl2 : closure (halfDisk 2) = N27_4CapBoundary.closedHalf 2 := closure_halfDisk_eq two_pos
  have hreal2 : ∀ t : ℝ, |t| ≤ 2 → (t : ℂ) ∈ closure (halfDisk 2) := fun t ht => by
    rw [hcl2]
    exact ⟨by simp, by rw [Complex.norm_real]; exact ht⟩
  have h02 : (0 : ℂ) ∈ closure (halfDisk 2) := by
    have := hreal2 0 (by norm_num)
    simpa using this
  have hf0 : f 0 = a.pos R.old := by rw [hE h02, h0a]
  -- a point of a strand carried by a small real parameter lies in the closure of the chart
  have hnear : ∀ t : ℝ, |t| ≤ 2 → R.chart.f t ∈ closure (f '' halfDisk 4) := fun t ht => by
    have h1 : (t : ℂ) ∈ closure (halfDisk 4) := h24 (hreal2 t ht)
    rw [← hE (hreal2 t ht)]
    exact ((hfc t h1).mono subset_closure).mem_closure_image h1
  have hsmall : ∀ {l : Filter ℝ} {z : ℝ → ℝ}, Tendsto z l (𝓝 0) → ∀ᶠ u in l, |z u| ≤ 2 := by
    intro l z hz
    have h1 : ∀ᶠ u in l, z u ∈ Metric.ball (0 : ℝ) 2 :=
      hz (Metric.ball_mem_nhds 0 two_pos)
    filter_upwards [h1] with u hu
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hu
    exact hu.le
  refine
    { cpt := hM
      maps := hfm
      cont := hfc
      inj := hfi
      diff := hfd
      off := ?_
      flat := ?_
      tip := ?_
      recv := ?_
      freq := ?_ }
  · intro z hz u hu heq
    refine Set.disjoint_left.1 hdis (mem_image_of_mem f hz) (Or.inr ?_)
    exact ⟨u, hu, by rw [hb, heq]⟩
  · intro t ht
    have ha01 : ∀ u, 0 ≤ u → a.pos u ∈ (fun u => value (c₁.run u)) '' Icc 0 1 := by
      intro u hu
      rcases le_or_gt u 1 with h | h
      · exact ⟨u, ⟨hu, h⟩, (ha u).symm⟩
      · refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
        show value (c₁.run 1) = a.pos u
        rw [ha]
        congr 1
        unfold Curve.run
        rw [dif_pos (show (1 : ℝ) ∈ unitInterval from right_mem_Icc.2 zero_le_one),
          dif_neg (fun h' => h.not_ge h'.2), if_neg (by linarith)]
        rfl
    have hopp' : ∀ s : ℝ, s ∈ e.opp.ray → s ∈ Icc (-4 : ℝ) 4 →
        f s ∈ (fun u => value (c₁.run u)) '' Icc 0 1 := by
      intro s hs hs4
      obtain ⟨u, hu, hue⟩ := hopp (mem_image_of_mem f (mem_image_of_mem _ ⟨hs, hs4⟩))
      rw [← hue]
      exact ha01 u (haold.1.le.trans hu.1.le)
    have hray' : ∀ s : ℝ, s ∈ e.ray → s ∈ Icc (-4 : ℝ) 4 →
        f s ∈ (fun u => value (c₂.run u)) '' Icc 0 R.incoming := by
      intro s hs hs4
      obtain ⟨u, hu, hue⟩ := hray (mem_image_of_mem f (mem_image_of_mem _ ⟨hs, hs4⟩))
      exact ⟨u, Ico_subset_Icc_self hu, by rw [← hue, hb]⟩
    rcases lt_trichotomy t 0 with h | h | h
    · cases e
      · exact Or.inr (hray' t (by simpa [Side.ray, Side.sign] using h) ht)
      · exact Or.inl (hopp' t (by simpa [Side.opp, Side.ray, Side.sign] using h) ht)
    · subst h
      refine Or.inl ?_
      rw [Complex.ofReal_zero, hf0]
      exact ha01 _ haold.1.le
    · cases e
      · exact Or.inl (hopp' t (by simpa [Side.opp, Side.ray, Side.sign] using h) ht)
      · exact Or.inr (hray' t (by simpa [Side.ray, Side.sign] using h) ht)
  · rw [hf0, ha]
  · intro u₁ hu₁
    have h1 : ∀ᶠ u in 𝓝[>] R.old, a.pos u ∈ closure (f '' halfDisk 4) := by
      filter_upwards [hx, hsmall hx0] with u hu hs
      rw [← hu.2]
      exact hnear _ hs
    have h2 : ∀ᶠ u in 𝓝[>] R.old, u ∈ Ioo R.old u₁ := Ioo_mem_nhdsGT hu₁
    obtain ⟨u, hu1, hu2⟩ := (h1.and h2).exists
    exact ⟨u, hu2, by rw [← ha]; exact hu1⟩
  · have h1 : ∀ᶠ v in 𝓝[<] R.incoming, b.pos v ∈ closure (f '' halfDisk 4) := by
      filter_upwards [hy, hsmall hy0] with v hv hs
      rw [← hv.2]
      exact hnear _ hs
    refine (h1.mono fun v hv => ?_).frequently
    rw [← hb]
    exact hv

/-- On the event of `vrel44` the chart of the slot satisfies all the clauses of `SlotCap`. -/
theorem slotCap_of_vrel {F : Policy44} {φ : ℂ → ℂ} {e : Side} {k θ θ' β : ℝ} {W : Window}
    {M P : Set ℂ} (hM : Box44 M) {i : ℕ} {uq q : ℝ} {c₁ c₂ : Curve} {w : Fld W}
    {o : Curve × Fld (hCap 2)}
    (h : vrel44 F φ e k β W M P i uq q (boundaryPassage k θ c₁) (boundaryPassage k θ' c₂) w o) :
    ∃ (R : RecordCap) (f : ℂ → ℂ),
      R.valid e (boundaryPassage k θ c₁) (boundaryPassage k θ' c₂) ∧
      EqOn f R.chart.f (closure (halfDisk 2)) ∧ SlotCap f M c₁ c₂ R.old R.incoming := by
  obtain ⟨-, -, R, f, hR, -, -, -, -, -, -, -, -, hE, hfc, hfi, hfd, hfm, hopp, hray, hdis, -,
    -⟩ := h
  have hMc : IsCompact M := by
    obtain ⟨u, v, r, -, rfl⟩ := hM
    exact isCompact_closedBall _ _
  exact ⟨R, f, hR, hE, slotCap_of_data (fun _ => rfl) (fun _ => rfl) hR hMc hE hfc hfi hfd
    (fun z hz => interior_subset (hfm hz)) hopp hray hdis⟩

end IGBlueprint.Lib.N34_4
