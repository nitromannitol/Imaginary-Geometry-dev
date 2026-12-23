import IGBlueprint.Lib.N37_4FinEnd

/-!
# Node 37.4: the opening of the last face, and all valid faces

`Rays.last`: if there is a never swallowed point, there is a last contact of the line with its translate; `Rays.valid_out`: with this opening
the last face is valid. `Rays.of_valid`: every valid face with a closing is a closed pocket. `Rays.order`: two valid faces are ordered.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {z : ℂ} {U : Window} {a : Ray}

/-- A pinch in terms of the lines of a ray of the plane. -/
theorem Mate.pinch_iff (m : Mate U a T e) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hsT : lt s ≤ T) (htT : lt t ≤ T) :
    pinchAt U a (lt s, lt t) ↔ lineArc e.tipLog s = lineArc (deck 1 ∘ e.tipLog) t := by
  rw [lineArc_mid hs, lineArc_mid ht, pk_injective.eq_iff, Function.comp_apply, ← m.pos _ hsT, ← m.pos _ htT]
  exact ⟨fun h => h.2.2, fun h => ⟨N28_2Fin.low_alive m.live hsT, N28_2Fin.low_alive m.live htT, h⟩⟩

theorem lt_le_iff {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) : lt s ≤ lt t ↔ s ≤ t :=
  lt_strictMono.le_iff_le hs ht

theorem lt_lt_iff {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) : lt s < lt t ↔ s < t :=
  lt_strictMono.lt_iff_lt hs ht

/-- The last contact before the time `T`. -/
structure Lst (e : PlaneRay) (T s₀ t₀ : ℝ) : Prop where
  s0 : s₀ ∈ Ico (0 : ℝ) 1
  t0 : t₀ ∈ Ico (0 : ℝ) 1
  st : 0 < s₀ → lt s₀ ≤ T
  tt : 0 < t₀ → lt t₀ ≤ T
  hit : lineArc e.tipLog s₀ = lineArc (deck 1 ∘ e.tipLog) t₀
  max : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, lt s ≤ T → lt t ≤ T → lineArc e.tipLog s = lineArc (deck 1 ∘ e.tipLog) t → s ≤ s₀ ∧ t ≤ t₀

theorem Ln.last (h : Ln e) (T : ℝ) : ∃ s₀ t₀, Lst e T s₀ t₀ := by
  obtain ⟨c, hc, hcT⟩ := N29_5Fin.exists_lt T
  have hI : Icc (0 : ℝ) c ⊆ Icc 0 1 := Icc_subset_Icc_right hc.2.le
  set S := Icc 0 c ∩ lineArc e.tipLog ⁻¹' (lineArc (deck 1 ∘ e.tipLog) '' Icc 0 c) with hS
  have hcl : IsClosed S := ((lineArc_continuousOn h.fine.line).mono hI).preimage_isClosed_of_isClosed isClosed_Icc
    (isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn h.line').mono hI)).isClosed
  have hcp : IsCompact S := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, hc.1.le⟩, 0, ⟨le_rfl, hc.1.le⟩, by rw [lineArc_zero, lineArc_zero]⟩
  obtain ⟨s₀, ⟨hs₀, t₀, ht₀, he⟩, hmax⟩ := hcp.exists_isGreatest hne
  have hle : ∀ {s : ℝ}, s ∈ Icc 0 c → 0 < s → lt s ≤ T := fun {s} hs h0 => by
    rw [← hcT]; exact (lt_le_iff ⟨h0, hs.2.trans_lt hc.2⟩ hc).2 hs.2
  refine ⟨s₀, t₀, ⟨hs₀.1, hs₀.2.trans_lt hc.2⟩, ⟨ht₀.1, ht₀.2.trans_lt hc.2⟩, hle hs₀, hle ht₀, he.symm, fun s hs t ht hsT htT h1 => ?_⟩
  have h2 : s ≤ c := (lt_le_iff hs hc).1 (hcT ▸ hsT)
  have h3 : t ≤ c := (lt_le_iff ht hc).1 (hcT ▸ htT)
  have h4 : s ≤ s₀ := hmax ⟨⟨hs.1.le, h2⟩, t, ⟨ht.1.le, h3⟩, h1.symm⟩
  exact ⟨h4, (contact_le_iff h.fine.line h.line' h.below (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (hI hs₀) (hI ht₀) h1 he.symm).1 h4⟩

theorem Lst.zero_iff (L : Lst e T s₀ t₀) (h : Ln e) : s₀ = 0 ↔ t₀ = 0 := by
  have h1 := L.hit
  constructor
  · rintro rfl
    refine lineArc_injOn h.line' ⟨L.t0.1, L.t0.2.le⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [← h1, lineArc_zero, lineArc_zero]
  · rintro rfl
    refine lineArc_injOn h.fine.line ⟨L.s0.1, L.s0.2.le⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [h1, lineArc_zero, lineArc_zero]

namespace Rays
variable (r : Rays U a)
include r

/-- After a late time there is no pinch. -/
theorem no_late (hz : z ∈ Out U a) : ∃ T ∈ Alive U a, ∀ v, pinchAt U a v → v.1 ≤ T ∧ v.2 ≤ T := by
  obtain ⟨T, hT, -, h2⟩ := r.tail hz (K₀ := ∅) isCompact_empty (empty_subset _)
  refine ⟨T, hT, fun v ⟨h3, h4, h5⟩ => ?_⟩
  have e1 : posAt U a v.1 = posAt U a v.2 := by
    rw [← r.fine.walks.exp_logPath h3 (r.fine.ne_zero h3), ← r.fine.walks.exp_logPath h4 (r.fine.ne_zero h4), h5]
    exact N29_5Fin.exp_deck 1 _
  have e2 : v.1 ≠ v.2 := fun h => by
    rw [h] at h5
    have := congrArg Complex.im h5
    simp [deck, fullTurn] at this
  constructor
  · by_contra! h
    rcases lt_or_gt_of_ne e2 with h' | h'
    · exact h2 _ h4 (h.trans h') _ h' e1
    · exact h2 _ h3 h _ h' e1.symm
  · by_contra! h
    rcases lt_or_gt_of_ne e2 with h' | h'
    · exact h2 _ h4 h _ h' e1
    · exact h2 _ h3 (h.trans h') _ h' e1.symm

/-- **The last face is valid.** -/
theorem valid_out (p : Seed) {C : Window} (hz : z ∈ Out U a) (hC : points C = Out U a) :
    ∃ o, (⟨C, o, none⟩ : SlitFace).valid p U a := by
  obtain ⟨T, hT, h1⟩ := r.no_late hz
  obtain ⟨e, m⟩ := r.mate T hT
  obtain ⟨s₀, t₀, L⟩ := m.ln.last T
  refine ⟨opn s₀ t₀, ⟨z, ⟨hz.1, r.out_off hz⟩, by rw [r.comp_out hz]; exact hC⟩, fun u hu => ?_, fun v hv => by simp at hv, ?_, fun _ => hC⟩
  · obtain ⟨h0, rfl⟩ := opn_some hu
    have hs : 0 < s₀ := L.s0.1.lt_of_ne' h0
    have ht : 0 < t₀ := L.t0.1.lt_of_ne' fun h' => h0 ((L.zero_iff m.ln).2 h')
    exact (m.pinch_iff ⟨hs, L.s0.2⟩ ⟨ht, L.t0.2⟩ (L.st hs) (L.tt ht)).2 L.hit
  · rintro ⟨⟨u, v⟩, h2, ⟨h4, -⟩, -⟩
    obtain ⟨hu, hv⟩ := h1 _ h2
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt v
    have h3 := (L.max s hs t ht hu hv ((m.pinch_iff hs ht hu hv).1 h2)).1
    have h0 : s₀ ≠ 0 := (hs.1.trans_le h3).ne'
    have h5 : lt s₀ < lt s := by simpa [SlitFace.time, Side.select] using h4 _ (ite_eq_right h0)
    exact absurd ((lt_lt_iff ⟨hs.1.trans_le h3, L.s0.2⟩ hs).1 h5) (not_lt.2 h3)

/-- The last face is not inside the domain. -/
theorem out_not_inside (hz : z ∈ Out U a) : ¬ (IsCompact (closure (Out U a)) ∧ closure (Out U a) ⊆ points U) := by
  rintro ⟨hc, hcU⟩
  obtain ⟨T, hT, h1⟩ := r.esc _ hcU hc
  obtain ⟨e, m⟩ := r.mate T hT
  have hO : IsOpen (Out U a) := by rw [← r.comp_out hz]; exact r.open_off.connectedComponentIn
  have hfr : frontier (Out U a) ⊆ e.trace T := by
    intro y hy
    have hy' : y ∈ closure (Out U a) := hy.1
    have hyr : y ∈ Ray.rangeAt U 0 a := by
      by_contra hn
      have hyA : y ∈ points U \ Ray.rangeAt U 0 a := ⟨hcU hy', hn⟩
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 hy' _ (r.open_off.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyA))
      have h2 : connectedComponentIn (points U \ Ray.rangeAt U 0 a) y = Out U a := by
        rw [connectedComponentIn_eq hw1]; exact r.comp_out hw2
      rw [hO.frontier_eq] at hy
      exact hy.2 (h2 ▸ mem_connectedComponentIn hyA)
    rcases r.range_iff.1 hyr with rfl | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · have h3 : t ≤ T := not_lt.1 fun h => h1 t ht h hy'
      rw [m.eta r.fine h3]; exact mem_trace_of h3
  have h2 : e.exterior T ⊆ Out U a := sub_of_frontier (ext_conn m.ln T) ⟨z, r.out_iff m hz le_rfl, hz⟩
    (disjoint_left.2 fun y hy hyf => ext_sub e T hy (hfr hyf))
  exact ext_unbdd m.ln T (hc.isBounded.subset (h2.trans subset_closure))

end Rays
end IGBlueprint.Lib.N37_4Fin
