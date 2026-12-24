import IGBlueprint.Lib.GaTransport79

/-!
# 79.1, `TailNest`: the region of the later cut lies in the region of the earlier one
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dln

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.QGrow IGBlueprint.Root79Transport
open Set Filter Topology

/-- More stub, more filling. -/
theorem fill_mono {J₁ J : AnnularCut} (h : J₁.stub.trace ⊆ J.stub.trace) : J₁.fill ⊆ J.fill :=
  compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h))

/-- More stub, smaller modulus. -/
theorem modulus_mono {J₁ J : AnnularCut} (h1 : J₁.marked) (hJ : J.marked) (ho : J₁.outer = J.outer)
    (h : J₁.stub.trace ⊆ J.stub.trace) : J.modulus ≤ J₁.modulus := by
  obtain ⟨F, hF, -⟩ := cut_ringMap J hJ
  obtain ⟨F₁, hF₁, -⟩ := cut_ringMap J₁ h1
  rw [ho] at hF₁
  exact le_modulus hF₁ hF (image_mono (preimage_mono (fill_mono h)))

/-- The trace of the grown piece. -/
theorem piece_trace (A : Curve) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    (fun u => (A.part 0 T).run u) '' Icc (0 : ℝ) 1 = A.run '' Icc 0 T := by
  show (A.part 0 T).trace = _
  exact N15_1.trace_part A le_rfl hT.1.le hT.2.le

/-- Two cuts along line 1 of one field: the cut of the smaller level has the smaller region. -/
theorem region_sub {I J₁ J : AnnularCut} {A₁ A : Curve} {T₁ T : ℝ} (hI : I.marked) (h1 : J₁.marked) (hJ : J.marked)
    (o1 : J₁.outer = I.outer) (o : J.outer = I.outer) (l1 : LineData I A₁) (l : LineData I A)
    (hT₁ : T₁ ∈ Ioo (0 : ℝ) 1) (hT : T ∈ Ioo (0 : ℝ) 1) (s1 : J₁.stub = stubAfter I (A₁.part 0 T₁))
    (s : J.stub = stubAfter I (A.part 0 T)) (nest : A₁.Prefix A ∨ A.Prefix A₁) (hlt : J.modulus < J₁.modulus) :
    J.region ⊆ J₁.region := by
  obtain ⟨-, -, -, -, -, -, -, t1, -, -⟩ := line_facts I J₁ A₁ T₁ hI l1 hT₁ s1
  obtain ⟨-, -, -, -, -, -, -, t, -, -⟩ := line_facts I J A T hI l hT s
  have e1 : J₁.stub.trace = I.stub.trace ∪ (I.logPoint ∘ value) '' (A₁.run '' Icc 0 T₁) := by
    rw [t1, ← piece_trace A₁ hT₁, image_image]; rfl
  have e : J.stub.trace = I.stub.trace ∪ (I.logPoint ∘ value) '' (A.run '' Icc 0 T) := by
    rw [t, ← piece_trace A hT, image_image]; rfl
  have cmp : A₁.run '' Icc 0 T₁ ⊆ A.run '' Icc 0 T ∨ A.run '' Icc 0 T ⊆ A₁.run '' Icc 0 T₁ := by
    have scale : ∀ (B C : Curve) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 → B.Prefix C →
        ∃ q, B.run '' Icc 0 r = C.run '' Icc 0 q := by
      rintro B C r hr ⟨m, hm, rfl⟩
      refine ⟨m * r, ?_⟩
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨m * u, ⟨mul_nonneg hm.1 hu.1, mul_le_mul_of_nonneg_left hu.2 hm.1⟩,
          (N1_1.part_run C hm ⟨hu.1, hu.2.trans hr.2.le⟩).symm⟩
      · rintro ⟨u, hu, rfl⟩
        rcases hm.1.eq_or_lt with h | h
        · refine ⟨0, ⟨le_rfl, hr.1.le⟩, ?_⟩
          have : u = 0 := le_antisymm (by rw [← h, zero_mul] at hu; exact hu.2) hu.1
          rw [N1_1.part_run C hm ⟨le_rfl, zero_le_one⟩, mul_zero, this]
        · have m1 : u / m ≤ r := (div_le_iff₀ h).2 (by rw [mul_comm]; exact hu.2)
          refine ⟨u / m, ⟨div_nonneg hu.1 h.le, m1⟩, ?_⟩
          rw [N1_1.part_run C hm ⟨div_nonneg hu.1 h.le, m1.trans hr.2.le⟩, mul_div_cancel₀ _ h.ne']
    rcases nest with n | n
    · obtain ⟨q, hq⟩ := scale A₁ A T₁ hT₁ n
      rw [hq]
      rcases le_total q T with c | c
      · exact Or.inl (image_mono (Icc_subset_Icc_right c))
      · exact Or.inr (image_mono (Icc_subset_Icc_right c))
    · obtain ⟨q, hq⟩ := scale A A₁ T hT n
      rw [hq]
      rcases le_total q T₁ with c | c
      · exact Or.inr (image_mono (Icc_subset_Icc_right c))
      · exact Or.inl (image_mono (Icc_subset_Icc_right c))
  rcases cmp with c | c
  · have sub : J₁.stub.trace ⊆ J.stub.trace := by
      rw [e1, e]; exact union_subset_union_right _ (image_mono c)
    intro x hx
    exact ⟨by rw [o1, ← o]; exact hx.1, fun h => hx.2 (fill_mono sub h)⟩
  · have sub : J.stub.trace ⊆ J₁.stub.trace := by
      rw [e1, e]; exact union_subset_union_right _ (image_mono c)
    exact absurd (modulus_mono hJ h1 (o.trans o1.symm) sub) (not_le.2 hlt)

end IGBlueprint.Lib.N79_1Dln
