import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinPack
import IGBlueprint.Lib.N78_Determine

/-!
# Node 78.1, pockets: the cell of two lines which touch

`f` lies below `g`, and the two lines agree on `(-∞,0]` and on `[1,∞)`. `cell_chart`: the component of a point between them is bounded by the arcs between two consecutive
contacts, whose times are in `[0,1]`, and it has a strip chart from the first contact to the second.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mpq

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open InteractingSLE.WangWu (jordanIn)

variable {f g : ℝ → ℂ}

/-- An arc of a line in the diamond. -/
theorem arc_img (f : ℝ → ℂ) {s₀ s₁ : ℝ} (h0 : 0 < s₀) (h1 : s₁ < 1) (h : s₀ ≤ s₁) : lineArc f '' Icc s₀ s₁ = pk '' (f '' Icc (lt s₀) (lt s₁)) := by
  have m0 : s₀ ∈ Ioo (0:ℝ) 1 := ⟨h0, h.trans_lt h1⟩
  have m1 : s₁ ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_le h, h1⟩
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    have ms : s ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_le hs.1, hs.2.trans_lt h1⟩
    exact ⟨_, ⟨lt s, ⟨lt_strictMono.monotoneOn m0 ms hs.1, lt_strictMono.monotoneOn ms m1 hs.2⟩, rfl⟩, (lineArc_mid ms).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨s, ms, rfl⟩ := N29_5Fin.exists_lt x
    exact ⟨s, ⟨(lt_strictMono.le_iff_le m0 ms).1 hx.1, (lt_strictMono.le_iff_le ms m1).1 hx.2⟩, lineArc_mid ms⟩

/-- A preconnected set which meets an open set and misses its boundary lies in it. -/
theorem sub_of_closure {S W J : Set ℂ} (hS : IsPreconnected S) (hW : IsOpen W) (hc : closure W ⊆ W ∪ J) (hJ : Disjoint S J) (hn : (S ∩ W).Nonempty) : S ⊆ W := by
  refine hS.subset_left_of_subset_union hW isClosed_closure.isOpen_compl (disjoint_left.2 fun v hv h => h (subset_closure hv)) (fun w hw => ?_) hn
  by_cases h : w ∈ closure W
  · exact Or.inl ((hc h).resolve_right (disjoint_left.1 hJ hw))
  · exact Or.inr h

/-- **The cell of a point between two lines which touch.** -/
theorem cell_chart (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (e0 : ∀ x ≤ 0, f x = g x) (e1 : ∀ x, 1 ≤ x → f x = g x) {z : ℂ} (hz : z ∈ Gap f g) :
    ∃ x₀ x₁ y₀ y₁ : ℝ, 0 ≤ x₀ ∧ x₀ < x₁ ∧ x₁ ≤ 1 ∧ y₀ ∈ Icc (0:ℝ) 1 ∧ y₁ ∈ Icc (0:ℝ) 1 ∧ f x₀ = g y₀ ∧ f x₁ = g y₁ ∧
      ∃ F, StripChart F (pt '' connectedComponentIn (Gap f g) z) (pt (f x₀)) (pt (f x₁)) := by
  obtain ⟨s₀, s₁, t₀, t₁, C, hzin, -⟩ := exists_cell hf hg hfg hz
  have key : ∀ s ∈ Ioo (0:ℝ) 1, lt s ≤ 0 ∨ 1 ≤ lt s → s ∉ Ioo s₀ s₁ := fun s hs h h' => by
    refine C.free s h' s (Ioo_subset_Icc_self hs) ?_
    rw [lineArc_mid hs, lineArc_mid hs]
    rcases h with h | h
    · rw [e0 _ h]
    · rw [e1 _ h]
  obtain ⟨a, ha, ea⟩ := N29_5Fin.exists_lt 0
  obtain ⟨b, hb, eb⟩ := N29_5Fin.exists_lt 1
  have h0 : a ≤ s₀ := by
    by_contra hn
    have hm : s₀ < min a s₁ := lt_min (not_le.1 hn) C.slt
    have h1 : (s₀ + min a s₁) / 2 < a := by linarith [min_le_left a s₁]
    have h2 : (s₀ + min a s₁) / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [C.s0], h1.trans ha.2⟩
    exact key _ h2 (Or.inl (ea ▸ (lt_strictMono h2 ha h1).le)) ⟨by linarith, by linarith [min_le_right a s₁]⟩
  have h1 : s₁ ≤ b := by
    by_contra hn
    have hm : max b s₀ < s₁ := max_lt (not_le.1 hn) C.slt
    have h1 : b < (s₁ + max b s₀) / 2 := by linarith [le_max_left b s₀]
    have h2 : (s₁ + max b s₀) / 2 ∈ Ioo (0:ℝ) 1 := ⟨hb.1.trans h1, by linarith [C.s1]⟩
    exact key _ h2 (Or.inr (eb ▸ (lt_strictMono hb h2 h1).le)) ⟨by linarith [le_max_right b s₀], by linarith⟩
  have s0p : 0 < s₀ := ha.1.trans_le h0
  have s1p : s₁ < 1 := h1.trans_lt hb.2
  have m0 : s₀ ∈ Ioo (0:ℝ) 1 := ⟨s0p, C.slt.trans s1p⟩
  have m1 : s₁ ∈ Ioo (0:ℝ) 1 := ⟨s0p.trans C.slt, s1p⟩
  have n0 : t₀ ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam (f := g) C.t0I (by rw [← C.opening]; exact lineArc_mem m0)
  have n1 : t₁ ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam (f := g) C.t1I (by rw [← C.closing]; exact lineArc_mem m1)
  have c0 : f (lt s₀) = g (lt t₀) := pk_injective (by rw [← lineArc_mid m0, ← lineArc_mid n0]; exact C.opening)
  have c1 : f (lt s₁) = g (lt t₁) := pk_injective (by rw [← lineArc_mid m1, ← lineArc_mid n1]; exact C.closing)
  have x0 : 0 ≤ lt s₀ := ea ▸ lt_strictMono.monotoneOn ha m0 h0
  have x1 : lt s₁ ≤ 1 := eb ▸ lt_strictMono.monotoneOn m1 hb h1
  have x01 : lt s₀ < lt s₁ := lt_strictMono m0 m1 C.slt
  have y01 : lt t₀ < lt t₁ := lt_strictMono n0 n1 C.tlt
  have times : ∀ x y, x ∈ Icc (0:ℝ) 1 → f x = g y → y ∈ Icc (0:ℝ) 1 := fun x y hx e => by
    constructor
    · by_contra hn
      have := hf.inj (e.trans (e0 y (not_le.1 hn).le).symm)
      exact hn (this ▸ hx.1)
    · by_contra hn
      have := hf.inj (e.trans (e1 y (not_le.1 hn).le).symm)
      exact hn (this ▸ hx.2)
  refine ⟨lt s₀, lt s₁, lt t₀, lt t₁, x0, x01, x1, times _ _ ⟨x0, x01.le.trans x1⟩ c0, times _ _ ⟨x0.trans x01.le, x1⟩ c1, c0, c1, ?_⟩
  -- the boundary in the plane
  set J : Set ℂ := f '' Icc (lt s₀) (lt s₁) ∪ g '' Icc (lt t₀) (lt t₁) with hJ
  have hL : pk '' J = loop f g s₀ s₁ t₀ t₁ := by
    rw [hJ, image_union, ← arc_img f s0p s1p C.slt.le, ← arc_img g n0.1 n1.2 C.tlt.le]; rfl
  have Jj : LQGMetric.JordanMap.IsJordanCurve J := by
    have u := isArcFrom_sub x01 hf.cont.continuousOn hf.inj.injOn
    have v := isArcFrom_sub y01 hg.cont.continuousOn hg.inj.injOn
    rw [← c0, ← c1] at v
    have := InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union u v ?_
    · rwa [sub_image x01.le, sub_image y01.le] at this
    · rw [sub_image x01.le, sub_image y01.le]
      rintro w ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      rcases hx.1.eq_or_lt with h | h
      · exact Or.inl (by rw [h])
      rcases hx.2.eq_or_lt with h' | h'
      · exact Or.inr (by rw [h']; rfl)
      obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt x
      obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt y
      exact absurd (by rw [lineArc_mid hs, lineArc_mid ht, e])
        (C.free s ⟨(lt_strictMono.lt_iff_lt m0 hs).1 h, (lt_strictMono.lt_iff_lt hs m1).1 h'⟩ t (Ioo_subset_Icc_self ht))
  have LJ := C.jordan hf hg
  rw [C.comp_eq hf hg hfg hzin]
  set D := jordanIn (loop f g s₀ s₁ t₀ t₁) with hD
  set W := pk ⁻¹' D with hW
  have Wo : IsOpen W := (InteractingSLE.WangWu.isOpen_jordanIn LJ).preimage continuous_pk
  have Wn : W.Nonempty := ⟨z, hzin⟩
  have WJ : Disjoint W J := disjoint_left.2 fun w hw h => InteractingSLE.WangWu.jordanIn_subset_compl _ hw (hL ▸ mem_image_of_mem pk h)
  have cl : closure W ⊆ W ∪ J := fun p hp => by
    have h2 : pk p ∈ closure D := map_mem_closure continuous_pk hp fun _ h => h
    rw [hD, InteractingSLE.WangWu.closure_jordanIn LJ] at h2
    rcases h2 with h | h
    · exact Or.inl h
    · rw [← hL] at h
      obtain ⟨p', h, e⟩ := h
      exact Or.inr (pk_injective e ▸ h)
  have Wb : Bornology.IsBounded W := by
    have hcD : closure D ⊆ Diam := by
      rw [hD, InteractingSLE.WangWu.closure_jordanIn LJ]
      exact union_subset C.inside_Diam (hL ▸ image_subset_Diam J)
    have hk : IsCompact (closure D) := (InteractingSLE.WangWu.isBounded_jordanIn LJ).isCompact_closure
    refine (hk.image_of_continuousOn (continuousOn_unpk.mono hcD)).isBounded.subset fun w hw => ?_
    exact ⟨pk w, subset_closure hw, unpk_pk w⟩
  have eq : W = jordanIn J := by
    refine Subset.antisymm (fun w hw => ?_) ?_
    · have hwJ : w ∈ Jᶜ := disjoint_left.1 WJ hw
      refine ⟨hwJ, Wb.subset (sub_of_closure isPreconnected_connectedComponentIn Wo cl ?_ ⟨w, mem_connectedComponentIn hwJ, hw⟩)⟩
      exact disjoint_left.2 fun v hv => connectedComponentIn_subset _ _ hv
    · refine sub_of_closure (InteractingSLE.WangWu.isPreconnected_jordanIn Jj) Wo cl
        (disjoint_left.2 fun w hw => InteractingSLE.WangWu.jordanIn_subset_compl J hw) ?_
      have hwJ : z ∈ Jᶜ := disjoint_left.1 WJ hzin
      refine ⟨z, ⟨hwJ, Wb.subset (sub_of_closure isPreconnected_connectedComponentIn Wo cl ?_ ⟨z, mem_connectedComponentIn hwJ, hzin⟩)⟩, hzin⟩
      exact disjoint_left.2 fun v hv => connectedComponentIn_subset _ _ hv
  rw [eq]
  refine N78_Determine.jordan_chart Jj (Or.inl ⟨_, left_mem_Icc.2 x01.le, rfl⟩) (Or.inl ⟨_, right_mem_Icc.2 x01.le, rfl⟩) (fun h => x01.ne (hf.inj h))
    (InteractingSLE.WangWu.isOpen_jordanIn Jj) (InteractingSLE.WangWu.isPreconnected_jordanIn Jj) (eq ▸ Wn)

end IGBlueprint.Lib.N78_Mpq
