import IGBlueprint.Lib.N77_5FinPrdClnSid

/-!
# 77.5, clean ribbons: the geometry

`Two`: the second path has a contact on the inner stub and one on the outer stub, and between them it stays off the disk of the ribbon.
`mid_clean`: then the first path between its tips is off the stubs. `path_clean`: the whole second path is off the disk of the ribbon.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology Metric
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N77_5FinPrd.Cln

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N77_5FinPrd.Fgo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N29_5Fin (deck_add Below lineArc Cell loop Gap)
open IGBlueprint.Lib.N77_2Fin (Cuts Core cuts_of_ordered core_of_ordered contact_order proper_deck deck_cancel)
open IGBlueprint.Lib.N77_5FinFst.Len
open IGBlueprint.Lib.N77_5Second (gap Triple)

local notation "𝕀" => unitInterval
local notation "ℓt" => N29_5Fin.lt

/-- A contact of the first line with its translate, on the second line (the two ends are contacts). -/
structure Ct (a b : Passage) (s₀ s₁ τ : ℝ) : Prop where
  i0 : s₀ ∈ 𝕀
  i1 : s₁ ∈ 𝕀
  iτ : τ ∈ 𝕀
  e0 : lineArc a.pos s₀ = lineArc b.pos τ
  e1 : lineArc (deck 1 ∘ a.pos) s₁ = lineArc b.pos τ

variable {A D : Curve} {a b : Passage} {x : DirectedPair} {α β : ℝ} {B : Ribbon} {s₀ s₁ τ s₀' s₁' τ' : ℝ}

theorem Ct.x0 (h : Ct a b s₀ s₁ τ) : ex a s₀ = ex b τ := by simp only [ex, h.e0]

theorem Ct.x1 (h : Ct a b s₀ s₁ τ) : ex a s₁ = ex b τ := by
  rw [← ex_shift a 1 s₁]
  show expPacked (pt (lineArc (deck 1 ∘ a.pos) s₁)) = _
  rw [h.e1]

theorem Ct.lt0 (C : Core a.pos b.pos) (h : Ct a b s₀ s₁ τ) (h' : Ct a b s₀' s₁' τ') : s₀ < s₀' ↔ τ < τ' :=
  N29_5Fin.contact_lt_iff C.lf C.lg C.lo h.i0 h.iτ h'.i0 h'.iτ h.e0 h'.e0

theorem Ct.lt1 (C : Core a.pos b.pos) (h : Ct a b s₀ s₁ τ) (h' : Ct a b s₀' s₁' τ') : s₁ < s₁' ↔ τ < τ' :=
  (N29_5Fin.contact_lt_iff C.lg (proper_deck C.lf 1) C.hi h.iτ h.i1 h'.iτ h'.i1 h.e1.symm h'.e1.symm).symm

/-- A contact is an end or it is inside. -/
theorem Ct.cases (C : Core a.pos b.pos) (h : Ct a b s₀ s₁ τ) : (s₀ = 0 ∧ s₁ = 0 ∧ τ = 0) ∨ (s₀ = 1 ∧ s₁ = 1 ∧ τ = 1) ∨
    (s₀ ∈ Ioo (0 : ℝ) 1 ∧ s₁ ∈ Ioo (0 : ℝ) 1 ∧ τ ∈ Ioo (0 : ℝ) 1) := by
  have i0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have z : Ct a b 0 0 0 := ⟨i0, i0, i0, by simp only [N29_5Fin.lineArc_zero], by simp only [N29_5Fin.lineArc_zero]⟩
  have o : Ct a b 1 1 1 := ⟨i1, i1, i1, by simp only [N29_5Fin.lineArc_one], by simp only [N29_5Fin.lineArc_one]⟩
  rcases N29_5Fin.Icc_cases h.iτ with rfl | rfl | h1
  · exact .inl ⟨N29_5Fin.lineArc_injOn C.lf h.i0 i0 (h.e0.trans z.e0.symm),
      N29_5Fin.lineArc_injOn (proper_deck C.lf 1) h.i1 i0 (h.e1.trans z.e1.symm), rfl⟩
  · exact .inr (.inl ⟨N29_5Fin.lineArc_injOn C.lf h.i0 i1 (h.e0.trans o.e0.symm),
      N29_5Fin.lineArc_injOn (proper_deck C.lf 1) h.i1 i1 (h.e1.trans o.e1.symm), rfl⟩)
  · exact .inr (.inr ⟨⟨(z.lt0 C h).2 h1.1, (h.lt0 C o).2 h1.2⟩, ⟨(z.lt1 C h).2 h1.1, (h.lt1 C o).2 h1.2⟩, h1⟩)

/-- A contact of the first line with its translate is on the second line. -/
theorem Ct.of_lines (C : Core a.pos b.pos) {s u : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (e : a.pos (ℓt s) = deck 1 (a.pos (ℓt u))) : ∃ τ, Ct a b s u τ := by
  have hs' := Ioo_subset_Icc_self hs
  have hu' := Ioo_subset_Icc_self hu
  have e' : lineArc a.pos s = lineArc (deck 1 ∘ a.pos) u := by
    rw [N29_5Fin.lineArc_mid hs, N29_5Fin.lineArc_mid hu, e]; rfl
  obtain ⟨σ, hσ, h⟩ := N29_5Fin.middle_contact C.lf C.lg (proper_deck C.lf 1) C.lo C.hi hs' hu' e'
  exact ⟨σ, hs', hu', hσ, h.symm, e'.symm.trans h.symm⟩

/-- The second path between a contact on the inner stub and one on the outer stub is off the disk. -/
structure Two (A D : Curve) (a b : Passage) (B : Ribbon) (c₀ c₁ σ e₀ e₁ ρ : ℝ) : Prop where
  cc : Ct a b c₀ c₁ σ
  ce : Ct a b e₀ e₁ ρ
  mc : ex b σ ∈ A.trace
  me : ex b ρ ∈ D.trace
  off : ∀ t ∈ uIcc σ ρ, ex b t ∉ B.outer

variable {c₀ c₁ σ e₀ e₁ ρ : ℝ}

theorem on_A (S : Stb A D a α β) {s : ℝ} (hs : s ∈ 𝕀) (h : s ≤ α) : ex a s ∈ A.trace := by rw [← S.trA]; exact ⟨s, ⟨hs.1, h⟩, rfl⟩
theorem on_D (S : Stb A D a α β) {s : ℝ} (hs : s ∈ 𝕀) (h : β ≤ s) : ex a s ∈ D.trace := by rw [← S.trD]; exact ⟨s, ⟨h, hs.2⟩, rfl⟩

theorem zero_A (S : Stb A D a α β) (b : Passage) : ex b 0 ∈ A.trace := by
  rw [ex_zero, ← ex_zero a]; exact on_A S ⟨le_rfl, zero_le_one⟩ S.mT.1.le
theorem one_D (S : Stb A D a α β) (b : Passage) : ex b 1 ∈ D.trace := by
  rw [ex_one, ← ex_one a]; exact on_D S ⟨zero_le_one, le_rfl⟩ S.mU.2.le

/-- A contact with a point on a stub and a time off this stub is not on the piece. -/
theorem no_near (H : Sc A D a b x α β B) (T : Two A D a b B c₀ c₁ σ e₀ e₁ ρ) (h : Ct a b s₀ s₁ τ) (hτ : τ ∈ uIcc σ ρ) :
    (ex b τ ∈ A.trace → s₀ ≤ α ∧ s₁ ≤ α) ∧ (ex b τ ∈ D.trace → β ≤ s₀ ∧ β ≤ s₁) := by
  have C := core_of_ordered H.ho
  have hne : σ ≠ ρ := fun h => disjoint_left.1 H.hAD T.mc (h ▸ T.me)
  -- both sides of an inner contact have points outside the piece
  have key : τ ∈ Ioo (0 : ℝ) 1 → s₀ ∈ Ioo (0 : ℝ) 1 → s₁ ∈ Ioo (0 : ℝ) 1 →
      (ex b τ ∈ A.trace ∧ (α < s₀ ∨ α < s₁)) ∨ (ex b τ ∈ D.trace ∧ (s₀ < β ∨ s₁ < β)) → False := by
    intro a1 a2 a3 hc
    have e0 : a.pos (ℓt s₀) = b.pos (ℓt τ) := by
      have := h.e0; rw [N29_5Fin.lineArc_mid a2, N29_5Fin.lineArc_mid a1] at this; exact N29_5Fin.pk_injective this
    have e1 : deck 1 (a.pos (ℓt s₁)) = b.pos (ℓt τ) := by
      have := h.e1; rw [N29_5Fin.lineArc_mid a3, N29_5Fin.lineArc_mid a1] at this; exact N29_5Fin.pk_injective this
    obtain ⟨n1, n2⟩ := near_out H a2 a3 a1 e0 e1 hc
    rcases hτ.2.eq_or_lt with h1 | h1
    · obtain ⟨t, ht, -, h2⟩ := n2 (min σ ρ) (h1 ▸ min_lt_max.2 hne)
      exact T.off t ⟨ht.1.le, (h1 ▸ ht.2).le⟩ h2
    · obtain ⟨t, ht, -, h2⟩ := n1 _ h1
      exact T.off t ⟨hτ.1.trans ht.1.le, ht.2.le⟩ h2
  have hα := H.S.mT
  have hβ := H.S.mU
  constructor
  · intro hA
    rcases h.cases C with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨a1, a2, a3⟩
    · exact ⟨hα.1.le, hα.1.le⟩
    · exact absurd (one_D H.S b) (disjoint_left.1 H.hAD hA)
    · by_contra hn
      refine key a3 a1 a2 (.inl ⟨hA, ?_⟩)
      by_contra! hn'; exact hn hn'
  · intro hD
    rcases h.cases C with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨a1, a2, a3⟩
    · exact absurd hD (disjoint_left.1 H.hAD (zero_A H.S b))
    · exact ⟨hβ.2.le, hβ.2.le⟩
    · by_contra hn
      refine key a3 a1 a2 (.inr ⟨hD, ?_⟩)
      by_contra! hn'; exact hn hn'

/-- The two contacts have their times on the two stubs. -/
theorem Two.times (H : Sc A D a b x α β B) (T : Two A D a b B c₀ c₁ σ e₀ e₁ ρ) :
    (c₀ ≤ α ∧ c₁ ≤ α) ∧ (β ≤ e₀ ∧ β ≤ e₁) ∧ σ < ρ := by
  have h1 := (no_near H T T.cc left_mem_uIcc).1 T.mc
  have h2 := (no_near H T T.ce right_mem_uIcc).2 T.me
  exact ⟨h1, h2, (T.cc.lt0 (core_of_ordered H.ho) T.ce).1 (h1.1.trans_lt (H.S.TU.trans_le h2.1))⟩

/-- **Each contact on a stub has both times on this stub.** -/
theorem all_times (H : Sc A D a b x α β B) (T : Two A D a b B c₀ c₁ σ e₀ e₁ ρ) (h : Ct a b s₀ s₁ τ) :
    (ex b τ ∈ A.trace → s₀ ≤ α ∧ s₁ ≤ α) ∧ (ex b τ ∈ D.trace → β ≤ s₀ ∧ β ≤ s₁) := by
  have C := core_of_ordered H.ho
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := T.times H
  rcases lt_or_ge τ σ with h6 | h6
  · have k0 := ((h.lt0 C T.cc).2 h6).le.trans h1
    have k1 := ((h.lt1 C T.cc).2 h6).le.trans h2
    exact ⟨fun _ => ⟨k0, k1⟩, fun hD => absurd hD (disjoint_left.1 H.hAD (h.x0 ▸ on_A H.S h.i0 k0))⟩
  rcases lt_or_ge ρ τ with h7 | h7
  · have k0 := h3.trans ((T.ce.lt0 C h).2 h7).le
    have k1 := h4.trans ((T.ce.lt1 C h).2 h7).le
    exact ⟨fun hA => absurd (h.x0 ▸ on_D H.S h.i0 k0) (disjoint_left.1 H.hAD hA), fun _ => ⟨k0, k1⟩⟩
  · exact no_near H T h (by rw [uIcc_of_le h5.le]; exact ⟨h6, h7⟩)

/-- **The first path between its tips is off the stubs.** -/
theorem mid_clean (H : Sc A D a b x α β B) (T : Two A D a b B c₀ c₁ σ e₀ e₁ ρ) {s : ℝ} (hs : s ∈ Ioo α β) : ex a s ∈ B.outer := by
  have C := core_of_ordered H.ho
  have K := (cuts_of_ordered H.ho).1
  have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨H.S.mT.1.trans hs.1, hs.2.trans H.S.mU.2⟩
  refine H.hB.2.1 ((H.mid s hs).resolve_right fun hf => ?_)
  have hR := H.hR hf
  -- the point is a contact with a time between the tips
  have key : ∀ {u : ℝ} {k : ℤ}, u ∈ Ioo (0 : ℝ) 1 → u ≠ s → a.pos (ℓt s) = deck k (a.pos (ℓt u)) → False := by
    intro u k hu hne e
    have hk : k ≠ 0 := by
      rintro rfl
      refine hne ?_
      have h1 : a.pos (ℓt s) = a.pos (ℓt u) := by simpa [deck] using e
      exact (N29_5Fin.lt_strictMono.injOn hsI hu (C.lf.inj h1)).symm
    have fin : ∀ {p q τ : ℝ}, Ct a b p q τ → (p = s ∨ q = s) → False := by
      intro p q τ h hpq
      have hxs : ex b τ = ex a s := by rcases hpq with rfl | rfl; exacts [h.x0.symm, h.x1.symm]
      obtain ⟨t1, t2⟩ := all_times H T h
      rw [hxs] at t1 t2
      rcases hR with hR | hR
      · obtain ⟨t3, t4⟩ := t1 hR
        rcases hpq with rfl | rfl <;> linarith [hs.1]
      · obtain ⟨t3, t4⟩ := t2 hR
        rcases hpq with rfl | rfl <;> linarith [hs.2]
    rcases near_one K hk e with ⟨v, hv⟩ | ⟨v, hv⟩ <;> obtain ⟨v, hv', rfl⟩ := N29_5Fin.exists_lt v
    · obtain ⟨τ, h⟩ := Ct.of_lines C hsI hv' hv
      exact fin h (.inl rfl)
    · obtain ⟨τ, h⟩ := Ct.of_lines C hv' hsI hv
      exact fin h (.inr rfl)
  rw [ex_mid hsI] at hR
  rcases hR with hR | hR
  · obtain ⟨u, hu, h1, k, hk⟩ := time_A H.S hR
    exact key hu (h1.trans_lt hs.1).ne hk
  · obtain ⟨u, hu, h1, k, hk⟩ := time_D H.S hR
    exact key hu (hs.2.trans_le h1).ne' hk

/-- A connected open set which meets a cell with its boundary off the set is in the cell. -/
theorem cell_off (C : Core a.pos b.pos) (ho : orderedLifts a b x) {V : Set Sph} (hV : IsPreconnected V) {t₀ t₁ : ℝ}
    (h : Cell a.pos (deck 1 ∘ a.pos) s₀ s₁ t₀ t₁) (h0 : ∀ s ∈ Icc s₀ s₁, ex a s ∉ V) (h1 : ∀ s ∈ Icc t₀ t₁, ex a s ∉ V)
    {w : ℂ} (hw : N29_5Fin.pk w ∈ jordanIn (loop a.pos (deck 1 ∘ a.pos) s₀ s₁ t₀ t₁)) (hwV : pt (Complex.exp w) ∈ V) :
    Disjoint V x.1.trace := by
  have hp := proper_deck C.lf 1
  have hb := C.lo.trans C.hi
  set J := jordanIn (loop a.pos (deck 1 ∘ a.pos) s₀ s₁ t₀ t₁) with hJ
  have hin : J ⊆ N29_5Fin.pk '' Gap a.pos (deck 1 ∘ a.pos) := h.inside_gap C.lf hp hb
  set G : Set ℂ := N29_5Fin.pk ⁻¹' J with hG
  have hGg : G ⊆ gap a (a.translate 1) := fun z hz => N29_5Fin.pk_image_iff.1 (hin hz)
  have hGo : IsOpen G := by
    rw [hG, hJ, ← h.comp_eq C.lf hp hb hw]
    exact (N29_5Fin.isOpen_Gap C.lf hp).connectedComponentIn
  set U : Set Sph := (fun z => pt (Complex.exp z)) '' G with hU
  have hUo : IsOpen U := (OnePoint.isOpenMap_coe.comp Complex.isOpenMap_exp) _ hGo
  have hUe : U = expPacked '' (pt '' J) := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨_, hz, rfl⟩, N34_3.expPacked_packed_gap z⟩
    · rintro ⟨_, ⟨_, hz, rfl⟩, rfl⟩
      obtain ⟨z, -, rfl⟩ := hin hz
      exact ⟨z, hz, (N34_3.expPacked_packed_gap z).symm⟩
  have hcl : closure U ⊆ U ∪ (ex a '' Icc s₀ s₁ ∪ ex a '' Icc t₀ t₁) := by
    have hj := h.jordan C.lf hp
    have hc : IsCompact (pt '' closure J) :=
      ((InteractingSLE.WangWu.isBounded_jordanIn hj).isCompact_closure).image OnePoint.continuous_coe
    have hsub : pt '' closure J ⊆ ({pt (-1)} ∪ {pt 1}) ∪ packed '' univ := by
      rw [InteractingSLE.WangWu.closure_jordanIn hj]
      rintro _ ⟨q, hq | hq, rfl⟩
      · obtain ⟨z, -, rfl⟩ := hin hq
        exact .inr ⟨z, trivial, rfl⟩
      · rcases h.loop_sub hq with hq | hq | hq
        · rw [← N29_5Fin.range_pk] at hq
          obtain ⟨z, rfl⟩ := hq
          exact .inr ⟨z, trivial, rfl⟩
        · exact .inl (.inr (congrArg pt hq))
        · exact .inl (.inl (congrArg pt hq))
    have hc2 := (hc.image_of_continuousOn ((N34_3.continuousOn_expPacked_gap univ).mono hsub)).isClosed
    refine (closure_minimal (by rw [hUe]; exact image_mono (image_mono subset_closure)) hc2).trans ?_
    rw [InteractingSLE.WangWu.closure_jordanIn hj]
    rintro _ ⟨_, ⟨q, hq | hq, rfl⟩, rfl⟩
    · exact .inl (hUe ▸ ⟨_, ⟨_, hq, rfl⟩, rfl⟩)
    · rcases hq with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact .inr (.inl ⟨s, hs, rfl⟩)
      · exact .inr (.inr ⟨s, hs, (ex_shift a 1 s).symm⟩)
  have hVU : V ⊆ U := by
    refine hV.subset_of_closure_inter_subset hUo ⟨_, hwV, w, hw, rfl⟩ ?_
    rintro p ⟨hp1, hp2⟩
    rcases hcl hp1 with h2 | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact h2
    · exact absurd hp2 (h0 s hs)
    · exact absurd hp2 (h1 s hs)
  refine disjoint_left.2 fun p hp => ?_
  obtain ⟨z, hz, rfl⟩ := hVU hp
  exact gap_off ho (hGg hz)

/-- **The second path is off the disk of the ribbon.** -/
theorem path_clean (H : Sc A D a b x α β B) (T : Two A D a b B c₀ c₁ σ e₀ e₁ ρ) {t : ℝ} (ht : t ∈ 𝕀) : ex b t ∉ B.outer := by
  intro htB
  have C := core_of_ordered H.ho
  have hp := proper_deck C.lf 1
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := T.times H
  have offA : ∀ s ∈ 𝕀, s ≤ α → ex a s ∉ B.outer := fun s hs h h' => disjoint_left.1 H.hd h' (.inl (on_A H.S hs h))
  have offD : ∀ s ∈ 𝕀, β ≤ s → ex a s ∉ B.outer := fun s hs h h' => disjoint_left.1 H.hd h' (.inr (on_D H.S hs h))
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    rcases N29_5Fin.Icc_cases ht with rfl | rfl | h
    · exact absurd (.inl (zero_A H.S b)) (disjoint_left.1 H.hd htB)
    · exact absurd (.inr (one_D H.S b)) (disjoint_left.1 H.hd htB)
    · exact h
  -- the time is before the first contact or after the second one
  have hside : t < σ ∨ ρ < t := by
    by_contra! hn
    exact T.off t (by rw [uIcc_of_le h5.le]; exact hn) htB
  by_cases r0 : b.pos (ℓt t) ∈ range a.pos
  · obtain ⟨u, hu⟩ := r0
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
    have hsI := Ioo_subset_Icc_self hs
    have e : lineArc a.pos s = lineArc b.pos t := by rw [N29_5Fin.lineArc_mid hs, N29_5Fin.lineArc_mid htI, hu]
    have e' : ex a s = ex b t := by simp only [ex, e]
    rcases hside with h | h
    · refine offA s hsI ?_ (e' ▸ htB)
      exact ((N29_5Fin.contact_lt_iff C.lf C.lg C.lo hsI ht T.cc.i0 T.cc.iτ e T.cc.e0).2 h).le.trans h1
    · refine offD s hsI ?_ (e' ▸ htB)
      exact h3.trans ((N29_5Fin.contact_lt_iff C.lf C.lg C.lo T.ce.i0 T.ce.iτ hsI ht T.ce.e0 e).2 h).le
  by_cases r1 : b.pos (ℓt t) ∈ range (deck 1 ∘ a.pos)
  · obtain ⟨u, hu⟩ := r1
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
    have hsI := Ioo_subset_Icc_self hs
    have e : lineArc (deck 1 ∘ a.pos) s = lineArc b.pos t := by rw [N29_5Fin.lineArc_mid hs, N29_5Fin.lineArc_mid htI, hu]
    have e' : ex a s = ex b t := by
      rw [← ex_shift a 1 s]
      show expPacked (pt (lineArc (deck 1 ∘ a.pos) s)) = _
      rw [e]
    rcases hside with h | h
    · refine offA s hsI ?_ (e' ▸ htB)
      exact ((N29_5Fin.contact_lt_iff C.lg hp C.hi ht hsI T.cc.iτ T.cc.i1 e.symm T.cc.e1.symm).1 h).le.trans h2
    · refine offD s hsI ?_ (e' ▸ htB)
      exact h4.trans ((N29_5Fin.contact_lt_iff C.lg hp C.hi T.ce.iτ T.ce.i1 ht hsI T.ce.e1.symm e.symm).1 h).le
  have hg : b.pos (ℓt t) ∈ Gap a.pos (deck 1 ∘ a.pos) := by
    constructor
    · by_contra hn; exact r0 (N29_5Fin.mem_range_of_notMem C.lf hn (C.lo.up C.lg _))
    · by_contra hn; exact r1 (N29_5Fin.mem_range_of_notMem hp (C.hi.down C.lg _) hn)
  obtain ⟨p₀, p₁, q₀, q₁, h, hin, -⟩ := N29_5Fin.exists_cell C.lf hp (C.lo.trans C.hi) hg
  obtain ⟨τ₀, τ₁, i0, i1, hτ, f0, f1⟩ := h.exists_times C.lf C.lg hp C.lo C.hi
  have hmem : t ∈ Icc τ₀ τ₁ := h.mem_times C.lf C.lg hp C.lo C.hi i0 i1 hτ f0 f1 ht
    (subset_closure (by rw [N29_5Fin.lineArc_mid htI]; exact hin))
  have k0 : Ct a b p₀ q₀ τ₀ := ⟨h.s0I, h.t0I, i0, f0.symm, (f0.trans h.opening).symm⟩
  have k1 : Ct a b p₁ q₁ τ₁ := ⟨h.s1I, h.t1I, i1, f1.symm, (f1.trans h.closing).symm⟩
  -- the cell is before the first contact or after the second one
  have nin : ∀ {u v τ : ℝ}, Ct a b u v τ → ¬ (p₀ < u ∧ u < p₁) := fun {u v τ} k hu =>
    h.free u hu v k.i1 (k.e0.trans k.e1.symm)
  have hoff : (∀ s ∈ Icc p₀ p₁, ex a s ∉ B.outer) ∧ ∀ s ∈ Icc q₀ q₁, ex a s ∉ B.outer := by
    rcases hside with h6 | h6
    · have h7 : p₀ < c₀ := (k0.lt0 C T.cc).2 (hmem.1.trans_lt h6)
      have h8 : p₁ ≤ c₀ := not_lt.1 fun h' => nin T.cc ⟨h7, h'⟩
      have h9 : q₁ ≤ c₁ := not_lt.1 fun h' => absurd ((T.cc.lt0 C k1).2 ((T.cc.lt1 C k1).1 h')) (not_lt.2 h8)
      exact ⟨fun s hs => offA s ⟨h.s0.trans hs.1, hs.2.trans h.s1⟩ (hs.2.trans (h8.trans h1)),
        fun s hs => offA s ⟨h.t0.trans hs.1, hs.2.trans h.t1⟩ (hs.2.trans (h9.trans h2))⟩
    · have h7 : e₀ < p₁ := (T.ce.lt0 C k1).2 (h6.trans_le hmem.2)
      have h8 : e₀ ≤ p₀ := not_lt.1 fun h' => nin T.ce ⟨h', h7⟩
      have h9 : e₁ ≤ q₀ := not_lt.1 fun h' => absurd ((k0.lt0 C T.ce).2 ((k0.lt1 C T.ce).1 h')) (not_lt.2 h8)
      exact ⟨fun s hs => offD s ⟨h.s0.trans hs.1, hs.2.trans h.s1⟩ (h3.trans (h8.trans hs.1)),
        fun s hs => offD s ⟨h.t0.trans hs.1, hs.2.trans h.t1⟩ (h4.trans (h9.trans hs.1))⟩
  have hconn : IsPreconnected B.outer := H.hB.1.1.1.2.1.2.isPreconnected
  have hdis := cell_off C H.ho hconn h hoff.1 hoff.2 hin (by rw [← ex_mid htI]; exact htB)
  obtain ⟨s, hs⟩ := nonempty_Ioo.2 H.S.TU
  refine disjoint_left.1 hdis (mid_clean H T hs) ?_
  rw [trace_ex H.ho.1]
  exact ⟨s, ⟨H.S.mT.1.le.trans hs.1.le, hs.2.le.trans H.S.mU.2.le⟩, rfl⟩

end IGBlueprint.Lib.N77_5FinPrd.Cln
