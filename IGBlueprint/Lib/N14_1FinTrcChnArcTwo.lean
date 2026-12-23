import IGBlueprint.Lib.N14_1FinTrcChnArcWay

/-!
# The pockets of two chords, from the frame

`arcs_two`: a frame gives the pockets of `ArcsS` for each pair of chords, if one of them has a way.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N9_3Fin (ext Cht)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not outS_dom outS_cht)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {s : Side} {P Q : Tst} {a : ℝ} {β : Bool → ℝ → Sph} {u v : ℂ → ℝ} {X W : Curve} {d d' : ChordData} {c c' : Stage} {t t' : ℝ≥0}
  {ℓ ℓ' : Curve} {κ κ' : Bool → ℝ → ℂ} {y₁ y₀ y₁' y₀' : Bool → ℝ} {u₁ u₁' : ℝ} {e e' : Bool → ℝ}

theorem One.scl (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) (i : Bool) {r : ℝ} (hr : r ∈ I) : e i * r ∈ I :=
  ⟨mul_nonneg (h.mem i).1.le hr.1, by nlinarith [(h.mem i).1, (h.mem i).2, hr.1, hr.2]⟩

/-- A point of the wall beyond the cuts, off a closed set which contains the rim inside the half plane. -/
theorem one_wall (hf : Frm s P Q a β u v) (hc : Cur s X) (hd : OutS s X d) (h : One s Q β X d c t ℓ κ y₁ y₀ u₁ e) :
    ∃ C : Set Sph, IsClosed C ∧ (∀ r ∈ Icc u₁ 1, d.f (slit c t r) ∈ C) ∧ (∀ i, ∀ r ∈ I, d.f (pt (κ i r)) ∈ C) ∧
      (∀ i j, ∀ y ∈ j.ray, |orb s j (y₁ i) (y₀ i)| < |y| → d.f (realPt y) ∈ half → d.f (realPt y) ∈ C) ∧
      ∃ y r : ℝ, y ∈ s.ray ∧ (∀ i, |y₁ i| < |y|) ∧ d.f (realPt y) = realPt r ∧ realPt r ∉ C := by
  have hF := outS_cht hc hd
  have hS := h.bas.slt
  have cS : IsClosed ((d.f ∘ slit c t) '' Icc u₁ 1) := (isCompact_Icc.image_of_continuousOn ((hF.cont.comp hS.scont fun r hr => (hS.sub r hr).1).mono
    (Icc_subset_Icc_left h.bas.mem.1))).isClosed
  have cβ : ∀ i, IsClosed (β i '' I) := fun i => (isCompact_Icc.image_of_continuousOn (hf.cont i)).isClosed
  have cX : IsClosed X.trace := (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont X)).isClosed
  refine ⟨(d.f ∘ slit c t) '' Icc u₁ 1 ∪ ((β true '' I ∪ β false '' I) ∪ X.trace), cS.union (((cβ _).union (cβ _)).union cX), fun r hr => .inl ⟨r, hr, rfl⟩,
    fun i r hr => ?_, fun i j y hy _ hh => ?_, ?_⟩
  · rw [h.val i r hr]
    cases i
    · exact .inr (.inl (.inr ⟨_, h.scl _ hr, rfl⟩))
    · exact .inr (.inl (.inl ⟨_, h.scl _ hr, rfl⟩))
  · rcases side_or s j with rfl | rfl
    · have h6 : d.f (realPt y) ∈ j.physicalRay := hd.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact absurd hh (N14_1FinTrcFwd.ray_pt h6).2.2
    · have h6 : d.f (realPt y) ∈ X.openTrace := hd.crv ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact .inr (.inr (N14_1FinTrcFwd.open_sub X h6))
  · obtain ⟨m1, m2⟩ := ray_mk s (r := |y₁ true| + |y₁ false| + 1) (by positivity)
    set y := s.sign * (|y₁ true| + |y₁ false| + 1)
    have hlt : ∀ i, |y₁ i| < |y| := fun i => by
      rw [m2]; cases i
      · linarith [abs_nonneg (y₁ true)]
      · linarith [abs_nonneg (y₁ false)]
    have h6 : d.f (realPt y) ∈ s.physicalRay := hd.ray ▸ ⟨_, ⟨y, m1, rfl⟩, rfl⟩
    obtain ⟨r, hr, er⟩ := id h6
    refine ⟨y, r, m1, hlt, er.symm, ?_⟩
    have hβ : ∀ i, realPt r ∉ β i '' I := by
      rintro i ⟨x, hx, e1⟩
      rcases hx.1.eq_or_lt with h1 | h1
      · rw [← h1, ← (h.ends i).1, er] at e1
        have h2 := N7_3Fin.realPt_inj (hF.inj (real_closed _) (real_closed _) e1)
        have h3 := hlt i
        rw [h2] at h3; exact lt_irrefl _ h3
      rcases hx.2.eq_or_lt with h2 | h2
      · have h3 := hf.one i
        rw [← h2, e1, er] at h3
        exact N14_1FinTrcFwd.ray_disj h6 h3
      · exact real_not r (e1 ▸ hf.up i x ⟨h1, h2⟩)
    rintro (⟨x, hx, e1⟩ | (h1 | h1) | h1)
    · have h2 := hF.up (h.bas.mid x hx)
      have e2 : d.f (slit c t x) = realPt r := e1
      rw [e2] at h2; exact real_not r h2
    · exact hβ _ h1
    · exact hβ _ h1
    · rw [er] at h1; exact (outS_dom hc hd).ray_not h6 h1

/-- **The pockets for two chords.** -/
theorem arcs_two {L : ℕ} {B : ℝ} (hu : Continuous (ext u)) (hf : Frm s P Q a β u v) (hP : P.ok) (hQ : Q.ok) (hT : TwoS (OutS s) s P a L B X W d d')
    (hA : Aft d Q.E c t ℓ) (hA' : Aft d' Q.E c' t' ℓ') (hℓ : LowG Q ℓ) (hℓ' : LowG Q ℓ') (hcr : crs Q.E ℓ = crs Q.E ℓ') (hw : Way Q (d.after c t)) :
    ∃ q q', Poks L B (d.after c t) q u v ∧ Poks L B (d'.after c' t') q' u v ∧ Match (d.after c t) (d'.after c' t') q q' := by
  have hF := outS_cht hT.cur hT.ch
  have hF' := outS_cht hT.cur' hT.ch'
  obtain ⟨κ, y₁, y₀, u₁, e, h⟩ := bas_of hf hP hQ hT.cur hT.pic hT.ch hA hℓ (way_one (way0_of hw hA.good hf.uR))
  obtain ⟨κ', y₁', y₀', u₁', e', h'⟩ := bas_of hf hP hQ hT.cur' hT.pic' hT.ch' hA' hℓ'
    (way_two hu hf hP hQ hT.cur hT.cur' hT.pic hT.pic' hT.same hT.ch hT.ch' hA hA' hℓ hℓ' hcr hw)
  have ee := first_same hf hP hT.cur hT.cur' hT.pic hT.pic' hT.same h h'
  choose τ hτ using fun i j => h.bas.exists_first i j
  have hτ' : ∀ i j, IsLeast {r ∈ I | pt (ori s j (κ' i) r) ∈ slit c' t' '' I} (τ i j) := fun i j => by
    rw [h'.hits hF' i j, ← hcr, ee, ← h.hits hF i j]; exact hτ i j
  obtain ⟨k, b, g, hk⟩ := h.bas.cuts hτ
  obtain ⟨k', b', g', hk'⟩ := h'.bas.cuts hτ'
  obtain ⟨-, cF, iF⟩ := aft_clock hA hF
  obtain ⟨-, cF', iF'⟩ := aft_clock hA' hF'
  have hu₁ : u₁ ∈ Ico (0 : ℝ) 1 := ⟨h.bas.mem.1, h.lt⟩
  have hu₁' : u₁' ∈ Ico (0 : ℝ) 1 := ⟨h'.bas.mem.1, h'.lt⟩
  have es := h.crsE.symm.trans (hcr.trans h'.crsE)
  have hS := same_arc cF cF' iF hu₁ hu₁' es
  have hS' := same_arc cF' cF iF' hu₁' hu₁ es.symm
  have eT : d.f (slit c t 1) = d'.f (slit c' t' 1) := by
    have h1 := (N11_3Fin.seg_ends cF h.bas.mem Bas.i1).2
    have h2 := (N11_3Fin.seg_ends cF' h'.bas.mem Bas.i1).2
    rw [es, h2] at h1; exact h1.symm
  obtain ⟨C, hC, c1, c2, c3, c4⟩ := one_wall hf hT.cur hT.ch h
  refine ⟨_, _, one_poks hf hP hT.cur hT.pic hT.ch hT.far hT.bdd hA h hk, one_poks hf hP hT.cur' hT.pic' hT.ch' hT.far' hT.bdd' hA' h' hk', ?_⟩
  exact hk.mtch hk' hF hF' rfl rfl (fun i r hr => by rw [h.val i r hr, h'.val i r hr, ee]) hS hS' eT (one_mrks hf hT.cur hT.ch hT.far hA h hk)
    (one_mrks hf hT.cur' hT.ch' hT.far' hA' h' hk')
    (one_lnk hf hP hT.cur hT.cur' hT.pic hT.pic' hT.same hT.ch hT.ch' hT.words hA hA' h h')
    (one_lnk hf hP hT.cur' hT.cur hT.pic' hT.pic hT.same.symm hT.ch' hT.ch (fun j x x' hx hx' e1 e2 => (hT.words j x' x hx' hx e1.symm (e1 ▸ e2)).symm)
      hA' hA h' h) hC c1 c2 c3 c4

end IGBlueprint.Lib.N14_1FinTrc
