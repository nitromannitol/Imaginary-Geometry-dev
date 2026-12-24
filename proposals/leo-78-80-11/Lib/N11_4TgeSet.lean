import IGBlueprint.Lib.N11_4TgeTxt
import IGBlueprint.Lib.N11_4SraMid
import IGBlueprint.Lib.N11_4TfaHul

/-! # Node 11.4, `HullStep`: a closed set round the hull

`sh`, `mb`: from the frame of the shields and of the middle box to base coordinates. `box0 J`, in the frame of the shields: the levels beyond `5L`, the line up to `-11/2 L`, the front
of the middle box, the tubes of the shields but their last patches and the boxes of the shields. `back_box`: the hull lies in it; `back_cup`: it lies beyond `-9/2 L`.
* `box_mid`: it misses the middle box beyond `re = 3/2` and the central arcs of the middle after the line `re = 9/4`.
* `box_arc`: an arc of a shield meets it at levels beyond `-6L` only. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Sra
open IGBlueprint.Lib.N11_4Tga (wayBack farC)
open IGBlueprint.Lib.N11_4Tfa (flank_some flank_none)

variable {J : Junction}

/-! ### Dilations -/

def dl (e : End) (r : ℝ) : Sph → Sph := dilation (Real.exp (e.sign * r))

theorem dl_cont (e : End) (r : ℝ) : Continuous (dl e r) := N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem dl_dl (e : End) (r r' : ℝ) (q : Sph) : dl e r (dl e r' q) = dl e (r + r') q := by
  unfold dl
  rw [mul_add, Real.exp_add]
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((Real.exp (e.sign * r) : ℂ) * ((Real.exp (e.sign * r') : ℂ) * z)) = pt (((Real.exp (e.sign * r) * Real.exp (e.sign * r') : ℝ) : ℂ) * z)
    rw [Complex.ofReal_mul, mul_assoc]

theorem dl_zero (e : End) (q : Sph) : dl e 0 q = q := N11_4Rfl.dil_zero e q

theorem dl_neg (e : End) (r : ℝ) (q : Sph) : dl e r (dl e (-r) q) = q := by rw [dl_dl, add_neg_cancel, dl_zero]
theorem neg_dl (e : End) (r : ℝ) (q : Sph) : dl e (-r) (dl e r q) = q := by rw [dl_dl, neg_add_cancel, dl_zero]

theorem mem_dl {e : End} {r : ℝ} {A : Set Sph} {q : Sph} : q ∈ dl e r '' A ↔ dl e (-r) q ∈ A :=
  ⟨by rintro ⟨p, hp, rfl⟩; rwa [neg_dl], fun h => ⟨_, h, dl_neg e r q⟩⟩

theorem dl_near {e : End} {r d : ℝ} {q : Sph} : dl e r q ∈ e.near d ↔ q ∈ e.near (d - r) := by
  have h := N11_4F.near_dil e (-r) d q
  rwa [show -(e.sign * -r) = e.sign * r by ring, ← sub_eq_add_neg] at h

theorem dl_half {e : End} {r : ℝ} {q : Sph} : dl e r q ∈ half ↔ q ∈ half := dilationHomeo_mem_half (Real.exp_pos _) q

theorem dl_cl {e : End} {r : ℝ} {q : Sph} : dl e r q ∈ closure half ↔ q ∈ closure half :=
  ⟨fun h => by have := N6_5.dilation_mapsTo_closure_half (Real.exp_pos (e.sign * -r)) h; exact (neg_dl e r q) ▸ this,
    fun h => N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) h⟩

theorem dl_pre (e : End) (r : ℝ) (A : Set Sph) : dl e r '' A = dl e (-r) ⁻¹' A := ext fun _ => mem_dl

theorem dl_closed (e : End) (r : ℝ) {A : Set Sph} (hA : IsClosed A) : IsClosed (dl e r '' A) := by rw [dl_pre]; exact hA.preimage (dl_cont _ _)

/-- The offset of the shields. -/
def mm (J : Junction) : ℝ := ((max J.a J.b : ℕ) : ℝ) * J.L

theorem mm_mem (hJ : J.OK) : 0 ≤ mm J ∧ mm J ≤ J.L := by
  have h : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have h0 : (0 : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := Nat.cast_nonneg _
  have := hJ.pos
  unfold mm
  constructor <;> nlinarith

theorem aa_mem (hJ : J.OK) : 0 ≤ (J.a : ℝ) * J.L ∧ (J.a : ℝ) * J.L ≤ J.L := by
  have h : (J.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
  have h0 : (0 : ℝ) ≤ (J.a : ℝ) := Nat.cast_nonneg _
  have := hJ.pos
  constructor <;> nlinarith

/-- From the frame of the shields to the frame of the middle, then to base coordinates. -/
theorem sh_mb (q : Sph) : dl J.e (J.a * J.L) (shiftH J q) = dl J.e (mm J) q := by
  refine (N11_4Rfl.dil_shift J _ q).trans ?_
  unfold dl mm lag
  congr 3; ring

/-! ### The set -/

/-- The tube of a shield but its last patch. -/
def etb (J : Junction) (t : Side) : Set Sph := ⋃ k ∈ {k : ℕ | k + 1 < (J.A.edge J.h t).broad.n}, closure ((J.A.edge J.h t).broad.patch k)

def Act (J : Junction) (t : Side) : Prop := J.e.wallValue (J.p.wall t) ≠ 0

def box0 (J : Junction) : Set Sph := closure (J.e.near (5 * J.L)) ∪ (halfᶜ ∩ cup' J) ∪ shiftH J ⁻¹' frt (J.mid J.i) ∪
    ⋃ t ∈ {t | Act J t}, (etb J t ∪ (J.A.edge J.h t).B.area)
where cup' (J : Junction) : Set Sph := (bey J.e (-(11 / 2 * J.L)))ᶜ

theorem side_finite : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false)
    (by intro a b; cases a <;> cases b <;> simp)

theorem mid_valid (hJ : J.OK) : (J.mid J.i).box.valid := (hJ.models.midBox J.i).valid.1

theorem area_closed {B : EndBox} (hB : B.valid) : IsClosed B.area := (N11_3Fin.frame_compact.image_of_continuousOn hB.1).isClosed

theorem etb_closed (t : Side) : IsClosed (etb J t) :=
  ((finite_Iio (J.A.edge J.h t).broad.n).subset fun k (hk : k + 1 < _) => (Nat.lt_succ_self k).trans hk).isClosed_biUnion fun _ _ => isClosed_closure

theorem half_open : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H

theorem box0_closed (hJ : J.OK) : IsClosed (box0 J) := by
  have := side_finite
  refine ((isClosed_closure.union (half_open.isClosed_compl.inter (isOpen_bey _ _).isClosed_compl)).union ((frt_closed (mid_valid hJ)).preimage (shiftH J).continuous)).union
    ((toFinite _).isClosed_biUnion fun t ht => (etb_closed t).union (area_closed (hJ.valid.2.1 J.h t ht).1))

/-! ### The hull lies in it -/

/-- A way through a tube: the box, an inner patch, or the last one. -/
theorem way_case {A : ArcLabel} {e : End} {L n : ℝ} (hT : Through A.broad e L n) {r : Curve} (hf : A.broad.follows r) {q : Sph} (hq : q ∈ r.trace) (hc : q ∈ closure half) :
    q ∈ e.near (-(4 * L)) ∧ (q ∈ e.near ((n - 1) * L) ∨ ∃ k, k + 1 < A.broad.n ∧ q ∈ A.broad.patch k) := by
  obtain ⟨k, hk, h⟩ := follows_mem hf hq
  refine ⟨hT.banks k hk ⟨h, hc⟩, ?_⟩
  by_cases h1 : k + 1 < A.broad.n
  · exact Or.inr ⟨k, h1, h⟩
  · have h2 : k = A.broad.n - 1 := by omega
    exact Or.inl (hT.ends.2.2.1 ⟨h2 ▸ h, hc⟩)

/-- What a way through the tube of the middle meets. -/
theorem mid_way (hJ : J.OK) {q : Sph} (hc : q ∈ closure half) {r : Curve} (hf : (J.A.mid J.i).broad.follows r) (he : (J.A.mid J.i).B.exterior r.rev) (hq : q ∈ r.trace) :
    q ∈ J.e.near (-(4 * J.L)) ∧ (q ∈ J.e.near (7 * J.L) ∨ q ∈ frt (J.mid J.i)) := by
  have hb := hJ.models.midBox J.i
  obtain ⟨h1, h2⟩ := way_case (hJ.models.midThrough J.i).1 hf hq hc
  refine ⟨h1, h2.imp (fun h => by rwa [show ((8 : ℝ) - 1) * J.L = 7 * J.L by ring] at h) ?_⟩
  rintro ⟨k, hk, h⟩
  have h6 := disjoint_left.1 he.2 (show q ∈ r.rev.trace by rw [N14_1.trace_rev_eq]; exact hq)
  rw [← hb.box] at h6
  rw [← hb.outer] at h hk
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · obtain ⟨z, ⟨hz, hz2⟩, rfl⟩ := (hJ.models.midInner J.i).start (subset_closure h)
    refine Or.inl ⟨z, ⟨hz, ?_, hz2⟩, rfl⟩
    by_contra h7
    exact h6 ⟨z, ⟨hz, (not_le.1 h7).le, hz2⟩, rfl⟩
  · refine Or.inr ⟨?_, mem_biUnion (show k ∈ {k : ℕ | 1 ≤ k ∧ k + 1 < (J.mid J.i).outer.n} from ⟨h0, hk⟩) (subset_closure h)⟩
    rintro ⟨z, hz, rfl⟩
    exact h6 ⟨z, ⟨⟨⟨by linarith [hz.1.1], hz.1.2.le⟩, abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩, hz.1.1.le, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩, rfl⟩

theorem area_near {J : Junction} (hL : 0 < J.L) {q : Sph} (h : q ∈ band 0 (J.L / 2)) {r : ℝ} (hr : J.L / 2 < r) : q ∈ J.e.near (-r) :=
  N11_4Tfa.band_sub J.e (by linarith) h

theorem mem_backN {A : Set Sph} (hA : IsClosed A) (h1 : closure half ∩ J.e.near (6 * J.L) ⊆ A) (h2 : (closure half \ half) ∩ J.e.near (-(9 / 2 * J.L)) ⊆ A)
    (h3 : wayBack J (J.box .redraw) ⊆ A) (h4 : ∀ t, Act J t → wayBack J (J.edgePiece t) ⊆ A) : backN J .redraw ⊆ A := by
  refine closure_minimal (union_subset (union_subset (union_subset h1 h2) h3) (iUnion_subset fun t => iUnion₂_subset fun Q hQ => ?_)) hA
  by_cases h : Act J t
  · have := flank_some h
    rw [this] at hQ
    obtain rfl := Option.some_injective _ hQ
    exact h4 t h
  · have := flank_none (J := J) (t := t) (not_not.1 h)
    rw [this] at hQ
    exact absurd hQ (Option.some_ne_none Q).symm

/-- **The hull lies beyond the level `-9/2 L`.** -/
theorem back_cup (hJ : J.OK) : backN J .redraw ⊆ cup J.e (-(9 / 2 * J.L)) := by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  obtain ⟨a0, a1⟩ := aa_mem hJ
  refine mem_backN (cup_closed _ _) (fun q hq => ⟨hq.1, near_cup (by linarith) hq.2⟩) (fun q hq => ⟨hq.1.1, near_bey hq.2⟩) ?_ fun t ht => ?_
  · rintro _ ⟨q, hq, rfl⟩
    show dl J.e (J.a * J.L) q ∈ _
    have key : q ∈ closure half ∧ q ∈ J.e.near (-(4 * J.L)) := by
      rcases hq with hq | ⟨h1, h2⟩
      · have h : q ∈ (J.A.mid J.i).B.area := image_mono (fun _ h => h.1) hq
        exact ⟨subset_closure ((hJ.valid.1 J.i).1.2.2 h), area_near hL ((hJ.valid.1 J.i).2.1 h) (by linarith)⟩
      · obtain ⟨r, hr, h⟩ := mem_iUnion₂.1 h2
        exact ⟨h1, (mid_way hJ h1 hr.2.1 hr.2.2 h).1⟩
    exact ⟨dl_cl.2 key.1, near_cup le_rfl (dl_near.2 (N11_4Rdn.near_mono (by linarith) key.2))⟩
  · rintro _ ⟨q, hq, rfl⟩
    show dl J.e (mm J) q ∈ _
    have key : q ∈ closure half ∧ q ∈ J.e.near (-(4 * J.L)) := by
      rcases hq with hq | ⟨h1, h2⟩
      · have h : q ∈ (J.A.edge J.h t).B.area := image_mono (fun _ h => h.1) hq
        exact ⟨subset_closure ((hJ.valid.2.1 J.h t ht).1.2.2 h), area_near hL ((hJ.valid.2.1 J.h t ht).2.1 h) (by linarith)⟩
      · obtain ⟨r, hr, h⟩ := mem_iUnion₂.1 h2
        exact ⟨h1, (way_case (hJ.models.edgeThrough J.h t ht) hr.2.1 h h1).1⟩
    exact ⟨dl_cl.2 key.1, near_cup le_rfl (dl_near.2 (N11_4Rdn.near_mono (by linarith) key.2))⟩

/-- **The hull lies in the set.** -/
theorem back_box (hJ : J.OK) : backN J .redraw ⊆ dl J.e (mm J) '' box0 J := by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  obtain ⟨a0, a1⟩ := aa_mem hJ
  obtain ⟨l0, l1⟩ := lag_mem hJ
  refine mem_backN (dl_closed _ _ (box0_closed hJ)) ?_ ?_ ?_ fun t ht => ?_
  · intro q hq
    refine mem_dl.2 (Or.inl (Or.inl (Or.inl (subset_closure (dl_near.2 (N11_4Rdn.near_mono (by linarith) hq.2))))))
  · intro q hq
    refine mem_dl.2 (Or.inl (Or.inl (Or.inr ⟨fun h => hq.1.2 (dl_half.1 h), near_cup le_rfl (dl_near.2 (N11_4Rdn.near_mono (by linarith) hq.2))⟩)))
  · rintro _ ⟨q, hq, rfl⟩
    show dl J.e (J.a * J.L) q ∈ _
    have e : dl J.e (J.a * J.L) q = dl J.e (mm J) ((shiftH J).symm q) := by rw [← sh_mb, (shiftH J).apply_symm_apply]
    rw [e]
    refine mem_image_of_mem _ (Or.inl ?_)
    have hs : shiftH J ((shiftH J).symm q) = q := (shiftH J).apply_symm_apply q
    have key : q ∈ J.e.near (7 * J.L) ∨ q ∈ frt (J.mid J.i) := by
      rcases hq with hq | ⟨h1, h2⟩
      · obtain ⟨z, ⟨hz, h1, h2⟩, rfl⟩ := hq
        refine Or.inr (Or.inl ⟨z, ⟨hz, by rw [h1]; norm_num, h2.trans (by norm_num)⟩, ?_⟩)
        rw [(hJ.models.midBox J.i).box]; rfl
      · obtain ⟨r, hr, h⟩ := mem_iUnion₂.1 h2
        exact (mid_way hJ h1 hr.2.1 hr.2.2 h).2
    rcases key with h | h
    · refine Or.inl (Or.inl (subset_closure ?_))
      rw [← hs, shift_near] at h
      exact N11_4Rdn.near_mono (by linarith) h
    · exact Or.inr (show shiftH J _ ∈ _ by rw [hs]; exact h)
  · refine image_mono ?_
    rintro q (hq | ⟨h1, h2⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨t, ht, Or.inr (image_mono (fun _ h => h.1) hq)⟩)
    · obtain ⟨r, hr, h⟩ := mem_iUnion₂.1 h2
      rcases (way_case (hJ.models.edgeThrough J.h t ht) hr.2.1 h h1).2 with h3 | ⟨k, hk, h3⟩
      · exact Or.inl (Or.inl (Or.inl (subset_closure (N11_4Rdn.near_mono (by linarith) h3))))
      · exact Or.inr (mem_iUnion₂.2 ⟨t, ht, Or.inl (mem_iUnion₂.2 ⟨k, hk, subset_closure h3⟩)⟩)

end IGBlueprint.Lib.N11_4Tge
