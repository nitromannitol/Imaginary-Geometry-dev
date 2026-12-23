import IGBlueprint.Lib.N72_7FinAboLin

/-!
# Node 72.7, `AbkOld`: the band lies above the line through the pocket

`Pl`: a wall `B` from a real point `b` to `0`: first an arc from `b` to the end of the lifted path off all copies of the path, then the left wall of the band. `Pl.band`: the band is not
below the line of `B`. `Pl.copies`: no copy of the lifted path is below this line. (As `Ccb.band_up`, where the lifted path ends at a real point.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Abo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_3Fin (Good old)
open IGBlueprint.Lib.N72_3Fin.Lap
open IGBlueprint.Lib.N47_2Fin (run_mem disk_closed)
open IGBlueprint.Lib.N57_2Fin (rim_of band_closed disk_rim)
open IGBlueprint.Lib.N72_7Fin.Ccb (Lw lwl)

/-- The wall through the pocket. -/
structure Pl (p : ConeProfile) (r : Radial) (W : BankPair) (b : ℝ) (B : ℝ → ℂ) : Prop where
  good : Good p r
  enc : W.encloses (old p r)
  up : 0 < (gm p r 1).im
  wall : Lw B b
  lt : b < 2 * π
  hi : ∀ s ∈ Icc (1 / 2 : ℝ) 1, B s = wal W .left (2 * s - 1)
  lo : ∀ s ∈ Ico (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, B s ≠ gm p r t + 2 * π * n

variable {p : ConeProfile} {r : Radial} {W : BankPair} {b : ℝ} {B : ℝ → ℂ} (h : Pl p r W b B)
include h

/-- The first part is off the band. -/
theorem Pl.out {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (1 / 2)) {x : Sph} (hx : x ∈ W.closed) : cu x ≠ B s := fun e => by
  obtain ⟨q, L⟩ := gm_loop h.good
  have h1 := cl_mem h.good h.enc L hx
  rw [e] at h1
  apply h1
  set S₀ : Set ℂ := {z | z.im < 0} with hS₀
  have c0 : IsPreconnected S₀ := (convex_halfSpace_im_lt 0).isPreconnected
  have hB0 := h.wall.zero
  have c1 : IsPreconnected (insert (b : ℂ) S₀) := c0.subset_closure (subset_insert _ _) (insert_subset (by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨⟨b, -(ε / 2)⟩, show -(ε / 2) < 0 by linarith, ?_⟩
    rw [dist_eq_norm, show (b : ℂ) - ⟨b, -(ε / 2)⟩ = ((ε / 2 : ℝ) : ℂ) * Complex.I from Complex.ext (by simp) (by simp), norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith) subset_closure)
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith [hs.2])
  have c2 : IsPreconnected (B '' Icc 0 s) := isPreconnected_Icc.image _ (h.wall.cont.mono hsub)
  have c3 := c1.union (b : ℂ) (mem_insert _ _) (show (b : ℂ) ∈ B '' Icc 0 s from ⟨0, ⟨le_rfl, hs.1⟩, hB0⟩) c2
  refine c3.subset_connectedComponentIn (Or.inl (Or.inr (show (-Complex.I).im < 0 by simp))) ?_ (Or.inr ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩)
  have k : ∀ s' ∈ Icc 0 s, B s' ∉ gm p r '' Icc 0 1 := by
    rintro s' hs' ⟨t, ht, e2⟩
    exact h.lo s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩ t ht 0 (by rw [← e2]; simp)
  rintro z ((rfl | hz) | ⟨s', hs', rfl⟩) h2
  · rw [← hB0] at h2; exact k 0 ⟨le_rfl, hs.1⟩ h2
  · obtain ⟨t, -, rfl⟩ := h2
    exact absurd (L.im t) (not_le.2 hz)
  · exact k s' hs' h2

theorem Pl.left_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : wal W .left t ∈ range (lwl B b) := by
  have hm : (1 + t) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := h.hi _ hm
  rw [show 2 * ((1 + t) / 2) - 1 = t by ring] at this
  rw [← this]; exact h.wall.wall_mem ⟨by linarith [hm.1], hm.2⟩

theorem Pl.line_off {z : ℂ} (hz : z ∈ range (lwl B b)) : z ∉ downSet (lwl B b) := fun hu => by
  obtain ⟨-, -, -, e1, -⟩ := h.wall.line.sides
  have h1 : z ∈ (range (lwl B b))ᶜ := by rw [← e1]; exact Or.inr hu
  exact h1 hz

/-- **The band is not below the line.** -/
theorem Pl.band {x : Sph} (hx : x ∈ W.closed) : cu x ∉ downSet (lwl B b) := by
  have hg := h.good
  have hW := h.enc
  have hA := h.wall
  obtain ⟨q, L⟩ := gm_loop hg
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ W.closed, ‖cu x‖ < M := by
    have h1 : IsCompact (cu '' W.closed) := (band_closed W).isCompact.image_of_continuousOn fun x hx => (cu_cont (cl_ne hg hW L hx)).continuousWithinAt
    obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
    exact ⟨M + 1, fun x hx => (hM _ ⟨x, hx, rfl⟩).trans_lt (lt_add_one M)⟩
  have hd : ∀ C ∈ W.disks, ∀ y ∈ C.U, cu y ∈ upSet (lwl B b) := fun C hC y hy => by
    obtain ⟨f, hf⟩ := hC.2.2.2
    have hU := hW.2.2.2 C hC
    obtain ⟨β, b1, b2, b3⟩ := bank_par hW.1 hC hf .left
    have hcl : ∀ w ∈ QuantumZipper.H, f (pt w) ∈ W.closed := fun w hw => disk_closed hC (subset_closure (cha_mem hf.1 hU hw))
    have b2' : ∀ x > 0, (1 + β x) / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun x hx => ⟨by linarith [(b2 x hx).1], by linarith [(b2 x hx).2]⟩
    have h1 := hA.left_up (β := fun x => (1 + β x) / 2) (cha_diff hf.1 hU) (cha_inj hf.1 hU) (M := M) (fun w hw => hM _ (hcl w hw))
      (fun w hw hr => by
        obtain ⟨t, ht, e1⟩ := hA.mem_wall (fl_im L.im_ge (cl_mem hg hW L (hcl w hw))) hr
        rcases lt_or_ge t (1 / 2) with h3 | h3
        · exact h.out ⟨ht.1, h3⟩ (hcl w hw) e1
        · have ht' : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
          rw [h.hi t ⟨h3, ht.2⟩] at e1
          have h2 := cu_inj (cl_ne hg hW L (hcl w hw)) (cl_ne hg hW L (wal_mem (s := .left) _ ht')) e1
          exact disjoint_left.1 (disk_rim hW.1 hC) (cha_mem hf.1 hU hw) (h2 ▸ rim_of (run_mem _ ht')))
      (fun x hx y hy hxy => by have := b1 hx hy hxy; show (1 + β x) / 2 < (1 + β y) / 2; linarith) (fun x hx => ⟨by linarith [(b2' x hx).1], (b2' x hx).2⟩) fun y hy => by
        have e3 : f (realPt (-y)) = (W .left).run (β y) := by rw [← b3 y hy]; congr 2; show -y = (-1) * y; ring
        have h4 := cha_tend hf.1 (-y) (by rw [e3]; exact cl_ne hg hW L (wal_mem _ (b2 y hy)))
        rw [e3] at h4
        rw [h.hi _ (b2' y hy), show 2 * ((1 + β y) / 2) - 1 = β y by ring]; exact h4
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hf.1.1.1.1.2.2.1.surjOn hy
    exact h1 hw
  have hcU : ∀ C ∈ W.disks, ∀ y ∈ closure C.U, cu y ∉ downSet (lwl B b) := fun C hC y hy => by
    refine hA.not_down ((((cu_cont (cl_ne hg hW L (disk_closed hC hy))).continuousWithinAt (s := C.U)).mem_closure_image hy |> closure_mono ?_))
    rintro _ ⟨z, hz, rfl⟩; exact hd C hC z hz
  have hl : ∀ y ∈ (W .left).trace, cu y ∉ downSet (lwl B b) := by
    rintro _ ⟨t, ht, rfl⟩
    exact h.line_off (h.left_mem ht)
  rcases hx with hx | hx
  · obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hx
    exact hcU C hC x (subset_closure h1)
  · rcases hx with hx | hx
    · exact hl x hx
    · by_cases h2 : x ∈ W.contacts
      · exact hl x h2.1
      · obtain ⟨C, ⟨hC, h3⟩, -⟩ := hW.1.2.2.2.1 .right _ ⟨hx, h2⟩
        obtain ⟨f, hf⟩ := hC.2.2.2
        rw [← hf.2 .right] at h3
        obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := h3
        refine hcU C hC _ ?_
        have h4 := (hf.1.1.1.2 _ (N9_8.realPt_mem_closure_half y)).mono subset_closure |>.mem_closure_image (N9_8.realPt_mem_closure_half y)
        rwa [hf.1.1.1.1.2.2.1.image_eq] at h4

/-- **Below the line is no copy of the lifted path** but the first one; this one meets the line only at the end of the path. -/
theorem Pl.copies {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℤ) : (gm p r t + 2 * π * n ∈ downSet (lwl B b) → n = 1) ∧
    (n = 1 → gm p r t + 2 * π * n ∈ range (lwl B b) → gm p r t + 2 * π * n = gm p r 1) := by
  have hg := h.good
  have hW := h.enc
  have hA := h.wall
  have hpi := Real.pi_pos
  have hb := h.wall.pos
  have hbt := h.lt
  obtain ⟨q, L⟩ := gm_loop hg
  obtain ⟨o1, o2, d, e, -⟩ := hA.line.sides
  have zero : ∀ t ∈ Icc (0 : ℝ) 1, gm p r t ∉ downSet (lwl B b) := fun t ht => by
    have := h.band (tr_cl hg hW L ht); rwa [cu_dn] at this
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, gm p r t ∈ fl (gm p r '' Icc 0 1) := fun t ht => sub_fl ⟨t, ht, rfl⟩
  -- where a copy meets the line
  have meet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, n ≠ 0 → gm p r t + 2 * π * n ∈ range (lwl B b) → (n = 1 ∧ gm p r t + 2 * π * n = gm p r 1) ∨ (n = -1 ∧ t = 1) :=
      fun t ht n hn hr => by
    have him : 0 ≤ (gm p r t + 2 * π * n).im := by have := L.im t; simpa using this
    obtain ⟨s, hs, e1⟩ := hA.mem_wall him hr
    rcases lt_or_ge s (1 / 2) with h3 | h3
    · exact absurd e1.symm (h.lo s ⟨hs.1, h3⟩ t ht n)
    · obtain ⟨t', ht', e2⟩ := wal_gm hg hW L .left (u := 2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      rw [h.hi s ⟨h3, hs.2⟩, e2] at e1
      rcases lt_or_gt_of_ne hn with h4 | h4
      · right
        obtain ⟨k1, k2⟩ := L.twice (n := -n) (by omega) (hmem t' ht') (by
          rw [← e1]; push_cast; rw [show gm p r t + 2 * π * n + 2 * π * -(n : ℂ) = gm p r t by ring]; exact hmem t ht)
        have hn1 : n = -1 := by omega
        refine ⟨hn1, ?_⟩
        by_contra h5
        refine L.new ⟨ht.1, ht.2.lt_of_ne h5⟩ ?_
        rw [L.fin, ← k2, ← e1, hn1]; push_cast; ring
      · left
        obtain ⟨k1, k2⟩ := L.twice (n := n) (by omega) (hmem t ht) (by rw [e1]; exact hmem t' ht')
        exact ⟨k1, by rw [k2, k1, L.fin]; push_cast; ring⟩
  refine ⟨fun hdn => ?_, fun hn hr => ?_⟩
  · by_contra hn1
    have hn0 : n ≠ 0 := fun h0 => zero t ht (by rw [h0] at hdn; simpa using hdn)
    -- the copy without its end is off the line, and starts above
    have key : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Icc 0 1 → (0 : ℝ) ∈ J → (∀ s ∈ J, ¬(n = -1 ∧ s = 1)) → ∀ s ∈ J, gm p r s + 2 * π * n ∈ upSet (lwl B b) := fun J c1 c2 c3 c4 => by
      have off : ∀ s ∈ J, gm p r s + 2 * π * n ∉ range (lwl B b) := fun s hs hr => by
        rcases meet s (c2 hs) n hn0 hr with h5 | h5
        · exact hn1 h5.1
        · exact c4 s hs h5
      have h6 : gm p r 0 + 2 * π * n ∈ upSet (lwl B b) := by
        have h7 := off 0 c3
        have e3 : gm p r 0 + 2 * π * n = ((2 * π * n : ℝ) : ℂ) := by rw [L.zero]; push_cast; ring
        rw [e3] at h7 ⊢
        refine real_up hA ?_ h7
        rcases lt_or_gt_of_ne hn0 with h8 | h8
        · left; have : (n : ℝ) < 0 := by exact_mod_cast h8
          nlinarith
        · right; have : (1 : ℝ) ≤ n := by exact_mod_cast h8
          nlinarith
      have c5 : IsPreconnected ((fun s => gm p r s + 2 * π * n) '' J) := c1.image _ (L.cont.add continuous_const).continuousOn
      have c6 := c5.subset_left_of_subset_union o1 o2 d (by rw [e]; rintro _ ⟨s, hs, rfl⟩; exact off s hs) ⟨_, mem_image_of_mem _ c3, h6⟩
      exact fun s hs => c6 ⟨s, hs, rfl⟩
    have hdu : gm p r t + 2 * π * n ∉ upSet (lwl B b) := hA.not_up (subset_closure hdn)
    by_cases h5 : n = -1 ∧ t = 1
    · refine zero q ⟨L.mem.1, L.mem.2.le⟩ ?_
      rw [h5.1, h5.2, L.fin] at hdn
      convert hdn using 1; push_cast; ring
    · by_cases h6 : n = -1
      · exact hdu (key (Ico 0 1) isPreconnected_Ico Ico_subset_Icc_self ⟨le_rfl, zero_lt_one⟩ (fun s hs h7 => hs.2.ne h7.2) t ⟨ht.1, ht.2.lt_of_ne fun h7 => h5 ⟨h6, h7⟩⟩)
      · exact hdu (key (Icc 0 1) isPreconnected_Icc subset_rfl ⟨le_rfl, zero_le_one⟩ (fun s hs h7 => h6 h7.1) t ht)
  · rcases meet t ht n (by omega) hr with h5 | h5
    · exact h5.2
    · omega

/-- After the last visit of the point one turn before the end no copy of the path is below the line. -/
theorem Pl.late {t₀ : ℝ} (h0 : 0 ≤ t₀) (hn : ∀ t ∈ Ico t₀ 1, gm p r t + 2 * π ≠ gm p r 1) {t : ℝ} (ht : t ∈ Icc t₀ 1) (n : ℤ) :
    gm p r t + 2 * π * n ∉ downSet (lwl B b) := fun hdn => by
  have hA := h.wall
  have hI : ∀ s ∈ Icc t₀ 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1, hs.2⟩
  have h1 := (h.copies (hI t ht) n).1 hdn
  subst h1
  obtain ⟨q, L⟩ := gm_loop h.good
  obtain ⟨o1, o2, d, e, -⟩ := hA.line.sides
  have h11 : (1 : ℝ) ∈ Icc t₀ 1 := ⟨ht.1.trans ht.2, le_rfl⟩
  have hpi := Real.pi_pos
  have off : ∀ s ∈ Icc t₀ 1, gm p r s + 2 * π * (1 : ℤ) ∉ range (lwl B b) := fun s hs hr => by
    have h2 := (h.copies (hI s hs) 1).2 rfl hr
    rw [Int.cast_one, mul_one] at h2
    rcases hs.2.eq_or_lt with h3 | h3
    · rw [h3] at h2
      have : (2 * π : ℂ) = 0 := by linear_combination h2
      have h4 : ((2 * π : ℝ) : ℂ) = 0 := by push_cast; exact this
      have := Complex.ofReal_eq_zero.1 h4
      linarith
    · exact hn s ⟨hs.1, h3⟩ h2
  have c5 : IsPreconnected ((fun s => gm p r s + 2 * π * (1 : ℤ)) '' Icc t₀ 1) := isPreconnected_Icc.image _ (L.cont.add continuous_const).continuousOn
  have c6 := c5.subset_right_of_subset_union o1 o2 d (by rw [e]; rintro _ ⟨s, hs, rfl⟩; exact off s hs) ⟨_, mem_image_of_mem _ ht, hdn⟩
  have h2 : gm p r 1 + 2 * π * (1 : ℤ) ∈ downSet (lwl B b) := c6 (mem_image_of_mem _ h11)
  have h3 := (h.copies (t := q) ⟨L.mem.1, L.mem.2.le⟩ 2).1 (by rw [L.fin] at h2; convert h2 using 1; push_cast; ring)
  omega

end IGBlueprint.Lib.N72_7Fin.Abo
