import IGBlueprint.Lib.N6_4FinWords
import IGBlueprint.Lib.HarmBoundary
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N14_1LiftAgreement

/-!
# Node 6.4: fields near both ends

The corridor clause of node 4.1 in the finite coordinate: the field of a word read through an
embedding whose boundary values are those of `wa` is, on a window which stays away from the missing
interval, equivalent to the field of the common word `wh` (`corr_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin

/-- The corridor clause of node 4.1 at the variance `q`. -/
def CorrClause (q : ℝ) : Prop :=
  ∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
    w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m

variable {F : SphereMap} {a b j j' β k : ℝ} {l : Marks}

theorem mem_left {x : ℝ} (h : x < 0) : x ∈ Side.left.ray := show 0 < -1 * x by linarith
theorem mem_right {x : ℝ} (h : 0 < x) : x ∈ Side.right.ray := show 0 < 1 * x by linarith

/-! ### Heights -/

theorem not_mark_wa {x : ℝ} (hx : x ∉ (wa l β a b).marks) : x ≠ 0 ∧ ∀ p ∈ l, p.1 ≠ x :=
  ⟨fun h => hx (mem_marks.2 (Or.inl h)), fun p hp h => hx (mem_marks.2 (Or.inr (Or.inl ⟨p, hp, h⟩)))⟩

theorem heights_wb (I : Incl F a b) (hl : LeftList l) {x : ℝ} (hxi : x ∉ Icc a b)
    (hx : x ∉ (wa l β a b).marks) : rl F x ∉ (wb F l β).marks ∧
      (wb F l β).heights k (rl F x) = (wa l β a b).heights k x := by
  obtain ⟨hx0, hxl⟩ := not_mark_wa hx
  obtain ⟨j', hj'⟩ := I.gap
  have hj'0 := gap_pos I hj'
  have hlt : ∀ y ≤ 0, y < a := fun y hy => hy.trans_lt I.apos
  have hpos : 0 < x → 0 < rl F x := fun h0 => by
    rcases lt_or_gt_of_ne (show x ≠ a from fun h => hxi ⟨h.ge, h ▸ I.ab.le⟩) with h | h
    · rw [← rl_zero I]
      exact rl_mono I I.apos h h0
    · have hb : b < x := by
        by_contra hb
        exact hxi ⟨h.le, not_lt.1 hb⟩
      exact hj'0.trans (rl_gt I hj' hb)
  have hneg : x < 0 → rl F x < 0 := fun h0 => by
    rw [← rl_zero I]
    exact rl_mono I (hlt x h0.le) I.apos h0
  have hm : rl F x ∉ (wb F l β).marks := by
    intro h
    rcases mem_marks.1 h with h | ⟨p, hp, h⟩ | ⟨p, hp, h⟩
    · rcases lt_or_gt_of_ne hx0 with h0 | h0
      · exact (hneg h0).ne h
      · exact (hpos h0).ne' h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      simp only at h
      rcases lt_or_gt_of_ne hx0 with h0 | h0
      · exact hxl q hq ((rl_mono I).injOn (hlt _ (hl.2 q hq)) (hlt x h0.le) h)
      · have := rl_nonpos I (hl.2 q hq)
        linarith [hpos h0]
    · rw [List.mem_singleton.1 hp] at h
      simp only at h
      rcases lt_or_gt_of_ne hx0 with h0 | h0
      · exact (hneg h0).ne h.symm
      · exact (hpos h0).ne h
  refine ⟨hm, ?_⟩
  rcases lt_or_gt_of_ne hx0 with h0 | h0
  · rw [heights_ray (ordered_wb I hl) k (s := .left) (mem_left (by linarith [hneg h0])) hm,
      heights_ray (ordered_wa hl I.apos I.ab) k (s := .left) (mem_left (by linarith)) hx,
      wb_left (β := β) (b := b) I hl h0.le]
  · rw [heights_ray (ordered_wb I hl) k (s := .right) (mem_right (by linarith [hpos h0])) hm,
      heights_ray (ordered_wa hl I.apos I.ab) k (s := .right) (mem_right (by linarith)) hx,
      wa_right _ (abs_nonneg _) I.apos I.ab, show wb F l β = Word.mk _ [((0 : ℝ), β)] from rfl,
      one_right _ _ (abs_nonneg _), ite_eq_right]
    rw [abs_of_pos h0]
    exact fun h => hxi ⟨h.1, h.2.le⟩

theorem heights_hi (ha : 0 < a) (hab : a < b) (hj : 0 < j) (haj : a < j) (hl : LeftList l) {x : ℝ}
    (hxi : x < a) (hx : x ∉ (wa l β a b).marks) : hi j x ∉ (wh k l β j).marks ∧
      (wh k l β j).heights k (hi j x) = (wa l β a b).heights k x := by
  obtain ⟨hx0, hxl⟩ := not_mark_wa hx
  have hlt : ∀ y ≤ 0, y < j := fun y hy => hy.trans_lt hj
  have hpos : 0 < x → 0 < hi j x := fun h0 => by
    rw [← hi_zero hj]
    exact hi_mono hj hj (hxi.trans haj) h0
  have hneg : x < 0 → hi j x < 0 := fun h0 => by
    rw [← hi_zero hj]
    exact hi_mono hj (hlt x h0.le) hj h0
  have hm : hi j x ∉ (wh k l β j).marks := by
    intro h
    rcases mem_marks.1 h with h | ⟨p, hp, h⟩ | ⟨p, hp, h⟩
    · rcases lt_or_gt_of_ne hx0 with h0 | h0
      · exact (hneg h0).ne h
      · exact (hpos h0).ne' h
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact hxl q hq ((hi_mono hj).injOn (hlt _ (hl.2 q hq)) (hxi.trans haj) h)
      · rw [List.mem_singleton.1 hp] at h
        exact (hi_gt hj (hxi.trans haj)).ne h
    · rw [List.mem_singleton.1 hp] at h
      simp only at h
      rcases lt_or_gt_of_ne hx0 with h0 | h0
      · exact (hneg h0).ne h.symm
      · exact (hpos h0).ne h
  refine ⟨hm, ?_⟩
  rcases lt_or_gt_of_ne hx0 with h0 | h0
  · rw [heights_ray (ordered_wh hj hl) k (s := .left) (mem_left (by linarith [hneg h0])) hm,
      heights_ray (ordered_wa hl ha hab) k (s := .left) (mem_left (by linarith)) hx,
      wh_left (β := β) (a := a) (b := b) hj hl h0.le]
  · rw [heights_ray (ordered_wh hj hl) k (s := .right) (mem_right (by linarith [hpos h0])) hm,
      heights_ray (ordered_wa hl ha hab) k (s := .right) (mem_right (by linarith)) hx,
      wa_right _ (abs_nonneg _) ha hab, show wh k l β j = Word.mk _ [((0 : ℝ), β)] from rfl,
      one_right _ _ (abs_nonneg _), ite_eq_right]
    rw [abs_of_pos h0]
    exact fun h => absurd h.1 (not_le.2 hxi)

theorem heights_lo (hk : 0 < k) (ha : 0 < a) (hab : a < b) (hj : 0 < j) (hjb : j < b)
    (hl : LeftList l) {x : ℝ} (hxi : b < x) (hx : x ∉ (wa l β a b).marks) :
    lo j x ∉ (wh k l β j).marks ∧
      (wh k l β j).heights k (lo j x) = (wa l β a b).heights k x + 2 * π * chi k := by
  have h0 : 0 < x := (ha.trans hab).trans hxi
  have ht : lo j x < -j := lo_lt hj (hjb.trans hxi)
  have hm : lo j x ∉ (wh k l β j).marks := by
    intro h
    rcases mem_marks.1 h with h | ⟨p, hp, h⟩ | ⟨p, hp, h⟩
    · linarith
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have := hi_gt hj ((hl.2 q hq).trans_lt hj)
        simp only at h
        linarith
      · rw [List.mem_singleton.1 hp] at h
        simp only at h
        linarith
    · rw [List.mem_singleton.1 hp] at h
      simp only at h
      linarith
  refine ⟨hm, ?_⟩
  have hlam : 0 < lam k := N4_3.lam_pos hk
  rw [heights_ray (ordered_wh hj hl) k (s := .left) (mem_left (by linarith)) hm,
    heights_ray (ordered_wa hl ha hab) k (s := .right) (mem_right (by linarith)) hx,
    wa_right _ (abs_nonneg _) ha hab, ite_eq_right, wh_far hj hl ht]
  · unfold whRho
    simp only [Side.sign]
    field_simp
    ring
  · rw [abs_of_pos h0]
    exact fun h => absurd h.2 (not_lt.2 hxi.le)

/-! ### The comparison -/

/-- A window which meets the real line only off the missing interval, near both ends. -/
structure Obs (W : Window) (j a b : ℝ) : Prop where
  region : IsRegion (points W)
  sub : points W ⊆ H
  cpt : IsCompact (closure (points W))
  off : ∀ t : ℝ, (t : ℂ) ∈ closure (points W) → t ∈ Ioo (lo j b) (hi j a)
  zero : (0 : ℝ) ∈ interior {t : ℝ | (t : ℂ) ∈ closure (points W)}
  mid : -j ∈ interior {t : ℝ | (t : ℂ) ∈ closure (points W)}

/-- The point of the original line with the finite coordinate `t`. -/
def back (j t : ℝ) : ℝ := j - j ^ 2 / (t - -j)

/-- An embedding with the boundary data of `wa`, in the finite coordinate. -/
structure Emb (f : ℂ → ℂ) (A : ℂ → ℝ) (g : ℝ → ℝ) (j a b : ℝ) : Prop where
  diff : DifferentiableOn ℂ f H
  inj : InjOn f H
  maps : MapsTo f H H
  lift : Lift H f A
  value : ∀ t ∈ Ioo (lo j b) (hi j a), t ≠ -j →
    Tendsto f (𝓝[H] (t : ℂ)) (𝓝 ((g (back j t) : ℝ) : ℂ))
  near : ∀ t ∈ Ioo (lo j b) (hi j a), -j < t → Tendsto A (𝓝[H] (t : ℂ)) (𝓝 0)
  far : ∀ t ∈ Ioo (lo j b) (hi j a), t < -j → Tendsto A (𝓝[H] (t : ℂ)) (𝓝 (-(2 * π)))
  bdd : ∀ t ∈ Ioo (lo j b) (hi j a), ∃ δ > 0, ∃ M, ∀ z ∈ ball (t : ℂ) δ ∩ H, |A z| ≤ M
  leave : ∀ t ∈ Ioo (lo j b) (hi j a), ∀ K ⊆ H, IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K

theorem isRegion_H : IsRegion (H : Set ℂ) :=
  ⟨QuantumZipper.isOpen_H, (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩⟩

theorem greenian_hWin : Greenian hWin :=
  ⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩, N4_1.hWin_adm'⟩

theorem ball_real {t s δ : ℝ} (h : s ∈ Ioo (t - δ) (t + δ)) : (s : ℂ) ∈ ball (t : ℂ) δ := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- **The corridor comparison.** -/
theorem corr_of (h41 : CorrClause k) (hk : 0 < k) (ha : 0 < a) (hab : a < b) (hj : j ∈ Ioo a b)
    (hl : LeftList l) {W : Window} (hW : Obs W j a b) {w : Word}
    {f : ℂ → ℂ} {A : ℂ → ℝ} {g : ℝ → ℝ} (hf : Emb f A g j a b)
    (hg : ∀ x : ℝ, x ∉ Icc a b → x ∉ (wa l β a b).marks →
      g x ∉ w.marks ∧ w.heights k (g x) = (wa l β a b).heights k x) :
    Equivalent ((w.field k).map (coordField W f A (chi k)))
      (((wh k l β j).field k).map (restrictField W)) := by
  have hj0 : 0 < j := ha.trans hj.1
  let C : Corridor := ⟨hWin, W, 0, -j, f, A⟩
  have hopen : ∀ t ∈ Ioo (lo j b) (hi j a), ∃ r > 0, Ioo (t - r) (t + r) ⊆ Ioo (lo j b) (hi j a) := by
    intro t ht
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht
    exact ⟨r, hr, by rwa [Real.ball_eq_Ioo] at hb⟩
  have hfits : C.fits hWin := by
    refine ⟨greenian_hWin, isRegion_H, Subset.rfl, hW.region, hW.cpt, inter_subset_right, hW.sub,
      ?_, hW.zero, hW.mid, hf.diff, hf.inj, hf.maps, hf.lift, fun x hx => ?_⟩
    · show (0 : ℝ) ≠ -j
      linarith
    · obtain ⟨r, hr, hb⟩ := hopen x (hW.off x hx)
      exact ⟨r, hr, inter_subset_right, fun t ht K hK hKc => hf.leave t (hb ht) K hK hKc⟩
  have hmw := N4_1.mean_spec' k w
  have hmh := N4_1.mean_spec' k (wh k l β j)
  obtain ⟨M₁, hM₁⟩ := hmw.2.1
  obtain ⟨M₂, hM₂⟩ := hmh.2.1
  have hharm : InnerProductSpace.HarmonicOnNhd
      (fun z => w.mean k (f z) - chi k * A z - (wh k l β j).mean k z) QuantumZipper.H := by
    intro z hz
    have h1 := N4_1.harmonicAt_comp (hmw.1 (f z) (hf.maps hz))
      (hf.diff.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
    have h2 := (InteractingSLE.Impl.harmonicOnNhd_const_mul (chi k)
      (N4_1.harmonicOnNhd_lift QuantumZipper.isOpen_H hf.diff hf.lift)) z hz
    exact (h1.sub h2).sub (hmh.1 z hz)
  -- the exceptional set
  set S : Set ℝ := {t | t = -j ∨ back j t ∈ (wa l β a b).marks} with hS
  have hSf : S.Finite := by
    have h1 : ((fun t => back j t) ⁻¹' (wa l β a b).marks ∩ {t | t ≠ -j}).Finite := by
      refine Set.Finite.of_finite_image (f := back j)
        ((N5_2Fin.finite_marks (wa l β a b)).subset ?_) ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.1
      · intro t ht u hu h
        have h2 := (dn_real (j := j) (x := t) ht.2).trans
          ((congrArg realPt h).trans (dn_real (j := j) (x := u) hu.2).symm)
        exact realPt_inj (mb_inj (pow_ne_zero 2 hj0.ne') h2)
    refine (h1.union (finite_singleton (-j))).subset ?_
    rintro t (h | h)
    · exact Or.inr h
    · by_cases h' : t = -j
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩
  have hlim : ∀ t ∈ Ioo (lo j b) (hi j a), t ∉ S → Tendsto
      (fun z => w.mean k (f z) - chi k * A z - (wh k l β j).mean k z) (𝓝[QuantumZipper.H] (t : ℂ))
        (𝓝 0) := by
    intro t ht htS
    have htj : t ≠ -j := fun h => htS (Or.inl h)
    have hxm : back j t ∉ (wa l β a b).marks := fun h => htS (Or.inr h)
    have hfH : Tendsto f (𝓝[H] (t : ℂ)) (𝓝[QuantumZipper.H] ((g (back j t) : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hf.value t ht htj, by
        filter_upwards [self_mem_nhdsWithin] with z hz using hf.maps hz⟩
    have key : ∀ α : ℝ, back j t ∉ Icc a b → Tendsto A (𝓝[H] (t : ℂ)) (𝓝 α) →
        t ∉ (wh k l β j).marks → (wh k l β j).heights k t = (wa l β a b).heights k (back j t) -
          chi k * α → Tendsto (fun z => w.mean k (f z) - chi k * A z - (wh k l β j).mean k z)
            (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
      intro α hxi hα hm he
      obtain ⟨h1, h2⟩ := hg _ hxi hxm
      have h3 := ((hmw.2.2 _ h1).comp hfH).sub (hα.const_mul (chi k)) |>.sub (hmh.2.2 t hm)
      rw [h2, he, sub_self] at h3
      exact h3
    rcases lt_or_gt_of_ne htj with h | h
    · obtain ⟨h1, h2⟩ := dn_real_lt hj0 hj.2 h ht.1
      have h2' : b < back j t := h2
      have e : t = lo j (back j t) := by
        have h3 := (up_real_gt hj0 hj.2 h2').1
        rw [show realPt (back j t) = dn j (realPt t) from h1.symm, up_dn hj0.ne'] at h3
        exact realPt_inj h3
      obtain ⟨h4, h5⟩ := heights_lo (k := k) hk ha hab hj0 hj.2 hl h2' hxm
      rw [← e] at h4 h5
      exact key _ (fun h => absurd h.2 (not_le.2 h2')) (hf.far t ht h) h4 (by rw [h5]; ring)
    · obtain ⟨h1, h2⟩ := dn_real_gt hj0 hj.1 h ht.2
      have h2' : back j t < a := h2
      have e : t = hi j (back j t) := by
        have h3 := (up_real_lt hj0 hj.1 h2').1
        rw [show realPt (back j t) = dn j (realPt t) from h1.symm, up_dn hj0.ne'] at h3
        exact realPt_inj h3
      obtain ⟨h4, h5⟩ := heights_hi (k := k) ha hab hj0 hj.1 hl h2' hxm
      rw [← e] at h4 h5
      exact key _ (fun h => absurd h.1 (not_le.2 h2')) (hf.near t ht h) h4 (by rw [h5]; ring)
  have hmatch : C.matched k (wh k l β j) (w.mean k) := by
    intro x hx
    obtain ⟨r, hr, hb⟩ := hopen x (hW.off x hx)
    refine ⟨r, hr, HarmRemovable.tendsto_zero_of_finite hSf (hharm.mono inter_subset_right) ?_
      fun s hs hsS => hlim s (hb hs) hsS⟩
    intro t _ ht
    obtain ⟨δ, hδ, M, hM⟩ := hf.bdd t (hb ht)
    refine ⟨δ, hδ, M₁ + |chi k| * M + M₂, fun z hz => ?_⟩
    have h1 := hM₁ (f z) (hf.maps hz.2)
    have h2 := hM₂ z hz.2
    have h3 := hM z hz
    calc |w.mean k (f z) - chi k * A z - (wh k l β j).mean k z|
        ≤ |w.mean k (f z)| + |chi k * A z| + |(wh k l β j).mean k z| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ M₁ + |chi k| * M + M₂ := by
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (chi k))
          linarith
  exact h41 C hWin (wh k l β j) (w.mean k) hfits (ordered_wh hj0 hl) hmw.1 hmatch

end IGBlueprint.Lib.N6_4Fin
