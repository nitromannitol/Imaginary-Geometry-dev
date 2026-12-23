import IGBlueprint.Lib.N72_3FinLapBnd

/-!
# Node 72.7, `CcpBank`: the band lies above the line of its left wall

`lwl A c`: the left wall `A`, from the real point `c > 0` to `0`, run backwards and continued on both sides by slanted rays below the real line. `band_up`: if the lifted path ends
at a real point `c > 0`, its band does not meet the lower side of this line. (As `N72_3FinLapGam`, `band_low` for the right wall; here `orient_down` gives the contradiction.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_3Fin (Good old orient_down)
open IGBlueprint.Lib.N72_3Fin.Lap
open IGBlueprint.Lib.N47_2Fin (run_mem trace_closed pre_of_ordered disk_closed)
open IGBlueprint.Lib.N57_2Fin (rim_of band_closed disk_rim)

/-- A wall from the real point `c > 0` to `0` in the closed upper half-plane. -/
structure Lw (A : ℝ → ℂ) (c : ℝ) : Prop where
  cont : ContinuousOn A (Icc 0 1)
  inj : InjOn A (Icc 0 1)
  pos : 0 < c
  zero : A 0 = c
  one : A 1 = 0
  im : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (A t).im

/-- The line of the wall, from the left to the right. -/
def lwl (A : ℝ → ℂ) (c : ℝ) (s : ℝ) : ℂ :=
  if s ≤ 0 then ⟨s, max (-1) s⟩ else if s ≤ 1 then A (1 - s) else ⟨c + (s - 1), max (-1) (1 - s)⟩

variable {A : ℝ → ℂ} {c : ℝ}

theorem lwl_lo {s : ℝ} (h : s ≤ 0) : lwl A c s = ⟨s, max (-1) s⟩ := ite_eq_left h

namespace Lw

variable (W : Lw A c)
include W

theorem lwl_mid {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : lwl A c s = A (1 - s) := by
  rcases h.1.eq_or_lt with e | e
  · subst e; rw [lwl_lo le_rfl, sub_zero, W.one]; apply Complex.ext <;> simp
  · unfold lwl; rw [ite_eq_right (not_le.2 e), ite_eq_left h.2]

theorem lwl_hi {s : ℝ} (h : 1 ≤ s) : lwl A c s = ⟨c + (s - 1), max (-1) (1 - s)⟩ := by
  rcases h.eq_or_lt with e | e
  · subst e; rw [W.lwl_mid ⟨zero_le_one, le_rfl⟩, sub_self, W.zero]; apply Complex.ext <;> simp
  · unfold lwl; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem cont_lwl : Continuous (lwl A c) := by
  have mk : ∀ {a b : ℝ → ℝ}, Continuous a → Continuous b → Continuous fun s => (⟨a s, b s⟩ : ℂ) := fun ha hb =>
    Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  have h1 : ContinuousOn (lwl A c) (Iic 0) := (mk continuous_id (continuous_const.max continuous_id)).continuousOn.congr fun s hs => lwl_lo hs
  have h2 : ContinuousOn (lwl A c) (Icc 0 1) :=
    (W.cont.comp (by fun_prop : ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 1)) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).congr fun s hs => W.lwl_mid hs
  have h3 : ContinuousOn (lwl A c) (Ici 1) :=
    (mk (continuous_const.add (continuous_id.sub continuous_const)) (continuous_const.max (continuous_const.sub continuous_id))).continuousOn.congr fun s hs => W.lwl_hi hs
  have h4 : ContinuousOn (lwl A c) (Iic 0 ∪ Icc 0 1 ∪ Ici 1) := (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  refine continuousOn_univ.1 (h4.mono fun s _ => ?_)
  rcases le_total s 0 with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total s 1 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'

theorem inj_lwl : Function.Injective (lwl A c) := by
  have lo : ∀ {s}, s < 0 → (lwl A c s).im < 0 ∧ (lwl A c s).re = s := fun {s} h => by
    rw [lwl_lo h.le]; exact ⟨max_lt (by norm_num) h, rfl⟩
  have hi : ∀ {s}, 1 < s → (lwl A c s).im < 0 ∧ (lwl A c s).re = c + (s - 1) := fun {s} h => by
    rw [W.lwl_hi h.le]; exact ⟨max_lt (by norm_num) (by linarith), rfl⟩
  have mi : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → 0 ≤ (lwl A c s).im := fun {s} h => by
    rw [W.lwl_mid h]; exact W.im _ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hc := W.pos
  intro s t e
  have cs : ∀ s : ℝ, s < 0 ∨ s ∈ Icc (0 : ℝ) 1 ∨ 1 < s := fun s => by
    rcases lt_or_ge s 0 with h | h
    · exact Or.inl h
    · rcases le_or_gt s 1 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr h')
  rcases cs s with h | h | h <;> rcases cs t with h' | h' | h'
  · rw [← (lo h).2, ← (lo h').2, e]
  · exact absurd (lo h).1 (not_lt.2 (e ▸ mi h'))
  · have := (lo h).2.symm.trans ((congrArg Complex.re e).trans (hi h').2); linarith
  · exact absurd (lo h').1 (not_lt.2 (e ▸ mi h))
  · rw [W.lwl_mid h, W.lwl_mid h'] at e
    have := W.inj ⟨by linarith [h.2], by linarith [h.1]⟩ ⟨by linarith [h'.2], by linarith [h'.1]⟩ e
    linarith
  · exact absurd (hi h').1 (not_lt.2 (e ▸ mi h))
  · have := (hi h).2.symm.trans ((congrArg Complex.re e).trans (lo h').2); linarith
  · exact absurd (hi h).1 (not_lt.2 (e ▸ mi h'))
  · have := (hi h).2.symm.trans ((congrArg Complex.re e).trans (hi h').2); linarith

theorem line : ProperLine (lwl A c) := by
  refine ⟨W.cont_lwl, W.inj_lwl, ?_, ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with s hs
    show s = (lwl A c s).re; rw [lwl_lo hs]
  · refine (tendsto_atTop_add_const_right atTop (c - 1) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    show s + (c - 1) = (lwl A c s).re; rw [W.lwl_hi hs]; show _ = c + (s - 1); ring

/-- A point of the line in the closed upper half-plane is on the wall. -/
theorem mem_wall {z : ℂ} (hz : 0 ≤ z.im) (h : z ∈ range (lwl A c)) : ∃ t ∈ Icc (0 : ℝ) 1, z = A t := by
  obtain ⟨s, rfl⟩ := h
  have h0 : 0 ≤ s := by
    by_contra! h; rw [lwl_lo h.le] at hz; exact absurd (max_lt (by norm_num) h) (not_lt.2 hz)
  have h1 : s ≤ 1 := by
    by_contra! h; rw [W.lwl_hi h.le] at hz
    exact absurd (max_lt (by norm_num) (by linarith) : max (-1) (1 - s) < 0) (not_lt.2 hz)
  exact ⟨1 - s, ⟨by linarith, by linarith⟩, W.lwl_mid ⟨h0, h1⟩⟩

theorem wall_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A t ∈ range (lwl A c) :=
  ⟨1 - t, by rw [W.lwl_mid ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]⟩

theorem not_up {z : ℂ} (h : z ∈ closure (downSet (lwl A c))) : z ∉ upSet (lwl A c) := fun h1 => by
  obtain ⟨o, -, d, -⟩ := W.line.sides
  obtain ⟨w, h2, h3⟩ := mem_closure_iff.1 h _ o h1
  exact disjoint_left.1 d h2 h3

theorem not_down {z : ℂ} (h : z ∈ closure (upSet (lwl A c))) : z ∉ downSet (lwl A c) := fun h1 => by
  obtain ⟨-, o, d, -⟩ := W.line.sides
  obtain ⟨w, h2, h3⟩ := mem_closure_iff.1 h _ o h1
  exact disjoint_left.1 d h3 h2

theorem up_or {z : ℂ} (h : z ∉ range (lwl A c)) : z ∈ upSet (lwl A c) ∨ z ∈ downSet (lwl A c) := by
  obtain ⟨-, -, -, e, -⟩ := W.line.sides
  have : z ∈ upSet (lwl A c) ∪ downSet (lwl A c) := by rw [e]; exact h
  exact this

/-- **The real points between `0` and `c` off the wall are below.** -/
theorem real_down {x : ℝ} (hx : x ∈ Ioo 0 c) (h : (x : ℂ) ∉ range (lwl A c)) : (x : ℂ) ∈ downSet (lwl A c) := by
  obtain ⟨o1, o2, d, e, -, -, -, ⟨Y, hY⟩⟩ := W.line.sides
  set S : Set ℂ := {z | z.im < -1} with hS
  set S' : Set ℂ := {z | z.re ∈ Ioo 0 c ∧ z.im < 0} with hS'
  have c1 : IsPreconnected S := (convex_halfSpace_im_lt (-1)).isPreconnected
  have c2 : IsPreconnected S' := (((convex_Ioo 0 c).is_linear_preimage Complex.reLm.isLinear).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hm1 : (⟨x, -2⟩ : ℂ) ∈ S := show (-2 : ℝ) < -1 by norm_num
  have hm2 : (⟨x, -2⟩ : ℂ) ∈ S' := ⟨hx, show (-2 : ℝ) < 0 by norm_num⟩
  have c3 := c1.union _ hm1 hm2 c2
  have hoff : S ∪ S' ⊆ upSet (lwl A c) ∪ downSet (lwl A c) := by
    rw [e]
    rintro _ hz ⟨s, rfl⟩
    rcases le_total s 0 with h0 | h0
    · rw [lwl_lo h0] at hz
      rcases hz with hz | hz
      · exact absurd (show max (-1) s < -1 from hz) (not_lt.2 (le_max_left _ _))
      · exact absurd (show 0 < s from hz.1.1) (not_lt.2 h0)
    · rcases le_total s 1 with h1 | h1
      · rw [W.lwl_mid ⟨h0, h1⟩] at hz
        have h2 := W.im (1 - s) ⟨by linarith, by linarith⟩
        rcases hz with hz | hz
        · have : (A (1 - s)).im < -1 := hz; linarith
        · have : (A (1 - s)).im < 0 := hz.2; linarith
      · rw [W.lwl_hi h1] at hz
        rcases hz with hz | hz
        · exact absurd (show max (-1) (1 - s) < -1 from hz) (not_lt.2 (le_max_left _ _))
        · have : c + (s - 1) < c := hz.1.2; linarith
  have h1 : S ∪ S' ⊆ downSet (lwl A c) := by
    refine c3.subset_right_of_subset_union o1 o2 d hoff ⟨((min Y (-2) : ℝ) : ℂ) * Complex.I, Or.inl ?_, hY _ (min_le_left _ _)⟩
    show (((min Y (-2) : ℝ) : ℂ) * Complex.I).im < -1
    simp
  refine (W.up_or h).resolve_left (W.not_up (closure_mono h1 ?_))
  have h2 : Tendsto (fun s : ℝ => (⟨x, -s⟩ : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h3 : Continuous fun s : ℝ => (⟨x, -s⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_neg)
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert h4 using 2
    apply Complex.ext <;> simp
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Or.inr ⟨hx, neg_neg_of_pos hs⟩

/-- **A disk with a piece of the wall on its left lies above the line.** -/
theorem left_up {Φ : ℂ → ℂ} {β : ℝ → ℝ} (hd : DifferentiableOn ℂ Φ QuantumZipper.H) (hi : InjOn Φ QuantumZipper.H) {M : ℝ}
    (hM : ∀ w ∈ QuantumZipper.H, ‖Φ w‖ < M) (hm : ∀ w ∈ QuantumZipper.H, Φ w ∉ range (lwl A c)) (hβ : StrictMonoOn β (Ioi 0)) (hβ1 : ∀ x > 0, β x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x > 0, Tendsto Φ (𝓝[QuantumZipper.H] ((-x : ℝ) : ℂ)) (𝓝 (A (β x)))) : MapsTo Φ QuantumZipper.H (upSet (lwl A c)) := by
  obtain ⟨o1, o2, d, e, -⟩ := W.line.sides
  have h1 : Φ '' QuantumZipper.H ⊆ upSet (lwl A c) ∪ downSet (lwl A c) := by rintro _ ⟨w, hw, rfl⟩; rw [e]; exact hm w hw
  rcases (Wl.H_pre.image _ hd.continuousOn).subset_or_subset o1 o2 d h1 with h | h
  · exact fun w hw => h ⟨w, hw, rfl⟩
  exfalso
  obtain ⟨M', hM'⟩ := (isCompact_Icc.image_of_continuousOn W.cont).isBounded.exists_norm_le
  have hbd : ∀ t, |(lwl A c t).im| < max M (max M' 1 + 1) := fun t => by
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    refine lt_of_le_of_lt ?_ (lt_add_one _)
    have hh : ∀ s : ℝ, s ≤ 0 → |max (-1) s| ≤ 1 := fun s hs => abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    rcases le_total t 0 with h0 | h0
    · rw [lwl_lo h0]; exact (hh t h0).trans (le_max_right _ _)
    · rcases le_total t 1 with h2 | h2
      · rw [W.lwl_mid ⟨h0, h2⟩]
        exact ((Complex.abs_im_le_norm _).trans (hM' _ ⟨_, ⟨by linarith, by linarith⟩, rfl⟩)).trans (le_max_left _ _)
      · rw [W.lwl_hi h2]; exact (hh _ (by linarith)).trans (le_max_right _ _)
  have h2 := orient_down W.line hbd hd hi (fun w hw => h ⟨w, hw, rfl⟩) (fun w hw => by
      have := (abs_le.1 (Complex.abs_im_le_norm (Φ w))).1
      have := (hM w hw).trans_le (le_max_left M (max M' 1 + 1))
      linarith) (L := -3) (R := 0) (q := fun x => 1 - β (-x)) fun x hx => by
    have h3 : 0 < -x := by linarith [hx.2]
    have h4 := hβ1 _ h3
    rw [W.lwl_mid ⟨by linarith [h4.2], by linarith [h4.1]⟩, sub_sub_cancel]
    have := hb _ h3
    rwa [neg_neg] at this
  have h3 := h2 (a := -2) ⟨by norm_num, by norm_num⟩ (b := -1) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h4 := hβ (a := 1) (by simp) (b := 2) (by simp) (by norm_num)
  simp only [neg_neg] at h3; linarith

end Lw

/-! ### The band -/

variable {p : ConeProfile} {r : Radial} {W : BankPair}

/-- The left wall in the coordinate of the cover. -/
theorem lw_of (h : Good p r) (hW : W.encloses (old p r)) {c : ℝ} (hc : 0 < c) (e : gm p r 1 = c) : Lw (wal W .left) c := by
  obtain ⟨q, L⟩ := gm_loop h
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (W .left).run t ≠ pt 0 := fun t ht => cl_ne h hW L (wal_mem t ht)
  refine ⟨fun t ht => ((cu_cont (hne t ht)).comp (N17_2Window.continuous_run (W .left)).continuousAt).continuousWithinAt,
    fun t ht t' ht' e => (hW.1.1 .left).1 ht ht' (cu_inj (hne t ht) (hne t' ht') e), hc, by rw [wal_zero h hW L, e], ?_,
    fun t ht => fl_im L.im_ge (cl_mem h hW L (wal_mem t ht))⟩
  unfold wal
  rw [show (W .left).run 1 = _ from (hW.1.1 .left).2.2, h.old_lift.start, cu_pole]

/-- **The band is not below the line of the left wall.** -/
theorem band_up (h : Good p r) (hW : W.encloses (old p r)) {c : ℝ} (hc : 0 < c) (e : gm p r 1 = c) {x : Sph} (hx : x ∈ W.closed) :
    cu x ∉ downSet (lwl (wal W .left) c) := by
  obtain ⟨q, L⟩ := gm_loop h
  have hA := lw_of h hW hc e
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ W.closed, ‖cu x‖ < M := by
    have h1 : IsCompact (cu '' W.closed) := (band_closed W).isCompact.image_of_continuousOn fun x hx => (cu_cont (cl_ne h hW L hx)).continuousWithinAt
    obtain ⟨M, hM⟩ := h1.isBounded.exists_norm_le
    exact ⟨M + 1, fun x hx => (hM _ ⟨x, hx, rfl⟩).trans_lt (lt_add_one M)⟩
  have hd : ∀ C ∈ W.disks, ∀ y ∈ C.U, cu y ∈ upSet (lwl (wal W .left) c) := fun C hC y hy => by
    obtain ⟨f, hf⟩ := hC.2.2.2
    have hU := hW.2.2.2 C hC
    obtain ⟨β, b1, b2, b3⟩ := bank_par hW.1 hC hf .left
    have hcl : ∀ w ∈ QuantumZipper.H, f (pt w) ∈ W.closed := fun w hw => disk_closed hC (subset_closure (cha_mem hf.1 hU hw))
    have h1 := hA.left_up (cha_diff hf.1 hU) (cha_inj hf.1 hU) (M := M) (fun w hw => hM _ (hcl w hw))
      (fun w hw hr => by
        obtain ⟨t, ht, e1⟩ := hA.mem_wall (fl_im L.im_ge (cl_mem h hW L (hcl w hw))) hr
        have h2 := cu_inj (cl_ne h hW L (hcl w hw)) (cl_ne h hW L (wal_mem (s := .left) t ht)) e1
        exact disjoint_left.1 (disk_rim hW.1 hC) (cha_mem hf.1 hU hw) (h2 ▸ rim_of (run_mem _ ht))) b1 b2 fun y hy => by
        have e3 : f (realPt (-y)) = (W .left).run (β y) := by rw [← b3 y hy]; congr 2; show -y = (-1) * y; ring
        have h4 := cha_tend hf.1 (-y) (by rw [e3]; exact cl_ne h hW L (wal_mem _ (b2 y hy)))
        rw [e3] at h4; exact h4
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hf.1.1.1.1.2.2.1.surjOn hy
    exact h1 hw
  have hcU : ∀ C ∈ W.disks, ∀ y ∈ closure C.U, cu y ∉ downSet (lwl (wal W .left) c) := fun C hC y hy => by
    refine hA.not_down ((((cu_cont (cl_ne h hW L (disk_closed hC hy))).continuousWithinAt (s := C.U)).mem_closure_image hy |> closure_mono ?_))
    rintro _ ⟨z, hz, rfl⟩; exact hd C hC z hz
  have hl : ∀ y ∈ (W .left).trace, cu y ∉ downSet (lwl (wal W .left) c) := by
    rintro _ ⟨t, ht, rfl⟩ hu
    obtain ⟨-, -, -, e1, -⟩ := hA.line.sides
    have h1 : wal W .left t ∈ (range (lwl (wal W .left) c))ᶜ := by rw [← e1]; exact Or.inr hu
    exact h1 (hA.wall_mem ht)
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

/-- **The lifted path is not below the line of the left wall.** -/
theorem path_up (h : Good p r) (hW : W.encloses (old p r)) {c : ℝ} (hc : 0 < c) (e : gm p r 1 = c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gm p r t ∉ downSet (lwl (wal W .left) c) := by
  obtain ⟨q, L⟩ := gm_loop h
  have := band_up h hW hc e (tr_cl h hW L ht)
  rwa [cu_dn] at this

end IGBlueprint.Lib.N72_7Fin.Ccb
