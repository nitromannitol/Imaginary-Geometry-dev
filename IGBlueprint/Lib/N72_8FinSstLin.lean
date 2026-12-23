import IGBlueprint.Lib.N72_3FinLapBnd

/-!
# Node 72.8, `RimStep`: the line of the remainder of the right wall

`Wl A a` with `a < 1`. `rwl A a` runs from below the real line to `0 = A 1`, then along the remainder of the wall, backwards, to `A a` (at the time `0`), then along the copies of the
first piece to the right. `tm a u` is the time of `A u` on it. `right_low`: a disk with a piece of the wall on its right lies below. `band_rwl`: the band is not above this line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_3Fin (Good old orient_up)
open IGBlueprint.Lib.N72_3Fin.Lap
open IGBlueprint.Lib.N47_2Fin (run_mem disk_closed)
open IGBlueprint.Lib.N57_2Fin (rim_of disk_rim)

/-- The line of the remainder of the wall and the copies of the first piece to the right. -/
def rwl (A : ℝ → ℂ) (a : ℝ) (t : ℝ) : ℂ :=
  if t ≤ -1 then ⟨t + 1, max (-1) (t + 1)⟩ else if t ≤ 0 then A (a - (1 - a) * t) else gam A a t

/-- The time of the point `A u` on the line. -/
def tm (a u : ℝ) : ℝ := if u ≤ a then 1 - u / a else (a - u) / (1 - a)

variable {A : ℝ → ℂ} {a : ℝ}

theorem rwl_lo {t : ℝ} (h : t ≤ -1) : rwl A a t = ⟨t + 1, max (-1) (t + 1)⟩ := ite_eq_left h

theorem tm_anti (h0 : 0 < a) (h1 : a < 1) : StrictAnti (tm a) := by
  have h2 : 0 < 1 - a := by linarith
  intro u w h
  unfold tm
  split_ifs with c1 c2 c2
  · have := div_lt_div_of_pos_right h h0; linarith
  · linarith
  · have h3 : (a - w) / (1 - a) < 0 := div_neg_of_neg_of_pos (by linarith) h2
    have h4 : u / a ≤ 1 := (div_le_one h0).2 c2
    linarith
  · exact div_lt_div_of_pos_right (by linarith) h2

theorem tm_a (h0 : 0 < a) : tm a a = 0 := by unfold tm; rw [ite_eq_left le_rfl, div_self h0.ne', sub_self]

variable (W : Wl A a) (h1 : a < 1)
include W h1

theorem rwl_mid {t : ℝ} (h : t ∈ Icc (-1 : ℝ) 0) : rwl A a t = A (a - (1 - a) * t) := by
  rcases h.1.eq_or_lt with e | e
  · subst e; rw [rwl_lo le_rfl, show a - (1 - a) * (-1) = 1 by ring, W.one]; apply Complex.ext <;> simp
  · unfold rwl; rw [ite_eq_right (not_le.2 e), ite_eq_left h.2]

theorem rwl_hi {t : ℝ} (h : 0 ≤ t) : rwl A a t = gam A a t := by
  rcases h.eq_or_lt with e | e
  · subst e; rw [rwl_mid W h1 ⟨by norm_num, le_rfl⟩, W.gam_on ⟨le_rfl, zero_le_one⟩]; congr 1; ring
  · unfold rwl; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem rwl_zero : rwl A a 0 = A a := by rw [rwl_mid W h1 ⟨by norm_num, le_rfl⟩]; congr 1; ring

theorem rwl_tm {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : rwl A a (tm a u) = A u := by
  have h0 := W.mem.1
  have h2 : 0 < 1 - a := by linarith
  unfold tm
  split_ifs with c
  · rw [rwl_hi W h1 (by have := (div_le_one h0).2 c; linarith), W.gam_par ⟨hu.1, c⟩]
  · rw [rwl_mid W h1 ⟨by rw [le_div_iff₀ h2]; linarith [hu.2], (div_neg_of_neg_of_pos (by linarith) h2).le⟩]
    congr 1; field_simp; ring

theorem mid_mem {t : ℝ} (h : t ∈ Icc (-1 : ℝ) 0) : a - (1 - a) * t ∈ Icc a 1 := by
  constructor <;> nlinarith [h.1, h.2]

theorem rwl_im {t : ℝ} (h : -1 ≤ t) : 0 ≤ (rwl A a t).im := by
  rcases le_total t 0 with c | c
  · have h3 := mid_mem W h1 ⟨h, c⟩
    rw [rwl_mid W h1 ⟨h, c⟩]; exact W.im _ ⟨W.mem.1.le.trans h3.1, h3.2⟩
  · rw [rwl_hi W h1 c]; exact W.im_nonneg t

omit W h1 in
theorem rwl_neg {t : ℝ} (h : t < -1) : (rwl A a t).im < 0 ∧ (rwl A a t).re = t + 1 := by
  rw [rwl_lo h.le]; exact ⟨max_lt (by norm_num) (by linarith), rfl⟩

theorem cont_rwl : Continuous (rwl A a) := by
  have mk : ∀ {a b : ℝ → ℝ}, Continuous a → Continuous b → Continuous fun s => (⟨a s, b s⟩ : ℂ) := fun ha hb =>
    Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  have c1 : ContinuousOn (rwl A a) (Iic (-1)) :=
    (mk (continuous_id.add continuous_const) (continuous_const.max (continuous_id.add continuous_const))).continuousOn.congr fun s hs => rwl_lo hs
  have c2 : ContinuousOn (rwl A a) (Icc (-1) 0) :=
    (W.cont.comp (by fun_prop : ContinuousOn (fun s : ℝ => a - (1 - a) * s) (Icc (-1) 0)) fun s hs =>
      Icc_subset_Icc_left W.mem.1.le (mid_mem W h1 hs)).congr fun s hs => rwl_mid W h1 hs
  have c3 : ContinuousOn (rwl A a) (Ici 0) := W.cont_gam.continuousOn.congr fun s hs => rwl_hi W h1 hs
  have c4 := (c1.union_of_isClosed c2 isClosed_Iic isClosed_Icc).union_of_isClosed c3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  refine continuousOn_univ.1 (c4.mono fun s _ => ?_)
  rcases le_total s (-1) with h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total s 0 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr h'

theorem inj_rwl : Function.Injective (rwl A a) := by
  have mg : ∀ {s t : ℝ}, s ∈ Ico (-1 : ℝ) 0 → 0 ≤ t → rwl A a s ≠ rwl A a t := fun {s t} hs ht e => by
    rw [rwl_mid W h1 ⟨hs.1, hs.2.le⟩, rwl_hi W h1 ht] at e
    have h3 := mid_mem W h1 ⟨hs.1, hs.2.le⟩
    exact W.rest_off (t := a - (1 - a) * s) ⟨by nlinarith [hs.2], h3.2⟩ ⟨t, e.symm⟩
  intro s t e
  rcases lt_or_ge s (-1) with h | h <;> rcases lt_or_ge t (-1) with h' | h'
  · have := (rwl_neg (A := A) (a := a) h).2.symm.trans ((congrArg Complex.re e).trans (rwl_neg h').2); linarith
  · exact absurd (rwl_neg (A := A) (a := a) h).1 (not_lt.2 (e ▸ rwl_im W h1 h'))
  · exact absurd (rwl_neg (A := A) (a := a) h').1 (not_lt.2 (e ▸ rwl_im W h1 h))
  · rcases lt_or_ge s 0 with c | c <;> rcases lt_or_ge t 0 with c' | c'
    · rw [rwl_mid W h1 ⟨h, c.le⟩, rwl_mid W h1 ⟨h', c'.le⟩] at e
      have := W.inj (Icc_subset_Icc_left W.mem.1.le (mid_mem W h1 ⟨h, c.le⟩)) (Icc_subset_Icc_left W.mem.1.le (mid_mem W h1 ⟨h', c'.le⟩)) e
      have h2 : 0 < 1 - a := by linarith
      nlinarith
    · exact absurd e (mg ⟨h, c⟩ c')
    · exact absurd e.symm (mg ⟨h', c'⟩ c)
    · rw [rwl_hi W h1 c, rwl_hi W h1 c'] at e; exact W.inj_gam e

theorem line_rwl : ProperLine (rwl A a) := by
  refine ⟨cont_rwl W h1, inj_rwl W h1, ?_, ?_⟩
  · refine (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot (-1)] with s hs
    show s + 1 = (rwl A a s).re; rw [rwl_lo hs]
  · refine W.line.hi.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    show _ = (rwl A a s).re; rw [rwl_hi W h1 hs]; rfl

/-- A point of the line in the closed upper half-plane is on the wall or on the line of copies. -/
theorem rwl_cases {z : ℂ} (hz : 0 ≤ z.im) (h : z ∈ range (rwl A a)) : (∃ u ∈ Icc (0 : ℝ) 1, z = A u) ∨ z ∈ range (gam A a) := by
  obtain ⟨t, rfl⟩ := h
  have h0 : -1 ≤ t := by by_contra! h; exact absurd (rwl_neg (A := A) (a := a) h).1 (not_lt.2 hz)
  rcases le_total t 0 with c | c
  · exact Or.inl ⟨_, Icc_subset_Icc_left W.mem.1.le (mid_mem W h1 ⟨h0, c⟩), rwl_mid W h1 ⟨h0, c⟩⟩
  · exact Or.inr ⟨t, (rwl_hi W h1 c).symm⟩

theorem rwl_bdd : ∃ M : ℝ, ∀ t, |(rwl A a t).im| < M := by
  obtain ⟨M, hM, h2⟩ := W.bdd
  refine ⟨max M 2, fun t => ?_⟩
  rcases le_total t (-1) with h | h
  · rw [rwl_lo h]
    refine lt_of_le_of_lt (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩ : |max (-1) (t + 1)| ≤ 1) ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _))
  · rcases le_total t 0 with c | c
    · rw [rwl_mid W h1 ⟨h, c⟩]
      exact ((Complex.abs_im_le_norm _).trans_lt (h2 _ (Icc_subset_Icc_left W.mem.1.le (mid_mem W h1 ⟨h, c⟩)))).trans_le (le_max_left _ _)
    · rw [rwl_hi W h1 c]; exact (W.im_lt h2 t).trans_le (le_max_left _ _)

theorem not_up {z : ℂ} (h : z ∈ closure (downSet (rwl A a))) : z ∉ upSet (rwl A a) := fun h2 => by
  obtain ⟨o, -, d, -⟩ := (line_rwl W h1).sides
  obtain ⟨w, h3, h4⟩ := mem_closure_iff.1 h _ o h2
  exact disjoint_left.1 d h3 h4

theorem not_down {z : ℂ} (h : z ∈ closure (upSet (rwl A a))) : z ∉ downSet (rwl A a) := fun h2 => by
  obtain ⟨-, o, d, -⟩ := (line_rwl W h1).sides
  obtain ⟨w, h3, h4⟩ := mem_closure_iff.1 h _ o h2
  exact disjoint_left.1 d h4 h3

/-- **A disk with a piece of the wall on its right lies below the line.** -/
theorem right_low {Φ : ℂ → ℂ} {β : ℝ → ℝ} (hd : DifferentiableOn ℂ Φ QuantumZipper.H) (hi : InjOn Φ QuantumZipper.H) {M : ℝ} (hM : ∀ w ∈ QuantumZipper.H, ‖Φ w‖ < M)
    (hm : ∀ w ∈ QuantumZipper.H, Φ w ∉ range (rwl A a)) (hβ : StrictMonoOn β (Ioi 0)) (hβ1 : ∀ x > 0, β x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x > 0, Tendsto Φ (𝓝[QuantumZipper.H] ((x : ℝ) : ℂ)) (𝓝 (A (β x)))) : MapsTo Φ QuantumZipper.H (downSet (rwl A a)) := by
  obtain ⟨o1, o2, d, c, -⟩ := (line_rwl W h1).sides
  have h2 : Φ '' QuantumZipper.H ⊆ upSet (rwl A a) ∪ downSet (rwl A a) := by rintro _ ⟨w, hw, rfl⟩; rw [c]; exact hm w hw
  rcases (Wl.H_pre.image _ hd.continuousOn).subset_or_subset o1 o2 d h2 with h | h
  · exfalso
    obtain ⟨M', hM'⟩ := rwl_bdd W h1
    have h3 := orient_up (line_rwl W h1) (M := max M M') (fun t => (hM' t).trans_le (le_max_right _ _)) hd hi (fun w hw => h ⟨w, hw, rfl⟩)
      (fun w hw => ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans_lt ((hM w hw).trans_le (le_max_left _ _))) (L := 0) (R := 3) (q := fun x => tm a (β x))
      fun x hx => by rw [rwl_tm W h1 (hβ1 x hx.1)]; exact hb x hx.1
    have h4 := h3 (a := 1) ⟨by norm_num, by norm_num⟩ (b := 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
    exact absurd h4 (not_lt.2 (tm_anti W.mem.1 h1 (hβ (a := 1) (by simp) (b := 2) (by simp) (by norm_num))).le)
  · exact fun w hw => h ⟨w, hw, rfl⟩

omit W h1

/-- **The band is not above the line of its right wall.** -/
theorem band_rwl {p : ConeProfile} {r : Radial} (h : Good p r) {W : BankPair} (hW : W.encloses (old p r)) {q : ℝ} (L : Loop (gm p r) q)
    (hA : Wl (wal W .right) a) (h1 : a < 1) (e : wal W .right a = gm p r q) {x : Sph} (hx : x ∈ W.closed) : cu x ∉ upSet (rwl (wal W .right) a) := by
  have hoff : ∀ C ∈ W.disks, ∀ y ∈ C.U, cu y ∉ range (rwl (wal W .right) a) := fun C hC y hy hr => by
    have hyc : y ∈ W.closed := disk_closed hC (subset_closure hy)
    rcases rwl_cases hA h1 (fl_im L.im_ge (cl_mem h hW L hyc)) hr with ⟨u, hu, e1⟩ | h2
    · have h3 := cu_inj (cl_ne h hW L hyc) (cl_ne h hW L (wal_mem u hu)) e1
      exact disjoint_left.1 (disk_rim hW.1 hC) hy (h3 ▸ rim_of (run_mem _ hu))
    · exact disk_off h hW L hA e hC hy h2
  have hd : ∀ C ∈ W.disks, ∀ y ∈ C.U, cu y ∈ downSet (rwl (wal W .right) a) := fun C hC y hy => by
    obtain ⟨f, hf⟩ := hC.2.2.2
    have hU := hW.2.2.2 C hC
    obtain ⟨β, b1, b2, b3⟩ := bank_par hW.1 hC hf .right
    obtain ⟨M, hM⟩ := disk_bdd h hW L hA e
    have h1 := right_low hA h1 (cha_diff hf.1 hU) (cha_inj hf.1 hU) (M := M) (fun w hw => hM _ (disk_closed hC (subset_closure (cha_mem hf.1 hU hw))))
      (fun w hw => hoff C hC _ (cha_mem hf.1 hU hw)) b1 b2 fun y hy => by
        have e3 : f (realPt y) = (W .right).run (β y) := by rw [← b3 y hy]; congr 2; show y = 1 * y; ring
        have h4 := cha_tend hf.1 y (by rw [e3]; exact cl_ne h hW L (wal_mem _ (b2 y hy)))
        rw [e3] at h4; exact h4
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hf.1.1.1.1.2.2.1.surjOn hy
    exact h1 hw
  have hc : ∀ C ∈ W.disks, ∀ y ∈ closure C.U, cu y ∉ upSet (rwl (wal W .right) a) := fun C hC y hy => by
    refine not_up hA h1 ((((cu_cont (cl_ne h hW L (disk_closed hC hy))).continuousWithinAt (s := C.U)).mem_closure_image hy |> closure_mono ?_))
    rintro _ ⟨z, hz, rfl⟩; exact hd C hC z hz
  have hr : ∀ y ∈ (W .right).trace, cu y ∉ upSet (rwl (wal W .right) a) := by
    rintro _ ⟨t, ht, rfl⟩ hu
    obtain ⟨-, -, -, c, -⟩ := (line_rwl hA h1).sides
    have h2 : wal W .right t ∈ (range (rwl (wal W .right) a))ᶜ := by rw [← c]; exact Or.inl hu
    exact h2 ⟨_, rwl_tm hA h1 ht⟩
  rcases hx with hx | hx
  · obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hx
    exact hc C hC x (subset_closure h1)
  · rcases hx with hx | hx
    · by_cases h2 : x ∈ W.contacts
      · exact hr x h2.2
      · obtain ⟨C, ⟨hC, h3⟩, -⟩ := hW.1.2.2.2.1 .left _ ⟨hx, h2⟩
        obtain ⟨f, hf⟩ := hC.2.2.2
        rw [← hf.2 .left] at h3
        obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := h3
        refine hc C hC _ ?_
        have h4 := (hf.1.1.1.2 _ (N9_8.realPt_mem_closure_half y)).mono subset_closure |>.mem_closure_image (N9_8.realPt_mem_closure_half y)
        rwa [hf.1.1.1.1.2.2.1.image_eq] at h4
    · exact hr x hx

end IGBlueprint.Lib.N72_8Fin.Sst
