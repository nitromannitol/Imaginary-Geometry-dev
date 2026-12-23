import IGBlueprint.Lib.N37_4FinGrpVis

/-!
# Node 37.4, `LocalStep`: the part of a ray in a face from changes of clock

`clk_id`: a change of clock which fixes the opening and the positions fixes the end. `resp_of_clk`: if the second rays `q` and `q'`
differ after a time before their visits of `C` by an increasing change of clock, their parts in `C` are the same. `resp_of_same`: the
same for two rays which agree up to each visit of `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive)

variable {U C : Window} {q q' : Ray} {n : ℕ}

/-- **A change of clock with the same start and the same positions has the same end.** -/
theorem clk_id (h : Fine U q) {s v w : ℝ} (hv : v ∈ Alive U q) (hsv : s ≤ v) {χ : ℝ → ℝ} (hm : StrictMonoOn χ (Icc s v))
    (hi : χ '' Icc s v = Icc s w) (he : ∀ t ∈ Icc s v, posAt U q (χ t) = posAt U q t) : v ≤ w := by
  by_contra! hwv
  have hs : s ∈ Icc s v := ⟨le_rfl, hsv⟩
  have hv' : v ∈ Icc s v := ⟨hsv, le_rfl⟩
  have hmap : ∀ t ∈ Icc s v, χ t ∈ Icc s w := fun t ht => hi ▸ mem_image_of_mem χ ht
  have hin : ∀ t ∈ Icc s v, χ t ∈ Icc s v := fun t ht => ⟨(hmap t ht).1, (hmap t ht).2.trans hwv.le⟩
  set S : Set ℝ := {t ∈ Icc s v | t ≤ χ t} with hS
  have hsS : s ∈ S := ⟨hs, (hmap s hs).1⟩
  have hbS : BddAbove S := ⟨v, fun t ht => ht.1.2⟩
  set L := sSup S with hL
  have hLI : L ∈ Icc s v := ⟨le_csSup hbS hsS, csSup_le ⟨s, hsS⟩ fun t ht => ht.1.2⟩
  have hL1 : L ≤ χ L := csSup_le ⟨s, hsS⟩ fun t ht => ht.2.trans (hm.monotoneOn ht.1 hLI (le_csSup hbS ht))
  have hL2 : χ L = L := by
    refine le_antisymm ?_ hL1
    rcases hL1.eq_or_lt with h1 | h1
    · exact h1.symm.le
    · exact le_csSup hbS ⟨hin L hLI, (hm hLI (hin L hLI) h1).le⟩
  have hLv : L < v := hL2 ▸ (hmap L hLI).2.trans_lt hwv
  have hlow : ∀ t, L < t → t ≤ v → χ t < t := fun t h1 h2 => by
    by_contra! h3
    exact absurd (le_csSup hbS ⟨⟨hLI.1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1)
  have key : ∀ y ∈ Icc L v, posAt U q y = posAt U q L := fun y hy => by
    rcases hy.1.eq_or_lt with h1 | h1
    · rw [h1]
    have hx : ∀ k : ℕ, L < χ^[k] y ∧ χ^[k] y ≤ v ∧ posAt U q (χ^[k] y) = posAt U q y := fun k => by
      induction k with
      | zero => exact ⟨h1, hy.2, rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have h2 : χ^[k] y ∈ Icc s v := ⟨hLI.1.trans ih.1.le, ih.2.1⟩
        exact ⟨by have := hm hLI h2 ih.1; rwa [hL2] at this, ((hlow _ ih.1 ih.2.1).le.trans ih.2.1), (he _ h2).trans ih.2.2⟩
    have hanti : Antitone fun k => χ^[k] y := antitone_nat_of_succ_le fun k => by
      show χ^[k + 1] y ≤ χ^[k] y
      rw [Function.iterate_succ_apply']; exact (hlow _ (hx k).1 (hx k).2.1).le
    have hbd : BddBelow (range fun k => χ^[k] y) := ⟨L, by rintro _ ⟨k, rfl⟩; exact (hx k).1.le⟩
    have hlim := tendsto_atTop_ciInf hanti hbd
    set M := ⨅ k, χ^[k] y with hMdef
    have hLM : L ≤ M := le_ciInf fun k => (hx k).1.le
    have hMv : M ≤ v := (ciInf_le hbd 0).trans (hx 0).2.1
    have hML : M = L := by
      by_contra hne
      have h2 : L < M := lt_of_le_of_ne hLM (Ne.symm hne)
      have h3 : M ∈ χ '' Icc s v := by
        rw [hi]
        refine ⟨hLI.1.trans hLM, (ciInf_le hbd 1).trans ?_⟩
        exact (hmap y ⟨hLI.1.trans hy.1, hy.2⟩).2
      obtain ⟨z, hz, hzM⟩ := h3
      have hMz : M < z := by
        have h4 := hlow M h2 hMv
        rw [← hzM] at h4
        rw [← hzM]
        exact (hm.lt_iff_lt (hzM ▸ ⟨hLI.1.trans hLM, hMv⟩) hz).1 h4
      obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hMz)).exists
      have h5 := hm ⟨hLI.1.trans (hx k).1.le, (hx k).2.1⟩ hz hk
      rw [hzM, ← Function.iterate_succ_apply' χ k y] at h5
      exact absurd (ciInf_le hbd (k + 1)) (not_le.2 h5)
    rw [hML] at hlim
    have h6 := ((h.walks.continuousAt_pos (low_alive hv hLI.2)).tendsto.comp hlim)
    exact (tendsto_nhds_unique h6 (tendsto_const_nhds.congr fun k => ((hx k).2.2).symm)).symm
  obtain ⟨c, hc, hne⟩ := pos_moves h hv hLv
  exact hne (key c hc)

/-- **A change of clock of the part between two times gives the same curve.** -/
theorem mid_of_clk (h : Fine U q) (h' : Fine U q') {s v s' v' : ℝ} (hv : v ∈ Alive U q) (hv' : v' ∈ Alive U q') (hs : s ≤ v) (hs' : s' ≤ v')
    {φ : ℝ → ℝ} (hm : StrictMonoOn φ (Icc s v)) (hi : φ '' Icc s v = Icc s' v') (he : ∀ t ∈ Icc s v, posAt U q' (φ t) = posAt U q t) :
    Ray.betweenCuts U q (some s) v = Ray.betweenCuts U q' (some s') v' := by
  rw [cut_some h hv hs, cut_some h' hv' hs']
  have hmap : ∀ t ∈ Icc s v, φ t ∈ Icc s' v' := fun t ht => hi ▸ mem_image_of_mem φ ht
  rcases hs'.eq_or_lt with h0 | h0
  · subst h0
    refine ofFun_congr (mid_cont h' hv' le_rfl) fun u hu => ?_
    have h1 := he _ (mid_mem hs hu)
    have h2 := hmap _ (mid_mem hs hu)
    rw [Icc_self, mem_singleton_iff] at h2
    unfold midF
    rw [← h1, h2]; congr 2; ring
  have hd : 0 < v' - s' := sub_pos.2 h0
  refine ofFun_reparam (φ := fun u => (φ (s + (v - s) * u) - s') / (v' - s')) (mid_cont h' hv' hs')
    ⟨fun x hx y hy hxy => ?_, fun u hu => ?_, fun w hw => ?_⟩ fun u hu => ?_
  · refine div_le_div_of_nonneg_right (sub_le_sub_right (hm.monotoneOn (mid_mem hs hx) (mid_mem hs hy) ?_) _) hd.le
    nlinarith
  · have h2 := hmap _ (mid_mem hs hu)
    exact ⟨div_nonneg (sub_nonneg.2 h2.1) hd.le, (div_le_one hd).2 (by linarith [h2.2])⟩
  · have h2 : s' + (v' - s') * w ∈ φ '' Icc s v := by rw [hi]; exact mid_mem hs' hw
    obtain ⟨t, ht, h3⟩ := h2
    have hsv : s < v := by
      rcases hs.eq_or_lt with h4 | h4
      · subst h4
        rw [Icc_self, image_singleton] at hi
        have h5 : s' ∈ ({φ s} : Set ℝ) := hi ▸ left_mem_Icc.2 hs'
        have h6 : v' ∈ ({φ s} : Set ℝ) := hi ▸ right_mem_Icc.2 hs'
        exact absurd ((mem_singleton_iff.1 h5).trans (mem_singleton_iff.1 h6).symm) h0.ne
      · exact h4
    have hd1 : 0 < v - s := sub_pos.2 hsv
    refine ⟨(t - s) / (v - s), ⟨div_nonneg (sub_nonneg.2 ht.1) hd1.le, (div_le_one hd1).2 (by linarith [ht.2])⟩, ?_⟩
    show (φ (s + (v - s) * ((t - s) / (v - s))) - s') / (v' - s') = w
    rw [show s + (v - s) * ((t - s) / (v - s)) = t by field_simp; ring, h3]
    field_simp; ring
  · have h1 := he _ (mid_mem hs hu)
    unfold midF
    rw [← h1]; congr 2
    field_simp; ring

/-- After a time before the visits of `C`, the rays differ up to the time `v` by a change of clock. -/
def Clk (U C : Window) (q q' : Ray) (v : ℝ) : Prop := ∃ (Φ : ℝ → ℝ) (u u' v' : ℝ), u ≤ v ∧ StrictMonoOn Φ (Icc u v) ∧
  Φ '' Icc u v = Icc u' v' ∧ (∀ t ∈ Icc u v, posAt U q' (Φ t) = posAt U q t) ∧ v' ∈ Alive U q' ∧
  (∀ t ∈ Ray.inFace U q C, u ≤ t) ∧ ∀ t ∈ Ray.inFace U q' C, u' ≤ t

/-- The change of clock from the opening on. -/
structure Mv (U C : Window) (q q' : Ray) (v : ℝ) (Φ : ℝ → ℝ) (v' : ℝ) : Prop where
  mono : StrictMonoOn Φ (Icc (sInf (Ray.visitTimes U q C)) v)
  img : Φ '' Icc (sInf (Ray.visitTimes U q C)) v = Icc (sInf (Ray.visitTimes U q' C)) v'
  pos : ∀ t ∈ Icc (sInf (Ray.visitTimes U q C)) v, posAt U q' (Φ t) = posAt U q t
  live : v' ∈ Alive U q'
  low : sInf (Ray.visitTimes U q C) ≤ v
  low' : sInf (Ray.visitTimes U q' C) ≤ v'
  bdd : BddBelow (Ray.visitTimes U q C)
  bdd' : BddBelow (Ray.visitTimes U q' C)

theorem image_Icc_of {φ : ℝ → ℝ} {u v u' v' s : ℝ} (hm : StrictMonoOn φ (Icc u v)) (hi : φ '' Icc u v = Icc u' v') (hs : s ∈ Icc u v) :
    φ '' Icc s v = Icc (φ s) v' ∧ φ v = v' := by
  have hv : v ∈ Icc u v := ⟨hs.1.trans hs.2, le_rfl⟩
  have hv1 : φ v ∈ Icc u' v' := hi ▸ mem_image_of_mem φ hv
  have hv2 : φ v = v' := by
    obtain ⟨t, ht, h1⟩ : v' ∈ φ '' Icc u v := hi ▸ right_mem_Icc.2 (hv1.1.trans hv1.2)
    exact le_antisymm hv1.2 (h1 ▸ hm.monotoneOn ht hv ht.2)
  refine ⟨Subset.antisymm ?_ fun w hw => ?_, hv2⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc u v := ⟨hs.1.trans ht.1, ht.2⟩
    exact ⟨hm.monotoneOn hs ht' ht.1, hv2 ▸ hm.monotoneOn ht' hv ht.2⟩
  · have h1 : φ s ∈ Icc u' v' := hi ▸ mem_image_of_mem φ hs
    obtain ⟨t, ht, rfl⟩ : w ∈ φ '' Icc u v := hi ▸ ⟨h1.1.trans hw.1, hw.2⟩
    exact ⟨t, ⟨(hm.le_iff_le hs ht).1 hw.1, ht.2⟩, rfl⟩

theorem Clk.mv {v : ℝ} (hc : Clk U C q q' v) (hv : v ∈ Alive U q) (he : ∃ t ∈ Ray.inFace U q C, t ≤ v) :
    ∃ Φ v', Mv U C q q' v Φ v' := by
  obtain ⟨Φ, u, u', v', huv, hm, hi, hp, ha, hl, hl'⟩ := hc
  obtain ⟨t₀, ht₀, h0v⟩ := he
  have hb : BddBelow (Ray.visitTimes U q C) := ⟨u, lower_visit hl⟩
  have hb' : BddBelow (Ray.visitTimes U q' C) := ⟨u', lower_visit hl'⟩
  set s := sInf (Ray.visitTimes U q C) with hs
  set s' := sInf (Ray.visitTimes U q' C) with hs'
  have hus : u ≤ s := le_csInf ⟨t₀, inFace_visit ht₀⟩ (lower_visit hl)
  have hs0 : s ≤ t₀ := csInf_le hb (inFace_visit ht₀)
  have hsI : s ∈ Icc u v := ⟨hus, hs0.trans h0v⟩
  have hmap : ∀ t ∈ Icc u v, Φ t ∈ Icc u' v' := fun t ht => hi ▸ mem_image_of_mem Φ ht
  have hvis : ∀ t ∈ Icc u v, t ∈ Ray.inFace U q C ↔ Φ t ∈ Ray.inFace U q' C := fun t ht => by
    rw [mem_inFace, mem_inFace, hp t ht]
    exact ⟨fun h1 => ⟨low_alive ha (hmap t ht).2, h1.2⟩, fun h1 => ⟨low_alive hv ht.2, h1.2⟩⟩
  have ht₀' := (hvis t₀ ⟨hl t₀ ht₀, h0v⟩).1 ht₀
  have h1 : Φ s ≤ s' := le_csInf ⟨_, inFace_visit ht₀'⟩ (lower_visit fun t' ht' => by
    by_cases h2 : t' ≤ v'
    · obtain ⟨t, ht, rfl⟩ : t' ∈ Φ '' Icc u v := hi ▸ ⟨hl' t' ht', h2⟩
      exact hm.monotoneOn hsI ht (csInf_le hb (inFace_visit ((hvis t ht).2 ht')))
    · exact (hmap s hsI).2.trans (not_le.1 h2).le)
  have h2 : s' ≤ Φ s := by
    by_contra! h3
    have h4 : s' ≤ v' := (csInf_le hb' (inFace_visit ht₀')).trans (hmap t₀ ⟨hl t₀ ht₀, h0v⟩).2
    obtain ⟨t, ht, h5⟩ : s' ∈ Φ '' Icc u v := hi ▸ ⟨(hmap s hsI).1.trans h1, h4⟩
    rw [← h5] at h3
    have h6 : s < t := (hm.lt_iff_lt hsI ht).1 h3
    obtain ⟨x, hx, hxt⟩ : ∃ x ∈ Ray.inFace U q C, x < t := by
      by_contra! hn
      exact absurd (le_csInf ⟨t₀, inFace_visit ht₀⟩ (lower_visit hn)) (not_le.2 h6)
    have hxI : x ∈ Icc u v := ⟨hl x hx, hxt.le.trans ht.2⟩
    have h7 := csInf_le hb' (inFace_visit ((hvis x hxI).1 hx))
    exact absurd (hm hxI ht hxt) (not_lt.2 (h5 ▸ h7))
  have h3 : Φ s = s' := le_antisymm h1 h2
  obtain ⟨h4, h5⟩ := image_Icc_of hm hi hsI
  have hsub : Icc s v ⊆ Icc u v := Icc_subset_Icc_left hus
  exact ⟨Φ, v', hm.mono hsub, by rw [h4, h3], fun t ht => hp t (hsub ht), ha, hsI.2, h3.symm.le.trans (hmap s hsI).2, hb, hb'⟩

namespace Mv
variable {v v' : ℝ} {Φ : ℝ → ℝ} (m : Mv U C q q' v Φ v')
include m

theorem start : Φ (sInf (Ray.visitTimes U q C)) = sInf (Ray.visitTimes U q' C) := by
  have h1 : sInf (Ray.visitTimes U q C) ∈ Icc (sInf (Ray.visitTimes U q C)) v := ⟨le_rfl, m.low⟩
  obtain ⟨t, ht, h2⟩ : sInf (Ray.visitTimes U q' C) ∈ Φ '' Icc (sInf (Ray.visitTimes U q C)) v := m.img ▸ left_mem_Icc.2 m.low'
  exact le_antisymm (h2 ▸ m.mono.monotoneOn h1 ht ht.1) (m.img ▸ mem_image_of_mem Φ h1 : Φ _ ∈ Icc _ _).1

theorem last : Φ v = v' := (image_Icc_of m.mono m.img ⟨le_rfl, m.low⟩).2

theorem visit {t : ℝ} (ht : t ∈ Ray.inFace U q C) (htv : t ≤ v) : Φ t ∈ Ray.inFace U q' C ∧ Φ t ≤ v' := by
  have htI : t ∈ Icc (sInf (Ray.visitTimes U q C)) v := ⟨csInf_le m.bdd (inFace_visit ht), htv⟩
  have h1 : Φ t ∈ Icc _ v' := m.img ▸ mem_image_of_mem Φ htI
  rw [mem_inFace] at ht ⊢
  exact ⟨⟨low_alive m.live h1.2, by rw [m.pos t htI]; exact ht.2⟩, h1.2⟩

/-- The end of the last visit is mapped to the end of a visit. -/
theorem end_visit (h : Fine U q) (he : Enters U q C) (ht : v ∈ Ray.visitTimes U q C)
    (hall : ∀ t ∈ Ray.inFace U q C, t ≤ v) : v' ∈ Ray.visitTimes U q' C := by
  set s := sInf (Ray.visitTimes U q C) with hs
  obtain ⟨x₀, hx₀⟩ := he
  have hsv : s < v := (inf_lt h hx₀ m.bdd).trans_le (hall _ hx₀)
  have hvI : v ∈ Icc s v := ⟨hsv.le, le_rfl⟩
  have hsI : s ∈ Icc s v := ⟨le_rfl, hsv.le⟩
  refine ⟨?_, m.live⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h1 : sInf (Ray.visitTimes U q' C) < v' := by rw [← m.start, ← m.last]; exact m.mono hsI hvI hsv
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h1 (show v' - ε < v' by linarith))
  obtain ⟨z, hz, rfl⟩ : y ∈ Φ '' Icc s v := m.img ▸ ⟨((le_max_left _ _).trans hy1.le), hy2.le⟩
  have hzv : z < v := by rw [← m.last] at hy2; exact (m.mono.lt_iff_lt hz hvI).1 hy2
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ Ray.inFace U q C, z < x := by
    by_contra! hn
    exact absurd (closure_minimal (t := Iic z) hn isClosed_Iic ht.1) (not_le.2 hzv)
  obtain ⟨h2, h3⟩ := m.visit hx (hall x hx)
  refine ⟨_, h2, ?_⟩
  have h4 : Φ z < Φ x := m.mono hz ⟨hz.1.trans hxz.le, hall x hx⟩ hxz
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_max_right _ _).trans hy1.le]

end Mv

section Main
variable (h : Fine U q) (h' : Fine U q') (he : Enters U q C) (he' : Enters U q' C)
  (H : ∀ v ∈ Alive U q, (∃ t ∈ Ray.inFace U q C, t ≤ v) → Clk U C q q' v)
  (H' : ∀ v ∈ Alive U q', (∃ t ∈ Ray.inFace U q' C, t ≤ v) → Clk U C q' q v)
include h h' he H H'

omit h' in
theorem Leaves.trans_clk (hl : Leaves U q C) : ∃ m m' Φ, IsGreatest (Ray.visitTimes U q C) m ∧ IsGreatest (Ray.visitTimes U q' C) m' ∧
    Mv U C q q' m Φ m' := by
  obtain ⟨m, hm⟩ := hl
  have hall : ∀ t ∈ Ray.inFace U q C, t ≤ m := fun t ht => hm.2 (inFace_visit ht)
  obtain ⟨x₀, hx₀⟩ := id he
  obtain ⟨Φ, m', M⟩ := (H m hm.1.2 ⟨x₀, hx₀, hall _ hx₀⟩).mv hm.1.2 ⟨x₀, hx₀, hall _ hx₀⟩
  refine ⟨m, m', Φ, hm, ⟨M.end_visit h he hm.1 hall, fun t' ht' => ?_⟩, M⟩
  refine closure_minimal (t := Iic m') (fun x' hx' => ?_) isClosed_Iic ht'.1
  by_contra hlt
  have hlt : m' < x' := not_le.1 hlt
  have hx'a := (mem_inFace.1 hx').1
  obtain ⟨Ψ, x, N⟩ := (H' x' hx'a ⟨x', hx', le_rfl⟩).mv hx'a ⟨x', hx', le_rfl⟩
  have h1 : x ≤ m := by
    have h2 := (N.visit hx' le_rfl).1
    rw [N.last] at h2; exact hall _ h2
  have hm'I : m' ∈ Icc (sInf (Ray.visitTimes U q' C)) x' := ⟨M.low', hlt.le⟩
  have h2 : Ψ m' < x := by rw [← N.last]; exact N.mono hm'I ⟨N.low, le_rfl⟩ hlt
  have hsub : Icc (sInf (Ray.visitTimes U q' C)) m' ⊆ Icc (sInf (Ray.visitTimes U q' C)) x' := Icc_subset_Icc_right hlt.le
  have hmap : ∀ t ∈ Icc (sInf (Ray.visitTimes U q C)) m, Φ t ∈ Icc (sInf (Ray.visitTimes U q' C)) m' := fun t ht =>
    M.img ▸ mem_image_of_mem Φ ht
  have h3 : m ≤ Ψ m' := by
    refine clk_id h hm.1.2 M.low (χ := Ψ ∘ Φ) (fun a ha b hb hab => N.mono (hsub (hmap a ha)) (hsub (hmap b hb)) (M.mono ha hb hab)) ?_
      fun t ht => by rw [Function.comp_apply, N.pos _ (hsub (hmap t ht)), M.pos t ht]
    rw [image_comp, M.img]
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(N.img ▸ mem_image_of_mem Ψ (hsub ht) : Ψ t ∈ Icc _ _).1, N.mono.monotoneOn (hsub ht) hm'I ht.2⟩
    · obtain ⟨t, ht, rfl⟩ : w ∈ Ψ '' Icc (sInf (Ray.visitTimes U q' C)) x' := N.img ▸ ⟨hw.1, hw.2.trans h2.le⟩
      exact ⟨t, ⟨ht.1, (N.mono.le_iff_le ht hm'I).1 hw.2⟩, rfl⟩
  linarith

include he'
/-- **Rays which differ by changes of clock from the opening on have the same part in the face.** -/
theorem resp_of_clk : resp U q C = resp U q' C := by
  have hiff : Leaves U q C ↔ Leaves U q' C :=
    ⟨fun hl => by obtain ⟨_, m', _, -, hm', -⟩ := hl.trans_clk h he H H'; exact ⟨m', hm'⟩,
      fun hl => by obtain ⟨_, m', _, -, hm', -⟩ := hl.trans_clk h' he' H' H; exact ⟨m', hm'⟩⟩
  have hp : ∀ n, Ray.betweenCuts U q (entry U q C) (upto U q C n) = Ray.betweenCuts U q' (entry U q' C) (upto U q' C n) := fun n => by
    by_cases hl : Leaves U q C
    · obtain ⟨m, m', Φ, hm, hm', M⟩ := hl.trans_clk h he H H'
      have e1 : upto U q C n = m := (ite_eq_left hl).trans hm.csSup_eq
      have e2 : upto U q' C n = m' := (ite_eq_left (hiff.1 hl)).trans hm'.csSup_eq
      rw [e1, e2, entry_some M.bdd, entry_some M.bdd']
      exact mid_of_clk h h' hm.1.2 hm'.1.2 M.low M.low' M.mono M.img M.pos
    · have hl' : ¬ Leaves U q' C := fun hx => hl (hiff.2 hx)
      obtain ⟨x₀, hx₀⟩ := id he
      obtain ⟨hva, -, hvs⟩ := upto_stays (n := n) h he hl
      set v := upto U q C n with hvdef
      have hxa := (mem_inFace.1 hx₀).1
      obtain ⟨w, hwa, hvw, hxw⟩ : ∃ w ∈ Alive U q, v ≤ w ∧ x₀ ≤ w := by
        rcases le_total v x₀ with h1 | h1
        · exact ⟨x₀, hxa, h1, le_rfl⟩
        · exact ⟨v, hva, le_rfl, h1⟩
      obtain ⟨Φ, w', M⟩ := (H w hwa ⟨x₀, hx₀, hxw⟩).mv hwa ⟨x₀, hx₀, hxw⟩
      set s := sInf (Ray.visitTimes U q C) with hs
      set s' := sInf (Ray.visitTimes U q' C) with hs'
      have hsv : s ≤ v := hvs s (entry_some M.bdd)
      have hvI : v ∈ Icc s w := ⟨hsv, hvw⟩
      have hmap : ∀ t ∈ Icc s w, Φ t ∈ Icc s' w' := fun t ht => M.img ▸ mem_image_of_mem Φ ht
      have e1 : v = sInf {t | s ≤ t ∧ Ray.live U q t ∧ Ray.atPoint U 0 q t ∉ points (exhauster U n)} := by
        rw [hvdef]; unfold upto; rw [ite_eq_right hl, ite_eq_left M.bdd]
      have e2 : upto U q' C n = sInf {t | s' ≤ t ∧ Ray.live U q' t ∧ Ray.atPoint U 0 q' t ∉ points (exhauster U n)} := by
        unfold upto; rw [ite_eq_right hl', ite_eq_left M.bdd']
      have hbS : BddBelow {t | s ≤ t ∧ Ray.live U q t ∧ Ray.atPoint U 0 q t ∉ points (exhauster U n)} := ⟨s, fun t ht => ht.1⟩
      have hout : posAt U q v ∉ points (exhauster U n) := fun hin => by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (((h.walks.continuousAt_pos hva).preimage_mem_nhds
          ((exhauster U n).isOpen.mem_nhds hin)) |> mem_interior_iff_mem_nhds.2 |> fun hx => (⟨hx, isOpen_interior⟩ : _ ∧ _)).2 v
          (mem_interior_iff_mem_nhds.2 ((h.walks.continuousAt_pos hva).preimage_mem_nhds ((exhauster U n).isOpen.mem_nhds hin)))
        have hne : {t | s ≤ t ∧ Ray.live U q t ∧ Ray.atPoint U 0 q t ∉ points (exhauster U n)}.Nonempty := by
          obtain ⟨j, hj⟩ := h.walks.level (low_alive hva hsv)
          refine ⟨Ray.endTime U q (max n j), ⟨(hj.trans_le (h.walks.past (le_max_right n j)).1).le, endTime_alive _, ?_⟩⟩
          rw [N27_6Fin.atPoint_zero]
          exact fun h1 => at_exit h (exh_mono h (le_max_left n j) h1)
        obtain ⟨t, ht, htv⟩ := exists_lt_of_csInf_lt hne (show sInf _ < v + ε by rw [← e1]; linarith)
        have h1 : v ≤ t := e1 ▸ csInf_le hbS ht
        have h2 := interior_subset (hball (show t ∈ Metric.ball v ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
        refine ht.2.2 ?_
        rw [N27_6Fin.atPoint_zero]; exact h2
      have e3 : upto U q' C n = Φ v := by
        rw [e2]
        refine IsLeast.csInf_eq ⟨⟨(hmap v hvI).1, low_alive M.live (hmap v hvI).2, ?_⟩, fun t' ht' => ?_⟩
        · rw [N27_6Fin.atPoint_zero, M.pos v hvI]; exact hout
        · by_contra! hlt
          obtain ⟨t, ht, rfl⟩ : t' ∈ Φ '' Icc s w := M.img ▸ ⟨ht'.1, hlt.le.trans (hmap v hvI).2⟩
          have h3 : t < v := (M.mono.lt_iff_lt ht hvI).1 hlt
          have h4 : v ≤ t := by
            refine e1.le.trans (csInf_le hbS ⟨ht.1, low_alive hwa ht.2, ?_⟩)
            have h5 := ht'.2.2
            rw [N27_6Fin.atPoint_zero] at h5 ⊢
            rwa [M.pos t ht] at h5
          exact absurd h3 (not_lt.2 h4)
      have hsub : Icc s v ⊆ Icc s w := Icc_subset_Icc_right hvw
      have himg : Φ '' Icc s v = Icc s' (Φ v) := by
        refine Subset.antisymm ?_ fun y hy => ?_
        · rintro _ ⟨t, ht, rfl⟩
          exact ⟨(hmap t (hsub ht)).1, M.mono.monotoneOn (hsub ht) hvI ht.2⟩
        · obtain ⟨t, ht, rfl⟩ : y ∈ Φ '' Icc s w := M.img ▸ ⟨hy.1, hy.2.trans (hmap v hvI).2⟩
          exact ⟨t, ⟨ht.1, (M.mono.le_iff_le ht hvI).1 hy.2⟩, rfl⟩
      rw [e3, entry_some M.bdd, entry_some M.bdd']
      exact mid_of_clk h h' hva (low_alive M.live (hmap v hvI).2) hsv (hmap v hvI).1 (M.mono.mono hsub) himg fun t ht => M.pos t (hsub ht)
  show (⟨_, _⟩ : Response) = ⟨_, _⟩
  rw [Response.mk.injEq]
  exact ⟨funext hp, by rw [decide_eq_decide]; exact hiff⟩

end Main

end IGBlueprint.Lib.N37_4Fin
