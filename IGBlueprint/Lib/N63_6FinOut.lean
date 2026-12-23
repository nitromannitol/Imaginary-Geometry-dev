import IGBlueprint.Lib.N63_6FinTpn
import IGBlueprint.Lib.N63_6FinPas
import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 63.6: the step of the stopped copies

`stopStep : StopStep`. The two chords run along one curve `d` in the charts. If one copy leaves the observed region, both stopped copies are
the image of `d`, cut at the exit (`half_out`). If none leaves, each image is a beginning of the other (`half_in`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- What is used about one side. -/
structure Osd (E : SharedEnd) (O : Region) (A : SphereMap) (φ : ℂ → ℂ) (T : SphereMap) (r : ℝ) (c : Curve) : Prop where
  rm : Rm E O
  acont : ContinuousOn A (closure half)
  amaps : MapsTo A (closure half) (closure half)
  tr : c.trace ⊆ closure half
  start : c.start = pt 0
  zero : φ 0 = 0
  lcont : ContinuousOn (lft φ) (pt '' hd r)
  lmaps : MapsTo (lft φ) (pt '' hd r) (closure half)
  glue : ∀ q ∈ pt '' hd r, A (lft φ q) = E.place (T q)
  tbase : MapsTo T (pt '' hd r) (EndChart.base 2)
  cover : ∀ v ∈ closure half, A v ∈ E.room O → ∃ u ∈ hd r, v = pt (φ u)
  r0 : 0 < r

namespace Osd

variable {E E' : SharedEnd} {O : Region} {A A' T : SphereMap} {φ φ' : ℂ → ℂ} {r : ℝ} {c c' : Curve}

/-- The preimage of the outside. -/
def Fa (E : SharedEnd) (O : Region) (A : SphereMap) : Set Sph := closure half ∩ A ⁻¹' (closure half \ E.room O)

theorem hd_cp (r : ℝ) : IsCompact (pt '' hd r) := (hd_compact r).image OnePoint.continuous_coe

theorem clF (D : Osd E O A φ T r c) : IsClosed (Fa E O A) := D.acont.preimage_isClosed_of_isClosed isClosed_closure D.rm.closed

theorem img_tr (D : Osd E O A φ T r c) : (c.map A).trace ⊆ closure half := by
  rw [(N7_4Fin.map_facts' (D.acont.mono D.tr)).2.2]
  rintro _ ⟨q, hq, rfl⟩; exact D.amaps (D.tr hq)

theorem stop_img (D : Osd E O A φ T r c) : E.stop O (c.map A) = ((c.through (Fa E O A)).map A).map E.inv := by
  rw [Rm.stop_eq D.img_tr]
  congr 1
  exact map_thr (D.acont.mono D.tr) D.clF fun q hq => ⟨fun h => h.2, fun h => ⟨D.tr hq, h⟩⟩

theorem disj (D : Osd E O A φ T r c) : Disjoint c.trace (Fa E O A) ↔ (c.map A).trace ⊆ E.room O := by
  rw [← Rm.disj_iff D.img_tr, (N7_4Fin.map_facts' (D.acont.mono D.tr)).2.2, disjoint_image_left]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [disjoint_left] at h ⊢; exact fun q hq h1 => h hq ⟨D.tr hq, h1⟩
  · rw [disjoint_left] at h ⊢; exact fun q hq h1 => h hq h1.2

theorem in_image (D : Osd E O A φ T r c) {v : Sph} (hv : v ∈ closure half) (h : v ∉ Fa E O A) : v ∈ (fun u => pt (φ u)) '' hd r := by
  have h1 : A v ∈ E.room O := by_contra fun h2 => h ⟨hv, D.amaps hv, h2⟩
  obtain ⟨u, hu, e⟩ := D.cover v hv h1
  exact ⟨u, hu, e.symm⟩

theorem im_closed (D : Osd E O A φ T r c) : IsClosed ((fun u => pt (φ u)) '' hd r) := by
  have h1 : (fun u => pt (φ u)) '' hd r = lft φ '' (pt '' hd r) := by rw [image_image]; rfl
  rw [h1]; exact ((hd_cp r).image_of_continuousOn D.lcont).isClosed

/-- The image of a curve in the window. -/
theorem img_T (D : Osd E O A φ T r c) {d : Curve} (hd' : d.trace ⊆ pt '' hd r) :
    ((d.map (lft φ)).map A).map E.inv = d.map T := by
  rw [N17_2Chart.map_map (hd_cp r) (isClosed_closure.isCompact) hd' D.lcont D.lmaps D.acont,
    N17_2Chart.map_map (hd_cp r) D.rm.img_compact hd' (D.acont.comp D.lcont D.lmaps) (fun q hq => by
      show A (lft φ q) ∈ _; rw [D.glue q hq]; exact ⟨_, D.tbase hq, rfl⟩) D.rm.inv_cont]
  refine N17_2Chart.map_congr hd' fun q hq => ?_
  show E.inv (A (lft φ q)) = T q
  rw [D.glue q hq, D.rm.inv_place (D.tbase hq)]

/-- The outside in the charts. -/
def Da (O : Region) (T : SphereMap) (r : ℝ) : Set Sph := pt '' hd r ∩ T ⁻¹' Oᶜ

theorem da_iff (D : Osd E O A φ T r c) {q : Sph} (hq : q ∈ pt '' hd r) : q ∈ Da O T r ↔ lft φ q ∈ Fa E O A := by
  have h1 : E.place (T q) ∈ E.room O ↔ T q ∈ O := mem_room D.rm (D.tbase hq)
  constructor
  · rintro ⟨-, h2⟩
    exact ⟨D.lmaps hq, D.amaps (D.lmaps hq), fun h3 => h2 (h1.1 (by rwa [D.glue q hq] at h3))⟩
  · rintro ⟨-, -, h2⟩
    exact ⟨hq, fun h3 => h2 (by rw [D.glue q hq]; exact h1.2 h3)⟩

/-- **The cut of one side**, read from a beginning which meets the outside. -/
theorem cut (D : Osd E O A φ T r c) (hT : ContinuousOn T (pt '' hd r)) (hO : IsOpen O) {d : Curve} (hd' : d.trace ⊆ pt '' hd r)
    (hp : (d.map (lft φ)).Prefix c) (hm : ¬ Disjoint d.trace (Da O T r)) :
    E.stop O (c.map A) = (d.through (Da O T r)).map T ∧ ¬ (c.map A).trace ⊆ E.room O := by
  have hcl : IsClosed (Da O T r) := hT.preimage_isClosed_of_isClosed (hd_cp r).isClosed hO.isClosed_compl
  have htr : (d.map (lft φ)).trace = lft φ '' d.trace := (N7_4Fin.map_facts' (D.lcont.mono hd')).2.2
  have hm' : ¬ Disjoint (d.map (lft φ)).trace (Fa E O A) := by
    obtain ⟨q, h1, h2⟩ := not_disjoint_iff.1 hm
    exact not_disjoint_iff.2 ⟨lft φ q, by rw [htr]; exact ⟨q, h1, rfl⟩, (D.da_iff (hd' h1)).1 h2⟩
  have hsub : (d.through (Da O T r)).trace ⊆ pt '' hd r := by
    refine Subset.trans ?_ hd'
    have h1 := N15_3G1Cut.firstTime_mem d (Da O T r)
    show (d.part 0 _).trace ⊆ _
    rw [N15_1.trace_part d le_rfl h1.1 h1.2]
    exact image_mono (Icc_subset_Icc le_rfl h1.2)
  refine ⟨?_, fun h => hm' ?_⟩
  · rw [D.stop_img, thr_prefix hp D.clF hm', map_thr (D.lcont.mono hd') hcl (fun q hq => D.da_iff (hd' hq)), D.img_T hsub]
  · obtain ⟨t, ht, e⟩ := hp
    refine (D.disj.2 h).mono_left ?_
    rw [← e, N15_1.trace_part c le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)

/-- **If one copy leaves the region, both stopped copies agree.** -/
theorem half_out (D : Osd E O A φ T r c) (D' : Osd E' O A' φ' T r c') (hT : ContinuousOn T (pt '' hd r)) (hO : IsOpen O) (hF : Follow φ φ' c c' r)
    (hm : ¬ (c.map A).trace ⊆ E.room O) : E.stop O (c.map A) = E'.stop O (c'.map A') ∧ ¬ (c'.map A').trace ⊆ E'.room O := by
  rw [← D.disj, not_disjoint_iff] at hm
  obtain ⟨_, ⟨s, hs, rfl⟩, hy⟩ := hm
  have hTc : IsCompact {s ∈ Icc (0:ℝ) 1 | c.run s ∈ Fa E O A} := isCompact_Icc.inter_right (D.clF.preimage (N17_2Window.continuous_run _))
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := hTc.exists_isLeast ⟨s, hs, hy⟩
  have hin : c.run '' Icc 0 σ ⊆ (fun u => pt (φ u)) '' hd r := by
    have h4 : ∀ v ∈ Ico 0 σ, c.run v ∈ (fun u => pt (φ u)) '' hd r := fun v hv =>
      D.in_image (D.tr ⟨v, ⟨hv.1, hv.2.le.trans h1.2⟩, rfl⟩) fun h5 => absurd (h3 ⟨⟨hv.1, hv.2.le.trans h1.2⟩, h5⟩) (not_le.2 hv.2)
    rcases h1.1.eq_or_lt with h5 | h5
    · rintro _ ⟨v, hv, rfl⟩
      rw [← h5] at hv
      rw [le_antisymm hv.2 hv.1, show c.run 0 = pt 0 from D.start]
      exact ⟨0, ⟨le_rfl, by rw [norm_zero]; exact D.r0.le⟩, congrArg pt D.zero⟩
    · have h6 : c.run '' closure (Ico 0 σ) ⊆ closure (c.run '' Ico 0 σ) := image_closure_subset_closure_image (N17_2Window.continuous_run c)
      rw [closure_Ico h5.ne] at h6
      refine h6.trans (closure_minimal ?_ D.im_closed)
      rintro _ ⟨v, hv, rfl⟩; exact h4 v hv
  obtain ⟨d, d1, -, d3, t', ht', d4⟩ := hF σ h1 hin
  have hp : (d.map (lft φ)).Prefix c := ⟨σ, h1, d3.symm⟩
  have hp' : (d.map (lft φ')).Prefix c' := ⟨t', ht', d4.symm⟩
  have hmd : ¬ Disjoint d.trace (Da O T r) := by
    have h5 : c.run σ ∈ (d.map (lft φ)).trace := by
      rw [d3, N15_1.trace_part c le_rfl h1.1 h1.2]; exact ⟨σ, ⟨h1.1, le_rfl⟩, rfl⟩
    rw [(N7_4Fin.map_facts' (D.lcont.mono d1)).2.2] at h5
    obtain ⟨q, hq, e⟩ := h5
    exact not_disjoint_iff.2 ⟨q, hq, (D.da_iff (d1 hq)).2 (e ▸ h2)⟩
  obtain ⟨a1, -⟩ := D.cut hT hO d1 hp hmd
  obtain ⟨b1, b2⟩ := D'.cut hT hO d1 hp' hmd
  exact ⟨a1.trans b1.symm, b2⟩

/-- **If no copy leaves the region, one image is a beginning of the other.** -/
theorem half_in (D : Osd E O A φ T r c) (D' : Osd E' O A' φ' T r c') (hF : Follow φ φ' c c' r)
    (hm : (c.map A).trace ⊆ E.room O) (hm' : (c'.map A').trace ⊆ E'.room O) :
    (E.stop O (c.map A)).Prefix (E'.stop O (c'.map A')) := by
  have hin : c.run '' Icc 0 1 ⊆ (fun u => pt (φ u)) '' hd r := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : c.run v ∈ c.trace := ⟨v, hv, rfl⟩
    exact D.in_image (D.tr h1) (disjoint_left.1 (D.disj.2 hm) h1)
  obtain ⟨d, d1, -, d3, t', ht', d4⟩ := hF 1 ⟨zero_le_one, le_rfl⟩ hin
  rw [N1_1.part_zero_one] at d3
  rw [D.rm.stop_in hm, D'.rm.stop_in hm', ← d3, D.img_T d1, ← D'.img_T d1, d4]
  have hc1 : ContinuousOn A' c'.trace := D'.acont.mono D'.tr
  obtain ⟨σ, hσ, -, h2⟩ := exists_run hc1
  rw [h2 t' ht']
  have hc2 : ContinuousOn E'.inv (c'.map A').trace := D'.rm.inv_cont.mono (hm'.trans Rm.sub_img)
  obtain ⟨σ', hσ', -, h3⟩ := exists_run hc2
  rw [h3 _ (hσ.maps ht')]
  exact ⟨_, hσ'.maps (hσ.maps ht'), rfl⟩

/-- **Agreement of the stopped copies.** -/
theorem agree (D : Osd E O A φ T r c) (D' : Osd E' O A' φ' T r c') (hT : ContinuousOn T (pt '' hd r)) (hO : IsOpen O) (hF : Follow φ φ' c c' r)
    (hF' : Follow φ' φ c' c r) : AgreeStop E E' O (c.map A) (c'.map A') := by
  by_cases hm : (c.map A).trace ⊆ E.room O
  · by_cases hm' : (c'.map A').trace ⊆ E'.room O
    · refine ⟨?_, iff_of_true hm hm'⟩
      have h1 := D.half_in D' hF hm hm'
      have h2 := D'.half_in D hF' hm' hm
      rcases (N1_1.Lc_nonneg (E.stop O (c.map A))).eq_or_lt with h3 | h3
      · rcases (N1_1.Lc_nonneg (E'.stop O (c'.map A'))).eq_or_lt with h4 | h4
        · -- two constant curves with the same start
          obtain ⟨t, ht, e⟩ := h1
          rw [← e]
          refine N17_2Chart.ofFun_congr (fun u => ?_) |>.trans (N7_4Fin.map_ident _)
          exact N10_9Fin.run_const h4.symm _ _
        · exact (N51_1Fin.Tre.prefix_antisymm h4 h2 h1).symm
      · exact N51_1Fin.Tre.prefix_antisymm h3 h1 h2
    · obtain ⟨-, h2⟩ := D'.half_out D hT hO hF' hm'
      exact absurd hm h2
  · obtain ⟨h1, h2⟩ := D.half_out D' hT hO hF hm
    exact ⟨h1, iff_of_false hm h2⟩

end Osd

/-! ### The step -/

theorem place_cont {a : Arrival} {z : ℂ} {x p : ℝ} (S : Slit a.stem z x a.port p) (s : Side) :
    ContinuousOn (a.place s) (closure half) ∧ MapsTo (a.place s) (closure half) (closure half) := by
  have h1 : Continuous fun y : Sph => translate (a.port s) (s.toRight y) := (N5_2.continuous_translate _).comp (cont_toRight s)
  have h2 : MapsTo (fun y : Sph => translate (a.port s) (s.toRight y)) (closure half) (closure half) := fun y hy =>
    map_mem_closure (f := fun y : Sph => translate (a.port s) (s.toRight y)) h1 hy fun q hq => by
      obtain ⟨v, hv, e⟩ := (toRight_half s q).2 hq
      show translate (a.port s) (s.toRight q) ∈ half
      rw [← e]
      refine ⟨v + (a.port s:ℂ), ?_, rfl⟩
      have hv' : 0 < v.im := hv
      show 0 < (v + (a.port s:ℂ)).im; simpa using hv'
  exact ⟨S.contF.comp h1.continuousOn h2, S.mapsTo.comp h2⟩

theorem target_cl {r : ℝ} (hr : 0 < r) : MapsTo (targetMap (-r)) (closure half) (closure half) := fun y hy =>
  map_mem_closure (N33_1Fin.continuous_targetMap (neg_ne_zero.2 hr.ne')) hy fun q hq => by
    obtain ⟨v, hv, rfl⟩ := hq
    have hv' : 0 < v.im := hv
    show targetMap (-r) (pt v) ∈ half
    rw [target_tm fun h => by rw [h] at hv'; simp at hv']
    exact ⟨_, tm_H hr hv, rfl⟩

/-- The chord in the slit. -/
theorem slt_facts {a : Arrival} (hw : 0 < a.width) {j : ℕ} (P : Plain (chd a j)) :
    (slt a j).trace ⊆ closure half ∧ (slt a j).start = pt 0 := by
  show (if j < a.turns then (chd a j).map (targetMap (-a.width)) else chd a j).trace ⊆ _ ∧
    (if j < a.turns then (chd a j).map (targetMap (-a.width)) else chd a j).start = _
  split_ifs
  · have hc : Continuous (targetMap (-a.width)) := N33_1Fin.continuous_targetMap (neg_ne_zero.2 hw.ne')
    obtain ⟨h1, -, h3⟩ := N7_4Fin.map_facts' (c := chd a j) (f := targetMap (-a.width)) hc.continuousOn
    refine ⟨?_, ?_⟩
    · rw [h3]; rintro _ ⟨q, hq, rfl⟩; exact target_cl hw (P.sub hq)
    · show ((chd a j).map _).run 0 = _
      rw [h1, show (chd a j).run 0 = pt 0 from P.start, target_tm (by
        intro h; exact hw.ne (by exact_mod_cast h))]
      simp [tm]
  · exact ⟨P.sub, P.start⟩

/-- One side of the step. -/
theorem osd_of {E : SharedEnd} {O : Region} {a : Arrival} {z : ℂ} {x p r : ℝ} {φ θ : ℂ → ℂ} {τ : ℂ → Sph} {j : ℕ} (hE : Rm E O)
    (S : Slit a.stem z x a.port p) (T : Sym φ θ) (hr : r ∈ Ioo (0:ℝ) 1) (hm : ∀ u ∈ ball (0:ℂ) 1, 0 ≤ u.im → τ u ∈ EndChart.base 2)
    (hg : ∀ u ∈ ball (0:ℂ) 1, 0 ≤ u.im → a.place a.chosen (pt (φ u)) = E.place (τ u))
    (hc : ∀ v ∈ closure half, a.place a.chosen v ∈ E.room O → ∃ u ∈ hd r, v = pt (φ u)) (P : Plain (chd a j)) :
    Osd E O (a.place a.chosen) φ (fun q => τ (value q)) r (slt a j) where
  rm := hE
  acont := (place_cont S _).1
  amaps := (place_cont S _).2
  tr := (slt_facts (width_pos' S) P).1
  start := (slt_facts (width_pos' S) P).2
  zero := T.zero
  lcont := lft_cont T.hol.continuousOn hr.2
  lmaps := by rintro _ ⟨u, hu, rfl⟩; exact N1_1.pt_mem_cl (T.up (hd_ball hr.2 hu) hu.1)
  glue := by rintro _ ⟨u, hu, rfl⟩; exact hg u (hd_ball hr.2 hu) hu.1
  tbase := by rintro _ ⟨u, hu, rfl⟩; exact hm u (hd_ball hr.2 hu) hu.1
  cover := hc
  r0 := hr.1

/-- **Agreement in the slits gives agreement of the stopped copies.** -/
theorem stopStep : StopStep := by
  intro E E' O a b φ θ φ' θ' τ j hC S S' M _ P P' hF
  obtain ⟨r, hr, c1, c2⟩ := M.cover
  obtain ⟨R, R'⟩ := Comp_rm hC
  have D := osd_of R S M.sym hr M.mem M.glue c1 P
  have D' := osd_of R' S' M.sym' hr M.mem M.glue' c2 P'
  refine D.agree D' ?_ hC.2.2.2.1 (hF r hr).1 (hF r hr).2
  rintro _ ⟨u, hu, rfl⟩
  have h1 : ContinuousWithinAt value (pt '' hd r) (pt u) := by
    have h2 : ContinuousAt value (pt u) := (OnePoint.continuousAt_coe).2 continuousAt_id
    exact h2.continuousWithinAt
  refine ContinuousWithinAt.comp (g := τ) (f := value) (t := {u | u ∈ ball (0:ℂ) 1 ∧ 0 ≤ u.im}) (M.cont _ ⟨hd_ball hr.2 hu, hu.1⟩) h1 ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨hd_ball hr.2 hv, hv.1⟩

end IGBlueprint.Lib.N63_6Fin
