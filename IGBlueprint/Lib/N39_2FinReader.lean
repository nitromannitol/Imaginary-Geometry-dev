import IGBlueprint.Lib.N39_2FinRdr
import IGBlueprint.Lib.N39_2FinWall
import IGBlueprint.Lib.N30_3FinAdvT

/-!
# Node 39.2: one reader for all domains

`readerStep : ReaderStep`. The readings are right in the plane (`right_plane`) and in every proper domain (`right_proper`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

theorem mv_of {O : Window} {c : ℝ} {x : ℂ × Patch} (h : x ∈ Dom O) : mv O c x = moveField O x.1 c x.2.h := ite_eq_left h

theorem ite_dec {α : Type} {p : Prop} {i j : Decidable p} (a b : α) : @ite α p i a b = @ite α p j a b := by
  congr

theorem cut_ite {e : PlaneRay} {S T : ℝ} {P : Prop} [Decidable P] {c : Curve} (h : T < S ↔ P) (hc : P → e.prefixTo T = c) :
    cut e S T = if P then (true, c) else (false, default) := by
  unfold cut
  by_cases hT : T < S
  · rw [ite_eq_left hT, ite_eq_left (h.1 hT), hc (h.1 hT)]
  · rw [ite_eq_right hT, ite_eq_right fun hP => hT (h.2 hP)]

section Plane

variable {F : WPField (sd 2).r → PlaneRay}

theorem right_plane (hF : PlaneVersion (sd 2) F) (θ T : ℝ) (z : ℂ) (W : Window) :
    ∀ᵐ g ∂plaw (sd 2), Right (θ * (sd 2).σ) T (z, ⟨W, restrictField W g⟩) True ((ray F θ z g).trace T)
      ((ray F θ z g).prefixTo T) := by
  have h1 : ∀ᵐ g ∂plaw (sd 2), ∀ a : Finset (ℕ × ℕ), Kp (cw a) T ((ray F θ z g).exitPath (cw a)) :=
    ae_all_iff.2 fun a => ae_kap_plane hF θ z (cw a) T
  filter_upwards [h1, ae_plane_local fl2 graph2 hF θ z, ae_ray fl2 hF θ z] with g h1 h2 h3
  refine ⟨fun j hP hD => ?_, fun _ => N26_3Fin.compact_trace h3.full.st T,
    fun _ => connected_trace (h3.full.can.2 T).1.1 h3.cont T, mem_insert _ _⟩
  have hW : ∀ w ∈ points (cw j.2), w + z ∈ points W := fun w hw => hD w (subset_closure hw)
  have e1 : reduceField (sd 2).r (mv (cw j.2) (θ * (sd 2).σ) (z, ⟨W, restrictField W g⟩)) =
      (nf (sd 2).r z (θ * (sd 2).σ) g).part (cw j.2) := by
    rw [part_nf (N21_2.seed_r_pos (good fl2)), mv_of hD]
    exact congrArg _ (N29_11Fin.move_restrict (V := ⊤) le_top le_top (maps_top z) hW g)
  have e2 : cdv (θ * (sd 2).σ) T j (z, ⟨W, restrictField W g⟩) =
      cut (ray F θ z g) ((ray F θ z g).exitTime (cw j.1)) T := by
    unfold cdv
    rw [e1, h2 _ _ hP]
    exact h1 j.1 _ _ (h3.full.can.2 _).1 rfl
  rw [e2]
  have hl := h3.full.lv (cw j.1) hP.1 hP.2.2.2.1.1
  have key : T < (ray F θ z g).exitTime (cw j.1) ↔ True ∧ (ray F θ z g).trace T ⊆ points (cw j.1) := by
    refine ⟨fun hT => ⟨trivial, ?_⟩, fun h => ?_⟩
    · rintro _ (rfl | ⟨s, hs, rfl⟩)
      · exact hP.1
      · exact hl.2 s (lt_of_le_of_lt hs hT)
    · by_contra hc
      exact hl.1 (h.2 (mem_insert_of_mem _ ⟨_, not_lt.1 hc, rfl⟩))
  exact (cut_ite key fun _ => rfl).trans (ite_dec _ _)

end Plane

section Proper

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ}

/-- The clock of a ray at a live time. -/
theorem clock_facts {z : ℂ} {γ : Ray} {T : ℝ} (hg : Rg (sd 2) (around U z) γ) :
    IsCompact ((Ray.atClock (around U z) γ T).trace T) ∧ IsConnected ((Ray.atClock (around U z) γ T).trace T) ∧
      (Ray.front U z γ T).finiteTrace = (· + z) '' (Ray.atClock (around U z) γ T).trace T := by
  set i := sInf {n | T ≤ Ray.endTime (around U z) γ n} with hi
  have e : (Ray.atClock (around U z) γ T).trace T = (γ i).trace T := by
    have h1 : ∀ s ≤ T, (Ray.atClock (around U z) γ T).η s = (γ i).η s := fun s hs => by
      show (γ i).η (min T s) = _
      rw [min_eq_right hs]
    show insert 0 _ = insert 0 _
    congr 1
    exact image_congr fun s hs => h1 s hs
  rw [e]
  exact ⟨(hg.adm i).compact_trace T, connected_trace (hg.adm i).tendsto (hg.adm i).continuous_η T,
    N30_3FinAdv.front_eq hg T⟩

/-- The stopped ray and the clock. -/
theorem stop_clock {z : ℂ} {γ : Ray} {T : ℝ} (hg : Rg (sd 2) (around U z) γ) (hf : Fine (around U z) γ) {W : Window}
    (hW : exitWindow W (around U z)) :
    (T < (Ray.stop (around U z) W γ).exitTime W ↔ Ray.live (around U z) γ T ∧
      (Ray.atClock (around U z) γ T).trace T ⊆ points W) ∧
    (T < (Ray.stop (around U z) W γ).exitTime W →
      (Ray.stop (around U z) W γ).prefixTo T = (Ray.atClock (around U z) γ T).prefixTo T) := by
  set V := around U z
  obtain ⟨n, -, hn, hs, hx⟩ := hg.level hW.1 hW.2.2 0
  have hNl := (hg.adm n).leaves
  have hNout : (γ n).η ((γ n).exitTime (exhauster V n)) ∉ points W := fun h1 => hNl.1 (hn h1)
  have hle : (γ n).exitTime W ≤ Ray.endTime V γ n := N22_1Fin.exitTime_le hW.1 (hg.adm n).tendsto hNout
  have hlive : T < (Ray.stop V W γ).exitTime W → Ray.live V γ T := fun h => ⟨n, by rw [hx] at h; exact h.le.trans hle⟩
  have hkey : ∀ h : Ray.live V γ T, (Ray.atClock V γ T).trace T ⊆ points W ↔ T < (Ray.stop V W γ).exitTime W := fun h => by
    rw [N30_3FinAdv.xt_eq hg hW, ← N30_3FinAdv.seen_sub_iff hg hW h, (clock_facts hg).2.2,
      image_subset_image_iff (add_left_injective z)]
  refine ⟨⟨fun h => ⟨hlive h, (hkey (hlive h)).2 h⟩, fun h => (hkey h.1).1 h.2⟩, fun h => prefix_congr fun s hs' => ?_⟩
  obtain ⟨a, -, -, h3⟩ := front_level hg hf (hlive h)
  have h4 : s ≤ (γ n).exitTime W := by rw [← hx]; exact hs'.trans h.le
  have h5 : posAt V γ s = (γ n).η s := (hf.walks.read (h4.trans hle)).2
  have hi : T ≤ Ray.endTime V γ (sInf {n | T ≤ Ray.endTime V γ n}) := N30_1SelectedCut.selected_level_live (hlive h)
  have h6 : posAt V γ s = (γ (sInf {n | T ≤ Ray.endTime V γ n})).η s := (hf.walks.read (hs'.trans hi)).2
  have e1 : (Ray.stop V W γ).η s = (γ n).η s := by
    rw [hs]
    show (γ n).η (min ((γ n).exitTime W) s) = _
    rw [min_eq_right h4]
  have e2 : (Ray.atClock V γ T).η s = (γ (sInf {n | T ≤ Ray.endTime V γ n})).η s := by
    show (γ _).η (min T s) = _
    rw [min_eq_right hs']
  rw [e1, e2, ← h5, ← h6]

theorem right_proper (hm : properMean U m) {h : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m)) {z : ℂ} {θ : ℝ} (T : ℝ)
    {γ : Ω → Ray} (hs : RaySample (.proper U m) (sd 2) P z θ h γ) {W : Window} (hWU : W ≤ U) :
    ∀ᵐ x ∂P, Right (θ * (sd 2).σ) T (z, ⟨W, restrictField W (h x)⟩) (Ray.live (around U z) (γ x) T)
        ((Ray.atClock (around U z) (γ x) T).trace T) ((Ray.atClock (around U z) (γ x) T).prefixTo T) ∧
      (Ray.front U z (γ x) T).finiteTrace = (· + z) '' (Ray.atClock (around U z) (γ x) T).trace T := by
  obtain ⟨hU, hUt, hUc, hmh⟩ := hm
  have hS : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd 2).σ) (h x)))
      (maximal (sd 2) (around U z) fun w => m (w + z) + θ * (sd 2).σ) := by
    have h1 := hs.2.2
    dsimp only at h1
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
    exact h1
  have h1 := N29_11Fin.proper_sample fl2 graph2
    (N30_2Around.properData_around (θ * (sd 2).σ) hU hUt hUc hmh hs.1) hS
  have h2 := ae_kap_proper graph2 z θ hU hmh T
  rw [← hh.2] at h2
  filter_upwards [h1, ae_of_ae_map hh.1 h2] with x ⟨hg, hf, h3⟩ h4
  obtain ⟨c1, c2, c3⟩ := clock_facts (T := T) hg
  refine ⟨⟨fun j hP hD => ?_, fun _ => c1, fun _ => c2, mem_insert _ _⟩, c3⟩
  have hW : ∀ w ∈ points (cw j.2), w + z ∈ points W := fun w hw => hD w (subset_closure hw)
  have hI : insideCompactly (cw j.2) (around U z) :=
    ⟨compact_cw j.2, fun w hw => N25_1Fin.mem_around.2 (hWU (hD w hw))⟩
  have hO : exitWindow (cw j.1) (around U z) := ⟨hP.1, hP.2.1, hP.2.2.2.1.1,
    hP.2.2.2.1.2.trans (subset_closure.trans hI.2)⟩
  have e1 : mv (cw j.2) (θ * (sd 2).σ) (z, ⟨W, restrictField W (h x)⟩) =
      restrictField (cw j.2) (moveField (around U z) z (θ * (sd 2).σ) (h x)) := by
    rw [mv_of hD]
    exact N29_11Fin.move_restrict hWU (subset_closure.trans hI.2) around_maps hW (h x)
  obtain ⟨s1, s2⟩ := stop_clock (T := T) hg hf hO
  have e2 : cdv (θ * (sd 2).σ) T j (z, ⟨W, restrictField W (h x)⟩) =
      cut (Ray.stop (around U z) (cw j.1) (γ x)) ((Ray.stop (around U z) (cw j.1) (γ x)).exitTime (cw j.1)) T := by
    unfold cdv
    rw [e1]
    exact h4 _ _ hP hI _ _ ((hg.adm_stop hO.1 hO.2.2).geometricTo_le le_rfl) (h3 _ _ hP hI).symm
  rw [e2]
  exact cut_ite s1 fun h => s2 (s1.2 h)

end Proper

theorem fork_union (Y : Fork) : Y.union = ⋃ i, (Y i).finiteTrace := by
  ext v
  simp only [mem_iUnion, Fin.exists_fin_two]
  exact Iff.rfl

theorem rdr_mod (a : Fin 2 → ℝ) (T : ℝ) (z : ℂ) (W : Window) (h h' : Fld W)
    (he : reduceField (sd 2).r h = reduceField (sd 2).r h') : rdr a T (z, ⟨W, h⟩) = rdr a T (z, ⟨W, h'⟩) := by
  obtain ⟨m, rfl⟩ := N21_2Fin.reduce_eq_iff.1 he
  have hD : ∀ O, ((z, ⟨W, h⟩) : ℂ × Patch) ∈ Dom O ↔ ((z, ⟨W, shift h (m * (sd 2).r)⟩) : ℂ × Patch) ∈ Dom O := fun O => Iff.rfl
  have hc : ∀ c j, cdv c T j (z, ⟨W, h⟩) = cdv c T j (z, ⟨W, shift h (m * (sd 2).r)⟩) := fun c j => by
    unfold cdv
    congr 2
    by_cases hd : ((z, ⟨W, h⟩) : ℂ × Patch) ∈ Dom (cw j.2)
    · have hW : ∀ w ∈ points (cw j.2), w + z ∈ points W := fun w hw => hd w (subset_closure hw)
      rw [mv_of hd, mv_of ((hD _).1 hd), ← reduce_shift_int (sd 2).r (moveField (cw j.2) z c h) m]
      congr 1
      refine N25_2.fld_ext fun φ => ?_
      rw [N25_2Pin.shift_apply]
      show _ = moveField (cw j.2) z c (shift h (m * (sd 2).r)) φ
      rw [moveField_apply hW, moveField_apply hW, N25_2Pin.shift_apply, mass_bk]
      ring
    · unfold mv; rw [ite_eq_right hd, ite_eq_right fun h1 => hd ((hD _).2 h1)]
  have hA : ∀ n, ((z, ⟨W, h⟩) : ℂ × Patch) ∈ okn a T n ↔ ((z, ⟨W, shift h (m * (sd 2).r)⟩) : ℂ × Patch) ∈ okn a T n :=
    fun n => forall_congr' fun i => and_congr_right fun _ => and_congr (hD _) (by rw [hc])
  have hf : ∀ n, forkn a T n (z, ⟨W, h⟩) = forkn a T n (z, ⟨W, shift h (m * (sd 2).r)⟩) := fun n => funext fun i => by
    unfold forkn; rw [hc]
  unfold rdr
  simp only [hA, hf]

/-- **Step 1: one reader for all domains.** -/
theorem readerStep : ReaderStep := by
  intro a T
  refine ⟨rdr a T, measurable_rdr a T, rdr_off a T, ?_, ?_, fun z W h h' he => rdr_mod a T z W h h' he⟩
  · intro U W hWU z hz m hm Ω _ P h γ hS
    obtain ⟨-, -, -, hlaw, hrs⟩ := hS
    rw [show (Background.proper U m).law = gffLaw U m from ite_eq_right hm.2.1] at hlaw
    filter_upwards [ae_all_iff.2 fun i => right_proper hm hlaw T (hrs i) hWU] with x hx
    rw [rdr_eq fun i => (hx i).1]
    have e : (uf U T z (γ x)).union = ⋃ i, (· + z) '' (Ray.atClock (around U z) (γ x i) T).trace T := by
      rw [fork_union]; exact iUnion_congr fun i => (hx i).2
    rw [e]
    exact ite_dec _ _
  · intro F hF z W
    filter_upwards [ae_all_iff.2 fun i => right_plane hF (a i) T z W, ae_all_iff.2 fun i => ae_ray fl2 hF (a i) z] with g hg hn
    rw [rdr_eq hg]
    have e : (pf F a T z g).union = ⋃ i, (· + z) '' (ray F (a i) z g).trace T := by
      rw [fork_union]
      refine iUnion_congr fun i => ?_
      show (((ray F (a i) z g).prefixTo T).map (translate z)).finiteTrace = _
      rw [finiteTrace_tr, N26_1Fin.finiteTrace_prefix ((hn i).full.can.2 T).1]
    rw [e]
    by_cases hs : (⋃ i, (· + z) '' (ray F (a i) z g).trace T) ⊆ points W
    · exact (ite_eq_left ⟨fun _ => trivial, hs⟩).trans (ite_eq_left hs).symm
    · exact (ite_eq_right fun h => hs h.2).trans (ite_eq_right hs).symm

end IGBlueprint.Lib.N39_2Fin
