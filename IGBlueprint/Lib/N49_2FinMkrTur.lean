import IGBlueprint.Lib.N49_2FinMkrCst

/-!
# Node 49.2: the word of a cut of the branch and the word of the new branch

The text of `N49_1FinTur` and `N49_1FinRst` for the word `fw s K w p`. `mr s c`: turn the path by `c` and keep only the mark of the root.
`ker_fw`: the image of the kernel at the word of a cut. `rest_pathR`, `rest_lawR`: under this kernel the turned field, moved to the
half-plane, has the law of the plain half-plane, and the plain branch read from it is the turned path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin.Rad (cw rcw tc cc mk mk' mk'_eq measurable_mk' mkQ measurable_mkQ past_mk mk_V cont_mk live_one legal_cw live_cw ordered_rcw live_rcw Turns kernel_image rot meas_rot turns_mk Rd ae_rd Tp Hst)
open IGBlueprint.Lib.N49_1Fin (cq ow ow_eq ordered_ow sum_ow harm_ow harm_turn tw rot_zero nf hF hFm meas_hFm sn_eq hF_dtf al_mem)

variable {K w c q μ β : ℝ} {s : Side} {p : ℕ → ℝ} {r : Radial}

/-- The path with the mark of the root only. -/
def sel (s : Side) (r : Radial) : Radial := ⟨r.W, fun _ => r.V (ix s), r.life⟩

theorem sel_cont (h : r ∈ Cset) : sel s r ∈ Cset := ⟨h.1, fun _ => h.2 _⟩

/-- Turn by `c` and keep the mark of the root. -/
def mr (s : Side) (c : ℝ) (r : Radial) : Radial := if r ∈ Cset then mk c (sel s r) else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

theorem mr_eq (h : r ∈ Cset) : mr s c r = mk c (sel s r) := ite_eq_left h

theorem measurable_mr (s : Side) (c : ℝ) : Measurable (mr s c) := by
  refine N35_2Fin.measurable_of_mem (fun t => ?_) (fun i t => ?_) ?_ fun r => ?_
  · have : (fun x => (mr s c x).W t) = fun x => if x ∈ Cset then x.W t + c else 0 := by
      funext x; unfold mr; split_ifs <;> rfl
    rw [this]; exact ((N35_2Fin.measurable_W t).add_const _).ite measurableSet_Cset measurable_const
  · have : (fun x => (mr s c x).V i t) = fun x => if x ∈ Cset then (if i = 0 then x.V (ix s) t + (c - 2 * π) else 0) else 0 := by
      funext x; unfold mr; split_ifs with h h' <;> first | rfl | (subst h'; rfl) | exact congrFun (mk_V h') t
    rw [this]
    refine Measurable.ite measurableSet_Cset ?_ measurable_const
    split_ifs
    · exact (N35_2Fin.measurable_V _ t).add_const _
    · exact measurable_const
  · have : (fun x => (mr s c x).life) = fun x => if x ∈ Cset then x.life else ⊤ := by
      funext x; unfold mr; split_ifs <;> rfl
    rw [this]; exact OneUnique.measurable_life.ite measurableSet_Cset measurable_const
  · unfold mr
    split_ifs with h
    · exact cont_mk (sel_cont h)
    · exact ⟨continuous_const, fun _ => continuous_const⟩

/-- The mark of the root in the past. -/
def selQ (s : Side) (z : Hst) : Hst := (z.1, fun _ => z.2.1 (ix s), z.2.2)

theorem measurable_selQ (s : Side) : Measurable (selQ s) :=
  measurable_fst.prodMk ((measurable_pi_iff.2 fun _ => (measurable_pi_apply (ix s)).comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem past_mr (h : r ∈ Cset) (t : ℝ≥0) : (mr s c r).past t = mkQ c (selQ s (r.past t)) := by rw [mr_eq h, past_mk]; rfl

theorem fw_gap (h : (fw s K w p).ordered) : p (ix s) - w ∈ Icc 0 (2 * π) := by
  have := h.2 (fi s K w p); rwa [gap_fi] at this

theorem gap_mr (i : (ow w (p (ix s)) c K).Idx) : (mk c (sel s r)).gap (ow w (p (ix s)) c K) i = gq (ix s) r := by
  have : i = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst this
  funext t
  show r.V (ix s) t + (c - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - (r.W t + c) = r.V (ix s) t - r.W t
  push_cast; ring

theorem force_mr (t : ℝ≥0) : ∑ i, (ow w (p (ix s)) c K).ρ i * cotInt ((mk c (sel s r)).gap (ow w (p (ix s)) c K) i) t =
    ∑ i, (fw s K w p).ρ i * cotInt (r.gap (fw s K w p) i) t := by
  rw [sum_ow, sum_fw s K w p (fun i => cotInt (r.gap (fw s K w p) i) t), gap_mr, gap_path]
  rfl

theorem solves_mr (hK : 4 < K) {B : Angle} (h : r.solves q μ (fw s K w p) B) : (mk c (sel s r)).solves q μ (ow w (p (ix s)) c K) B := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hc := cont_mk (θ := c) (sel_cont (s := s) (r := r) ⟨h1, h2⟩)
  refine ⟨⟨hc.1, hc.2, fun i hi => mk_V (by have : 1 ≤ i := hi; omega), fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨congrArg (· + c) h6, fun i => ?_⟩
    show (if i = 0 then r.V (ix s) t + _ else _) = if i = 0 then r.V (ix s) _ + _ else _
    rw [h7 (ix s)]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    rw [atCut_fw] at h6 h7
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · exact ordered_ow (c := c) (fw_gap h6)
    · exact iff_of_false (live_one hK _ _) fun he => live_fw hK _ _ (h7.2 he)
    · have := (h8 (fi s K w p)).1
      rw [gap_path] at this
      rw [gap_mr]; exact this
    · have hi : i = ⟨0, by simp [ow, CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) _ _
      have := (h8 (fi s K w p)).2
      rw [gap_path, show (fw s K w p).v (fi s K w p) = p (ix s) by cases s <;> rfl] at this
      rw [gap_mr]
      subst hi
      show r.V (ix s) t + (c - 2 * π) = p (ix s) + (c - 2 * π) + _
      rw [show r.V (ix s) t = p (ix s) + _ from this]; ring
    · rw [force_mr]
      show r.W t + c = w + c + _ + _ - _
      rw [h10]
      show w + _ + _ - _ + c = _
      ring

theorem radial_mr (hq : 0 < q) (hK : 4 < K) (h : (fw s K w p).ordered) :
    radial q μ (ow w (p (ix s)) c K) = (radial q μ (fw s K w p)).map (mr s c) := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq h (live_fw hK _ _)
  refine N21_1Pair.radialLaw_unique hq (N40_2Rep.radial_spec hq (ordered_ow (fw_gap h))) ⟨⟨_, _, P⟩, F, mr s c ∘ X, _, ⟨hP,
    (measurable_mr s c).comp hX, hB, fun t => ?_, ?_⟩, ((measurable_mr s c).comp hX).aemeasurable, ?_⟩
  · have : (fun ω => (mr s c (X ω)).past t) = (mkQ c ∘ selQ s) ∘ fun ω => (X ω).past t := by
      funext ω; rw [past_mr (hXc ω)]; rfl
    show Measurable[F t] (fun ω => (mr s c (X ω)).past t)
    rw [this]; exact ((measurable_mkQ c).comp (measurable_selQ s)).comp (hA t)
  · filter_upwards [hs] with ω hω
    show (mr s c (X ω)).solves _ _ _ _
    rw [mr_eq (hXc ω)]; exact solves_mr hK hω
  · rw [← hL, Measure.map_map (measurable_mr s c) hX]

theorem turns_mr (hq : 0 < q) (hK : 4 < K) (h : (fw s K w p).ordered) : Turns q β c (fw s K w p) (ow w (p (ix s)) c K) (mr s c) :=
  ⟨measurable_mr s c, radial_mr hq hK h, fun r hr t => by
      rw [mr_eq hr]; unfold Radial.innovation
      rw [force_mr]
      show (r.W t + c - (w + c) + _) / _ - _ = (r.W t - w + _) / _ - _
      ring,
    fun r hr t w => by rw [mr_eq hr, N36_2Fin.Rad.poisson_mk]; rfl, fun r hr => by rw [mr_eq hr]; rfl⟩

/-- **The kernel at the word of a cut**, turned such that the mark of the root is at `2π`. -/
theorem ker_fw (hK : 4 < K) (ho : (fw s K w p).ordered) :
    diskK K 0 (cc K) (rcw 0 ((w + (2*π - p (ix s))) / 2) K) =
      (diskK K 0 (cq K) (fw s K w p)).map fun x => (mr s (2*π - p (ix s)) x.1, nf K (2*π - p (ix s)) x.2) := by
  have hK0 : 0 < K := by linarith
  rw [← ow_eq]
  exact kernel_image hK0 ho (live_fw hK _ _) (ordered_ow (fw_gap ho)) (by rw [ow_eq]; exact live_rcw hK) (turns_mr hK0 hK ho)
    fun z _ => by rw [harm_fw _ _ _ 0 0]; exact harm_turn hK z

theorem cont_fw (hK : 4 < K) (ho : (fw s K w p).ordered) (C : ℝ) : ∀ᵐ x ∂diskK K 0 C (fw s K w p), x.1 ∈ Cset := by
  have hK0 : 0 < K := by linarith
  have h3 := ((N35_2Fin.diskK_spec K 0 C hK0).2 _ ho).1.1
  have h4 := RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 ho
  rw [← h3] at h4
  exact ae_of_ae_map measurable_fst.aemeasurable h4

/-- **The path after the cut.** -/
theorem rest_pathR (hK : 4 < K) (ho : (fw s K w p).ordered) (h : p (ix s) - w ∈ Ioo 0 (2*π)) :
    ∀ᵐ x ∂diskK K 0 (cq K) (fw s K w p), let c := 2*π - p (ix s)
      let r' := IGBlueprint.jointDisk K 0 ((tc K ((w + c) / 2), cw ((w + c) / 2) K), nf K c x.2)
      r' ∈ Cset ∧ x.1 ∈ Cset ∧ ∀ t, r'.W t = x.1.W t + c ∧ r'.V 1 t = x.1.V (ix s) t + c := by
  have h1 := ae_rd (θ := 0) hK (al_mem h)
  rw [ker_fw hK ho] at h1
  have hm : Measurable fun x : DiskPair => (mr s (2*π - p (ix s)) x.1, nf K (2*π - p (ix s)) x.2) :=
    ((measurable_mr s _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, cont_fw hK ho (cq K)] with x h2 h3
  have e : Tp K ((0, (w + (2*π - p (ix s))) / 2), nf K (2*π - p (ix s)) x.2) =
      IGBlueprint.jointDisk K 0 ((tc K ((w + (2*π - p (ix s))) / 2), cw ((w + (2*π - p (ix s))) / 2) K), nf K (2*π - p (ix s)) x.2) := by
    show IGBlueprint.jointDisk K 0 (_, rot 0 (-(chi K * 0)) _) = _
    rw [rot_zero _ rfl (by ring)]
  refine ⟨e ▸ h2.1, h3, fun t => ?_⟩
  obtain ⟨h4, h5⟩ := h2.all t
  rw [mr_eq h3] at h4 h5
  rw [← e]
  have h4 : x.1.W t + (2*π - p (ix s)) = (Tp K ((0, (w + (2*π - p (ix s))) / 2), nf K (2*π - p (ix s)) x.2)).W t + 0 := h4
  have h5 : x.1.V (ix s) t + ((2*π - p (ix s)) - 2*π) =
    (Tp K ((0, (w + (2*π - p (ix s))) / 2), nf K (2*π - p (ix s)) x.2)).V 1 t + (0 - 2*π) := h5
  constructor <;> linarith

/-- **The field after the cut.** -/
theorem rest_lawR (h35 : Open35_3) (hK : 4 < K) (ho : (fw s K w p).ordered) (h : p (ix s) - w ∈ Ioo 0 (2*π)) {y : ℂ} (hy : y ∈ H)
    (ha : y.arg = (w + (2*π - p (ix s))) / 2) :
    (diskK K 0 (cq K) (fw s K w p)).map (fun x => hF K y (nf K (2*π - p (ix s)) x.2)) = J K := by
  have ho' : (tw w w (p (ix s)) (w + 2*π) K).ordered := by
    have g0 : (tw w w (p (ix s)) (w + 2*π) K).gap ⟨0, by simp [tw]⟩ = 0 := by
      show w + 2*π*((0:ℤ):ℝ) - w = 0; push_cast; ring
    have g1 : (tw w w (p (ix s)) (w + 2*π) K).gap ⟨1, by simp [tw]⟩ = p (ix s) - w := by
      show p (ix s) + 2*π*((0:ℤ):ℝ) - w = _; push_cast; ring
    have g2 : (tw w w (p (ix s)) (w + 2*π) K).gap ⟨2, by simp [tw]⟩ = 2*π := by
      show w + 2*π + 2*π*((0:ℤ):ℝ) - w = _; push_cast; ring
    have hp := Real.pi_pos
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [tw, List.length_cons, List.length_nil] at hi hj
      have hij : i ≤ j := hij
      interval_cases i <;> interval_cases j <;> first | omega | (simp only [g0, g1, g2]; linarith [h.1, h.2])
    · rintro ⟨i, hi⟩
      simp only [tw, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp only [g0, g1, g2] <;> constructor <;> linarith [h.1, h.2]
  have h1 := N49_1Fin.rest_law h35 hK ho' h hy ha
  have hn : ∀ c, Measurable fun x : DiskPair => nf K c x.2 := fun c => (meas_rot _ _).comp measurable_snd
  have hh : Measurable (hF K y) := by
    have h1 := (meas_hFm K).comp (measurable_prodMk_right (y := y))
    have : hF K y = hFm K ∘ fun x => (x, y) := by funext x; show _ = hF K (N49_1Fin.sn y) x; rw [sn_eq hy]
    rw [this]; exact h1
  have a1 : (diskK K 0 (cq K) (fw s K w p)).map (fun x => nf K (2*π - p (ix s)) x.2) =
      (diskK K 0 (cq K) (tw w w (p (ix s)) (w + 2*π) K)).map (fun x => nf K (2*π - p (ix s)) x.2) := by
    have b1 := congrArg (Measure.map Prod.snd) ((ker_fw hK ho).symm.trans (N49_1Fin.ker_tw hK ho' h))
    have b2 : Measurable fun x : DiskPair => (mr s (2*π - p (ix s)) x.1, nf K (2*π - p (ix s)) x.2) :=
      ((measurable_mr s _).comp measurable_fst).prodMk (hn _)
    have b3 : Measurable fun x : DiskPair => (mk' (2*π - p (ix s)) x.1, nf K (2*π - p (ix s)) x.2) :=
      ((measurable_mk' _).comp measurable_fst).prodMk (hn _)
    rw [Measure.map_map measurable_snd b2, Measure.map_map measurable_snd b3] at b1
    exact b1
  rw [show (fun x : DiskPair => hF K y (nf K (2*π - p (ix s)) x.2)) = hF K y ∘ fun x : DiskPair => nf K (2*π - p (ix s)) x.2 from rfl,
    ← Measure.map_map hh (hn _)] at h1 ⊢
  rw [a1]; exact h1

end IGBlueprint.Lib.N49_2Fin
