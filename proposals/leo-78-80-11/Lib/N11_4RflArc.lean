import IGBlueprint.Lib.N11_4RflPath
import IGBlueprint.Lib.S2_N11_4FreeModel
import IGBlueprint.Lib.S2_N11_4ProtectedStroke

/-!
# Node 11.4, `FlankStep`: the flanks of a chord in the coordinates of the box

The clauses `wall`, `arc` and `sub` of `FlankFacts`. The shields sit deeper than the box by `lag J`, which is
between `0` and `L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rfl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
  IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Fre

local notation "I" => unitInterval

/-! ### The shift -/

/-- How much deeper the shields sit than the box. -/
def lag (J : Junction) : ℝ := (((max J.a J.b : ℕ) : ℝ) - J.a) * J.L

theorem lag_mem {J : Junction} (h : J.OK) : 0 ≤ lag J ∧ lag J ≤ J.L := by
  have hL := h.pos
  have h1 : (J.a : ℝ) ≤ ((max J.a J.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have h2 : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le h.small.1 h.small.2.1
  have h3 : (0 : ℝ) ≤ J.a := Nat.cast_nonneg _
  unfold lag
  constructor
  · exact mul_nonneg (by linarith) hL.le
  · nlinarith

theorem shiftH_eq (J : Junction) (q : Sph) : shiftH J q = dilation (Real.exp (J.e.sign * lag J)) q := rfl

theorem shift_near (J : Junction) (q : Sph) (r : ℝ) : shiftH J q ∈ J.e.near r ↔ q ∈ J.e.near (r - lag J) := by
  have h := zoom_mem_near J.e (-lag J) r q
  rw [show -(J.e.sign * -lag J) = J.e.sign * lag J by ring, show -lag J + r = r - lag J by ring] at h
  exact h

theorem shift_half (J : Junction) (q : Sph) : shiftH J q ∈ half ↔ q ∈ half := dilationHomeo_mem_half (Real.exp_pos _) q

theorem shift_closure {J : Junction} {q : Sph} (h : q ∈ closure half) : shiftH J q ∈ closure half :=
  closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact (shift_half J z).2 hz)
    (image_closure_subset_closure_image (shiftH J).continuous (mem_image_of_mem _ h))

theorem shift_end (J : Junction) : shiftH J (J.e.turn (pt 0)) = J.e.turn (pt 0) := by
  cases h : J.e
  · exact dilationHomeo_zero _
  · show shiftH J (exchange (pt 0)) = exchange (pt 0)
    rw [N17_2Ends.exchange_pt_zero]
    exact dilationHomeo_pole _

/-- From the coordinates of the shields to those of the box: the two zooms of a chord. -/
theorem shift_zm (J : Junction) (D : ℝ) (q : Sph) :
    shiftH J (zm J.e (J.deep D) q) = zm J.e (D + J.a * J.L) q := by
  show dilation (Real.exp (J.e.sign * lag J)) (dilation (Real.exp (-(J.e.sign * J.deep D))) q) = _
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((Real.exp (J.e.sign * lag J) : ℂ) * ((Real.exp (-(J.e.sign * J.deep D)) : ℂ) * w)) =
      pt ((Real.exp (-(J.e.sign * (D + J.a * J.L))) : ℂ) * w)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 4
    unfold lag Junction.deep
    ring

/-! ### The flank and its near part as images of one path -/

variable {J : Junction} {x : DepChord}

/-- The flank on the side `t`, from the end, in the coordinates of the shields. -/
def fp (J : Junction) (x : DepChord) (t : Side) : ℝ → Sph := pth J.e (J.deep x.D) (x.c t).run

theorem fp_cont (J : Junction) (x : DepChord) (t : Side) : ContinuousOn (fp J x t) I :=
  pth_cont _ _ (N11_3Fin.run_cont _)

theorem flk_eq (J : Junction) (x : DepChord) (t : Side) : flk J x t = shiftH J '' (fp J x t '' I) := by
  have h : ∀ q, depShift J .redraw x q = zm J.e (x.D + J.a * J.L) q := fun _ => rfl
  ext q
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨_, ⟨if J.e = .bottom then u else 1 - u, ?_, rfl⟩, ?_⟩
    · split_ifs
      · exact hu
      · exact flip_mem hu
    · rw [h, ← shift_zm]
      unfold fp pth
      split_ifs
      · rfl
      · rw [sub_sub_cancel]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(x.c t).run (if J.e = .bottom then u else 1 - u), ⟨_, ?_, rfl⟩, ?_⟩
    · split_ifs
      · exact hu
      · exact flip_mem hu
    · rw [h, ← shift_zm]
      rfl

theorem bar_eq (J : Junction) (x : DepChord) (t : Side) : ∃ τ ∈ I,
    bar J (x.key J) t = shiftH J '' (fp J x t '' Icc 0 τ) ∧
    (τ < 1 → fp J x t τ ∉ J.e.near (-(20 * J.L))) := by
  have hF := fp_cont J x t
  obtain ⟨τ, hτ, -, h2, h3⟩ := seg_through hF I0 I1 (N14_1.isClosed_atLevel (J.e.sign * -(20 * J.L)))
  simp only [sub_zero, one_mul, zero_add] at h2 h3
  refine ⟨τ, hτ, ?_, fun h => level_not_near (h2 h)⟩
  show shiftH J '' ((J.e.outward (zoomEnd J.e (J.deep x.D) (x.c t))).through _).trace = _
  rw [outward_zoom]
  have h3' : ((seg (pth J.e (J.deep x.D) (x.c t).run) 0 1).through (extendedLevel J.e (-(20 * J.L)))).trace =
      fp J x t '' Icc 0 τ := by
    rw [show (seg (pth J.e (J.deep x.D) (x.c t).run) 0 1).through (extendedLevel J.e (-(20 * J.L))) = _ from h3,
      seg_trace hF I0 hτ, uIcc_of_le hτ.1]
  rw [h3']

theorem bar_sub (J : Junction) (x : DepChord) (t : Side) : bar J (x.key J) t ⊆ flk J x t := by
  obtain ⟨τ, hτ, h, -⟩ := bar_eq J x t
  rw [h, flk_eq]
  exact image_mono (image_mono (Icc_subset_Icc_right hτ.2))

/-! ### The side without a shield -/

theorem wall_flk {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (ok : x.OK J .redraw r N₀ B₀) {t : Side}
    (h : J.e.wallValue (J.p.wall t) = 0) : flk J x t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay := by
  rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
  have h0 := ok.flanks t
  rw [show J.flank .redraw t = none by simp [Junction.flank, h]] at h0
  have hf : (x.c t).trace ∩ J.e.near (x.height J .redraw - 20 * J.L) ⊆ closure t.physicalRay := h0
  have hw' := (zoom_mem_near J.e (x.height J .redraw) (-(20 * J.L)) w).1 hz
  rw [← sub_eq_add_neg] at hw'
  have hmem := hf ⟨hw, hw'⟩
  refine closure_mono ?_ (image_closure_subset_closure_image
    (depShift J .redraw x).continuous (mem_image_of_mem _ hmem))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨Real.exp (-(J.e.sign * x.height J .redraw)) * u, ?_, (N61_1.dilation_realPt _ _).symm⟩
  show 0 < t.sign * (Real.exp (-(J.e.sign * x.height J .redraw)) * u)
  rw [mul_left_comm]
  exact mul_pos (Real.exp_pos _) hu

theorem wall_facts (hJ : J.OK) {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (ok : x.OK J .redraw r N₀ B₀) {t : Side}
    (h : J.e.wallValue (J.p.wall t) = 0) :
    flk J x t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay ∧
    bar J (x.key J) t ⊆ closure t.physicalRay ∪ (J.e.near (-(19 * J.L)))ᶜ := by
  refine ⟨wall_flk ok h, fun q hq => ?_⟩
  by_cases k : q ∈ J.e.near (-(19 * J.L))
  · exact Or.inl (wall_flk ok h ⟨bar_sub J x t hq, near_mono (by linarith [hJ.pos]) k⟩)
  · exact Or.inr k

/-! ### The side with a shield -/

theorem shield_path (hJ : J.OK) {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (ok : x.OK J .redraw r N₀ B₀) {t : Side}
    (h : J.e.wallValue (J.p.wall t) ≠ 0) :
    (x.c t).Simple ∧ ∃ s T, FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (fp J x t) s T := by
  have h0 := ok.flanks t
  rw [show J.flank .redraw t = some (J.edgePiece t) by simp [Junction.flank, h]] at h0
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := h0
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + (J.edgePiece t).off) (x.c t)
  have u1' : halfChord (x.c t) := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : (x.c t).Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.edgeBox J.h t h
  exact ⟨u2', flankPath_of hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h)
    (fun y hy => ((hJ.central.edgeCompact J.h t h).2 y hy).2.2.2.1) u1' u2' u3 h2⟩

theorem arc_facts (hJ : J.OK) {t : Side} {s T : ℝ}
    (P : FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (fp J x t) s T) :
    flk J x t ⊆ closure half ∧
    (∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = bar J (x.key J) t ∧
      g 0 = J.e.turn (pt 0) ∧ g 1 ∉ J.e.near (-(19 * J.L)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v → g u ∉ Win J → g v ∉ J.e.near (-(5 * J.L))) ∧
    flk J x t \ bar J (x.key J) t ⊆ (J.e.near (-(5 * J.L)))ᶜ := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨τ, hτ, hb, hl⟩ := bar_eq J x t
  have hτn : fp J x t τ ∉ J.e.near (-(20 * J.L)) := by
    rcases hτ.2.eq_or_lt with h | h
    · rw [h, P.fin]; exact other_not_near _ _
    · exact hl h
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h => hτn ?_
    rw [← h, P.start]; exact end_near _ _
  have back : ∀ v, fp J x t v ∉ J.e.near (-(6 * J.L)) → shiftH J (fp J x t v) ∉ J.e.near (-(5 * J.L)) :=
    fun v k k' => k (near_mono (by linarith) ((shift_near J _ _).1 k'))
  have hm : ∀ u ∈ I, τ * u ∈ I := fun u hu => ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans hτ.2⟩
  refine ⟨?_, ⟨fun u => shiftH J (fp J x t (τ * u)), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [flk_eq]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact shift_closure (P.half u hu)
  · exact (shiftH J).continuous.comp_continuousOn (P.cont.comp (by fun_prop) hm)
  · intro u hu v hv h
    exact mul_left_cancel₀ hτ0.ne' (P.inj (hm u hu) (hm v hv) ((shiftH J).injective h))
  · rw [hb]
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨τ * u, ⟨mul_nonneg hτ.1 hu.1, mul_le_of_le_one_right hτ.1 hu.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u / τ, ⟨div_nonneg hu.1 hτ.1, (div_le_one hτ0).2 hu.2⟩, ?_⟩
      show shiftH J (fp J x t (τ * (u / τ))) = _
      rw [mul_div_cancel₀ _ hτ0.ne']
  · show shiftH J (fp J x t (τ * 0)) = _
    rw [mul_zero, P.start, shift_end]
  · show shiftH J (fp J x t (τ * 1)) ∉ _
    rw [mul_one, shift_near]
    exact not_near_mono (by linarith) hτn
  · intro u hu v hv huv k
    refine back _ (P.late _ (hm u hu) _ (hm v hv) (mul_le_mul_of_nonneg_left huv hτ.1) fun k' => k ?_)
    exact (shift_near J _ _).2 (near_mono (by linarith) k')
  · rw [flk_eq, hb]
    rintro _ ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, k⟩
    have h1 : τ ≤ u := by
      by_contra h
      exact k ⟨_, ⟨u, ⟨hu.1, (not_le.1 h).le⟩, rfl⟩, rfl⟩
    exact back _ (P.late τ hτ u hu h1 (not_near_mono (by linarith) hτn))

end IGBlueprint.Lib.N11_4Rfl
