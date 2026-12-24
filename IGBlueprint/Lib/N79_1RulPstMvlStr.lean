import IGBlueprint.Lib.N79_1RulRsdHgt
import IGBlueprint.Lib.N79_1RulPstValPts

/-!
# `MoveLevel`: the field at a wall point in the open strip

`Seen`: the field, read in a chart of a half disc at the line, has one constant boundary value. `seen_strip`: at a point of the open strip this value is the
height of a flow line for the absolute turn, if the angular field has the heights of the line there (`Hold` with whole number 0).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulPstMvl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulPstVal
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit real_mem half_mono)
open IGBlueprint.Lib.N79_1RulOrd (Graph full)
open IGBlueprint.Lib.N79_1RulMet (corr_cont inj_disc)
open IGBlueprint.Lib.N79_1RulCal (Hold full_pos)
open IGBlueprint.Lib.N66_1Fin (reoff)
open IGBlueprint.Lib.N79_1Pos (corr)
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N46_3Fin.RdX (Tr)
open IGBlueprint.Lib.N62_8Fin (SideChart Banked bankHeight base bv_shrink)
open IGBlueprint.Lib.N26_2 (isOpen_halfDisk halfDisk_mono)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {A : Curve} {h : Fld I.window} {e : Side} {r M : ℝ} {W : ℂ} {f : ℂ → ℂ}
  {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {S : Set ℂ}

/-- The strip without the curve, not without its other lifts. -/
def bare (I : AnnularCut) (A : Curve) : Set ℂ := {w ∈ I.openStrip | ∀ t ∈ Icc (0 : ℝ) 1, w ≠ value (A.run t)}

/-- Near `0` the field, read in the chart `f` with the turn `a`, has the boundary value `c`. -/
def Seen (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (r : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ) (c : ℝ) : Prop :=
  ∃ r' ∈ Ioc 0 r, ∀ u ∈ Ioo 0 r', Tr u (fun _ => c) (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * a w - corr p I (f w)) 1 h)

theorem line_cont (gr : Graph M A W) : ContinuousOn (fun t => value (A.run t)) (Ioo 0 1) :=
  (gr.proper.cont.continuousOn (s := Ioo (0 : ℝ) 1)).congr fun _ ht => (Graph.ext_mid ⟨ht.1.le, ht.2.le⟩).symm

theorem line_inj (gr : Graph M A W) : InjOn (fun t => value (A.run t)) (Icc 0 1) := fun x hx y hy e => by
  refine gr.proper.inj ?_
  rw [Graph.ext_mid hx, Graph.ext_mid hy]; exact e

/-- **The clock of a chart at the line.** -/
theorem shore_clock (h : Shore A S e 1 r f) (hc : ContinuousOn (fun t => value (A.run t)) (Ioo 0 1)) (hi : InjOn (fun t => value (A.run t)) (Ioo 0 1)) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc (-r) r) ∧ StrictMonoOn (fun x => e.opp.sign * ρ x) (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, ρ x ∈ Ioo (0 : ℝ) 1 ∧ f (x : ℝ) = value (A.run (ρ x)) := by
  obtain ⟨hr, hfc, -, -, -, hs, ho⟩ := h
  choose! ρ h1 h2 using hs
  have hmono : StrictMonoOn (fun x => e.opp.sign * ρ x) (Icc (-r) r) := fun x hx y hy hxy => by
    have h3 := ho x hx y hy hxy _ (h1 x hx) _ (h1 y hy) (h2 x hx) (h2 y hy)
    cases e
    · have h4 : ρ x < ρ y := h3
      show 1 * ρ x < 1 * ρ y
      linarith
    · have h4 : ρ y < ρ x := h3
      show -1 * ρ x < -1 * ρ y
      linarith
  refine ⟨ρ, ?_, hmono, fun x hx => ⟨h1 x hx, h2 x hx⟩⟩
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hu : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  obtain ⟨u, w, hK, hin⟩ : ∃ u w, Icc u w ⊆ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Icc (-r) r, ρ x ∈ Icc u w := by
    refine ⟨min (ρ (-r)) (ρ r), max (ρ (-r)) (ρ r), fun y hy => ⟨(lt_min (h1 _ hl).1 (h1 _ hu).1).trans_le hy.1,
      hy.2.trans_lt (max_lt (h1 _ hl).2 (h1 _ hu).2)⟩, fun x hx => ?_⟩
    have h3 := hmono.monotoneOn hl hx hx.1
    have h4 := hmono.monotoneOn hx hu hx.2
    cases e
    · have h5 : 1 * ρ (-r) ≤ 1 * ρ x := h3
      have h6 : 1 * ρ x ≤ 1 * ρ r := h4
      exact ⟨(min_le_left _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
    · have h5 : -1 * ρ (-r) ≤ -1 * ρ x := h3
      have h6 : -1 * ρ x ≤ -1 * ρ r := h4
      exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
  have hfr : ContinuousOn (fun x : ℝ => f (x : ℝ)) (Icc (-r) r) :=
    hfc.comp Complex.continuous_ofReal.continuousOn fun x hx => real_mem hr hx
  have h3 := (N29_5Fin.continuousOn_invFunOn isCompact_Icc (hc.mono hK) (hi.mono hK)).comp hfr
    fun x hx => ⟨ρ x, hin x hx, (h2 x hx).symm⟩
  refine h3.congr fun x hx => ?_
  show ρ x = Function.invFunOn (fun t => value (A.run t)) (Icc u w) (f (x : ℝ))
  rw [h2 x hx]
  exact ((hi.mono hK).leftInvOn_invFunOn (hin x hx)).symm

theorem fit_lift (hd : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (closure (halfDisk r))) (hT : Fit I A e r f T a) : Lift (halfDisk r) f a := by
  obtain ⟨α', h1, h2⟩ := N27_6Fin.diag_lift (isOpen_halfDisk r) hd (hi.mono subset_closure) (N27_3Fin.pairLift_mono hT.1 subset_closure)
  have h3 : EqOn a α' (halfDisk r) := fun z hz => tendsto_nhds_unique (hT.2.1 z hz) (h2 z hz)
  exact ⟨h1.1.congr h3, fun z hz => by rw [h3 hz]; exact h1.2 z hz⟩

/-- A half disc read in the angular field is read in the field of the cut. -/
theorem coord_ang (p : PairParameters) (hI : I.marked) {c : ℂ} {η u : ℝ} (hη : 2 * η < π) (hU : ball c η ⊆ I.openStrip)
    (hd : DifferentiableOn ℂ f (halfDisk u)) (hi : InjOn f (halfDisk u)) (hm : MapsTo f (halfDisk u) (ball c η))
    (hα : ContinuousOn a (halfDisk u)) (h : Fld I.window) :
    coordField (hCap u) f a (chi p.q) (I.angularField p h (win (ball c η))) =
      coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * a w - corr p I (f w)) 1 h := by
  have hpt : points (hCap u) = halfDisk u := N27_1Q3.points_hCap _
  have hV : points (win (ball c η)) = ball c η := N79_1.points_disc _ _
  have h2 := N4_6FieldCompose.pullAdd_comp (U := I.window) (V := win (ball c η)) (W := hCap u) (f := E I) (g := f) (a := corr p I)
    (b := fun z => -chi p.q * a z) ((map_facts hI).1.mono (by rw [hV]; exact hU)) (by rw [hV]; exact inj_disc hI hη hU)
    ((maps_window hI).mono_left (by rw [hV]; exact hU)) ((corr_cont p hI).mono (by rw [hV]; exact hU)) (by rw [hpt]; exact hd)
    (by rw [hpt]; exact hi) (by rw [hpt, hV]; exact hm) (by rw [hpt]; exact continuousOn_const.mul hα) h
  refine h2.trans ?_
  show pullAdd (hCap u) (E I ∘ f) _ h = pullAdd (hCap u) _ _ h
  congr 1
  funext z
  ring

/-- **The field at a wall point in the open strip.** -/
theorem seen_strip (hI : I.marked) (gr : Graph M A W) (b : Shore A S e 1 r f) (F : Fit I A e r f T a)
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, f ((0 : ℝ) : ℂ) = value (A.run t) → Hold p I s A h t 0) : Seen p I h r f a (Rai.level p s e) := by
  obtain ⟨ρ, c1, c2, c3⟩ := shore_clock b (line_cont gr) ((line_inj gr).mono Ioo_subset_Icc_self)
  obtain ⟨hr, hfc, hfi, hfd, -, -, -⟩ := id b
  have hα := fit_lift hfd hfi F
  have z0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  obtain ⟨w, η, a1, a2, a3, a4⟩ := h0 _ (c3 0 z0).1 (c3 0 z0).2
  rw [Graph.ext_mid (Ioo_subset_Icc_self (c3 0 z0).1), ← (c3 0 z0).2] at a3
  obtain ⟨r₁, hr₁, k2⟩ : ∃ r₁ ∈ Ioo 0 r, MapsTo f (halfDisk r₁) (ball w η) := by
    obtain ⟨ε₂, hε₂, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((hfc _ (real_mem hr z0)).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds a3))
    have h5 : 0 < min ε₂ r := lt_min hε₂ hr
    refine ⟨min ε₂ r / 2, ⟨by linarith, by linarith [min_le_right ε₂ r]⟩, fun v hv => h4 ⟨?_, subset_closure (halfDisk_mono (by linarith [min_le_right ε₂ r]) hv)⟩⟩
    rw [Complex.ofReal_zero]; exact ball_subset_ball (by linarith [min_le_left ε₂ r]) hv.2
  have hI1 : ∀ x ∈ Ioo (-r₁) r₁, x ∈ Icc (-r) r := fun x hx => ⟨by linarith [hx.1, hr₁.2], by linarith [hx.2, hr₁.2]⟩
  have hsub1 := halfDisk_mono hr₁.2.le
  have hbs := Rsd.base_sub hr₁.2.le
  have SC : SideChart (reoff (full p s 0 A) (-(if s then p.d else 0) - ((0 : ℤ) : ℝ) * (fullTurn * chi p.q))) e (ρ 0) r₁ f T a ρ :=
    ⟨hr₁.1, hfc.mono hbs, hfi.mono hbs, hfd.mono hsub1, N27_3Fin.pairLift_mono F.1 hbs, fun v hv => F.2.1 v (hsub1 hv), rfl,
      c1.mono hI1, fun x hx y hy hxy => c2 (hI1 x hx) (hI1 y hy) hxy, fun x hx => ⟨trivial, by
        have h1 := c3 x (hI1 x hx)
        show f x = (full p s 0 A).pos (ρ x)
        rw [full_pos, Graph.ext_mid (Ioo_subset_Icc_self h1.1), h1.2]⟩⟩
  obtain ⟨r', hr', h5⟩ := a4 e r₁ f T a ρ SC (by rw [N79_1.points_disc]; exact k2)
  have x0 : (0 : ℝ) ∈ Ioo (-r') r' := ⟨by linarith [hr'.1], hr'.1⟩
  have y0 : r' / 2 ∈ Ioo (-r') r' := ⟨by linarith [hr'.1], by linarith [hr'.1]⟩
  have hxy : (0 : ℝ) < r' / 2 := by linarith [hr'.1]
  have h6 := h5 0 x0 (r' / 2) y0 hxy
  have hI2 : ∀ x ∈ Ioo (-r') r', x ∈ Icc (-r) r := fun x hx => hI1 x ⟨by linarith [hx.1, hr'.2], by linarith [hx.2, hr'.2]⟩
  -- the height
  have hlev : bankHeight p.q (reoff (full p s 0 A) (-(if s then p.d else 0) - ((0 : ℤ) : ℝ) * (fullTurn * chi p.q))) e T ρ 0 (r' / 2) = Rai.level p s e := by
    set y := r' / 2 with hy
    have b1 := c3 0 (hI2 0 x0)
    have b2 := c3 y (hI2 y y0)
    have d1 := c2 (hI2 0 x0) (hI2 y y0) hxy
    have hz : (((0 : ℝ) : ℂ)) ≠ ((y : ℝ) : ℂ) := fun h => hxy.ne (by exact_mod_cast h)
    have hsym := (F.1.2 _ (real_mem hr (hI2 0 x0)) _ (real_mem hr (hI2 y y0)) hz).2
    show e.sign * lam p.q + (-(if s then p.d else 0) - ((0 : ℤ) : ℝ) * (fullTurn * chi p.q)) +
      chi p.q * (logSecants univ (N79_1Cross.ext A) (min (ρ 0) (ρ y)) (max (ρ 0) (ρ y)) - T ((0 : ℝ) : ℂ) ((y : ℝ) : ℂ) - e.select 0 π) = _
    cases e
    · have h7 : (1 : ℝ) * ρ 0 < 1 * ρ y := d1
      have h8 : ρ 0 < ρ y := by linarith
      have h10 : logSecants univ (N79_1Cross.ext A) (ρ 0) (ρ y) = T ((0 : ℝ) : ℂ) ((y : ℝ) : ℂ) + 0 :=
        F.2.2 0 (hI2 0 x0) y (hI2 y y0) _ b1.1 _ b2.1 b1.2 b2.2 h8
      rw [min_eq_left h8.le, max_eq_right h8.le, h10]
      show (-1 : ℝ) * lam p.q + _ + chi p.q * (_ - _ - 0) = -lam p.q - _
      push_cast; ring
    · have h7 : (-1 : ℝ) * ρ 0 < -1 * ρ y := d1
      have h8 : ρ y < ρ 0 := by linarith
      have h10 : logSecants univ (N79_1Cross.ext A) (ρ y) (ρ 0) = T ((y : ℝ) : ℂ) ((0 : ℝ) : ℂ) + π :=
        F.2.2 y (hI2 y y0) 0 (hI2 0 x0) _ b2.1 _ b1.1 b2.2 b1.2 h8
      rw [min_eq_right h8.le, max_eq_left h8.le, h10, ← hsym]
      show (1 : ℝ) * lam p.q + _ + chi p.q * (_ - _ - π) = lam p.q - _
      push_cast; ring
  rw [hlev] at h6
  have hsub2 := (halfDisk_mono hr'.2).trans hsub1
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr₁.2.le⟩, fun u hu => Rsd.tr_of_bv hu.1 ?_⟩
  have h7 := bv_shrink (U := win (ball w η)) hu.2.le (hfd.mono hsub2) ((hfi.mono subset_closure).mono hsub2)
    (by rw [N79_1.points_disc]; exact k2.mono_left (halfDisk_mono hr'.2)) (hα.1.mono hsub2) h6
  have hsub3 := (halfDisk_mono hu.2.le).trans hsub2
  rwa [coord_ang p hI a2 a1 (hfd.mono hsub3) ((hfi.mono subset_closure).mono hsub3)
    (k2.mono_left (halfDisk_mono (hu.2.le.trans hr'.2))) (hα.1.mono hsub3)] at h7

end IGBlueprint.Lib.N79_1RulPstMvl
