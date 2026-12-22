import IGBlueprint.Lib.N7_4AmbientFresh
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N42_1LiveChart
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1InfiniteGeometry
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N62_4StoppedLift
import IGBlueprint.Lib.N62_4ActiveTransition
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N1_1Aut
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N21_2FieldSequence

/-!
# Node 7.4, Module 33 (board draft): Ambient Cursor Geometric/Conformal/Height Invariant
# and Terminal Chart Factorization

Proves strictly for ALL `ordinary k` (`0 < k ≤ 4`), every valid `endsOK` profile `p` with
`p.required s` and opposite-side repulsion `∀ r ≥ 0, avoid k < (ambientWord p k s).cum s.opp r`
(standard axioms only, zero `sorry`):
1. **`not_real_on_Icc`**: no generated Loewner trace `a.η` can remain on `ℝ` throughout a
   nontrivial interval `[t₁, t₂]` (`t₁ < t₂ ≤ a.life`), by `fwdHull_eq_fillH_of_isGeneratingTrace`
   and `hcap_fwdHull`.
2. **`reword_readings_of_force_eq`**: purely from the closed `rightImg` force-point equations
   (`hL`, `hR`), every unmarked `x ∈ d.ray` on a new active flank has `(a.reword w T).cum d |x| = 0`,
   while every surviving unmarked `x ∈ d.ray` off `a.track T` has a unique preimage `y ∈ d.ray`
   off `w.marks` with `(a.reword w T).cum d |x| = w.cum d |y|`.
3. **`AmbGeom p k s h c`**: complete inductive invariant for `ambCursor p k s h n` (`done = false`),
   tracking `N42_1LiveChart.LiveChart c`, `N42_1RayProfile.Profile c`, `c.past.Simple`,
   `Disjoint c.past.realTrace s.opp.ray`, `c.chart '' (closure half \ half) ⊆ (closure half \ half) ∪ c.past.trace`,
   conformal derivative lift `α` with `c.h = coordField hWin (localCoord c.chart) α (chi k) (shift h (-s.sign * 2 * lp k))`,
   and the exact unified height/exposed-bank invariant `AmbHeights p k s c`.
4. **`ambCursor_terminal_geom`**: at the unique completing step `m < ambTermBound p s` of
   `ambCursor p k s h`:
   - `U := ambArc p k s h = ambArcCode p k s h` satisfies `U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray`;
   - `q_U := incident U s.opp.sign` satisfies `q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay`;
   - **Terminal conformal factorization**: `q_U.chart = (c m).chart ∘ translate (s.opp.sign * b) ∘ dilation a`
     (on `connect` completion) or `q_U.chart = (c m).chart ∘ p_m.chart ∘ translate (s.opp.sign * b) ∘ dilation a`
     (on `activeStep` `a_m.life = ⊤` completion), with exact `q_U.inPocket k h` pullback identity;
   - **Terminal remaining wall & boundary-data identity**: `physDescribes s (p.wall s) U u_rem`,
     `∀ x ≥ 0, u_rem.val x ≤ 0`, `u_rem.endsOK`, `(p.afterUp s q_U u_rem).valid`,
     `(p.afterUp s q_U u_rem).endsOK`, and exact boundary-data agreement off a finite change set!
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull IsForwardSol logDerivFwd)

/-! ### 1. Deterministic active-step geometry and force readings -/

/-- The trace of a sub-arc `c.part u v` (`0 ≤ u ≤ v ≤ 1`) is contained in `c.trace`. -/
private theorem part_trace_subset_of (c : Curve) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (c.part u v).trace ⊆ c.trace := by
  rw [N4_5B.part_eq, N4_1.trace_ofRaw]
  rintro _ ⟨t, rfl⟩
  exact ⟨u + (v - u) * (t : ℝ), ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, rfl⟩

theorem eq_opp_of_ne {s t : Side} (h : t ≠ s) : t = s.opp := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

theorem abs_eq_sign_mul {d : Side} {x : ℝ} (h : 0 ≤ d.sign * x) : |x| = d.sign * x := by
  rw [← abs_of_nonneg h, abs_mul, N14_1.abs_sign, one_mul]

theorem translate_realPt (y x : ℝ) : translate (y : ℂ) (realPt x) = realPt (x + y) := by
  show pt ((x : ℂ) + (y : ℂ)) = pt ((x + y : ℝ) : ℂ)
  rw [Complex.ofReal_add]

theorem mem_marks_iff {w : Word} {x : ℝ} :
    x ∈ w.marks ↔ x = 0 ∨ x ∈ w.left.map Prod.fst ∨ x ∈ w.right.map Prod.fst := by
  have h : ∀ l : List (ℝ × ℝ), x ∈ l.map Prod.fst ↔ ∃ i : Fin l.length, (l.get i).1 = x := by
    intro l
    rw [List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.get_mem _ _, rfl⟩
  rw [h, h]
  exact Iff.rfl

private theorem marks_change_fst (u : Wall) (f g : ℝ → ℝ) (d : Side) :
    ((u.change f).marks d).map Prod.fst = ((u.change g).marks d).map Prod.fst := by
  simp [Wall.marks, Wall.change, List.map_map, Function.comp_def]

/-- When `p.required s`, `(ambientWord p k s).marks = (p.actual k).marks`. -/
private theorem ambientWord_marks_eq_of_req {p : Profile} (k : ℝ) {s : Side} (hs : p.required s) :
    (ambientWord p k s).marks = (p.actual k).marks := by
  have hL : (ambientWord p k s).left.map Prod.fst = (p.actual k).left.map Prod.fst := by
    by_cases hd : p.required .left
    · have h1 : (p.actual k).left = ((p.wall .left).change (fun x => avoid k + id x)).marks .left := by
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hd]
      rw [h1]
      show (ambientMarks p k s .left).map Prod.fst = _
      unfold ambientMarks
      by_cases hds : Side.left = s
      · subst hds
        rw [if_pos rfl]
        exact marks_change_fst _ _ _ _
      · rw [if_neg hds, if_pos hd]
        exact marks_change_fst _ _ _ _
    · have hds : ¬ Side.left = s := fun h => hd (h ▸ hs)
      have h1 : (p.actual k).left = [(0, p.r)] := by
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hd]
      rw [h1]
      show (ambientMarks p k s .left).map Prod.fst = _
      unfold ambientMarks
      rw [if_neg hds, if_neg hd]
      rfl
  have hR : (ambientWord p k s).right.map Prod.fst = (p.actual k).right.map Prod.fst := by
    by_cases hd : p.required .right
    · have h1 : (p.actual k).right = ((p.wall .right).change (fun x => avoid k + id x)).marks .right := by
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hd]
      rw [h1]
      show (ambientMarks p k s .right).map Prod.fst = _
      unfold ambientMarks
      by_cases hds : Side.right = s
      · subst hds
        rw [if_pos rfl]
        exact marks_change_fst _ _ _ _
      · rw [if_neg hds, if_pos hd]
        exact marks_change_fst _ _ _ _
    · have hds : ¬ Side.right = s := fun h => hd (h ▸ hs)
      have h1 : (p.actual k).right = [(0, p.r)] := by
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hd]
      rw [h1]
      show (ambientMarks p k s .right).map Prod.fst = _
      unfold ambientMarks
      rw [if_neg hds, if_neg hd]
      rfl
  ext x
  rw [mem_marks_iff, mem_marks_iff, hL, hR]

/-- No generated Loewner trace `a.η` can stay on `ℝ` throughout a nontrivial interval `[t₁, t₂]`
with `t₁ < t₂ ≤ a.life` (since `fillH` only depends on `a.track t ∩ H`, contradicting `hcap = 2t`). -/
theorem not_real_on_Icc {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t₁ t₂ : ℝ≥0} (h12 : t₁ < t₂) (h2l : (t₂ : ℝ≥0∞) ≤ a.life) :
    ∃ t ∈ Icc t₁ t₂, 0 < (a.η t).im := by
  by_contra hall
  push_neg at hall
  set t' : ℝ≥0 := ⟨((t₁ : ℝ) + t₂) / 2, by positivity⟩
  have h1' : t₁ < t' := by
    rw [← NNReal.coe_lt_coe]; change (t₁ : ℝ) < ((t₁ : ℝ) + t₂) / 2
    linarith [NNReal.coe_lt_coe.2 h12]
  have h'2 : t' < t₂ := by
    rw [← NNReal.coe_lt_coe]; change ((t₁ : ℝ) + t₂) / 2 < (t₂ : ℝ)
    linarith [NNReal.coe_lt_coe.2 h12]
  have h1l : (t₁ : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 h12).trans_le h2l
  have h'l : (t' : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 h'2).trans_le h2l
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  -- Every point added in `(t₁, t']` has `im ≤ 0`, so `a.track t' ∩ H = a.track t₁ ∩ H` and `fillH` agrees!
  have hH_diff : H \ a.track t' = H \ a.track t₁ := by
    ext z
    simp only [mem_diff, Stage.track, mem_image, mem_Icc]
    refine and_congr_right fun hzH => not_congr ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht0, htt'⟩, rfl⟩
      by_cases ht1 : t ≤ t₁
      · exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
      · have hge : t₁ ≤ t := le_of_not_ge ht1
        have hle2 : t ≤ t₂ := htt'.trans h'2.le
        exact absurd (hall t ⟨hge, hle2⟩) (not_le.2 hzH)
    · rintro ⟨t, ⟨ht0, htt1⟩, rfl⟩
      exact ⟨t, ⟨ht0, htt1.trans h1'.le⟩, rfl⟩
  have hfill_eq : InteractingSLE.fillH (a.track t') = InteractingSLE.fillH (a.track t₁) := by
    have hcl : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → closure (a.track t) = a.track t := fun t ht =>
      (isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono fun r hr =>
        (ENNReal.coe_le_coe.2 hr.2).trans ht)).isClosed.closure_eq
    have hH_diff' : QuantumZipper.H \ a.track t' = QuantumZipper.H \ a.track t₁ := hH_diff
    unfold InteractingSLE.fillH
    rw [hcl t' h'l.le, hcl t₁ h1l.le, hH_diff']
    ext z
    refine and_congr_right fun hz => or_congr ?_ Iff.rfl
    have h1 : (z ∈ H ∧ z ∉ a.track t') ↔ (z ∈ H ∧ z ∉ a.track t₁) := by
      have h2 : z ∈ H \ a.track t' ↔ z ∈ H \ a.track t₁ := by rw [hH_diff]
      exact h2
    tauto
  have hA := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 h'l
  have hB := InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 h1l
  have he' : (⟨fwdHull a.toDrive.realDriver t', InteractingSLE.isHPHull_fwdHull hWc t'.coe_nonneg⟩ :
        InteractingSLE.HPHull) =
      ⟨fwdHull a.toDrive.realDriver t₁, InteractingSLE.isHPHull_fwdHull hWc t₁.coe_nonneg⟩ := by
    apply Subtype.ext
    exact hA.trans (hfill_eq.trans hB.symm)
  have hcap := congrArg InteractingSLE.HPHull.hcap he'
  rw [InteractingSLE.hcap_fwdHull hWc hW0' t'.coe_nonneg,
      InteractingSLE.hcap_fwdHull hWc hW0' t₁.coe_nonneg] at hcap
  have hteq : (t' : ℝ) = t₁ := by linarith only [hcap]
  exact h1'.ne' (Subtype.ext hteq)

/-- The image of a real force point at time `T`, seen from the tip. -/
def frontImg (a : Stage) (T : ℝ≥0) : Side → ℝ → ℝ
  | .left, x => -InteractingSLE.MartChar.RealFlow.rightImg
      (fun r => -a.toDrive.realDriver r) (-x) T - a.W T
  | .right, x => InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver x T - a.W T

theorem frontImg_mono {a : Stage} (hW : Continuous a.W) (T : ℝ≥0) {d : Side} {x y : ℝ}
    (h : d.sign * x ≤ d.sign * y) : d.sign * frontImg a T d x ≤ d.sign * frontImg a T d y := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  cases d with
  | left =>
    simp only [Side.sign, neg_mul, one_mul] at h
    have h1 : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-x) T ≤
        InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-y) T :=
      InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg h
    simp only [Side.sign, frontImg]
    linarith
  | right =>
    simp only [Side.sign, one_mul] at h
    have h1 := InteractingSLE.MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg h
    simp only [Side.sign, frontImg]
    linarith

/-- The force point equations give the sites of the next word. -/
theorem reword_atSide {w : Word} {a : Stage} {T : ℝ≥0}
    (hL : ∀ i : Fin w.left.length,
      a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
        (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length,
      a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
        a.toDrive.realDriver (w.xR j) T) (d : Side) :
    (a.reword w T).atSide d = (w.atSide d).map fun q => (frontImg a T d q.1, q.2) := by
  cases d with
  | left =>
    let G : ℝ × ℝ → ℝ × ℝ := fun q => (frontImg a T .left q.1, q.2)
    have h : (List.ofFn w.left.get).map G = List.ofFn (G ∘ w.left.get) := List.map_ofFn
    rw [List.ofFn_get] at h
    refine Eq.trans ?_ h.symm
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
    exact congrArg (· - a.W T) (hL i)
  | right =>
    let G : ℝ × ℝ → ℝ × ℝ := fun q => (frontImg a T .right q.1, q.2)
    have h : (List.ofFn w.right.get).map G = List.ofFn (G ∘ w.right.get) := List.map_ofFn
    rw [List.ofFn_get] at h
    refine Eq.trans ?_ h.symm
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
    exact congrArg (· - a.W T) (hR i)

/-- A point of the new bank lies between the tip and the image of the origin. -/
theorem le_front_zero_of_bank {a : Stage} {T : ℝ≥0} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life) {d : Side} {x : ℝ}
    (hb : extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T) :
    d.sign * x ≤ d.sign * frontImg a T d 0 := by
  cases d with
  | left =>
    have h : -InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 T -
        a.W T ≤ x :=
      le_of_not_gt fun he => N42_1NewBank.left_edge_off hg hW hW0 hT hTl he hb
    simp only [Side.sign, frontImg, neg_zero]
    linarith
  | right =>
    have h : x ≤ InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver 0 T - a.W T :=
      le_of_not_gt fun he => N42_1NewBank.right_edge_off hg hW hW0 hT hTl he hb
    simp only [Side.sign, frontImg]
    linarith

/-- A surviving point is the image of its preimage. -/
theorem eq_front_of_live {a : Stage} {T : ℝ≥0} (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {d : Side} {x y : ℝ} (hy : y ∈ d.ray) {u : ℝ → ℂ}
    (hu : IsForwardSol a.toDrive.realDriver (y : ℂ) T u) (hux : u T = (x : ℂ)) :
    x = frontImg a T d y := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hWT : a.toDrive.realDriver T = a.W T := by simp [Drive.realDriver]
  have hmap : fwdMap a.toDrive.realDriver T (y : ℂ) = u T :=
    InteractingSLE.fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg, le_rfl⟩
  cases d with
  | left =>
    have hy0 : y < 0 := by simpa [Side.ray, Side.sign] using hy
    have hyneg : y < a.toDrive.realDriver 0 := by rw [hW0']; exact hy0
    have hpos : (fun r => -a.toDrive.realDriver r) 0 < -y := by
      show -a.toDrive.realDriver 0 < -y
      linarith
    have halive := (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc.neg hpos).1
      ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).1 ⟨u, hu⟩)
    have h1 := InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc.neg T.coe_nonneg halive
    have h := InteractingSLE.Certify2426.re_fwdMap_eq_neg_cflow hWc hyneg T.coe_nonneg ⟨u, hu⟩
    rw [hmap, hux, Complex.ofReal_re] at h
    have h2 : InteractingSLE.MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-y) T =
        -a.toDrive.realDriver T + InteractingSLE.MartChar.RealFlow.cflow
          (fun r => -a.toDrive.realDriver r) (-y) T := h1
    have h' : x = -InteractingSLE.MartChar.RealFlow.cflow
        (fun r => -a.toDrive.realDriver r) (-y) T := h
    show x = -InteractingSLE.MartChar.RealFlow.rightImg
      (fun r => -a.toDrive.realDriver r) (-y) T - a.W T
    rw [h2, hWT]
    linarith
  | right =>
    have hy0 : 0 < y := by simpa [Side.ray, Side.sign] using hy
    have hypos : a.toDrive.realDriver 0 < y := by rw [hW0']; exact hy0
    have halive := (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc hypos).1 ⟨u, hu⟩
    have h1 : InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver y T =
        a.toDrive.realDriver T + InteractingSLE.MartChar.RealFlow.cflow a.toDrive.realDriver y T :=
      InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hWc T.coe_nonneg halive
    have h := InteractingSLE.Certify2426.re_fwdMap_eq_cflow hWc hypos T.coe_nonneg ⟨u, hu⟩
    rw [hmap, hux, Complex.ofReal_re] at h
    show x = InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver y T - a.W T
    rw [h1, hWT]
    linarith

/-- Purely from the closed `rightImg` force-point equalities (`hL`, `hR`), every unmarked real point
`x ∈ d.ray` of `a.reword w T` satisfies:
- if `extendFrom H (a.unzip T) x ∈ a.track T` (new active flank), then `(a.reword w T).cum d |x| = 0`;
- if `extendFrom H (a.unzip T) x ∉ a.track T` (surviving real point), then there is `y ∈ d.ray`
  with `y ∉ w.marks`, `extendFrom H (a.unzip T) x = (y : ℂ)`, and `(a.reword w T).cum d |x| = w.cum d |y|`. -/
theorem reword_readings_of_force_eq {w : Word} {a : Stage} {T : ℝ≥0}
    (hw : w.ordered) (hord : (a.reword w T).ordered)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life)
    (hL : ∀ i : Fin w.left.length,
      a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
        (fun r => -a.toDrive.realDriver r) (-w.xL i) T)
    (hR : ∀ j : Fin w.right.length,
      a.toDrive.right w j T = InteractingSLE.MartChar.RealFlow.rightImg
        a.toDrive.realDriver (w.xR j) T)
    {d : Side} {x : ℝ} (hx : x ∈ d.ray) (hxm : x ∉ (a.reword w T).marks) :
    (extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T ∧ (a.reword w T).cum d |x| = 0) ∨
    (extendFrom H (a.unzip T) (x : ℂ) ∉ a.track T ∧
      ∃ y ∈ d.ray, y ∉ w.marks ∧ extendFrom H (a.unzip T) (x : ℂ) = (y : ℂ) ∧
        (a.reword w T).cum d |x| = w.cum d |y| ∧
        ∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) T u ∧ u T = (x : ℂ)) := by
  have hat := reword_atSide (a := a) (T := T) hL hR d
  have hmem : ∀ q ∈ w.atSide d, (frontImg a T d q.1, q.2) ∈ (a.reword w T).atSide d := fun q hq => by
    rw [hat]
    exact List.mem_map.2 ⟨q, hq, rfl⟩
  have hne : ∀ q ∈ w.atSide d, frontImg a T d q.1 ≠ x := fun q hq h =>
    hxm (h ▸ (N61_1.entry_props hord (hmem q hq)).1)
  have habs : ∀ q ∈ w.atSide d, |frontImg a T d q.1| = d.sign * frontImg a T d q.1 := fun q hq =>
    abs_eq_sign_mul (N61_1.entry_props hord (hmem q hq)).2
  have hx0 : 0 < d.sign * x := hx
  have hxa : |x| = d.sign * x := abs_eq_sign_mul hx0.le
  have hcum : (a.reword w T).cum d |x| =
      ((w.atSide d).map fun q => if |frontImg a T d q.1| ≤ |x| then q.2 else 0).sum := by
    rw [cum_eq_list, hat, List.map_map]
    rfl
  by_cases hbank : extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T
  · refine Or.inl ⟨hbank, ?_⟩
    rw [hcum]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    refine if_neg fun hle => hne q hq ?_
    rw [habs q hq, hxa] at hle
    have h1 := le_front_zero_of_bank hg hW hW0 hT hTl (d := d) hbank
    have h2 : d.sign * frontImg a T d 0 ≤ d.sign * frontImg a T d q.1 :=
      frontImg_mono hW T (by rw [mul_zero]; exact (N61_1.entry_props hw hq).2)
    exact mul_left_cancel₀ (N4_5G.sign_ne d) (le_antisymm hle (h1.trans h2))
  · refine Or.inr ⟨hbank, ?_⟩
    obtain ⟨y, hy, hyEq, u, hu, hux⟩ := N42_1InverseOrder.inverse_live hg hW hW0 hT hTl hx hbank
    have hxy : x = frontImg a T d y := eq_front_of_live hW hW0 hy hu hux
    have hy0 : 0 < d.sign * y := hy
    have hym : y ∉ w.marks := fun hm => by
      obtain ⟨b, hb⟩ := N42_1ConnectorRead.mem_sites_of_mem_marks hw hy hm
      exact hne (y, b) hb hxy.symm
    refine ⟨y, hy, hym, hyEq, ?_, u, hu, hux⟩
    rw [hcum, cum_eq_list]
    refine congrArg List.sum (List.map_congr_left fun q hq => if_congr ?_ rfl rfl)
    rw [habs q hq, hxa, abs_eq_sign_mul (N61_1.entry_props hw hq).2, abs_eq_sign_mul hy0.le]
    constructor
    · intro hle
      by_contra hgt
      have h1 := frontImg_mono hW T (not_le.1 hgt).le
      rw [← hxy] at h1
      exact hne q hq (mul_left_cancel₀ (N4_5G.sign_ne d) (le_antisymm hle h1))
    · intro hle
      have h1 := frontImg_mono hW T hle
      rwa [← hxy] at h1

/-- If a real point lies on the new bank, so does every closer point of the same ray. -/
theorem bank_inward {a : Stage} {T : ℝ≥0} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life) {d : Side} {x x' : ℝ}
    (hx : x ∈ d.ray) (hx' : x' ∈ d.ray) (hlt : |x| < |x'|)
    (hb : extendFrom H (a.unzip T) (x' : ℂ) ∈ a.track T) :
    extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T := by
  by_contra hoff
  obtain ⟨y, hy, y', hy', h1, h2, h3, h4⟩ :=
    N42_1InverseOrder.inverse_live_outward hg hW hW0 hT hTl hx hx' hlt hoff
  exact h4 (h3 ▸ hb)

/-- Points strictly between the tip and the image of the origin lie on the new bank. -/
theorem bank_of_lt_front {a : Stage} {T : ℝ≥0} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life) {d : Side} {x : ℝ}
    (hx : x ∈ d.ray) (hlt : d.sign * x < d.sign * frontImg a T d 0) :
    extendFrom H (a.unzip T) (x : ℂ) ∈ a.track T := by
  by_contra hoff
  obtain ⟨y, hy, hyEq, u, hu, hux⟩ := N42_1InverseOrder.inverse_live hg hW hW0 hT hTl hx hoff
  have hy0 : 0 < d.sign * y := hy
  have h1 : d.sign * frontImg a T d 0 ≤ d.sign * frontImg a T d y :=
    frontImg_mono hW T (by rw [mul_zero]; exact hy0.le)
  rw [← eq_front_of_live hW hW0 hy hu hux] at h1
  linarith

/-- The boundary extension of the inverse map. -/
theorem unzip_extend {a : Stage} {T : ℝ≥0} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hT : 0 < T) (hTl : (T : ℝ≥0∞) ≤ a.life) :
    ContinuousOn (extendFrom H (a.unzip T)) Hbar ∧
    DifferentiableOn ℂ (extendFrom H (a.unzip T)) H ∧
    InjOn (extendFrom H (a.unzip T)) H ∧ MapsTo (extendFrom H (a.unzip T)) H H ∧
    EqOn (extendFrom H (a.unzip T)) (a.unzip T) H := by
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hd : DifferentiableOn ℂ (a.unzip T) H :=
    QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0' T.coe_nonneg
  have hm : MapsTo (a.unzip T) H H := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' T.coe_nonneg hz
  have hi : InjOn (a.unzip T) H := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 : fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₁) =
      fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₂) :=
        congrArg (fwdMap a.toDrive.realDriver T) heq
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₁,
      QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₂] at h1
  have he : EqOn (extendFrom H (a.unzip T)) (a.unzip T) H := fun z hz =>
    extendFrom_extends hd.continuousOn z hz
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hg.1 hTl
    (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (T : ℝ)) :=
    hg.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
  exact ⟨(InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0'
      (NNReal.coe_pos.2 hT) hηc).continuousOn,
    hd.congr he, hi.congr he.symm, fun z hz => (he hz).symm ▸ hm hz, he⟩

theorem ofReal_mem_Hbar (x : ℝ) : (x : ℂ) ∈ Hbar := by simp [Hbar]

/-- A boundary chart that is real on an interval is strictly increasing there. -/
theorem strictMonoOn_re_of_real {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F H)
    (hFc : ContinuousOn F Hbar) (hFi : InjOn F H) (hFH : MapsTo F H H) {l r : ℝ}
    (hreal : ∀ x ∈ Ioo l r, (F x).im = 0) :
    StrictMonoOn (fun x : ℝ => (F x).re) (Ioo l r) := by
  obtain ⟨_, -, -, -, -, hmono, -, hge⟩ := N15_4.chart_reflection hFd hFc hFi hFH hreal
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  have e : ∀ t : ℝ, QuantumZipper.CA.schwarzReflect F (t : ℂ) = F t := fun t =>
    hge (ofReal_mem_Hbar t)
  simpa only [e] using h

/-- A continuous function that is strictly increasing on an open set is open there. -/
theorem eventually_of_strictMonoOn {φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) {x : ℝ}
    (hm : StrictMonoOn φ S) (hc : ContinuousOn φ S) (hx : x ∈ S) {Q : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 x, Q (φ t)) : ∀ᶠ y in 𝓝 (φ x), Q y := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h.and (hS.mem_nhds hx))
  have h1 : x - ε / 2 ∈ S := (hb (y := x - ε / 2) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).2
  have h2 : x + ε / 2 ∈ S := (hb (y := x + ε / 2) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).2
  have h3 : φ (x - ε / 2) < φ x := hm h1 hx (by linarith)
  have h4 : φ x < φ (x + ε / 2) := hm hx h2 (by linarith)
  filter_upwards [isOpen_Ioo.mem_nhds (show φ x ∈ Ioo (φ (x - ε / 2)) (φ (x + ε / 2)) from
    ⟨h3, h4⟩)] with y hy
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (show x - ε / 2 ≤ x + ε / 2 by linarith)
    (hc.mono fun t ht => (hb (y := t) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).2) ⟨hy.1.le, hy.2.le⟩
  exact (hb (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])).1

/-- Just inside a point of a ray there is an interval of the ray. -/
theorem exists_inner_interval {d : Side} {x ε : ℝ} (hx : x ∈ d.ray) (hε : 0 < ε) :
    ∃ l r : ℝ, l < r ∧ ∀ x' ∈ Ioo l r, x' ∈ d.ray ∧ dist x' x < ε ∧ |x'| < |x| := by
  cases d with
  | left =>
    have hxn : x < 0 := by simpa [Side.ray, Side.sign] using hx
    refine ⟨x, min 0 (x + ε), lt_min hxn (by linarith), fun x' hx' => ?_⟩
    have h1 : x' < 0 := hx'.2.trans_le (min_le_left _ _)
    have h2 : x' < x + ε := hx'.2.trans_le (min_le_right _ _)
    have h3 : x < x' := hx'.1
    refine ⟨by simpa [Side.ray, Side.sign] using h1, ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [abs_of_neg h1, abs_of_neg hxn]; linarith
  | right =>
    have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx
    refine ⟨max 0 (x - ε), x, max_lt hxp (by linarith), fun x' hx' => ?_⟩
    have h1 : 0 < x' := (le_max_left _ _).trans_lt hx'.1
    have h2 : x - ε < x' := (le_max_right _ _).trans_lt hx'.1
    have h3 : x' < x := hx'.2
    refine ⟨by simpa [Side.ray, Side.sign] using h1, ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [abs_of_pos h1, abs_of_pos hxp]; exact h3

theorem isOpen_ray (d : Side) : IsOpen d.ray :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

/-- Images of simple curves inside the closed half-plane under a map that is injective on them. -/
theorem simple_map_of_injOn {c : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hc : c.trace ⊆ closure half) (hi : InjOn f c.trace) (hs : c.Simple) : (c.map f).Simple :=
  (map_ends_and_openTrace (N4_1.isCompact_trace c) Subset.rfl (hf.mono hc) hi hs).1

/-- The stages of the good class do not repeat a point up to the end. -/
theorem injOn_of_G8 {a : Stage} (ha : a ∈ N2_8Transfer.G8) :
    InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} :=
  N2_8Transfer.injOn_of_injCond (of_decide_eq_true ha.2.2.1) ha.2.2.2.2.2.2

/-- A conformal self-map of the half-plane cannot read a real interval on the driven curve: the
curve would run along the real line during a time interval. -/
theorem not_flat_on_interval {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hs : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}) {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F H) (hFc : ContinuousOn F Hbar) (hFi : InjOn F H)
    (hFm : MapsTo F H H) {l r : ℝ} (hlr : l < r) {M : ℝ≥0} (hM : (M : ℝ≥0∞) ≤ a.life)
    (h : ∀ x ∈ Ioo l r, F (x : ℂ) ∈ a.η '' Icc 0 M ∧ (F (x : ℂ)).im = 0) : False := by
  have hmono : StrictMonoOn (fun x : ℝ => (F (x : ℂ)).re) (Ioo l r) :=
    strictMonoOn_re_of_real hFd hFc hFi hFm fun x' hx' => (h x' hx').2
  obtain ⟨x₁, hl1, h1r⟩ := exists_between hlr
  obtain ⟨x₂, h12, h2r⟩ := exists_between h1r
  have hx₁ : x₁ ∈ Ioo l r := ⟨hl1, h1r⟩
  have hx₂ : x₂ ∈ Ioo l r := ⟨hl1.trans h12, h2r⟩
  have hsub : ∀ t ∈ Icc x₁ x₂, t ∈ Ioo l r := fun t ht =>
    ⟨hl1.trans_le ht.1, ht.2.trans_lt h2r⟩
  have hre_lt : (F (x₁ : ℂ)).re < (F (x₂ : ℂ)).re := hmono hx₁ hx₂ h12
  obtain ⟨t₁, ht₁, he₁⟩ := (h x₁ hx₁).1
  obtain ⟨t₂, ht₂, he₂⟩ := (h x₂ hx₂).1
  have ht_ne : t₁ ≠ t₂ := fun h => hre_lt.ne
    (congrArg Complex.re (he₁.symm.trans ((congrArg a.η h).trans he₂)))
  have hη_cont : ContinuousOn a.η (Icc 0 M) :=
    hg.1.2.1.mono fun t ht => (ENNReal.coe_le_coe.2 ht.2).trans hM
  have hη_inj : InjOn a.η (Icc 0 M) := fun u hu v hv heq =>
    hs ((ENNReal.coe_le_coe.2 hu.2).trans hM)
      ((ENNReal.coe_le_coe.2 hv.2).trans hM) heq
  let f_inv : ℂ → ℝ≥0 := Function.invFunOn a.η (Icc 0 M)
  have hinv : ∀ t ∈ Icc 0 M, f_inv (a.η t) = t := fun t ht =>
    hη_inj.leftInvOn_invFunOn ht
  have hhomeo : ContinuousOn f_inv (a.η '' Icc 0 M) := by
    rw [continuousOn_iff_isClosed]
    intro K hK
    refine ⟨a.η '' (Icc 0 M ∩ K), ((isCompact_Icc.inter_right hK).image_of_continuousOn
      (hη_cont.mono inter_subset_left)).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, t, ht, rfl⟩
      have h1 : f_inv (a.η t) ∈ K := hz
      rw [hinv t ht] at h1
      exact ⟨⟨t, ⟨ht, h1⟩, rfl⟩, t, ht, rfl⟩
    · rintro ⟨⟨t, ⟨ht, htK⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show f_inv (a.η t) ∈ K
      rw [hinv t ht]
      exact htK
  have hfinv_cont : ContinuousOn (fun r : ℝ => f_inv (F (r : ℂ))) (Icc x₁ x₂) :=
    hhomeo.comp (hFc.comp Complex.continuous_ofReal.continuousOn fun r _ => ofReal_mem_Hbar r)
      fun r hr => (h r (hsub r hr)).1
  have hconn : IsPreconnected ((fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ hfinv_cont
  have ht₁_mem : t₁ ∈ (fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂ :=
    ⟨x₁, left_mem_Icc.2 h12.le, (congrArg f_inv he₁.symm).trans (hinv t₁ ht₁)⟩
  have ht₂_mem : t₂ ∈ (fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂ :=
    ⟨x₂, right_mem_Icc.2 h12.le, (congrArg f_inv he₂.symm).trans (hinv t₂ ht₂)⟩
  have hIcc_sub : Icc (min t₁ t₂) (max t₁ t₂) ⊆
      (fun r : ℝ => f_inv (F (r : ℂ))) '' Icc x₁ x₂ := by
    rcases le_total t₁ t₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; exact hconn.Icc_subset ht₁_mem ht₂_mem
    · rw [min_eq_right hle, max_eq_left hle]; exact hconn.Icc_subset ht₂_mem ht₁_mem
  have hmax_le : ((max t₁ t₂ : ℝ≥0) : ℝ≥0∞) ≤ a.life :=
    (ENNReal.coe_le_coe.2 (max_le ht₁.2 ht₂.2)).trans hM
  obtain ⟨t, ht, him⟩ := not_real_on_Icc hg hW hW0 (min_lt_max.2 ht_ne) hmax_le
  obtain ⟨r', hr', hrt⟩ := hIcc_sub ht
  have hFr := h r' (hsub r' hr')
  have hη_eq : a.η t = F (r' : ℂ) := by
    rw [← hrt]
    exact Function.invFunOn_eq hFr.1
  rw [hη_eq, hFr.2] at him
  exact lt_irrefl _ him

/-- A generated simple stage with `0 < a.life < ⊤` has simple path from `pt 0` to `pt (a.η T)`
with `trace = pt '' a.track T` and `pole ∉ trace`. -/
theorem active_path_simple_finite {a : Stage} (hg : a.generated)
    (hs : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life})
    (hpos : 0 < a.life) (hfin : a.life ≠ ⊤) :
    let T := a.life.toNNReal
    a.path.Simple ∧ a.path.start = realPt 0 ∧ a.path.finish = pt (a.η T) ∧
    a.path.trace = pt '' a.track T ∧ a.path.trace ⊆ closure half ∧ pole ∉ a.path.trace := by
  intro T
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hTpos : 0 < T := ENNReal.toNNReal_pos hpos.ne' hfin
  have htr : a.path.trace = pt '' a.track T := N4_1.finite_stage_trace hg hTpos hTl.symm
  have hraw := N4_1.finite_stage_path_raw hg hTpos hTl.symm
  have hinj : Function.Injective (fun u : unitInterval => pt (a.η ((T : ℝ) * (u : ℝ)).toNNReal)) := by
    intro u v heq
    have h1 := OnePoint.coe_injective heq
    have hle : ∀ w : unitInterval, ((((T : ℝ) * (w : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun w => by
      rw [← hTl]; exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg w.2.2))
    have hteq := hs (hle u) (hle v) h1
    have hcoe : (T : ℝ) * (u : ℝ) = (T : ℝ) * (v : ℝ) := by
      have := congrArg NNReal.toReal hteq
      rwa [Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg u.2.1),
           Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg v.2.1)] at this
    exact Subtype.ext (mul_left_cancel₀ (NNReal.coe_pos.2 hTpos).ne' hcoe)
  have hsimp : a.path.Simple := by
    rw [hraw]; exact N4_5B.simple_ofRaw hinj
  have hst : a.path.start = realPt 0 := by
    rw [hraw, N4_3Rep.start_ofRaw]
    show pt (a.η ((T : ℝ) * ((0 : unitInterval) : ℝ)).toNNReal) = pt ((0 : ℝ) : ℂ)
    rw [show (T : ℝ) * ((0 : unitInterval) : ℝ) = 0 from mul_zero _, Real.toNNReal_zero, hg.1.1,
      Complex.ofReal_zero]
  have hfn : a.path.finish = pt (a.η T) := by
    rw [hraw, N4_3Rep.finish_ofRaw]
    show pt (a.η ((T : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal) = pt (a.η T)
    rw [show (T : ℝ) * ((1 : unitInterval) : ℝ) = T from mul_one _, Real.toNNReal_coe]
  have hnp : pole ∉ a.path.trace := by
    rw [htr]; rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  exact ⟨hsimp, hst, hfn, htr, N4_1.trace_path_subset hg, hnp⟩

/-! ### 2. Ambient heights & exposed-bank invariant along `ambCursor` -/

/-- The exact boundary-height identity linking `(ambientWord p k s).heights k` and `(p.actual k).heights k`:
on every unmarked point `y ≠ 0`, `(ambientWord p k s).heights k y + s.sign * (2 * lp k) = (p.actual k).heights k y`.
And on an active flank with `cum = 0` on `s.opp`, `-s.sign * lam k + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k)`! -/
theorem flank_height_shift_eq (k : ℝ) (hk : 0 < k) (s : Side) :
    s.opp.sign * lam k + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k) := by
  have hopp : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  rw [hopp]
  have hlp : 2 * lp k = (k / 2) * lam k := two_lp_eq_half_k_lam hk
  rw [hlp]; unfold avoid; ring

/-- The exact rear-bank connector height identity: if `v.cum s.opp |x| = -(p.wall s).val |y|`,
then `v.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + (p.wall s).val |y|)`. -/
theorem connector_rear_height_shift_eq (k : ℝ) (hk : 0 < k) (s : Side) (u_val : ℝ) :
    s.opp.sign * lam k * (1 + (-u_val)) + s.sign * (2 * lp k) =
      s.sign * lam k * (1 + avoid k + u_val) := by
  have hopp : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  have hfl := flank_height_shift_eq k hk s
  rw [hopp] at hfl ⊢
  linarith

/-- Unified geometric, conformal, and boundary-height invariant for an active (uncompleted)
`Cursor` `c` along `ambCursor p k s h`. -/
structure AmbGeom (p : Profile) (k : ℝ) (s : Side) (h : HField) (c : Cursor) : Prop where
  live : N42_1LiveChart.LiveChart c
  profile : N42_1RayProfile.Profile c
  simplePast : c.past.Nontrivial → c.past.Simple
  pastStart : c.past.start = pt 0
  pastSub : c.past.trace ⊆ closure half
  pastAvoidOpp : Disjoint c.past.realTrace s.opp.ray
  bdryToBdry : ∀ z ∈ closure half \ half, c.chart z ∈ (closure half \ half) ∪ c.past.trace
  holo : DifferentiableOn ℂ (localCoord c.chart) H
  mapsH : MapsTo (localCoord c.chart) H H
  injH : InjOn (localCoord c.chart) H
  fieldLift : ∃ α : ℂ → ℝ, Lift H (localCoord c.chart) α ∧
    (∀ x ∈ s.opp.ray, c.chart (realPt x) ∉ c.past.trace → Tendsto α (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
    c.h = coordField hWin (localCoord c.chart) α (chi k) (shift h (-s.sign * (2 * lp k)))
  /-- Off a finite exceptional set `S` containing `c.w.marks`, every `x ∈ d.ray \ S` is either:
      - free (`c.chart (realPt x) ∉ c.past.trace`) with original height/cumulative, OR
      - on `c.past.trace`, with `0 ≤ c.w.cum d |x|` and (for `d = s.opp`) locally constant
        connector/active-flank height reading! -/
  heights : ∃ S : Set ℝ, S.Finite ∧ c.w.marks ⊆ S ∧
    ∀ (d : Side) (x : ℝ), x ∈ d.ray → x ∉ S →
      (c.chart (realPt x) ∉ c.past.trace →
        ∃ y ∈ d.ray, y ∉ (ambientWord p k s).marks ∧ c.chart (realPt x) = realPt y ∧
          c.w.cum d |x| = (ambientWord p k s).cum d |y|) ∧
      (c.chart (realPt x) ∈ c.past.trace →
        0 ≤ c.w.cum d |x| ∧
        (d = s.opp →
          (∃ v ≤ (0 : ℝ),
            (∀ᶠ x' in 𝓝 x, c.chart (realPt x') ∈ s.physicalRay ∧
              (p.wall s).val |(value (c.chart (realPt x'))).re| = v) ∧
            c.w.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∨
          ((∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', c.chart (realPt x'') ∈ s.physicalRay)) ∧
            c.w.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k))))
  /-- Before any ready (active) step, every `x ∈ s.ray` is fresh off `c.past.trace`. -/
  sRayFresh : c.w.ready → ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace
  /-- Near the physical origin `pt 0` along the `s.opp`-bank of `c.past.trace`, `physExposed` is 0
      (i.e. whenever `c.past.Nontrivial`, every `x ∈ s.opp.ray` sufficiently close to the preimage of
      `pt 0` either has `¬ original` or has `(p.wall s).val = 0`). Recorded cleanly as: for any
      `x₀ ∈ s.opp.ray` with `c.chart (realPt x₀) = pt 0`, near `x₀` on the `c.past.trace` side
      (`x` between `x₀` and `0`) either `¬ original` or `(p.wall s).val = 0`! -/
  nearOriginZero : ∀ x₀ : ℝ, x₀ ∈ s.opp.ray → c.chart (realPt x₀) = pt 0 →
    ∃ δ > 0, ∀ x : ℝ, x ∈ s.opp.ray → |x| < |x₀| → |x₀| - δ < |x| →
      ((∀ᶠ x' in 𝓝 x, c.chart (realPt x') ∈ s.physicalRay ∧
        (p.wall s).val |(value (c.chart (realPt x'))).re| = 0) ∨
       (∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', c.chart (realPt x'') ∈ s.physicalRay)))

/-- Whenever `AmbGeom p k s h c` holds and `c.w.ordered`, `¬ c.w.ready`, and `avoid k ≤ c.w.cum s.opp 0`,
EVERY point of `s.ray` is fresh (`c.chart (realPt x) ∉ c.past.trace`)! -/
theorem ambGeom_sRayFresh_of_not_ready {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hnr : ¬ c.w.ready)
    (hopp0 : avoid k ≤ c.w.cum s.opp 0) :
    ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace := by
  have hopp_gt : -2 < c.w.cum s.opp 0 := by unfold avoid at hopp0; linarith [hk.1]
  have hs_le : c.w.cum s 0 ≤ -2 := by
    by_contra hgt; push_neg at hgt
    apply hnr; refine N61_1.ready_of hwo fun d => ?_
    by_cases hds : d = s
    · rw [hds]; exact hgt
    · have hdo : d = s.opp := eq_opp_of_ne hds
      rw [hdo]; exact hopp0 |> fun _ => hopp_gt
  obtain ⟨S, hSfin, -, hSh⟩ := hg.heights
  set L := sInf (ENNReal.ofReal ∘ abs '' (c.w.sites s ∩ s.ray))
  have hL : 0 < L := N42_1ForwardFresh.length_positive hwo s
  intro x hx
  have hx0 : 0 < |x| := abs_pos.2 fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
  -- Choose `d > 0` strictly below `|x|`, strictly below `L`, and avoiding the finite set `|S|`:
  have hex_d : ∃ d : ℝ, 0 < d ∧ d < |x| ∧ ENNReal.ofReal d < L ∧ s.sign * d ∉ S := by
    have hupper : ∃ B : ℝ, 0 < B ∧ B < |x| ∧ ENNReal.ofReal B < L := by
      by_cases ht : L = ⊤
      · exact ⟨|x| / 2, by positivity, by linarith, ht.symm ▸ ENNReal.ofReal_lt_top⟩
      · have hLp : 0 < L.toReal := ENNReal.toReal_pos hL.ne' ht
        refine ⟨min (|x| / 2) (L.toReal / 2), lt_min (by positivity) (by positivity),
          (min_le_left _ _).trans_lt (by linarith), ?_⟩
        calc ENNReal.ofReal (min (|x| / 2) (L.toReal / 2))
            < ENNReal.ofReal L.toReal := (ENNReal.ofReal_lt_ofReal_iff hLp).2 ((min_le_right _ _).trans_lt (by linarith))
          _ = L := ENNReal.ofReal_toReal ht
    obtain ⟨B, hB0, hBx, hBL⟩ := hupper
    have hinf : (Ioo (0 : ℝ) B).Infinite := Set.Ioo_infinite hB0
    have hfin_pre : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
      hSfin.preimage fun a _ b _ h => mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h
    obtain ⟨d, hdIoo, hdS⟩ := (hinf.diff hfin_pre).nonempty
    exact ⟨d, hdIoo.1, hdIoo.2.trans hBx, (ENNReal.ofReal_le_ofReal hdIoo.2.le).trans_lt hBL, hdS⟩
  obtain ⟨d, hd0, hdx, hdL, hdS⟩ := hex_d
  set y := s.sign * d
  have hy : y ∈ s.ray := by
    show 0 < s.sign * (s.sign * d); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hd0
  have hyabs : |y| = d := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hd0]
  have hyfresh : c.chart (realPt y) ∉ c.past.trace := by
    intro htr
    have hge0 := (hSh s y hy hdS).2 htr |>.1
    have hcum := N42_1ForwardGeometry.cum_constant_before_vertex hwo s (abs_nonneg y) (hyabs.symm ▸ hdL)
    linarith
  exact (hg.profile.2.2.2 s y x hy hx (hyabs.symm ▸ hdx) hyfresh).1

/-- Base case `n = 0`: `ambBegin p k s h` satisfies `AmbGeom p k s h`. -/
theorem ambGeom_zero {p : Profile} {k : ℝ} {s : Side} (hp : p.valid) (h : HField) :
    AmbGeom p k s h (ambBegin p k s h) := by
  have hconst : Curve.const (pt 0) = Curve.ofRaw (N1_1.rawOf (continuousOn_const (c := pt 0))) :=
    N1_1.ofFun_eq_rawOf continuousOn_const
  have htr0 : (Curve.const (pt 0)).trace = {pt 0} := by
    rw [hconst, N4_1.trace_ofRaw]
    ext z; simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨_, hu⟩ => hu.symm, fun hz => ⟨0, hz.symm⟩⟩
  have hst0 : (Curve.const (pt 0)).start = pt 0 := by rw [hconst, N4_3Rep.start_ofRaw]; rfl
  have hfn0 : (Curve.const (pt 0)).finish = pt 0 := by rw [hconst, N4_3Rep.finish_ofRaw]; rfl
  have hnot_nt : ¬ (Curve.const (pt 0)).Nontrivial := by
    intro hnt; rw [Curve.Nontrivial, htr0] at hnt
    obtain ⟨a, ha, b, hb, hne⟩ := hnt; exact hne (ha.trans hb.symm)
  have hpast : (ambBegin p k s h).past.trace = {pt 0} := htr0
  have hno : ∀ x : ℝ, x ≠ 0 → realPt x ∉ (ambBegin p k s h).past.trace := fun x hx hm => by
    rw [hpast] at hm
    exact hx (N61_1.realPt_injective hm)
  have hray0 : ∀ {d : Side} {x : ℝ}, x ∈ d.ray → x ≠ 0 := fun hx h0 => by
    rw [h0] at hx
    simp [Side.ray] at hx
  have hlive : N42_1LiveChart.LiveChart (ambBegin p k s h) :=
    ⟨continuousOn_id, mapsTo_id _, injOn_id _,
      fun z hz hmem => by
        rw [hpast] at hmem
        have h1 : z = realPt 0 := hmem
        exact N15_6P.realPt_not_half 0 (h1 ▸ hz),
      hfn0.symm, rfl, fun hm => by
        rw [hpast] at hm
        have h1 : pole = pt 0 := hm
        exact OnePoint.coe_ne_infty (0 : ℂ) h1.symm⟩
  have hprof : N42_1RayProfile.Profile (ambBegin p k s h) :=
    ⟨mapsTo_id _, by rw [hpast]; exact mem_singleton _,
      fun d x hx _ => ⟨x, hx, rfl, fun z hz hzm => (hno z (hray0 hz) hzm).elim⟩,
      fun d x x' hx hx' hlt _ => ⟨hno x' (hray0 hx'), by
        show |x| < |x'|
        exact hlt⟩⟩
  have hloc_id : EqOn (localCoord id) (fun z : ℂ => z) H := fun z _ => rfl
  have hlift : Lift H (localCoord id) (fun _ => 0) := by
    refine ⟨continuousOn_const, fun z hz => ?_⟩
    have hd : deriv (localCoord id) z = 1 := by
      rw [hloc_id.deriv QuantumZipper.isOpen_H hz, deriv_id'']
    rw [hd]; exact ⟨one_ne_zero, by simp [cis]⟩
  have hfld : shift h (-s.sign * (2 * lp k)) =
      coordField hWin (localCoord id) (fun _ => 0) (chi k) (shift h (-s.sign * (2 * lp k))) := by
    have h1 : pullAdd hWin (localCoord id) (fun _ => -chi k * (0 : ℝ))
        (shift h (-s.sign * (2 * lp k))) =
        pullAdd hWin (fun z => z) (fun _ => 0) (shift h (-s.sign * (2 * lp k))) :=
      N4_6FieldRead.pullAdd_congr_on _ hloc_id fun _ _ => mul_zero _
    exact ((h1.trans (N4_6.pullAdd_id le_rfl (fun _ => (0 : ℝ)) (fun _ => rfl) _)).trans
      (N21_2.restrictField_self _)).symm
  refine ⟨hlive, hprof, fun hnt => (hnot_nt hnt).elim, hst0,
    by rw [hpast]; exact singleton_subset_iff.2 N6_6.pt_zero_mem_closure_half,
    Set.disjoint_left.2 fun x hx hxr => hno x (hray0 hxr) hx,
    fun z hz => Or.inl hz,
    differentiableOn_id.congr hloc_id, fun z hz => hz,
    fun z₁ _ z₂ _ h => h,
    ⟨fun _ => 0, hlift, fun _ _ _ => tendsto_const_nhds, hfld⟩,
    ⟨(ambientWord p k s).marks, N4_1.marks_finite _, Subset.rfl,
      fun d x hx hxm => ⟨fun _ => ⟨x, hx, hxm, rfl, rfl⟩,
        fun hm => (hno x (hray0 hx) hm).elim⟩⟩,
    fun _ x hx => hno x (hray0 hx),
    fun x₀ hx₀ h0 => (hray0 hx₀ (N61_1.realPt_injective h0)).elim⟩

/-- Helper: `Lift H f a` and `Lift H f b` agreeing in the limit at a single real point `x`
are identically equal on `H`! -/
theorem lift_eq_of_tendsto_zero {f : ℂ → ℂ} {a b : ℂ → ℝ}
    (ha : Lift H f a) (hb : Lift H f b) {x : ℝ}
    (hlim : Tendsto (fun z => a z - b z) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    EqOn a b H := by
  have hc : ContinuousOn (fun z => a z - b z) H := ha.1.sub hb.1
  have hmaps : MapsTo (fun z => a z - b z) H N4_5.TT := by
    intro z hz
    obtain ⟨hne, hA⟩ := ha.2 z hz
    obtain ⟨_, hB⟩ := hb.2 z hz
    have he : cis (a z) = cis (b z) :=
      mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hne) (hA.symm.trans hB)
    unfold cis at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [Complex.mul_im] at him
    have hdiff : a z - b z = (n : ℝ) * (2 * Real.pi) := by linarith
    change a z - b z ∈ N4_5.TT
    rw [hdiff]; exact N4_5.mem_TT n
  have hconst : ∀ z ∈ H, ∀ u ∈ H, a z - b z = a u - b u := fun z hz u hu =>
    InteractingSLE.convex_H.isPreconnected.constant_of_mapsTo N4_5.isDiscrete_TT hc hmaps hz hu
  haveI : NeBot (𝓝[H] (x : ℂ)) := N4_5X.nhdsWithin_QH_neBot x
  intro z hz
  have hlim' : Tendsto (fun u => a u - b u) (𝓝[H] (x : ℂ)) (𝓝 (a z - b z)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu => hconst z hz u hu)
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim' hlim)

/-- Chain rule for `Lift`: composing `Lift H f α` and `Lift H g β` gives `Lift H (f ∘ g) (fun z => α (g z) + β z)`. -/
theorem lift_comp_H {f g : ℂ → ℂ} {α β : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f H) (hα : Lift H f α)
    (hg : DifferentiableOn ℂ g H) (hgm : MapsTo g H H) (hβ : Lift H g β) :
    Lift H (f ∘ g) (fun z => α (g z) + β z) := by
  refine ⟨(hα.1.comp hg.continuousOn hgm).add hβ.1, fun z hz => ?_⟩
  have h1 := (hf.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hgm hz))).hasDerivAt
  have h2 := (hg.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  rw [(h1.comp z h2).deriv]
  exact N4_5X.argOf_mul (hα.2 (g z) (hgm hz)) (hβ.2 z hz)

/-- Step preservation of `AmbGeom` under a finite `connect` step (`¬ c.w.ready`, `E ≠ ∅`)! -/
theorem ambGeom_connect_step {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hnr : ¬ c.w.ready)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k ≤ c.w.cum s.opp r)
    (hne : (c.w.sites s ∩ s.ray).Nonempty) :
    AmbGeom p k s h (c.connect k s) := by
  have hemp : c.w.sites s ∩ s.ray ≠ ∅ := nonempty_iff_ne_empty.1 hne
  have hfresh := ambGeom_sRayFresh_of_not_ready hk hg hwo hnr (hopp 0 le_rfl)
  obtain ⟨x₀, hx₀, hinf, hd0, hmin⟩ := N42_1ForwardGeometry.nearest_vertex hwo s hne
  set d := sInf (abs '' (c.w.sites s ∩ s.ray))
  have hd_eq : d = |x₀| := by
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hr⟩ => hr ▸ abs_nonneg _⟩ ⟨x₀, hx₀, rfl⟩)
      (le_csInf (hne.image abs) ?_)
    rintro _ ⟨y, hy, rfl⟩; exact hmin y hy
  have hd_pos : 0 < d := hd_eq.symm ▸ hd0
  set y₀ : ℝ := s.sign * d
  have hy₀_abs : |y₀| = d := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hd_pos]
  have hy₀_ne : y₀ ≠ 0 := fun h0 => hd_pos.ne' (by rw [← hy₀_abs, h0, abs_zero])
  have hofReal_d : ENNReal.ofReal d = sInf (ENNReal.ofReal ∘ abs '' (c.w.sites s ∩ s.ray)) := by
    rw [hd_eq, hinf]
  have hconn_eq : c.connect k s =
      ⟨c.chart ∘ translate y₀, c.w.atNewRoot k y₀,
       pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h,
       c.past.join ((linePiece 0 y₀).map c.chart), false⟩ := by
    unfold Cursor.connect; rw [if_neg hemp]
  rw [hconn_eq]
  have hline_raw : linePiece 0 y₀ = Curve.ofRaw (N42_1RecordOperations.rawLine y₀) :=
    (N42_1RecordOperations.linePiece_eq y₀).symm
  have hline_tr : (linePiece 0 y₀).trace = realPt '' uIcc 0 y₀ := by
    rw [hline_raw, N4_1.trace_ofRaw]
    ext z; constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u : ℝ) * y₀, ?_, rfl⟩
      by_cases hy : 0 ≤ y₀
      · rw [uIcc_of_le hy]; exact ⟨mul_nonneg u.2.1 hy, mul_le_of_le_one_left hy u.2.2⟩
      · rw [uIcc_of_ge (le_of_not_ge hy)]
        exact ⟨by nlinarith [u.2.2], mul_nonpos_of_nonneg_of_nonpos u.2.1 (le_of_not_ge hy)⟩
    · rintro ⟨v, hv, rfl⟩
      have hu : v / y₀ ∈ unitInterval := by
        by_cases hy : 0 < y₀
        · rw [uIcc_of_le hy.le] at hv
          exact ⟨div_nonneg hv.1 hy.le, (div_le_one hy).2 hv.2⟩
        · have hyn : y₀ < 0 := lt_of_le_of_ne (le_of_not_gt hy) hy₀_ne
          rw [uIcc_of_ge hyn.le] at hv
          exact ⟨div_nonneg_of_nonpos hv.2 hyn.le, (div_le_one_of_neg hyn).2 hv.1⟩
      refine ⟨⟨v / y₀, hu⟩, ?_⟩
      show realPt (v / y₀ * y₀) = realPt v
      rw [div_mul_cancel₀ _ hy₀_ne]
  have hline_sub : (linePiece 0 y₀).trace ⊆ closure half := by
    rw [hline_tr]; rintro _ ⟨v, -, rfl⟩; exact N9_8.realPt_mem_closure_half v
  have hline_st : (linePiece 0 y₀).start = realPt 0 := by
    rw [hline_raw, N4_3Rep.start_ofRaw]
    show realPt (((0 : unitInterval) : ℝ) * y₀) = realPt 0
    rw [show ((0 : unitInterval) : ℝ) * y₀ = 0 from zero_mul _]
  have hline_fn : (linePiece 0 y₀).finish = realPt y₀ := by
    rw [hline_raw, N4_3Rep.finish_ofRaw]
    show realPt (((1 : unitInterval) : ℝ) * y₀) = realPt y₀
    rw [show ((1 : unitInterval) : ℝ) * y₀ = y₀ from one_mul _]
  have hline_simp : (linePiece 0 y₀).Simple := by
    rw [hline_raw]
    refine N4_5B.simple_ofRaw fun u v heq => ?_
    have h1 : (u : ℝ) * y₀ = (v : ℝ) * y₀ := N61_1.realPt_injective heq
    exact Subtype.ext (mul_right_cancel₀ hy₀_ne h1)
  have hline_fresh : ∀ z ∈ (linePiece 0 y₀).trace, z ≠ realPt 0 → c.chart z ∉ c.past.trace := by
    rw [hline_tr]; rintro _ ⟨v, hv, rfl⟩ hv0
    have hv_ne : v ≠ 0 := fun h0 => hv0 (by rw [h0])
    have hv_ray : v ∈ s.ray := by
      cases s with
      | left =>
        have hyn : y₀ ≤ 0 := by simp [y₀, Side.sign]; linarith
        rw [uIcc_of_ge hyn] at hv
        show 0 < Side.left.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.2 hv_ne
      | right =>
        have hyp : 0 ≤ y₀ := by simp [y₀, Side.sign]; linarith
        rw [uIcc_of_le hyp] at hv
        show 0 < Side.right.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.1 (Ne.symm hv_ne)
    exact hfresh v hv_ray
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmap_tr : ((linePiece 0 y₀).map c.chart).trace = (c.chart ∘ realPt) '' uIcc 0 y₀ := by
    rw [N4_1.trace_map_compact hK hline_sub hg.live.continuous, hline_tr, Set.image_comp]
  have hmap_st : ((linePiece 0 y₀).map c.chart).start = c.past.finish := by
    rw [(ends_map_on hK hg.live.continuous hline_sub).1, hline_st, hg.live.tip]
  have hmap_fn : ((linePiece 0 y₀).map c.chart).finish = c.chart (realPt y₀) := by
    rw [(ends_map_on hK hg.live.continuous hline_sub).2, hline_fn]
  have hjoin_tr : (c.past.join ((linePiece 0 y₀).map c.chart)).trace =
      c.past.trace ∪ (c.chart ∘ realPt) '' uIcc 0 y₀ := by
    rw [N42_1JoinGeometry.trace_join hmap_st.symm, hmap_tr]
  have hjoin_fn : (c.past.join ((linePiece 0 y₀).map c.chart)).finish = c.chart (realPt y₀) := by
    rw [N31_6.finish_join hmap_st.symm, hmap_fn]
  have hjoin_st : (c.past.join ((linePiece 0 y₀).map c.chart)).start = pt 0 := by
    rw [N31_6.start_join hmap_st.symm, hg.pastStart]
  have hin_old : ∀ q ∈ c.past.trace, q ∈ (c.past.join ((linePiece 0 y₀).map c.chart)).trace :=
    fun q hq => by rw [hjoin_tr]; exact Or.inl hq
  have hin_new : ∀ v ∈ uIcc 0 y₀, c.chart (realPt v) ∈
      (c.past.join ((linePiece 0 y₀).map c.chart)).trace :=
    fun v hv => by rw [hjoin_tr]; exact Or.inr ⟨v, hv, rfl⟩
  have hch_eq : ∀ u : ℝ, (c.chart ∘ translate y₀) (realPt u) = c.chart (realPt (u + y₀)) :=
    fun u => congrArg c.chart (translate_realPt y₀ u)
  have htr_aff : translate y₀ = N17_2Chart.aff 1 y₀ := translate_eq_aff y₀
  have htr_c : ContinuousOn (translate y₀) (closure half) := by
    rw [htr_aff]; exact (N17_2Chart.continuous_aff one_pos y₀).continuousOn
  have htr_m : MapsTo (translate y₀) (closure half) (closure half) := by
    rw [htr_aff]; exact N17_2Chart.mapsTo_aff one_pos y₀
  have htr_H : MapsTo (translate y₀) half half := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z + y₀, N5_2L.add_real_mem hz y₀, rfl⟩
  have htr_inj : InjOn (translate y₀) half := by
    rintro _ ⟨z₁, _, rfl⟩ _ ⟨z₂, _, rfl⟩ heq
    exact congrArg pt (add_right_cancel (OnePoint.coe_injective heq))
  have hlive' : N42_1LiveChart.LiveChart
      ⟨c.chart ∘ translate y₀, c.w.atNewRoot k y₀,
       pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h,
       c.past.join ((linePiece 0 y₀).map c.chart), false⟩ :=
    N42_1LiveChart.compose_live hg.live hg.profile htr_c htr_m htr_H htr_inj
      (fun z hz hmem => by
        rw [hline_tr] at hmem; obtain ⟨v, -, hv⟩ := hmem
        exact N15_6P.realPt_not_half v (hv.symm ▸ htr_H hz))
      (by rw [hline_fn]; exact translate_pt_zero y₀)
      rfl
      hline_sub
      (by rw [hline_tr]; rintro ⟨v, -, hv⟩; exact OnePoint.coe_ne_infty (v : ℂ) hv)
      hline_fresh rfl (by rw [hjoin_tr, hline_tr, Set.image_comp]) (by rw [hjoin_fn, hline_fn])
  have hprof' : N42_1RayProfile.Profile
      ⟨c.chart ∘ translate y₀, c.w.atNewRoot k y₀,
       pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h,
       c.past.join ((linePiece 0 y₀).map c.chart), false⟩ :=
    N42_1ConnectorProfile.connector_profile hg.profile s hd_pos.le hfresh rfl hjoin_tr
  have hmap_simp : ((linePiece 0 y₀).map c.chart).Simple := by
    have hinj_c : InjOn c.chart (linePiece 0 y₀).trace :=
      (N42_1LiveChart.injOn_free_root hg.live hg.profile).mono
        (show (linePiece 0 y₀).trace ⊆ {z ∈ closure half | z = realPt 0 ∨ c.chart z ∉ c.past.trace} from
          fun z hz => ⟨hline_sub hz, (em (z = realPt 0)).imp id (hline_fresh z hz)⟩)
    exact simple_map_of_injOn hg.live.continuous hline_sub hinj_c hline_simp
  have hsimp' : (c.past.join ((linePiece 0 y₀).map c.chart)).Nontrivial →
      (c.past.join ((linePiece 0 y₀).map c.chart)).Simple := fun _ => by
    by_cases hnt : c.past.Nontrivial
    · refine N42_1JoinGeometry.simple_join (hg.simplePast hnt) hmap_simp hmap_st.symm ?_
      rintro z ⟨hz1, hz2⟩
      rw [hmap_tr] at hz2; obtain ⟨v, hv, rfl⟩ := hz2
      by_cases hv0 : v = 0
      · rw [hv0, Function.comp_apply]; exact hg.live.tip
      · exact (hline_fresh (realPt v) (by rw [hline_tr]; exact ⟨v, hv, rfl⟩)
          (fun h0 => hv0 (N61_1.realPt_injective h0)) hz1).elim
    · rw [N42_1JoinGeometry.join_trivial_left hmap_st.symm hnt]; exact hmap_simp
  have havoid' : Disjoint (c.past.join ((linePiece 0 y₀).map c.chart)).realTrace s.opp.ray := by
    rw [Set.disjoint_left]; intro z hz hzr
    rw [Curve.realTrace, mem_preimage, hjoin_tr] at hz
    rcases hz with hz1 | ⟨v, hv, hveq⟩
    · exact Set.disjoint_left.1 hg.pastAvoidOpp hz1 hzr
    · by_cases hv0 : v = 0
      · rw [hv0, Function.comp_apply] at hveq
        have h1 : realPt z ∈ c.past.trace := by rw [← hveq]; exact hg.profile.2.1
        exact Set.disjoint_left.1 hg.pastAvoidOpp h1 hzr
      · have hv_ray : v ∈ s.ray := by
          cases s with
          | left =>
            have hyn : y₀ ≤ 0 := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_ge hyn] at hv
            show 0 < Side.left.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.2 hv0
          | right =>
            have hyp : 0 ≤ y₀ := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_le hyp] at hv
            show 0 < Side.right.sign * v; simp [Side.sign]; exact lt_of_le_of_ne hv.1 (Ne.symm hv0)
        obtain ⟨q, hq, hqeq, _⟩ := hg.profile.2.2.1 s v hv_ray (hfresh v hv_ray)
        have hqz : q = z := N61_1.realPt_injective (hqeq.symm.trans hveq)
        rw [hqz] at hq
        cases s <;> simp [Side.opp, Side.ray, Side.sign] at hq hzr <;> linarith
  have hbdry' : ∀ z ∈ closure half \ half,
      (c.chart ∘ translate y₀) z ∈ (closure half \ half) ∪ (c.past.join ((linePiece 0 y₀).map c.chart)).trace := by
    intro z hz
    have htz : translate y₀ z ∈ closure half \ half := by
      refine ⟨htr_m hz.1, fun hH => hz.2 ?_⟩
      obtain ⟨w, hw, hwq⟩ := hH
      rcases N1_1.mem_cl_cases hz.1 with rfl | ⟨u, hu, rfl⟩
      · exact (OnePoint.coe_ne_infty w hwq).elim
      · have hwu : w = u + y₀ := OnePoint.coe_injective hwq
        refine ⟨u, ?_, rfl⟩
        have h1 : 0 < w.im := hw
        rw [hwu, Complex.add_im, Complex.ofReal_im, add_zero] at h1
        exact h1
    rcases hg.bdryToBdry _ htz with hb | hp'
    · exact Or.inl hb
    · exact Or.inr (hin_old _ hp')
  have hloc_comp : EqOn (localCoord (c.chart ∘ translate y₀)) (fun z => localCoord c.chart (z + (y₀ : ℂ))) H :=
    fun _ _ => rfl
  have htr_d : DifferentiableOn ℂ (fun z : ℂ => z + (y₀ : ℂ)) H := (differentiable_id.add_const _).differentiableOn
  have htr_mH : MapsTo (fun z : ℂ => z + (y₀ : ℂ)) H H := fun z hz => N5_2L.add_real_mem hz y₀
  have htr_iH : InjOn (fun z : ℂ => z + (y₀ : ℂ)) H := fun _ _ _ _ heq => add_right_cancel heq
  have hholo' : DifferentiableOn ℂ (localCoord (c.chart ∘ translate y₀)) H :=
    (hg.holo.comp htr_d htr_mH).congr hloc_comp
  have hmapsH' : MapsTo (localCoord (c.chart ∘ translate y₀)) H H := fun z hz => by
    rw [hloc_comp hz]; exact hg.mapsH (htr_mH hz)
  have hinjH' : InjOn (localCoord (c.chart ∘ translate y₀)) H := fun z₁ hz₁ z₂ hz₂ heq => by
    rw [hloc_comp hz₁, hloc_comp hz₂] at heq
    exact add_right_cancel (hg.injH (htr_mH hz₁) (htr_mH hz₂) heq)
  obtain ⟨α, hα_lift, hα_lim, hα_fld⟩ := hg.fieldLift
  have hlift' : ∃ α' : ℂ → ℝ, Lift H (localCoord (c.chart ∘ translate y₀)) α' ∧
      (∀ x ∈ s.opp.ray, (c.chart ∘ translate y₀) (realPt x) ∉ (c.past.join ((linePiece 0 y₀).map c.chart)).trace →
        Tendsto α' (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      pullAdd hWin (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) c.h =
        coordField hWin (localCoord (c.chart ∘ translate y₀)) α' (chi k) (shift h (-s.sign * (2 * lp k))) := by
    refine ⟨fun z => α (z + (y₀ : ℂ)), ?_, ?_, ?_⟩
    · have htr_lift : Lift H (fun z : ℂ => z + (y₀ : ℂ)) (fun _ => 0) :=
        ⟨continuousOn_const, fun z _ => by
          rw [show deriv (fun w : ℂ => w + (y₀ : ℂ)) z = 1 from by simpa using (hasDerivAt_id z).add_const (y₀ : ℂ) |>.deriv]
          exact ⟨one_ne_zero, by simp [cis]⟩⟩
      have hcL := lift_comp_H hg.holo hα_lift htr_d htr_mH htr_lift
      refine ⟨hcL.1.congr fun z _ => by simp, fun z hz => ?_⟩
      have h2 := hcL.2 z hz
      simp only [add_zero] at h2
      rw [hloc_comp.deriv QuantumZipper.isOpen_H hz]
      exact h2
    · intro x hx hfr
      rw [hch_eq] at hfr
      have hxy_out : x + y₀ ∉ uIcc 0 y₀ := fun hmem => hfr (hin_new _ hmem)
      have hxy_ray : x + y₀ ∈ s.opp.ray := N42_1ConnectorProfile.same_side_outside hx hxy_out
      have hxy_fr : c.chart (realPt (x + y₀)) ∉ c.past.trace := fun hm => hfr (hin_old _ hm)
      have ht : Tendsto (fun z : ℂ => z + (y₀ : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + y₀ : ℝ) : ℂ)) := by
        have hc : Continuous fun z : ℂ => z + (y₀ : ℂ) := continuous_id.add continuous_const
        rw [Complex.ofReal_add]
        exact (hc.continuousAt (x := (x : ℂ))).continuousWithinAt.tendsto_nhdsWithin htr_mH
      exact (hα_lim (x + y₀) hxy_ray hxy_fr).comp ht
    · rw [hα_fld]; unfold coordField
      rw [N4_6FieldCompose.pullAdd_comp hg.holo hg.injH hg.mapsH (hα_lift.1.const_mul _)
        htr_d htr_iH htr_mH continuousOn_const]
      exact N4_6FieldRead.pullAdd_congr_on _ hloc_comp.symm fun z _ => by simp
  have hsRayFresh' : ∀ x ∈ s.ray, (c.chart ∘ translate y₀) (realPt x) ∉
      (c.past.join ((linePiece 0 y₀).map c.chart)).trace := by
    intro x hx hmem
    have hxy_ray : x + y₀ ∈ s.ray := by
      show 0 < s.sign * (x + y₀); rw [mul_add]; exact add_pos hx (by
        show 0 < s.sign * (s.sign * d); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hd_pos)
    have hxy_out : x + y₀ ∉ uIcc 0 y₀ := N42_1ConnectorProfile.outside_of_same_side hx hxy_ray
    rw [hch_eq, hjoin_tr] at hmem
    rcases hmem with hm1 | ⟨v, hv, hveq⟩
    · exact hfresh (x + y₀) hxy_ray hm1
    · have hv_eq := N42_1RayProfile.free_fiber hg.profile hxy_ray (hfresh (x + y₀) hxy_ray)
        (show (v : ℂ) ∈ Hbar by simp [Hbar]) hveq
      exact hxy_out ((Complex.ofReal_injective hv_eq) ▸ hv)
  -- Heights off finite `S' := (c.w.atNewRoot k y₀).marks ∪ (fun m => m - y₀) '' S ∪ {-y₀, y₀}`!
  have hord' : (c.w.atNewRoot k y₀).ordered := N5_2.word_ordered _ _ _ _
  have hw_s_le : c.w.cum s 0 ≤ -2 := by
    have hopp0 : -2 < c.w.cum s.opp 0 := by have := hopp 0 le_rfl; unfold avoid at this; linarith [hk.1]
    by_contra hgt; push_neg at hgt
    apply hnr; refine N61_1.ready_of hwo fun t => ?_
    by_cases hts : t = s
    · rw [hts]; exact hgt
    · have hto : t = s.opp := eq_opp_of_ne (by assumption)
      rw [hto]; exact hopp0
  obtain ⟨S, hSfin, hSmarks, hSh⟩ := hg.heights
  -- Constant wall value `v_conn := c.w.cum s 0 + 2 ≤ 0` along the open connector `(0, y₀)`:
  have hconn_val : ∀ v ∈ s.ray, |v| < d →
      c.chart (realPt v) ∈ s.physicalRay ∧
      (p.wall s).val |(value (c.chart (realPt v))).re| = c.w.cum s 0 + 2 := by
    intro v hv hvd
    obtain ⟨y, hy, hcy, _⟩ := hg.profile.2.2.1 s v hv (hfresh v hv)
    refine ⟨hcy.symm ▸ ⟨y, hy, rfl⟩, ?_⟩
    -- Pick a sequence or nearby point `v' ∈ s.ray \ S` with `|v'| < d` and `c.chart (realPt v') = realPt y'`
    -- approaching `y` from the right (where `(p.wall s).val` is right-continuous!)!
    have hval_off : ∀ w ∈ s.ray, |w| < d → w ∉ S →
        (p.wall s).val |(value (c.chart (realPt w))).re| = c.w.cum s 0 + 2 := by
      intro w hw hwd hwS
      obtain ⟨yw, hyw, -, hcw, hcum_eq⟩ := (hSh s w hw hwS).1 (hfresh w hw)
      have hc1 := N42_1ForwardGeometry.cum_constant_before_vertex hwo s (abs_nonneg w)
        (by rw [← hofReal_d]; exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).2 hwd)
      have hc2 := ambientWord_cum_side hp k s (abs_nonneg yw)
      rw [hcw]
      show (p.wall s).val |yw| = _
      linarith
    -- Since `(c.chart ∘ realPt)` is continuous on `s.ray`, strictly increasing in `|·|`, and `v` has `|v| < d`,
    -- `y` is NOT a step of `(p.wall s)`? Wait: even better, for ALL `w ∈ s.ray \ S` with `|w| < d`,
    -- `(p.wall s).val |y_w| = c.w.cum s 0 + 2`; since `(p.wall s).val` is right-continuous and `|y_w| ↓ |y|`
    -- as `|w| ↓ |v|` (by `hg.profile.2.2.2` and `hg.live.continuous`!), taking `|w| ↓ |v|` along `w ∉ S` gives equality at `y`!
    have hy_re : |(value (c.chart (realPt v))).re| = |y| := by
      rw [hcy]; rfl
    rw [hy_re]
    -- Use `S_step := (p.wall s).steps.map Prod.fst` finite: pick `w` with `|v| < |w| < d`, `w ∉ S`, and
    -- `|y_w|` strictly below all steps of `p.wall s` greater than `|y|`!
    have hcont_y : ContinuousAt (fun r : ℝ => |(value (c.chart (realPt (s.sign * r)))).re|) |v| := by
      have hv_eq : s.sign * |v| = v := by
        rw [abs_eq_sign_mul (show 0 ≤ s.sign * v from le_of_lt hv), ← mul_assoc, N4_5G.sign_sq, one_mul]
      have hne_pole : c.chart (realPt (s.sign * |v|)) ≠ pole := by
        rw [hv_eq, hcy]; exact OnePoint.coe_ne_infty (y : ℂ)
      have hc_in : Continuous (fun r : ℝ => realPt (s.sign * r)) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      have hc1 : Continuous (fun r : ℝ => c.chart (realPt (s.sign * r))) :=
        hg.live.continuous.comp_continuous hc_in fun r => N9_8.realPt_mem_closure_half _
      have h2 : ContinuousAt (fun q : Sph => |(value q).re|) (c.chart (realPt (s.sign * |v|))) :=
        (continuous_abs.comp Complex.continuous_re).continuousAt.comp
          (N4_5.continuousAt_value hne_pole)
      exact ContinuousAt.comp (g := fun q : Sph => |(value q).re|)
        (f := fun r : ℝ => c.chart (realPt (s.sign * r))) h2 hc1.continuousAt
    let M_gt : Finset ℝ := ((p.wall s).steps.map Prod.fst).toFinset.filter (|y| < ·)
    obtain ⟨δ_y, hδy_pos, hδy_lt⟩ : ∃ δ_y > 0, ∀ i : (p.wall s).Idx, |y| < (p.wall s).pos i → |y| + δ_y < (p.wall s).pos i := by
      by_cases hm : M_gt.Nonempty
      · set b := M_gt.min' hm
        have hb : |y| < b := (Finset.mem_filter.1 (Finset.min'_mem M_gt hm)).2
        refine ⟨(b - |y|) / 2, by linarith, fun i hi => ?_⟩
        have hle : b ≤ (p.wall s).pos i := Finset.min'_le M_gt _
          (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩), hi⟩)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hm
        refine ⟨1, one_pos, fun i hi => ?_⟩
        have : (p.wall s).pos i ∈ M_gt :=
          Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩), hi⟩
        rw [hm] at this; exact (Finset.notMem_empty _ this).elim
    have hv_eq : s.sign * |v| = v := by
      rw [abs_eq_sign_mul (show 0 ≤ s.sign * v from le_of_lt hv), ← mul_assoc, N4_5G.sign_sq, one_mul]
    have hball_r : ∀ᶠ r : ℝ in 𝓝 |v|, |(value (c.chart (realPt (s.sign * r)))).re| ∈
        Ioo (|y| - δ_y) (|y| + δ_y) :=
      hcont_y.eventually (isOpen_Ioo.mem_nhds (by
        show |(value (c.chart (realPt (s.sign * |v|)))).re| ∈ _
        rw [hv_eq, hy_re]
        exact ⟨by linarith, by linarith⟩))
    obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.1 hball_r
    have hB_pos : |v| < min d (|v| + ε) := lt_min hvd (by linarith)
    have hinf : (Ioo |v| (min d (|v| + ε))).Infinite := Set.Ioo_infinite hB_pos
    have hfin_pre : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
      hSfin.preimage fun a _ b _ h => mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h
    obtain ⟨r, hrIoo, hrS⟩ := (hinf.diff hfin_pre).nonempty
    have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg v) hrIoo.1
    set w := s.sign * r
    have hw_ray : w ∈ s.ray := by
      show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr_pos
    have hw_abs : |w| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr_pos]
    have hwd : |w| < d := hw_abs.symm ▸ (hrIoo.2.trans_le (min_le_left _ _))
    have hval_w := hval_off w hw_ray hwd hrS
    have hlt_y : |y| < |(value (c.chart (realPt w))).re| := by
      have hmo := (hg.profile.2.2.2 s v w hv hw_ray (hw_abs.symm ▸ hrIoo.1) (hfresh v hv)).2
      rwa [hy_re] at hmo
    have hdist_r : dist r |v| < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hrIoo.1)]
      have := hrIoo.2.trans_le (min_le_right _ _); linarith
    have hhi_y : |(value (c.chart (realPt w))).re| < |y| + δ_y := (hε_ball hdist_r).2
    have hval_eq : (p.wall s).val |y| = (p.wall s).val |(value (c.chart (realPt w))).re| := by
      unfold Wall.val; congr 1
      refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun h1 => h1.trans hlt_y.le, fun h2 => ?_⟩ rfl rfl
      by_contra hgt; push_neg at hgt
      linarith [hδy_lt i hgt]
    rw [hval_eq, hval_w]
  let S' : Set ℝ := (c.w.atNewRoot k y₀).marks ∪ (fun m => m - y₀) '' S ∪ {-y₀, y₀}
  have hS'fin : S'.Finite :=
    ((N4_1.marks_finite _).union (hSfin.image _)).union (Set.toFinite _)
  have hheights' : ∃ S₀ : Set ℝ, S₀.Finite ∧ (c.w.atNewRoot k y₀).marks ⊆ S₀ ∧
      ∀ (t : Side) (x : ℝ), x ∈ t.ray → x ∉ S₀ →
        ((c.chart ∘ translate y₀) (realPt x) ∉ (c.past.join ((linePiece 0 y₀).map c.chart)).trace →
          ∃ y ∈ t.ray, y ∉ (ambientWord p k s).marks ∧ (c.chart ∘ translate y₀) (realPt x) = realPt y ∧
            (c.w.atNewRoot k y₀).cum t |x| = (ambientWord p k s).cum t |y|) ∧
        ((c.chart ∘ translate y₀) (realPt x) ∈ (c.past.join ((linePiece 0 y₀).map c.chart)).trace →
          0 ≤ (c.w.atNewRoot k y₀).cum t |x| ∧
          (t = s.opp →
            (∃ v ≤ (0 : ℝ),
              (∀ᶠ x' in 𝓝 x, (c.chart ∘ translate y₀) (realPt x') ∈ s.physicalRay ∧
                (p.wall s).val |(value ((c.chart ∘ translate y₀) (realPt x'))).re| = v) ∧
              (c.w.atNewRoot k y₀).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∨
            ((∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ translate y₀) (realPt x'') ∈ s.physicalRay)) ∧
              (c.w.atNewRoot k y₀).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k)))) := by
    refine ⟨S', hS'fin, fun x hx => Or.inl (Or.inl hx), fun t x hx hxS' => ?_⟩
    have hx_nm : x ∉ (c.w.atNewRoot k y₀).marks := fun hm => hxS' (Or.inl (Or.inl hm))
    have hxy_nS : x + y₀ ∉ S := fun hm => hxS' (Or.inl (Or.inr ⟨x + y₀, hm, by ring⟩))
    have hxy_nm : x + y₀ ∉ c.w.marks := fun hm => hxy_nS (hSmarks hm)
    have hx_ne0 : x ≠ 0 := fun h0 => by rw [h0] at hx; simp [Side.ray] at hx
    have hx_ne_neg : x ≠ -y₀ := fun h0 => hxS' (Or.inr (Or.inl h0))
    have hx_ne_pos : x ≠ y₀ := fun h0 => hxS' (Or.inr (Or.inr h0))
    have habs_ne : |x| ≠ d := by
      intro habs
      rcases abs_eq_abs.1 (habs.trans hy₀_abs.symm) with h1 | h2
      · exact hx_ne_pos h1
      · exact hx_ne_neg h2
    constructor
    · -- Free point `x` off the enlarged trace:
      intro hfr
      have hxy_out : x + y₀ ∉ uIcc 0 y₀ := fun hmem => hfr (by rw [hch_eq, hjoin_tr]; exact Or.inr ⟨x + y₀, hmem, rfl⟩)
      have hxy_ray : x + y₀ ∈ t.ray := N42_1ConnectorProfile.same_side_outside hx hxy_out
      have hxy_fr : c.chart (realPt (x + y₀)) ∉ c.past.trace := fun hm => hfr (by rw [hch_eq, hjoin_tr]; exact Or.inl hm)
      obtain ⟨y, hy, hym, hcy, hcum_y⟩ := (hSh t (x + y₀) hxy_ray hxy_nS).1 hxy_fr
      have hht := N42_1ConnectorRead.atNewRoot_heights hk.1 c.w x y₀ hx_ne0 hxy_nm
      rw [N42_1ConnectorRead.heights_side hord' k hx hx_nm,
          N42_1ConnectorRead.heights_side hwo k hxy_ray hxy_nm] at hht
      have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
      have hsig : t.sign ≠ 0 := by cases t <;> simp [Side.sign]
      have hcum' : (c.w.atNewRoot k y₀).cum t |x| = c.w.cum t |x + y₀| :=
        add_left_cancel (mul_left_cancel₀ (mul_ne_zero hsig hlam) hht)
      exact ⟨y, hy, hym, (hch_eq x).trans hcy, hcum'.trans hcum_y⟩
    · -- Exposed-bank point `x` on the enlarged trace:
      intro htr
      have ht_opp : t = s.opp := by
        by_contra hne_opp
        have hts : t = s := Classical.byContradiction fun h => hne_opp (eq_opp_of_ne h)
        exact hsRayFresh' x (hts ▸ hx) htr
      subst ht_opp
      rcases lt_or_gt_of_ne habs_ne with hlt_d | hgt_d
      · -- Inside the newly traversed connector (`|x| < d`)!
        have hrear := N42_1ConnectorRead.rear_cum_of_advance hk.1 hwo s hd_pos hx hlt_d hofReal_d.le hx_nm
        refine ⟨by linarith, fun _ => Or.inl ⟨c.w.cum s 0 + 2, by linarith, ?_, ?_⟩⟩
        · have hopen : IsOpen {x' : ℝ | x' ∈ s.opp.ray ∧ |x'| < d} :=
            (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
              (isOpen_lt continuous_abs continuous_const)
          filter_upwards [hopen.mem_nhds ⟨hx, hlt_d⟩] with x' ⟨hx'r, hx'd⟩
          have hx'y_ray : x' + y₀ ∈ s.ray := by
            have hsign : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
            cases s with
            | left =>
              have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              rw [abs_of_pos hx'p] at hx'd
              show 0 < Side.left.sign * (x' + Side.left.sign * d); simp [Side.sign]; linarith
            | right =>
              have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              rw [abs_of_neg hx'n] at hx'd
              show 0 < Side.right.sign * (x' + Side.right.sign * d); simp [Side.sign]; linarith
          have hx'y_abs : |x' + y₀| < d := by
            cases s with
            | left =>
              have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              have hneg : x' + y₀ < 0 := by simpa [Side.ray, Side.sign] using hx'y_ray
              rw [abs_of_pos hx'p] at hx'd; rw [abs_of_neg hneg]; simp [y₀, Side.sign]; linarith
            | right =>
              have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
              have hpos : 0 < x' + y₀ := by simpa [Side.ray, Side.sign] using hx'y_ray
              rw [abs_of_neg hx'n] at hx'd; rw [abs_of_pos hpos]; simp [y₀, Side.sign]; linarith
          rw [hch_eq x']
          exact hconn_val (x' + y₀) hx'y_ray hx'y_abs
        · rw [N42_1ConnectorRead.heights_side hord' k hx hx_nm, hrear]
          have := connector_rear_height_shift_eq k hk.1 s (c.w.cum s 0 + 2)
          convert this using 2; ring
      · -- Beyond `d` on `s.opp.ray` (`|x| > d`): strictly on the old trace `c.past.trace`!
        have hxy_ray : x + y₀ ∈ s.opp.ray := by
          have hsign : s.sign = -s.opp.sign := by cases s <;> simp [Side.opp, Side.sign]
          show 0 < s.opp.sign * (x + s.sign * d)
          have hx_pos : s.opp.sign * x = |x| := (abs_eq_sign_mul (le_of_lt hx)).symm
          rw [mul_add, hx_pos, hsign, neg_mul, mul_neg, ← mul_assoc, N4_5G.sign_sq, one_mul]
          linarith
        have hxy_out : x + y₀ ∉ uIcc 0 y₀ := by
          intro hm
          cases s with
          | left =>
            have hyn : y₀ ≤ 0 := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_ge hyn] at hm
            have : 0 < x + y₀ := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
            linarith [hm.2]
          | right =>
            have hyp : 0 ≤ y₀ := by simp [y₀, Side.sign]; linarith
            rw [uIcc_of_le hyp] at hm
            have : x + y₀ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
            linarith [hm.1]
        have hxy_tr : c.chart (realPt (x + y₀)) ∈ c.past.trace := by
          rw [hch_eq, hjoin_tr] at htr
          rcases htr with h1 | ⟨v, hv, hveq⟩
          · exact h1
          · by_contra hfr_xy
            have hveq' := N42_1RayProfile.free_fiber hg.profile hxy_ray hfr_xy
              (show (v : ℂ) ∈ Hbar by simp [Hbar]) hveq
            exact hxy_out ((Complex.ofReal_injective hveq') ▸ hv)
        have hht := N42_1ConnectorRead.atNewRoot_heights hk.1 c.w x y₀ hx_ne0 hxy_nm
        rw [N42_1ConnectorRead.heights_side hord' k hx hx_nm,
            N42_1ConnectorRead.heights_side hwo k hxy_ray hxy_nm] at hht
        have hlam : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
        have hsig : s.opp.sign ≠ 0 := by cases s <;> simp [Side.opp, Side.sign]
        have hcum' : (c.w.atNewRoot k y₀).cum s.opp |x| = c.w.cum s.opp |x + y₀| :=
          add_left_cancel (mul_left_cancel₀ (mul_ne_zero hsig hlam) hht)
        obtain ⟨hge0, hcases⟩ := (hSh s.opp (x + y₀) hxy_ray hxy_nS).2 hxy_tr
        have hht_eq : (c.w.atNewRoot k y₀).heights k x = c.w.heights k (x + y₀) :=
          N42_1ConnectorRead.atNewRoot_heights hk.1 c.w x y₀ hx_ne0 hxy_nm
        have hshift_nhds : Tendsto (fun u : ℝ => u + y₀) (𝓝 x) (𝓝 (x + y₀)) :=
          (continuous_id.add continuous_const).continuousAt
        refine ⟨hcum'.symm ▸ hge0, fun _ => ?_⟩
        rcases hcases rfl with ⟨v, hv0, hEv, hval⟩ | ⟨hNot, hval⟩
        · left; refine ⟨v, hv0, ?_, hht_eq.symm ▸ hval⟩
          filter_upwards [hshift_nhds.eventually hEv] with u hu
          rwa [hch_eq u]
        · right; refine ⟨?_, hht_eq.symm ▸ hval⟩
          filter_upwards [hshift_nhds.eventually hNot] with u hu hEv_u
          apply hu
          have hshift_u : Tendsto (fun w : ℝ => w - y₀) (𝓝 (u + y₀)) (𝓝 u) := by
            have h1 : Tendsto (fun w : ℝ => w - y₀) (𝓝 (u + y₀)) (𝓝 (u + y₀ - y₀)) :=
              (continuous_id.sub continuous_const).tendsto (u + y₀)
            rwa [add_sub_cancel_right] at h1
          filter_upwards [hshift_u.eventually hEv_u] with w hw
          rwa [hch_eq, sub_add_cancel] at hw
  -- `nearOriginZero`:
  have hnear0' : ∀ x₁ : ℝ, x₁ ∈ s.opp.ray → (c.chart ∘ translate y₀) (realPt x₁) = pt 0 →
      ∃ δ > 0, ∀ x : ℝ, x ∈ s.opp.ray → |x| < |x₁| → |x₁| - δ < |x| →
        ((∀ᶠ x' in 𝓝 x, (c.chart ∘ translate y₀) (realPt x') ∈ s.physicalRay ∧
          (p.wall s).val |(value ((c.chart ∘ translate y₀) (realPt x'))).re| = 0) ∨
         (∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ translate y₀) (realPt x'') ∈ s.physicalRay))) := by
    intro x₁ hx₁ h0
    rw [hch_eq x₁] at h0
    -- Either `x₁ + y₀ = 0` (meaning `c.past` was trivial at `0`, so we just started on step 0's connector where `(p.wall s).bottom = 0`!)
    -- OR `x₁ + y₀ ∈ s.opp.ray` (meaning `c.past` was already nontrivial, and `hg.nearOriginZero` applies shifted by `-y₀`!).
    by_cases hx10 : x₁ + y₀ = 0
    · -- First step was `connect` from `pt 0` (`c.chart (realPt 0) = pt 0`), so `c.w.cum s 0 = -2 + (p.wall s).bottom ≤ -2`
      -- and `hend s hreq` gives `0 ≤ (p.wall s).bottom`, hence `c.w.cum s 0 + 2 = 0`!
      have hx1_abs : |x₁| = d := by
        have : x₁ = -y₀ := by linarith
        rw [this, abs_neg, hy₀_abs]
      have hbot0 : c.w.cum s 0 + 2 = 0 := by
        -- Since `c.past.start = pt 0 = c.chart (realPt 0) = c.past.finish`, near `0+` on `s.ray`,
        -- `c.chart (realPt v) = realPt y` has `|y| ↓ 0` as `|v| ↓ 0`, so `(p.wall s).val |y| = (p.wall s).bottom ≥ 0`!
        have hge : 0 ≤ c.w.cum s 0 + 2 := by
          rw [hx10] at h0
          have hcont0 : ContinuousAt (fun r : ℝ => |(value (c.chart (realPt (s.sign * r)))).re|) 0 := by
            have hne_p : c.chart (realPt (s.sign * 0)) ≠ pole := by
              rw [mul_zero, h0]; exact OnePoint.coe_ne_infty (0 : ℂ)
            have hc_in : Continuous (fun r : ℝ => realPt (s.sign * r)) :=
              OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
            have hc1 : Continuous (fun r : ℝ => c.chart (realPt (s.sign * r))) :=
              hg.live.continuous.comp_continuous hc_in fun r => N9_8.realPt_mem_closure_half _
            have h2 : ContinuousAt (fun q : Sph => |(value q).re|) (c.chart (realPt (s.sign * 0))) :=
              (continuous_abs.comp Complex.continuous_re).continuousAt.comp
                (N4_5.continuousAt_value hne_p)
            exact ContinuousAt.comp (g := fun q : Sph => |(value q).re|)
              (f := fun r : ℝ => c.chart (realPt (s.sign * r))) h2 hc1.continuousAt
          have hval0 : |(value (c.chart (realPt (s.sign * 0)))).re| = 0 := by
            rw [mul_zero, h0]
            show |((0 : ℂ)).re| = 0
            simp
          obtain ⟨δ_b, hδb, hδb_lt⟩ : ∃ δ_b > 0, ∀ i : (p.wall s).Idx, δ_b < (p.wall s).pos i := by
            by_cases hne_i : Nonempty (p.wall s).Idx
            · haveI := hne_i
              obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (p.wall s).pos Finset.univ_nonempty
              exact ⟨(p.wall s).pos i₀ / 2, by linarith [(hp.1 s).2 i₀], fun i => by
                linarith [hi₀ i (Finset.mem_univ i), (hp.1 s).2 i₀]⟩
            · exact ⟨1, one_pos, fun i => (hne_i ⟨i⟩).elim⟩
          have hev0 : ∀ᶠ r : ℝ in 𝓝 0, |(value (c.chart (realPt (s.sign * r)))).re| < δ_b :=
            hcont0.eventually (isOpen_Iio.mem_nhds (by
              show |(value (c.chart (realPt (s.sign * 0)))).re| < δ_b
              rw [hval0]; exact hδb))
          obtain ⟨ε, hε, hε_b⟩ := Metric.eventually_nhds_iff.1 hev0
          set r := min (d / 2) (ε / 2)
          have hrp : 0 < r := lt_min (by linarith) (by linarith)
          have hvr : s.sign * r ∈ s.ray := by
            show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hrp
          have hv_abs : |s.sign * r| < d := by
            rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hrp]
            exact (min_le_left _ _).trans_lt (by linarith)
          have hcv := (hconn_val (s.sign * r) hvr hv_abs).2
          have hlt_b : |(value (c.chart (realPt (s.sign * r)))).re| < δ_b := hε_b (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hrp]; exact (min_le_right _ _).trans_lt (by linarith))
          have hval_b : (p.wall s).val |(value (c.chart (realPt (s.sign * r)))).re| = (p.wall s).bottom := by
            unfold Wall.val
            rw [Finset.sum_eq_zero (fun i _ => if_neg (not_le.2 (hlt_b.trans (hδb_lt i)))), add_zero]
          rw [← hcv, hval_b]; exact (hend s hreq).1
        linarith
      refine ⟨d, hd_pos, fun x hx hxd _ => Or.inl ?_⟩
      rw [hx1_abs] at hxd
      have hopen : IsOpen {x' : ℝ | x' ∈ s.opp.ray ∧ |x'| < d} :=
        (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
          (isOpen_lt continuous_abs continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hx, hxd⟩] with x' ⟨hx'r, hx'd⟩
      have hx'y_ray : x' + y₀ ∈ s.ray := by
        cases s with
        | left =>
          have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          rw [abs_of_pos hx'p] at hx'd
          show 0 < Side.left.sign * (x' + Side.left.sign * d); simp [Side.sign]; linarith
        | right =>
          have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          rw [abs_of_neg hx'n] at hx'd
          show 0 < Side.right.sign * (x' + Side.right.sign * d); simp [Side.sign]; linarith
      have hx'y_abs : |x' + y₀| < d := by
        cases s with
        | left =>
          have hx'p : 0 < x' := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          have hneg : x' + y₀ < 0 := by simpa [Side.ray, Side.sign] using hx'y_ray
          rw [abs_of_pos hx'p] at hx'd; rw [abs_of_neg hneg]; simp [y₀, Side.sign]; linarith
        | right =>
          have hx'n : x' < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx'r
          have hpos : 0 < x' + y₀ := by simpa [Side.ray, Side.sign] using hx'y_ray
          rw [abs_of_neg hx'n] at hx'd; rw [abs_of_pos hpos]; simp [y₀, Side.sign]; linarith
      rw [hch_eq x', ← hbot0]
      exact hconn_val (x' + y₀) hx'y_ray hx'y_abs
    · -- `x₁ + y₀ ≠ 0`: since `c.chart (realPt (x₁ + y₀)) = pt 0 ∈ c.past.trace`, `x₁ + y₀ ∉ s.ray` (by `hfresh`),
      -- so `x₁ + y₀ ∈ s.opp.ray` and `|x₁| = |x₁ + y₀| + d > d`!
      have hx1y_ray : x₁ + y₀ ∈ s.opp.ray := by
        rcases N42_1HeightInvariant.exists_side_ray hx10 with ⟨t, ht⟩
        by_cases hts : t = s
        · exfalso
          refine hfresh (x₁ + y₀) (hts ▸ ht) ?_
          rw [h0, ← hg.pastStart]
          exact ⟨0, unitInterval.zero_mem, rfl⟩
        · have hto : t = s.opp := eq_opp_of_ne (by assumption)
          exact hto ▸ ht
      have hx1_abs : |x₁| = |x₁ + y₀| + d := by
        cases s with
        | left =>
          have h1 : 0 < x₁ := by simpa [Side.opp, Side.ray, Side.sign] using hx₁
          have h2 : 0 < x₁ + y₀ := by simpa [Side.opp, Side.ray, Side.sign] using hx1y_ray
          rw [abs_of_pos h1, abs_of_pos h2]; simp [y₀, Side.sign]
        | right =>
          have h1 : x₁ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx₁
          have h2 : x₁ + y₀ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx1y_ray
          rw [abs_of_neg h1, abs_of_neg h2]; simp [y₀, Side.sign]
      obtain ⟨δ, hδ, hnear⟩ := hg.nearOriginZero (x₁ + y₀) hx1y_ray h0
      refine ⟨min δ |x₁ + y₀|, lt_min hδ (abs_pos.2 hx10), fun x hx hlt hgt => ?_⟩
      have hx_gt_d : d < |x| := by linarith [min_le_right δ |x₁ + y₀|]
      have hxy_ray : x + y₀ ∈ s.opp.ray := by
        cases s with
        | left =>
          have h1 : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
          rw [abs_of_pos h1] at hx_gt_d
          show 0 < Side.left.opp.sign * (x + Side.left.sign * d); simp [Side.opp, Side.sign]; linarith
        | right =>
          have h1 : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx
          rw [abs_of_neg h1] at hx_gt_d
          show 0 < Side.right.opp.sign * (x + Side.right.sign * d); simp [Side.opp, Side.sign]; linarith
      have hxy_abs : |x + y₀| = |x| - d := by
        cases s with
        | left =>
          have h1 : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
          have h2 : 0 < x + y₀ := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
          rw [abs_of_pos h1, abs_of_pos h2]; simp [y₀, Side.sign]; linarith
        | right =>
          have h1 : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx
          have h2 : x + y₀ < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hxy_ray
          rw [abs_of_neg h1, abs_of_neg h2]; simp [y₀, Side.sign]; linarith
      have hshift_nhds : Tendsto (fun u : ℝ => u + y₀) (𝓝 x) (𝓝 (x + y₀)) :=
        (continuous_id.add continuous_const).continuousAt
      rcases hnear (x + y₀) hxy_ray (by linarith) (by linarith [min_le_left δ |x₁ + y₀|]) with hEv | hNot
      · left
        filter_upwards [hshift_nhds.eventually hEv] with u hu; rwa [hch_eq u]
      · right
        filter_upwards [hshift_nhds.eventually hNot] with u hu hEv_u
        apply hu
        have hshift_u : Tendsto (fun w : ℝ => w - y₀) (𝓝 (u + y₀)) (𝓝 u) := by
          have h1 : Tendsto (fun w : ℝ => w - y₀) (𝓝 (u + y₀)) (𝓝 (u + y₀ - y₀)) :=
              (continuous_id.sub continuous_const).tendsto (u + y₀)
          rwa [add_sub_cancel_right] at h1
        filter_upwards [hshift_u.eventually hEv_u] with w hw
        rwa [hch_eq, sub_add_cancel] at hw
  exact ⟨hlive', hprof', hsimp', hjoin_st,
    by rw [hjoin_tr]; exact union_subset hg.pastSub (by rintro _ ⟨v, -, rfl⟩; exact hg.live.closed (N9_8.realPt_mem_closure_half v)),
    havoid', hbdry', hholo', hmapsH', hinjH', hlift', hheights', fun _ => hsRayFresh', hnear0'⟩

/-- Step preservation of `AmbGeom` under a killed `activeStep` (`c.w.ready`, `a.life ≠ ⊤`)! -/
theorem ambGeom_active_step {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hrdy : c.w.ready)
    (hgen_g : sampleStage (k, c.w, c.h) ∈ N4_6Gen.Gen)
    (hsimp_a : InjOn (sampleStage (k, c.w, c.h)).η
      {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (sampleStage (k, c.w, c.h)).life})
    (hpos_a : 0 < (sampleStage (k, c.w, c.h)).life)
    (hdisj_a : Disjoint (sampleStage (k, c.w, c.h)).path.realTrace s.opp.ray)
    (hfin_a : (sampleStage (k, c.w, c.h)).life ≠ ⊤)
    (hord_rw : ((sampleStage (k, c.w, c.h)).reword c.w (sampleStage (k, c.w, c.h)).life.toNNReal).ordered)
    (hnr_rw : ¬ ((sampleStage (k, c.w, c.h)).reword c.w (sampleStage (k, c.w, c.h)).life.toNNReal).ready)
    (hL : ∀ i : Fin c.w.left.length,
      (sampleStage (k, c.w, c.h)).toDrive.left c.w i (sampleStage (k, c.w, c.h)).life.toNNReal =
        -InteractingSLE.MartChar.RealFlow.rightImg
          (fun r => -(sampleStage (k, c.w, c.h)).toDrive.realDriver r)
          (-c.w.xL i) (sampleStage (k, c.w, c.h)).life.toNNReal)
    (hR : ∀ j : Fin c.w.right.length,
      (sampleStage (k, c.w, c.h)).toDrive.right c.w j (sampleStage (k, c.w, c.h)).life.toNNReal =
        InteractingSLE.MartChar.RealFlow.rightImg
          (sampleStage (k, c.w, c.h)).toDrive.realDriver
          (c.w.xR j) (sampleStage (k, c.w, c.h)).life.toNNReal) :
    AmbGeom p k s h (c.activeStep k) := by
  set a := sampleStage (k, c.w, c.h)
  set T : ℝ≥0 := a.life.toNNReal
  have hTl : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin_a
  have hTpos : 0 < T := ENNReal.toNNReal_pos hpos_a.ne' hfin_a
  have hW : Continuous a.W := hgen_g.1.1.1
  have hW0 : a.W 0 = 0 := hgen_g.1.2.1
  have hgn : a.generated := N4_6Gen.generated_of_mem hgen_g
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hact_eq : c.activeStep k =
      ⟨c.chart ∘ a.zipChart T, a.reword c.w T, a.active k c.h T,
       c.past.join (a.path.map c.chart), false⟩ := by
    unfold Cursor.activeStep
    exact if_neg hfin_a
  rw [hact_eq]
  obtain ⟨ha_simp, ha_st, ha_fn, ha_tr, ha_sub, ha_np⟩ := active_path_simple_finite hgn hsimp_a hpos_a hfin_a
  have hzc := N42_1ClosedChart.zipChart_closed hgn hW hW0 hTpos hTl.le
  have hZ_real : ∀ x : ℝ, a.zipChart T (realPt x) = pt (extendFrom H (a.unzip T) (x : ℂ)) := fun x => by
    exact (hzc.2.2.2.2.2 (N4_5ZE.realPt_mem_cl x)).trans
      (N4_6Zip.uzChart_coe_of_mem (ofReal_mem_Hbar x))
  -- Every point `z ∈ a.path.trace` with `z ≠ pt 0` is fresh off `c.past.trace`!
  have ha_fresh : ∀ z ∈ a.path.trace, z ≠ realPt 0 → c.chart z ∉ c.past.trace := by
    intro z hz hz0
    rcases N1_1.mem_cl_cases (ha_sub hz) with rfl | ⟨w, hw, rfl⟩
    · exact (ha_np hz).elim
    · by_cases hwH : w ∈ H
      · exact hg.live.free (pt w) ⟨w, hwH, rfl⟩
      · have hwim : w.im = 0 := le_antisymm (le_of_not_gt hwH) hw
        have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hwim])
        have hwp : pt w = realPt w.re := congrArg pt hwR
        have hwr0 : w.re ≠ 0 := fun h0 => hz0 (by rw [hwp, h0])
        obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hwr0
        have hts : t = s := by
          by_contra hne
          have hto : t = s.opp := eq_opp_of_ne (by assumption)
          have h1 : realPt w.re ∈ a.path.trace := by rw [← hwp]; exact hz
          exact Set.disjoint_left.1 hdisj_a h1 (hto ▸ ht)
        rw [hwp]
        exact hg.sRayFresh hrdy w.re (hts ▸ ht)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hmap_tr : (a.path.map c.chart).trace = (c.chart ∘ pt) '' a.track T := by
    rw [N4_1.trace_map_compact hK ha_sub hg.live.continuous, ha_tr, Set.image_comp]
  have hmap_st : (a.path.map c.chart).start = c.past.finish := by
    rw [(ends_map_on hK hg.live.continuous ha_sub).1, ha_st, hg.live.tip]
  have hmap_fn : (a.path.map c.chart).finish = c.chart (pt (a.η T)) := by
    rw [(ends_map_on hK hg.live.continuous ha_sub).2, ha_fn]
  have hjoin_tr : (c.past.join (a.path.map c.chart)).trace =
      c.past.trace ∪ (c.chart ∘ pt) '' a.track T := by
    rw [N42_1JoinGeometry.trace_join hmap_st.symm, hmap_tr]
  have hjoin_fn : (c.past.join (a.path.map c.chart)).finish = c.chart (pt (a.η T)) := by
    rw [N31_6.finish_join hmap_st.symm, hmap_fn]
  have hjoin_st : (c.past.join (a.path.map c.chart)).start = pt 0 := by
    rw [N31_6.start_join hmap_st.symm, hg.pastStart]
  have hin_old : ∀ q ∈ c.past.trace, q ∈ (c.past.join (a.path.map c.chart)).trace :=
    fun q hq => by rw [hjoin_tr]; exact Or.inl hq
  have hin_new : ∀ w ∈ a.track T, c.chart (pt w) ∈ (c.past.join (a.path.map c.chart)).trace :=
    fun w hw => by rw [hjoin_tr]; exact Or.inr ⟨w, hw, rfl⟩
  have hzc_H : MapsTo (a.zipChart T) half half := by
    rintro _ ⟨z, hz, rfl⟩; rw [hzc.2.2.1 z hz]
    exact ⟨_, QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' T.coe_nonneg hz, rfl⟩
  have hzc_inj : InjOn (a.zipChart T) half := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    rw [hzc.2.2.1 z₁ hz₁, hzc.2.2.1 z₂ hz₂] at heq
    have h1 := congrArg (fwdMap a.toDrive.realDriver T) (OnePoint.coe_injective heq)
    change fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₁) =
      fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₂) at h1
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₁,
        QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₂] at h1
    exact congrArg pt h1
  have hzc_free : ∀ z ∈ half, a.zipChart T z ∉ a.path.trace := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    rw [hzc.2.2.1 z hz, ha_tr] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    have hu_eq : a.unzip T z = w := OnePoint.coe_injective hweq.symm
    have hnh : a.unzip T z ∉ fwdHull a.toDrive.realDriver T :=
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hWc hW0' T.coe_nonneg hz).2
    have hsub_hull : a.track T ∩ H ⊆ fwdHull a.toDrive.realDriver T := by
      intro q ⟨hqtr, hqH⟩
      have hfill := InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT
        (InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgn.1 hTl.le (U := a.toDrive.realDriver) fun _ _ _ => rfl)
        hWc hW0' (NNReal.coe_pos.2 hTpos)
        (hgn.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
          (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl.le)
      rw [N2_8.image_real_Icc a.η T.coe_nonneg, Real.toNNReal_coe] at hfill
      rw [hfill]; exact ⟨hqH, Or.inl (subset_closure hqtr)⟩
    exact hnh (hsub_hull ⟨hu_eq.symm ▸ hw, QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' T.coe_nonneg hz⟩)
  have hlive' : N42_1LiveChart.LiveChart
      ⟨c.chart ∘ a.zipChart T, a.reword c.w T, a.active k c.h T,
       c.past.join (a.path.map c.chart), false⟩ :=
    N42_1LiveChart.compose_live hg.live hg.profile hzc.1 hzc.2.1 hzc_H hzc_inj hzc_free
      (by rw [ha_fn]; exact hzc.2.2.2.1) hzc.2.2.2.2.1 ha_sub ha_np ha_fresh rfl
      (by rw [hjoin_tr, ha_tr, Set.image_comp]) (by rw [hjoin_fn, ha_fn])
  have hprof' : N42_1RayProfile.Profile
      ⟨c.chart ∘ a.zipChart T, a.reword c.w T, a.active k c.h T,
       c.past.join (a.path.map c.chart), false⟩ :=
    N42_1RayProfile.flow_profile hg.profile hgn hW hW0 hTpos hTl.le rfl hjoin_tr
  have hmap_simp : (a.path.map c.chart).Simple := by
    have hinj_c : InjOn c.chart a.path.trace :=
      (N42_1LiveChart.injOn_free_root hg.live hg.profile).mono
        (show a.path.trace ⊆ {z ∈ closure half | z = realPt 0 ∨ c.chart z ∉ c.past.trace} from
          fun z hz => ⟨ha_sub hz, (em (z = realPt 0)).imp id (ha_fresh z hz)⟩)
    exact simple_map_of_injOn hg.live.continuous ha_sub hinj_c ha_simp
  have hsimp' : (c.past.join (a.path.map c.chart)).Nontrivial →
      (c.past.join (a.path.map c.chart)).Simple := fun _ => by
    by_cases hnt : c.past.Nontrivial
    · refine N42_1JoinGeometry.simple_join (hg.simplePast hnt) hmap_simp hmap_st.symm ?_
      rintro z ⟨hz1, hz2⟩
      rw [hmap_tr] at hz2; obtain ⟨w, hw, rfl⟩ := hz2
      by_cases hw0 : pt w = realPt 0
      · rw [Function.comp_apply, hw0]; exact hg.live.tip
      · exact (ha_fresh (pt w) (ha_tr.symm ▸ ⟨w, hw, rfl⟩) hw0 hz1).elim
    · rw [N42_1JoinGeometry.join_trivial_left hmap_st.symm hnt]; exact hmap_simp
  have havoid' : Disjoint (c.past.join (a.path.map c.chart)).realTrace s.opp.ray := by
    rw [Set.disjoint_left]; intro z hz hzr
    rw [Curve.realTrace, mem_preimage, hjoin_tr] at hz
    rcases hz with hz1 | ⟨w, hw, hweq⟩
    · exact Set.disjoint_left.1 hg.pastAvoidOpp hz1 hzr
    · have hw_cl : pt w ∈ closure half := ha_sub (ha_tr.symm ▸ ⟨w, hw, rfl⟩)
      by_cases hwH : w ∈ H
      · exact N15_6P.realPt_not_half z (hweq ▸ hg.profile.1 ⟨w, hwH, rfl⟩)
      · have hw_im : w.im = 0 := le_antisymm (le_of_not_gt hwH) (by
          rcases N1_1.mem_cl_cases hw_cl with h | ⟨u, hu, heq⟩
          · exact (OnePoint.coe_ne_infty w h).elim
          · have h1 : w = u := OnePoint.coe_injective heq
            rw [h1]
            exact hu)
        have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw_im])
        have hwp : pt w = realPt w.re := congrArg pt hwR
        have hweq' : c.chart (realPt w.re) = realPt z := by rw [← hwp]; exact hweq
        by_cases hwr0 : w.re = 0
        · rw [hwr0] at hweq'
          have h1 : realPt z ∈ c.past.trace := by rw [← hweq']; exact hg.profile.2.1
          exact Set.disjoint_left.1 hg.pastAvoidOpp h1 hzr
        · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hwr0
          have hts : t = s := by
            by_contra hne
            have hto : t = s.opp := eq_opp_of_ne hne
            have h1 : realPt w.re ∈ a.path.trace := by rw [← hwp, ha_tr]; exact ⟨w, hw, rfl⟩
            exact Set.disjoint_left.1 hdisj_a h1 (hto ▸ ht)
          obtain ⟨q, hq, hqeq, _⟩ := hg.profile.2.2.1 s w.re (hts ▸ ht) (hg.sRayFresh hrdy w.re (hts ▸ ht))
          have hqz : q = z := N61_1.realPt_injective (hqeq.symm.trans hweq')
          rw [hqz] at hq
          cases s <;> simp [Side.opp, Side.ray, Side.sign] at hq hzr <;> linarith
  have hbdry' : ∀ z ∈ closure half \ half,
      (c.chart ∘ a.zipChart T) z ∈ (closure half \ half) ∪ (c.past.join (a.path.map c.chart)).trace := by
    intro z hz
    rcases N1_1.mem_cl_cases hz.1 with rfl | ⟨w, hw, rfl⟩
    · rw [Function.comp_apply, hzc.2.2.2.2.1, hg.live.infinity]
      exact Or.inl ⟨N1_1.pole_mem_closure_half, N15_6P.pole_not_half⟩
    · have hw_im : w.im = 0 := le_antisymm (le_of_not_gt fun hH => hz.2 ⟨w, hH, rfl⟩) hw
      have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw_im])
      rw [show pt w = realPt w.re from congrArg pt hwR, Function.comp_apply, hZ_real]
      by_cases htr : extendFrom H (a.unzip T) (w.re : ℂ) ∈ a.track T
      · exact Or.inr (hin_new _ htr)
      · by_cases hw0 : w.re = 0
        · rw [hw0, ← hZ_real 0, show realPt 0 = pt 0 from rfl, hzc.2.2.2.1]
          exact Or.inr (hin_new _ ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩)
        · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hw0
          obtain ⟨y, -, hyEq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le ht htr
          rw [hyEq]
          rcases hg.bdryToBdry (realPt y) ⟨N9_8.realPt_mem_closure_half y, N15_6P.realPt_not_half y⟩ with hb | hp'
          · exact Or.inl hb
          · exact Or.inr (hin_old _ hp')
  have hloc_comp : EqOn (localCoord (c.chart ∘ a.zipChart T)) (fun z => localCoord c.chart (a.unzip T z)) H := by
    intro z hz; simp only [localCoord, Function.comp_apply, hzc.2.2.1 z hz]
  have huz_d : DifferentiableOn ℂ (a.unzip T) H := QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0' T.coe_nonneg
  have huz_m : MapsTo (a.unzip T) H H := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hWc hW0' T.coe_nonneg hz
  have huz_i : InjOn (a.unzip T) H := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 := congrArg (fwdMap a.toDrive.realDriver T) heq
    change fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₁) =
      fwdMap a.toDrive.realDriver T (fwdMapInv a.toDrive.realDriver T z₂) at h1
    rwa [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₁,
         QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0' T.coe_nonneg hz₂] at h1
  have hholo' : DifferentiableOn ℂ (localCoord (c.chart ∘ a.zipChart T)) H :=
    (hg.holo.comp huz_d huz_m).congr hloc_comp
  have hmapsH' : MapsTo (localCoord (c.chart ∘ a.zipChart T)) H H := fun z hz => by
    rw [hloc_comp hz]; exact hg.mapsH (huz_m hz)
  have hinjH' : InjOn (localCoord (c.chart ∘ a.zipChart T)) H := fun z₁ hz₁ z₂ hz₂ heq => by
    rw [hloc_comp hz₁, hloc_comp hz₂] at heq; exact huz_i hz₁ hz₂ (hg.injH (huz_m hz₁) (huz_m hz₂) heq)
  obtain ⟨hEc, hEd, hEi, hEm, hEeq⟩ := unzip_extend hgn hW hW0 hTpos hTl.le
  obtain ⟨α, hα_lift, hα_lim, hα_fld⟩ := hg.fieldLift
  have hlift' : ∃ α' : ℂ → ℝ, Lift H (localCoord (c.chart ∘ a.zipChart T)) α' ∧
      (∀ x ∈ s.opp.ray, (c.chart ∘ a.zipChart T) (realPt x) ∉ (c.past.join (a.path.map c.chart)).trace →
        Tendsto α' (𝓝[H] (x : ℂ)) (𝓝 0)) ∧
      a.active k c.h T =
        coordField hWin (localCoord (c.chart ∘ a.zipChart T)) α' (chi k) (shift h (-s.sign * (2 * lp k))) := by
    let α' : ℂ → ℝ := fun z => α (a.unzip T z) - N37_3.logTerm a.toDrive.realDriver T z
    refine ⟨α', ?_, ?_, ?_⟩
    · have huz_lift : Lift H (a.unzip T) (fun z => -N37_3.logTerm a.toDrive.realDriver T z) := by
        refine ⟨(N37_3.continuousOn_logTerm hWc hW0' T.coe_nonneg).neg, fun z hz => ?_⟩
        have h1 : deriv (a.unzip T) z =
            Complex.exp (-logDerivFwd a.toDrive.realDriver T (a.unzip T z)) :=
          (N6_4.hasDerivAt_fwdMapInv' hWc hW0' T.coe_nonneg hz).deriv
        show ArgOf (-(logDerivFwd a.toDrive.realDriver T (a.unzip T z)).im) (deriv (a.unzip T) z)
        rw [h1, ← Complex.neg_im]
        exact N4_5X.argOf_exp (-logDerivFwd a.toDrive.realDriver T (a.unzip T z))
      have hcL := lift_comp_H hg.holo hα_lift huz_d huz_m huz_lift
      refine ⟨hcL.1.congr fun z _ => by simp [α', sub_eq_add_neg], fun z hz => ?_⟩
      have h2 := hcL.2 z hz
      simp only [← sub_eq_add_neg] at h2
      rw [hloc_comp.deriv QuantumZipper.isOpen_H hz]
      exact h2
    · intro x hx hfr
      rw [Function.comp_apply, hZ_real] at hfr
      have hoff : extendFrom H (a.unzip T) (x : ℂ) ∉ a.track T := fun hm => hfr (hin_new _ hm)
      obtain ⟨y, hy, hyEq, u, hu, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le hx hoff
      rw [hyEq] at hfr
      have hyfr : c.chart (realPt y) ∉ c.past.trace := fun hm => hfr (hin_old _ hm)
      have ht_uz : Tendsto (a.unzip T) (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
        have ht1 : Tendsto (a.unzip T) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by
          have h2 := (hEc (x : ℂ) (ofReal_mem_Hbar x)).tendsto.mono_left
            (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
          rw [hyEq] at h2
          exact h2.congr' (eventually_nhdsWithin_of_forall fun z hz => hEeq hz)
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1 (eventually_nhdsWithin_of_forall fun z hz => huz_m hz)
      have h1 := (hα_lim y hy hyfr).comp ht_uz
      have h2 := N62_4.logTerm_limit_of_alive hW hu (f := id) ht_uz
      simpa [α'] using h1.sub h2
    · -- Pull back `c.h` through `a.active`: `N4_6FieldCompose.pullAdd_comp`!
      rw [hα_fld]; unfold Stage.active coordField
      rw [N4_6FieldCompose.pullAdd_comp hg.holo hg.injH hg.mapsH (hα_lift.1.const_mul _)
        huz_d huz_i huz_m ((N37_3.continuousOn_logTerm hWc hW0' T.coe_nonneg).const_mul _)]
      refine N4_6FieldRead.pullAdd_congr_on _ hloc_comp.symm fun z _ => ?_
      have hl : N37_3.logTerm a.toDrive.realDriver T z =
        (logDerivFwd a.toDrive.realDriver T (a.unzip T z)).im := rfl
      simp only [α']
      rw [hl]
      ring
  -- On the new bank no open real interval is mapped into `s.physicalRay`: there the curve would
  -- stay on the real line during a time interval.
  let F : ℂ → ℂ := extendFrom H (a.unzip T)
  let φ : ℝ → ℝ := fun r => (F (r : ℂ)).re
  have hφc : Continuous φ :=
    Complex.continuous_re.comp (hEc.comp_continuous Complex.continuous_ofReal ofReal_mem_Hbar)
  have hD : ∀ x : ℝ, (c.chart ∘ a.zipChart T) (realPt x) = c.chart (pt (F (x : ℂ))) := fun x =>
    congrArg c.chart (hZ_real x)
  have hflank_no_real : ∀ x : ℝ, x ∈ s.opp.ray → F (x : ℂ) ∈ a.track T →
      ¬ (∀ᶠ x' in 𝓝 x, (c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay) := by
    intro x hx hbank hEv
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hEv
    obtain ⟨l, r, hlr, hI⟩ := exists_inner_interval hx hε
    have hsub_tr : ∀ x' ∈ Ioo l r, F (x' : ℂ) ∈ a.track T ∧ (F (x' : ℂ)).im = 0 := by
      intro x' hx'
      obtain ⟨hr1, hr2, hr3⟩ := hI x' hx'
      have htr' : F (x' : ℂ) ∈ a.track T :=
        bank_inward hgn hW hW0 hTpos hTl.le hr1 hx hr3 hbank
      refine ⟨htr', ?_⟩
      have hphys := hball hr2
      rw [hD] at hphys
      have hHbar : F (x' : ℂ) ∈ Hbar := by
        obtain ⟨t, ht, hteq⟩ := htr'
        rw [← hteq]
        exact hgn.2.1 t ((ENNReal.coe_le_coe.2 ht.2).trans hTl.le)
      by_contra hne
      have hH : F (x' : ℂ) ∈ H := lt_of_le_of_ne hHbar (Ne.symm hne)
      obtain ⟨q, -, hqeq⟩ := hphys
      exact N15_6P.realPt_not_half q (hqeq ▸ hg.profile.1 ⟨_, hH, rfl⟩)
    exact not_flat_on_interval hgn hW hW0 hsimp_a hEd hEc hEi hEm hlr hTl.le hsub_tr
  -- Off the new bank the boundary chart is a local change of variable `φ`.
  have hφ_off : ∀ x ∈ s.opp.ray, F (x : ℂ) ∉ a.track T →
      φ x ∈ s.opp.ray ∧ F (x : ℂ) = ((φ x : ℝ) : ℂ) ∧
        (c.chart ∘ a.zipChart T) (realPt x) = c.chart (realPt (φ x)) := by
    intro x hx hoff
    obtain ⟨y, hy, hyEq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le hx hoff
    have hyEq' : F (x : ℂ) = (y : ℂ) := hyEq
    have h1 : φ x = y := by
      show (F (x : ℂ)).re = y
      rw [hyEq', Complex.ofReal_re]
    rw [h1]
    exact ⟨hy, hyEq', by rw [hD, hyEq']; rfl⟩
  have htr_closed : IsClosed (a.track T) :=
    (isCompact_Icc.image_of_continuousOn (hgn.1.2.1.mono fun r hr =>
      (ENNReal.coe_le_coe.2 hr.2).trans hTl.le)).isClosed
  have hoff_nhds : ∀ x ∈ s.opp.ray, F (x : ℂ) ∉ a.track T →
      ∀ᶠ x' in 𝓝 x, x' ∈ s.opp.ray ∧ F (x' : ℂ) ∉ a.track T := by
    intro x hx hoff
    have h1 : IsOpen ((fun r : ℝ => F (r : ℂ)) ⁻¹' (a.track T)ᶜ) :=
      htr_closed.isOpen_compl.preimage
        (hEc.comp_continuous Complex.continuous_ofReal ofReal_mem_Hbar)
    exact Filter.Eventually.and ((isOpen_ray s.opp).mem_nhds hx) (h1.mem_nhds hoff)
  have hpull : ∀ x ∈ s.opp.ray, F (x : ℂ) ∉ a.track T → ∀ Q : Sph → Prop,
      (∀ᶠ y in 𝓝 (φ x), Q (c.chart (realPt y))) →
      ∀ᶠ x' in 𝓝 x, Q ((c.chart ∘ a.zipChart T) (realPt x')) := by
    intro x hx hoff Q hQ
    filter_upwards [hoff_nhds x hx hoff, hφc.continuousAt.eventually hQ] with x' h1 h2
    rw [(hφ_off x' h1.1 h1.2).2.2]
    exact h2
  have hpull_not : ∀ x ∈ s.opp.ray, F (x : ℂ) ∉ a.track T →
      (∀ᶠ y in 𝓝 (φ x), ¬ ∀ᶠ y' in 𝓝 y, c.chart (realPt y') ∈ s.physicalRay) →
      ∀ᶠ x' in 𝓝 x, ¬ ∀ᶠ x'' in 𝓝 x',
        (c.chart ∘ a.zipChart T) (realPt x'') ∈ s.physicalRay := by
    intro x hx hoff hQ
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1
      ((hoff_nhds x hx hoff).and (hφc.continuousAt.eventually hQ))
    have hball : ∀ x' ∈ Ioo (x - δ) (x + δ), dist x' x < δ := fun x' hx' => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
    have hmono : StrictMonoOn φ (Ioo (x - δ) (x + δ)) :=
      strictMonoOn_re_of_real hEd hEc hEi hEm fun x' hx' => by
        have h1 := (hδb (hball x' hx')).1
        have h2 := (hφ_off x' h1.1 h1.2).2.1
        show (F (x' : ℂ)).im = 0
        rw [h2, Complex.ofReal_im]
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (x - δ) (x + δ) from
      ⟨by linarith, by linarith⟩)] with x' hx' hEv
    refine (hδb (hball x' hx')).2 ?_
    refine eventually_of_strictMonoOn isOpen_Ioo hmono hφc.continuousOn hx' (Q := fun y =>
      c.chart (realPt y) ∈ s.physicalRay) ?_
    filter_upwards [hEv, isOpen_Ioo.mem_nhds hx'] with x'' h1 h2
    have h3 := (hδb (hball x'' h2)).1
    rw [← (hφ_off x'' h3.1 h3.2).2.2]
    exact h1
  -- Now construct the finite exceptional set for `c.activeStep k`.
  obtain ⟨S, hSfin, hSmarks, hSh⟩ := hg.heights
  let S_pre : Set ℝ := {x : ℝ | F (x : ℂ) ∉ a.track T ∧ ∃ m ∈ S, F (x : ℂ) = (m : ℂ)}
  have hS_pre_fin : S_pre.Finite := by
    have hinj_pre : InjOn φ (S_pre \ {0}) := by
      rintro x₁ ⟨⟨hoff₁, -⟩, hx₁0⟩ x₂ ⟨⟨hoff₂, -⟩, hx₂0⟩ hre
      obtain ⟨t₁, ht₁⟩ := N42_1HeightInvariant.exists_side_ray hx₁0
      obtain ⟨t₂, ht₂⟩ := N42_1HeightInvariant.exists_side_ray hx₂0
      obtain ⟨y₁, hy₁, hy₁Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le ht₁ hoff₁
      obtain ⟨y₂, hy₂, hy₂Eq, -⟩ := N42_1InverseOrder.inverse_live hgn hW hW0 hTpos hTl.le ht₂ hoff₂
      have hy_eq : y₁ = y₂ := by
        have h1 : (extendFrom H (a.unzip T) (x₁ : ℂ)).re =
          (extendFrom H (a.unzip T) (x₂ : ℂ)).re := hre
        rw [hy₁Eq, hy₂Eq, Complex.ofReal_re, Complex.ofReal_re] at h1
        exact h1
      have ht_eq : t₁ = t₂ := by
        rw [hy_eq] at hy₁
        by_contra hne
        have h1 : 0 < t₁.sign * y₂ := hy₁
        have h2 : 0 < t₂.sign * y₂ := hy₂
        rw [eq_opp_of_ne hne] at h1
        have h3 : t₂.opp.sign = -t₂.sign := by cases t₂ <;> simp [Side.opp, Side.sign]
        rw [h3] at h1
        linarith
      subst ht_eq
      have key : ∀ {u v : ℝ}, u ∈ t₁.ray → v ∈ t₁.ray → F (u : ℂ) ∉ a.track T → φ u = φ v →
          ¬ |u| < |v| := by
        intro u v hu hv hou huv hlt
        obtain ⟨z, hz, z', hz', h1, h2, h3, -⟩ :=
          N42_1InverseOrder.inverse_live_outward hgn hW hW0 hTpos hTl.le hu hv hlt hou
        have h4 : φ u = z := (congrArg Complex.re h2).trans (Complex.ofReal_re z)
        have h5 : φ v = z' := (congrArg Complex.re h3).trans (Complex.ofReal_re z')
        rw [← h4, ← h5, huv] at h1
        exact lt_irrefl _ h1
      have habs : |x₁| = |x₂| := le_antisymm (not_lt.1 (key ht₂ ht₁ hoff₂ hre.symm))
        (not_lt.1 (key ht₁ ht₂ hoff₁ hre))
      rw [abs_eq_sign_mul (le_of_lt ht₁), abs_eq_sign_mul (le_of_lt ht₂)] at habs
      exact mul_left_cancel₀ (N4_5G.sign_ne t₁) habs
    have hmaps_S : MapsTo φ (S_pre \ {0}) S := by
      rintro x ⟨⟨-, m, hmS, hmeq⟩, -⟩
      show (F (x : ℂ)).re ∈ S
      rw [hmeq, Complex.ofReal_re]
      exact hmS
    have hfin_diff : (S_pre \ {0}).Finite := Set.Finite.of_injOn hmaps_S hinj_pre hSfin
    exact (hfin_diff.union (Set.finite_singleton 0)).subset fun x hx =>
      (em (x = 0)).elim Or.inr fun h0 => Or.inl ⟨hx, h0⟩
  let S' : Set ℝ := (a.reword c.w T).marks ∪ S_pre ∪ {frontImg a T s.opp 0}
  have hS'fin : S'.Finite :=
    ((N4_1.marks_finite _).union hS_pre_fin).union (Set.finite_singleton _)
  have hheights' : ∃ S₀ : Set ℝ, S₀.Finite ∧ (a.reword c.w T).marks ⊆ S₀ ∧
      ∀ (t : Side) (x : ℝ), x ∈ t.ray → x ∉ S₀ →
        ((c.chart ∘ a.zipChart T) (realPt x) ∉ (c.past.join (a.path.map c.chart)).trace →
          ∃ y ∈ t.ray, y ∉ (ambientWord p k s).marks ∧ (c.chart ∘ a.zipChart T) (realPt x) = realPt y ∧
            (a.reword c.w T).cum t |x| = (ambientWord p k s).cum t |y|) ∧
        ((c.chart ∘ a.zipChart T) (realPt x) ∈ (c.past.join (a.path.map c.chart)).trace →
          0 ≤ (a.reword c.w T).cum t |x| ∧
          (t = s.opp →
            (∃ v ≤ (0 : ℝ),
              (∀ᶠ x' in 𝓝 x, (c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay ∧
                (p.wall s).val |(value ((c.chart ∘ a.zipChart T) (realPt x'))).re| = v) ∧
              (a.reword c.w T).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∨
            ((∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ a.zipChart T) (realPt x'') ∈ s.physicalRay)) ∧
              (a.reword c.w T).heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k)))) := by
    refine ⟨S', hS'fin, fun x hx => Or.inl (Or.inl hx), fun t x hx hxS' => ?_⟩
    have hx_nm : x ∉ (a.reword c.w T).marks := fun hm => hxS' (Or.inl (Or.inl hm))
    have hread := reword_readings_of_force_eq hwo hord_rw hgn hW hW0 hTpos hTl.le hL hR hx hx_nm
    constructor
    · intro hfr
      rw [hD] at hfr
      rcases hread with ⟨hbank, -⟩ | ⟨hoff, y, hy, -, hyEq, hcum_eq, -⟩
      · exact (hfr (hin_new _ hbank)).elim
      · have hyEq' : F (x : ℂ) = (y : ℂ) := hyEq
        have hy_nS : y ∉ S := fun hm => hxS' (Or.inl (Or.inr ⟨hoff, y, hm, hyEq'⟩))
        rw [hyEq'] at hfr
        have hy_fr : c.chart (realPt y) ∉ c.past.trace := fun hm => hfr (hin_old _ hm)
        obtain ⟨z, hz, hzm, hcz, hcum_z⟩ := (hSh t y hy hy_nS).1 hy_fr
        exact ⟨z, hz, hzm, by rw [hD, hyEq']; exact hcz, hcum_eq.trans hcum_z⟩
    · intro htr
      rcases hread with ⟨hbank, hcum0⟩ | ⟨hoff, y, hy, -, hyEq, hcum_eq, -⟩
      · -- on the new bank the cumulative weight vanishes
        refine ⟨hcum0.ge, fun ht_opp => Or.inr ⟨?_, ?_⟩⟩
        · subst ht_opp
          have hlt : s.opp.sign * x < s.opp.sign * frontImg a T s.opp 0 := by
            refine lt_of_le_of_ne (le_front_zero_of_bank hgn hW hW0 hTpos hTl.le hbank) fun h => ?_
            exact hxS' (Or.inr (mul_left_cancel₀ (N4_5G.sign_ne s.opp) h))
          have hopen : IsOpen {x' : ℝ | s.opp.sign * x' < s.opp.sign * frontImg a T s.opp 0} :=
            isOpen_lt (continuous_const.mul continuous_id) continuous_const
          filter_upwards [(isOpen_ray s.opp).mem_nhds hx, hopen.mem_nhds hlt] with x' h1 h2
          exact hflank_no_real x' h1 (bank_of_lt_front hgn hW hW0 hTpos hTl.le h1 h2)
        · subst ht_opp
          rw [N42_1ConnectorRead.heights_side hord_rw k hx hx_nm, hcum0, add_zero, mul_one]
          exact flank_height_shift_eq k hk.1 s
      · -- a surviving point: pull back from `c`
        have hyEq' : F (x : ℂ) = (y : ℂ) := hyEq
        have hoff' : F (x : ℂ) ∉ a.track T := hoff
        have hy_nS : y ∉ S := fun hm => hxS' (Or.inl (Or.inr ⟨hoff, y, hm, hyEq'⟩))
        have hy_nm : y ∉ c.w.marks := fun hm => hy_nS (hSmarks hm)
        have hy_tr : c.chart (realPt y) ∈ c.past.trace := by
          rw [hD, hyEq', hjoin_tr] at htr
          rcases htr with h1 | ⟨w, hw, hweq⟩
          · exact h1
          · by_contra hfr_y
            have hwH : w ∈ Hbar := by
              obtain ⟨r, hr, rfl⟩ := hw
              exact hgn.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans hTl.le)
            have hwy : w = (y : ℂ) := N42_1RayProfile.free_fiber hg.profile hy hfr_y hwH hweq
            exact hoff' (by rw [hyEq', ← hwy]; exact hw)
        obtain ⟨hge0, hcases⟩ := (hSh t y hy hy_nS).2 hy_tr
        refine ⟨hcum_eq.symm ▸ hge0, fun ht_opp => ?_⟩
        subst ht_opp
        have hht_eq : (a.reword c.w T).heights k x = c.w.heights k y := by
          rw [N42_1ConnectorRead.heights_side hord_rw k hx hx_nm,
              N42_1ConnectorRead.heights_side hwo k hy hy_nm, hcum_eq]
        have hφ_x : φ x = y := by
          show (F (x : ℂ)).re = y
          rw [hyEq', Complex.ofReal_re]
        rcases hcases rfl with ⟨v, hv0, hEv, hval⟩ | ⟨hNot, hval⟩
        · refine Or.inl ⟨v, hv0, ?_, by rw [hht_eq]; exact hval⟩
          exact hpull x hx hoff' (fun q => q ∈ s.physicalRay ∧ (p.wall s).val |(value q).re| = v)
            (by rw [hφ_x]; exact hEv)
        · exact Or.inr ⟨hpull_not x hx hoff' (by rw [hφ_x]; exact hNot),
            by rw [hht_eq]; exact hval⟩
  -- `nearOriginZero` for `c.activeStep k`:
  have hnear0' : ∀ x₁ : ℝ, x₁ ∈ s.opp.ray → (c.chart ∘ a.zipChart T) (realPt x₁) = pt 0 →
      ∃ δ > 0, ∀ x : ℝ, x ∈ s.opp.ray → |x| < |x₁| → |x₁| - δ < |x| →
        ((∀ᶠ x' in 𝓝 x, (c.chart ∘ a.zipChart T) (realPt x') ∈ s.physicalRay ∧
          (p.wall s).val |(value ((c.chart ∘ a.zipChart T) (realPt x'))).re| = 0) ∨
         (∀ᶠ x' in 𝓝 x, ¬ (∀ᶠ x'' in 𝓝 x', (c.chart ∘ a.zipChart T) (realPt x'') ∈ s.physicalRay))) := by
    intro x₁ hx₁ h0
    by_cases hbank1 : F (x₁ : ℂ) ∈ a.track T
    · refine ⟨|x₁|, abs_pos.2 (fun h => by rw [h] at hx₁; simp [Side.ray] at hx₁),
        fun x hx hlt _ => Or.inr ?_⟩
      have hopen : IsOpen {x' : ℝ | |x'| < |x₁|} := isOpen_lt continuous_abs continuous_const
      filter_upwards [(isOpen_ray s.opp).mem_nhds hx, hopen.mem_nhds hlt] with x' h1 h2
      exact hflank_no_real x' h1 (bank_inward hgn hW hW0 hTpos hTl.le h1 hx₁ h2 hbank1)
    · obtain ⟨hy₁, hy₁Eq, hy₁c⟩ := hφ_off x₁ hx₁ hbank1
      obtain ⟨δ_y, hδy, hnear_y⟩ := hg.nearOriginZero (φ x₁) hy₁ (hy₁c.symm.trans h0)
      obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 ((hoff_nhds x₁ hx₁ hbank1).and
        (hφc.continuousAt.eventually (Metric.ball_mem_nhds (φ x₁) hδy)))
      refine ⟨δ, hδ, fun x hx hlt hgt => ?_⟩
      have hdx : dist x x₁ < δ := by
        have h1 : |x - x₁| = |s.opp.sign * x - s.opp.sign * x₁| := by
          rw [← mul_sub, abs_mul, N14_1.abs_sign, one_mul]
        rw [Real.dist_eq, h1, ← abs_eq_sign_mul (le_of_lt hx), ← abs_eq_sign_mul (le_of_lt hx₁),
          abs_lt]
        constructor <;> linarith
      obtain ⟨⟨-, hoffx⟩, hφd⟩ := hδb hdx
      obtain ⟨hy, hyEq, -⟩ := hφ_off x hx hoffx
      have hy_lt : |φ x| < |φ x₁| := by
        obtain ⟨z, hz, z', hz', h1, h2, h3, -⟩ :=
          N42_1InverseOrder.inverse_live_outward hgn hW hW0 hTpos hTl.le hx hx₁ hlt hoffx
        have h4 : φ x = z := (congrArg Complex.re h2).trans (Complex.ofReal_re z)
        have h5 : φ x₁ = z' := (congrArg Complex.re h3).trans (Complex.ofReal_re z')
        rw [h4, h5]
        exact h1
      have hy_gt : |φ x₁| - δ_y < |φ x| := by
        have hd_y : dist (φ x) (φ x₁) < δ_y := hφd
        rw [Real.dist_eq, abs_sub_comm] at hd_y
        linarith [abs_sub_abs_le_abs_sub (φ x₁) (φ x)]
      rcases hnear_y (φ x) hy hy_lt hy_gt with hEv | hNot
      · exact Or.inl (hpull x hx hoffx
          (fun q => q ∈ s.physicalRay ∧ (p.wall s).val |(value q).re| = 0) hEv)
      · exact Or.inr (hpull_not x hx hoffx hNot)
  exact ⟨hlive', hprof', hsimp', hjoin_st,
    by rw [hjoin_tr]; exact union_subset hg.pastSub (by
        rintro _ ⟨w, hw, rfl⟩
        exact hg.live.closed (ha_sub (by rw [ha_tr]; exact ⟨w, hw, rfl⟩))),
    havoid', hbdry', hholo', hmapsH', hinjH', hlift', hheights',
    fun hr => (hnr_rw hr).elim, hnear0'⟩

/-! ### 3. Step-function wall builder and terminal conformal factorization -/

private theorem const_of_locally {g : ℝ → ℝ} {I : Set ℝ} (hI : IsPreconnected I)
    (h : ∀ x ∈ I, ∀ᶠ y in 𝓝 x, g y = g x) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : g x = g y := by
  have hlc : IsLocallyConstant (fun z : I => g z.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact continuous_subtype_val.continuousAt.eventually (h z.1 z.2)
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- Any function `f : ℝ → ℝ` that is locally constant on `Ioi 0 \ B` (for finite `B`),
nonpositive off `B`, and equal to `0` near `0+` and near `+∞` is a.e.-equal on `Ioi 0` to
a valid, nonpositive, `endsOK` `Wall` with all nonzero step jumps! -/
theorem exists_wall_of_locally_constant_off_finite {f : ℝ → ℝ} {B : Set ℝ}
    (hB : B.Finite)
    (hloc : ∀ x ∈ Ioi (0 : ℝ) \ B, ∀ᶠ y in 𝓝 x, f y = f x)
    (hnonpos : ∀ x ∈ Ioi (0 : ℝ) \ B, f x ≤ 0)
    (hbot : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x = 0)
    (htop : ∀ᶠ x in atTop, f x = 0) :
    ∃ u : Wall, u.valid ∧ (∀ i, u.diff i ≠ 0) ∧
      (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u.val r = f r) ∧
      (∀ x : ℝ, 0 ≤ x → u.val x ≤ 0) ∧ u.endsOK := by
  -- Induction on `S.card` for arbitrary `g : ℝ → ℝ` locally constant and nonpositive on `Ioi 0 \ S`:
  have hgen : ∀ (n : ℕ) (S : Finset ℝ) (g : ℝ → ℝ), S.card ≤ n → (∀ x ∈ S, 0 < x) →
      (∀ x ∈ Ioi (0 : ℝ) \ (S : Set ℝ), ∀ᶠ y in 𝓝 x, g y = g x) →
      (∀ x ∈ Ioi (0 : ℝ) \ (S : Set ℝ), g x ≤ 0) →
      ∃ u : Wall, u.valid ∧ (∀ i, u.diff i ≠ 0) ∧
        (∀ x ∈ Ioi (0 : ℝ) \ (S : Set ℝ), u.val x = g x) ∧
        (∀ x : ℝ, 0 ≤ x → u.val x ≤ 0) ∧
        (∀ i, u.pos i ∈ S) := by
    intro n
    induction n with
    | zero =>
      intro S g hcard _ hlocS hnpS
      have hemp : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      subst hemp
      have hg1 : ∀ x ∈ Ioi (0 : ℝ), g x = g 1 := fun x hx =>
        const_of_locally isPreconnected_Ioi (fun z hz => hlocS z ⟨hz, by simp⟩) hx
          (mem_Ioi.2 one_pos)
      have hc0 : g 1 ≤ 0 := hnpS 1 ⟨mem_Ioi.2 one_pos, by simp⟩
      have hcv : ∀ x : ℝ, (Wall.constant (g 1)).val x = g 1 := fun x =>
        (congrArg (g 1 + ·) (Finset.sum_eq_zero fun i _ => Fin.elim0 i)).trans (add_zero (g 1))
      refine ⟨Wall.constant (g 1), ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
        fun x hx => by rw [hcv, hg1 x hx.1],
        fun x _ => by rw [hcv]; exact hc0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro S g hcard hSpos hlocS hnpS
      by_cases hemp : S = ∅
      · subst hemp; exact ih ∅ g (by simp) (by simp) hlocS hnpS
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
        set b := S.max' hne
        have hbS : b ∈ S := Finset.max'_mem S hne
        have hb0 : 0 < b := hSpos b hbS
        have hle_b : ∀ x ∈ S, x ≤ b := fun x hx => Finset.le_max' S x hx
        set S' := S.erase b
        have hcard' : S'.card ≤ n := by
          have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hbS
          omega
        have hS'pos : ∀ x ∈ S', 0 < x := fun x hx => hSpos x (Finset.mem_of_mem_erase hx)
        let a : ℝ := if h : S'.Nonempty then S'.max' h else 0
        have ha0 : 0 ≤ a := by dsimp [a]; split_ifs with h; exact (hS'pos _ (Finset.max'_mem _ h)).le; exact le_rfl
        have hab : a < b := by
          dsimp [a]; split_ifs with h
          · have hm := Finset.max'_mem S' h
            exact lt_of_le_of_ne (hle_b _ (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
          · exact hb0
        have hdisj_ab : Disjoint (Ioo a b) (S : Set ℝ) := by
          rw [Set.disjoint_left]; intro x hx hxS
          have hxS' : x ∈ S' := Finset.mem_erase.2 ⟨hx.2.ne, hxS⟩
          have hle_a : x ≤ a := by dsimp [a]; rw [dif_pos ⟨x, hxS'⟩]; exact Finset.le_max' S' x hxS'
          linarith [hx.1]
        -- Constant value `c_L ≤ 0` on `Ioo a b`:
        have hconst_L : ∃ c_L ≤ (0 : ℝ), ∀ x ∈ Ioo a b, g x = c_L := by
          obtain ⟨m, hma, hmb⟩ := exists_between hab
          have hm : m ∈ Ioo a b := ⟨hma, hmb⟩
          have hoff : ∀ z ∈ Ioo a b, z ∈ Ioi (0 : ℝ) \ (S : Set ℝ) := fun z hz =>
            ⟨mem_Ioi.2 (ha0.trans_lt hz.1), Set.disjoint_left.1 hdisj_ab hz⟩
          exact ⟨g m, hnpS m (hoff m hm), fun x hx =>
            const_of_locally isPreconnected_Ioo (fun z hz => hlocS z (hoff z hz)) hx hm⟩
        -- Constant value `c_R ≤ 0` on `Ioi b`:
        have hconst_R : ∃ c_R ≤ (0 : ℝ), ∀ x ∈ Ioi b, g x = c_R := by
          have hoff : ∀ z ∈ Ioi b, z ∈ Ioi (0 : ℝ) \ (S : Set ℝ) := fun z hz =>
            ⟨mem_Ioi.2 (hb0.trans hz), fun hm => (not_le_of_gt hz) (hle_b z hm)⟩
          have hm : b + 1 ∈ Ioi b := mem_Ioi.2 (lt_add_one b)
          exact ⟨g (b + 1), hnpS (b + 1) (hoff _ hm), fun x hx =>
            const_of_locally isPreconnected_Ioi (fun z hz => hlocS z (hoff z hz)) hx hm⟩
        obtain ⟨c_L, hcL0, hgL⟩ := hconst_L
        obtain ⟨c_R, hcR0, hgR⟩ := hconst_R
        let g' : ℝ → ℝ := fun x => if x < b then g x else c_L
        have hloc_g' : ∀ x ∈ Ioi (0 : ℝ) \ (S' : Set ℝ), ∀ᶠ y in 𝓝 x, g' y = g' x := by
          intro x ⟨hx0, hxS'⟩
          rcases lt_or_ge x b with hxb | hbx
          · have hxS : x ∉ (S : Set ℝ) := fun hm => hxS' (Finset.mem_erase.2 ⟨hxb.ne, hm⟩)
            filter_upwards [isOpen_Iio.mem_nhds hxb, hlocS x ⟨hx0, hxS⟩] with y hyb hgy
            rw [show g' y = g y from if_pos hyb, show g' x = g x from if_pos hxb, hgy]
          · have hxa : a < x := hab.trans_le hbx
            filter_upwards [isOpen_Ioi.mem_nhds hxa] with y hya
            have hg'x : g' x = c_L := by simp [g', not_lt.2 hbx]
            rw [hg'x]; by_cases hyb : y < b
            · simp [g', hyb, hgL y ⟨hya, hyb⟩]
            · simp [g', hyb]
        have hnp_g' : ∀ x ∈ Ioi (0 : ℝ) \ (S' : Set ℝ), g' x ≤ 0 := by
          intro x ⟨hx0, hxS'⟩
          by_cases hxb : x < b
          · have hxS : x ∉ (S : Set ℝ) := fun hm => hxS' (Finset.mem_erase.2 ⟨hxb.ne, hm⟩)
            simpa [g', hxb] using hnpS x ⟨hx0, hxS⟩
          · simpa [g', hxb] using hcL0
        obtain ⟨u', hu'v, hu'd, hu'eq, hu'np, hu'pos⟩ := ih S' g' hcard' hS'pos hloc_g' hnp_g'
        have hu'_lt_b : ∀ i : u'.Idx, u'.pos i < b := fun i => by
          have hi := hu'pos i
          exact lt_of_le_of_ne (hle_b _ (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
        by_cases heq_c : c_R = c_L
        · refine ⟨u', hu'v, hu'd, fun x ⟨hx0, hxS⟩ => ?_, hu'np, fun i => Finset.mem_of_mem_erase (hu'pos i)⟩
          have hxS' : x ∉ (S' : Set ℝ) := fun hm => hxS (Finset.mem_of_mem_erase hm)
          rw [hu'eq x ⟨hx0, hxS'⟩]
          by_cases hxb : x < b
          · simp [g', hxb]
          · have hgt : b < x := lt_of_le_of_ne (le_of_not_gt hxb) (fun h => hxS (h ▸ hbS))
            simp [g', hxb, hgR x hgt, heq_c]
        · -- Append `(b, c_R - c_L)` to `u'.steps`!
          let u : Wall := ⟨u'.bottom, u'.steps ++ [(b, c_R - c_L)]⟩
          have hlen_u : u.steps.length = u'.steps.length + 1 := by simp [u]
          have hpos_u : ∀ i : u.Idx, u.pos i = if h : i.1 < u'.steps.length then u'.pos ⟨i.1, h⟩ else b := fun i => by
            unfold Wall.pos; simp only [u, List.get_eq_getElem]
            by_cases h : i.1 < u'.steps.length
            · rw [dif_pos h, List.getElem_append_left h]
            · have hi : i.1 = u'.steps.length := by have h2 : i.1 < u.steps.length := i.2; omega
              rw [dif_neg h, List.getElem_append_right (by omega)]; simp [hi]
          have hdiff_u : ∀ i : u.Idx, u.diff i = if h : i.1 < u'.steps.length then u'.diff ⟨i.1, h⟩ else c_R - c_L := fun i => by
            unfold Wall.diff; simp only [u, List.get_eq_getElem]
            by_cases h : i.1 < u'.steps.length
            · rw [dif_pos h, List.getElem_append_left h]
            · have hi : i.1 = u'.steps.length := by have h2 : i.1 < u.steps.length := i.2; omega
              rw [dif_neg h, List.getElem_append_right (by omega)]; simp [hi]
          have huv : u.valid := by
            refine ⟨fun i j hij => ?_, fun i => ?_⟩
            · rw [hpos_u i, hpos_u j]
              by_cases hj : j.1 < u'.steps.length
              · have hi : i.1 < u'.steps.length := lt_trans hij hj
                rw [dif_pos hi, dif_pos hj]; exact hu'v.1 hij
              · have hi : i.1 < u'.steps.length := by
                  have h2 : j.1 < u.steps.length := j.2
                  have h3 : i.1 < j.1 := hij
                  omega
                rw [dif_pos hi, dif_neg hj]; exact hu'_lt_b ⟨i.1, hi⟩
            · rw [hpos_u i]; split_ifs with hi; exact hu'v.2 ⟨i.1, hi⟩; exact hb0
          have hud : ∀ i, u.diff i ≠ 0 := fun i => by
            rw [hdiff_u i]; split_ifs with hi; exact hu'd ⟨i.1, hi⟩; exact sub_ne_zero.2 heq_c
          have hval_u : ∀ x : ℝ, u.val x = u'.val x + if b ≤ x then c_R - c_L else 0 := fun x => by
            unfold Wall.val
            have heq_sum : (∑ i : u.Idx, if u.pos i ≤ x then u.diff i else 0) =
                (∑ i : u'.Idx, if u'.pos i ≤ x then u'.diff i else 0) + (if b ≤ x then c_R - c_L else 0) := by
              let e : u.Idx ≃ Fin (u'.steps.length + 1) := finCongr hlen_u
              rw [Fintype.sum_equiv e _ (fun j => if u.pos (e.symm j) ≤ x then u.diff (e.symm j) else 0)
                (fun i => by simp), Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                have h1 : (e.symm i.castSucc).1 = i.1 := by simp [e]
                rw [hpos_u, hdiff_u, dif_pos (by rw [h1]; exact i.2), dif_pos (by rw [h1]; exact i.2)]
                have h2 : ∀ h : (e.symm i.castSucc).1 < u'.steps.length,
                    (⟨(e.symm i.castSucc).1, h⟩ : u'.Idx) = i := fun h => Fin.ext h1
                rw [h2]
              · have h1 : (e.symm (Fin.last u'.steps.length)).1 = u'.steps.length := by simp [e]
                rw [hpos_u, hdiff_u, dif_neg (by rw [h1]; exact lt_irrefl _), dif_neg (by rw [h1]; exact lt_irrefl _)]
            change u'.bottom + _ = _
            rw [heq_sum]; ring
          have hu'_ge_b : ∀ x ≥ b, u'.val x = c_L := fun x hxb => by
            have h1 : u'.val (b + 1) = c_L := by
              rw [hu'eq (b + 1) ⟨mem_Ioi.2 (by linarith), fun hm => by
                have h2 := hle_b _ (Finset.mem_of_mem_erase hm)
                linarith⟩]
              simp [g']
            rw [← h1]; unfold Wall.val; congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := hu'_lt_b i
            rw [if_pos (hi.le.trans hxb), if_pos (by linarith)]
          refine ⟨u, huv, hud, fun x ⟨hx0, hxS⟩ => ?_, fun x hx0 => ?_, fun i => ?_⟩
          · rw [hval_u x]
            by_cases hxb : x < b
            · have hxS' : x ∉ (S' : Set ℝ) := fun hm => hxS (Finset.mem_of_mem_erase hm)
              rw [if_neg (not_le.2 hxb), add_zero, hu'eq x ⟨hx0, hxS'⟩]; simp [g', hxb]
            · have hgt : b < x := lt_of_le_of_ne (le_of_not_gt hxb) (fun h => hxS (h ▸ hbS))
              rw [if_pos hgt.le, hu'_ge_b x hgt.le, hgR x hgt]; ring
          · rw [hval_u x]
            by_cases hbx : b ≤ x
            · rw [if_pos hbx, hu'_ge_b x hbx]; linarith
            · rw [if_neg hbx, add_zero]; exact hu'np x hx0
          · rw [hpos_u i]; split_ifs with hi
            · exact Finset.mem_of_mem_erase (hu'pos ⟨i.1, hi⟩)
            · exact hbS
  let Bp : Finset ℝ := hB.toFinset.filter (0 < ·)
  obtain ⟨u, huv, hud, hueq, hunp, -⟩ := hgen Bp.card Bp f le_rfl
    (fun x hx => (Finset.mem_filter.1 hx).2)
    (fun x ⟨hx0, hxBp⟩ => hloc x ⟨hx0, fun hxB => hxBp (Finset.mem_filter.2 ⟨hB.mem_toFinset.2 hxB, hx0⟩)⟩)
    (fun x ⟨hx0, hxBp⟩ => hnonpos x ⟨hx0, fun hxB => hxBp (Finset.mem_filter.2 ⟨hB.mem_toFinset.2 hxB, hx0⟩)⟩)
  -- Check `u.endsOK` (`u.bottom = 0` from `hbot`, `u.top = 0` from `htop`)!
  have huend : u.endsOK := by
    constructor
    · -- `0 ≤ u.bottom`: pick `x > 0` below all steps of `u` and all of `Bp`, where `f x = 0`!
      obtain ⟨δ, hδ, hδ_bot⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hbot)
      let S_all : Finset ℝ := Bp ∪ (u.steps.map Prod.fst).toFinset
      obtain ⟨r, hr0, hrδ, hr_lt⟩ : ∃ r > 0, r < δ ∧ ∀ m ∈ S_all, r < m := by
        by_cases hne : S_all.Nonempty
        · set m₀ := S_all.min' hne
          have hm₀ : 0 < m₀ := by
            have hm := Finset.min'_mem S_all hne
            rcases Finset.mem_union.1 hm with h1 | h2
            · exact (Finset.mem_filter.1 h1).2
            · obtain ⟨q, hqm, hqe⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
              obtain ⟨i, hi⟩ := List.mem_iff_get.1 hqm
              have h3 := huv.2 i
              have h4 : u.pos i = m₀ := (congrArg Prod.fst hi).trans hqe
              rwa [h4] at h3
          refine ⟨min (δ / 2) (m₀ / 2), lt_min (by linarith) (by linarith),
            (min_le_left _ _).trans_lt (by linarith), fun m hm =>
              (min_le_right _ _).trans_lt (lt_of_lt_of_le (by linarith) (Finset.min'_le S_all m hm))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨δ / 2, by linarith, by linarith, fun m hm => by rw [hne] at hm; exact (Finset.notMem_empty _ hm).elim⟩
      have hval_r : u.val r = u.bottom := by
        unfold Wall.val
        rw [Finset.sum_eq_zero (fun i _ => if_neg (not_le.2 (hr_lt (u.pos i)
          (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))))), add_zero]
      have hrBp : r ∉ (Bp : Set ℝ) := fun hm => (lt_irrefl r) (hr_lt r (Finset.mem_union_left _ hm))
      have hfr : f r = 0 := hδ_bot ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrδ, hr0⟩
      rw [← hval_r, hueq r ⟨hr0, hrBp⟩, hfr]
    · -- `0 ≤ u.top`: pick `R` above all steps of `u`, all of `Bp`, and the `atTop` threshold of `htop`!
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 htop
      let S_all : Finset ℝ := Bp ∪ (u.steps.map Prod.fst).toFinset
      set R := max (max M 1) (if h : S_all.Nonempty then S_all.max' h + 1 else 1)
      have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right M 1).trans (le_max_left _ _))
      have hR_gt : ∀ m ∈ S_all, m < R := fun m hm => by
        have hne : S_all.Nonempty := ⟨m, hm⟩
        have hle : m ≤ S_all.max' hne := Finset.le_max' S_all m hm
        have h2 : S_all.max' hne + 1 ≤ R := by
          refine le_trans ?_ (le_max_right _ _); simp [hne]
        linarith
      have hval_R : u.val R = u.top := by
        unfold Wall.val Wall.top; congr 1
        refine Finset.sum_congr rfl fun i _ => if_pos (hR_gt (u.pos i)
          (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))).le
      have hRBp : R ∉ (Bp : Set ℝ) := fun hm => (lt_irrefl R) (hR_gt R (Finset.mem_union_left _ hm))
      have hfR : f R = 0 := hM R ((le_max_left M 1).trans (le_max_left _ _))
      rw [← hval_R, hueq R ⟨hR0, hRBp⟩, hfR]
  refine ⟨u, huv, hud, ?_, hunp, huend⟩
  have hnull : volume (Bp : Set ℝ) = 0 := Bp.finite_toSet.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [compl_mem_ae_iff.2 hnull] with r hr hrpos
  exact hueq r ⟨hrpos, hr⟩

/-- Conformal factorization on the `s.opp`-side component of `half \ U.trace`:
if `g : SphereMap` maps `half` conformally onto a subset of `half \ U.trace`, sends `closure half \ half`
into `(closure half \ half) ∪ U.trace`, sends `pole ↦ pole`, and maps some `x_∞ ∈ s.opp.ray` to
`realPt y_∞ ∈ s.opp.physicalRay`, while `q_U = incident U s.opp.sign` (`q_U.ofChord U ∧ q_U.side = s.opp ∧
q_U.base = s.opp.physicalRay`), AND every `x ∈ s.ray` has `g (realPt x) ≠ pt 0`, then:
1. `g '' half = q_U.chart '' half`,
2. `∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ EqOn q_U.chart (g ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half)`! -/
theorem conformal_factor_of_comp {s : Side} {U : Curve} {q_U : Pocket} {g : SphereMap}
    (hUs : U.Simple) (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray)
    (hq : q_U.ofChord U) (hqs : q_U.side = s.opp) (hqb : q_U.base = s.opp.physicalRay)
    (hg_c : ContinuousOn g (closure half)) (hg_cl : MapsTo g (closure half) (closure half))
    (hg_holo : DifferentiableOn ℂ (localCoord g) H)
    (hg_mapsH : MapsTo (localCoord g) H H) (hg_injH : InjOn (localCoord g) H)
    (hg_disj : Disjoint (g '' half) U.trace)
    (hg_bdry : ∀ z ∈ closure half \ half, g z ∈ (closure half \ half) ∪ U.trace)
    (hg_pole : g pole = pole)
    (hg_fin : ∀ z : ℂ, z ∈ Hbar → g (pt z) ≠ pole)
    (hg_opp_pt : ∃ x₁ ∈ s.opp.ray, ∃ y₁ ∈ s.opp.ray, g (realPt x₁) = realPt y₁)
    (hg_s_no0 : ∀ x ∈ s.ray, g (realPt x) ≠ pt 0) :
    (localCoord g '' H = points q_U.dom) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      EqOn q_U.chart (g ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) := by
  have h0 : q_U.chart (pt 0) = pt 0 := (free_ends hUopp hUs hUh hq hqs).1
  have h1 : q_U.chart pole = pole := (free_ends hUopp hUs hUh hq hqs).2
  have hgm : MapsTo g half half := by
    rintro _ ⟨z, hz, rfl⟩
    rcases N1_1.mem_cl_cases (hg_cl (subset_closure ⟨z, hz, rfl⟩)) with h | ⟨w, -, hw⟩
    · exact (hg_fin z (le_of_lt (show (0 : ℝ) < z.im from hz)) h).elim
    · have h2 : value (g (pt z)) ∈ H := hg_mapsH hz
      rw [hw] at h2 ⊢
      exact ⟨w, h2, rfl⟩
  have hgr : ∀ x : ℝ, g (realPt x) ∈ U.trace ∨ ∃ y : ℝ, g (realPt x) = realPt y := by
    intro x
    have hx : realPt x ∉ half := by
      rintro ⟨z, hz, he⟩
      have h2 : z = (x : ℂ) := OnePoint.coe_injective he
      rw [h2] at hz
      exact absurd hz (by show ¬ (0 : ℝ) < (x : ℂ).im; simp)
    rcases hg_bdry _ ⟨N9_8.realPt_mem_closure_half x, hx⟩ with h | h
    · right
      rcases N1_1.mem_cl_cases h.1 with h2 | ⟨w, hw, hwe⟩
      · exact (hg_fin (x : ℂ) (by simp [Hbar]) h2).elim
      · have him : w.im = 0 := le_antisymm (le_of_not_gt fun hp => h.2 ⟨w, hp, hwe.symm⟩) hw
        refine ⟨w.re, hwe.trans ?_⟩
        show pt w = pt ((w.re : ℝ) : ℂ)
        congr 1
        exact Complex.ext rfl (by simp [him])
    · exact Or.inl h
  have hgf : ∀ p ∈ closure half, g p = pole → p = pole := by
    intro p hp he
    rcases N1_1.mem_cl_cases hp with rfl | ⟨w, hw, rfl⟩
    · rfl
    · exact (hg_fin w hw he).elim
  obtain ⟨a, b, ha, hab⟩ := ZipConj.factor_of_component (s := s.opp) hUopp hq hqb h1 hg_c hgm
    hg_holo hg_injH (fun p hp hm => Set.disjoint_left.1 hg_disj ⟨p, hp, rfl⟩ hm) hgr hg_pole hgf
    (by obtain ⟨x, -, y, hy, h⟩ := hg_opp_pt; exact ⟨x, y, hy, h⟩)
  have hb0 : g (realPt b) = pt 0 := by
    have h2 := hab N6_6.pt_zero_mem_closure_half
    rw [h0, Function.comp_apply, N17_2Chart.aff_pt, mul_zero, zero_add] at h2
    exact h2.symm
  have hb : 0 ≤ s.opp.sign * b := by
    by_contra hlt
    push_neg at hlt
    refine hg_s_no0 b ?_ hb0
    show 0 < s.sign * b
    cases s <;> simp [Side.sign, Side.opp] at hlt ⊢ <;> linarith
  have haff : ∀ p : Sph, translate (s.opp.sign * ((s.opp.sign * b : ℝ) : ℂ)) (dilation a p) =
      N17_2Chart.aff a b p := by
    intro p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt ((a : ℂ) * w + s.opp.sign * ((s.opp.sign * b : ℝ) : ℂ)) = pt ((a : ℂ) * w + b)
      congr 2
      cases s <;> simp [Side.sign, Side.opp]
  refine ⟨?_, a, s.opp.sign * b, ha, hb, fun p hp => ?_⟩
  · rw [← (N4_5J.pocket_facts hq).2.2.2.1]
    have hloc : ∀ u ∈ H, localCoord q_U.chart u = localCoord g ((a : ℂ) * u + b) := fun u hu =>
      congrArg value (hab (N1_1.pt_mem_cl (le_of_lt hu)))
    have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hu : ((a⁻¹ : ℝ) : ℂ) * (z - b) ∈ H := by
        show 0 < (((a⁻¹ : ℝ) : ℂ) * (z - b)).im
        have h3 : (((a⁻¹ : ℝ) : ℂ) * (z - b)).im = a⁻¹ * z.im := by
          rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
        rw [h3]
        exact mul_pos (inv_pos.2 ha) hz
      refine ⟨_, hu, ?_⟩
      rw [hloc _ hu]
      congr 1
      push_cast
      field_simp
      ring
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(a : ℂ) * u + b, ?_, (hloc u hu).symm⟩
      show 0 < ((a : ℂ) * u + b).im
      simpa using mul_pos ha hu
  · rw [hab hp]
    exact congrArg g (haff p).symm

/-! ### 4. Boundary levels of a chart -/

/-- Near `u` the chart `g` reads the `s`-ray and the wall there has the value `v`; or `g` reads no
interval of the `s`-ray near `u`, and `v = 0`. -/
def LevelAt (s : Side) (W : Wall) (g : SphereMap) (u v : ℝ) : Prop :=
  (∀ᶠ u' in 𝓝 u, g (realPt u') ∈ s.physicalRay ∧ W.val |(value (g (realPt u'))).re| = v) ∨
  ((∀ᶠ u' in 𝓝 u, ¬ ∀ᶠ u'' in 𝓝 u', g (realPt u'') ∈ s.physicalRay) ∧ v = 0)

/-- Levels pull back along an increasing real change of variable. -/
theorem levelAt_pull {s : Side} {W : Wall} {f g : SphereMap} {φ : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hm : StrictMonoOn φ S) (hc : ContinuousOn φ S)
    (hgf : ∀ u ∈ S, g (realPt u) = f (realPt (φ u))) {u v : ℝ} (hu : u ∈ S)
    (h : LevelAt s W f (φ u) v) : LevelAt s W g u v := by
  have hcu : ∀ x ∈ S, ContinuousAt φ x := fun x hx => hc.continuousAt (hS.mem_nhds hx)
  rcases h with h | ⟨h, hv⟩
  · left
    filter_upwards [hS.mem_nhds hu, (hcu u hu).eventually h] with u' h1 h2
    rw [hgf u' h1]
    exact h2
  · refine Or.inr ⟨?_, hv⟩
    filter_upwards [hS.mem_nhds hu, (hcu u hu).eventually h] with u' h1 h2
    intro hEv
    refine h2 (eventually_of_strictMonoOn hS hm hc h1
      (Q := fun y => f (realPt y) ∈ s.physicalRay) ?_)
    filter_upwards [hEv, hS.mem_nhds h1] with u'' h3 h4
    rw [← hgf u'' h4]
    exact h3

/-- The exposed wall value of a chord is the level of any chart that agrees with its pocket chart
up to the affine change of variable. -/
theorem physExposed_of_level {s : Side} {W : Wall} {U : Curve} {g : SphereMap} {a b r v : ℝ}
    (ha : 0 < a)
    (hchart : ∀ r : ℝ, (incident U s.opp.sign).chart (realPt (s.sign * r)) =
      g (realPt (s.sign * (a * r - b))))
    (h : LevelAt s W g (s.sign * (a * r - b)) v) :
    ∀ᶠ r' in 𝓝 r, physExposed s W U r' = v := by
  have hs2 : s.sign * s.sign = 1 := N4_5G.sign_sq s
  have hτ : Continuous fun r : ℝ => s.sign * (a * r - b) :=
    continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
  have hσ : Continuous fun u : ℝ => (s.sign * u + b) / a :=
    ((continuous_const.mul continuous_id).add continuous_const).div_const a
  have hcr : ∀ r : ℝ, Tendsto (fun r : ℝ => s.sign * (a * r - b)) (𝓝 r) (𝓝 (s.sign * (a * r - b))) :=
    fun r => hτ.tendsto r
  have hτσ : ∀ u : ℝ, s.sign * (a * ((s.sign * u + b) / a) - b) = u := fun u => by
    have h1 : a * ((s.sign * u + b) / a) = s.sign * u + b := by field_simp
    rw [h1, add_sub_cancel_right, ← mul_assoc, hs2, one_mul]
  have hστ : ∀ r : ℝ, (s.sign * (s.sign * (a * r - b)) + b) / a = r := fun r => by
    rw [← mul_assoc, hs2, one_mul, sub_add_cancel]
    field_simp
  rcases h with h | ⟨h, hv⟩
  · filter_upwards [(hcr r).eventually (eventually_eventually_nhds.2 h)] with r' h2
    have h3 : physOriginal s U r' := by
      show ∀ᶠ t in 𝓝 r', (incident U s.opp.sign).chart (realPt (s.sign * t)) ∈ s.physicalRay
      filter_upwards [(hcr r').eventually h2] with t h5
      rw [hchart t]
      exact h5.1
    have h4 := h2.self_of_nhds.2
    rw [← hchart r'] at h4
    unfold physExposed
    rw [if_pos h3]
    exact h4
  · filter_upwards [(hcr r).eventually h] with r' h2
    have h3 : ¬ physOriginal s U r' := fun hO => h2 (by
      have h5 : Tendsto (fun u : ℝ => (s.sign * u + b) / a) (𝓝 (s.sign * (a * r' - b))) (𝓝 r') := by
        have h6 := hσ.tendsto (s.sign * (a * r' - b))
        rwa [hστ r'] at h6
      have h7 : ∀ᶠ t in 𝓝 r', (incident U s.opp.sign).chart (realPt (s.sign * t)) ∈ s.physicalRay := hO
      filter_upwards [h5.eventually h7] with u' h8
      rw [hchart, hτσ u'] at h8
      exact h8)
    unfold physExposed
    rw [if_neg h3, hv]

/-- **The remaining profile read off a terminal chart.** If the pocket chart of `U` is `g` up to an
affine change of variable, and the levels and heights of `g` are known off a finite set, then the
remaining wall, the profile after `U` and its boundary heights are determined. -/
theorem terminal_profile {k : ℝ} {p : Profile} {s : Side} (hk : 0 < k) (hp : p.valid)
    (hend : p.endsOK) (hreq : p.required s) {U : Curve} (hUs : U.Simple) (hUh : halfChord U)
    (hUopp : Disjoint U.realTrace s.opp.ray) {g : SphereMap} {a b : ℝ} (ha : 0 < a)
    (hchart : ∀ x : ℝ, (incident U s.opp.sign).chart (realPt x) =
      g (realPt (a * x + s.opp.sign * b)))
    {hts : ℝ → ℝ} {Sg : Set ℝ} (hSg : Sg.Finite)
    (hflank : ∀ u ∉ Sg, 0 < s.sign * u + b → ∃ v ≤ (0 : ℝ), LevelAt s (p.wall s) g u v ∧
      hts u + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v))
    (hnear : ∃ δ > 0, ∀ u : ℝ, 0 < s.sign * u + b → s.sign * u + b < δ →
      LevelAt s (p.wall s) g u 0)
    (hfar : ∃ R : ℝ, ∀ u : ℝ, R < s.sign * u → LevelAt s (p.wall s) g u 0)
    (hfree : ∀ u ∉ Sg, b < s.opp.sign * u → ∃ z ∈ s.opp.ray, z ∉ (ambientWord p k s).marks ∧
      g (realPt u) = realPt z ∧ hts u = (ambientWord p k s).heights k z) :
    physDescribes s (p.wall s) U (physRemaining s (p.wall s) U) ∧
    (∀ x : ℝ, 0 ≤ x → (physRemaining s (p.wall s) U).val x ≤ 0) ∧
    (physRemaining s (p.wall s) U).endsOK ∧
    (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).valid ∧
    (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).endsOK ∧
    ∃ S : Set ℝ, S.Finite ∧
      ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).marks ⊆ S ∧
      ∀ x ∉ S, ((p.afterUp s (incident U s.opp.sign)
        (physRemaining s (p.wall s) U)).actual k).heights k x =
          hts (a * x + s.opp.sign * b) + s.sign * (2 * lp k) := by
  obtain ⟨-, hq, hqs, -, -, hent, hext, hqb, -⟩ := incident_side_of_free hUs hUh hUopp
  have hs2 : s.sign * s.sign = 1 := N4_5G.sign_sq s
  have ho2 : s.opp.sign * s.opp.sign = 1 := N4_5G.sign_sq s.opp
  have hso : s.opp.sign = -s.sign := N6_6.opp_sign s
  have hcr : ∀ r : ℝ, (incident U s.opp.sign).chart (realPt (s.sign * r)) =
      g (realPt (s.sign * (a * r - b))) := fun r => by
    have h2 : a * (s.sign * r) + s.opp.sign * b = s.sign * (a * r - b) := by rw [hso]; ring
    rw [hchart (s.sign * r), h2]
  have hτ : ∀ r : ℝ, s.sign * (s.sign * (a * r - b)) = a * r - b := fun r => by
    rw [← mul_assoc, hs2, one_mul]
  have hB : ((fun r : ℝ => s.sign * (a * r - b)) ⁻¹' Sg).Finite := hSg.preimage fun x _ y _ h => by
    have h1 : s.sign * (a * x - b) = s.sign * (a * y - b) := h
    have h2 := hτ x
    rw [h1, hτ y] at h2
    exact mul_left_cancel₀ ha.ne' (by linarith)
  have hlev : ∀ r : ℝ, 0 < r → s.sign * (a * r - b) ∉ Sg → ∃ v ≤ (0 : ℝ),
      (∀ᶠ r' in 𝓝 r, physExposed s (p.wall s) U r' = v) ∧
      hts (s.sign * (a * r - b)) + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v) := by
    intro r hr hrB
    obtain ⟨v, hv, hl, hh⟩ := hflank (s.sign * (a * r - b)) hrB
      (by rw [hτ, sub_add_cancel]; exact mul_pos ha hr)
    exact ⟨v, hv, physExposed_of_level ha hcr hl, hh⟩
  obtain ⟨u₀, hu₀v, hu₀d, hu₀ae, hu₀np, hu₀end⟩ :=
    exists_wall_of_locally_constant_off_finite (f := physExposed s (p.wall s) U) hB
      (fun r hr => by
        obtain ⟨v, -, h1, -⟩ := hlev r hr.1 hr.2
        exact h1.mono fun r' h2 => h2.trans h1.self_of_nhds.symm)
      (fun r hr => by
        obtain ⟨v, hv, h1, -⟩ := hlev r hr.1 hr.2
        exact h1.self_of_nhds.trans_le hv)
      (by
        obtain ⟨δ, hδ, hn⟩ := hnear
        filter_upwards [Ioo_mem_nhdsGT (div_pos hδ ha)] with r hr
        refine (physExposed_of_level ha hcr (hn (s.sign * (a * r - b)) ?_ ?_)).self_of_nhds
        · rw [hτ, sub_add_cancel]; exact mul_pos ha hr.1
        · rw [hτ, sub_add_cancel, mul_comm]; exact (lt_div_iff₀ ha).1 hr.2)
      (by
        obtain ⟨R, hR⟩ := hfar
        filter_upwards [eventually_gt_atTop ((R + b) / a)] with r hr
        refine (physExposed_of_level ha hcr (hR (s.sign * (a * r - b)) ?_)).self_of_nhds
        have h1 := (div_lt_iff₀ ha).1 hr
        rw [hτ]
        linarith)
  have hdesc : physDescribes s (p.wall s) U (physRemaining s (p.wall s) U) :=
    Classical.epsilon_spec (p := physDescribes s (p.wall s) U) ⟨u₀, hu₀v, hu₀d, hu₀ae⟩
  have hu_eq : physRemaining s (p.wall s) U = u₀ :=
    wall_eq_of_ae_val hdesc.1 hu₀v hdesc.2.1 hu₀d (by
      filter_upwards [hdesc.2.2, hu₀ae] with r h1 h2
      exact h1.trans h2.symm)
  have hnp : ∀ x : ℝ, 0 ≤ x → (physRemaining s (p.wall s) U).val x ≤ 0 := by
    rw [hu_eq]; exact hu₀np
  have hue : (physRemaining s (p.wall s) U).endsOK := by rw [hu_eq]; exact hu₀end
  have hval : ∀ r : ℝ, 0 < r → ∀ v : ℝ, (∀ᶠ r' in 𝓝 r, physExposed s (p.wall s) U r' = v) →
      (physRemaining s (p.wall s) U).val r = v := by
    intro r hr v hv
    have h1 : ∀ᶠ t in 𝓝[>] r, (physRemaining s (p.wall s) U).val t =
        (physRemaining s (p.wall s) U).val r :=
      (wall_val_eventually_eq_right hdesc.1 r).filter_mono (nhdsWithin_mono r Ioi_subset_Ici_self)
    have h2 : ∀ᶠ t in 𝓝[>] r, physExposed s (p.wall s) U t = v := hv.filter_mono nhdsWithin_le_nhds
    obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h2)
    have h3 : ∀ᵐ t ∂volume.restrict (Ioo r ρ), (physRemaining s (p.wall s) U).val t =
        physExposed s (p.wall s) U t :=
      ae_mono (Measure.restrict_mono (fun t ht => hr.trans ht.1) le_rfl) hdesc.2.2
    haveI : NeBot (ae (volume.restrict (Ioo r ρ))) := ae_neBot.2 (by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.2 hρ)
    obtain ⟨t, ht, hte⟩ := ((ae_restrict_mem measurableSet_Ioo).and h3).exists
    have h4 := hsub ht
    exact h4.1.symm.trans (hte.trans h4.2)
  have hav : (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).valid :=
    Profile.afterUp_valid hp hdesc.1 hUs hUh hUopp hq hqs
  have hae : (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).endsOK :=
    Profile.afterUp_endsOK hp hend hue hUs hUh hUopp hq hqs
  have hord : ((p.afterUp s (incident U s.opp.sign)
      (physRemaining s (p.wall s) U)).actual k).ordered := Profile.wordFor_ordered hav k _
  have hpo : (p.actual k).ordered := Profile.wordFor_ordered hp k _
  refine ⟨hdesc, hnp, hue, hav, hae,
    ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).marks ∪
      ((fun x : ℝ => a * x + s.opp.sign * b) ⁻¹' Sg) ∪ {0},
    ((N4_1.marks_finite _).union (hSg.preimage fun x _ y _ h =>
      mul_left_cancel₀ ha.ne' (add_right_cancel h))).union (Set.finite_singleton 0),
    fun x hx => Or.inl (Or.inl hx), fun x hx => ?_⟩
  have hxm : x ∉ ((p.afterUp s (incident U s.opp.sign)
    (physRemaining s (p.wall s) U)).actual k).marks := fun h => hx (Or.inl (Or.inl h))
  have hxS : a * x + s.opp.sign * b ∉ Sg := fun h => hx (Or.inl (Or.inr h))
  have hx0 : x ≠ 0 := fun h => hx (Or.inr h)
  obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hx0
  by_cases hts' : t = s
  · rw [hts'] at ht
    have hr : 0 < s.sign * x := ht
    have hu : a * x + s.opp.sign * b = s.sign * (a * (s.sign * x) - b) := by
      have h1 : s.sign * (a * (s.sign * x) - b) = (s.sign * s.sign) * (a * x) - s.sign * b := by ring
      rw [h1, hs2, hso]; ring
    rw [hu] at hxS ⊢
    obtain ⟨v, -, h1, h2⟩ := hlev (s.sign * x) hr hxS
    rw [h2, N42_1ConnectorRead.heights_side hord k ht hxm, abs_eq_sign_mul hr.le,
      Profile.actual_cum_required hav k ((Profile.afterUp_required_iff p s _ _ s).2 hreq) hr.le,
      Profile.afterUp_wall_self, hval _ hr v h1]
    ring
  · rw [eq_opp_of_ne hts'] at ht
    have hxo : 0 < s.opp.sign * x := ht
    have hub : b < s.opp.sign * (a * x + s.opp.sign * b) := by
      have h1 : s.opp.sign * (a * x + s.opp.sign * b) =
        a * (s.opp.sign * x) + (s.opp.sign * s.opp.sign) * b := by ring
      rw [h1, ho2, one_mul]
      linarith [mul_pos ha hxo]
    obtain ⟨z, hz, hzm, hgz, hh⟩ := hfree _ hxS hub
    have hqz : (incident U s.opp.sign).atReal x = z := by
      show (value ((incident U s.opp.sign).chart (realPt x))).re = z
      rw [hchart x, hgz]
      simp [value, realPt, pt]
    have hzm' : z ∉ (p.actual k).marks := fun h => hzm (by
      rw [ambientWord_marks_eq_of_req k hreq]; exact h)
    have hcum : ((p.afterUp s (incident U s.opp.sign)
        (physRemaining s (p.wall s) U)).actual k).cum s.opp |x| = (p.actual k).cum s.opp |z| := by
      by_cases hro : p.required s.opp
      · rw [Profile.actual_cum_required hav k ((Profile.afterUp_required_iff p s _ _ s.opp).2 hro)
            (abs_nonneg x),
          Profile.actual_cum_required hp k hro (abs_nonneg z), Profile.afterUp_wall_opp, if_pos hro,
          (inSide_valid_and_val (hp.1 s.opp) hq hqs hqb hent hext).2 x ht, hqz]
      · exact (Profile.actual_cum_free k (fun h => hro
          ((Profile.afterUp_required_iff p s _ _ s.opp).1 h)) (abs_nonneg x)).trans
          (Profile.actual_cum_free k hro (abs_nonneg z)).symm
    rw [hh, ambientWord_heights_eq_shifted hk hp hreq hzm', sub_add_cancel,
      N42_1ConnectorRead.heights_side hord k ht hxm,
      N42_1ConnectorRead.heights_side hpo k hz hzm', hcum]

/-! ### 5. The field in the terminal pocket -/

/-- If the pocket chart is `g` after an affine map, the pocket field is the affine pullback of the
field read by `g`, with the shift between the two normalizations. -/
theorem pocket_field_affine {k : ℝ} {s : Side} {U : Curve} {q : Pocket} {h H₀ : HField}
    {g : SphereMap} {αg : ℂ → ℝ} {a b : ℝ} (ha0 : 0 < a) (hq : q.ofChord U) (hqs : q.side = s.opp)
    (hg_d : DifferentiableOn ℂ (localCoord g) H) (hg_i : InjOn (localCoord g) H)
    (hg_m : MapsTo (localCoord g) H H) (hαg : Lift H (localCoord g) αg)
    (hlim : ∃ x₀ ∈ s.opp.ray,
      Tendsto αg (𝓝[H] ((a * x₀ + s.opp.sign * b : ℝ) : ℂ)) (𝓝 0))
    (hchart : ∀ z ∈ H, q.chart (pt z) = g (pt ((a : ℂ) * z + ((s.opp.sign * b : ℝ) : ℂ))))
    (hH₀ : H₀ = coordField hWin (localCoord g) αg (chi k) (shift h (-s.sign * (2 * lp k)))) :
    q.inPocket k h =
      shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + ((s.opp.sign * b : ℝ) : ℂ)) (fun _ => 0) H₀)
        (s.sign * (2 * lp k)) := by
  obtain ⟨x₀, hx₀, hαg_lim⟩ := hlim
  let ψ : ℂ → ℂ := fun z => (a : ℂ) * z + ((s.opp.sign * b : ℝ) : ℂ)
  have hψ_c : Continuous ψ := (continuous_const.mul continuous_id).add continuous_const
  have hψ_d : DifferentiableOn ℂ ψ H :=
    ((differentiable_id.const_mul (a : ℂ)).add_const ((s.opp.sign * b : ℝ) : ℂ)).differentiableOn
  have hψ_m : MapsTo ψ H H := fun z hz => by
    have hz' : 0 < z.im := hz
    show 0 < ((a : ℂ) * z + ((s.opp.sign * b : ℝ) : ℂ)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos ha0 hz'
  have hψ_i : InjOn ψ H := fun z₁ _ z₂ _ heq =>
    mul_left_cancel₀ (by exact_mod_cast ha0.ne' : (a : ℂ) ≠ 0) (add_right_cancel heq)
  have hloc_eq : EqOn (localCoord q.chart) (localCoord g ∘ ψ) H := fun z hz =>
    congrArg value (hchart z hz)
  have hψ_lift : Lift H ψ (fun _ => 0) := by
    refine ⟨continuousOn_const, fun z _ => ?_⟩
    have hd : deriv ψ z = (a : ℂ) := by
      have h1 := ((hasDerivAt_id z).const_mul (a : ℂ)).add_const ((s.opp.sign * b : ℝ) : ℂ)
      rw [mul_one] at h1
      exact h1.deriv
    rw [hd]
    exact ⟨by exact_mod_cast ha0.ne', by
      simp [cis, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]⟩
  have hcomp_lift : Lift H (localCoord q.chart) (fun z => αg (ψ z)) := by
    have hcL := lift_comp_H hg_d hαg hψ_d hψ_m hψ_lift
    refine ⟨hcL.1.congr fun z _ => (add_zero _).symm, fun z hz => ?_⟩
    rw [hloc_eq.deriv QuantumZipper.isOpen_H hz]
    have h2 := hcL.2 z hz
    simp only [add_zero] at h2
    exact h2
  have hψ_tend : Tendsto ψ (𝓝[H] (x₀ : ℂ)) (𝓝[H] ((a * x₀ + s.opp.sign * b : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun z hz => hψ_m hz)
    have h1 : ψ (x₀ : ℂ) = ((a * x₀ + s.opp.sign * b : ℝ) : ℂ) := by
      show (a : ℂ) * (x₀ : ℂ) + ((s.opp.sign * b : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [← h1]
    exact (hψ_c.tendsto _).mono_left nhdsWithin_le_nhds
  have hcal := hq.2.2.2.2.2.2.2.2.2
  have hlim_diff : Tendsto (fun z => q.arg z - αg (ψ z)) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
    have h1 := (hcal.2 x₀ (by rw [hqs]; exact hx₀)).sub (hαg_lim.comp hψ_tend)
    rw [sub_zero] at h1
    exact h1
  have harg_eq : EqOn q.arg (fun z => αg (ψ z)) H :=
    lift_eq_of_tendsto_zero hcal.1 hcomp_lift hlim_diff
  have hsh_cancel : shift (shift h (-s.sign * (2 * lp k))) (s.sign * (2 * lp k)) = h := by
    refine DFunLike.ext _ _ fun φ => ?_
    change (h φ + regular hWin (fun _ => -s.sign * (2 * lp k)) φ) +
      regular hWin (fun _ => s.sign * (2 * lp k)) φ = h φ
    rw [N25_2.regular_apply (locallyIntegrableOn_const _),
      N25_2.regular_apply (locallyIntegrableOn_const _), integral_const_mul, integral_const_mul]
    ring
  calc q.inPocket k h
      = q.inPocket k (shift (shift h (-s.sign * (2 * lp k))) (s.sign * (2 * lp k))) := by
        rw [hsh_cancel]
    _ = shift (q.inPocket k (shift h (-s.sign * (2 * lp k)))) (s.sign * (2 * lp k)) :=
        N5_3.pocket_read_shift hq k _ _
    _ = shift (pullAdd hWin ψ (fun _ => 0) H₀) (s.sign * (2 * lp k)) := by
        congr 1
        rw [hH₀]
        unfold Pocket.inPocket coordField
        rw [N4_6FieldCompose.pullAdd_comp hg_d hg_i hg_m (hαg.1.const_mul _) hψ_d hψ_i hψ_m
          continuousOn_const]
        refine N4_6FieldRead.pullAdd_congr_on _ hloc_eq fun z hz => ?_
        rw [harg_eq hz, add_zero]

/-! ### 6. The terminal chord and its chart -/

theorem tendsto_ray_pole (d : Side) :
    Tendsto (fun r : ℝ => realPt (d.sign * r)) atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun r => N9_8.realPt_mem_closure_half _)
  have h1 : Tendsto (fun r : ℝ => ((d.sign * r : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have h2 : ∀ r : ℝ, ‖((d.sign * r : ℝ) : ℂ)‖ = |r| := fun r => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, N14_1.abs_sign, one_mul]
    simp only [h2]
    exact tendsto_abs_atTop_atTop
  exact OnePoint.tendsto_coe_infty.comp h1

theorem exists_gap {S : Set ℝ} (hS : S.Finite) :
    ∃ δ > 0, ∀ u : ℝ, u ≠ 0 → |u| < δ → u ∉ S := by
  have h1 : (S \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    (hS.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
  exact ⟨δ, hδ, fun u hu hlt hm => hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hlt)
    ⟨hm, hu⟩⟩

theorem exists_beyond {S : Set ℝ} (hS : S.Finite) : ∃ R : ℝ, ∀ u : ℝ, R < |u| → u ∉ S := by
  obtain ⟨R, hR⟩ := (hS.image abs).bddAbove
  exact ⟨R, fun u hu hm => absurd (hR ⟨u, hm, rfl⟩) (not_le.2 hu)⟩

theorem abs_lt_of_strictMonoOn {d : Side} {φ : ℝ → ℝ} (hm : StrictMonoOn φ d.ray)
    (hmaps : ∀ x ∈ d.ray, φ x ∈ d.ray) {x x' : ℝ} (hx : x ∈ d.ray) (hx' : x' ∈ d.ray)
    (h : |x| < |x'|) : |φ x| < |φ x'| := by
  have h1 := hmaps x hx
  have h2 := hmaps x' hx'
  cases d with
  | left =>
    have e1 : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have e2 : x' < 0 := by simpa [Side.ray, Side.sign] using hx'
    have e3 : φ x < 0 := by simpa [Side.ray, Side.sign] using h1
    have e4 : φ x' < 0 := by simpa [Side.ray, Side.sign] using h2
    rw [abs_of_neg e1, abs_of_neg e2] at h
    have h3 := hm hx' hx (by linarith)
    rw [abs_of_neg e3, abs_of_neg e4]
    linarith
  | right =>
    have e1 : 0 < x := by simpa [Side.ray, Side.sign] using hx
    have e2 : 0 < x' := by simpa [Side.ray, Side.sign] using hx'
    have e3 : 0 < φ x := by simpa [Side.ray, Side.sign] using h1
    have e4 : 0 < φ x' := by simpa [Side.ray, Side.sign] using h2
    rw [abs_of_pos e1, abs_of_pos e2] at h
    have h3 := hm hx hx' h
    rw [abs_of_pos e3, abs_of_pos e4]
    exact h3

section TerminalCurve
variable {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}

theorem AmbGeom.zero_mem_past (hg : AmbGeom p k s h c) : pt 0 ∈ c.past.trace :=
  ⟨0, unitInterval.zero_mem, hg.pastStart⟩

/-- Some point of the opposite ray still reads the physical boundary. -/
theorem AmbGeom.exists_free_opp (hg : AmbGeom p k s h c) :
    ∃ x ∈ s.opp.ray, c.chart (realPt x) ∉ c.past.trace := by
  have h1 : Tendsto c.chart (𝓝[closure half] pole) (𝓝 (c.chart pole)) :=
    hg.live.continuous pole N1_1.pole_mem_closure_half
  rw [hg.live.infinity] at h1
  have h2 : (c.past.trace)ᶜ ∈ 𝓝 pole :=
    (N9_8.isClosed_trace _).isOpen_compl.mem_nhds hg.live.finitePast
  obtain ⟨r, hr, hr0⟩ := (((h1.comp (tendsto_ray_pole s.opp)).eventually h2).and
    (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨s.opp.sign * r, ?_, hr⟩
  show 0 < s.opp.sign * (s.opp.sign * r)
  rw [← mul_assoc, N4_5G.sign_sq, one_mul]
  exact hr0

/-- **The terminal chord.** Following the last curve `γ` of the cursor closes the past into a simple
chord of the half-plane which avoids the opposite ray. -/
theorem terminal_curve (hg : AmbGeom p k s h c)
    (hfr : ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace) {γ : Curve} (hγs : γ.Simple)
    (hγh : halfChord γ) (hγd : Disjoint γ.realTrace s.opp.ray) {U : Curve}
    (hU : U = c.past.join (γ.map c.chart)) :
    U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
    U.trace = c.past.trace ∪ c.chart '' γ.trace ∧
    (∀ z ∈ γ.trace, z ≠ realPt 0 → c.chart z ∉ c.past.trace) ∧
    (∀ x ∈ s.opp.ray, c.chart (realPt x) ∈ U.trace → c.chart (realPt x) ∈ c.past.trace) := by
  subst hU
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨hγ0, hγ1, hγsub⟩ := hγh
  have hreal : ∀ u : ℂ, u ∈ Hbar → pt u ∈ γ.trace → u ∉ H →
      u = 0 ∨ ∃ y ∈ s.ray, u = (y : ℂ) := by
    intro u hu hm huH
    have him : u.im = 0 := le_antisymm (le_of_not_gt huH) hu
    have huR : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [him])
    by_cases h0 : u.re = 0
    · left
      rw [huR, h0, Complex.ofReal_zero]
    · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray h0
      refine Or.inr ⟨u.re, ?_, huR⟩
      by_cases hts : t = s
      · exact hts ▸ ht
      · have h1 : realPt u.re ∈ γ.trace := by
          have h2 : pt u = realPt u.re := congrArg pt huR
          rw [← h2]
          exact hm
        exact (Set.disjoint_left.1 hγd h1 (eq_opp_of_ne hts ▸ ht)).elim
  have hfresh : ∀ z ∈ γ.trace, z ≠ realPt 0 → c.chart z ∉ c.past.trace := by
    intro z hz hz0
    rcases N1_1.mem_cl_cases (hγsub hz) with rfl | ⟨w, hw, rfl⟩
    · rw [hg.live.infinity]; exact hg.live.finitePast
    · by_cases hwH : w ∈ H
      · exact hg.live.free (pt w) ⟨w, hwH, rfl⟩
      · rcases hreal w hw hz hwH with h0 | ⟨y, hy, hyw⟩
        · exact (hz0 (congrArg pt h0)).elim
        · rw [hyw]; exact hfr y hy
  have hinj : InjOn c.chart γ.trace :=
    (N42_1LiveChart.injOn_free_root hg.live hg.profile).mono
      (show γ.trace ⊆ {z ∈ closure half | z = realPt 0 ∨ c.chart z ∉ c.past.trace} from
        fun z hz => ⟨hγsub hz, (em (z = realPt 0)).imp id (hfresh z hz)⟩)
  obtain ⟨hms, hm0, hm1, -⟩ := map_ends_and_openTrace (N4_1.isCompact_trace γ) subset_rfl
    (hg.live.continuous.mono hγsub) hinj hγs
  have hj : c.past.finish = (γ.map c.chart).start := by
    rw [hm0, hγ0]; exact hg.live.tip.symm
  have hmtr : (γ.map c.chart).trace = c.chart '' γ.trace :=
    N4_1.trace_map_compact hK hγsub hg.live.continuous
  have htr : (c.past.join (γ.map c.chart)).trace = c.past.trace ∪ c.chart '' γ.trace := by
    rw [N42_1JoinGeometry.trace_join hj, hmtr]
  have hsimp : (c.past.join (γ.map c.chart)).Simple := by
    by_cases hnt : c.past.Nontrivial
    · refine N42_1JoinGeometry.simple_join (hg.simplePast hnt) hms hj ?_
      rintro z ⟨hz1, hz2⟩
      rw [hmtr] at hz2
      obtain ⟨w, hw, rfl⟩ := hz2
      by_cases hw0 : w = realPt 0
      · rw [hw0]; exact hg.live.tip
      · exact (hfresh w hw hw0 hz1).elim
    · rw [N42_1JoinGeometry.join_trivial_left hj hnt]; exact hms
  have hhalf : halfChord (c.past.join (γ.map c.chart)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [N31_6.start_join hj]; exact hg.pastStart
    · rw [N31_6.finish_join hj, hm1, hγ1]; exact hg.live.infinity
    · rw [htr]
      refine union_subset hg.pastSub ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hg.live.closed (hγsub hw)
  refine ⟨hsimp, hhalf, ?_, htr, hfresh, ?_⟩
  · rw [Set.disjoint_left]
    intro z hz hzr
    have hz' : realPt z ∈ (c.past.join (γ.map c.chart)).trace := hz
    rw [htr] at hz'
    rcases hz' with h1 | ⟨w, hw, hweq⟩
    · exact Set.disjoint_left.1 hg.pastAvoidOpp h1 hzr
    · rcases N1_1.mem_cl_cases (hγsub hw) with h1 | ⟨u, hu, h1⟩
      · rw [h1, hg.live.infinity] at hweq
        exact OnePoint.coe_ne_infty (z : ℂ) hweq.symm
      · rw [h1] at hweq hw
        by_cases huH : u ∈ H
        · exact N15_6P.realPt_not_half z (hweq ▸ hg.profile.1 ⟨u, huH, rfl⟩)
        · rcases hreal u hu hw huH with h0 | ⟨y, hy, hyu⟩
          · have h2 : realPt z ∈ c.past.trace := by
              rw [← hweq, h0]; exact hg.profile.2.1
            exact Set.disjoint_left.1 hg.pastAvoidOpp h2 hzr
          · rw [hyu] at hweq
            obtain ⟨q, hq', hqeq, -⟩ := hg.profile.2.2.1 s y hy (hfr y hy)
            have hqz : q = z := N61_1.realPt_injective (hqeq.symm.trans hweq)
            rw [hqz] at hq'
            have h3 : 0 < s.sign * z := hq'
            have h4 : 0 < s.opp.sign * z := hzr
            rw [N6_6.opp_sign] at h4
            linarith
  · intro x hx hm
    rw [htr] at hm
    rcases hm with h1 | ⟨w, hw, hweq⟩
    · exact h1
    · by_contra hfx
      rcases N1_1.mem_cl_cases (hγsub hw) with h1 | ⟨u, hu, h1⟩
      · rw [h1, hg.live.infinity] at hweq
        exact N42_1LiveChart.finite_image hg.live hg.profile (ofReal_mem_Hbar x) hweq.symm
      · rw [h1] at hweq hw
        have h2 : u = (x : ℂ) := N42_1RayProfile.free_fiber hg.profile hx hfx hu hweq
        rw [h2] at hw
        exact Set.disjoint_left.1 hγd hw hx

end TerminalCurve

/-- Everything read off the terminal chord `U` through a chart `f` that carries the field `H₀` and
the boundary heights `hts`. -/
def TerminalAt (p : Profile) (k : ℝ) (s : Side) (h : HField) (U : Curve) (f : SphereMap)
    (H₀ : HField) (hts : ℝ → ℝ) : Prop :=
  U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
  physDescribes s (p.wall s) U (physRemaining s (p.wall s) U) ∧
  (∀ x : ℝ, 0 ≤ x → (physRemaining s (p.wall s) U).val x ≤ 0) ∧
  (physRemaining s (p.wall s) U).endsOK ∧
  (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).valid ∧
  (p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).endsOK ∧
  ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
    EqOn (incident U s.opp.sign).chart (f ∘ translate (s.opp.sign * b) ∘ dilation a)
      (closure half) ∧
    (incident U s.opp.sign).inPocket k h =
      shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (s.opp.sign * b : ℝ)) (fun _ => 0) H₀)
        (s.sign * (2 * lp k)) ∧
    ∃ S : Set ℝ, S.Finite ∧
      ((p.afterUp s (incident U s.opp.sign) (physRemaining s (p.wall s) U)).actual k).marks ⊆ S ∧
      ∀ x ∉ S, ((p.afterUp s (incident U s.opp.sign)
        (physRemaining s (p.wall s) U)).actual k).heights k x =
          hts (a * x + s.opp.sign * b) + s.sign * (2 * lp k)

/-- **Terminal reading through a chart.** A conformal chart `f` of the component of the half-plane
off `U` whose lift, levels and heights are known determines the terminal data. -/
theorem terminalAt_of_chart {p : Profile} {k : ℝ} {s : Side} {h : HField} (hk : 0 < k)
    (hp : p.valid) (hend : p.endsOK) (hreq : p.required s) {U : Curve} (hUs : U.Simple)
    (hUh : halfChord U) (hUopp : Disjoint U.realTrace s.opp.ray) {f : SphereMap}
    (hf_c : ContinuousOn f (closure half)) (hf_cl : MapsTo f (closure half) (closure half))
    (hf_holo : DifferentiableOn ℂ (localCoord f) H) (hf_m : MapsTo (localCoord f) H H)
    (hf_i : InjOn (localCoord f) H) (hf_disj : Disjoint (f '' half) U.trace)
    (hf_bdry : ∀ z ∈ closure half \ half, f z ∈ (closure half \ half) ∪ U.trace)
    (hf_pole : f pole = pole) (hf_fin : ∀ z : ℂ, z ∈ Hbar → f (pt z) ≠ pole)
    (hf_opp : ∃ x₁ ∈ s.opp.ray, ∃ y₁ ∈ s.opp.ray, f (realPt x₁) = realPt y₁)
    (hf_no0 : ∀ x ∈ s.ray, f (realPt x) ≠ pt 0)
    {αf : ℂ → ℝ} (hαf : Lift H (localCoord f) αf)
    (hαlim : ∀ u ∈ s.opp.ray, f (realPt u) ∉ U.trace → Tendsto αf (𝓝[H] (u : ℂ)) (𝓝 0))
    {H₀ : HField}
    (hH₀ : H₀ = coordField hWin (localCoord f) αf (chi k) (shift h (-s.sign * (2 * lp k))))
    {hts : ℝ → ℝ} {Sg : Set ℝ} (hSg : Sg.Finite) (hSg0 : (0 : ℝ) ∈ Sg)
    (hlevel : ∀ u ∉ Sg, (u ∈ s.ray ∨ u ∈ s.opp.ray ∧ f (realPt u) ∈ U.trace) →
      ∃ v ≤ (0 : ℝ), LevelAt s (p.wall s) f u v ∧
        hts u + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v))
    (hroot : ∃ δ > 0, ∀ u ∈ s.ray, s.sign * u < δ → LevelAt s (p.wall s) f u 0)
    (hnear : ∀ x₀ ∈ s.opp.ray, f (realPt x₀) = pt 0 → ∃ δ > 0, ∀ x ∈ s.opp.ray,
      |x| < |x₀| → |x₀| - δ < |x| → LevelAt s (p.wall s) f x 0)
    (hfar : ∃ R : ℝ, ∀ u ∈ s.ray, R < s.sign * u → LevelAt s (p.wall s) f u 0)
    (hfree : ∀ u ∈ s.opp.ray, u ∉ Sg → f (realPt u) ∉ U.trace →
      ∃ z ∈ s.opp.ray, z ∉ (ambientWord p k s).marks ∧ f (realPt u) = realPt z ∧
        hts u = (ambientWord p k s).heights k z) :
    TerminalAt p k s h U f H₀ hts := by
  obtain ⟨-, hq, hqs, -, -, hent, hext, hqb, hbank⟩ := incident_side_of_free hUs hUh hUopp
  obtain ⟨-, a, b, ha, hb, hch⟩ := conformal_factor_of_comp hUs hUh hUopp hq hqs hqb hf_c hf_cl
    hf_holo hf_m hf_i hf_disj hf_bdry hf_pole hf_fin hf_opp hf_no0
  have hs2 : s.sign * s.sign = 1 := N4_5G.sign_sq s
  have ho2 : s.opp.sign * s.opp.sign = 1 := N4_5G.sign_sq s.opp
  have hso : s.opp.sign = -s.sign := N6_6.opp_sign s
  have hchart : ∀ x : ℝ, (incident U s.opp.sign).chart (realPt x) =
      f (realPt (a * x + s.opp.sign * b)) := fun x => by
    have h1 := hch (N9_8.realPt_mem_closure_half x)
    simp only [Function.comp_apply] at h1
    rw [N61_1.dilation_realPt, ← Complex.ofReal_mul, translate_realPt] at h1
    exact h1
  have hchartH : ∀ z ∈ H, (incident U s.opp.sign).chart (pt z) =
      f (pt ((a : ℂ) * z + ((s.opp.sign * b : ℝ) : ℂ))) := fun z hz => by
    have h1 := hch (N1_1.pt_mem_cl (show 0 < z.im from hz).le)
    have h2 : (translate ((s.opp.sign : ℂ) * (b : ℂ)) ∘ dilation a) (pt z) =
        pt ((a : ℂ) * z + ((s.opp.sign * b : ℝ) : ℂ)) := by
      rw [Complex.ofReal_mul]; rfl
    exact h1.trans (congrArg f h2)
  have hpre : ∀ u : ℝ, ∃ x : ℝ, a * x + s.opp.sign * b = u := fun u =>
    ⟨(u - s.opp.sign * b) / a, by
      have h1 : a * ((u - s.opp.sign * b) / a) = u - s.opp.sign * b := by field_simp
      rw [h1, sub_add_cancel]⟩
  have hin : ∀ u : ℝ, 0 < s.sign * u + b → f (realPt u) ∈ U.trace := by
    intro u hu
    obtain ⟨x, rfl⟩ := hpre u
    have e : s.sign * (a * x + s.opp.sign * b) + b =
        a * (s.sign * x) + (1 - s.sign * s.sign) * b := by rw [hso]; ring
    rw [e, hs2, sub_self, zero_mul, add_zero] at hu
    have hpos : 0 < s.sign * x := (mul_pos_iff_of_pos_left ha).1 hu
    have h1 : (incident U s.opp.sign).chart (realPt x) ∈
        bank (incident U s.opp.sign).chart s.opp.opp :=
      ⟨realPt x, ⟨x, by rw [show s.opp.opp = s by cases s <;> rfl]; exact hpos, rfl⟩, rfl⟩
    rw [hbank, hchart x] at h1
    exact image_mono Ioo_subset_Icc_self h1
  have hout : ∀ u : ℝ, b < s.opp.sign * u → f (realPt u) ∉ U.trace := by
    intro u hu
    obtain ⟨x, rfl⟩ := hpre u
    have e : s.opp.sign * (a * x + s.opp.sign * b) =
        a * (s.opp.sign * x) + (s.opp.sign * s.opp.sign) * b := by ring
    rw [e, ho2, one_mul] at hu
    have hpos : 0 < s.opp.sign * x := (mul_pos_iff_of_pos_left ha).1 (by linarith)
    have h1 : (incident U s.opp.sign).chart (realPt x) ∈ (incident U s.opp.sign).base :=
      ⟨realPt x, ⟨x, by rw [hqs]; exact hpos, rfl⟩, rfl⟩
    rw [hqb, hchart x] at h1
    obtain ⟨y, hy, hye⟩ := h1
    intro hm
    exact Set.disjoint_left.1 hUopp (show realPt y ∈ U.trace by rw [hye]; exact hm) hy
  have h0b : f (realPt (s.opp.sign * b)) = pt 0 := by
    have h1 := hchart 0
    rw [mul_zero, zero_add] at h1
    exact h1.symm.trans hent
  have hoppray : ∀ u : ℝ, b < s.opp.sign * u → u ∈ s.opp.ray := fun u hu => hb.trans_lt hu
  have hfield := pocket_field_affine (k := k) (h := h) (H₀ := H₀) ha hq hqs hf_holo hf_i hf_m hαf
    ⟨s.opp.sign, show 0 < s.opp.sign * s.opp.sign by rw [ho2]; exact one_pos, by
      have h1 : b < s.opp.sign * (a * s.opp.sign + s.opp.sign * b) := by
        have e : s.opp.sign * (a * s.opp.sign + s.opp.sign * b) =
          (s.opp.sign * s.opp.sign) * (a + b) := by ring
        rw [e, ho2, one_mul]; linarith
      exact hαlim _ (hoppray _ h1) (hout _ h1)⟩ hchartH hH₀
  obtain ⟨h1, h2, h3, h4, h5, S, hS, hSm, hSh⟩ := terminal_profile (k := k) hk hp hend hreq hUs hUh
    hUopp ha hchart (hts := hts) hSg
    (fun u hu hpos => by
      have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ hSg0)
      obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray hu0
      by_cases hts' : t = s
      · exact hlevel u hu (Or.inl (hts' ▸ ht))
      · exact hlevel u hu (Or.inr ⟨eq_opp_of_ne hts' ▸ ht, hin u hpos⟩))
    (by
      rcases hb.eq_or_lt with hb0 | hb0
      · obtain ⟨δ, hδ, hr⟩ := hroot
        refine ⟨δ, hδ, fun u hu1 hu2 => ?_⟩
        rw [← hb0, add_zero] at hu1 hu2
        exact hr u hu1 hu2
      · have hx₀ : s.opp.sign * (s.opp.sign * b) = b := by rw [← mul_assoc, ho2, one_mul]
        have hx₀r : s.opp.sign * b ∈ s.opp.ray := by
          show 0 < s.opp.sign * (s.opp.sign * b); rw [hx₀]; exact hb0
        obtain ⟨δ, hδ, hn⟩ := hnear _ hx₀r h0b
        refine ⟨min δ b, lt_min hδ hb0, fun u hu1 hu2 => ?_⟩
        have h1 : s.opp.sign * u = b - (s.sign * u + b) := by rw [hso]; ring
        have h2 : s.sign * u + b < b := hu2.trans_le (min_le_right _ _)
        have h3 : s.sign * u + b < δ := hu2.trans_le (min_le_left _ _)
        have hur : 0 < s.opp.sign * u := by rw [h1]; linarith
        have hx₀n : (0 : ℝ) ≤ s.opp.sign * (s.opp.sign * b) := by rw [hx₀]; exact hb
        refine hn u hur ?_ ?_
        · rw [abs_eq_sign_mul hur.le, abs_eq_sign_mul hx₀n, hx₀, h1]; linarith
        · rw [abs_eq_sign_mul hur.le, abs_eq_sign_mul hx₀n, hx₀, h1]; linarith)
    (by
      obtain ⟨R, hR⟩ := hfar
      exact ⟨max R 0, fun u hu => hR u ((le_max_right R 0).trans_lt hu)
        ((le_max_left R 0).trans_lt hu)⟩)
    (fun u hu hub => hfree u (hoppray u hub) hu (hout u hub))
  exact ⟨hUs, hUh, hUopp, h1, h2, h3, h4, h5, a, b, ha, hb, hch, hfield, S, hS, hSm, hSh⟩

/-! ### 7. The two completing steps -/

/-- The levels and heights of a cursor on the opposite ray, off a finite set. -/
theorem AmbGeom.opp_levels {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hg : AmbGeom p k s h c) (hp : p.valid) (hwo : c.w.ordered) :
    ∃ S : Set ℝ, S.Finite ∧ c.w.marks ⊆ S ∧
      (∀ x ∈ s.opp.ray, x ∉ S → c.chart (realPt x) ∈ c.past.trace →
        ∃ v ≤ (0 : ℝ), LevelAt s (p.wall s) c.chart x v ∧
          c.w.heights k x + s.sign * (2 * lp k) = s.sign * lam k * (1 + avoid k + v)) ∧
      (∀ x ∈ s.opp.ray, x ∉ S → c.chart (realPt x) ∉ c.past.trace →
        ∃ z ∈ s.opp.ray, z ∉ (ambientWord p k s).marks ∧ c.chart (realPt x) = realPt z ∧
          c.w.heights k x = (ambientWord p k s).heights k z) ∧
      (∀ x ∈ s.ray, x ∉ S → c.chart (realPt x) ∉ c.past.trace →
        ∃ y ∈ s.ray, c.chart (realPt x) = realPt y ∧
          c.w.cum s |x| = -2 + (p.wall s).val |y|) := by
  obtain ⟨S, hS, hSm, hSh⟩ := hg.heights
  refine ⟨S, hS, hSm, fun x hx hxS htr => ?_, fun x hx hxS hfr => ?_, fun x hx hxS hfr => ?_⟩
  · rcases ((hSh s.opp x hx hxS).2 htr).2 rfl with ⟨v, hv, hEv, hh⟩ | ⟨hN, hh⟩
    · exact ⟨v, hv, Or.inl hEv, hh⟩
    · exact ⟨0, le_rfl, Or.inr ⟨hN, rfl⟩, by rw [add_zero]; exact hh⟩
  · obtain ⟨z, hz, hzm, hcz, hcum⟩ := (hSh s.opp x hx hxS).1 hfr
    refine ⟨z, hz, hzm, hcz, ?_⟩
    rw [N42_1ConnectorRead.heights_side hwo k hx fun hm => hxS (hSm hm),
      N42_1ConnectorRead.heights_side (ambientWord_ordered hp k s) k hz hzm, hcum]
  · obtain ⟨y, hy, -, hcy, hcum⟩ := (hSh s x hx hxS).1 hfr
    exact ⟨y, hy, hcy, hcum.trans (ambientWord_cum_side hp k s (abs_nonneg y))⟩

theorem AmbGeom.near_root {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hg : AmbGeom p k s h c) {x₀ : ℝ} (hx₀ : x₀ ∈ s.opp.ray) (h0 : c.chart (realPt x₀) = pt 0) :
    ∃ δ > 0, ∀ x ∈ s.opp.ray, |x| < |x₀| → |x₀| - δ < |x| →
      LevelAt s (p.wall s) c.chart x 0 := by
  obtain ⟨δ, hδ, hn⟩ := hg.nearOriginZero x₀ hx₀ h0
  exact ⟨δ, hδ, fun x hx h1 h2 => (hn x hx h1 h2).imp id fun h3 => ⟨h3, rfl⟩⟩

theorem alongRay_avoids_opp (s : Side) : Disjoint (alongRay s).realTrace s.opp.ray := by
  rw [Set.disjoint_left]
  intro z hz hzr
  rcases ZipConj.alongRay_trace_cases (show realPt z ∈ (alongRay s).trace from hz) with
    h1 | ⟨t, ht, h1⟩
  · exact OnePoint.coe_ne_infty (z : ℂ) h1
  · rw [← N61_1.realPt_injective h1] at ht
    have h4 : 0 < s.opp.sign * z := hzr
    rw [N6_6.opp_sign] at h4
    linarith

set_option maxHeartbeats 1000000 in
/-- **Completion by a connector.** If no force point is left on the `s`-ray, the last curve runs
along the whole ray and the cursor itself reads the terminal pocket. -/
theorem terminal_connect {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hwo : c.w.ordered) (hnr : ¬ c.w.ready)
    (hopp0 : avoid k ≤ c.w.cum s.opp 0) (hemp : c.w.sites s ∩ s.ray = ∅) {U : Curve}
    (hU : U = c.past.join ((alongRay s).map c.chart)) :
    TerminalAt p k s h U c.chart c.h (c.w.heights k) := by
  have hfresh := ambGeom_sRayFresh_of_not_ready hk hg hwo hnr hopp0
  obtain ⟨hUs, hUh, hUopp, hUtr, hfr', hback⟩ := terminal_curve hg hfresh (ZipConj.alongRay_simple s)
    ⟨N14_1.alongRay_start s, N14_1.alongRay_finish s, ZipConj.alongRay_sub s⟩
    (alongRay_avoids_opp s) hU
  have hpast : c.past.trace ⊆ U.trace := by rw [hUtr]; exact subset_union_left
  have hso : s.opp.sign = -s.sign := N6_6.opp_sign s
  obtain ⟨S, hS, hSm, hSt, hSf, hSs⟩ := hg.opp_levels hp hwo
  -- the cumulative weight of the empty ray is `-2`, and the wall is at its top level `0` there
  have hconst : ∀ r : ℝ, 0 ≤ r → c.w.cum s r = c.w.cum s 0 := fun r hr =>
    N42_1ForwardGeometry.cum_constant_before_vertex hwo s hr (by
      rw [(N42_1ForwardGeometry.distance_top_iff hwo s).2 hemp]; exact ENNReal.ofReal_lt_top)
  have hlow : c.w.cum s 0 ≤ -2 := by
    by_contra hgt
    push_neg at hgt
    refine hnr (N61_1.ready_of hwo fun d => ?_)
    by_cases hds : d = s
    · rw [hds]; exact hgt
    · rw [eq_opp_of_ne hds]
      unfold avoid at hopp0
      linarith [hk.1]
  have htop : c.w.cum s 0 = -2 := by
    obtain ⟨R, hR0, hR⟩ := Wall.top_eq_val_large (hp.1 s)
    obtain ⟨B, hB⟩ := exists_beyond hS
    have hKc : IsClosed (pt '' Metric.closedBall (0 : ℂ) R) :=
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
    have hKp : pole ∉ pt '' Metric.closedBall (0 : ℂ) R := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    have h1 : Tendsto c.chart (𝓝[closure half] pole) (𝓝 (c.chart pole)) :=
      hg.live.continuous pole N1_1.pole_mem_closure_half
    rw [hg.live.infinity] at h1
    obtain ⟨r, ⟨hr, hr0⟩, hrB⟩ := ((((h1.comp (tendsto_ray_pole s)).eventually
      (hKc.isOpen_compl.mem_nhds hKp)).and (eventually_gt_atTop (0 : ℝ))).and
      (eventually_gt_atTop B)).exists
    have hrr : 0 < s.sign * (s.sign * r) := by
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr0
    have habs : |s.sign * r| = r := by
      rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr0]
    obtain ⟨y, hy, hcy, hcum⟩ := hSs (s.sign * r) hrr (hB _ (by rw [habs]; exact hrB))
      (hfresh _ hrr)
    have hyR : R ≤ |y| := by
      by_contra hlt
      push_neg at hlt
      refine hr ⟨(y : ℂ), ?_, hcy.symm⟩
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hlt.le
    rw [hconst _ (abs_nonneg _), hR _ hyR] at hcum
    linarith [(hend s hreq).2]
  have hlev0 : ∀ u ∈ s.ray, u ∉ S → LevelAt s (p.wall s) c.chart u 0 := by
    intro u hu huS
    left
    filter_upwards [(isOpen_ray s).mem_nhds hu, hS.isClosed.isOpen_compl.mem_nhds huS] with u' h1 h2
    obtain ⟨y, hy, hcy, hcum⟩ := hSs u' h1 h2 (hfresh u' h1)
    rw [hconst _ (abs_nonneg _), htop] at hcum
    refine ⟨hcy ▸ ⟨y, hy, rfl⟩, ?_⟩
    have h3 : |(value (c.chart (realPt u'))).re| = |y| := by
      rw [hcy]; simp [value, realPt, pt]
    rw [h3]
    linarith
  obtain ⟨αm, hαm, hαlim, hαf⟩ := hg.fieldLift
  refine terminalAt_of_chart hk.1 hp hend hreq hUs hUh hUopp hg.live.continuous hg.live.closed
    hg.holo hg.mapsH hg.injH ?_ ?_ hg.live.infinity
    (fun z hz => N42_1LiveChart.finite_image hg.live hg.profile hz) ?_ ?_ hαm
    (fun u hu hfu => hαlim u hu fun hm => hfu (hpast hm)) hαf (Sg := S ∪ {0})
    (hS.union (Set.finite_singleton 0)) (Or.inr rfl) ?_ ?_ ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    rw [hUtr] at hmem
    rcases hmem with h1 | ⟨w, hw, hweq⟩
    · exact hg.live.free z hz h1
    · have h1 : w = z := N42_1LiveChart.injOn_free_root hg.live hg.profile
        ⟨ZipConj.alongRay_sub s hw, (em (w = realPt 0)).imp id (hfr' w hw)⟩
        ⟨subset_closure hz, Or.inr (hg.live.free z hz)⟩ hweq
      rcases ZipConj.alongRay_trace_cases hw with h2 | ⟨t, -, h2⟩
      · exact N15_6P.pole_not_half (h2 ▸ h1 ▸ hz)
      · exact N15_6P.realPt_not_half t (h2 ▸ h1 ▸ hz)
  · exact fun z hz => (hg.bdryToBdry z hz).imp id fun h1 => hpast h1
  · obtain ⟨x, hx, hxf⟩ := hg.exists_free_opp
    obtain ⟨y, hy, hcy, -⟩ := hg.profile.2.2.1 s.opp x hx hxf
    exact ⟨x, hx, y, hy, hcy⟩
  · exact fun x hx h0 => hfresh x hx (by rw [h0]; exact hg.zero_mem_past)
  · rintro u hu (hus | ⟨huo, htr⟩)
    · have huS : u ∉ S := fun hm => hu (Or.inl hm)
      refine ⟨0, le_rfl, hlev0 u hus huS, ?_⟩
      rw [N42_1ConnectorRead.heights_side hwo k hus fun hm => huS (hSm hm),
        hconst _ (abs_nonneg _), htop]
      have h1 := flank_height_shift_eq k hk.1 s
      rw [hso] at h1
      linarith
    · exact hSt u huo (fun hm => hu (Or.inl hm)) (hback u huo htr)
  · obtain ⟨δ, hδ, hgap⟩ := exists_gap hS
    refine ⟨δ, hδ, fun u hu hlt => hlev0 u hu (hgap u ?_ ?_)⟩
    · rintro rfl
      have h1 : 0 < s.sign * (0 : ℝ) := hu
      rw [mul_zero] at h1
      exact lt_irrefl _ h1
    · rw [abs_eq_sign_mul (le_of_lt hu)]; exact hlt
  · exact fun x₀ hx₀ h0 => hg.near_root hx₀ h0
  · obtain ⟨R, hR⟩ := exists_beyond hS
    exact ⟨R, fun u hu hlt => hlev0 u hu (hR u (by rw [abs_eq_sign_mul (le_of_lt hu)]; exact hlt))⟩
  · exact fun u hu huS hfu => hSf u hu (fun hm => huS (Or.inl hm)) fun hm => hfu (hpast hm)

/-- A finite point of the closed trace of a transient stage is a value of its curve. -/
theorem exists_time_of_mem_trace {a : Stage} (hg : a.generated) (htop : a.life = ⊤) {w : ℂ}
    (hw : pt w ∈ a.path.trace) : ∃ t : ℝ≥0, a.η t = w := by
  rw [N9_2Path.trace_path hg] at hw
  obtain ⟨u, -, hu⟩ := hw
  unfold Stage.fromTime at hu
  split_ifs at hu with h1
  · exact ⟨_, OnePoint.coe_injective hu⟩
  · unfold Stage.endPoint at hu
    rw [if_pos htop] at hu
    exact (OnePoint.coe_ne_infty w hu.symm).elim

set_option maxHeartbeats 1600000 in
/-- **Completion by a curve.** If the active curve of a ready cursor reaches the pole, its opposite
pocket, read through the cursor, is the terminal pocket. -/
theorem terminal_active {p : Profile} {k : ℝ} {s : Side} {h : HField} {c : Cursor}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hg : AmbGeom p k s h c) (hwo : c.w.ordered)
    (hfresh : ∀ x ∈ s.ray, c.chart (realPt x) ∉ c.past.trace) {a : Stage}
    (hge : a ∈ N4_6Gen.Gen) (hG8 : a ∈ N2_8Transfer.G8) (htop : a.life = ⊤)
    (hdisj : Disjoint a.path.realTrace s.opp.ray) {U : Curve}
    (hU : U = c.past.join (a.path.map c.chart)) :
    TerminalAt p k s h U (c.chart ∘ (incident a.path s.opp.sign).chart)
      ((incident a.path s.opp.sign).inPocket k c.h)
      ((incident a.path s.opp.sign).pocketHeights c.w k) := by
  have hW : Continuous a.W := hge.1.1.1
  have hW0 : a.W 0 = 0 := hge.1.2.1
  have hgn : a.generated := N4_6Gen.generated_of_mem hge
  obtain ⟨ha0, ha1, hasub, has, -⟩ :=
    N42_1InfiniteGeometry.infinite_geometry hgn (N2_8Transfer.simpleStage_of_mem hG8) htop
  have hah : halfChord a.path := ⟨ha0, ha1, hasub⟩
  obtain ⟨hUs, hUh, hUopp, hUtr, hfr', hback⟩ := terminal_curve hg hfresh has hah hdisj hU
  have hpast : c.past.trace ⊆ U.trace := by rw [hUtr]; exact subset_union_left
  obtain ⟨-, hP, hPs, -, -, hP0, hP1, hPb, hPbank⟩ := incident_side_of_free has hah hdisj
  have hstr := incident_stripChart_free has hah hdisj
  generalize incident a.path s.opp.sign = P at hP hPs hP0 hP1 hPb hPbank hstr ⊢
  have hP0' : P.chart (pt 0) = pt 0 := hP0
  have hP1' : P.chart pole = pole := hP1
  have hPc : ContinuousOn P.chart (closure half) := hstr.1.1.2
  have hPi : InjOn P.chart (closure half) := hstr.2
  have hPdom : ∀ z ∈ half, ∃ u ∈ points P.dom, pt u = P.chart z := fun z hz =>
    hstr.1.1.1.2.2.1.mapsTo hz
  have hPhalf : MapsTo P.chart half half := fun z hz => by
    obtain ⟨u, hu, hue⟩ := hPdom z hz
    exact ⟨u, (N9_8.dom_subset hP hu).1, hue⟩
  have hPcl : MapsTo P.chart (closure half) (closure half) := hPhalf.closure_of_continuousOn hPc
  have hPfin : ∀ z : ℂ, z ∈ Hbar → P.chart (pt z) ≠ pole := fun z hz he =>
    OnePoint.coe_ne_infty z
      (hPi (N1_1.pt_mem_cl hz) N1_1.pole_mem_closure_half (he.trans hP1'.symm))
  have hPloc : ∀ z ∈ H, pt (localCoord P.chart z) = P.chart (pt z) := fun z hz => by
    obtain ⟨u, -, hue⟩ := hPdom (pt z) ⟨z, hz, rfl⟩
    show pt (value (P.chart (pt z))) = P.chart (pt z)
    rw [← hue]
    rfl
  obtain ⟨hPd, hPm, hPinj, -, hParg⟩ := N4_5J.pocket_facts hP
  have hcal := hP.2.2.2.2.2.2.2.2.2
  have hloc : EqOn (localCoord (c.chart ∘ P.chart))
      (localCoord c.chart ∘ localCoord P.chart) H := fun z hz => by
    show value (c.chart (P.chart (pt z))) = value (c.chart (pt (localCoord P.chart z)))
    rw [hPloc z hz]
  have hPopp : ∀ x ∈ s.opp.ray, P.chart (realPt x) = realPt (P.atReal x) ∧ P.atReal x ∈ s.opp.ray :=
    fun x hx => by
      have h1 := N4_5ZE.base_pt hP (x := x) (by rw [hPs]; exact hx)
      rw [hPs] at h1
      exact h1
  have hPray : ∀ x ∈ s.ray, P.chart (realPt x) ∈ a.path.trace := fun x hx => by
    have h1 : P.chart (realPt x) ∈ bank P.chart s.opp.opp :=
      ⟨realPt x, ⟨x, by rw [show s.opp.opp = s by cases s <;> rfl]; exact hx, rfl⟩, rfl⟩
    rw [hPbank] at h1
    exact image_mono Ioo_subset_Icc_self h1
  have hmono : StrictMonoOn P.atReal s.opp.ray := by
    have h1 := N5_3.pocket_atReal_strictMono hP
    rw [hPs] at h1
    exact h1
  have hcont : ContinuousOn P.atReal s.opp.ray := by
    have h1 := N4_5ZE.continuousOn_hR hP
    rw [hPs] at h1
    exact h1
  have hFc : ContinuousOn (localCoord P.chart) Hbar := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w : ℂ => P.chart (pt w)) Hbar z :=
      (hPc (pt z) (N1_1.pt_mem_cl hz)).comp OnePoint.continuous_coe.continuousWithinAt
        fun w hw => N1_1.pt_mem_cl hw
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => P.chart (pt w))
      (N4_5.continuousAt_value (hPfin z hz)) h1
  -- the chart reads no real interval on the `s`-ray: the curve would run along the real line
  have hnoreal : ∀ u ∈ s.ray, ¬ ∀ᶠ u' in 𝓝 u,
      (c.chart ∘ P.chart) (realPt u') ∈ s.physicalRay := by
    intro u hu hEv
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hEv.and ((isOpen_ray s).mem_nhds hu))
    have hread : ∀ x ∈ Icc (u - ε / 2) (u + ε / 2),
        (∃ t : ℝ≥0, a.η t = localCoord P.chart (x : ℂ)) ∧ (localCoord P.chart (x : ℂ)).im = 0 := by
      intro x hx
      obtain ⟨h1, h2⟩ := hball (y := x) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
      have h3 : P.chart (realPt x) ∈ a.path.trace := hPray x h2
      rcases N1_1.mem_cl_cases (hPcl (N9_8.realPt_mem_closure_half x)) with h4 | ⟨w, hw, h4⟩
      · exact (hPfin (x : ℂ) (ofReal_mem_Hbar x) h4).elim
      · have h5 : localCoord P.chart (x : ℂ) = w := by
          show value (P.chart (realPt x)) = w
          rw [h4]; rfl
        rw [h5]
        refine ⟨exists_time_of_mem_trace hgn htop (h4 ▸ h3), ?_⟩
        by_contra hne
        have hwH : w ∈ H := lt_of_le_of_ne hw (Ne.symm hne)
        have h6 : c.chart (P.chart (realPt x)) ∈ s.physicalRay := h1
        rw [h4] at h6
        obtain ⟨y, -, hy⟩ := h6
        exact N15_6P.realPt_not_half y (hy ▸ hg.profile.1 ⟨w, hwH, rfl⟩)
    have hKc : IsClosed (pt '' ((fun x : ℝ => localCoord P.chart (x : ℂ)) ''
        Icc (u - ε / 2) (u + ε / 2))) :=
      ((isCompact_Icc.image_of_continuousOn (hFc.comp Complex.continuous_ofReal.continuousOn
        fun x _ => ofReal_mem_Hbar x)).image OnePoint.continuous_coe).isClosed
    have hKp : pole ∉ pt '' ((fun x : ℝ => localCoord P.chart (x : ℂ)) ''
        Icc (u - ε / 2) (u + ε / 2)) := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      ((hgn.2.2.2 htop).eventually (hKc.isOpen_compl.mem_nhds hKp))
    refine not_flat_on_interval hgn hW hW0 (injOn_of_G8 hG8) hPd hFc hPinj hPm
      (show u - ε / 2 < u + ε / 2 by linarith) (M := M) (by rw [htop]; exact le_top) fun x hx => ?_
    obtain ⟨⟨t, ht⟩, him⟩ := hread x (Ioo_subset_Icc_self hx)
    refine ⟨⟨t, ⟨bot_le, ?_⟩, ht⟩, him⟩
    by_contra hlt
    push_neg at hlt
    exact hM t hlt.le ⟨a.η t, ⟨x, Ioo_subset_Icc_self hx, ht.symm⟩, rfl⟩
  have hlev0 : ∀ u ∈ s.ray, LevelAt s (p.wall s) (c.chart ∘ P.chart) u 0 := fun u hu =>
    Or.inr ⟨by filter_upwards [(isOpen_ray s).mem_nhds hu] with u' h1; exact hnoreal u' h1, rfl⟩
  have hpull : ∀ u ∈ s.opp.ray, ∀ v : ℝ, LevelAt s (p.wall s) c.chart (P.atReal u) v →
      LevelAt s (p.wall s) (c.chart ∘ P.chart) u v := fun u hu v h1 =>
    levelAt_pull (φ := P.atReal) (f := c.chart) (g := c.chart ∘ P.chart) (isOpen_ray s.opp) hmono hcont
      (fun x hx => congrArg c.chart (hPopp x hx).1) hu h1
  have hgopp : ∀ u ∈ s.opp.ray, (c.chart ∘ P.chart) (realPt u) = c.chart (realPt (P.atReal u)) :=
    fun u hu => congrArg c.chart (hPopp u hu).1
  obtain ⟨S, hS, -, hSt, hSf, -⟩ := hg.opp_levels hp hwo
  have hSfin : (s.opp.ray ∩ P.atReal ⁻¹' S).Finite :=
    Set.Finite.of_injOn (f := P.atReal) (fun x hx => hx.2) (hmono.injOn.mono inter_subset_left) hS
  obtain ⟨αm, hαm, hαlim, hαf⟩ := hg.fieldLift
  have hlift : Lift H (localCoord (c.chart ∘ P.chart))
      (fun z => αm (localCoord P.chart z) + P.arg z) := by
    have hcL := lift_comp_H hg.holo hαm hPd hPm hcal.1
    refine ⟨hcL.1, fun z hz => ?_⟩
    rw [hloc.deriv QuantumZipper.isOpen_H hz]
    exact hcL.2 z hz
  refine terminalAt_of_chart hk.1 hp hend hreq hUs hUh hUopp (hg.live.continuous.comp hPc hPcl)
    (hg.live.closed.comp hPcl) ((hg.holo.comp hPd hPm).congr hloc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlift
    ?_ ?_ (Sg := (s.opp.ray ∩ P.atReal ⁻¹' S) ∪ {0}) (hSfin.union (Set.finite_singleton 0))
    (Or.inr rfl) ?_ ⟨1, one_pos, fun u hu _ => hlev0 u hu⟩ ?_ ⟨0, fun u hu _ => hlev0 u hu⟩ ?_
  · intro z hz
    rw [hloc hz]
    exact hg.mapsH (hPm hz)
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [hloc hz₁, hloc hz₂] at heq
    exact hPinj hz₁ hz₂ (hg.injH (hPm hz₁) (hPm hz₂) heq)
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hzH := hPhalf hz
    rw [hUtr] at hmem
    rcases hmem with h1 | ⟨w, hw, hweq⟩
    · exact hg.live.free _ hzH h1
    · have h1 : w = P.chart z := N42_1LiveChart.injOn_free_root hg.live hg.profile
        ⟨hasub hw, (em (w = realPt 0)).imp id (hfr' w hw)⟩
        ⟨subset_closure hzH, Or.inr (hg.live.free _ hzH)⟩ hweq
      obtain ⟨u, hu, hue⟩ := hPdom z hz
      exact (N9_8.dom_subset hP hu).2 (show pt u ∈ a.path.trace by rw [hue, ← h1]; exact hw)
  · intro z hz
    rcases N1_1.mem_cl_cases hz.1 with rfl | ⟨w, hw, rfl⟩
    · refine Or.inl ?_
      rw [Function.comp_apply, hP1', hg.live.infinity]
      exact ⟨N1_1.pole_mem_closure_half, N15_6P.pole_not_half⟩
    · have him : w.im = 0 := le_antisymm (le_of_not_gt fun hH => hz.2 ⟨w, hH, rfl⟩) hw
      have hwR : pt w = realPt w.re := congrArg pt (Complex.ext (by simp) (by simp [him]))
      rw [hwR, Function.comp_apply]
      by_cases h0 : w.re = 0
      · rw [h0, show realPt 0 = pt 0 from rfl, hP0']
        exact Or.inr (hpast hg.profile.2.1)
      · obtain ⟨t, ht⟩ := N42_1HeightInvariant.exists_side_ray h0
        by_cases hts : t = s
        · exact Or.inr (by rw [hUtr]; exact Or.inr ⟨_, hPray _ (hts ▸ ht), rfl⟩)
        · rw [(hPopp _ (eq_opp_of_ne hts ▸ ht)).1]
          exact (hg.bdryToBdry _ ⟨N9_8.realPt_mem_closure_half _, N15_6P.realPt_not_half _⟩).imp id
            fun h1 => hpast h1
  · rw [Function.comp_apply, hP1', hg.live.infinity]
  · intro z hz
    rw [Function.comp_apply]
    rcases N1_1.mem_cl_cases (hPcl (N1_1.pt_mem_cl hz)) with h1 | ⟨w, hw, h1⟩
    · exact (hPfin z hz h1).elim
    · rw [h1]
      exact N42_1LiveChart.finite_image hg.live hg.profile hw
  · obtain ⟨y, hy, hyf⟩ := hg.exists_free_opp
    obtain ⟨y₁, hy₁, hcy, -⟩ := hg.profile.2.2.1 s.opp y hy hyf
    have h1 : realPt y ∈ P.base := by rw [hPb]; exact ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := h1
    rw [hPs] at hx
    exact ⟨x, hx, y₁, hy₁, by rw [Function.comp_apply, hxe]; exact hcy⟩
  · intro x hx h0
    refine hfr' _ (hPray x hx) (fun h1 => ?_) (by
      rw [show c.chart (P.chart (realPt x)) = pt 0 from h0]; exact hg.zero_mem_past)
    have h2 : realPt x = realPt 0 := hPi (N9_8.realPt_mem_closure_half x)
      (N9_8.realPt_mem_closure_half 0) (h1.trans hP0'.symm)
    have h3 : 0 < s.sign * x := hx
    rw [N61_1.realPt_injective h2, mul_zero] at h3
    exact lt_irrefl _ h3
  · intro u hu hfu
    obtain ⟨hpu, hyr⟩ := hPopp u hu
    have hyf : c.chart (realPt (P.atReal u)) ∉ c.past.trace := fun hm =>
      hfu (by rw [hgopp u hu]; exact hpast hm)
    have h1 : Tendsto (localCoord P.chart) (𝓝[H] (u : ℂ)) (𝓝[H] ((P.atReal u : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun z hz => hPm hz)
      have h2 : Tendsto (localCoord P.chart) (𝓝[Hbar] (u : ℂ))
          (𝓝 (localCoord P.chart (u : ℂ))) := hFc (u : ℂ) (ofReal_mem_Hbar u)
      have h3 : localCoord P.chart (u : ℂ) = ((P.atReal u : ℝ) : ℂ) := by
        show value (P.chart (realPt u)) = _
        rw [hpu]; rfl
      rw [h3] at h2
      exact h2.mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
    have h4 := ((hαlim _ hyr hyf).comp h1).add (hcal.2 u (by rw [hPs]; exact hu))
    rw [add_zero] at h4
    exact h4
  · rw [hαf]
    unfold Pocket.inPocket coordField
    rw [N4_6FieldCompose.pullAdd_comp hg.holo hg.injH hg.mapsH (hαm.1.const_mul _) hPd hPinj hPm
      (hParg.const_mul _)]
    exact N4_6FieldRead.pullAdd_congr_on _ hloc.symm fun z _ => by ring
  · rintro u hu (hus | ⟨huo, htr⟩)
    · refine ⟨0, le_rfl, hlev0 u hus, ?_⟩
      have hnot : u ∉ P.side.ray := by
        rw [hPs]
        intro h1
        have h2 : 0 < s.opp.sign * u := h1
        have h3 : 0 < s.sign * u := hus
        rw [N6_6.opp_sign] at h2
        linarith
      rw [Pocket.pocketHeights, if_neg hnot, hPs, add_zero]
      exact flank_height_shift_eq k hk.1 s
    · have hyS : P.atReal u ∉ S := fun hm => hu (Or.inl ⟨huo, hm⟩)
      rw [hgopp u huo] at htr
      obtain ⟨v, hv, hl, hh⟩ := hSt _ (hPopp u huo).2 hyS (hback _ (hPopp u huo).2 htr)
      refine ⟨v, hv, hpull u huo v hl, ?_⟩
      rw [Pocket.pocketHeights, if_pos (by rw [hPs]; exact huo)]
      exact hh
  · intro x₀ hx₀ h0
    rw [hgopp x₀ hx₀] at h0
    obtain ⟨δy, hδy, hn⟩ := hg.near_root (hPopp x₀ hx₀).2 h0
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ((hcont.continuousAt
      ((isOpen_ray s.opp).mem_nhds hx₀)).eventually (Metric.ball_mem_nhds (P.atReal x₀) hδy))
    refine ⟨δ, hδ, fun x hx hlt hgt => hpull x hx 0 (hn _ (hPopp x hx).2 ?_ ?_)⟩
    · exact abs_lt_of_strictMonoOn hmono (fun y hy => (hPopp y hy).2) hx hx₀ hlt
    · have hdx : dist x x₀ < δ := by
        have h1 : |x - x₀| = |s.opp.sign * x - s.opp.sign * x₀| := by
          rw [← mul_sub, abs_mul, N14_1.abs_sign, one_mul]
        rw [Real.dist_eq, h1, ← abs_eq_sign_mul (le_of_lt hx), ← abs_eq_sign_mul (le_of_lt hx₀),
          abs_lt]
        constructor <;> linarith
      have h2 : dist (P.atReal x) (P.atReal x₀) < δy := hb hdx
      rw [Real.dist_eq, abs_sub_comm] at h2
      linarith [abs_sub_abs_le_abs_sub (P.atReal x₀) (P.atReal x)]
  · intro u hu huS hfu
    have hyS : P.atReal u ∉ S := fun hm => huS (Or.inl ⟨hu, hm⟩)
    rw [hgopp u hu] at hfu ⊢
    obtain ⟨z, hz, hzm, hcz, hh⟩ := hSf _ (hPopp u hu).2 hyS fun hm => hfu (hpast hm)
    exact ⟨z, hz, hzm, hcz, by rw [Pocket.pocketHeights, if_pos (by rw [hPs]; exact hu)]; exact hh⟩

/-! ### 8. The terminal geometry of the ambient cursor -/

/-- **The geometric invariant along the ambient exploration**: almost surely every unfinished
cursor satisfies `AmbGeom`. -/
theorem ambCursor_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    ∀ᵐ h ∂(p.actual k).field k, ∀ n : ℕ, (ambCursor p k s h n).done = false →
      AmbGeom p k s h (ambCursor p k s h n) := by
  filter_upwards [ambCursor_terminates hk hp hend hreq hopp hsamp] with h hh
  obtain ⟨hinv, -, -⟩ := hh
  have hsucc : ∀ n : ℕ, ambCursor p k s h (n + 1) = (ambCursor p k s h n).step k s := fun n =>
    Function.iterate_succ_apply' _ n _
  have hstep_ready : ∀ n : ℕ, (ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
      ambCursor p k s h (n + 1) = (ambCursor p k s h n).activeStep k := fun n hd hr => by
    rw [hsucc n, Cursor.step, if_neg (by rw [hd]; exact Bool.false_ne_true), if_pos hr]
  have hstep_conn : ∀ n : ℕ, (ambCursor p k s h n).done = false → ¬ (ambCursor p k s h n).w.ready →
      ambCursor p k s h (n + 1) = (ambCursor p k s h n).connect k s := fun n hd hr => by
    rw [hsucc n, Cursor.step, if_neg (by rw [hd]; exact Bool.false_ne_true), if_neg hr]
  have hstay : ∀ n : ℕ, (ambCursor p k s h n).done = true →
      ambCursor p k s h (n + 1) = ambCursor p k s h n := fun n hd => by
    rw [hsucc n, Cursor.step, if_pos hd]
  intro n
  induction n with
  | zero => intro _; exact ambGeom_zero hp h
  | succ n ih =>
    intro hdf1
    have hdf0 : (ambCursor p k s h n).done = false := by
      cases hd : (ambCursor p k s h n).done with
      | false => rfl
      | true =>
        rw [hstay n hd] at hdf1
        exact hd.symm.trans hdf1
    have hg := ih hdf0
    have hwo := (hinv n).2.2.2.2.1
    have hopp_n := (hinv n).2.2.2.2.2.1
    by_cases hrdy : (ambCursor p k s h n).w.ready
    · obtain ⟨hge, hG8, hpos, hdisj, hfin⟩ :=
        (hinv n).2.2.2.2.2.2.2.2.2.2.2 hdf0 hrdy
      have hst := hstep_ready n hdf0 hrdy
      have hlife : (sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h)).life ≠ ⊤ := by
        intro htop
        rw [hst] at hdf1
        unfold Cursor.activeStep at hdf1
        rw [if_pos htop] at hdf1
        exact Bool.noConfusion (show true = false from hdf1)
      obtain ⟨hnr, hL, hR⟩ := hfin hlife
      have hord : ((sampleStage (k, (ambCursor p k s h n).w, (ambCursor p k s h n).h)).reword
          (ambCursor p k s h n).w (sampleStage (k, (ambCursor p k s h n).w,
            (ambCursor p k s h n).h)).life.toNNReal).ordered := by
        have h1 := (hinv (n + 1)).2.2.2.2.1
        rw [hst] at h1
        unfold Cursor.activeStep at h1
        rw [if_neg hlife] at h1
        exact h1
      rw [hst]
      exact ambGeom_active_step hk hg hwo hrdy hge (injOn_of_G8 hG8) hpos hdisj hlife hord hnr hL hR
    · have hst := hstep_conn n hdf0 hrdy
      have hne : ((ambCursor p k s h n).w.sites s ∩ s.ray).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        rw [hst] at hdf1
        unfold Cursor.connect at hdf1
        simp only [if_pos hemp] at hdf1
        exact Bool.noConfusion (show true = false from hdf1)
      rw [hst]
      exact ambGeom_connect_step hk hp hend hreq hg hwo hrdy hopp_n hne

/-- **Complete ambient terminal geometry & conformal factorization** (`ambCursor_terminal_geom`):
for `(p.actual k).field k`-a.e. `h`, there is a unique completing step `m < ambTermBound p s`
of `ambCursor p k s h` at which:
- `U := ambArc p k s h = ambArcCode p k s h` is simple, `halfChord`, avoids `s.opp.ray`,
- `q_U := incident U s.opp.sign` satisfies `q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay`,
- `u_rem := physRemaining s (p.wall s) U` satisfies `physDescribes s (p.wall s) U u_rem`,
  `∀ x ≥ 0, u_rem.val x ≤ 0`, `u_rem.endsOK`, `(p.afterUp s q_U u_rem).valid`, `(p.afterUp s q_U u_rem).endsOK`,
- `q_U.chart` factors as `(c m).chart ∘ translate (s.opp.sign * b) ∘ dilation a` (on `connect` completion)
  or `(c m).chart ∘ p_m.chart ∘ translate (s.opp.sign * b) ∘ dilation a` (on `activeStep` `a_m.life = ⊤`),
- `q_U.inPocket k h` equals the affine pullback + `+s.sign * (2 * lp k)` shift of `(c m).h` (or `p_m.inPocket k (c m).h`),
- and `((p.afterUp s q_U u_rem).actual k).heights k` agrees off a finite set `S` with the pulled-back + shifted
  boundary data of `(c m).w` (or `p_m.pocketHeights (c m).w k`)! -/
theorem ambCursor_terminal_geom {k : ℝ} {p : Profile} {s : Side}
    (hk : ordinary k) (hp : p.valid) (hend : p.endsOK) (hreq : p.required s)
    (hopp : ∀ r : ℝ, 0 ≤ r → avoid k < (ambientWord p k s).cum s.opp r)
    (hsamp : Sampler sampleStage) :
    ∀ᵐ h ∂(p.actual k).field k,
      ∃ m < ambTermBound p s,
        (ambCodeN p k s m h).1.2.2.1 = false ∧
        (ambCodeN p k s (m + 1) h).1.2.2.1 = true ∧
        (ambCursor p k s h m).done = false ∧
        (ambCursor p k s h (m + 1)).done = true ∧
        (ambCodeN p k s m h).1.2.1 = (ambCursor p k s h m).w ∧
        (ambCodeN p k s m h).2 = (ambCursor p k s h m).h ∧
        ambArc p k s h = ambArcCode p k s h ∧
        ambArc p k s h = (ambCursor p k s h (m + 1)).past ∧
        let U := ambArcCode p k s h
        let q_U := incident U s.opp.sign
        let u_rem := physRemaining s (p.wall s) U
        U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray ∧
        q_U.ofChord U ∧ q_U.side = s.opp ∧ q_U.base = s.opp.physicalRay ∧
        physDescribes s (p.wall s) U u_rem ∧
        (∀ x : ℝ, 0 ≤ x → u_rem.val x ≤ 0) ∧ u_rem.endsOK ∧
        (p.afterUp s q_U u_rem).valid ∧ (p.afterUp s q_U u_rem).endsOK ∧
        (¬ (ambCursor p k s h m).w.ready →
          ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
            EqOn q_U.chart ((ambCursor p k s h m).chart ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) ∧
            q_U.inPocket k h =
              shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (s.opp.sign * b : ℝ)) (fun _ => 0)
                (ambCursor p k s h m).h) (s.sign * (2 * lp k)) ∧
            ∃ S : Set ℝ, S.Finite ∧ ((p.afterUp s q_U u_rem).actual k).marks ⊆ S ∧
              ∀ x ∉ S, ((p.afterUp s q_U u_rem).actual k).heights k x =
                (ambCursor p k s h m).w.heights k (a * x + s.opp.sign * b) + s.sign * (2 * lp k)) ∧
        ((ambCursor p k s h m).w.ready →
          let a_m := sampleStage (k, (ambCursor p k s h m).w, (ambCursor p k s h m).h)
          let p_m := incident a_m.path s.opp.sign
          a_m.life = ⊤ ∧ p_m.ofChord a_m.path ∧ p_m.side = s.opp ∧
          ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
            EqOn q_U.chart ((ambCursor p k s h m).chart ∘ p_m.chart ∘ translate (s.opp.sign * b) ∘ dilation a) (closure half) ∧
            q_U.inPocket k h =
              shift (pullAdd hWin (fun z : ℂ => (a : ℂ) * z + (s.opp.sign * b : ℝ)) (fun _ => 0)
                (p_m.inPocket k (ambCursor p k s h m).h)) (s.sign * (2 * lp k)) ∧
            ∃ S : Set ℝ, S.Finite ∧ ((p.afterUp s q_U u_rem).actual k).marks ⊆ S ∧
              ∀ x ∉ S, ((p.afterUp s q_U u_rem).actual k).heights k x =
                p_m.pocketHeights (ambCursor p k s h m).w k (a * x + s.opp.sign * b) + s.sign * (2 * lp k)) := by
  filter_upwards [ambCursor_terminates hk hp hend hreq hopp hsamp,
    ambCursor_geom hk hp hend hreq hopp hsamp] with h hh hgeom
  obtain ⟨hinv, hdone_T, harc_eq⟩ := hh
  have hsucc : ∀ n : ℕ, ambCursor p k s h (n + 1) = (ambCursor p k s h n).step k s := fun n =>
    Function.iterate_succ_apply' _ n _
  have hstep_ready : ∀ n : ℕ, (ambCursor p k s h n).done = false → (ambCursor p k s h n).w.ready →
      ambCursor p k s h (n + 1) = (ambCursor p k s h n).activeStep k := fun n hd hr => by
    rw [hsucc n, Cursor.step, if_neg (by rw [hd]; exact Bool.false_ne_true), if_pos hr]
  have hstep_conn : ∀ n : ℕ, (ambCursor p k s h n).done = false → ¬ (ambCursor p k s h n).w.ready →
      ambCursor p k s h (n + 1) = (ambCursor p k s h n).connect k s := fun n hd hr => by
    rw [hsucc n, Cursor.step, if_neg (by rw [hd]; exact Bool.false_ne_true), if_neg hr]
  have hstay : ∀ n : ℕ, (ambCursor p k s h n).done = true →
      ambCursor p k s h (n + 1) = ambCursor p k s h n := fun n hd => by
    rw [hsucc n, Cursor.step, if_pos hd]
  -- the unique completing step
  obtain ⟨m, hm_lt, hm_false, hm_true⟩ : ∃ m < ambTermBound p s,
      (ambCursor p k s h m).done = false ∧ (ambCursor p k s h (m + 1)).done = true := by
    have hex : ∃ n, (ambCursor p k s h n).done = true := ⟨_, hdone_T⟩
    have h1 := Nat.find_spec hex
    have h2 : Nat.find hex ≤ ambTermBound p s := Nat.find_min' hex hdone_T
    rcases hn : Nat.find hex with _ | m
    · rw [hn] at h1
      exact Bool.noConfusion (show false = true from h1)
    · rw [hn] at h1 h2
      refine ⟨m, h2, ?_, h1⟩
      have h3 := Nat.find_min hex (m := m) (by rw [hn]; exact Nat.lt_succ_self m)
      exact Bool.eq_false_of_not_eq_true h3
  have hconst : ∀ d : ℕ, ambCursor p k s h (m + 1 + d) = ambCursor p k s h (m + 1) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => exact (hstay (m + 1 + d) (by rw [ih]; exact hm_true)).trans ih
  have harc_m1 : ambArc p k s h = (ambCursor p k s h (m + 1)).past := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ ambTermBound p s from hm_lt)
    unfold ambArc
    rw [hd, hconst d]
  have hU_eq : ambArcCode p k s h = (ambCursor p k s h (m + 1)).past := harc_eq.symm.trans harc_m1
  have hg := hgeom m hm_false
  have hwo := (hinv m).2.2.2.2.1
  have hopp_m := (hinv m).2.2.2.2.2.1
  refine ⟨m, hm_lt, (hinv m).1.trans hm_false, (hinv (m + 1)).1.trans hm_true, hm_false, hm_true,
    (hinv m).2.1, (hinv m).2.2.1, harc_eq, harc_m1, ?_⟩
  intro U q_U u_rem
  by_cases hrdy : (ambCursor p k s h m).w.ready
  · obtain ⟨hge, hG8, -, hdisj, -⟩ := (hinv m).2.2.2.2.2.2.2.2.2.2.2 hm_false hrdy
    have hst := hstep_ready m hm_false hrdy
    have htop : (sampleStage (k, (ambCursor p k s h m).w, (ambCursor p k s h m).h)).life = ⊤ := by
      by_contra hne
      rw [hst] at hm_true
      unfold Cursor.activeStep at hm_true
      rw [if_neg hne] at hm_true
      exact Bool.noConfusion (show false = true from hm_true)
    have hU : ambArcCode p k s h = (ambCursor p k s h m).past.join
        ((sampleStage (k, (ambCursor p k s h m).w, (ambCursor p k s h m).h)).path.map
          (ambCursor p k s h m).chart) := by
      rw [hU_eq, hst]
      unfold Cursor.activeStep
      rw [if_pos htop]
      rfl
    obtain ⟨hUs, hUh, hUopp, h1, h2, h3, h4, h5, a, b, ha, hb, hch, hfd, S, hS, hSm, hSh⟩ :=
      terminal_active hk hp hend hreq hg hwo (hg.sRayFresh hrdy) hge hG8 htop hdisj hU
    obtain ⟨-, hq, hqs, -, -, -, -, hqb, -⟩ := incident_side_of_free hUs hUh hUopp
    have hinf := N42_1InfiniteGeometry.infinite_geometry (N4_6Gen.generated_of_mem hge)
      (N2_8Transfer.simpleStage_of_mem hG8) htop
    obtain ⟨-, hpq, hps, -⟩ :=
      incident_side_of_free hinf.2.2.2.1 ⟨hinf.1, hinf.2.1, hinf.2.2.1⟩ hdisj
    exact ⟨hUs, hUh, hUopp, hq, hqs, hqb, h1, h2, h3, h4, h5, fun hnr => (hnr hrdy).elim,
      fun _ => ⟨htop, hpq, hps, a, b, ha, hb, hch, hfd, S, hS, hSm, hSh⟩⟩
  · have hst := hstep_conn m hm_false hrdy
    have hemp : (ambCursor p k s h m).w.sites s ∩ s.ray = ∅ := by
      by_contra hne
      rw [hst] at hm_true
      unfold Cursor.connect at hm_true
      simp only [if_neg hne] at hm_true
      exact Bool.noConfusion (show false = true from hm_true)
    have hU : ambArcCode p k s h = (ambCursor p k s h m).past.join
        ((alongRay s).map (ambCursor p k s h m).chart) := by
      rw [hU_eq, hst]
      unfold Cursor.connect
      simp only [if_pos hemp]
      rfl
    obtain ⟨hUs, hUh, hUopp, h1, h2, h3, h4, h5, a, b, ha, hb, hch, hfd, S, hS, hSm, hSh⟩ :=
      terminal_connect hk hp hend hreq hg hwo hrdy (hopp_m 0 le_rfl) hemp hU
    obtain ⟨-, hq, hqs, -, -, -, -, hqb, -⟩ := incident_side_of_free hUs hUh hUopp
    exact ⟨hUs, hUh, hUopp, hq, hqs, hqb, h1, h2, h3, h4, h5,
      fun _ => ⟨a, b, ha, hb, hch, hfd, S, hS, hSm, hSh⟩, fun hr => (hrdy hr).elim⟩

end IGBlueprint.Lib.N7_4
