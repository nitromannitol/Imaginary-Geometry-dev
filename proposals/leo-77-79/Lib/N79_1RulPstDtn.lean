import IGBlueprint.Lib.N79_1RulPstDtnSep
import IGBlueprint.Lib.N79_1RulPstValPts
import IGBlueprint.Lib.N79_1RulPstStp
import IGBlueprint.Lib.N79_1RulWtrTop

/-!
# `DiskTurn` (step 1b of 79.1)

`stage_of`: the data of the moving line and the data of the walls for the same two lines. `turn_of_clean`: the statement for one field.
`diskTurn`: the secants of the moving line in a disk have the argument of the chart plus the argument of the secants of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulDtn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1RulWal (Set2 mem_cl)
open IGBlueprint.Lib.N79_1Rul (Fits complete IsLast onHeld held InAll)
open IGBlueprint.Lib.N79_1Rul.Law (line)
open IGBlueprint.Lib.N79_1RulPst (Reach mover ball Live stopAt)
open IGBlueprint.Lib.N79_1RulMov (Walk onward)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N79_1RulPstVal (PathSec Placed DiskTurn stopPlace)

variable {I : AnnularCut} {A L : Curve} {second : Bool} {D : Chamber}
variable {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' h₀ Y Y' : ℝ}

/-- The two sets of data of a held line can be taken for the same lines. -/
theorem stage_of (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y')
    (h : ∃ f g e e' s₀ s₀' H Y Y' ρ σ, N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) :
    ∃ ρ σ, N79_1RulPas.Stage I A second l l' e e' s₀ s₀' h₀ Y Y' ρ σ := by
  obtain ⟨f, g, _, _, _, _, H, _, _, _, _, S⟩ := h
  obtain ⟨ρ, σ, T, c1, c2⟩ := N79_1RulPas.two_of_duo X.P.X
  refine ⟨ρ, σ, X.P, ?_, X.gap, (S.start.trans S.begin_.symm).trans X.start, fun s h1 h2 => ?_, fun s h1 h2 => ?_, S.simple, X.start, T, c1, c2⟩
  · rw [← X.gap]; rfl
  · have := X.joint s h1 (Icc_subset_uIcc (Ioc_subset_Icc_self h2))
    rw [this] at h2; exact lt_irrefl _ h2.1
  · have := X.joint' s h1 (Icc_subset_uIcc' (Ico_subset_Icc_self h2))
    rw [this] at h2; exact lt_irrefl _ h2.2

/-- **The turn for one field.** -/
theorem turn_of_clean {p : PairParameters} {h : Fld I.window} (hI : I.marked) (hc : N79_1RulWtr.Clean p I second A h)
    (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') {n i : ℕ} (hn : 1 / ((n : ℝ) + 1) < I.modulus) (hR : Reach p I second n h L)
    (hD : D ∈ I.disks A second) (hC : L.through (ball i) ∈ Live I D n i) {T : ℂ → ℂ → ℝ} {α : ℂ → ℝ} (hfit : Fits I A second D T α)
    (hw : N79_1Rul.Walls I A second D α) {Z : HalfPath} {t : ℝ≥0} (hZ : Z.valid) (hZi : Function.Injective Z.η) {S : ℝ≥0 → ℝ≥0 → ℝ}
    (hS : PathSec Z t S) {σ : ℝ≥0 → ℝ} (hσ : Placed L D Z t (L.firstTime (ball i)) σ) {s u : ℝ≥0} (hs : s ∈ Ioo 0 t) (hu : u ∈ Ioo 0 t)
    (hsu : s < u) : logSecants univ (ext L) (σ s) (σ u) = T (Z.η s) (Z.η u) + S s u := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  -- the line enters the disk
  have hr := N79_1RulPst.first_mem L (ball i)
  have hC1 := hC.1
  rw [N79_1RulPst.through_trace] at hC1
  have hen : D.enter ∈ L.trace := by obtain ⟨r, hr', h1⟩ := hC1; exact ⟨r, ⟨hr'.1, hr'.2.trans hr.2⟩, h1⟩
  have hne : L.finish ≠ D.enter := fun h1 => by
    obtain ⟨r, hr', h2⟩ := hC1
    have h3 : r = 1 := hR.1.1 ⟨hr'.1, hr'.2.trans hr.2⟩ ⟨zero_le_one, le_rfl⟩ (h2.trans h1.symm)
    have h4 : L.firstTime (ball i) = 1 := le_antisymm hr.2 (h3 ▸ hr'.2)
    refine hC.2.1 ?_
    rw [N79_1RulPst.through_finish, h4]; exact h1
  obtain ⟨m1, m2⟩ := N17_2Step.firstTime_spec hen
  set σ₀ := L.firstTime {D.enter} with hσ₀
  have hW := (hc.2.1 L hR.1).1
  obtain ⟨M, r, hr0, w1, -, w3, w4⟩ := N79_1RulWtr.high_of_comes (D := D) hc hn ⟨hR.1, hR.2.1, hR.2.2, hen, hne⟩ _
    (stage_of X hc.2.2).choose_spec.choose_spec.two.ρM
  have St := (stage_of X hc.2.2).choose_spec.choose_spec
  obtain ⟨a1, a2, a3, a4, a5⟩ := St.path hW
  -- the line in the plane
  obtain ⟨w, hw1, hw2⟩ := hR.2.1
  have P : Arm L h₀ (I.modulus - 1 / ((n : ℝ) + 1)) w.im := by
    refine ⟨hR.1.1, hW.2.1.trans St.start, ?_, ?_, fun x hx => ⟨(a5 x hx).2, ?_⟩, fun x hx h1 => ?_, sub_pos.2 hn⟩
    · rw [hw1, ← hw2]; exact congrArg pt (Complex.re_add_im w).symm
    · rintro ⟨x, hx, h1⟩
      rw [a1 x hx] at h1; exact OnePoint.coe_ne_infty _ h1
    · rcases hx.2.lt_or_eq with h1 | rfl
      · exact (hR.2.2 x ⟨hx.1, h1⟩).le
      · rw [show L.run 1 = pt w from hw1]; exact hw2.le
    · by_contra h2
      exact (hR.2.2 x ⟨hx.1, lt_of_le_of_ne hx.2 h2⟩).ne h1
  have e0 : D.enter = pt (ext L σ₀) := by rw [Arm.ext_mid m1, ← a1 _ m1, m2]
  have neg : ∀ x < 0, (ext L x).re < 0 := fun x hx => by rw [P.ext_left hx.le]; simpa using hx
  have left : ∀ x < σ₀, (ext L x).re < I.modulus := fun x hx => by
    rcases lt_or_ge x 0 with h1 | h1
    · exact (neg x h1).trans hM
    · have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨h1, hx.le.trans m1.2⟩
      rw [Arm.ext_mid hx1]; exact N79_1RulWtr.walk_left hW hx1 hM
  have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hr0.1.le, hr0.2⟩
  have run : ∀ x ∈ Icc (0:ℝ) 1, L.run x = M.run (r * x) := fun x hx => by rw [w4]; exact N48_3Fin.part_run M hr1 hx
  have maps : ∀ x ∈ Icc (0:ℝ) 1, r * x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨mul_nonneg hr1.1 hx.1, by nlinarith [hr1.1, hr1.2, hx.1, hx.2]⟩
  obtain ⟨Q, q0, q1⟩ := entry X hD P.proper e0 neg left (fun a b a0 h1 h2 x hx0 hx => by
    have W := N79_1RulWtr.walk_way St w1 w3 a0 ⟨b, h2.symm⟩
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx0, hx.le.trans m1.2⟩
    have hf : M.firstTime {pt (dev l s₀ h₀ a)} = r * σ₀ := by
      have h3 : pt (dev l s₀ h₀ a) ∈ M.trace := ⟨r * σ₀, maps _ m1, by rw [← run _ m1, m2, h1]⟩
      obtain ⟨k1, k2⟩ := N17_2Step.firstTime_spec h3
      exact w1.1 k1 (maps _ m1) (by rw [k2, ← run _ m1, m2, h1])
    have key := N79_1RulWtr.wall_before St.two W h2 (t := r * x) (maps x hx1).1 (by rw [hf]; exact mul_lt_mul_of_pos_left hx hr0.1)
    rw [Arm.ext_mid hx1, run x hx1]
    exact key) hfit hw
  -- the path
  have hZH : ∀ x, Z.η x ∈ closure H := fun x => mem_cl.2 (hZ.2.2.1 x)
  refine path_turn Q.cont hfit.1 P.proper hZ.1 hZi hZH hZ.2.1 q0 q1 (fun x hx => ?_) hσ.2 hS.1 hS.2.1 hS.2.2 hs hu hsu
  obtain ⟨h1, h2⟩ := hσ.1 x hx
  rw [Arm.ext_mid ⟨h1.1.le, h1.2.le.trans hr.2⟩, h2, Q.val _ (hZH x)]; rfl

/-- The data of the walls of a tame line. -/
theorem exists_set {y : ℝ} (hs : I.separated) (P : Arm A (if !second then I.force else I.driver) I.modulus y) (h : Tame I A second) :
    ∃ l l' φ φ' e e' s₀ s₀' h₀ Y Y', Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y' := by
  cases second
  · obtain ⟨φ, φ', s₀, s₀', X⟩ := N79_1RulWal.set_second hs P h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, X⟩
  · obtain ⟨φ, φ', X⟩ := N79_1RulWal.set_first hs P h
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, X⟩

/-- **`DiskTurn`.** -/
theorem diskTurn : DiskTurn := by
  intro p hp hL I hI hs hm second n i hn
  filter_upwards [N79_1RulWtr.clean_ae (N79_1RulStn.stayStep_of_near N79_1RulCal.calNear) (N79_1RulStn.copyMeetStep_of_near N79_1RulCal.calNear)
      (N79_1RulWtr.thinStep_of_near N79_1RulCal.calNear) hp hL hI hs hm,
    held_graph hI (hL I hI hs) (N79_1Rul.receiveStep I hI _),
    N79_1RulNul.copyStep_of_meet (N79_1RulStn.copyMeetStep_of_near N79_1RulCal.calNear) p hp hL I hI hs hm second,
    skipStep_of N79_1RulMrk.markStep N79_1RulMrk.skipSecondStep p hp hL I hI hs hm second] with h hc h4 h5 h6
  intro A L C hR D hD hC T a hfit hw X t hX hXi _ S hS σ hσ s hs' u hu hsu
  have hdisk : D ∈ I.disks A second := hD.elim (fun h => h.1) fun h => h.1
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, Y⟩ := exists_set hs (arm_of hI.2.2.2.1 a1 a2 a3 a4 a5) ⟨h5, h6⟩
  exact turn_of_clean hI hc Y hn hR hdisk hC hfit hw hX hXi hS hσ hs' hu hsu

end IGBlueprint.Lib.N79_1RulDtn

#print axioms IGBlueprint.Lib.N79_1RulDtn.diskTurn
