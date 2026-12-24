import IGBlueprint.Lib.N78_MyhPos
import IGBlueprint.Lib.N78_MyhTrn
import IGBlueprint.Lib.N79_1RulPstDtn

/-!
# Node 78.1, `MoveSideStep`: the secants of the moving path in a chamber

`path_turn_on`: `N79_1RulDtn.path_turn` for a path which is simple before a time. `move_turn`: in a chamber the secants of the moving path are the turn of the chart plus
the secants of the path in the chart, with no further whole turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulDtn IGBlueprint.Lib.N79_1RulWal
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1RulOrd (turn_inj)
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb dev)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (Fits)

variable {f : ℂ → ℂ} {P : ℝ → ℂ} {T : ℂ → ℂ → ℝ} {σ₀ : ℝ}

/-- `path_turn` for a path which is simple before the time `t`. -/
theorem path_turn_on (hf : ContinuousOn f (closure H)) (hT : PairLift (closure H) f T)
    (hP : ProperLine P) {X : ℝ≥0 → ℂ} {t : ℝ≥0} (hPth : Pth X t)
    (ha : P σ₀ = f 0) (h0 : ∀ z ∈ closure H, z ≠ 0 → ∀ u, σ₀ < u → P u = f z → logSecants univ P σ₀ u = T 0 z + z.arg)
    {σ : ℝ≥0 → ℝ} (hσ : ∀ s ∈ Ioo 0 t, P (σ s) = f (X s)) (hσm : StrictMonoOn σ (Ioo 0 t)) {S : ℝ≥0 → ℝ≥0 → ℝ}
    (hPS : PSec X t S) {s u : ℝ≥0} (hs : s ∈ Ioo 0 t) (hu : u ∈ Ioo 0 t) (hsu : s < u) :
    logSecants univ P (σ s) (σ u) = T (X s) (X u) + S s u := by
  obtain ⟨hS, hSa, hS0⟩ := hPS
  have hX := hPth.cont
  have hX0 := hPth.zero
  have hXH : ∀ s, X s ∈ closure H := fun s => N79_1RulWal.mem_cl.2 (hPth.im s)
  have ht : 0 < t := hs.1.trans hs.2
  -- the times on the line, also at the entrance
  let ρ : ℝ≥0 → ℝ := fun s => Function.invFun P (f (X s))
  have inv : ∀ r, Function.invFun P (P r) = r := Function.leftInverse_invFun hP.inj
  have ρ0 : ρ 0 = σ₀ := by show Function.invFun P (f (X 0)) = _; rw [hX0, ← ha, inv]
  have ρσ : ∀ s ∈ Ioo 0 t, ρ s = σ s := fun s hs => by show Function.invFun P (f (X s)) = _; rw [← hσ s hs, inv]
  have hran : ∀ s ∈ Ico 0 t, f (X s) ∈ range P := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hX0, ← ha]; exact ⟨_, rfl⟩
    · rw [← hσ s ⟨h, hs.2⟩]; exact ⟨_, rfl⟩
  have ρP : ∀ s ∈ Ico 0 t, P (ρ s) = f (X s) := fun s hs => Function.invFun_eq (hran s hs)
  have ρc : ContinuousOn ρ (Ico 0 t) := (N29_1.continuousOn_time hP).comp (hf.comp hX.continuousOn fun s _ => hXH s) hran
  have ρm : ∀ s u : ℝ≥0, s < u → u < t → ρ s < ρ u := fun s u h1 h2 => by
    rcases (show (0:ℝ≥0) ≤ s from bot_le).eq_or_lt with h | h
    · subst h
      obtain ⟨v, hv0, hvu⟩ := exists_between h1
      have h3 : ρ v < ρ u := by rw [ρσ v ⟨hv0, hvu.trans h2⟩, ρσ u ⟨h1, h2⟩]; exact hσm ⟨hv0, hvu.trans h2⟩ ⟨h1, h2⟩ hvu
      refine lt_of_le_of_lt ?_ h3
      have h4 : Tendsto ρ (𝓝[Ioo 0 v] 0) (𝓝 (ρ 0)) := (ρc 0 ⟨le_rfl, ht⟩).mono fun r hr => ⟨hr.1.le, hr.2.trans (hvu.trans h2)⟩
      have : (𝓝[Ioo 0 v] (0:ℝ≥0)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hv0.ne]; exact ⟨le_rfl, hv0.le⟩
      refine le_of_tendsto h4 (eventually_nhdsWithin_of_forall fun r hr => ?_)
      rw [ρσ r ⟨hr.1, hr.2.trans (hvu.trans h2)⟩, ρσ v ⟨hv0, hvu.trans h2⟩]
      exact (hσm ⟨hr.1, hr.2.trans (hvu.trans h2)⟩ ⟨hv0, hvu.trans h2⟩ hr.2).le
    · rw [ρσ s ⟨h, h1.trans h2⟩, ρσ u ⟨h.trans h1, h2⟩]; exact hσm ⟨h, h1.trans h2⟩ ⟨h.trans h1, h2⟩ h1
  set D : Set ℝ≥0 := Ico 0 u with hD
  have hDt : ∀ r ∈ D, r < t := fun r hr => hr.2.trans hu.2
  have hne : ∀ r ∈ D, X r ≠ X u := fun r hr e => hr.2.ne (hPth.inj (hDt r hr) hu.2 e)
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := D) (f := fun r => logSecants univ P (ρ r) (ρ u)) (g := fun r => T (X r) (X u) + S r u)
    (B := fun r => f (X u) - f (X r)) isPreconnected_Ico ⟨0, le_rfl, hu.1⟩
    (sec_cont hP (ρc.mono fun r hr => ⟨hr.1, hDt r hr⟩) continuousOn_const fun r hr => ρm r u hr.2 hu.2)
    ((hT.1.comp (f := fun r => (X r, X u)) (by fun_prop) fun r hr => ⟨hXH r, hXH u, hne r hr⟩).add
      (hS.comp (f := fun r => (r, u)) (by fun_prop) fun r hr => ⟨hr.2, hu.2⟩))
    (fun r hr => by rw [← ρP u ⟨hu.1.le, hu.2⟩, ← ρP r ⟨hr.1, hDt r hr⟩]; exact sec_arg hP (ρm r u hr.2 hu.2)) fun r hr => by
      have h1 := N29_1.argOf_product (hT.2 _ (hXH r) _ (hXH u) (hne r hr)).1 (hSa r u hr.2 hu.2)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 (hne r hr).symm)] at h1
  have e0 := hk 0 ⟨le_rfl, hu.1⟩
  have hu0 : X u ≠ 0 := fun h => hu.1.ne' (hPth.inj hu.2 ht (h.trans hX0.symm))
  rw [ρ0, hX0, hS0 u hu.1 hu.2, h0 (X u) (hXH u) hu0 (ρ u) (by rw [← ρ0]; exact ρm 0 u hu.1 hu.2) (ρP u ⟨hu.1.le, hu.2⟩)] at e0
  have hk0 : k = 0 := turn_inj (by push_cast; linarith)
  have e1 := hk s ⟨hs.1.le, hsu⟩
  simp only [ρσ s hs, ρσ u hu, hk0] at e1
  rw [e1]; simp

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {α β : ℝ}

/-- **The secants of the moving path in a chamber.** -/
theorem move_turn (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (St : Stay I B D α β)
    {τ : ℂ → ℝ} (hfit : Fits I A second D T τ) (hw : N79_1Rul.Walls I A second D τ) {η : ℝ≥0 → ℂ} {t : ℝ≥0} (hη : Pth η t) {S : ℝ≥0 → ℝ≥0 → ℝ}
    (hS : PSec η t S) {σ : ℝ≥0 → ℝ} (hσm : StrictMonoOn σ (Ioo 0 t)) (hσ : ∀ x ∈ Ioo 0 t, σ x ∈ Icc (0 : ℝ) 1 ∧ B.run (σ x) = D.chart (pt (η x)))
    {s u : ℝ≥0} (hs : s ∈ Ioo 0 t) (hu : u ∈ Ioo 0 t) (hsu : s < u) :
    logSecants univ (ext B) (σ s) (σ u) = T (η s) (η u) + S s u := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨l, l', φ, φ', e, e', s₀, s₀', h₀, Y, Y', X⟩ := N78_Mhg.exists_set hI o
  obtain ⟨-, -, -, f₁, g₁, e₁, e₁', s₁, s₁', H₁, Y₁, Y₁', ρ₁, σ₁, Q₁⟩ := N78_Mhd.exists_seat hI o
  obtain ⟨y, P⟩ := Q₁.arm
  obtain ⟨ρ, σ', Sg⟩ := stage_of X ⟨_, _, _, _, _, _, _, _, _, _, _, Q₁.stage⟩
  have a1 : α < 1 := St.lt.trans_le St.le
  have m1 : α ∈ Icc (0 : ℝ) 1 := ⟨St.pos, a1.le⟩
  obtain ⟨r, hr, har, hfar⟩ := far_time P Sg.two.ρM a1
  have hr1 : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
  have hW := Q₁.walk hr.1 hr.2
  have e0 : D.enter = pt (ext B α) := by rw [Arm.ext_mid m1, ← P.run_pt m1, St.run]
  have neg : ∀ x < 0, (ext B x).re < 0 := fun x hx => by rw [P.ext_left hx.le]; simpa using hx
  have left : ∀ x < α, (ext B x).re < I.modulus := fun x hx => P.re_lt (hx.trans a1)
  have run : ∀ x ∈ Icc (0:ℝ) r, B.run x = (B.part 0 r).run (x / r) ∧ x / r ∈ Icc (0 : ℝ) 1 := fun x hx => by
    have h1 : x / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hr.1.le, (div_le_one hr.1).2 hx.2⟩
    refine ⟨?_, h1⟩
    rw [N1_1.part_run B hr1 h1, mul_div_cancel₀ _ hr.1.ne']
  obtain ⟨Q, q0, q1⟩ := entry X hD P.proper e0 neg left (fun a b a0 h1 h2 x hx0 hx => by
    have W := N79_1RulWtr.walk_way Sg hW (by rw [show (B.part 0 r).run 1 = B.run r from N1_1J.part_finish B 0 r]; exact hfar) a0 ⟨b, h2.symm⟩
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx0, hx.le.trans m1.2⟩
    obtain ⟨c1, c2⟩ := run α ⟨St.pos, har.le⟩
    obtain ⟨c3, c4⟩ := run x ⟨hx0, (hx.trans har).le⟩
    have hf : (B.part 0 r).firstTime {pt (dev l s₀ h₀ a)} = α / r := by
      rw [← h1, ← St.run, c1]; exact N79_1RulMov.first_eq hW.1 c2
    have key := N79_1RulWtr.wall_before Sg.two W h2 (t := x / r) c4.1 (by rw [hf]; exact div_lt_div_of_pos_right hx hr.1)
    rw [Arm.ext_mid hx1, c3]
    exact key) hfit hw
  refine path_turn_on Q.cont hfit.1 P.proper hη q0 q1 (fun x hx => ?_) hσm hS hs hu hsu
  obtain ⟨h1, h2⟩ := hσ x hx
  rw [Arm.ext_mid h1, h2, Q.val _ (N79_1RulWal.mem_cl.2 (hη.im x))]; rfl

end IGBlueprint.Lib.N78_Myh
