import IGBlueprint.Lib.N68_4FinCut
import IGBlueprint.Lib.N68_4FinWiz

/-!
# Node 68.4: two cuts of one branch

`Two`: two cuts of the branch to `u`, at the times `T` and `T + t`, with their lifts; the driver moves by at most `κ` in between and `t ≤ κ²`. `ph` is the map between the two
discs. `Two.step`: no winding near the two ends of the first block gives the same for the second block, if `κ` is small. `Two.split`: a time before the second
block and a time in it have no winding, if `42 κ` is less than the distance of the mark and the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N49_2Fin (Aft)

/-- A bound which holds at a dense set of times. -/
theorem dense_clo {F : ℝ → ℂ} {x y M : ℝ} {a : ℂ} {G : Set ℝ} (hxy : x < y) (hF : ContinuousOn F (Icc x y)) (hG : Ioo x y ⊆ closure G)
    (h : ∀ t ∈ Ioo x y, t ∈ G → ‖F t - a‖ ≤ M) : ∀ t ∈ Icc x y, ‖F t - a‖ ≤ M := by
  have h1 : Ioo x y ⊆ closure (Ioo x y ∩ G) := fun t ht => _root_.mem_closure_iff.2 fun O hO hto => by
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := _root_.mem_closure_iff.1 (hG ht) (O ∩ Ioo x y) (hO.inter isOpen_Ioo) ⟨hto, ht⟩
    exact ⟨z, z1, z2, z3⟩
  intro t ht
  have h2 : t ∈ closure (Ioo x y ∩ G) := by
    rw [← closure_Ioo hxy.ne] at ht
    exact closure_minimal h1 isClosed_closure ht
  have h3 := ((hF t ht).mono (inter_subset_left.trans Ioo_subset_Icc_self)).mem_closure_image h2
  have h4 : closure (F '' (Ioo x y ∩ G)) ⊆ closedBall a M := closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact mem_closedBall_iff_norm.2 (h z hz.1 hz.2)) isClosed_closedBall
  exact mem_closedBall_iff_norm.1 (h4 h3)

/-- A single visit is a regular time. -/
theorem one_reg {A : Curve} (hA : A.trace ⊆ closure half) {t : ℝ} (ht : t ∈ one A) : Reg (crv A) t := by
  obtain ⟨h1, -, h3⟩ := one_mem ht
  exact ⟨h1, fun s hs e => h3 s hs (N5_3Fin.injOn_toRound (run_cl hA hs) (run_cl hA h1) e)⟩

/-- **Two cuts of one branch.** -/
structure Two (A : Curve) (u : ℂ) (r r' : Radial) (i : ℕ) (T t : ℝ≥0) (Q₁ Q₂ : ℝ → ℂ) (κ : ℝ) : Prop where
  hA : A.trace ⊆ closure half
  sA : unitInterval ⊆ closure (one A)
  C₁ : Cu (⟨u, r, i, T⟩ : OneCut)
  C₂ : Cu (⟨u, r, i, T + t⟩ : OneCut)
  aft : Aft i r r' T
  b₁ : A.singleBlock (⟨u, r, i, T⟩ : OneCut).U
  b₂ : A.singleBlock (⟨u, r, i, T + t⟩ : OneCut).U
  L₁ : Lif A ⟨u, r, i, T⟩ Q₁
  L₂ : Lif A ⟨u, r, i, T + t⟩ Q₂
  κ0 : 0 < κ
  κ1 : κ ≤ 1 / 100
  ht : (t : ℝ) ≤ κ ^ 2
  ho : ∀ s ∈ Icc (0 : ℝ) t, |r.W (T + s.toNNReal) - r.W T| ≤ κ

namespace Two

variable {A : Curve} {u : ℂ} {r r' : Radial} {i : ℕ} {T t : ℝ≥0} {Q₁ Q₂ : ℝ → ℂ} {κ : ℝ}

/-- The map between the two discs. -/
def ph (_ : Two A u r r' i T t Q₁ Q₂ κ) (z : ℂ) : ℂ := cis (r.V i T) * r'.inv t (cis (-(r.V i T)) * z)

variable (h : Two A u r r' i T t Q₁ Q₂ κ)
include h

theorem cW' : Continuous r'.W := by rw [h.aft.drv]; exact h.aft.crot.add continuous_const

theorem short : (∀ z ∈ closedBall (0 : ℂ) 1, ‖r'.inv t z - z‖ ≤ 20 * κ) ∧ ∀ z ∈ ball (0 : ℂ) 1, z ∉ r'.dom t → ‖z - cis (r'.W 0)‖ ≤ 42 * κ :=
  flow_short h.cW' h.aft.gen' h.κ0 h.κ1 h.ht fun s hs => by
    rw [h.aft.eq, h.aft.eq, add_zero, add_sub_add_right_eq_sub]; exact h.ho s hs

omit h in
theorem rot_ball {z : ℂ} (x : ℝ) : (z ∈ closedBall (0 : ℂ) 1 → cis x * z ∈ closedBall (0 : ℂ) 1) ∧ (z ∈ ball (0 : ℂ) 1 → cis x * z ∈ ball (0 : ℂ) 1) := by
  simp only [mem_closedBall_zero_iff, mem_ball_zero_iff, norm_mul, norm_cis, one_mul, imp_self, and_self]

theorem ph_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖h.ph z - z‖ ≤ 20 * κ := by
  have h1 := h.short.1 _ ((rot_ball (-(r.V i T))).1 hz)
  have h2 : h.ph z - z = cis (r.V i T) * (r'.inv t (cis (-(r.V i T)) * z) - cis (-(r.V i T)) * z) := by
    unfold ph; rw [mul_sub, ← mul_assoc (cis (r.V i T)) (cis (-(r.V i T))) z, N49_1Fin.cis_mul_neg, one_mul]
  rwa [h2, norm_mul, norm_cis, one_mul]

theorem ph_cl {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : h.ph z ∈ closedBall (0 : ℂ) 1 :=
  (rot_ball _).1 (inv_ball h.cW' (h.aft.gen' t) ((rot_ball _).1 hz))

theorem ph_op {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : h.ph z ∈ ball (0 : ℂ) 1 :=
  (rot_ball _).2 (N20_1.radialDomain_subset ((h.aft.gen' t).2.2.1.mapsTo ((rot_ball (-(r.V i T))).2 hz)))

theorem ph_cont : ContinuousOn h.ph (closedBall 0 1) := by
  have h1 := (h.aft.gen' t).1
  rw [closD'] at h1
  exact continuousOn_const.mul (h1.comp (by fun_prop) fun z hz => (rot_ball _).1 hz)

/-- The two inverse maps. -/
theorem gD_ph {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : gD u r T (h.ph z) = gD u r (T + t) z := by
  have h1 := h.aft.inv_aft (t := t) (z := cis (-(r.V i T)) * z) (by rw [closD']; exact (rot_ball _).1 hz)
  rw [← mul_assoc (cis (r.V i T)) (cis (-(r.V i T))) z, N49_1Fin.cis_mul_neg, one_mul] at h1
  unfold gD ph; rw [h1]

theorem img_sub {z : ℂ} (hz : z ∈ gD u r (T + t) '' ball 0 1) : z ∈ gD u r T '' ball 0 1 := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨h.ph w, h.ph_op hw, h.gD_ph (ball_subset_closedBall hw)⟩

theorem U_sub : (⟨u, r, i, T + t⟩ : OneCut).U ⊆ (⟨u, r, i, T⟩ : OneCut).U := fun p hp => by
  have hpc := subset_closure (h.C₂.U_half hp)
  exact (gD_img h.C₁.u h.C₁.cW h.C₁.gen hpc).1 (h.img_sub ((gD_img h.C₂.u h.C₂.cW h.C₂.gen hpc).2 hp))

theorem reg_sub : A.inRegion (⟨u, r, i, T + t⟩ : OneCut).U ⊆ A.inRegion (⟨u, r, i, T⟩ : OneCut).U := fun _ hx => ⟨hx.1, h.U_sub hx.2⟩

theorem hs : A.firstIn (⟨u, r, i, T⟩ : OneCut).U ≤ A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U := csInf_le_csInf ⟨0, fun _ hy => hy.1.1⟩ h.b₂.1 h.reg_sub
theorem hl : A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U ≤ A.lastIn (⟨u, r, i, T⟩ : OneCut).U := csSup_le_csSup ⟨1, fun _ hy => hy.1.2⟩ h.b₂.1 h.reg_sub

/-- Times in the domain. -/
theorem in₁ {x : ℝ} (hx : x ∈ A.inRegion (⟨u, r, i, T⟩ : OneCut).U) (hI : x ∈ Icc (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U)) :
    Q₁ x ∈ ball (0 : ℂ) 1 := by
  have h1 := (gD_img h.C₁.u h.C₁.cW h.C₁.gen (run_cl h.hA hx.1)).2 hx.2
  have h2 := h.L₁.blk.lift x hI
  refine h.L₁.blk.sep _ (mem_closedBall_zero_iff.2 (h.L₁.blk.Q1 x hI)) ?_
  rw [← h2]; exact h1
theorem in₂ {x : ℝ} (hx : x ∈ A.inRegion (⟨u, r, i, T + t⟩ : OneCut).U)
    (hI : x ∈ Icc (A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U)) : Q₂ x ∈ ball (0 : ℂ) 1 := by
  have h1 := (gD_img h.C₂.u h.C₂.cW h.C₂.gen (run_cl h.hA hx.1)).2 hx.2
  have h2 := h.L₂.blk.lift x hI
  refine h.L₂.blk.sep _ (mem_closedBall_zero_iff.2 (h.L₂.blk.Q1 x hI)) ?_
  rw [← h2]; exact h1

/-- **The lifts.** -/
theorem lift : ∀ x ∈ Icc (A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U), Q₁ x = h.ph (Q₂ x) := by
  have hsub := Icc_subset_Icc h.hs h.hl
  have k := dense_clo (F := fun x => Q₁ x - h.ph (Q₂ x)) (M := 0) (a := 0) (G := A.inRegion (⟨u, r, i, T + t⟩ : OneCut).U) h.L₂.lt
    ((h.L₁.blk.Qc.mono hsub).sub (h.ph_cont.comp h.L₂.blk.Qc fun x hx => mem_closedBall_zero_iff.2 (h.L₂.blk.Q1 x hx)))
    (fun x hx => by rw [h.b₂.2.1]; exact ⟨hx.1.le, hx.2.le⟩) fun x hx hG => by
      have hI : x ∈ Icc _ _ := ⟨hx.1.le, hx.2.le⟩
      have m1 := h.in₁ (h.reg_sub hG) (hsub hI)
      have m2 := h.in₂ hG hI
      have e1 := h.L₁.blk.lift x (hsub hI)
      have e2 := h.L₂.blk.lift x hI
      have e3 : gD u r T (Q₁ x) = gD u r T (h.ph (Q₂ x)) := by
        rw [h.gD_ph (ball_subset_closedBall m2)]; exact e1.symm.trans e2
      have := h.L₁.blk.inj m1 (h.ph_op m2) e3
      rw [← this]; simp
  intro x hx
  have h1 := k x hx
  rw [sub_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- A time which is in the first domain but not in the second one: the lift is near the driver. -/
theorem hull {x : ℝ} (hx : x ∈ A.inRegion (⟨u, r, i, T⟩ : OneCut).U) (hI : x ∈ Icc (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U))
    (hn : A.run x ∉ (⟨u, r, i, T + t⟩ : OneCut).U) : ‖Q₁ x - cis (r.W T)‖ ≤ 42 * κ := by
  have m1 := h.in₁ hx hI
  have h1 : cis (-(r.V i T)) * Q₁ x ∉ r'.dom t := fun hd => by
    obtain ⟨w, hw, e⟩ := (h.aft.gen' t).2.2.1.surjOn hd
    refine hn ((gD_img h.C₂.u h.C₂.cW h.C₂.gen (run_cl h.hA hx.1)).1 ⟨cis (r.V i T) * w, (rot_ball _).2 hw, ?_⟩)
    show gD u r (T + t) (cis (r.V i T) * w) = _
    rw [← h.gD_ph ((rot_ball _).1 (ball_subset_closedBall hw))]
    have e2 : h.ph (cis (r.V i T) * w) = Q₁ x := by
      unfold ph
      rw [← mul_assoc (cis (-(r.V i T))), mul_comm (cis (-(r.V i T))), N49_1Fin.cis_mul_neg, one_mul]
      have e' : r'.inv t w = cis (-(r.V i T)) * Q₁ x := e
      rw [e', ← mul_assoc, N49_1Fin.cis_mul_neg, one_mul]
    rw [e2]; exact (h.L₁.blk.lift x hI).symm
  have h2 := h.short.2 _ ((rot_ball _).2 m1) h1
  have h3 := h.aft.cis_W 0
  rw [add_zero] at h3
  have h4 : Q₁ x - cis (r.W T) = cis (r.V i T) * (cis (-(r.V i T)) * Q₁ x - cis (r'.W 0)) := by
    rw [mul_sub, ← mul_assoc, N49_1Fin.cis_mul_neg, one_mul, h3]
  rwa [h4, norm_mul, norm_cis, one_mul]

theorem dens₁ : Icc (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U) ⊆ closure (A.inRegion (⟨u, r, i, T⟩ : OneCut).U) := h.b₁.2.1.ge

/-- **The piece before the second block.** -/
theorem pre : ∀ x ∈ Icc (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U), ‖Q₁ x - cis (r.W T)‖ ≤ 42 * κ := by
  rcases h.hs.eq_or_lt with e | hlt
  · intro x hx
    rw [← e] at hx
    rw [le_antisymm hx.2 hx.1, h.L₁.qs]
    show ‖cis (r.W T) - cis (r.W T)‖ ≤ _
    rw [sub_self, norm_zero]; linarith [h.κ0]
  · have hle : A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U ≤ A.lastIn (⟨u, r, i, T⟩ : OneCut).U := h.L₂.lt.le.trans h.hl
    refine dense_clo hlt (h.L₁.blk.Qc.mono (Icc_subset_Icc le_rfl hle)) (fun x hx => h.dens₁ ⟨hx.1.le, hx.2.le.trans hle⟩) fun x hx hG => ?_
    exact h.hull hG ⟨hx.1.le, hx.2.le.trans hle⟩ fun hU =>
      absurd (csInf_le (s := A.inRegion (⟨u, r, i, T + t⟩ : OneCut).U) ⟨0, fun _ hy => hy.1.1⟩ ⟨hG.1, hU⟩) (not_le.2 hx.2)

/-- **The piece after the second block.** -/
theorem post : A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U = A.lastIn (⟨u, r, i, T⟩ : OneCut).U ∨
    ∀ x ∈ Icc (A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U), ‖Q₁ x - cis (r.W T)‖ ≤ 42 * κ := by
  rcases h.hl.eq_or_lt with e | hlt
  · exact Or.inl e
  · have hle : A.firstIn (⟨u, r, i, T⟩ : OneCut).U ≤ A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U := h.hs.trans h.L₂.lt.le
    refine Or.inr (dense_clo hlt (h.L₁.blk.Qc.mono (Icc_subset_Icc hle le_rfl)) (fun x hx => h.dens₁ ⟨hle.trans hx.1.le, hx.2.le⟩) fun x hx hG => ?_)
    exact h.hull hG ⟨hle.trans hx.1.le, hx.2.le⟩ fun hU =>
      absurd (le_csSup (s := A.inRegion (⟨u, r, i, T + t⟩ : OneCut).U) ⟨1, fun _ hy => hy.1.2⟩ ⟨hG.1, hU⟩) (not_le.2 hx.1)

theorem off : ∀ x ∈ Icc (A.firstIn (⟨u, r, i, T⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T⟩ : OneCut).U), Q₁ x ∈ h.ph '' ball 0 1 →
    x ∈ Icc (A.firstIn (⟨u, r, i, T + t⟩ : OneCut).U) (A.lastIn (⟨u, r, i, T + t⟩ : OneCut).U) := by
  rintro x hx ⟨z, hz, e⟩
  refine h.L₂.blk.off x (h.L₁.blk.sub01 hx) ⟨z, hz, ?_⟩
  show gD u r (T + t) z = _
  rw [← h.gD_ph (ball_subset_closedBall hz), e]; exact (h.L₁.blk.lift x hx).symm

theorem ph_sep : ∀ z ∈ closedBall (0 : ℂ) 1, h.ph z ∈ h.ph '' ball 0 1 → z ∈ ball (0 : ℂ) 1 := by
  rintro z hz ⟨w, hw, e⟩
  refine h.L₂.blk.sep z hz ⟨w, hw, ?_⟩
  show gD u r (T + t) w = gD u r (T + t) z
  rw [← h.gD_ph hz, ← h.gD_ph (ball_subset_closedBall hw), e]

theorem ph_inj : InjOn h.ph (ball 0 1) := fun z hz w hw e => h.L₂.blk.inj hz hw (by
  show gD u r (T + t) z = gD u r (T + t) w
  rw [← h.gD_ph (ball_subset_closedBall hz), ← h.gD_ph (ball_subset_closedBall hw), e])

end Two

/-! ### The two ends -/

/-- The two ends of the block in the direction of the bisector. -/
theorem dirs {W V : ℝ} (h : V - W ∈ Ioo 0 fullTurn) : 0 < Real.sin ((V - W) / 2) ∧ cis W = cis ((W + V) / 2) * ea (-((V - W) / 2)) ∧
    cis V = cis ((W + V) / 2) * ea ((V - W) / 2) := by
  have h2 : V - W < 2 * π := h.2
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith), ?_, ?_⟩
  · show _ = _ * cis _; rw [← N49_1Fin.cis_add]; congr 1; ring
  · show _ = _ * cis _; rw [← N49_1Fin.cis_add]; congr 1; ring

theorem cis_ne' {W V : ℝ} (h : V - W ∈ Ioo 0 fullTurn) : cis W ≠ cis V := fun e => by
  obtain ⟨h1, h2, h3⟩ := dirs h
  have k1 := jm_ea (norm_cis ((W + V) / 2)) (-((V - W) / 2))
  have k2 := jm_ea (norm_cis ((W + V) / 2)) ((V - W) / 2)
  rw [← h2, Real.sin_neg] at k1
  rw [← h3, ← e, k1] at k2
  linarith

/-- The lift is at its ends only at the ends. -/
theorem Lif.ends {A : Curve} {c : OneCut} {Q : ℝ → ℂ} (L : Lif A c Q) (hs : c.separated) : Q (A.firstIn c.U) ≠ Q (A.lastIn c.U) ∧
    (∀ t ∈ Ioc (A.firstIn c.U) (A.lastIn c.U), Q t ≠ Q (A.firstIn c.U)) ∧ ∀ t ∈ Ico (A.firstIn c.U) (A.lastIn c.U), Q t ≠ Q (A.lastIn c.U) := by
  have h1 : Q (A.firstIn c.U) ≠ Q (A.lastIn c.U) := by rw [L.qs, L.ql]; exact cis_ne' hs
  refine ⟨h1, fun t ht => ?_, fun t ht => ?_⟩
  · rcases ht.2.eq_or_lt with e | h
    · rw [e]; exact h1.symm
    · exact L.blk.rs t ⟨ht.1, h⟩
  · rcases ht.1.eq_or_lt with e | h
    · rw [← e]; exact h1
    · exact L.blk.rl t ⟨h, ht.2⟩

end IGBlueprint.Lib.N68_4Fin
