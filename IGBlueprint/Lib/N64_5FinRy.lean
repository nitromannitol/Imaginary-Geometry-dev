import IGBlueprint.Lib.N64_5FinLas

/-!
# Node 64.5: the ray, the arms and the old band in the coordinates of the intrinsic cover

* `ray_lap`: the piece of the ray from the point with the number `a < 0` to the pole.
* `exists_foot`: the time of the foot on the intrinsic side.
* `new_part`: the new parts are simple; their traces.
* `old_inter`: the old band meets the image of the half-plane in the lap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem rim_trace pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_tr part_map)
open IGBlueprint.Lib.N63_6Fin (cont_toRight toRight_cl)

local notation "I" => unitInterval

/-! ### The ray -/

theorem lapAt_neg {w : ℝ} (hw : w < 0) : ∃ r : ℝ, 0 < r ∧ lapAt w = realPt r := by
  have h : 2 * π * w < 0 := mul_neg_of_pos_of_neg Real.two_pi_pos hw
  exact ⟨-(2 * π * w)⁻¹, neg_pos.2 (inv_lt_zero.2 h), N47_2Fin.exch_real h.ne⟩

theorem lap_ray (s : Side) {w : ℝ} (hw : w < 0) : s.toRight (lapAt w) ∈ s.physicalRay := by
  obtain ⟨r, hr, e⟩ := lapAt_neg hw
  rw [e]
  cases s with
  | right => exact ⟨r, by show (0 : ℝ) < 1 * r; linarith, rfl⟩
  | left => exact ⟨-r, by show (0 : ℝ) < -1 * -r; linarith, (N43_3Fin.mirror_realPt r).symm⟩

/-- The number of a point of the ray is negative. -/
theorem ray_number {s : Side} {x : Sph} (hx : x ∈ s.physicalRay) : lapOf (s.toRight x) < 0 ∧ s.toRight x ∈ frontier half := by
  obtain ⟨y, hy, rfl⟩ := hx
  have key : ∀ r : ℝ, 0 < r → lapOf (realPt r) < 0 := fun r hr => by
    show -1 / (2 * π * r) < 0
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos Real.two_pi_pos hr)
  have hy' : 0 < s.sign * y := hy
  cases s with
  | right => exact ⟨key y (by simpa [Side.sign] using hy'), N47_2Fin.realPt_front y⟩
  | left =>
    show lapOf (mirror (realPt y)) < 0 ∧ mirror (realPt y) ∈ _
    rw [N43_3Fin.mirror_realPt]
    exact ⟨key (-y) (by simpa [Side.sign] using hy'), N47_2Fin.realPt_front _⟩

theorem toRight_pole (s : Side) : s.toRight pole = pole := by cases s <;> rfl

/-- **The ray from the point with the number `a`.** -/
theorem ray_lap {s : Side} {R : Curve} (hR : R.Simple) (h1 : R.finish = pole) (hr : R.openTrace = s.physicalRay) {a : ℝ} (ha : a < 0) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, R.run ρ = s.toRight (lapAt a) ∧ R.run '' Icc ρ 1 = s.toRight '' (lapAt '' Icc a 0) := by
  obtain ⟨ρ, hρ, e⟩ : s.toRight (lapAt a) ∈ R.openTrace := hr ▸ lap_ray s ha
  refine ⟨ρ, hρ, e, ?_⟩
  have hF : ContinuousOn (fun t : ℝ => s.toRight (lapAt (a + (0 - a) * t))) (Icc 0 1) := ((cont_toRight s).comp (lapAt_cont.comp (by fun_prop))).continuousOn
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  have ht : (Curve.ofFun fun t : ℝ => s.toRight (lapAt (a + (0 - a) * t))).trace = s.toRight '' (lapAt '' Icc a 0) := by
    rw [hφ.trace, image_image]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hd : 0 < 0 - a := by linarith
      refine ⟨(w - a) / (0 - a), ⟨div_nonneg (by linarith [hw.1]) hd.le, (div_le_one hd).2 (by linarith [hw.2])⟩, ?_⟩
      simp only
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have hsub : (Curve.ofFun fun t : ℝ => s.toRight (lapAt (a + (0 - a) * t))).trace ⊆ R.trace := by
    rw [ht]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases hw.2.lt_or_eq with h | h
    · have : s.toRight (lapAt w) ∈ R.openTrace := hr ▸ lap_ray s h
      obtain ⟨t, ht, e'⟩ := this
      exact ⟨t, ⟨ht.1.le, ht.2.le⟩, e'⟩
    · rw [h, lapAt_zero, toRight_pole, ← h1]; exact run_mem R mem1
  have hsi : (Curve.ofFun fun t : ℝ => s.toRight (lapAt (a + (0 - a) * t))).Simple := hφ.simple fun x _ y _ e' => by
    have h2 := congrArg s.toRight e'
    simp only at h2
    rw [N1_1.toRight_invol, N1_1.toRight_invol] at h2
    have h3 := lapAt_inj h2
    exact mul_left_cancel₀ (show (0 - a) ≠ 0 by linarith) (by linarith)
  obtain ⟨χ, T⟩ := Trk.of_sub (F := id) hsi hR mem0 mem1 zero_lt_one ⟨hρ.1.le, hρ.2.le⟩ mem1 hρ.2 continuousOn_id (injOn_id _) (by rw [image_id]; exact hsub)
    (by rw [e]; exact hφ.start.trans (by simp)) (by
      rw [show R.run 1 = pole from h1]; exact hφ.finish.trans (by simp only [mul_one]; rw [add_sub_cancel, lapAt_zero, toRight_pole]))
  have h2 := T.imageC
  rw [image_id] at h2
  rw [h2]; exact ht

/-! ### The arms -/

theorem orient_self (s : Side) : s.orient s = .right := by cases s <;> rfl
theorem orient_opp (s : Side) : s.orient s.opp = .left := by cases s <;> rfl
theorem orient_right (s : Side) : s.orient .right = s := by cases s <;> rfl
theorem orient_left (s : Side) : s.orient .left = s.opp := by cases s <;> rfl

/-- The image of a piece of a simple curve. -/
theorem piece_map {c : Curve} (hc : c.Simple) {G : SphereMap} {N : Set Sph} (hG : ContinuousOn G N) (hi : InjOn G N) (hN : c.trace ⊆ N) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) : ((c.part a b).map G).Simple ∧ ((c.part a b).map G).start = G (c.run a) ∧
      ((c.part a b).map G).finish = G (c.run b) ∧ ((c.part a b).map G).trace = G '' (c.run '' Icc a b) := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc a b := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
  have hF : ContinuousOn (fun s => G (c.run (a + (b - a) * s))) (Icc 0 1) :=
    hG.comp ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn fun s hs => hN (run_mem c (hsub (hm s hs)))
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  rw [part_map ha.1 hab.le hb.2 (hG.mono hN)]
  refine ⟨hφ.simple fun s hs t ht e => ?_, hφ.start.trans (by simp), hφ.finish.trans (by simp), hφ.trace.trans ?_⟩
  · have h1 := hc (hsub (hm s hs)) (hsub (hm t ht)) (hi (hN (run_mem c (hsub (hm s hs)))) (hN (run_mem c (hsub (hm t ht)))) e)
    exact mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (by linarith)
  · rw [image_image]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, hm s hs, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have hd : 0 < b - a := by linarith
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
      simp only
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]

section

variable {d : Fusion}

theorem upp_right (x : Sph) : upp d ((Fusion.side d).toRight x) = inclusion d x := by
  show inclusion d ((Fusion.side d).toRight ((Fusion.side d).toRight x)) = _
  rw [N1_1.toRight_invol]

/-- The facts on the intrinsic sides. -/
structure Arms (d : Fusion) : Prop where
  simple : ∀ s, (intrinsic d s).Simple
  start : ∀ s, (intrinsic d s).start = pt 0
  finish : ∀ s, (intrinsic d s).finish = pole
  sub : ∀ s, (intrinsic d s).trace ⊆ closure half

theorem arms_of (h : Base d) : Arms d :=
  ⟨fun s => (h.inn.1.1 s).1, fun s => (h.inn.1.1 s).2.1.trans h.finish, fun s => (h.inn.1.1 s).2.2.trans h.start, fun _ _ hx => h.inn.2.2.1 (Or.inr (rim_of hx))⟩

/-- The rooted arm runs along the intrinsic side. -/
theorem root_trk (hA : Arms d) (s : Side) : ∃ χ, Trk (Fusion.side d).toRight (intrinsic d s) 0 1 ((intrinsic d s).map (Fusion.side d).toRight) 0 1 χ :=
  Trk.of_map (hA.simple s) (cont_toRight _).continuousOn fun x _ y _ e => by
    rw [← N1_1.toRight_invol (Fusion.side d) x, e, N1_1.toRight_invol]

/-- **The foot on the intrinsic side**, and the traces of the new parts. -/
theorem exists_foot (hA : Arms d) (hf : footRecord d) : ∃ τ ∈ Ioo (0 : ℝ) 1, (intrinsic d (Fusion.side d)).run τ = (Fusion.side d).toRight (foot d) ∧
    (∀ t ∈ Ioo 0 τ, (intrinsic d (Fusion.side d)).run t ∉ (Fusion.side d).physicalRay) ∧
    ((rootedArm d .right).run '' Icc 0 (matchTime d) = (Fusion.side d).toRight '' ((intrinsic d (Fusion.side d)).run '' Icc 0 τ)) := by
  obtain ⟨χ, T⟩ := root_trk hA (Fusion.side d)
  have eR : rootedArm d .right = (intrinsic d (Fusion.side d)).map (Fusion.side d).toRight := by unfold rootedArm; rw [orient_right]
  rw [← eR] at T
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hf
  obtain ⟨τ, hτ, e⟩ := T.surjO h1.1
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  refine ⟨τ, hτ, ?_, fun t ht hr => ?_, ?_⟩
  · have h2 := T.run τ hτI
    rw [e] at h2
    show _ = (Fusion.side d).toRight ((rootedArm d .right).run (matchTime d))
    rw [h2, N1_1.toRight_invol]
  · have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hτ.2⟩
    obtain ⟨n1, n2⟩ := ray_number hr
    have h2 : χ t ∈ (rootedArm d .right).lapContacts ∩ {t | (rootedArm d .right).number t < 0} := by
      refine ⟨⟨T.mapsO htI, ?_⟩, ?_⟩
      · rw [T.run t ⟨htI.1.le, htI.2.le⟩]; exact n2
      · show lapOf ((rootedArm d .right).run (χ t)) < 0
        rw [T.run t ⟨htI.1.le, htI.2.le⟩]; exact n1
    have h3 := h6.2 h2
    rw [← e] at h3
    exact absurd (T.mono ⟨htI.1.le, htI.2.le⟩ hτI ht.2) (not_lt.2 h3)
  · have h2 := (T.sub mem0 hτI hτ.1).imageC
    rw [T.left, e] at h2
    exact h2

/-- The other side does not meet the ray. -/
theorem other_free (hA : Arms d) (hf : footRecord d) : ∀ t ∈ Ioo (0 : ℝ) 1, (intrinsic d (Fusion.side d).opp).run t ∉ (Fusion.side d).physicalRay := by
  intro t ht hr
  obtain ⟨χ, T⟩ := root_trk hA (Fusion.side d).opp
  have eR : rootedArm d .left = (intrinsic d (Fusion.side d).opp).map (Fusion.side d).toRight := by unfold rootedArm; rw [orient_left]
  rw [← eR] at T
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hf
  obtain ⟨n1, n2⟩ := ray_number hr
  have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  have h2 : χ t ∈ (rootedArm d .left).lapContacts ∩ Iio (beforeFoot d .left) := by
    refine ⟨⟨T.mapsO ht, ?_⟩, (T.mapsO ht).2⟩
    rw [T.run t htI]; exact n2
  have h3 := ((h8 .left).2 _ h2).1
  have h4 : (rootedArm d .left).number (χ t) = lapOf ((Fusion.side d).toRight ((intrinsic d (Fusion.side d).opp).run t)) := by
    show lapOf ((rootedArm d .left).run (χ t)) = _
    rw [T.run t htI]
  rw [h4] at h3
  exact lt_asymm h3 n1

end

end IGBlueprint.Lib.N64_5Fin
