import IGBlueprint.Lib.N6_4FinStage
import IGBlueprint.Lib.N7_3FinWall
import InteractingSLE.Spec.Restart.RetAux79Zone
import InteractingSLE.Spec.ZhanGT4.A2Part3PC

/-!
# Node 7.3: images of real points under a stopped Loewner chain, for either side

For the side `s`, `loc s W t m` is the centered image of a force point `m` of this side. The statements
on the left are the ones on the right for the driver `-W`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint InteractingSLE MartChar.RealFlow
open IGBlueprint.Lib.N6_4Fin (Al img posL posR Lands)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

/-- A driver up to a positive time. -/
structure Drv (W : ℝ → ℝ) (t : ℝ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  pos : 0 < t

theorem Drv.neg {W : ℝ → ℝ} {t : ℝ} (h : Drv W t) : Drv (fun s => -W s) t :=
  ⟨h.cont.neg, by simp [h.zero], h.pos⟩

/-- The centered image of a force point of the side `s`. -/
def loc (s : Side) (W : ℝ → ℝ) (t m : ℝ) : ℝ := s.select (posL W t m) (posR W t m)

variable {W : ℝ → ℝ} {t : ℝ}

namespace Drv

theorem al_iff (h : Drv W t) {x : ℝ} (hx : 0 < x) : Al W t x ↔ Alive W x t := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, WangWu.isPosSol_of_isForwardSol h.cont h.zero hx hv⟩
  · intro ha
    exact ⟨_, WangWu.isForwardSol_of_alive h.cont ha⟩

theorem al_neg {x : ℝ} : Al (fun s => -W s) t (-x) ↔ Al W t x :=
  exists_isForwardSol_neg_iff

theorem img_neg (h : Drv W t) (x : ℝ) : img (fun s => -W s) t (-x) = -img W t x := by
  have h1 := LP.fwdMap_neg W h.pos.le (x : ℂ)
  have h2 : LP.reflectC (x : ℂ) = ((-x : ℝ) : ℂ) := by simp [LP.reflectC]
  rw [h2] at h1
  unfold img
  rw [show (fun s => -W s) = -W from rfl, h1]
  simp [LP.reflectC]

theorem loc_left (m : ℝ) : loc .left W t m = -loc .right (fun s => -W s) t (-m) := by
  show posL W t m = -posR (fun s => -W s) t (-m)
  unfold posL posR
  ring

theorem img_eq (h : Drv W t) {x : ℝ} (hx : 0 < x) (ha : Al W t x) :
    img W t x = gImg W x t - W t := by
  obtain ⟨v, hv⟩ := id ha
  have h1 := WangWu.rightImg_sub_eq_re_fwdMap h.cont h.zero h.pos.le hx hv
  rw [rightImg_eq_gImg h.cont h.pos.le ((h.al_iff hx).1 ha)] at h1
  exact h1.symm

/-- The image of an alive point as a force point is its image. -/
theorem loc_self (h : Drv W t) {s : Side} {x : ℝ} (hx : 0 < s.sign * x) (ha : Al W t x) :
    loc s W t x = img W t x := by
  have key : ∀ {W : ℝ → ℝ} (_ : Drv W t) {x : ℝ} (_ : 0 < x) (_ : Al W t x),
      loc .right W t x = img W t x := by
    intro W h x hx ha
    rw [h.img_eq hx ha]
    show posR W t x = _
    unfold posR
    rw [rightImg_eq_gImg h.cont h.pos.le ((h.al_iff hx).1 ha)]
  cases s
  · have h1 := key h.neg (x := -x) (by simpa [Side.sign] using hx) (al_neg.2 ha)
    rw [loc_left, h1, h.img_neg, neg_neg]
  · exact key h (by simpa [Side.sign] using hx) ha

/-- **Marks and alive points keep their order.** -/
theorem order (h : Drv W t) {s : Side} {m z : ℝ} (hz : 0 < s.sign * z) (ha : Al W t z) (hm : m ≠ z) :
    s.sign * loc s W t m ≤ s.sign * img W t z ↔ s.sign * m < s.sign * z := by
  have key : ∀ {W : ℝ → ℝ} (_ : Drv W t) {m z : ℝ} (_ : 0 < z) (_ : Al W t z) (_ : m ≠ z),
      loc .right W t m ≤ img W t z ↔ m < z := by
    intro W h m z hz ha hm
    rw [h.img_eq hz ha]
    show posR W t m ≤ _ ↔ _
    unfold posR
    rw [sub_le_sub_iff_right]
    exact Restart.RetAux79.rightImg_le_gImg_iff h.cont h.pos.le ((h.al_iff hz).1 ha) hm
  cases s
  · have h1 := key h.neg (m := -m) (z := -z) (by simpa [Side.sign] using hz) (al_neg.2 ha)
      fun e => hm (neg_injective e)
    rw [h.img_neg] at h1
    simp only [Side.sign, loc_left, neg_mul, one_mul, neg_neg]
    exact h1
  · simpa [Side.sign] using key h (by simpa [Side.sign] using hz) ha hm

/-- **Every value beyond the image of a mark is the image of an alive point.** -/
theorem surj (h : Drv W t) {s : Side} {m y : ℝ} (hm : 0 ≤ s.sign * m)
    (hy : s.sign * loc s W t m < s.sign * y) :
    ∃ z, s.sign * m < s.sign * z ∧ Al W t z ∧ img W t z = y := by
  have key : ∀ {W : ℝ → ℝ} (_ : Drv W t) {m y : ℝ} (_ : 0 ≤ m) (_ : loc .right W t m < y),
      ∃ z, m < z ∧ Al W t z ∧ img W t z = y := by
    intro W h m y hm hy
    have hy' : rightImg W m t < y + W t := by
      have : posR W t m < y := hy
      unfold posR at this
      linarith
    obtain ⟨r, hr, ha, he⟩ :=
      ZhanGT4.A2X.P3.exists_alive_gImg_eq_of_rightImg_lt h.cont h.pos.le hy'
    have hr0 := hm.trans_lt hr
    refine ⟨r, hr, (h.al_iff hr0).2 ha, ?_⟩
    rw [h.img_eq hr0 ((h.al_iff hr0).2 ha), he]
    ring
  cases s
  · obtain ⟨z, h1, h2, h3⟩ := key h.neg (m := -m) (y := -y) (by simpa [Side.sign] using hm)
      (by simpa [Side.sign, loc_left] using hy)
    refine ⟨-z, by simpa [Side.sign] using h1, ?_, ?_⟩
    · rw [← al_neg, neg_neg]
      exact h2
    · have h4 := h.img_neg (-z)
      rw [neg_neg, h3] at h4
      linarith
  · simpa [Side.sign] using key h (m := m) (y := y) (by simpa [Side.sign] using hm)
      (by simpa [Side.sign] using hy)

theorem mono (h : Drv W t) {s : Side} {z z' : ℝ} (hz : 0 < s.sign * z) (hzz : s.sign * z < s.sign * z')
    (ha : Al W t z) (ha' : Al W t z') : s.sign * img W t z < s.sign * img W t z' := by
  have hne : z ≠ z' := fun e => by rw [e] at hzz; exact lt_irrefl _ hzz
  have h1 := (h.order (hz.trans hzz) ha' hne).2 hzz
  rw [h.loc_self hz ha] at h1
  refine lt_of_le_of_ne h1 fun e => ?_
  have h2 : s.sign * loc s W t z' ≤ s.sign * img W t z := by
    rw [h.loc_self (hz.trans hzz) ha', e]
  have h3 := (h.order hz ha hne.symm).1 h2
  linarith

end Drv

/-- The chain closes the interval between the start and the real point `x` of the side `s` at `t`. -/
structure Lnd (s : Side) (W : ℝ → ℝ) (t x : ℝ) : Prop where
  pos : 0 < s.sign * x
  iff : ∀ z, loc s W t z = 0 ↔ s.sign * z ≤ s.sign * x

theorem Lnd.right_iff {x : ℝ} : Lnd .right W t x ↔ Lands W t x := by
  have h1 : ∀ z, loc .right W t z = 0 ↔ rightImg W z t = W t := fun z => by
    show posR W t z = 0 ↔ _
    unfold posR
    exact sub_eq_zero
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by simpa [Side.sign] using h, fun z => by rw [← h1, h' z]; simp [Side.sign]⟩
  · rintro ⟨h, h'⟩
    exact ⟨by simpa [Side.sign] using h, fun z => by rw [h1, h' z]; simp [Side.sign]⟩

theorem Lnd.left_iff {x : ℝ} : Lnd .left W t x ↔ Lands (fun s => -W s) t (-x) := by
  rw [← Lnd.right_iff]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨by simpa [Side.sign] using h, fun z => ?_⟩
    have h2 := h' (-z)
    rw [Drv.loc_left, neg_eq_zero, neg_neg] at h2
    rw [h2]
    simp [Side.sign]
  · rintro ⟨h, h'⟩
    refine ⟨by simpa [Side.sign] using h, fun z => ?_⟩
    rw [Drv.loc_left, neg_eq_zero, h' (-z)]
    simp [Side.sign]

theorem Lnd.beyond {s : Side} {x z : ℝ} (h : Drv W t) (hl : Lnd s W t x)
    (hz : s.sign * x < s.sign * z) : Al W t z := by
  cases s
  · have hl' := Lnd.left_iff.1 hl
    have hz' : -x < -z := by simpa [Side.sign] using hz
    refine Drv.al_neg.1 ((h.neg.al_iff (hl'.1.trans hz')).2 ?_)
    exact N4_6ForwardBank.alive_ahead h.neg.cont h.pos.le hl'.2 hz'
  · have hl' := Lnd.right_iff.1 hl
    have hz' : x < z := by simpa [Side.sign] using hz
    exact (h.al_iff (hl'.1.trans hz')).2 (N4_6ForwardBank.alive_ahead h.cont h.pos.le hl'.2 hz')

/-- Points beyond the landing point have their images on the open ray, and all of it. -/
theorem Lnd.surj {s : Side} {x y : ℝ} (h : Drv W t) (hl : Lnd s W t x) (hy : 0 < s.sign * y) :
    ∃ z, s.sign * x < s.sign * z ∧ Al W t z ∧ img W t z = y := by
  refine h.surj hl.pos.le ?_
  rw [(hl.iff x).2 le_rfl, mul_zero]
  exact hy

theorem Lnd.img_pos {s : Side} {x z : ℝ} (h : Drv W t) (hl : Lnd s W t x)
    (hz : s.sign * x < s.sign * z) : 0 < s.sign * img W t z := by
  have hzp := hl.pos.trans hz
  have ha := hl.beyond h hz
  have hne : x ≠ z := fun e => by rw [e] at hz; exact lt_irrefl _ hz
  have h1 := (h.order hzp ha hne).2 hz
  rw [(hl.iff x).2 le_rfl, mul_zero] at h1
  refine lt_of_le_of_ne h1 fun e => ?_
  have h2 : loc s W t z = 0 := by
    rw [h.loc_self hzp ha]
    exact (mul_eq_zero.1 e.symm).resolve_left (sign_ne s)
  exact absurd ((hl.iff z).1 h2) (not_le.2 hz)

/-! ### The heights of the word at the time `t` -/

/-- The word `w` with the force points moved to their images. -/
def pushed (w : Word) (W : ℝ → ℝ) (t : ℝ) : Word :=
  ⟨w.left.map fun p => (posL W t p.1, p.2), w.right.map fun p => (posR W t p.1, p.2)⟩

/-- The images of the marks of the word. -/
def locs (w : Word) (W : ℝ → ℝ) (t : ℝ) : Finset ℝ :=
  ((w.left.map fun p => posL W t p.1) ++ (w.right.map fun p => posR W t p.1)).toFinset

theorem heights_side {k : ℝ} (s : Side) (v : Word) {x : ℝ} (hx : 0 < s.sign * x)
    (hm : ∀ m ∈ v.atSide s, m.1 ≠ x) :
    v.heights k x = s.sign * lam k * (1 +
      ((v.atSide s).map fun m => if s.sign * m.1 ≤ s.sign * x then m.2 else 0).sum) := by
  rw [N7_1H.heights_eq, lam_eq]
  cases s
  · have h1 : x < 0 := by simpa [Side.sign] using hx
    rw [ite_eq_left h1]
    have e : (v.left.map fun m => if x < m.1 then m.2 else 0) =
        (v.left.map fun m => if Side.left.sign * m.1 ≤ Side.left.sign * x then m.2 else 0) := by
      refine List.map_congr_left fun m h => if_congr ?_ rfl rfl
      have := hm m h
      simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h this.symm⟩
    rw [e]
    simp [Side.sign, Word.atSide, Side.select]
  · have h1 : 0 < x := by simpa [Side.sign] using hx
    rw [ite_eq_right (not_lt.2 h1.le)]
    simp [Side.sign, Word.atSide, Side.select]

theorem atSide_pushed (s : Side) (w : Word) :
    (pushed w W t).atSide s = (w.atSide s).map fun p => (loc s W t p.1, p.2) := by
  cases s <;> rfl

theorem mem_locs {s : Side} {w : Word} {m : ℝ × ℝ} (h : m ∈ w.atSide s) :
    loc s W t m.1 ∈ locs w W t := by
  unfold locs
  rw [List.mem_toFinset, List.mem_append]
  cases s
  · exact Or.inl (List.mem_map.2 ⟨m, h, rfl⟩)
  · exact Or.inr (List.mem_map.2 ⟨m, h, rfl⟩)

/-- Over an alive point the height is the one of the point. -/
theorem Drv.heights_alive (h : Drv W t) (k : ℝ) (s : Side) (w : Word) {y z : ℝ}
    (hz : 0 < s.sign * z) (ha : Al W t z) (he : img W t z = y) (hy : 0 < s.sign * y)
    (hyl : y ∉ locs w W t) (hzw : ∀ m ∈ w.atSide s, m.1 ≠ z) :
    (pushed w W t).heights k y = w.heights k z := by
  rw [heights_side s _ hy, heights_side s _ hz hzw, atSide_pushed, List.map_map]
  · congr 3
    refine List.map_congr_left fun m hm => ?_
    refine if_congr ?_ rfl rfl
    show s.sign * loc s W t m.1 ≤ s.sign * y ↔ _
    rw [← he, h.order hz ha (hzw m hm)]
    refine ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 fun e => ?_⟩
    exact hzw m hm (mul_left_cancel₀ (sign_ne s) e)
  · intro m hm e
    rw [atSide_pushed, List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact hyl (e ▸ mem_locs hp)

/-- Over the visited set the height is the flank value. -/
theorem Drv.heights_flank (h : Drv W t) (k : ℝ) (s : Side) (w : Word) {y : ℝ}
    (hy : 0 < s.sign * y) (hyl : y ∉ locs w W t) (hw : ∀ m ∈ w.atSide s, 0 ≤ s.sign * m.1)
    (hn : ∀ z, 0 < s.sign * z → Al W t z → img W t z ≠ y) :
    (pushed w W t).heights k y = s.sign * lam k := by
  rw [heights_side s _ hy, atSide_pushed, List.map_map]
  · have e : ((w.atSide s).map ((fun m : ℝ × ℝ => if s.sign * m.1 ≤ s.sign * y then m.2 else 0) ∘
        fun p => (loc s W t p.1, p.2))) = (w.atSide s).map fun _ => 0 := by
      refine List.map_congr_left fun m hm => ?_
      show (if s.sign * loc s W t m.1 ≤ s.sign * y then m.2 else 0) = 0
      refine ite_eq_right fun h1 => ?_
      have h2 : s.sign * loc s W t m.1 < s.sign * y := lt_of_le_of_ne h1 fun e =>
        hyl (mul_left_cancel₀ (sign_ne s) e ▸ mem_locs hm)
      obtain ⟨z, hz, ha, he⟩ := h.surj (hw m hm) h2
      exact hn z ((hw m hm).trans_lt hz) ha he
    rw [e]
    simp
  · intro m hm e
    rw [atSide_pushed, List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact hyl (e ▸ mem_locs hp)

end IGBlueprint.Lib.N7_3Fin
