import IGBlueprint.Lib.N11_4SqnFce
import IGBlueprint.Lib.N11_4ScwRea

/-! # Node 11.4, the middle of a walk: the two strands lie on one face

`crossStep : N11_4Sqg.CrossStep`. The chart of the state, read in the coordinates of the shields, shows both banks (`Lift.see`); between them on the line lies `N`
(`Order`), and the far ends are joined over `C`. Then `face_of`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Tfs (real_cl)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ H : ℝ} {z : Pt} {j : Fin 3} {N C : Set Sph} {a b : Curve}

/-! ## The coordinates of the shields -/

/-- From the picture to the coordinates of the shields. -/
def dn (Φ : Strand A) (e : End) : SphereMap := dilation (Real.exp (e.sign * Φ.h e))⁻¹

theorem dn_up (Φ : Strand A) (e : End) (p : Sph) : dn Φ e (up Φ e p) = p := by
  have h := N16_1Fin.dilation_cancel (inv_ne_zero (Real.exp_pos (e.sign * Φ.h e)).ne') p
  rwa [inv_inv] at h

theorem up_dn (Φ : Strand A) (e : End) (p : Sph) : up Φ e (dn Φ e p) = p := N16_1Fin.dilation_cancel (Real.exp_pos _).ne' p

theorem mob_dn (Φ : Strand A) (e : End) : N16_1Fin.Mob (dn Φ e) := N16_1Fin.mob_dilation (inv_pos.2 (Real.exp_pos _))

theorem of_up {e : End} {S : Set Sph} {p : Sph} (h : p ∈ up Φ e '' S) : dn Φ e p ∈ S := by
  obtain ⟨q, hq, rfl⟩ := h; rwa [dn_up]

/-- The chart of the state there. -/
def ch (Φ : Strand A) (z : Pt) (e : End) : SphereMap := dn Φ e ∘ z.d.f

/-- **A lift shows the bank**, along the line if it lies on the right and runs away from `0`, or on the left and runs towards `0`. -/
theorem see {e : End} {c : Curve} {t : Side} {out : Bool} {s₀ : ℝ} {ρ : ℝ → ℝ} (h : N11_4Sqg.Lift Φ z e c t out s₀ ρ) :
    See (ch Φ z e) c (if t = .right then out else !out) s₀ ρ where
  mem := h.mem
  cont := h.cont
  mono := by
    have := h.mono
    cases t <;> cases out <;> simp [Side.sign] at this ⊢
    · exact fun x hx y hy hxy => by have := this hx hy hxy; simpa using this
    · exact fun x hx y hy hxy => by have := this hx hy hxy; simpa using this
    · exact this
    · exact this
  eq := fun s hs => by show dn Φ e (z.d.f _) = _; rw [h.eq s hs, dn_up]

/-! ## The banks -/

theorem wal_flk (x y : Curve) : wal Φ y = (flk Φ x y Φ.s).trace := by simp [wal, flk]

theorem x_flk (x y : Curve) : x = flk Φ x y Φ.s.opp := by
  have : Φ.s.opp ≠ Φ.s := by cases Φ.s <;> simp [Side.opp]
  simp [flk, this]

/-- The banks are off the domain. -/
theorem bk_off (h : Ready Φ N₀ B₀ z) (j : Fin 3) {p : Sph} (hp : p ∈ bk₁ Φ j z ∪ bk₂ Φ j z) : p ∉ z.d.region := by
  intro hr
  obtain ⟨w, -, e⟩ := h.region
  rw [e] at hr
  have hn := (connectedComponentIn_subset _ _ hr).2
  have w1 : p ∉ wal Φ z.y := fun k => hn (Or.inl (mem_iUnion.2 ⟨Φ.s, wal_flk (Φ := Φ) z.x z.y ▸ k⟩))
  have w2 : p ∉ z.x.openTrace := fun k => hn (Or.inl (mem_iUnion.2 ⟨Φ.s.opp, by
    rw [← x_flk (Φ := Φ) z.x z.y]; exact image_mono Ioo_subset_Icc_self k⟩))
  have w3 : p ∉ z.P.trace := fun k => hn (Or.inr k)
  rcases hp with hp | hp
  · unfold bk₁ at hp
    split_ifs at hp
    · exact w1 hp.1
    · exact w2 hp
  · unfold bk₂ at hp
    split_ifs at hp with h1 h2
    · exact w1 hp.1
    · exact w3 (cross_sub h (fun k => (h.idle k).1 h2) hp)
    · exact w3 hp.1

/-! ## The line between the banks -/

theorem ray_conn (t : Side) (x : ℝ) : IsPreconnected (realPt '' {r | t.sign * x ≤ t.sign * r}) := by
  refine IsPreconnected.image ?_ _ real_cont.continuousOn
  cases t
  · have : {r : ℝ | Side.left.sign * x ≤ Side.left.sign * r} = Iic x := by ext r; simp [Side.sign]
    rw [this]; exact isPreconnected_Iic
  · have : {r : ℝ | Side.right.sign * x ≤ Side.right.sign * r} = Ici x := by ext r; simp [Side.sign]
    rw [this]; exact isPreconnected_Ici

theorem seg_conn (t : Side) (x y : ℝ) : IsPreconnected (realPt '' {r | t.sign * x ≤ t.sign * r ∧ t.sign * r ≤ t.sign * y}) := by
  refine IsPreconnected.image ?_ _ real_cont.continuousOn
  cases t
  · have : {r : ℝ | Side.left.sign * x ≤ Side.left.sign * r ∧ Side.left.sign * r ≤ Side.left.sign * y} = Icc y x := by
      ext r; simp [Side.sign, and_comm]
    rw [this]; exact isPreconnected_Icc
  · have : {r : ℝ | Side.right.sign * x ≤ Side.right.sign * r ∧ Side.right.sign * r ≤ Side.right.sign * y} = Icc x y := by ext r; simp [Side.sign]
    rw [this]; exact isPreconnected_Icc

theorem ray_pole (t : Side) (x : ℝ) : pole ∈ closure (realPt '' {r | t.sign * x ≤ t.sign * r}) := by
  have e : realPt '' {r | t.sign * x ≤ t.sign * r} = pt '' ((fun r : ℝ => (r : ℂ)) '' {r | t.sign * x ≤ t.sign * r}) := by rw [image_image]; rfl
  rw [e]
  refine N15_3Acc.pole_mem_closure fun S => ?_
  refine ⟨((t.sign * (|x| + |S| + 1) : ℝ) : ℂ), ⟨_, ?_, rfl⟩, ?_⟩
  · have h1 := le_abs_self x
    have h2 := neg_abs_le x
    have h3 := abs_nonneg S
    show t.sign * x ≤ t.sign * (t.sign * (|x| + |S| + 1))
    cases t <;> simp only [Side.sign] <;> linarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have : |t.sign| = 1 := by cases t <;> simp [Side.sign]
    rw [this, one_mul, abs_of_nonneg (by positivity)]
    have := le_abs_self S
    have := abs_nonneg x
    linarith

theorem tail_conn (t : Side) (x : ℝ) : IsPreconnected (realPt '' {r | t.sign * x ≤ t.sign * r} ∪ {pole}) :=
  (ray_conn t x).subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 (ray_pole t x)))

/-! ## The face -/

/-- The face with the banks in the order of the line. -/
theorem face_lft {N' C' M D : Set Sph} {o : Bool} {s₁ s₂ : ℝ} {ρ τ : ℝ → ℝ} (h : Ready Φ N₀ B₀ z) (S : N11_4Sqg.Site Φ H z j N C a b) (hP : Pair N' C') (hN : N ⊆ N') (hC : C ⊆ C')
    (P : See (ch Φ z (gEnd Φ j)) a (!o) s₁ ρ) (Q : See (ch Φ z (gEnd Φ j)) b o s₂ τ) (aN : a.run s₁ ∈ N) (bN : b.run s₂ ∈ N)
    (Mc : IsPreconnected M) (Mh : M ⊆ closure half) (MN : ∀ p ∈ M, z.d.f p ∈ up Φ (gEnd Φ j) '' N) (Ma : realPt (ρ s₁) ∈ M) (Mb : realPt (τ s₂) ∈ M)
    (Dc : IsPreconnected D) (Dh : D ⊆ closure half) (DC : z.d.f '' D ⊆ up Φ (gEnd Φ j) '' C) (Da : realPt (ρ 1) ∈ D) (Db : realPt (τ 1) ∈ D) :
    Face N' C' (lft o a b) (rgt o a b) := by
  have hφ : Extended (ch Φ z (gEnd Φ j)) half (dn Φ (gEnd Φ j) '' z.d.region) := (mob_dn Φ _).post h.good.2.2 h.good.2.1
  have hU : dn Φ (gEnd Φ j) '' z.d.region ⊆ half := by rintro _ ⟨p, hp, rfl⟩; exact (mob_dn Φ _).half.mapsTo (h.good.2.2 hp)
  have ha : Arc N' C' a := ⟨S.arc₁.simple, S.arc₁.sub, hN S.arc₁.start, hC S.arc₁.finish⟩
  have hb : Arc N' C' b := ⟨S.arc₂.simple, S.arc₂.sub, hN S.arc₂.start, hC S.arc₂.finish⟩
  have hoff : ∀ p ∈ dn Φ (gEnd Φ j) '' z.d.region, p ∈ a.trace ∪ b.trace → p ∈ N' ∪ C' := by
    rintro _ ⟨p, hp, rfl⟩ k
    by_contra q
    have q' : dn Φ (gEnd Φ j) p ∉ N ∪ C := fun r => q (union_subset_union hN hC r)
    refine bk_off h j ?_ hp
    rcases k with k | k
    · exact Or.inl (S.rail₁ ⟨_, ⟨k, q'⟩, up_dn Φ _ p⟩)
    · exact Or.inr (S.rail₂ ⟨_, ⟨k, q'⟩, up_dn Φ _ p⟩)
  have MN' : ∀ p ∈ M, ch Φ z (gEnd Φ j) p ∈ N' := fun p hp => hN (of_up (MN p hp))
  have DC' : ∀ p ∈ D, ch Φ z (gEnd Φ j) p ∈ C' := fun p hp => hC (of_up (DC ⟨p, hp, rfl⟩))
  cases o
  · exact face_of hφ hU hP hb ha (by rw [inter_comm]; exact S.meet.trans hC) (fun p hp k => hoff p hp k.symm) Q P (hN bN) (hN aN) Mc Mh MN' Mb Ma Dc Dh DC' Db Da
  · exact face_of hφ hU hP ha hb (S.meet.trans hC) hoff P Q (hN aN) (hN bN) Mc Mh MN' Ma Mb Dc Dh DC' Da Db

theorem flag₁ (t : Side) : (if t = .right then false else !false) = !decide (t = .right) := by cases t <;> rfl
theorem flag₂ (t : Side) : (if t.opp = .right then false else !false) = decide (t = .right) := by cases t <;> rfl
theorem flag₃ (t : Side) : (if t = .right then true else !true) = !decide (t = .left) := by cases t <;> rfl
theorem flag₄ (t : Side) : (if t = .right then false else !false) = decide (t = .left) := by cases t <;> rfl

/-- **`CrossStep`: the two strands of a state lie on one face**, for every larger pair. -/
theorem crossStep : CrossStep := by
  intro A Φ N₀ B₀ H z j N C a b hz _ S N' C' hP hN hC
  have h := hz.1
  obtain ⟨s₁, s₂, ρ₁, ρ₂, aN, bN, L, D, Dc, Dh, DC, -, Da, Db, -⟩ := S.order
  by_cases hj : j = 2
  · subst hj
    rw [ite_eq_left rfl] at L
    obtain ⟨L1, L2, M1, M2⟩ := L
    set t := sideOf Φ 2 with ht
    have eo : orient Φ 2 = decide (t = .right) := by simp [orient, ht]
    rw [eo]
    have P := see L1
    have Q := see L2
    refine face_lft (o := decide (t = .right)) h S hP hN hC (s₁ := s₁) (s₂ := s₂) (ρ := ρ₁) (τ := ρ₂) ?_ ?_ aN bN
      ((tail_conn t (ρ₁ s₁)).union pole (Or.inr rfl) (Or.inr rfl) (tail_conn t.opp (ρ₂ s₂))) ?_ ?_
      (Or.inl (Or.inl ⟨_, le_refl (t.sign * ρ₁ s₁), rfl⟩)) (Or.inr (Or.inl ⟨_, le_refl (t.opp.sign * ρ₂ s₂), rfl⟩)) Dc Dh DC Da Db
    · rw [← flag₁ t]; exact P
    · rw [← flag₂ t]; exact Q
    · rintro p ((⟨r, -, rfl⟩ | rfl) | ⟨r, -, rfl⟩ | rfl)
      exacts [real_cl r, N17_2Chart.pole_mem, real_cl r, N17_2Chart.pole_mem]
    · have hg : z.d.f pole ∈ up Φ (gEnd Φ 2) '' N := S.goal
      rintro p ((⟨r, hr, rfl⟩ | rfl) | ⟨r, hr, rfl⟩ | rfl)
      exacts [M1 r hr, hg, M2 r hr, hg]
  · rw [ite_eq_right hj] at L
    obtain ⟨L1, L2, hle, M1⟩ := L
    set t := sideOf Φ j with ht
    have eo : orient Φ j = decide (t = .left) := by simp [orient, ht, hj]
    rw [eo]
    have P := see L1
    have Q := see L2
    refine face_lft (o := decide (t = .left)) h S hP hN hC (s₁ := s₁) (s₂ := s₂) (ρ := ρ₁) (τ := ρ₂) ?_ ?_ aN bN (seg_conn t (ρ₂ s₂) (ρ₁ s₁)) ?_ ?_
      ⟨_, ⟨hle, le_rfl⟩, rfl⟩ ⟨_, ⟨le_rfl, hle⟩, rfl⟩ Dc Dh DC Da Db
    · rw [← flag₃ t]; exact P
    · rw [← flag₄ t]; exact Q
    · rintro p ⟨r, -, rfl⟩; exact real_cl r
    · rintro p ⟨r, hr, rfl⟩; exact M1 r hr.1 hr.2

end IGBlueprint.Lib.N11_4Sqn
