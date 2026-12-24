import IGBlueprint.Lib.N11_4AvrRoom
import IGBlueprint.Lib.N11_4AvrBack

/-!
# Node 11.4, the arrival, part A6: a walk past one slit

`slit_joined`: the complement of the alternative domain is locally connected near a point away from the far levels and
from what the slit does after its crossing. `slit_access`: a short arc from the tip into the domain. `RouteSet`: the
numbers for one route. `slit_walk`: the route is changed near its start into a walk from the tip. The patterns are
`rear_joined`, `access`, `rear_trail` of `N11_4FrW*`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW InteractingSLE InteractingSLE.MartChar.RealFlow

variable {J : Junction} {k : Key} {q : Curve} {Z : Set Sph}

theorem far_closed (J : Junction) : IsClosed (far J) := (N10_9Fin.isOpen_near J.e _).isClosed_compl

theorem trace_compact (c : Curve) : IsCompact c.trace := isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont c)

theorem dom_isOpen (J : Junction) (k : Key) : IsOpen (acut J k)ᶜ :=
  ((N17_2Far.isOpen_half.isClosed_compl.union (far_closed J)).union (trace_compact k.2).isClosed).isOpen_compl

theorem dom_half : (acut J k)ᶜ ⊆ half := fun _ hp => (mem_dom.1 hp).1

/-- The complement of the alternative domain near a point away from `Z` and the far levels. -/
theorem slit_joined (hqc : q.trace ⊆ k.2.trace) (hcut : k.2.trace ⊆ q.trace ∪ Z)
    (hqh : q.trace ⊆ closure half) {ε' ρ ℓ1 m0 ℓ : ℝ}
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist (q.rep σ) (q.rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' → sdist (q.rep τ) (q.rep τ') < 2 * (ε' / 72))
    (L1 : ∀ p ∈ closure half, ∀ q ∈ closure half, ‖mob I p - mob I q‖ ≤ ℓ1 → sdist p q < ρ)
    (hsep : ∀ p ∈ q.trace, ‖mob I p‖ + m0 ≤ 1) (hℓ : 0 < ℓ) (k1 : 6 * ℓ ≤ ε') (k2 : ℓ ≤ ℓ1 / 2) (k3 : ℓ ≤ 1 / 16)
    (k4 : 2 * ℓ < m0) {y : ℂ} (hfar : ∀ p ∈ closure half, p ∈ Z ∪ far J → ℓ < ‖mob I p - y‖)
    (hy : y ∈ mob I '' (acut J k)ᶜ) : N11_4.Joined (mob I '' (acut J k)ᶜ) y ℓ ε' := by
  have hdb : ∀ x ∈ mob I '' (acut J k)ᶜ, ‖x‖ < 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact dsc_lt (dom_half hp)
  have tri : ∀ {x x' : ℂ}, ‖x - y‖ ≤ ℓ → ‖x' - y‖ ≤ ℓ → ‖x - x'‖ ≤ 2 * ℓ := by
    intro x x' h h'
    have := norm_sub_le_norm_sub_add_norm_sub x y x'
    rw [norm_sub_rev y] at this
    linarith
  have mixed : ∀ p ∈ q.trace, ∀ x : ℂ, 1 ≤ ‖x‖ → ‖mob I p - y‖ ≤ ℓ → ‖x - y‖ ≤ ℓ → False := by
    intro p hp x hx h h'
    have h1 := tri h' h
    have h2 := norm_sub_norm_le x (mob I p)
    linarith [hsep p hp]
  refine joined_of (G := mob I '' q.trace ∪ {x | 1 ≤ ‖x‖}) (mob_open (dom_isOpen J k) dom_half) hy (by linarith) ?_ ?_
  · intro x _ hxn hxy
    rcases le_or_gt 1 ‖x‖ with h1 | h1
    · exact Or.inr h1
    have hE : Ez I x ∈ half := by
      rw [← half_ball I_im_pos]; exact mem_image_of_mem _ (mem_ball_zero_iff.2 h1)
    have e : mob I (Ez I x) = x := mob_Ez I_im_pos x
    have hno : Ez I x ∉ Z ∪ far J := fun h => by
      have := hfar _ (subset_closure hE) h
      rw [e] at this
      linarith
    have h2 : Ez I x ∈ k.2.trace := by
      by_contra h
      exact hxn ⟨_, mem_dom.2 ⟨hE, fun h' => hno (Or.inr h'), h⟩, e⟩
    rcases hcut h2 with h | h
    · exact Or.inl ⟨_, h, e⟩
    · exact (hno (Or.inl h)).elim
  · rintro x (⟨p, hpk, rfl⟩ | hx1) x' (⟨p', hpk', rfl⟩ | hx1') hx hx'
    · obtain ⟨B, cB, pB, b1, b2, b3, b4⟩ := arc_join hqh hmod hpk hpk'
        (L1 p (hqh hpk) p' (hqh hpk') ((tri hx hx').trans (by linarith)))
      refine ⟨B, cB, pB, ?_, b1, b2, fun v hvB => ?_⟩
      · refine Disjoint.mono_left b3 (mob_disj hqh (dom_half.trans subset_closure) ?_)
        exact disjoint_left.2 fun p hp h => (mem_dom.1 h).2.2 (hqc hp)
      · have h5 := b4 hvB
        rw [mem_closedBall, dist_eq_norm] at h5 ⊢
        have := norm_sub_le_norm_sub_add_norm_sub v (mob I p) y
        linarith
    · exact (mixed p hpk x' hx1' hx hx').elim
    · exact (mixed p' hpk' x hx1 hx' hx).elim
    · have hq' : 1 / 2 ≤ ‖y‖ := by
        have h1 := norm_sub_norm_le x y
        have h2 : (1:ℝ) ≤ ‖x‖ := hx1
        linarith
      obtain ⟨B, c, p, m, m', o, sub⟩ := join_out hℓ k3 (hdb y hy) hq' hx1 hx1' hx hx'
      exact ⟨B, c, p, disjoint_left.2 fun y hy hD => absurd (hdb y hD) (not_lt.2 (o y hy)), m, m',
        sub.trans (closedBall_subset_closedBall k1)⟩

variable {r : Side → ℝ} {a : ChordData} {b ℓs : Side → ℝ}

/-- **A short arc from the tip.** -/
theorem slit_access (C : SlitChart J r k a b ℓs) {κ : ℝ} (hκ : 0 < κ) :
    ∃ α : ℝ → ℂ, ContinuousOn α (Icc 0 1) ∧ InjOn α (Icc 0 1) ∧ α 0 = mob I k.2.start ∧
      (∀ u ∈ Ioc (0:ℝ) 1, α u ∈ mob I '' (acut J k)ᶜ) ∧ ∀ u ∈ Icc (0:ℝ) 1, α u ∈ ball (α 0) κ := by
  have hd := C.good
  set F : ℝ → ℂ := fun u => mob I (a.f (pt ((u : ℂ) * I))) with hF
  have m : ∀ u : ℝ, 0 ≤ u → pt ((u : ℂ) * I) ∈ closure half := fun u hu => mem_closure_pt.2 (by simpa using hu)
  have mi : ∀ u : ℝ, 0 < u → pt ((u : ℂ) * I) ∈ half := fun u hu => mem_half.2 (by simpa using hu)
  have hFc : ContinuousOn F (Ici 0) := by
    refine dsc_cont.comp (C.cont.comp ?_ fun u hu => m u hu) fun u hu => f_closure hd (m u hu)
    exact (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun u : ℝ => (u : ℂ) * I)).continuousOn
  have e0 : a.f (pt 0) = k.2.start := C.launch
  have hF0 : F 0 = mob I k.2.start := by
    show mob I (a.f (pt (((0:ℝ) : ℂ) * I))) = _
    rw [Complex.ofReal_zero, zero_mul, e0]
  have hFd : ∀ u : ℝ, 0 < u → F u ∈ mob I '' (acut J k)ᶜ := fun u hu => ⟨_, C.maps (mi u hu), rfl⟩
  have hsc : k.2.start ∈ closure half := e0 ▸ f_closure hd (mem_closure_pt.2 (by simp))
  have hFn : F 0 ∉ mob I '' (acut J k)ᶜ := by
    rintro ⟨p, hp, e⟩
    rw [hF0] at e
    have h2 := dsc_inj (subset_closure (dom_half hp)) hsc e
    exact (mem_dom.1 hp).2.2 (h2 ▸ start_mem _)
  have hFi : InjOn F (Ici 0) := by
    intro x hx y hy e
    rcases (show (0:ℝ) ≤ x from hx).eq_or_lt with hx0 | hx0 <;> rcases (show (0:ℝ) ≤ y from hy).eq_or_lt with hy0 | hy0
    · rw [← hx0, ← hy0]
    · exact (hFn (by rw [hx0, e]; exact hFd y hy0)).elim
    · exact (hFn (by rw [hy0, ← e]; exact hFd x hx0)).elim
    · have e1 := dsc_inj (f_closure hd (m x hx)) (f_closure hd (m y hy)) e
      have e2 := hd.2.1.1.2.2.1.injOn (mi x hx0) (mi y hy0) e1
      have e3 := mul_right_cancel₀ Complex.I_ne_zero (pt_inj e2)
      exact Complex.ofReal_injective e3
  obtain ⟨τ, hτ, hτb⟩ := Metric.continuousWithinAt_iff.1 (hFc 0 (mem_Ici.2 le_rfl)) κ hκ
  have hτ2 : 0 < τ / 2 := by positivity
  have mt : ∀ u ∈ Icc (0:ℝ) 1, u * (τ / 2) ∈ Ici (0:ℝ) := fun u hu => mul_nonneg hu.1 hτ2.le
  refine ⟨fun u => F (u * (τ / 2)), hFc.comp (by fun_prop) mt,
    fun x hx y hy e => mul_right_cancel₀ hτ2.ne' (hFi (mt x hx) (mt y hy) e), ?_,
    fun u hu => hFd _ (mul_pos hu.1 hτ2), fun u hu => ?_⟩
  · simpa using hF0
  · have := hτb (mt u hu) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mt u hu)]
      nlinarith [hu.2])
    simpa using this

/-- The numbers for one route `β` (in the disc coordinate) in the tube `T`. -/
structure RouteSet (J : Junction) (T : Tube) (Z : Set Sph) (β : ℝ → ℂ) (al : ℕ → ℝ)
    (cb ℓ ε' ε κ m1 m2 : ℝ) : Prop where
  path : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  inside : ∀ u ∈ Ico (0:ℝ) 1, β u ∈ mob I '' (half \ far J)
  finish : β 1 = mob I (J.e.turn (pt 0))
  far : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, p ∈ Z ∪ N11_4Arv.far J → m1 ≤ ‖mob I p - β u‖
  room : ball (β 0) m2 ⊆ mob I '' (half \ N11_4Arv.far J)
  base : ball (β (1 / 2)) cb ⊆ mob I '' (half \ N11_4Arv.far J)
  baseZ : ∀ p ∈ closure half, p ∈ Z → cb ≤ ‖mob I p - β (1 / 2)‖
  division : T.division al
  patches : ∀ i < T.n, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - β u‖ ≤ ε + 2 * κ → z ∈ T.patch i
  early : ∀ v ∈ Icc (0:ℝ) 1, β v ∈ ball (β 0) (2 * κ) → v < 1 / 2 ∧ ∀ i < T.n, al i ≤ v → al i = 0
  far_mark : ∀ t : Side, ε < ‖β 1 - mob I (corner J t)‖
  pos : 0 < κ
  n1 : ℓ + 2 * κ < m1
  n2 : ε + 2 * κ < m2
  n0 : 0 ≤ ε

/-- **A walk past one slit.** `q` is its crossing. -/
theorem slit_walk {T : Tube} {β : ℝ → ℂ} {al : ℕ → ℝ} {cb ℓ ε' ε κ m1 m2 : ℝ}
    (R : RouteSet J T Z β al cb ℓ ε' ε κ m1 m2) (C : SlitChart J r k a b ℓs) (hcb : 0 < cb)
    (hpoint : a.f pole = J.e.turn (pt 0)) (hkh : k.2.trace ⊆ half) (hend : J.e.turn (pt 0) ∉ half ∪ far J)
    (hqc : q.trace ⊆ k.2.trace) (hcut : k.2.trace ⊆ q.trace ∪ Z) (hqf : q.start = k.2.start) (hqs : q.Simple)
    {ρ ℓ1 m0 κ₁ s s₁ : ℝ}
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist (q.rep σ) (q.rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' → sdist (q.rep τ) (q.rep τ') < 2 * (ε' / 72))
    (L1 : ∀ p ∈ closure half, ∀ q ∈ closure half, ‖mob I p - mob I q‖ ≤ ℓ1 → sdist p q < ρ)
    (hsep : ∀ p ∈ q.trace, ‖mob I p‖ + m0 ≤ 1) (hℓ : 0 < ℓ) (k1 : 6 * ℓ ≤ ε') (k2 : ℓ ≤ ℓ1 / 2) (k3 : ℓ ≤ 1 / 16)
    (k4 : 2 * ℓ < m0) (hκ₁ : 0 < κ₁) (hκ₁κ : κ₁ ≤ κ) (hs : s ∈ Icc (0:ℝ) 1)
    (h1 : ∀ u ∈ Icc 0 s, ‖dpath q u - dpath q 0‖ < κ) (h2 : ∀ u ∈ Icc s 1, κ₁ ≤ ‖dpath q u - dpath q 0‖)
    (hs0 : 0 < s₁) (hs1 : s₁ ≤ 1) (hs₁ : β s₁ ∈ ball (dpath q 0) κ₁) (hnear : ‖dpath q 0 - β 0‖ < κ)
    (hoff : ∀ u ∈ Icc s₁ 1, ∀ p ∈ q.trace, mob I p ≠ β u) (hbase : ∀ p ∈ q.trace, cb ≤ ‖mob I p - β (1 / 2)‖) :
    ∃ lam : ℝ → ℂ, Walk cb ℓ ε' ε T a r b lam al := by
  have hd := C.good
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hκ := R.pos
  have hreg : a.region = (acut J k)ᶜ := C.region
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  have hpt0 : pt (0:ℂ) ∈ closure half := mem_closure_pt.2 (by simp)
  have hline : ∀ x : ℝ, realPt x ∈ closure half ∧ realPt x ∉ half := fun x =>
    ⟨mem_closure_pt.2 (by simp), fun h => by
      have := mem_half.1 h
      simp at this⟩
  have hqh : q.trace ⊆ closure half := (hqc.trans hkh).trans subset_closure
  have hγ0 : dpath q 0 = mob I k.2.start := by rw [← hqf]; rfl
  have hγI := dpath_image q
  have hkcl : k.2.trace ⊆ closure half := hkh.trans subset_closure
  have hbig : ball (dpath q 0) κ ⊆ ball (β 0) (2 * κ) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub x (dpath q 0) (β 0)
    linarith
  have hbr : ball (dpath q 0) κ ⊆ mob I '' (half \ far J) := fun x hx => R.room (by
    have := hbig hx
    rw [mem_ball] at this ⊢
    linarith [R.n2, R.n0])
  have hout : ∀ p ∈ closure half, p ∉ half → ε < ‖dpath q 0 - mob I p‖ := by
    intro p hp hn
    by_contra hcon
    have h3 : mob I p ∈ ball (β 0) m2 := by
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (mob I p) (dpath q 0) (β 0)
      rw [norm_sub_rev (mob I p) (dpath q 0)] at this
      linarith [R.n2, not_lt.1 hcon]
    obtain ⟨p', hp', e⟩ := R.room h3
    exact hn (dsc_inj (subset_closure hp'.1) hp e ▸ hp'.1)
  have hdomc : Disjoint (mob I '' (acut J k)ᶜ) (mob I '' k.2.trace) :=
    mob_disj (dom_half.trans subset_closure) hkcl (disjoint_left.2 fun p hp h => (mem_dom.1 hp).2.2 h)
  have hγc : dpath q '' Icc 0 1 ⊆ mob I '' k.2.trace := hγI ▸ image_mono hqc
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := slit_access C hκ₁
  have a3' : α 0 = dpath q 0 := by rw [a3, hγ0]
  rw [a3'] at a5
  obtain ⟨lam, s₂, Q, hs2, c1, c2, c3, c4, c5, q1, q2, q3, q4, q5⟩ := tip_route (dpath_cont hqh) (dpath_inj hqh hqs) hs
    hκ₁κ h1 h2 a1 a2 a3' (fun u hu h => disjoint_left.1 hdomc (a4 u hu) (hγc h)) a5 hs0 hs1
    (R.path.mono (Icc_subset_Icc_left hs0.le)) (R.inj.mono (Icc_subset_Icc_left hs0.le)) hs₁
    (fun u hu h => by
      rw [hγI] at h
      obtain ⟨p, hp, e⟩ := h
      exact hoff u hu p hp e)
    (fun h => by have := (R.early 1 i1 (hbig h)).1; norm_num at this)
  have hs20 : 0 < s₂ := hs0.trans_le hs2.1
  have hs2m : s₂ ∈ Icc (0:ℝ) 1 := ⟨hs20.le, hs2.2.le⟩
  have hball2 : β s₂ ∈ ball (β 0) (2 * κ) := by
    rw [← c4 s₂ ⟨le_rfl, hs2.2.le⟩]
    exact hbig (c5 s₂ ⟨hs20.le, le_rfl⟩)
  obtain ⟨hs2h, hs2a⟩ := R.early s₂ hs2m hball2
  -- away from `Z` and the far levels
  have hfarB : ∀ x ∈ ball (dpath q 0) κ, ∀ p ∈ closure half, p ∈ Z ∪ far J → ℓ < ‖mob I p - x‖ := by
    intro x hx p hp hpZ
    have h3 := R.far 0 i0 p hp hpZ
    have h4 := hbig hx
    rw [mem_ball, dist_eq_norm] at h4
    have := norm_sub_le_norm_sub_add_norm_sub (mob I p) x (β 0)
    linarith [R.n1]
  have hfarβ : ∀ u ∈ Icc (0:ℝ) 1, ∀ p ∈ closure half, p ∈ Z ∪ far J → ℓ < ‖mob I p - β u‖ := fun u hu p hp hpZ => by
    linarith [R.far u hu p hp hpZ, R.n1]
  -- a point of the open window off the slit is in the domain
  have into : ∀ x ∈ mob I '' (half \ far J), x ∉ mob I '' k.2.trace → x ∈ mob I '' (acut J k)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hn
    exact ⟨p, mem_dom.2 ⟨hp.1, hp.2, fun h => hn (mem_image_of_mem _ h)⟩, rfl⟩
  have hQd : Q ⊆ mob I '' (acut J k)ᶜ := by
    intro x hx
    refine into x ?_ ?_
    · rcases q5 hx with h | ⟨u, hu, rfl⟩
      · exact hbr h
      · exact R.inside u ⟨hs0.le.trans hu.1, hu.2⟩
    · rintro ⟨p, hp, rfl⟩
      rcases hcut hp with h | h
      · exact disjoint_left.1 q4 hx (hγI ▸ mem_image_of_mem _ h)
      · rcases q5 hx with h' | ⟨u, hu, e⟩
        · have := hfarB _ h' p (hkcl hp) (Or.inl h)
          rw [sub_self, norm_zero] at this
          linarith
        · have := hfarβ u ⟨hs0.le.trans hu.1, hu.2.le⟩ p (hkcl hp) (Or.inl h)
          rw [e, sub_self, norm_zero] at this
          linarith
  have hin : ∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ mob I '' (acut J k)ᶜ := fun u hu => hQd (q3 u hu)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlh : lam (1 / 2) = β (1 / 2) := c4 _ ⟨hs2h.le, by norm_num⟩
  have hl1 : lam 1 = β 1 := c4 1 ⟨hs2.2.le, le_rfl⟩
  have hl1' : lam 1 = mob I (J.e.turn (pt 0)) := hl1.trans R.finish
  have hendc : J.e.turn (pt 0) ∈ closure half := hpoint ▸ f_closure hd hpole
  refine ⟨lam, hd, fun σ y hy => C.read_zero hy, fun σ y hy => C.read hy, C.pos, fun v hv e => ?_, fun v hv e => ?_, c1, c2,
    ?_, by rw [hpoint, hl1'], by rw [hreg]; exact hin, fun u hu => ?_, ⟨1 / 2, hhalf, ?_⟩, ?_, fun σ => ?_, fun σ => ?_,
    R.division, ?_⟩
  · exact C.tip v hv (e.trans C.launch)
  · refine C.inj pole hpole v hv ?_ ?_ e
    · rw [hpoint]; exact fun h => hend (Or.inr h)
    · rw [hpoint]; exact fun h => hend (Or.inl (hkh h))
  · rw [c3, hγ0]; exact (congrArg (mob I) (show a.f (pt 0) = k.2.start from C.launch)).symm
  · rw [hreg]
    refine slit_joined hqc hcut hqh hmod L1 hsep hℓ k1 k2 k3 k4 ?_ (hin u hu)
    rcases le_or_gt u s₂ with h | h
    · exact hfarB _ (c5 u ⟨hu.1.le, h⟩)
    · rw [c4 u ⟨h.le, hu.2.le⟩]
      exact hfarβ u ⟨hu.1.le, hu.2.le⟩
  · rw [hlh, hreg]
    refine fun x hx => into x (R.base hx) ?_
    rintro ⟨p, hp, rfl⟩
    rw [mem_ball, dist_eq_norm] at hx
    rcases hcut hp with h | h
    · exact not_lt.2 (hbase p h) hx
    · exact not_lt.2 (R.baseZ p (hkcl hp) h) hx
  · rw [c3, hl1']
    exact hout _ hendc fun h => hend (Or.inl h)
  · rw [c3]
    refine hout _ (f_closure hd (hline _).1) fun h => ?_
    rw [C.mark σ, corner] at h
    exact (hline _).2 ((N11_4F.turn_mem_half J.e _).1 h)
  · rw [hl1, C.mark σ]
    exact R.far_mark _
  · intro i hi u hu z hz hzu
    rcases le_or_gt s₂ u with h | h
    · have hu1 : u ≤ 1 := hu.2.trans (div_mem R.division (i + 1) hi).2
      rw [c4 u ⟨h, hu1⟩] at hzu
      exact R.patches i hi u hu z hz (by linarith)
    · have h0 := (div_mem R.division i hi.le).1
      have h3 := hs2a i hi (hu.1.trans h.le)
      have h4 := hbig (c5 u ⟨h0.trans hu.1, h.le⟩)
      rw [mem_ball, dist_eq_norm] at h4
      refine R.patches i hi 0 ⟨h3.le, h0.trans (hu.1.trans hu.2)⟩ z hz ?_
      have := norm_sub_le_norm_sub_add_norm_sub (mob I z) (lam u) (β 0)
      linarith

end IGBlueprint.Lib.N11_4Arv
