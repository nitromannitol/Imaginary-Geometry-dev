import IGBlueprint.Lib.N11_4SqoDom

/-! # Node 11.4, the middle of a walk: `FitStep`, a gate between the arcs is a gate of the state

`fitStep : N11_4Sqg.FitStep`. The gate lies off the banks (`Site.cover`), so it lies in the domain as soon as it comes near a visible point of its rail: for the gates `1` and `2` the
rail on the middle (`in_mid`), for the gate `0` the visible strand of the wall (`vis`, `in_wall`). In the chart the lower rail runs to the right and the upper one to the left
(`mk_lr`); the path comes before the middle and before the wall (`ord`); so the launch point and the goal lie where `Cuts` asks (`front_near`, `front_far`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sqn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqq (Sit up_inj up_half)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ H δ : ℝ} {z : Pt} {j : Fin 3} {N C N' C' : Set Sph} {a b : Curve} {g : ℂ → Sph}

/-! ### The theorem -/

theorem tv_conn : IsPreconnected transverse := by
  have e : transverse = (fun s : ℝ => (s : ℂ) * Complex.I) '' Icc 0 1 := by
    ext w
    constructor
    · rintro ⟨hw, h0⟩
      exact ⟨w.im, hw.2, Complex.ext (by simpa using h0.symm) (by simp)⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨by simp, by simpa using hs⟩, by simp⟩
  rw [e]; exact isPreconnected_Icc.image _ (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * Complex.I).continuousOn

theorem conf_up {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1) (hh : ∀ p ∈ N11_4Scw.inner, g p ∈ half) (k : End) (hd : DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch e) (strp e))
    (hb : δ ≤ ‖deriv (value ∘ g ∘ N11_4.stretch e) rCenter‖ / ‖(value ∘ g ∘ N11_4.stretch e) rCenter‖) :
    DifferentiableOn ℂ (value ∘ (up Φ k ∘ g) ∘ N11_4.stretch e) (strp e) ∧
      δ ≤ ‖deriv (value ∘ (up Φ k ∘ g) ∘ N11_4.stretch e) rCenter‖ / ‖(value ∘ (up Φ k ∘ g) ∘ N11_4.stretch e) rCenter‖ := by
  set c : ℂ := ((Real.exp (k.sign * Φ.h k) : ℝ) : ℂ) with hc
  have c0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have eq : EqOn (value ∘ (up Φ k ∘ g) ∘ N11_4.stretch e) (fun z => c * (value ∘ g ∘ N11_4.stretch e) z) (strp e) := fun z hz => up_val Φ k (half_fin' (hh _ (st_inner he.1 hz)))
  have so : IsOpen (strp e) := (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have rc : rCenter ∈ strp e := ⟨by simp [rCenter, he.1], by simp [rCenter]; norm_num⟩
  refine ⟨(hd.const_mul c).congr eq, ?_⟩
  rw [(eq.eventuallyEq_of_mem (so.mem_nhds rc)).deriv_eq, eq rc, deriv_const_mul_field, norm_mul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 c0)]
  exact hb

theorem fitStep : FitStep := by
  rintro A Φ N₀ B₀ H δ z j N C a b g hz ha S hg hδ ⟨N', C', hP, hN, hC, G⟩
  have h := hz.1
  have Q := pic S hN hC G
  have hgi : ∀ p ∈ N11_4Scw.inner, g p ∈ half := fun p hp => (g_in S hN hC G p hp).1
  have gcl := long_half G.cont hgi
  have ins : ∀ p ∈ N11_4Scw.inner, (up Φ (gEnd Φ j) ∘ g) p ∈ z.d.region := by
    by_cases hj : j = 0
    · subst hj; exact dom_wall h hg (h.fresh (ha rfl)).1 S hP hN hC hδ G
    · exact dom_mid h hg hj Q
  have on1 : ∀ p ∈ long, p.im = (if orient Φ j then 0 else 1) → up Φ (gEnd Φ j) (g p) ∈ bk₁ Φ j z := fun p hp e => by
    rw [show p = rl (!orient Φ j) p.re from on_rail (by rw [e]; cases orient Φ j <;> rfl)]; exact Q.one _ (abs_le.1 hp.1)
  have on2 : ∀ p ∈ long, p.im = (if orient Φ j then 1 else 0) → up Φ (gEnd Φ j) (g p) ∈ bk₂ Φ j z := fun p hp e => by
    rw [show p = rl (orient Φ j) p.re from on_rail (by rw [e])]; exact Q.two _ (abs_le.1 hp.1)
  have rail : ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → (up Φ (gEnd Φ j) ∘ g) p ∉ z.d.region := fun p hp e => bk_off h j (by
    rcases rl_cases (orient Φ j) e with k | k <;> rw [k]
    exacts [Or.inl (Q.one _ (abs_le.1 hp.1)), Or.inr (Q.two _ (abs_le.1 hp.1))])
  obtain ⟨e, he, hd, hb⟩ := G.conf
  have he' : e ∈ Ioc (0 : ℝ) 1 := ⟨(lt_min hδ one_pos).trans_le he.1, he.2⟩
  obtain ⟨cd, cb⟩ := conf_up (Φ := Φ) he' hgi (gEnd Φ j) hd hb
  have launch : ∀ p ∈ long, (up Φ (gEnd Φ j) ∘ g) p ≠ z.d.launch := fun p hp k => Q.offC p hp (k ▸ image_mono hC S.launch)
  obtain ⟨K, p, q, Lk⟩ := mk_lr h.good.2.1 h.good.2.2 Q.cont Q.inj ins rail Q.goal he' cd
  -- the two feet
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have fp : z.d.f (realPt (p 0)) = (up Φ (gEnd Φ j) ∘ g) (rl false 0) := by rw [← Lk.lo 0 m0]; exact Lk.pic _ (rl_long false m0)
  have fq : z.d.f (realPt (q 0)) = (up Φ (gEnd Φ j) ∘ g) (rl true 0) := by rw [← Lk.hi 0 m0]; exact Lk.pic _ (rl_long true m0)
  have ne0 : ∀ {r : ℝ} {o : Bool}, z.d.f (realPt r) = (up Φ (gEnd Φ j) ∘ g) (rl o 0) → r ≠ 0 := fun {r o} k k' => by
    rw [k', realPt_zero] at k; exact launch _ (rl_long o m0) k.symm
  have front : pt 0 ∈ closure (half ∩ z.d.f ⁻¹' frontOf z.d.region (up Φ (gEnd Φ j) ∘ g)) ∧
      (pole ∈ closure (half ∩ z.d.f ⁻¹' frontOf z.d.region (up Φ (gEnd Φ j) ∘ g)) ↔ farOf j = false) := by
    by_cases hj : j = 2
    · -- the last gate: the rails lie on the two sides of the launch point
      subst hj
      have one := Q.one 0 m0
      have two := Q.two 0 m0
      have b1 : bk₁ Φ 2 z = z.x.openTrace := ite_eq_right (by decide)
      have b2 : bk₂ Φ 2 z = wal Φ z.y \ z.P.trace := ite_eq_left rfl
      rw [b1] at one; rw [b2] at two
      have st : sideOf Φ 2 = departSide Φ.a Φ.s.opp := ite_eq_right (by decide)
      have hfr : q 0 < 0 ∧ 0 < p 0 := by
        cases ht : departSide Φ.a Φ.s.opp with
        | right =>
          have eo : orient Φ 2 = true := by unfold orient; rw [st, ht]; rfl
          rw [eo] at one two
          have s1 := sgn_x h (ne0 fp) (by rw [fp]; exact one)
          have s2 := sgn_w h (ne0 fq) (by rw [fq]; exact two) (by rw [fq]; exact Q.goal _ (rl_long true m0))
          rw [ht] at s1 s2
          simp only [Side.sign, Side.opp] at s1 s2
          exact ⟨by linarith, by linarith⟩
        | left =>
          have eo : orient Φ 2 = false := by unfold orient; rw [st, ht]; rfl
          rw [eo] at one two
          have s1 := sgn_x h (ne0 fq) (by rw [fq]; exact one)
          have s2 := sgn_w h (ne0 fp) (by rw [fp]; exact two) (by rw [fp]; exact Q.goal _ (rl_long false m0))
          rw [ht] at s1 s2
          simp only [Side.sign, Side.opp] at s1 s2
          exact ⟨by linarith, by linarith⟩
      obtain ⟨f1, f2⟩ := Lk.front_far hfr.1 hfr.2
      exact ⟨f1, iff_of_false f2 (by simp [farOf])⟩
    · -- the gates at the first end: both rails on one side, the path first
      obtain ⟨φ, V, L, hw, hr⟩ := h.lane
      have T := sit L h hg hw hr
      have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
      have one := Q.one 0 m0
      have two := Q.two 0 m0
      have twoP : (up Φ (gEnd Φ j) ∘ g) (rl (orient Φ j) 0) ∈ z.P.trace := by
        unfold bk₂ at two
        rw [ite_eq_right hj] at two
        split_ifs at two with hb
        exacts [u_P h hb two, two.1]
      -- the order, for the foot `ra` of the first rail and the foot `rb` of the second
      have key : ∀ ra rb : ℝ, z.d.f (realPt ra) = (up Φ (gEnd Φ j) ∘ g) (rl (!orient Φ j) 0) → z.d.f (realPt rb) = (up Φ (gEnd Φ j) ∘ g) (rl (orient Φ j) 0) →
          realPt ra ∈ K '' transverse → realPt rb ∈ K '' transverse → 0 < (sideOf Φ j).sign * ra ∧ 0 < (sideOf Φ j).sign * rb ∧ (sideOf Φ j).sign * rb < (sideOf Φ j).sign * ra := by
        intro ra rb fa fb Ja Jb
        have hma := rl_long (!orient Φ j) m0
        have na := ne0 fa
        have nb := ne0 fb
        have sa : 0 < (sideOf Φ j).sign * ra ∧ ∃ ρ, z.d.f (realPt ra) = φ (realPt ρ) ∧ ((cs Φ).sign * ρ < 0 ∨ 0 < (cs Φ).sign * ρ ∧ φ (realPt ρ) ∉ z.P.trace) := by
          rw [← fa] at one
          unfold bk₁ at one
          unfold sideOf
          split_ifs at one ⊢ with hj0
          · have gl : z.d.f (realPt ra) ≠ z.d.goal := by rw [fa]; exact Q.goal _ hma
            obtain ⟨ρ, h1, h2⟩ := of_wal L one.1 (fun k => one.2 (k ▸ T.zero)) (eg ▸ gl)
            exact ⟨sgn_w h na one gl, ρ, h2, Or.inr ⟨h1, h2 ▸ one.2⟩⟩
          · obtain ⟨ρ, h1, h2⟩ := of_mid L one
            exact ⟨sgn_x h na one, ρ, h2, Or.inl h1⟩
        obtain ⟨sa, ρ, h1, h2⟩ := sa
        have o := ord T h.good.2.1 (launch_P h) eg.symm h1 h2 (by rw [fb]; exact twoP) (sideOf Φ j) sa
        refine ⟨sa, ?_, o⟩
        by_contra hn
        obtain ⟨s₁, s₂, ρ₁, ρ₂, -, -, -, D, Dc, Dh, DC, D0, -, -, Dp⟩ := S.order
        have dis : Disjoint D (K '' transverse) := disjoint_left.2 (by
          rintro _ hp ⟨w, hw, rfl⟩
          have hw' := trans_long hw
          refine Q.offC w hw' ?_
          rw [← Lk.pic w hw']
          exact image_mono hC (DC ⟨_, hp, rfl⟩))
        have Jh : K '' transverse ⊆ closure half := by
          rintro _ ⟨w, hw, rfl⟩
          rcases inner_or (trans_long hw) with k | k
          · exact subset_closure (Lk.up w k)
          · obtain ⟨y, k⟩ := Lk.ln (trans_long hw) k; rw [k]; exact realPt_mem y
        have Jc : IsPreconnected (K '' transverse) := tv_conn.image K (Lk.cont.mono trans_long)
        have D0' : realPt 0 ∈ D := by rw [realPt_zero]; exact D0
        have hb0 : (sideOf Φ j).sign * rb < 0 := lt_of_le_of_ne (not_lt.1 hn) fun k => nb (by rcases side_cases (sideOf Φ j) rb with e | e <;> rw [e] at k <;> linarith)
        rcases side_cases (sideOf Φ j) 1 with e | e <;> rw [mul_one] at e <;> rw [e] at sa hb0
        · exact unlink Lk.Jcl Jc Jh Dc Dh dis (by linarith) (by linarith) Jb Ja D0' (Dp hj)
        · exact unlink Lk.Jcl Jc Jh Dc Dh dis (by linarith) (by linarith) Ja Jb D0' (Dp hj)
      have t0 : rl false 0 ∈ transverse := ⟨⟨by simp [rl], by simp [rl]⟩, rfl⟩
      have t1 : rl true 0 ∈ transverse := ⟨⟨by simp [rl], by simp [rl]⟩, rfl⟩
      have Jp : realPt (p 0) ∈ K '' transverse := ⟨_, t0, Lk.lo 0 m0⟩
      have Jq : realPt (q 0) ∈ K '' transverse := ⟨_, t1, Lk.hi 0 m0⟩
      have hfr : p 0 < q 0 ∧ (0 < p 0 ∨ q 0 < 0) := by
        cases ht : sideOf Φ j with
        | left =>
          have eo : orient Φ j = true := by unfold orient; simp [hj, ht]
          rw [eo] at key
          obtain ⟨k1, k2, k3⟩ := key (p 0) (q 0) fp fq Jp Jq
          rw [ht] at k1 k2 k3
          simp only [Side.sign] at k1 k2 k3
          exact ⟨by linarith, Or.inr (by linarith)⟩
        | right =>
          have eo : orient Φ j = false := by unfold orient; simp [hj, ht]
          rw [eo] at key
          obtain ⟨k1, k2, k3⟩ := key (q 0) (p 0) fq fp Jq Jp
          rw [ht] at k1 k2 k3
          simp only [Side.sign] at k1 k2 k3
          exact ⟨by linarith, Or.inl (by linarith)⟩
      obtain ⟨f1, f2⟩ := Lk.front_near hfr.1 hfr.2
      exact ⟨f1, iff_of_true f2 (by simp [farOf, hj])⟩
  have nr := fun p (hp : p ∈ long) => S.near _ (up_cl Φ _ (gcl p hp)) (g_off' S hN hC G p hp)
  refine ⟨⟨⟨Q.cont, Q.inj, fun p hp hi => ins p ⟨hp, hi⟩, rail, ?_, ?_, ?_, ⟨e, he, cd, cb⟩, front.1, front.2⟩, fun p hp => (nr p hp).1, ?_, ?_, ?_⟩, on1, on2⟩
  · rintro v hv ⟨p, hp, k⟩
    rcases inner_or hp with hi | hi
    · exact N77_3Fin.Sup.ext_out h.good.2.1 (realPt_mem v) (real_not v) (k ▸ ins p hi)
    · obtain ⟨k1, k2⟩ := g_rail S hN hC G p hp hi
      exact S.marks v hv ⟨g p, ⟨k1, fun k => k2 (union_subset_union hN hC k)⟩, k⟩
  · rintro ⟨p, hp, k⟩; exact launch p hp k
  · rintro ⟨p, hp, k⟩; exact Q.goal p hp k
  · rintro _ ⟨p, hp, rfl⟩; exact (nr p hp).2
  · cases ho : orient Φ j
    · rw [ho] at on1 on2
      exact Or.inr ⟨fun p hp k => on1 p hp k, fun p hp k => on2 p hp k⟩
    · rw [ho] at on1 on2
      exact Or.inl ⟨fun p hp k => on1 p hp k, fun p hp k => on2 p hp k⟩
  · intro σ hσ
    refine disjoint_left.2 ?_
    rintro _ hp ⟨p, hp', rfl⟩
    exact Q.offC p hp' (image_mono hC (S.strokes σ hσ hp))

end IGBlueprint.Lib.N11_4Sqo
